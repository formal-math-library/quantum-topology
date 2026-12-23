import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyRing
import Mathlib.Topology.Category.TopCat.Monoidal

open CategoryTheory MonoidalCategory OnePoint

noncomputable section

universe w v v' u u'

namespace HomotopyRingSanity

section Oracles

open SymmetricSpectrum

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {S : HomotopySetting.{w} C} {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]

/-- Naturality of `γX ∧^L γY → γ(X ∧ Y)` in `X`. -/
theorem smashComparison_naturality_left (P : SpherePairingData S L) {X X' : C} (f : X ⟶ X')
    (Y : C) :
    (L.map f ▷ L.obj Y) ≫ (P.smashComparison.app X').app Y =
      (P.smashComparison.app X).app Y ≫ L.map ((P.smash.map f).app Y) :=
  NatTrans.congr_app (P.smashComparison.naturality f) Y

/-- Naturality of `γX ∧^L γY → γ(X ∧ Y)` in `Y`. -/
theorem smashComparison_naturality_right (P : SpherePairingData S L) (X : C) {Y Y' : C}
    (g : Y ⟶ Y') :
    (L.obj X ◁ L.map g) ≫ (P.smashComparison.app X).app Y' =
      (P.smashComparison.app X).app Y ≫ L.map ((P.smash.obj X).map g) :=
  (P.smashComparison.app X).naturality g

/-- The homotopy ring structure on `γR` of a point-set monoid `(R, µ, ι)` for `P.smash`:
product `γR ∧^L γR → γ(R ∧ R) → γR`, unit `𝟙 ≅ γ𝕊 → γR`. -/
@[instance_reducible]
def ringSpectrumMonObj (P : SpherePairingData S L) (R : C)
    (μ : (P.smash.obj R).obj R ⟶ R) (ι : S.sphere ⟶ R)
    (assoc : (P.smash.map μ).app R ≫ μ =
      ((P.smashAssoc.hom.app R).app R).app R ≫ (P.smash.obj R).map μ ≫ μ)
    (unit_left : (P.smashLeftUnit.inv.app R) ≫ (P.smash.map ι).app R ≫ μ = 𝟙 R)
    (unit_right : (P.smashRightUnit.inv.app R) ≫ (P.smash.obj R).map ι ≫ μ = 𝟙 R) :
    MonObj (L.obj R) where
  one := P.unitIso.inv ≫ L.map ι
  mul := (P.smashComparison.app R).app R ≫ L.map μ
  one_mul := by
    have h : (P.smash.map ι).app R ≫ μ = P.smashLeftUnit.hom.app R := by
      rw [← cancel_epi (P.smashLeftUnit.inv.app R), unit_left, Iso.inv_hom_id_app]; rfl
    rw [comp_whiskerRight, Category.assoc, reassoc_of% (smashComparison_naturality_left P ι R),
      ← L.map_comp, h, P.smashComparison_unit_left]
  mul_one := by
    have h : (P.smash.obj R).map ι ≫ μ = P.smashRightUnit.hom.app R := by
      rw [← cancel_epi (P.smashRightUnit.inv.app R), unit_right, Iso.inv_hom_id_app]; rfl
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% (smashComparison_naturality_right P R ι), ← L.map_comp, h,
      P.smashComparison_unit_right]
  mul_assoc := by
    have e : L.map ((P.smash.map μ).app R ≫ μ) = L.map (((P.smashAssoc.hom.app R).app R).app R) ≫
        L.map ((P.smash.obj R).map μ) ≫ L.map μ :=
      (congrArg L.map assoc).trans ((L.map_comp _ _).trans (congrArg _ (L.map_comp _ _)))
    have h := P.smashComparison_assoc R R R =≫ (L.map ((P.smash.obj R).map μ) ≫ L.map μ)
    simp only [Category.assoc] at h
    rw [comp_whiskerRight, Category.assoc, reassoc_of% (smashComparison_naturality_left P μ R),
      ← L.map_comp, e, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% (smashComparison_naturality_right P R μ)]
    exact h.trans ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))

/-- The image `γ(R)` of a symmetric ring spectrum `(R, µ, ι)` (a monoid for the point-set
smash, associative through the associator, unital through the unitors) is a homotopy ring spectrum,
with product `γR ∧^L γR → γ(R ∧ R) → γR` through the library's comparison and unit `𝟙 ≅ γ𝕊 → γR`.
Catalogue: ht-def-ring-spectrum-up-to-homotopy. -/
theorem homotopyRing_of_ringSpectrum (P : SpherePairingData S L) (R : C)
    (μ : (P.smash.obj R).obj R ⟶ R) (ι : S.sphere ⟶ R)
    (assoc : (P.smash.map μ).app R ≫ μ =
      ((P.smashAssoc.hom.app R).app R).app R ≫ (P.smash.obj R).map μ ≫ μ)
    (unit_left : (P.smashLeftUnit.inv.app R) ≫ (P.smash.map ι).app R ≫ μ = 𝟙 R)
    (unit_right : (P.smashRightUnit.inv.app R) ≫ (P.smash.obj R).map ι ≫ μ = 𝟙 R) :
    ∃ h : MonObj (L.obj R),
      h.mul = (P.smashComparison.app R).app R ≫ L.map μ ∧
      h.one = P.unitIso.inv ≫ L.map ι :=
  ⟨ringSpectrumMonObj P R μ ι assoc unit_left unit_right, rfl, rfl⟩

/-- The image `γ(R)` of a commutative symmetric ring spectrum (`µ ∘ τ = µ` for the
point-set twist) is a homotopy commutative homotopy ring spectrum, since the comparison carries
the symmetry `τ̄` of `∧^L` to `γ(τ)` (`smashComparison_braiding`).
Catalogue: ht-def-homotopy-commutative-ring-spectrum. -/
theorem homotopyCommutative_of_commRingSpectrum [SymmetricCategory D]
    (P : SymmetricSpherePairingData S L) (R : C)
    (μ : (P.smash.obj R).obj R ⟶ R) (ι : S.sphere ⟶ R)
    (assoc : (P.smash.map μ).app R ≫ μ =
      ((P.smashAssoc.hom.app R).app R).app R ≫ (P.smash.obj R).map μ ≫ μ)
    (unit_left : (P.smashLeftUnit.inv.app R) ≫ (P.smash.map ι).app R ≫ μ = 𝟙 R)
    (unit_right : (P.smashRightUnit.inv.app R) ≫ (P.smash.obj R).map ι ≫ μ = 𝟙 R)
    (comm : (P.smashTwist.hom.app R).app R ≫ μ = μ) :
    ∃ h : MonObj (L.obj R),
      h.mul = (P.smashComparison.app R).app R ≫ L.map μ ∧
      h.one = P.unitIso.inv ≫ L.map ι ∧ @IsCommMonObj D _ _ _ (L.obj R) h :=
  ⟨ringSpectrumMonObj P.toSpherePairingData R μ ι assoc unit_left unit_right, rfl, rfl,
    @IsCommMonObj.mk _ _ _ _ _
      (ringSpectrumMonObj P.toSpherePairingData R μ ι assoc unit_left unit_right) (by
        show (β_ _ _).hom ≫ (P.smashComparison.app R).app R ≫ L.map μ =
          (P.smashComparison.app R).app R ≫ L.map μ
        rw [reassoc_of% (P.smashComparison_braiding R R), ← L.map_comp, comm])⟩

end Oracles

section Coefficients

open SymmetricSpectrum SymmetricSpectrum.SymmetricSpherePairingData

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {S : HomotopySetting.{w} C} {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]
  [SymmetricCategory D] (P : SymmetricSpherePairingData S L)

/-- Agreement with (4.7): in Mathlib's `GradedMonoid`, `x · y = µ ∘ (x ∧ y)` with `µ` itself (not
`µ ∘ τ̄`), on `S^{m+n} ∧^L 𝕊 ≅ S^{m+n} ∧^L (𝕊 ∧^L 𝕊)`.
Catalogue: ht-con-coefficient-ring-of-a-ring-spectrum. -/
theorem coefficientRing_mul (E : D) [MonObj E] {m n : ℤ} (x : P.coefficientRing E m)
    (y : P.coefficientRing E n) :
    (GradedMonoid.mk m x * GradedMonoid.mk n y : GradedMonoid (P.coefficientRing E)) =
      GradedMonoid.mk (A := P.coefficientRing E) (m + n)
        ((S.sphereObj L (m + n) ◁ (λ_ (𝟙_ D)).inv) ≫ P.gradedSmash x y ≫
          (MonObj.mul : E ⊗ E ⟶ E)) :=
  rfl

/-- Functoriality: a map of homotopy ring spectra `f` is multiplicative on coefficients,
`f_*(x · y) = f_*x · f_*y`.
Catalogue: ht-con-coefficient-ring-of-a-ring-spectrum. -/
theorem coeffMul_comp {E E' : D} [MonObj E] [MonObj E'] (f : E ⟶ E') [IsMonHom f] {m n : ℤ}
    (x : P.coefficientRing E m) (y : P.coefficientRing E n) :
    P.coeffMul E x y ≫ f = P.coeffMul E' (x ≫ f) (y ≫ f) := by
  simp only [coeffMul, SymmetricSpherePairingData.gradedSmash, Category.assoc, IsMonHom.mul_hom,
    tensorHom_comp_tensorHom_assoc]

/-- Degenerate case: the unit of `[S, 𝕊]_*` is the unit isomorphism `S⁰ ∧^L 𝕊 = γ𝕊 ∧^L 𝕊 ≅ 𝕊`.
Catalogue: ht-con-coefficient-ring-of-a-ring-spectrum. -/
theorem coefficientRing_one_unit :
    (GradedMonoid.GOne.one : P.coefficientRing (𝟙_ D) 0) =
      (P.unitIso.hom ▷ 𝟙_ D) ≫ (λ_ (𝟙_ D)).hom := by
  show (P.unitIso.hom ▷ 𝟙_ D) ≫ (λ_ (𝟙_ D)).hom ≫ MonObj.one = _
  rw [MonObj.one_def, Category.comp_id]

variable [Preadditive D] [MonoidalPreadditive D]

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The degree-one summand of `πev(A)` is `π₂(A) = [S, A]₂`, not `π₁`.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
theorem evenPart_one (A : D) : P.evenPart A 1 = S.gradedHom L 2 (𝟙_ D) A := rfl

/-- Homogeneous elements multiply as in `[S, A]_*`: `[x]_{2m} · [y]_{2n} = [x · y]_{2(m+n)}`.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
theorem evenHomotopyRing_of_mul_of (A : D) [MonObj A] [IsCommMonObj A] {m n : ℤ}
    (x : P.evenPart A m) (y : P.evenPart A n) :
    (DirectSum.of (P.evenPart A) m x * DirectSum.of (P.evenPart A) n y : P.evenHomotopyRing A) =
      DirectSum.of (P.evenPart A) (m + n)
        ((eqToHom (congrArg (S.sphereObj L) (mul_add 2 m n)) ▷ 𝟙_ D) ≫ P.coeffMul A x y) :=
  DirectSum.of_mul_of x y

omit [MonoidalPreadditive D] in
/-- The unit of `πev(A)` sits in degree `0`, as the unit of `[S, A]_*`.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
theorem evenHomotopyRing_one (A : D) [MonObj A] [IsCommMonObj A] :
    (1 : P.evenHomotopyRing A) = DirectSum.of (P.evenPart A) 0
      ((eqToHom (congrArg (S.sphereObj L) (mul_zero 2)) ▷ 𝟙_ D) ≫
        (GradedMonoid.GOne.one : P.coefficientRing A 0)) :=
  rfl

omit [MonoidalPreadditive D] in
/-- Degenerate case: the even homotopy ring of a zero spectrum is the zero ring.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
theorem evenHomotopyRing_subsingleton_of_isZero (A : D) [MonObj A] [IsCommMonObj A]
    (hA : Limits.IsZero A) : Subsingleton (P.evenHomotopyRing A) :=
  ⟨fun _ _ => DFinsupp.ext fun _ => hA.eq_of_tgt _ _⟩

omit [Preadditive D] [MonoidalPreadditive D] in
/-- Functoriality: a map of homotopy ring spectra `f` is multiplicative on `πev`,
`f_*(x · y) = f_*x · f_*y` on homogeneous elements.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
theorem evenMul_comp {A A' : D} [MonObj A] [MonObj A'] (f : A ⟶ A') [IsMonHom f] {m n : ℤ}
    (x : P.evenPart A m) (y : P.evenPart A n) :
    P.evenMul A x y ≫ f = P.evenMul A' (x ≫ f) (y ≫ f) := by
  simp only [evenMul, coeffMul, SymmetricSpherePairingData.gradedSmash, Category.assoc,
    IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]

end Coefficients

section Pentagon

open SymmetricSpectrum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {W : MorphismProperty C}

/-- The edges `((ab)c)d → (ab)(cd)` and `(ab)(cd) → a(b(cd))` of `Ω` meet at `(ab)(cd)`.
Catalogue: ht-con-pentagon-obstruction-to-rigidifying-a-homotopy-ring-spectrum. -/
theorem pentagon_vertex_ab_cd {E : C} (A : PentagonInput W E) :
    (A.i₁ ▷ _) ≫ pentagonObstruction A 3 = (A.i₀ ▷ _) ≫ pentagonObstruction A 4 := by
  show (A.i₁ ▷ _) ≫ (A.cyl ◁ ((A.mul ▷ E) ▷ E)) ≫ A.homotopy =
    (A.i₀ ▷ _) ≫ (A.cyl ◁ ((α_ (E ⊗ E) E E).hom ≫ ((E ⊗ E) ◁ A.mul))) ≫ A.homotopy
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    A.homotopy_one, A.homotopy_zero, MonoidalCategory.leftUnitor_naturality_assoc,
    associator_naturality_left_assoc]

/-- The edges `((ab)c)d → (a(bc))d` and `(a(bc))d → a((bc)d)` of `Ω` meet at `(a(bc))d`.
Catalogue: ht-con-pentagon-obstruction-to-rigidifying-a-homotopy-ring-spectrum. -/
theorem pentagon_vertex_a_bc_d {E : C} (A : PentagonInput W E) :
    (A.i₁ ▷ _) ≫ pentagonObstruction A 0 = (A.i₀ ▷ _) ≫ pentagonObstruction A 1 := by
  show (A.i₁ ▷ _) ≫ (α_ _ _ _).inv ≫ (A.homotopy ▷ E) ≫ A.mul =
    (A.i₀ ▷ _) ≫ (A.cyl ◁ ((α_ E E E).hom ▷ E ≫ (E ◁ A.mul) ▷ E)) ≫ A.homotopy
  have h : (A.i₁ ▷ _) ▷ E ≫ A.homotopy ▷ E =
      ((λ_ _).hom ≫ (α_ E E E).hom ≫ (E ◁ A.mul) ≫ A.mul) ▷ E := by
    rw [← comp_whiskerRight, A.homotopy_one]
  rw [associator_inv_naturality_left_assoc, reassoc_of% h]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    A.homotopy_zero, MonoidalCategory.leftUnitor_naturality_assoc, comp_whiskerRight,
    leftUnitor_whiskerRight, Iso.inv_hom_id_assoc]

/-- The pentagon input of a strictly associative `µ̄` with the constant homotopy
`H = µ̄ ∘ (µ̄ ∧ E) ∘ (p ∧ E^{∧3})` on a given cylinder. -/
@[simps]
def pentagonInputOfAssoc {E : C} (cyl : C) (i₀ i₁ : 𝟙_ C ⟶ cyl) (p : cyl ⟶ 𝟙_ C)
    (h₀ : i₀ ≫ p = 𝟙 _) (h₁ : i₁ ≫ p = 𝟙 _) (hp : W p) (mul : E ⊗ E ⟶ E)
    (assoc : (mul ▷ E) ≫ mul = (α_ E E E).hom ≫ (E ◁ mul) ≫ mul) : PentagonInput W E where
  cyl := cyl
  i₀ := i₀
  i₁ := i₁
  proj := p
  i₀_proj := h₀
  i₁_proj := h₁
  proj_mem := hp
  mul := mul
  homotopy := (p ▷ _) ≫ (λ_ _).hom ≫ (mul ▷ E) ≫ mul
  homotopy_zero := by rw [← comp_whiskerRight_assoc, h₀, id_whiskerRight, Category.id_comp]
  homotopy_one := by rw [← comp_whiskerRight_assoc, h₁, id_whiskerRight, Category.id_comp, assoc]

/-- Degenerate case: for a strictly associative `µ̄` with the constant homotopy, each of the five
edges of `Ω` is constant in the cylinder coordinate (factors through `p ∧ E^{∧4}`).
Catalogue: ht-con-pentagon-obstruction-to-rigidifying-a-homotopy-ring-spectrum. -/
theorem pentagonObstruction_ofAssoc {E : C} (cyl : C) (i₀ i₁ : 𝟙_ C ⟶ cyl) (p : cyl ⟶ 𝟙_ C)
    (h₀ : i₀ ≫ p = 𝟙 _) (h₁ : i₁ ≫ p = 𝟙 _) (hp : W p) (mul : E ⊗ E ⟶ E)
    (assoc : (mul ▷ E) ≫ mul = (α_ E E E).hom ≫ (E ◁ mul) ≫ mul) (j : Fin 5) :
    ∃ g, pentagonObstruction (pentagonInputOfAssoc cyl i₀ i₁ p h₀ h₁ hp mul assoc) j =
      (p ▷ _) ≫ g := by
  set K : 𝟙_ C ⊗ ((E ⊗ E) ⊗ E) ⟶ E := (λ_ _).hom ≫ (mul ▷ E) ≫ mul
  fin_cases j
  · exact ⟨(α_ _ _ _).inv ≫ (K ▷ E) ≫ mul, by
      show (α_ _ _ _).inv ≫ (((p ▷ _) ≫ K) ▷ E) ≫ mul = _
      rw [comp_whiskerRight, Category.assoc, associator_inv_naturality_left_assoc]⟩
  · exact ⟨_, whisker_exchange_assoc _ _ _⟩
  · refine ⟨(𝟙_ C ◁ ((α_ E E E).hom ▷ E ≫ (α_ E (E ⊗ E) E).hom)) ≫ (α_ _ _ _).inv ≫
      ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ (E ◁ K) ≫ mul, ?_⟩
    show (cyl ◁ _) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
      (E ◁ ((p ▷ _) ≫ K)) ≫ mul = _
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
      ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  · exact ⟨_, whisker_exchange_assoc _ _ _⟩
  · exact ⟨_, whisker_exchange_assoc _ _ _⟩

omit [BraidedCategory C] in
/-- If the weak equivalences are monomorphisms, the two ends of the cylinder agree. -/
theorem pentagonInput_i₀_eq_i₁ {E : C} (A : PentagonInput W E)
    (hW : W ≤ MorphismProperty.monomorphisms C) :
    A.i₀ = A.i₁ := by
  have : Mono A.proj := hW _ A.proj_mem
  rw [← cancel_mono A.proj, A.i₀_proj, A.i₁_proj]

omit [BraidedCategory C] in
/-- Non-instance of the two-point cylinder: if the weak equivalences are monomorphisms (for
example the isomorphisms), the projection identifies the two ends, so only a strictly associative
`µ̄` has a pentagon input; a cylinder with two distinct ends over `𝟙` is excluded.
Catalogue: ht-con-pentagon-obstruction-to-rigidifying-a-homotopy-ring-spectrum. -/
theorem pentagonInput_mul_assoc_of_le_monomorphisms {E : C} (A : PentagonInput W E)
    (hW : W ≤ MorphismProperty.monomorphisms C) :
    (A.mul ▷ E) ≫ A.mul = (α_ E E E).hom ≫ (E ◁ A.mul) ≫ A.mul := by
  have h := A.homotopy_zero
  rw [pentagonInput_i₀_eq_i₁ A hW, A.homotopy_one, cancel_epi] at h
  exact h.symm
end Pentagon

section PentagonModel

open SymmetricSpectrum

/-- The homotopy equivalences of `TopCat`, the weak equivalences of the model. -/
def topHomotopyEquivalences : MorphismProperty TopCat.{0} := fun X Y f =>
  ∃ g : Y ⟶ X, (g.hom.comp f.hom).Homotopic (ContinuousMap.id X) ∧
    (f.hom.comp g.hom).Homotopic (ContinuousMap.id Y)

/-- The real line as a space. -/
abbrev realLine : TopCat.{0} := TopCat.of ℝ

/-- The end `t` of the unit interval, `∗ → I`. -/
def intervalEnd (t : unitInterval) : 𝟙_ TopCat.{0} ⟶ TopCat.I :=
  TopCat.ofHom (ContinuousMap.const _ (ULift.up t))

/-- The projection `I → ∗`. -/
def intervalProj : TopCat.I ⟶ 𝟙_ TopCat.{0} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)

/-- The contraction `(s, t) ↦ st` of the unit interval onto `0`. -/
def intervalContraction : ContinuousMap.Homotopy (ContinuousMap.const TopCat.I (ULift.up 0))
    (ContinuousMap.id TopCat.I) where
  toFun q := ULift.up ⟨q.1.1 * q.2.down.1, unitInterval.mul_mem q.1.2 q.2.down.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := ULift.ext _ _ (Subtype.ext (zero_mul _))
  map_one_left x := ULift.ext _ _ (Subtype.ext (one_mul _))

/-- `I → ∗` is a homotopy equivalence. -/
theorem intervalProj_mem : topHomotopyEquivalences intervalProj :=
  ⟨intervalEnd 0, ⟨intervalContraction⟩, by
    have : intervalProj.hom.comp (intervalEnd 0).hom = ContinuousMap.id _ := by ext; rfl
    rw [this]⟩

/-- The midpoint multiplication `µ̄(a, b) = (a + b)/2` on `ℝ` (not associative). -/
def midpoint : realLine ⊗ realLine ⟶ realLine :=
  TopCat.ofHom ⟨fun p : ℝ × ℝ => (p.1 + p.2) / 2, by fun_prop⟩

/-- The straight-line homotopy `(t, a, b, c) ↦ (1 − t)·((ab)c) + t·(a(bc))` for the
midpoint multiplication. -/
def midpointHomotopy : TopCat.I ⊗ ((realLine ⊗ realLine) ⊗ realLine) ⟶ realLine :=
  TopCat.ofHom ⟨fun q : TopCat.I × ((ℝ × ℝ) × ℝ) =>
    (1 - q.1.down.1) * (((q.2.1.1 + q.2.1.2) / 2 + q.2.2) / 2) +
      q.1.down.1 * ((q.2.1.1 + (q.2.1.2 + q.2.2) / 2) / 2), by fun_prop⟩

/-- Model: the pentagon input of the midpoint multiplication on `ℝ` in `TopCat` (cartesian,
`I₊ ∧ X` read as `I × X`), cylinder the unit interval with its projection to the point (a homotopy
equivalence), and the straight-line associativity homotopy from `((a+b)/2 + c)/2` to
`(a + (b+c)/2)/2`. -/
def midpointPentagonInput : PentagonInput topHomotopyEquivalences realLine where
  cyl := TopCat.I
  i₀ := intervalEnd 0
  i₁ := intervalEnd 1
  proj := intervalProj
  i₀_proj := rfl
  i₁_proj := rfl
  proj_mem := intervalProj_mem
  mul := midpoint
  homotopy := midpointHomotopy
  homotopy_zero := by
    ext ⟨_, ⟨a, b⟩, c⟩
    change (1 - ((0 : unitInterval) : ℝ)) * (((a + b) / 2 + c) / 2) +
      ((0 : unitInterval) : ℝ) * ((a + (b + c) / 2) / 2) = ((a + b) / 2 + c) / 2
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  homotopy_one := by
    ext ⟨_, ⟨a, b⟩, c⟩
    change (1 - ((1 : unitInterval) : ℝ)) * (((a + b) / 2 + c) / 2) +
      ((1 : unitInterval) : ℝ) * ((a + (b + c) / 2) / 2) = (a + (b + c) / 2) / 2
    simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]

/-- The model's homotopy is not constant: at `(a, b, c) = (0, 0, 1)` it runs from `1/2` to `1/4`.
Catalogue: ht-con-pentagon-obstruction-to-rigidifying-a-homotopy-ring-spectrum. -/
theorem midpointPentagonInput_ends_ne :
    (midpointPentagonInput.i₀ ▷ _) ≫ midpointPentagonInput.homotopy ≠
      (midpointPentagonInput.i₁ ▷ _) ≫ midpointPentagonInput.homotopy := by
  intro h
  rw [midpointPentagonInput.homotopy_zero, midpointPentagonInput.homotopy_one] at h
  have : (((0 : ℝ) + 0) / 2 + 1) / 2 = (0 + (0 + 1) / 2) / 2 :=
    congrArg (fun f => f.hom (PUnit.unit, ((0, 0), 1))) h
  norm_num at this
end PentagonModel

section MFixed

open SymmetricSpectrum

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} (P : LevelSetting S)

/-- Characterisation: a class is in `(π̂_k X)^{(0)}` exactly when every injection fixes it.
Catalogue: ht-con-graded-ring-of-m-fixed-naive-homotopy-classes-of-a-symmetric. -/
theorem mem_mFixed (k : ℤ) (X : C) (x : (P.homotopy k X).naive) :
    x ∈ P.mFixed k X ↔ ∀ f, (P.action k X).ρ f x = x := by
  simp only [LevelSetting.mFixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_coe, id_eq, sub_eq_zero, Subtype.forall]

/-- Degenerate case: if `M` acts trivially on `π̂_k X`, every class is `M`-fixed.
Catalogue: ht-con-graded-ring-of-m-fixed-naive-homotopy-classes-of-a-symmetric. -/
theorem mFixed_eq_top_of_trivial (k : ℤ) (X : C) (h : ∀ f, (P.action k X).ρ f = LinearMap.id) :
    P.mFixed k X = ⊤ := by
  simp only [LevelSetting.mFixed, h, sub_self, LinearMap.ker_zero, iInf_top]

/-- Degenerate case: if `π̂_k X = 0`, the `M`-fixed part is `0`.
Catalogue: ht-con-graded-ring-of-m-fixed-naive-homotopy-classes-of-a-symmetric. -/
theorem mFixed_eq_bot_of_subsingleton (k : ℤ) (X : C) [Subsingleton (P.homotopy k X).naive] :
    P.mFixed k X = ⊥ :=
  Subsingleton.elim _ _

end MFixed

section Intertwining

/-- The action `[g] ↦ [χ_{n,m} ∘ g]` of the shuffle on `π_{d+2}(X_{n+m})`. -/
def chiAct (X : SymmetricSpectrum.{u}) (n m d : ℕ)
    (x : HomotopyGroup (Fin (d + 2)) (X.X (n + m)) (X.base (n + m))) :
    HomotopyGroup (Fin (d + 2)) (X.X (n + m)) (X.base (n + m)) :=
  let e := X.act (n + m) (Equiv.Perm.blockShuffle n m)
  Quotient.map (fun p : GenLoop (Fin (d + 2)) (X.X (n + m)) (X.base (n + m)) =>
      (⟨(ContinuousMap.mk e e.continuous).comp p.1, fun t ht =>
        (congrArg e (p.2 t ht)).trans (X.act_base _ _)⟩ :
          GenLoop (Fin (d + 2)) (X.X (n + m)) (X.base (n + m))))
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h _) x

/-- Sign: `τ_{1,1}[f] = −[χ_{1,1} ∘ f]`, the sign `(−1)^{mn}` being `−1`.
Catalogue: ht-con-intertwining-isomorphism-m-n. -/
theorem intertwining_one_one (X : SymmetricSpectrum.{u}) (d : ℕ)
    (x : HomotopyGroup (Fin (d + 2)) (X.X (1 + 1)) (X.base (1 + 1))) :
    SymmetricSpectrum.intertwining X 1 1 d x = (chiAct X 1 1 d x)⁻¹ := by
  change chiAct X 1 1 d x ^ ((-1 : ℤ) ^ (1 * 1)) = _
  rw [show ((-1 : ℤ) ^ (1 * 1)) = -1 by norm_num, zpow_neg_one]

/-- Degenerate case `m = 0`: `χ_{n,0} = 1` and `(−1)^0 = 1`, so `τ_{0,n}` is the identity.
Catalogue: ht-con-intertwining-isomorphism-m-n. -/
theorem intertwining_zero (X : SymmetricSpectrum.{u}) (n d : ℕ)
    (x : HomotopyGroup (Fin (d + 2)) (X.X (n + 0)) (X.base (n + 0))) :
    SymmetricSpectrum.intertwining X n 0 d x = x := by
  have hχ : Equiv.Perm.blockShuffle n 0 = 1 := Equiv.ext fun ⟨k, hk⟩ => by
    rw [Fin.ext_iff]
    simp only [Nat.add_zero, Equiv.Perm.blockShuffle, Equiv.trans_apply,
      finAddFlip_apply_mk_left (show k < n by omega), zero_add, finCongr_apply, Fin.cast_mk,
      Equiv.Perm.coe_one, id_eq]
  change chiAct X n 0 d x ^ ((-1 : ℤ) ^ (0 * n)) = x
  rw [zero_mul, pow_zero, zpow_one]
  induction x using Quotient.inductionOn with
  | h p =>
    refine congrArg (fun q => (⟦q⟧ : HomotopyGroup _ _ _)) (GenLoop.ext _ _ fun t => ?_)
    show X.act (n + 0) (Equiv.Perm.blockShuffle n 0) (p t) = p t
    rw [hχ, map_one]
    rfl

end Intertwining

section TCategory

/-- A T-category whose unit at `i` is the basepoint has trivial morphism spaces out of `i`
(the unit is a based map `S⁰ → J(i, i)` and composition is based in the first variable).
Catalogue: ht-def-topologically-enriched-category-2. -/
theorem BasedTopCategory.eq_base_of_id_eq_base (J : BasedTopCategory.{u}) {i j : J.ob}
    (h : J.id i = J.base i i) (f : J.Hom i j) : f = J.base i j := by
  rw [← J.id_comp f, h, J.base_comp]

/-- Composition is based in the second variable: a unit equal to the basepoint at `j` kills all
morphisms into `j`. The proof writes `f = f ∘ id j`, replaces `id j` by the basepoint, and uses
that composing with the basepoint gives the basepoint.
Catalogue: ht-def-topologically-enriched-category-2. -/
theorem BasedTopCategory.eq_base_of_id_eq_base' (J : BasedTopCategory.{u}) {i j : J.ob}
    (h : J.id j = J.base j j) (f : J.Hom i j) : f = J.base i j := by
  rw [← J.comp_id f, h, J.comp_base]

end TCategory

section SigmaR

variable (R : SymmetricRingSpectrum.{u})

/-- Degenerate case: `ΣR(n, m)` is a point when `m < n`.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
theorem sigmaHom_subsingleton {n m : ℕ} (h : m < n) : Subsingleton (R.sigmaHom n m) :=
  ⟨fun x y => by
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound (SymmetricRingSpectrum.SigmaRel.point h _ _)⟩

/-- The basepoint of `R_{m−n}` smashes to the basepoint: `[τ ∧ ∗] = ∗` for every `τ ∈ Σₘ`.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
theorem sigmaHom_mk_base (n m : ℕ) (τ : Equiv.Perm (Fin m)) :
    (Quot.mk _ ⟨τ, R.base _⟩ : R.sigmaHom n m) = R.sigmaBase n m :=
  Quot.sound (SymmetricRingSpectrum.SigmaRel.base τ 1)

/-- Composition through a point space is the basepoint: if `m < n`, `ΣR(m, k) ∘ ΣR(n, m) = ∗`.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
theorem sigmaComp_of_lt {n m k : ℕ} (h : m < n) (x : R.sigmaHom n m) (z : R.sigmaHom m k) :
    R.sigmaComp x z = R.sigmaBase n k := by
  exact dif_neg (by omega)

/-- Composition on representatives is based in the first variable: `[τ ∧ z] ∘ [γ ∧ ∗] = ∗`.
This follows from `μ_base_left`, the multiplication being based in its first variable.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
theorem sigmaCompRep_base_left {n m k : ℕ} (γ : Equiv.Perm (Fin m))
    (z : Σ _ : Equiv.Perm (Fin k), R.R (k - m)) :
    R.sigmaCompRep (n := n) ⟨γ, R.base (m - n)⟩ z = R.sigmaBase n k := by
  by_cases h : n ≤ m ∧ m ≤ k
  · refine (dif_pos h).trans ?_
    simp only [R.μ_base_left]
    exact sigmaHom_mk_base R n k _
  · exact dif_neg h

/-- Composition on representatives is based in the second variable: `[τ ∧ ∗] ∘ [γ ∧ y] = ∗`
(from `µ_base_right`).
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
theorem sigmaCompRep_base_right {n m k : ℕ} (x : Σ _ : Equiv.Perm (Fin m), R.R (m - n))
    (τ : Equiv.Perm (Fin k)) :
    R.sigmaCompRep x ⟨τ, R.base (k - m)⟩ = R.sigmaBase n k := by
  by_cases h : n ≤ m ∧ m ≤ k
  · refine (dif_pos h).trans ?_
    simp only [R.μ_base_right]
    exact sigmaHom_mk_base R n k _
  · exact dif_neg h

/-- The unit of `R₀` cast to `R_{n−n}` is a left unit for `µ`. -/
theorem μ_cast_unit_left {a b : ℕ} (ha : a = 0) (hab : a + b = b) (y : R.R b) :
    R.μ a b b hab (cast (congrArg R.R ha.symm) (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0))) y = y := by
  subst ha
  exact R.μ_unit_left b y

/-- Left unit law on representatives: `[τ ∧ z] ∘ [1 ∧ 1] = [τ ∧ z]` for `n ≤ k` (the identity
`[1 ∧ ι₀(0)]` of `ΣR(n, n)`, and `τ(1 × 1) = τ`).
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
theorem sigmaCompRep_id_left {n k : ℕ} (h : n ≤ k) (z : Σ _ : Equiv.Perm (Fin k), R.R (k - n)) :
    R.sigmaCompRep (n := n) (m := n)
        ⟨1, cast (congrArg R.R (Nat.sub_self n).symm) (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0))⟩ z =
      Quot.mk _ z := by
  refine (dif_pos ⟨le_refl n, h⟩).trans ?_
  obtain ⟨τ, y⟩ := z
  have hp : (finCongr (by omega : n + (k - n) = k)).permCongr
      (Equiv.Perm.blockSum n (k - n) (1, 1)) = 1 := by
    rw [show ((1, 1) : Equiv.Perm (Fin n) × Equiv.Perm (Fin (k - n))) = 1 from rfl, map_one]
    ext i
    simp only [Equiv.permCongr_apply, Equiv.Perm.coe_one, id_eq, Equiv.apply_symm_apply]
  simp only [hp, mul_one, μ_cast_unit_left R (Nat.sub_self n)]
  rfl

end SigmaR

end HomotopyRingSanity
