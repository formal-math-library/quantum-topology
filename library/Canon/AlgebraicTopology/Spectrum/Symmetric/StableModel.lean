import Canon.AlgebraicTopology.Spectrum.Symmetric.Injective
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.FlatObject
import Mathlib.AlgebraicTopology.ModelCategory.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.SymmetricSpectrum

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- The adjunction `Fₙ ⊣ Evₙ`, composite of `Gₙ ⊣ Evₙ` and
`S ⊗ (−) ⊣` forget.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.9.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
noncomputable def freeAdjunction (n : ℕ) :
    free n ⊣ toSymmetricSequence.{u} ⋙ SymmetricSequence.eval PointedSSet.{u} n :=
  (evaluationAdjunctionRight PointedSSet.{u} _).comp (Adjunction.ofIsRightAdjoint _)

/-- The based map `S¹ → Yₙ₊₁`, `t ↦ σₙ(v, t)`, of a vertex `v` of `Yₙ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.9.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
noncomputable def suspensionLoop (Y : SymmetricSpectrum.{u}) (n : ℕ)
    (v : 𝟙_ SSet.{u} ⟶ Y.X n) : PointedSSet.circle.{u} ⟶ (ev (n + 1)).obj Y :=
  Under.homMk (pushout.desc (lift (toUnit _ ≫ v) (𝟙 _) ≫ Y.σ n) (Y.base (n + 1)) (by
      have e : (SSet.boundary.{u} 1).ι ≫ lift (toUnit _ ≫ v) (𝟙 _) =
          lift (toUnit _ ≫ v) (𝟙 _) ≫ (Y.X n ◁ (SSet.boundary.{u} 1).ι) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp only [comp_lift, comp_toUnit_assoc, Category.comp_id, lift_fst, lift_snd,
            lift_whiskerLeft, Category.id_comp]
      refine (Category.assoc _ _ _).symm.trans ((e =≫ Y.σ n).trans ?_)
      simp only [Category.assoc, Y.σ_boundary, comp_toUnit_assoc]
      rfl))
    (pushout.inr_desc _ _ _)

/-- The map `λₙ : Fₙ₊₁S¹ → FₙS⁰` (`λ₀ = λ : F₁S¹ → F₀S⁰ = S`), adjoint to
`t ↦ σₙ(η(1), t)`; its mapping cylinder `MappingCylinder (lambdaMap n)` gives
`λₙ = rₙ ∘ cₙ` (`retraction ∘ incl`).
`λₙ` is given by its representing property (the form of Schwede and of Mandell–May–Schwede–Shipley),
not formed as `λ ∧ FₙS⁰`: the library has no smash product of maps. Precomposition with `λₙ` sends
`ŷ : FₙS⁰ → Y`, adjunct to a vertex `y` of `Yₙ`, to the adjunct of `t ↦ σₙ(y, t)`, the adjoint of
the structure map. The structure maps here are right-handed, `σₙ : Xₙ × Δ[1] → Xₙ₊₁` (the circle
on the right), while the print smashes `λ` on the left of `FₙS⁰`.
Not claimed: `λₙ = λ ∧ FₙS⁰` under an isomorphism `F₁S¹ ∧ FₙS⁰ ≅ Fₙ₊₁S¹`; the two readings are
expected to differ by the block shuffle automorphism `χ₁,ₙ` of `Fₙ₊₁S¹`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.9.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
noncomputable def lambdaMap (n : ℕ) :
    (free (n + 1)).obj PointedSSet.circle.{u} ⟶ (free n).obj ((ev 0).obj sphereSpectrum.{u}) :=
  ((freeAdjunction (n + 1)).homEquiv _ _).symm (suspensionLoop _ n
    (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫
      ((freeAdjunction n).unit.app ((ev 0).obj sphereSpectrum.{u})).right))

/-- `g : P → Q` is the pushout-product `c □ i` of `c : X → Y` with `i : K → L`:
`Q = Y ∧ L₊` (by `t`), `P = X ∧ L₊ ∪_{X ∧ K₊} Y ∧ K₊` (by `a`, `b`), and `g` restricts to
`c ∧ L₊`, `Y ∧ i₊`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.9.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
structure HalfSmashPushoutProduct {X Y P Q : SymmetricSpectrum.{u}} (c : X ⟶ Y) {K L : SSet.{u}}
    (i : K ⟶ L) (g : P ⟶ Q) where
  /-- The half-smash map `Y ∧ L₊ → Q` exhibiting `Q` as `Y ∧ L₊`. -/
  t : HalfSmashHom Y L Q
  /-- `Q` is universal: every half-smash map `Y ∧ L₊ → Z` factors uniquely through `t`. -/
  t_univ (Z : SymmetricSpectrum.{u}) (s : HalfSmashHom Y L Z) : ∃! m : Q ⟶ Z, t.comp m = s
  /-- The half-smash map `X ∧ L₊ → P`, one leg of the pushout square. -/
  a : HalfSmashHom X L P
  /-- The half-smash map `Y ∧ K₊ → P`, the other leg of the pushout square. -/
  b : HalfSmashHom Y K P
  /-- The pushout square commutes: `a` and `b` agree on `X ∧ K₊` (along `X ∧ i₊`, `c ∧ K₊`). -/
  w (n : ℕ) : (X.X n ◁ i) ≫ a.app n = (Hom.app c n ▷ K) ≫ b.app n
  /-- `P` is the pushout: every commuting pair out of `X ∧ L₊`, `Y ∧ K₊` factors uniquely. -/
  univ (Z : SymmetricSpectrum.{u}) (a' : HalfSmashHom X L Z) (b' : HalfSmashHom Y K Z)
    (h : ∀ n, (X.X n ◁ i) ≫ a'.app n = (Hom.app c n ▷ K) ≫ b'.app n) :
    ∃! m : P ⟶ Z, a.comp m = a' ∧ b.comp m = b'
  /-- `g` restricts to `c ∧ L₊` on `X ∧ L₊`. -/
  fac_a (n : ℕ) : a.app n ≫ Hom.app g n = (Hom.app c n ▷ L) ≫ t.app n
  /-- `g` restricts to `Y ∧ i₊` on `Y ∧ K₊`. -/
  fac_b (n : ℕ) : b.app n ≫ Hom.app g n = (Y.X n ◁ i) ≫ t.app n

/-- The set `J = FIΛ ∪ K`, `K = ⋃ₙ cₙ □ I∂`: the maps `Fₘ(Λᵏ[r]₊ → Δ[r]₊)` and the
pushout-products of a cylinder inclusion `cₙ : Fₙ₊₁S¹ → Cλₙ` with a boundary inclusion
`∂Δ[r] → Δ[r]`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.9.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
def generatingAcyclicCofibrations : MorphismProperty SymmetricSpectrum.{u} :=
  freeProlongation PointedSSet.hornInclusions ⊔ fun _ _ g => ∃ (n r : ℕ)
    (M : MappingCylinder (lambdaMap n)), Nonempty (HalfSmashPushoutProduct M.incl ∂Δ[r].ι g)

/-- The unit `S¹ → (F₁S¹)₁`, read on `Δ[1] → S¹`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 24, prose (inside the proof of
Theorem 3.1.11).
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
noncomputable def circleUnit : Δ[1] ⟶ ((free 1).obj PointedSSet.circle.{u}).X 1 :=
  pushout.inl _ _ ≫ ((freeAdjunction 1).unit.app PointedSSet.circle.{u}).right

/-- `Rf : RY → RZ` for chosen function spectra `RY = Hom_S(F₁S¹, Y)`, the lift of
`f ∘ ev`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 24, prose (inside the proof of
Theorem 3.1.11).
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
noncomputable def shiftMap (R : ∀ Y, FunctionSpectrum ((free 1).obj PointedSSet.circle.{u}) Y)
    {Y Z : SymmetricSpectrum.{u}} (f : Y ⟶ Z) : (R Y).obj ⟶ (R Z).obj :=
  (R Z).lift ((R Y).ev.comp f)

/-- The iterates `R⁰X = X`, `Rⁿ⁺¹X = R(RⁿX)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 24, prose (inside the proof of
Theorem 3.1.11).
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
def shiftIter (R : ∀ Y, FunctionSpectrum ((free 1).obj PointedSSet.circle.{u}) Y)
    (X : SymmetricSpectrum.{u}) (n : ℕ) : SymmetricSpectrum.{u} :=
  Nat.rec X (fun _ Y => (R Y).obj) n

/-- The bonding maps `Rⁿ(λ*) : RⁿX → Rⁿ⁺¹X`, `λ*_X` then `R(Rⁿ⁻¹(λ*))`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 24, prose (inside the proof of
Theorem 3.1.11).
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
noncomputable def shiftBond (R : ∀ Y, FunctionSpectrum ((free 1).obj PointedSSet.circle.{u}) Y)
    (l : ∀ Y, Y ⟶ (R Y).obj) (X : SymmetricSpectrum.{u}) :
    ∀ n, shiftIter R X n ⟶ shiftIter R X (n + 1) := fun n =>
  Nat.rec (motive := fun n => shiftIter R X n ⟶ shiftIter R X (n + 1)) (l X)
    (fun _ b => shiftMap R b) n

/-- The class `M` of monomorphisms of symmetric sequences (levelwise on simplicial sets).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.3.6.
Catalogue: ht-def-s-cofibration-s-cofibrant-spectrum-and-s-fibration. -/
def sequenceMonomorphisms : MorphismProperty (SymmetricSequence PointedSSet.{u}) :=
  fun _ _ f => ∀ a, Mono (f.app a).right

/-- `S`-cofibrations: the `S ⊗ M`-cofibrations, maps with the left lifting property against every
map having the right lifting property against all `S ⊗ f`, `f ∈ M`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.3.6.
Catalogue: ht-def-s-cofibration-s-cofibrant-spectrum-and-s-fibration. -/
def sCofibrations : MorphismProperty SymmetricSpectrum.{u} :=
  (sequenceMonomorphisms.map freeSModule).rlp.llp

/-- `X` is `S`-cofibrant if `∗ → X` is an `S`-cofibration.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.3.6.
Catalogue: ht-def-s-cofibration-s-cofibrant-spectrum-and-s-fibration. -/
def IsSCofibrant (X : SymmetricSpectrum.{u}) : Prop := sCofibrations (fromTrivial X)

/-- `S`-fibrations: the right lifting property against `S`-cofibrations that are stable
equivalences.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.3.6.
Catalogue: ht-def-s-cofibration-s-cofibrant-spectrum-and-s-fibration. -/
def sFibrations : MorphismProperty SymmetricSpectrum.{u} :=
  (sCofibrations ⊓ fun _ _ f => IsStableEquivalence f).rlp

end SSet.SymmetricSpectrum

namespace SSet.SymmetricSpectrum

/-- The stable equivalences as a `MorphismProperty` (notation plumbing).
See more: Schwede, Symmetric spectra, p. 239, prose (introduced in the discussion after Theorem 3.1).
Catalogue: ht-con-full-subcategory-of-flat-objects-in-the-stable-homotopy-cate. -/
private abbrev stableEq : MorphismProperty SymmetricSpectrum.{u} :=
  fun _ _ f => IsStableEquivalence f

/-- The stable homotopy category `SHC = Sp^Σ[st.eq.⁻¹]`, with `γ = MorphismProperty.Q _`.
See more: Schwede, Symmetric spectra, p. 239, prose (introduced in the discussion after Theorem 3.1).
Catalogue: ht-con-full-subcategory-of-flat-objects-in-the-stable-homotopy-cate. -/
abbrev StableHomotopyCategory := stableEq.{u}.Localization

/-- The objects `γA` of `SHC` with `A` flat.
See more: Schwede, Symmetric spectra, p. 239, prose (introduced in the discussion after Theorem 3.1).
Catalogue: ht-con-full-subcategory-of-flat-objects-in-the-stable-homotopy-cate. -/
def flatObjects : ObjectProperty StableHomotopyCategory.{u} := fun Y =>
  ∃ A, IsFlat A ∧ stableEq.Q.obj A = Y

/-- `SHC^♭`: the full subcategory of `SHC` on the images of flat symmetric spectra.
See more: Schwede, Symmetric spectra, p. 239, prose (introduced in the discussion after Theorem 3.1).
Catalogue: ht-con-full-subcategory-of-flat-objects-in-the-stable-homotopy-cate. -/
abbrev FlatStableHomotopyCategory := flatObjects.{u}.FullSubcategory

/-- `Sp^♭`: the full subcategory of `Sp^Σ` on the flat symmetric spectra.
See more: Schwede, Symmetric spectra, p. 239, prose (introduced in the discussion after Theorem 3.1).
Catalogue: ht-con-symmetric-monoidal-subcategory-of-flat-symmetric-spectra-and. -/
abbrev FlatSymmetricSpectrum := IsFlat.{u}.FullSubcategory

/-- `γ^♭ : Sp^♭ → SHC^♭`, the restriction of `γ` to flat spectra.
See more: Schwede, Symmetric spectra, p. 239, prose (introduced in the discussion after Theorem 3.1).
Catalogue: ht-con-symmetric-monoidal-subcategory-of-flat-symmetric-spectra-and. -/
noncomputable def flatLocalization : FlatSymmetricSpectrum.{u} ⥤ FlatStableHomotopyCategory.{u} :=
  flatObjects.lift (IsFlat.ι ⋙ stableEq.Q) fun A => ⟨A.obj, A.property, rfl⟩

end SSet.SymmetricSpectrum
