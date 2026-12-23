import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct
import Canon.Lemmas.FoundationalLemmas.SphereSequence.Multiplication
import Mathlib.SetTheory.Cardinal.NatCard

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet.SymmetricSpectrum.Sanity

/-- The one-point symmetric spectrum `∗`, every level the point. -/
def pt : SymmetricSpectrum.{u} where
  X _ := 𝟙_ SSet.{u}
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := toUnit_unique _ _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- `Ev₀ S = S⁰`: the level-`0` space of the sphere spectrum has exactly two vertices.
Catalogue: ht-def-evaluation-functor-2. -/
theorem ev_zero_sphereSpectrum_card :
    Nat.card (((ev 0).obj sphereSpectrum.{u}).right.obj (op (SimplexCategory.mk 0))) = 2 := by
  have : Unique (OpenCube.{u} 0 (op (SimplexCategory.mk 0))) :=
    ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun v => Subtype.ext (funext fun i => i.elim0)⟩
  change Nat.card (Option (OpenCube.{u} 0 (op (SimplexCategory.mk 0)))) = 2
  rw [Finite.card_option, Nat.card_unique]

/-- `Evₙ` is evaluation at `n` of the underlying symmetric sequence, basepoint included.
Catalogue: ht-def-evaluation-functor-2. -/
theorem ev_iso_eval (n : ℕ) :
    Nonempty (ev.{u} n ≅ toSymmetricSequence ⋙ SymmetricSequence.eval PointedSSet.{u} n) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Under.UnderMorphism.ext rfl)⟩

/-- The underlying symmetric sequence keeps the `Σₙ`-action: `γ ∈ Σₙ` acts on `Xₙ` as in `X`.
Catalogue: ht-def-free-s-module-functor. -/
theorem toSymmetricSequence_map_perm (X : SymmetricSpectrum.{u}) (n : ℕ)
    (γ : Equiv.Perm (Fin n)) :
    (toSymmetricSequence.obj X).map (γ : (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩) =
      Under.homMk (X.act n γ).hom (X.act_base n γ) :=
  Under.UnderMorphism.ext (by
    simp only [toSymmetricSequence, Under.homMk_right, eqToHom_refl, Category.comp_id,
      finCongr_refl, Equiv.trans_refl])

/-- `Fₙ = S ⊗ Gₙ` is left adjoint to `Evₙ` (HSS Definition 2.2.5).
Catalogue: ht-def-free-symmetric-spectrum-functor. -/
theorem free_adjunction (n : ℕ) [toSymmetricSequence.{u}.IsRightAdjoint] :
    Nonempty (free.{u} n ⊣ ev n) :=
  ⟨((evaluationAdjunctionRight PointedSSet.{u} (⟨n⟩ : PermutationCategory)).comp
    (Adjunction.ofIsRightAdjoint toSymmetricSequence)).ofNatIsoRight
      (Classical.choice (ev_iso_eval.{u} n)).symm⟩

/-- `Fₙ(∗)` is initial: a map out of the free spectrum on the point is unique.
Catalogue: ht-def-free-symmetric-spectrum-functor. -/
theorem free_point_hom_subsingleton (n : ℕ) [toSymmetricSequence.{u}.IsRightAdjoint]
    (X : SymmetricSpectrum.{u}) :
    Subsingleton ((free n).obj (Under.mk (𝟙 (𝟙_ SSet.{u}))) ⟶ X) := by
  obtain ⟨adj⟩ := free_adjunction.{u} n
  refine ⟨fun f g => (adj.homEquiv _ _).injective (Under.UnderMorphism.ext ?_)⟩
  have hf := Under.w (adj.homEquiv _ _ f)
  have hg := Under.w (adj.homEquiv _ _ g)
  simp only [Under.mk_hom, Category.id_comp] at hf hg
  rw [hf, hg]

/-- Right unit law on the `(p, 0)` summand: `Sᵖ → Sᵖ ∧ S⁰ → (S ⊗ S)ₚ → Sₚ`, `x ↦ m(x ∧ 1)`, is
the identity.
Catalogue: ht-con-the-sphere-symmetric-sequence-is-a-monoid-under-smash-produc. -/
theorem sphereMul_rightUnit (p : ℕ) :
    lift (𝟙 (sphereLevel.{u} p)) (toUnit _ ≫ sphereLevelι₀) ≫ pushout.inl _ _ ≫
      (((tensor PermutationCategory).lanUnit.app (SymmetricSequence.externalSmash.obj
        (sphereSequence.{u}, sphereSequence.{u}))).app (⟨p⟩, ⟨0⟩) ≫
          sphereMul.app ⟨p + 0⟩).right = 𝟙 _ := by
  have hfac : ((tensor PermutationCategory).lanUnit.app (SymmetricSequence.externalSmash.obj
      (sphereSequence.{u}, sphereSequence.{u}))).app (⟨p⟩, ⟨0⟩) ≫ sphereMul.app ⟨p + 0⟩ =
        sphereMulExternal.app (⟨p⟩, ⟨0⟩) :=
    Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ _
  have hρ : lift (𝟙 (sphereLevel.{u} p)) (toUnit _) = (ρ_ (sphereLevel.{u} p)).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, rightUnitor_inv_fst]
    · simp only [lift_snd, rightUnitor_inv_snd]
  have hu : (sphereLevel.{u} p ◁ sphereLevelι₀) ≫ sphereLevelμ p 0 (p + 0) rfl =
      (ρ_ (sphereLevel.{u} p)).hom :=
    SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_unit_right p
  have h3 : lift (𝟙 (sphereLevel.{u} p)) (toUnit _ ≫ sphereLevelι₀) ≫
      sphereLevelμ p 0 (p + 0) rfl = 𝟙 _ := by
    rw [← lift_whiskerLeft, hρ, Category.assoc, hu, Iso.inv_hom_id]
  rw [hfac]
  exact (whisker_eq _ (pushout.inl_desc _ _ _)).trans h3

/-- On level `0` the unit `G₀(S⁰)₀ = S⁰ → S₀ = S⁰` is an isomorphism (`Σ₀` is trivial).
Catalogue: ht-con-the-sphere-symmetric-sequence-is-a-monoid-under-smash-produc. -/
theorem sphereUnit_app_zero_isIso : IsIso (sphereUnit.{u}.app ⟨0⟩) := by
  have h : (evaluationAdjunctionRight PointedSSet.{u} (⟨0⟩ : PermutationCategory)).homEquiv _ _
      sphereUnit = 𝟙 _ :=
    Equiv.apply_symm_apply _ _
  simp only [evaluationAdjunctionRight, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk] at h
  refine ⟨_, Sigma.hom_ext _ _ fun e => ?_, h⟩
  obtain rfl : e = 𝟙 _ := Equiv.ext fun i => i.elim0
  exact (Category.assoc _ _ _).symm.trans
    ((h =≫ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Schwede (5.2): `f ↦ f ∘ i` is a bijection `Sp^Σ(X ∧ Y, Z) → Bimor((X, Y), Z)`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem smash_universal (X Y : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable]
    (Z : SymmetricSpectrum.{u}) :
    Function.Bijective fun f : smash X Y ⟶ Z => Bimorphism.comp (smashBimorphism X Y) f := by
  have h : (fun f : smash X Y ⟶ Z => Bimorphism.comp (smashBimorphism X Y) f) =
      ⇑((bimorphisms X Y).corepresentableBy.homEquiv (Y := Z)) :=
    funext fun f => ((bimorphisms X Y).corepresentableBy.homEquiv_eq f).symm
  rw [h]
  exact Equiv.bijective _

/-- `X ∧ ∗` is initial: every bimorphism `(X, ∗) → Z` is the constant one.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem smash_pt_hom_subsingleton (X : SymmetricSpectrum.{u})
    [(bimorphisms X pt.{u}).IsCorepresentable] (Z : SymmetricSpectrum.{u}) :
    Subsingleton (smash X pt.{u} ⟶ Z) := by
  have hb : ∀ b b' : Bimorphism X pt.{u} Z, b = b' := by
    rintro ⟨b, -, hb, -, -, -⟩ ⟨b', -, hb', -, -, -⟩
    congr 1
    funext p q k h
    have e1 : b p q k h = toUnit _ ≫ Z.base k := (Category.id_comp _).symm.trans
      ((eq_whisker (MonoidalCategory.whiskerLeft_id (X.X p) (pt.{u}.X q)).symm _).trans
        (hb p q k h))
    have e2 : b' p q k h = toUnit _ ≫ Z.base k := (Category.id_comp _).symm.trans
      ((eq_whisker (MonoidalCategory.whiskerLeft_id (X.X p) (pt.{u}.X q)).symm _).trans
        (hb' p q k h))
    rw [e1, e2]
  exact ⟨fun f g => (smash_universal X pt Z).1 (hb _ _)⟩

/-- (5.2) through Mathlib's corepresentation: the chosen bijection
`Sp^Σ(X ∧ Y, Z) ≃ Bimor((X, Y), Z)` sends `f` to `f ∘ i = (smashBimorphism X Y).comp f`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem smash_homEquiv (X Y : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable]
    {Z : SymmetricSpectrum.{u}} (f : smash X Y ⟶ Z) :
    (bimorphisms X Y).corepresentableBy.homEquiv f = (smashBimorphism X Y).comp f :=
  (bimorphisms X Y).corepresentableBy.homEquiv_eq f

/-- The permutation `1 × χ_{1,q}` of diagram (5.1) uses Schwede's `χ_{1,q}` (1.4), `0 ↦ q`,
`i ↦ i - 1` (counting from `0`).
That Bimorphism.σ_left uses this permutation is read in Ring.lean; it is not proved here.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem blockShuffleTo_one_val (q : ℕ) (i : Fin (q + 1)) :
    (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) i : ℕ) =
      if (i : ℕ) < 1 then i + q else i - 1 := by
  obtain ⟨i, hi⟩ := i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.Perm.blockShuffle, Equiv.trans_apply, Fin.cast_mk]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Nat.add_comm _ _
  · rw [finAddFlip_apply_mk_right (not_lt.1 h) (by omega)]

/-- At `q = 2`: `χ_{1,2}` sends `0 ↦ 2`, while its inverse sends `0 ↦ 1`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem blockShuffleTo_one_two :
    Equiv.Perm.blockShuffleTo 1 2 3 (Nat.add_comm 1 2) 0 = 2 ∧
      (Equiv.Perm.blockShuffleTo 1 2 3 (Nat.add_comm 1 2))⁻¹ 0 = 1 := by
  decide

/-- Edge `q = 0`: `χ_{1,0}` is the identity of `Σ₁`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem blockShuffleTo_one_zero : Equiv.Perm.blockShuffleTo 1 0 1 (Nat.add_comm 1 0) = 1 := by
  decide

/-- A bimorphism is determined by its components `b_{p,q} : Xₚ ∧ Y_q → Z_{p+q}` at `k = p + q`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem bimorphism_ext_add {X Y Z : SymmetricSpectrum.{u}} (b b' : Bimorphism X Y Z)
    (h : ∀ p q, b.b p q (p + q) rfl = b'.b p q (p + q) rfl) : b = b' := by
  obtain ⟨b, _, _, _, _, _⟩ := b
  obtain ⟨b', _, _, _, _, _⟩ := b'
  congr 1
  funext p q k hk
  subst hk
  exact h p q

/-- The constant bimorphism `(X, ∗) → Z`, every component the basepoint.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
def constBimorphism (X Z : SymmetricSpectrum.{u}) : Bimorphism X pt.{u} Z where
  b p q k _ := toUnit _ ≫ Z.base k
  base_left _ _ _ _ := by rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  base_right _ _ _ _ := by rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  equivariant _ _ k _ _ _ := by
    rw [Category.assoc, Z.act_base, ← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  σ_right p q := by
    rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _), comp_whiskerRight,
      Category.assoc, Z.σ_base, ← Category.assoc, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  σ_left p q := by
    rw [comp_whiskerRight, Category.assoc, Z.σ_base, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    simp only [Category.assoc, Z.act_base]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (toUnit _)]

/-- Every bimorphism `(X, ∗) → Z` is the constant one.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem bimorphism_pt_eq {X Z : SymmetricSpectrum.{u}} (b : Bimorphism X pt.{u} Z) :
    b = constBimorphism X Z := by
  obtain ⟨b, -, hb, -, -, -⟩ := b
  unfold constBimorphism
  congr 1
  funext p q k h
  exact (Category.id_comp _).symm.trans
    ((eq_whisker (MonoidalCategory.whiskerLeft_id (X.X p) (pt.{u}.X q)).symm _).trans (hb p q k h))

/-- The basepoint map `∗ → Z`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
def fromPt (Z : SymmetricSpectrum.{u}) : pt.{u} ⟶ Z where
  app n := Z.base n
  base _ := Category.id_comp _
  act n γ := (Category.id_comp _).trans (Z.act_base n γ).symm
  σ n := (Z.σ_base n).symm

/-- The basepoint map is the only map `∗ → Z`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem pt_hom_eq {Z : SymmetricSpectrum.{u}} (f : pt.{u} ⟶ Z) : f = fromPt Z :=
  Hom.ext (funext fun n => (Category.id_comp _).symm.trans (f.base n))

/-- `∗` corepresents `Bimor((X, ∗), −)`, both sides being one point.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
def ptCorepresentableBy (X : SymmetricSpectrum.{u}) :
    (bimorphisms X pt.{u}).CorepresentableBy pt.{u} where
  homEquiv {Z} :=
    { toFun := fun _ => constBimorphism X Z
      invFun := fun _ => fromPt Z
      left_inv := fun f => (pt_hom_eq f).symm
      right_inv := fun b => (bimorphism_pt_eq b).symm }
  homEquiv_comp _ _ := (bimorphism_pt_eq _).symm

/-- Edge of the printed domain: `Bimor((X, ∗), −)` is corepresentable for every `X`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem isCorepresentable_bimorphisms_pt (X : SymmetricSpectrum.{u}) :
    (bimorphisms X pt.{u}).IsCorepresentable :=
  (ptCorepresentableBy X).isCorepresentable

/-- Edge of the printed domain: `X ∧ ∗ ≅ ∗`.
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem smash_pt_iso (X : SymmetricSpectrum.{u}) [(bimorphisms X pt.{u}).IsCorepresentable] :
    Nonempty (smash X pt.{u} ≅ pt.{u}) :=
  ⟨((bimorphisms X pt.{u}).corepresentableBy).uniqueUpToIso (ptCorepresentableBy X)⟩

end SSet.SymmetricSpectrum.Sanity

namespace SSet.SymmetricSpectrum.Sanity

/-- In every bidegree `(p, q)` the multiplication `m : S ⊗ S → S` juxtaposes the coordinates, so
it sends no non-base simplex of `Sᵖ ∧ S^q` to the base point. -/
theorem sphereMul_summand_eq_append (p q : ℕ) (k : SimplexCategoryᵒᵖ) (v : OpenCube.{u} p k)
    (w : OpenCube.{u} q k) :
    ∃ h, (pushout.inl _ _ ≫
      (((tensor PermutationCategory).lanUnit.app (SymmetricSequence.externalSmash.obj
        (sphereSequence.{u}, sphereSequence.{u}))).app (⟨p⟩, ⟨q⟩) ≫
          sphereMul.app ⟨p + q⟩).right).app k ⟨some v, some w⟩ =
      some ⟨Fin.append v.1 w.1, h⟩ :=
  ⟨_, FoundationalLemmas.SphereSequence.sphereMul_summand_some p q k v w⟩

end SSet.SymmetricSpectrum.Sanity
