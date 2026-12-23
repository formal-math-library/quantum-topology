import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Spherical
import Canon.Models.EnvelopingVecQDual
import Canon.Models.FinPairRigid

namespace SphericalDraftSanity

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction

open scoped RightMod

section Printed

variable {k : Type*} [Field k] {T : Type*} [Category T] [Abelian T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type*} [Category P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T]
  [RightRigidCategory P] [RigidCategory T]
  [IsFiniteTensorCategory k T] [IsAbsolutelySimple k (𝟙_ T)]
  {E : EnvelopingCategory k T P}
  (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)
  (hE : E.IsNaturalAction) (D : E.DualDistinguishedObject hE)
  (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
  (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
  (he : E.IsBoxDualIso e₁ e₂)

/-- DSPS, after Definition 3.5.2 (pdf p. 84): a spherical pivotal structure requires the unit to
be the distinguished invertible object. This is the first component of `IsSpherical`. So if the
unit is not the distinguished invertible object, no pivotal structure is spherical. -/
theorem not_isSpherical_of_not_isDistinguishedInvertibleObject
    (hD : ¬ IsDistinguishedInvertibleObject (𝟙_ T)) (P' : PivotalStructure T) :
    ¬ P'.IsSpherical hE D e₁ e₂ he :=
  fun hP => hD hP.1

/-- The same for the dual distinguished object of (7.59): if it is not isomorphic to the unit,
no pivotal structure is spherical (EGNO: `D ≅ X_ρ∗`, Theorem 7.18.7, so this is the printed
non-example read on the other object). -/
theorem not_isSpherical_of_isEmpty_iso (hD : IsEmpty (𝟙_ T ≅ D.obj)) (P' : PivotalStructure T) :
    ¬ P'.IsSpherical hE D e₁ e₂ he :=
  fun hP => hD.elim hP.2.choose

/-- A spherical structure trivialises the object of (7.59): `D ≅ 1`, the first clause of
DSPS Definition 3.5.2 read on EGNO's `D`. -/
theorem nonempty_iso_of_isSpherical (P' : PivotalStructure T) (hP : P'.IsSpherical hE D e₁ e₂ he) :
    Nonempty (𝟙_ T ≅ D.obj) :=
  ⟨hP.2.choose⟩

omit [IsFiniteTensorCategory k T] [IsAbsolutelySimple k (𝟙_ T)] in
/-- EGNO, proof of Theorem 7.19.1 (pdf p. 194): the `δ` that the Radford equivalence uses meets
the printed condition `δ_V ⊗ id_A = δ̃_V` at every object. -/
theorem isRadfordIso_radfordIso (u : 𝟙_ T ≅ D.obj) :
    EnvelopingCategory.IsRadfordIso φ D u e₁ e₂ (EnvelopingCategory.radfordIso φ D u e₁ e₂) :=
  (EnvelopingCategory.isRadfordIso_iff_eq_radfordIso φ D u e₁ e₂ _).2 rfl

omit [IsFiniteTensorCategory k T] [IsAbsolutelySimple k (𝟙_ T)] in
/-- EGNO, proof of Theorem 7.19.1: the family of isomorphisms `(Vᘁ)ᘁ ≅ ᘁᘁV` satisfying the
Radford condition is unique. Two families that meet the printed condition agree. -/
theorem isRadfordIso_unique (u : 𝟙_ T ≅ D.obj) (δ δ' : ∀ V : T, (Vᘁ)ᘁ ≅ ᘁᘁV)
    (hδ : EnvelopingCategory.IsRadfordIso φ D u e₁ e₂ δ)
    (hδ' : EnvelopingCategory.IsRadfordIso φ D u e₁ e₂ δ') : δ = δ' :=
  (EnvelopingCategory.existsUnique_isRadfordIso φ D u e₁ e₂).unique hδ hδ'

/-- DSPS Definition 3.5.2, second clause, read back: for a spherical `P` there is `u : 1 ≅ D`
such that `P(V∗∗) ∘ P(V)` is the Radford equivalence built with the bimodule-action isomorphism
that `hE` supplies, whose `δ` meets the printed condition. -/
theorem square_eq_of_isSpherical (P' : PivotalStructure T) (hP : P'.IsSpherical hE D e₁ e₂ he) :
    ∃ u : 𝟙_ T ≅ D.obj, (∀ V : T, (P'.iso V).hom ≫ (P'.iso ((Vᘁ)ᘁ)).hom =
        (EnvelopingCategory.radfordEquivalence (Classical.choose hE.2) D u e₁ e₂ V).hom) ∧
      EnvelopingCategory.IsRadfordIso (Classical.choose hE.2) D u e₁ e₂
        (EnvelopingCategory.radfordIso (Classical.choose hE.2) D u e₁ e₂) :=
  ⟨hP.2.choose, hP.2.choose_spec, isRadfordIso_radfordIso (Classical.choose hE.2) hE D e₁ e₂ _⟩

omit [IsFiniteTensorCategory k T] [IsAbsolutelySimple k (𝟙_ T)]
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T] in
include he in
/-- The named hypothesis that `⊠` carries duals leaves no freedom: a second pair of families
`e₁'`, `e₂'` meeting it is the first. (A free family of isomorphisms `(V ⊠ 1)∗ ≅ V∗ ⊠ 1` would
let the Radford equivalence be chosen at will.) -/
theorem isBoxDualIso_unique
    (e₁' : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂' : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))
    (he' : E.IsBoxDualIso e₁' e₂') (V : T) :
    (e₁ V).hom = (e₁' V).hom ∧ (e₂ V).hom = (e₂' V).hom := by
  obtain ⟨h₁, h₂⟩ := EnvelopingCategory.IsBoxDualIso.ext he he'
  exact ⟨by rw [h₁], by rw [h₂]⟩

end Printed

section FinPair

open Canon.Models

/-- The canonical `V ≅ ∗∗(V∗∗)` at the object `(2, 3)` of the rigid model `FinPair`, where every
object is its own left and right dual through one exact pairing: it is the identity (both
`leftDualIso` steps compare a pairing with itself). A reading that put the pivotal-type map
`V → V∗∗` of some other pairing there, or a left dual of the wrong pairing, would not give `𝟙`. -/
theorem leftDualDoubleDualIso_finPair :
    (MonoidalCategory.leftDualDoubleDualIso (⟨2, 3⟩ : FinPair)).hom = 𝟙 _ := by
  simp only [MonoidalCategory.leftDualDoubleDualIso, MonoidalCategory.isoLeftDualLeftDual,
    Iso.trans_hom, Iso.leftDualMate]
  erw [leftDualIso_id]
  simp only [Iso.refl_hom, Category.id_comp]
  erw [leftAdjointMate_id]
  rfl

end FinPair

section VecQ

open EnvelopingVecQ EnvelopingVecQDual

open scoped EnvelopingVecQ

attribute [local instance] EnvelopingVecQDual.actionRight_unit_full EnvelopingVecQDual.actionRight_unit_faithful
  EnvelopingVecQDual.isIso_one

/-- At the `Vec_ℚ` envelope with `D = 1` (a degenerate model for `IsSpherical`: `A ≅ 1`), the
isomorphism `D ⊠ 1 ≅ 1` built from a trivialisation `u : 1 ≅ D` that scales by `c ≠ 0` is
`c⁻¹ • λ`: it runs through `u⁻¹`, as the composite `(V∗∗ ⊠ 1) ⊗ A ≅ ((V∗∗ ⊠ 1) ⊗ (D ⊠ 1)) ⊗ A`
of EGNO's `δ̃_V` at `D ≅ 1` requires. A reading through `u` would give `c • λ`. -/
theorem dualDistinguishedUnitIso_vecQ (c : ℚ) (hc : c ≠ 0)
    (u : 𝟙_ V ≅ 𝟙_ V) (hu : u.hom = c • 𝟙 _) :
    (EnvelopingCategory.dualDistinguishedUnitIso dualDistinguishedObjectVec u).hom =
      c⁻¹ • (λ_ (𝟙_ V)).hom := by
  have hinv : u.inv = c⁻¹ • 𝟙 _ := by
    apply Iso.inv_ext
    rw [hu, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Category.id_comp]
  let _ := envelopingV.tensorMonoidal
  have hε : (Functor.Monoidal.εIso ((𝟭 V).prod (unmopFunctor V) ⋙
      Functor.uncurry.obj envelopingV.tensor)).inv =
        ((λ_ (𝟙_ V)).hom : ((𝟭 V).prod (unmopFunctor V) ⋙
          Functor.uncurry.obj envelopingV.tensor).obj (𝟙_ (V × Vᴹᵒᵖ)) ⟶ 𝟙_ V) := by
    apply Iso.inv_ext
    rw [Functor.Monoidal.εIso_hom]
    erw [envelopingV_ε]
    exact (λ_ (𝟙_ V)).inv_hom_id
  change (envelopingV.tensor.map u.inv).app (𝟙_ V) ≫
    (Functor.Monoidal.εIso ((𝟭 V).prod (unmopFunctor V) ⋙
      Functor.uncurry.obj envelopingV.tensor)).inv = _
  rw [hε, hinv]
  change (c⁻¹ • 𝟙 (𝟙_ V)) ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, id_whiskerRight, Category.id_comp]

/-- The hypothesis of `dualDistinguishedUnitIso_vecQ` is met: scaling by `2` is a trivialisation
`1 ≅ D` at the `Vec_ℚ` envelope, so that the isomorphism `D ⊠ 1 ≅ 1` is `2⁻¹ • λ` there. -/
example : ∃ u : 𝟙_ V ≅ 𝟙_ V,
    (EnvelopingCategory.dualDistinguishedUnitIso dualDistinguishedObjectVec u).hom =
      (2⁻¹ : ℚ) • (λ_ (𝟙_ V)).hom :=
  ⟨{ hom := (2 : ℚ) • 𝟙 _
     inv := (2⁻¹ : ℚ) • 𝟙 _
     hom_inv_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul]; norm_num
     inv_hom_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul]; norm_num },
    dualDistinguishedUnitIso_vecQ 2 two_ne_zero _ rfl⟩

open scoped RightMod in
/-- At the `Vec_ℚ` envelope, the functor `V ↦ (V ⊠ 1) ⊗ A` of EGNO Proposition 7.18.5 (a) sends
`ℚ²` to a right `A`-module of dimension `2 · 1 · 1 = 2` (`A = Hom(1, 1)` is one-dimensional). A
reading with `V ⊠ V` in place of `V ⊠ 1` would give `4`, one without the factor `V` would give
`1`. -/
theorem finrank_freeBoxFunctor_qTwo :
    Module.finrank ℚ ((envelopingV.freeBoxFunctor.obj qTwo).X : V) = 2 := by
  change Module.finrank ℚ (((qTwo ⊗ 𝟙_ V) ⊗ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) : V)) = 2
  erw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_A]
  have h2 : Module.finrank ℚ (Fin 2 → ℚ) = 2 := Module.finrank_fin_fun ℚ
  have h1 : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  erw [h2, h1]

/-- DEGENERATE (the `Vec_ℚ` envelope, `A ≅ 1`; not counted): descent holds at the `Vec_ℚ`
envelope with its bimodule-action isomorphism `bimIso`. -/
theorem hasFreeBoxDescent_vecQ : envelopingV.HasFreeBoxDescent :=
  EnvelopingCategory.hasFreeBoxDescent bimIso

/-- DEGENERATE (the `Vec_ℚ` envelope, `A ≅ 1`; not counted): through descent, the coordinate
swap of `ℚ²` and the identity have different images `(swap ⊠ 1) ⊗ id_A ≠ (id ⊠ 1) ⊗ id_A` (the
swap is not the identity). -/
theorem freeBoxFunctor_map_swap_ne_id :
    envelopingV.freeBoxFunctor.map (FGModuleCat.ofHom (LinearMap.funLeft ℚ ℚ
      (Equiv.swap (0 : Fin 2) 1)) : qTwo ⟶ qTwo) ≠
      envelopingV.freeBoxFunctor.map (𝟙 qTwo) := by
  intro hmap
  have := hasFreeBoxDescent_vecQ.2
  have h := envelopingV.freeBoxFunctor.map_injective hmap
  have h' := congrArg (fun f : qTwo ⟶ qTwo => f.hom.hom (Pi.single 0 1) 1) h
  change (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) ((Equiv.swap (0 : Fin 2) 1) 1) =
    (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 at h'
  simp at h'

end VecQ

end SphericalDraftSanity
