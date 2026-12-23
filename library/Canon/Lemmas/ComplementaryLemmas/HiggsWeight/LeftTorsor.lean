import Canon.AlgebraicGeometry.Stack.BunG
import Canon.ClassicalLanglands.Torsor

/-!
# Right torsors as left torsors

A torsor `P → Y` with an action of the group scheme `G` on the right is a torsor with the action
`g x = x g⁻¹` on the left.

## Main results

* `ComplementaryLemmas.HiggsWeight.leftTorsor`: the left torsor of a right torsor
* `ComplementaryLemmas.HiggsWeight.exists_section`: every scheme carries a left torsor with a section
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace ComplementaryLemmas.HiggsWeight

open AlgebraicGeometry

section Action

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G P : C} [GrpObj G]

/-- The left action `g x = x g⁻¹` of a right action. -/
abbrev leftAction (a : GrpObj.RightAction G P) : ModObj G P where
  smul := lift (snd G P) (fst G P)⁻¹ ≫ a.act
  one_smul := by
    change η[G] ▷ P ≫ _ = (λ_ P).hom
    have h : η[G] ▷ P ≫ lift (snd G P) (fst G P)⁻¹ = lift (snd (𝟙_ C) P) 1 := by
      rw [comp_lift, whiskerRight_snd, GrpObj.comp_inv, whiskerRight_fst]
      congr 1
      rw [toUnit_unique (fst (𝟙_ C) P) (toUnit _), ← Hom.one_def, inv_one]
    rw [← Category.assoc, h, a.act_one_point, leftUnitor_hom]
  mul_smul := by
    change μ[G] ▷ P ≫ _ = (α_ G G P).hom ≫ G ◁ _ ≫ _
    have h : μ[G] ▷ P ≫ lift (snd G P) (fst G P)⁻¹ =
        lift (snd (G ⊗ G) P) ((fst (G ⊗ G) P ≫ snd G G)⁻¹ * (fst (G ⊗ G) P ≫ fst G G)⁻¹) := by
      rw [comp_lift, whiskerRight_snd, GrpObj.comp_inv, whiskerRight_fst, ← mul_inv_rev,
        ← MonObj.comp_mul, Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← Category.assoc, h, a.act_mul]
    simp only [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [GrpObj.comp_inv, comp_lift_assoc]
    · simp [GrpObj.comp_inv]

variable (G P) in
/-- The map `(g, x) ↦ (x, g⁻¹)` is an isomorphism. -/
theorem isIso_swapInv : IsIso (lift (snd G P) (fst G P)⁻¹) :=
  ⟨lift (snd P G)⁻¹ (fst P G), by
    apply CartesianMonoidalCategory.hom_ext <;> simp [GrpObj.comp_inv], by
    apply CartesianMonoidalCategory.hom_ext <;> simp [GrpObj.comp_inv]⟩

end Action

variable {B : Scheme.{u}} {G Y : Over B} [GrpObj G]

/-- The left action preserves the fibres of a right torsor. -/
theorem smul_proj (P : SchemeTorsor G Y) :
    letI := leftAction P.action
    ModObj.smul (M := G) (X := P.tot) ≫ P.proj = snd G P.tot ≫ P.proj := by
  change (lift (snd G P.tot) (fst G P.tot)⁻¹ ≫ P.act) ≫ P.proj = _
  rw [Category.assoc, P.act_proj, lift_fst_assoc]

/-- The left torsor of a right torsor. -/
def leftTorsor (P : SchemeTorsor G Y) : Scheme.Torsor G Y :=
  letI := leftAction P.action
  { tot := P.tot
    proj := P.proj
    smul_proj := smul_proj P
    isIso_act := by
      have := isIso_swapInv G P.tot
      have h : pullback.lift (ModObj.smul (M := G) (X := P.tot)) (snd G P.tot) (smul_proj P) =
          lift (snd G P.tot) (fst G P.tot)⁻¹ ≫ P.isPullback.isoPullback.hom := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, P.isPullback.isoPullback_hom_fst]
          rfl
        · rw [pullback.lift_snd, Category.assoc, P.isPullback.isoPullback_hom_snd, lift_fst]
      rw [h]
      infer_instance
    flat := P.flat
    surjective := P.surjective
    locallyOfFinitePresentation := P.locallyOfFinitePresentation }

variable (G Y) in
/-- For `G` flat and locally of finite presentation, every scheme carries a left torsor with a
section. -/
theorem exists_section [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ∃ (P : Scheme.Torsor G Y) (s : Y ⟶ P.tot), s ≫ P.proj = 𝟙 Y :=
  ⟨leftTorsor (SchemeTorsor.trivial G Y), lift (𝟙 Y) (1 : Y ⟶ G), lift_fst _ _⟩

end ComplementaryLemmas.HiggsWeight
