/-
A finite group whose representations form a semisimple nilpotent category is nilpotent.
-/
import Canon.Lemmas.CategoryTheory.RepSeries.UnitSums
import Canon.Lemmas.Checks.RepNilpotent.CentralKernel
import Canon.Lemmas.Checks.RepNilpotent.Inflation
import Canon.Lemmas.FurtherNotions.UpperCentral.Chain
import Canon.Lemmas.TensorCat.GradingTransport
import Mathlib.GroupTheory.Nilpotent

/-!
# A finite group whose representations form a nilpotent category is nilpotent

Let the representations of a finite group `G` over a field form a semisimple nilpotent category.
Then they are reached from the vector spaces by finitely many graded extensions, and the proof goes
along these. The representations of `G` are the vector spaces only for the trivial group. In a
faithful grading the component of degree `1` consists of the representations of `G ⧸ N` for a
central subgroup `N`, so that `G` is nilpotent when `G ⧸ N` is.

* `Checks.RepNilpotent.isNilpotent_of_isTensorEquivalent`
-/

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Limits

namespace Checks.RepNilpotent

universe u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k]

/-- When the representations of a finite group are tensor equivalent to the vector spaces, the group
is trivial. -/
theorem subsingleton_of_isTensorEquivalent (G : Type u) [Group G] [Finite G]
    (h : IsTensorEquivalent k (FGModuleCat.{u} k) (FDRep k G)) : Subsingleton G := by
  obtain ⟨Φ, hM, hΦ, hE⟩ := h
  have := hΦ.additive
  obtain ⟨m, ⟨e⟩⟩ := RepSeries.exists_iso_biproduct_unit_fgModuleCat
    (Φ.objPreimage (functionRep k G))
  have hF := RepSeries.ρ_eq_id_of_iso_biproduct_unit
    ((Φ.objObjPreimageIso (functionRep k G)).symm ≪≫ Φ.mapIso e ≪≫ Φ.mapBiproduct _ ≪≫
      biproduct.mapIso fun _ => (Functor.Monoidal.εIso Φ).symm)
  exact ⟨fun a b => eq_of_functionRep_ρ_eq (k := k)
    (congrArg (fun f => f.hom.hom) ((hF a).trans (hF b).symm))⟩

/-- If a semisimple nilpotent category is tensor equivalent to the representations of a finite
group, the group is nilpotent. -/
theorem isNilpotent_of_isTensorEquivalent {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsSemisimple C] (h : IsNilpotent k C) : ∀ (G : Type u)
      [Group G] [Finite G], IsTensorEquivalent k C (FDRep k G) → Group.IsNilpotent G := by
  refine IsNilpotent.induction_of_isSemisimple (motive := fun C _ _ _ _ => ∀ (G : Type u) [Group G]
    [Finite G], IsTensorEquivalent k C (FDRep k G) → Group.IsNilpotent G) ?_ ?_ h
  · intro C _ _ _ _ h G _ _ e
    have := subsingleton_of_isTensorEquivalent G (h.symm.trans e)
    infer_instance
  · intro C _ _ _ _ _ _ Γ _ γ hγ _ _ ih G _ _ e
    classical
    obtain ⟨Φ, hM, hΦ, hE⟩ := e
    have := hΦ.additive
    have := hΦ.linear
    let γ' := γ.map Φ
    have hγ' : γ'.IsFaithful := (γ.map_isFaithful_iff Φ).2 hγ
    have e₁ := (γ.isTensorEquivalent_component_one_map (k := k) Φ).trans
      (isTensorEquivalent_quotient (kernelSubgroup γ') (γ'.component 1) (component_one_iff γ')).symm
    have := ih (G ⧸ kernelSubgroup γ') e₁
    exact Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' (kernelSubgroup γ')) (by
      rw [QuotientGroup.ker_mk']
      exact kernelSubgroup_le_center γ' hγ')

end Checks.RepNilpotent
