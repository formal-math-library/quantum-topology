import Canon.Lemmas.DerivedGeometry.AnimatedDG.MooreFilling
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Homomorphisms of simplicial abelian groups that are Kan fibrations

Since horns fill in simplicial abelian groups, a homomorphism is a Kan fibration as soon as a
simplex of the target with trivial faces on a horn lifts to one with trivial faces there.

## Main results

* `DerivedGeometry.fibration_addCommGrp`.
-/

universe u

open CategoryTheory Simplicial SSet HomotopicalAlgebra SSet.modelCategoryQuillen

namespace DerivedGeometry

variable {A B : SimplicialObject AddCommGrpCat.{u}} (p : A ⟶ B)

/-- A homomorphism of simplicial abelian groups that lifts simplices with trivial horns is a Kan
fibration. -/
theorem fibration_addCommGrp
    (h : ∀ (n : ℕ) (v : Fin (n + 2)) (b : B _⦋n + 1⦌), (∀ j, j ≠ v → B.δ j b = 0) →
      ∃ a : A _⦋n + 1⦌, (∀ j, j ≠ v → A.δ j a = 0) ∧ p.app _ a = b) :
    Fibration (Functor.whiskerRight p (forget AddCommGrpCat.{u}) :
      (A ⋙ forget AddCommGrpCat.{u} : SSet.{u}) ⟶ B ⋙ forget AddCommGrpCat.{u}) := by
  rw [fibration_iff, J]
  intro _ _ i hi
  simp only [MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {t b} sq => ?_⟩
  have hf := horn.IsCompatible.of_hom t
  let x : Fin (n + 2) → A _⦋n⦌ := fun j =>
    if hj : j ≠ k then yonedaEquiv (horn.ι k j hj ≫ t) else 0
  have hxj (j : Fin (n + 2)) (hj : j ≠ k) : x j = yonedaEquiv (horn.ι k j hj ≫ t) := dif_pos hj
  have hx : IsHorn k x := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hj hi
      have e := congrArg yonedaEquiv
        (hf i.castSucc j.succ hi hj (Fin.castSucc_lt_succ_iff.2 hij))
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at e
      simp only [Fin.pred_succ, Fin.castPred_castSucc] at e
      rw [hxj _ hj, hxj _ hi]
      exact e.symm
  obtain ⟨a₀, ha₀⟩ := exists_horn_eq hx
  let y : B _⦋n + 1⦌ := yonedaEquiv b
  have hy : ∀ j, j ≠ k → B.δ j y = p.app _ (x j) := by
    intro j hj
    have e := congrArg (fun u => yonedaEquiv (horn.ι k j hj ≫ u)) sq.w
    simp only [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp] at e
    rw [hxj j hj]
    exact e.symm
  have hnat : ∀ j (a : A _⦋n + 1⦌), B.δ j (p.app _ a) = p.app _ (A.δ j a) := fun j a =>
    (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ j).op) a).symm
  obtain ⟨a₁, ha₁, hpa⟩ := h n k (y - p.app _ a₀) fun j hj => by
    rw [map_sub, hnat, ha₀ j hj, hy j hj, sub_self]
  refine ⟨⟨{ l := yonedaEquiv.symm (a₀ + a₁), fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine horn.hom_ext' fun j hj => yonedaEquiv.injective ?_
    rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ← hxj j hj]
    exact (map_add (A.δ j).hom a₀ a₁).trans (by rw [ha₀ j hj, ha₁ j hj, add_zero])
  · refine yonedaEquiv.injective ?_
    refine (yonedaEquiv_comp _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    refine (map_add (p.app _).hom a₀ a₁).trans ?_
    rw [hpa, add_sub_cancel]

end DerivedGeometry
