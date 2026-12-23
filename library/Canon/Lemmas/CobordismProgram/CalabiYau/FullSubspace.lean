import Canon.Lemmas.CobordismProgram.CalabiYau.Components
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Full simplicial subsets on unions of components

The full simplicial subset of a Kan complex on a set of vertices that is a union of path
components is a Kan complex.  The Calabi–Yau objects are such a set among the pairs of a theory
and a family, so their space is a union of components of `circleLifts`.

## Main results

* `SSet.Subcomplex.kanComplex_of_forall_vertices`
* `CobordismProgram.mem_calabiYauSpace_iff_of_π₀_eq`
* `CobordismProgram.kanComplex_calabiYauSpace`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat Bundle

namespace SSet

variable {X : SSet.{u}}

/-- Two vertices of one simplex lie in one component. -/
theorem π₀.mk_map_vertex_eq {n : ℕ} (s : X _⦋n⦌) (v w : ⦋0⦌ ⟶ ⦋n⦌) :
    π₀.mk (X.map v.op s) = π₀.mk (X.map w.op s) := by
  suffices h : ∀ a b : Fin (n + 1), a ≤ b →
      π₀.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op s) =
        π₀.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op s) by
    rw [SimplexCategory.eq_const_of_zero v, SimplexCategory.eq_const_of_zero w]
    rcases le_total (v.toOrderHom 0) (w.toOrderHom 0) with hab | hab
    · exact h _ _ hab
    · exact (h _ _ hab).symm
  intro a b hab
  have e := π₀.sound (Edge.mk' (X.map (SimplexCategory.mkOfLe a b hab).op s))
  simp only [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp,
    SimplexCategory.δ_zero_eq_const, SimplexCategory.δ_one_eq_const,
    SimplexCategory.const_comp] at e
  exact e

/-- A full simplicial subset of a Kan complex on a union of components is a Kan complex. -/
theorem Subcomplex.kanComplex_of_forall_vertices [KanComplex X] (A : X.Subcomplex)
    (P : X _⦋0⦌ → Prop)
    (hA : ∀ (n : ℕ) (s : X _⦋n⦌), s ∈ A.obj (op ⦋n⦌) ↔ ∀ v : ⦋0⦌ ⟶ ⦋n⦌, P (X.map v.op s))
    (hP : ∀ x y, π₀.mk x = π₀.mk y → (P x ↔ P y)) : KanComplex (A : SSet.{u}) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  have hf' : horn.IsCompatible fun j hj => f j hj ≫ A.ι := by
    cases n with
    | zero => trivial
    | succ n =>
      intro j k hj hk hjk
      simpa only [Category.assoc] using congrArg (· ≫ A.ι) (hf j k hj hk hjk)
  obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
  let s := yonedaEquiv φ
  have hs : s ∈ A.obj (op ⦋n + 1⦌) := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine (hA _ _).2 fun v => ?_
    let w : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
    refine (hP _ _ (π₀.mk_map_vertex_eq s v (w ≫ SimplexCategory.δ j))).2 ?_
    rw [op_comp, Functor.map_comp_apply]
    have h : X.map (SimplexCategory.δ j).op s = (yonedaEquiv (f j hj)).1 := by
      refine (yonedaEquiv_naturality (SimplexCategory.δ j) φ).trans ?_
      exact (congrArg yonedaEquiv (hφ j hj)).trans rfl
    rw [h]
    exact (hA _ _).1 (yonedaEquiv (f j hj)).2 w
  refine ⟨Subcomplex.lift φ ?_, fun j hj => ?_⟩
  · rw [← (yonedaEquiv.symm_apply_apply φ), range_eq_ofSimplex, ofSimplex_le_iff]
    simpa using hs
  · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, hφ j hj]

end SSet

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (hC : IsSymmetricMonoidalComplete C)

/-- The space of Calabi–Yau objects is a union of components of the space of pairs. -/
theorem mem_calabiYauSpace_iff_of_π₀_eq {x y : (circleLifts E C hC) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    x ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) ↔ y ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) :=
  forall_congr' fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simpa using isCounitLift_iff_of_π₀_eq E C hC h

/-- The space of Calabi–Yau objects is a Kan complex as soon as that of the pairs is. -/
theorem kanComplex_calabiYauSpace [SSet.KanComplex (circleLifts E C hC)] :
    SSet.KanComplex (calabiYauSpace E C hC : SSet.{0}) :=
  SSet.Subcomplex.kanComplex_of_forall_vertices _ (IsCounitLift E C hC) (fun _ _ => Iff.rfl)
    fun _ _ h => isCounitLift_iff_of_π₀_eq E C hC h

end CobordismProgram
