/-
Parallel paths in homotopy discrete Kan complexes.
-/
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.BoundaryFilling
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Parallel paths in homotopy discrete Kan complexes

Maps of Kan complexes into discrete simplicial sets are fibrations, so when such a map is a weak
equivalence it is a trivial fibration, and two parallel paths of its source are homotopic.

* `FusionFieldTheory.fibration_to_discrete`: fibrations.
* `FusionFieldTheory.exists_parallel_filler`: parallel paths bound a triangle.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {X : SSet.{u}} {S : Type u}

/-- A map of a Kan complex into a discrete simplicial set is a fibration. -/
theorem fibration_to_discrete [SSet.KanComplex X] (φ : X ⟶ discrete.obj S) : Fibration φ := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (n := n) f
  refine ⟨⟨⟨l, hl.symm, ?_⟩⟩⟩
  have hi : SSet.stdSimplex.obj₀Equiv.symm i ∈
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    obtain ⟨k, hk⟩ := exists_ne i
    refine ⟨k, ?_⟩
    rintro (⟨a, ha⟩ | h)
    · exact hk (ha.symm.trans rfl)
    · exact hk h
  have key : ∀ (h : (Δ[n + 1] : SSet.{u}) ⟶ discrete.obj S) (k : Fin (n + 2)),
      h.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm k) = SSet.yonedaEquiv h := fun h k ↦ by
    refine Eq.trans ?_ (discrete_app_map h (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).op _)
    rfl
  refine SSet.yonedaEquiv.injective ((key _ i).symm.trans (Eq.trans ?_ (key g i)))
  have e : Λ[n + 1, i].ι ≫ l ≫ φ = Λ[n + 1, i].ι ≫ g := by rw [← Category.assoc, ← hl, sq.w]
  exact congrArg (fun m ↦ m.app (op ⦋0⦌) ⟨_, hi⟩) e

/-- **Parallel paths.** In a Kan complex weakly equivalent to a discrete simplicial set two paths
with the same ends bound a triangle whose third side is constant. -/
theorem exists_parallel_filler [SSet.KanComplex X] (φ : X ⟶ discrete.obj S)
    (hφ : IsWeakEquivalence φ) (u v : X _⦋1⦌) (h₁ : X.δ 1 u = X.δ 1 v)
    (h₀ : X.δ 0 u = X.δ 0 v) :
    ∃ R : X _⦋2⦌, X.δ 2 R = u ∧ X.δ 1 R = v ∧ X.δ 0 R = X.σ 0 (X.δ 0 u) := by
  have := fibration_to_discrete φ
  have hp := ((Bridge.isWeakEquivalence_iff φ).2 hφ).rlp_of_fibration
  obtain ⟨σ, -, hσ⟩ := InfinityCat.exists_boundary_two (X := X)
    (SSet.Edge.mk (x₀ := X.δ 1 u) (x₁ := X.δ 0 u) u rfl rfl) (SSet.Edge.id (X.δ 0 u))
    (SSet.Edge.mk (x₀ := X.δ 1 u) (x₁ := X.δ 0 u) v h₁.symm h₀.symm)
  obtain ⟨g, hg⟩ := exists_boundary_ι_comp_eq_discrete (k := 2) le_rfl (σ ≫ φ)
  have := hp (SSet.boundary 2).ι (inferInstanceAs (Mono (SSet.boundary 2).ι))
  obtain ⟨c⟩ := hσ.1 ⟨(CommSq.mk (hg.symm : σ ≫ φ = _)).lift, CommSq.fac_left _⟩
  exact ⟨c.simplex, c.d₂, c.d₁, c.d₀⟩

end FusionFieldTheory
