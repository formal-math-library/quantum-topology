import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OpenCoverNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix

/-!
# Singular simplices small for a cover by two open sets

The singular simplices small for a cover by two open sets form a pushout of subcomplexes and are
weakly equivalent to all simplices.

## Main results

* `CobordismProgram.Theta.isWeakEquivalence_small`
-/

open CategoryTheory Simplicial Opposite Set Canon

namespace CobordismProgram.Theta

variable {Y' Y : TopCat.{0}}

/-- Pullback of singular simplices along maps of simplices. -/
noncomputable def pullSimplex (Y : TopCat.{0}) {m n : ℕ}
    (u : C(TopologicalSimplex m, TopologicalSimplex n)) (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    (TopCat.toSSet.obj Y) _⦋m⦌ :=
  (Y.toSSetObjEquiv (op ⦋m⦌)).symm ((Y.toSSetObjEquiv (op ⦋n⦌) σ).comp u)

theorem pullSimplex_apply {m n : ℕ} (u : C(TopologicalSimplex m, TopologicalSimplex n))
    (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (z : TopologicalSimplex m) :
    Y.toSSetObjEquiv (op ⦋m⦌) (pullSimplex Y u σ) z = Y.toSSetObjEquiv (op ⦋n⦌) σ (u z) := by
  simp [pullSimplex]

/-- The simplices small for an open cover by two sets are weakly equivalent to all simplices. -/
theorem isWeakEquivalence_small {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) : Canon.IsWeakEquivalence (singularIn U ⊔ singularIn V).ι := by
  refine AffinePullback.isWeakEquivalence_of_openCover (pull := fun u σ ↦ pullSimplex Y u σ)
    (fun α σ ↦ (Y.toSSetObjEquiv _).injective (ContinuousMap.ext fun z ↦ by
      rw [pullSimplex_apply, toSSetObjEquiv_map_apply]
      rfl))
    (fun v u σ ↦ (Y.toSSetObjEquiv _).injective (ContinuousMap.ext fun z ↦ by
      simp only [pullSimplex_apply, ContinuousMap.comp_apply]))
    (fun {m n} u σ hσ ↦ hσ.imp (fun h z ↦ by rw [pullSimplex_apply]; exact h _)
      fun h z ↦ by rw [pullSimplex_apply]; exact h _)
    fun n σ ↦ ⟨Bool, fun b ↦ Y.toSSetObjEquiv (op ⦋n⦌) σ ⁻¹' (if b then U else V),
      fun b ↦ by cases b <;> simp [hU.preimage, hV.preimage, (Y.toSSetObjEquiv _ σ).continuous],
      fun x ↦ ((Set.ext_iff.1 hcov (Y.toSSetObjEquiv _ σ x)).2 trivial).elim
        (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩,
      fun m u b hu ↦ ?_⟩
  cases b
  · exact Or.inr fun z ↦ by rw [pullSimplex_apply]; exact hu ⟨z, rfl⟩
  · exact Or.inl fun z ↦ by rw [pullSimplex_apply]; exact hu ⟨z, rfl⟩

/-- The value of the image of a singular simplex. -/
theorem toSSet_map_apply (f : Y' ⟶ Y) {L : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj Y').obj L)
    (z : TopologicalSimplex L.unop.len) :
    Y.toSSetObjEquiv L ((TopCat.toSSet.map f).app L σ) z = f (Y'.toSSetObjEquiv L σ z) :=
  rfl

/-- The simplices in two sets are those in their intersection. -/
theorem singularIn_inter (U V : Set Y) :
    singularIn (U ∩ V) = singularIn U ⊓ singularIn V := by
  ext L σ
  exact forall_and

end CobordismProgram.Theta
