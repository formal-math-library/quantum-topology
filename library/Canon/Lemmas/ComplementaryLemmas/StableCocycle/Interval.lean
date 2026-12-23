/-
The lattice of the simplices of an interval.
-/
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Path

/-!
# Minima and maxima on the interval

The simplices of an interval are the monotone maps to two points, so any two of them have a minimum
and a maximum and are comparable.

## Main definitions

* `ComplementaryLemmas.StableCocycle.mn`, `ComplementaryLemmas.StableCocycle.mx`
-/

universe u

open CategoryTheory Simplicial SSet ComplementaryLemmas.SymmetricSmash

namespace ComplementaryLemmas.StableCocycle

variable {k k' : SimplexCategoryᵒᵖ}

/-- The values of a simplex of the interval. -/
def values (t : (Δ[1] : SSet.{u}).obj k) : Fin (k.unop.len + 1) →o Fin 2 :=
  (stdSimplex.objEquiv t).toOrderHom

/-- A simplex of the interval is determined by its values. -/
theorem values_injective : Function.Injective (values.{u} (k := k)) := fun _ _ h =>
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ h)

/-- The pointwise minimum. -/
def mn (s t : (Δ[1] : SSet.{u}).obj k) : (Δ[1] : SSet.{u}).obj k :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (values s ⊓ values t))

/-- The pointwise maximum. -/
def mx (s t : (Δ[1] : SSet.{u}).obj k) : (Δ[1] : SSet.{u}).obj k :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (values s ⊔ values t))

/-- The simplicial operators commute with minima. -/
theorem map_mn (θ : k ⟶ k') (s t : (Δ[1] : SSet.{u}).obj k) :
    (Δ[1] : SSet.{u}).map θ (mn s t) = mn ((Δ[1] : SSet.{u}).map θ s) ((Δ[1] : SSet.{u}).map θ t) :=
  rfl

/-- The simplicial operators commute with maxima. -/
theorem map_mx (θ : k ⟶ k') (s t : (Δ[1] : SSet.{u}).obj k) :
    (Δ[1] : SSet.{u}).map θ (mx s t) = mx ((Δ[1] : SSet.{u}).map θ s) ((Δ[1] : SSet.{u}).map θ t) :=
  rfl

/-- The minimum does not depend on the order. -/
theorem mn_comm (s t : (Δ[1] : SSet.{u}).obj k) : mn s t = mn t s :=
  values_injective (inf_comm (values s) (values t))

/-- The maximum does not depend on the order. -/
theorem mx_comm (s t : (Δ[1] : SSet.{u}).obj k) : mx s t = mx t s :=
  values_injective (sup_comm (values s) (values t))

/-- The minimum with the first vertex. -/
theorem vertex_zero_mn (t : (Δ[1] : SSet.{u}).obj k) : mn (vertex 0 k) t = vertex 0 k :=
  values_injective (bot_inf_eq (values t))

/-- The minimum with the last vertex. -/
theorem vertex_one_mn (t : (Δ[1] : SSet.{u}).obj k) : mn (vertex 1 k) t = t :=
  values_injective (top_inf_eq (values t))

/-- The maximum with the first vertex. -/
theorem vertex_zero_mx (t : (Δ[1] : SSet.{u}).obj k) : mx (vertex 0 k) t = t :=
  values_injective (bot_sup_eq (values t))

/-- The maximum with the last vertex. -/
theorem vertex_one_mx (t : (Δ[1] : SSet.{u}).obj k) : mx (vertex 1 k) t = vertex 1 k :=
  values_injective (top_sup_eq (values t))

/-- Two simplices of the interval are comparable. -/
theorem mn_mx (s t : (Δ[1] : SSet.{u}).obj k) :
    mn s t = s ∧ mx s t = t ∨ mn s t = t ∧ mx s t = s := by
  have h : values s ≤ values t ∨ values t ≤ values s := by
    by_contra! h
    simp only [OrderHom.le_def, not_forall, not_le] at h
    obtain ⟨⟨i, hi⟩, j, hj⟩ := h
    rcases le_total i j with h | h
    · have := (values s).monotone h
      omega
    · have := (values t).monotone h
      omega
  exact h.imp (fun h => ⟨values_injective (inf_eq_left.2 h), values_injective (sup_eq_right.2 h)⟩)
    fun h => ⟨values_injective (inf_eq_right.2 h), values_injective (sup_eq_left.2 h)⟩

end ComplementaryLemmas.StableCocycle
