/-
The order of the three branches at a triple point of a family of plane curves.
-/
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Reordering the branches of a triple point

The predicate `Diagram.IsTripleTime c e i j k s t r` names the three branches through a
nondegenerate triple point of a family of plane curves in an order.  The order is immaterial: the
predicate holds for every permutation of the three branches.  For the vertical projections of a
family of links the branches can therefore be listed from the top to the bottom, since three
different points of a link over one point of the plane have three different heights.

## Main results

* `Diagram.IsTripleTime.swap₁₂`, `Diagram.IsTripleTime.swap₂₃`: the first two, respectively the
  last two, branches may be exchanged.
* `Diagram.IsTripleTime.exists_height_lt`: the branches of a triple point of the projection of a
  link can be listed with decreasing heights.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

/-- Injectivity of the derivative at a point is not affected by linear changes of the variables
and of the values. -/
theorem injective_fderiv_equiv_comp {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {f : X → Y} (A : Y ≃L[ℝ] Y') (σ : X' ≃L[ℝ] X)
    {y : X'} (h : Function.Injective (fderiv ℝ f (σ y))) :
    Function.Injective (fderiv ℝ (fun x => A (f (σ x))) y) := by
  have h1 : (fun x => A (f (σ x))) = A ∘ (f ∘ σ) := rfl
  rw [h1, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  exact A.injective.comp (h.comp σ.injective)

/-- The exchange of the second and the third of four real variables. -/
noncomputable def tripleSwapMid : (ℝ × ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2)
      invFun := fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The exchange of the third and the fourth of four real variables. -/
noncomputable def tripleSwapLast : (ℝ × ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1, x.2.1, x.2.2.2, x.2.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The linear involution `(p, q) ↦ (-p, p + q)` of pairs of plane vectors. -/
noncomputable def pairNegAdd : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (-x.1, x.1 + x.2)
      invFun := fun x => (-x.1, x.1 + x.2)
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, neg_add]
        · simp only [Prod.fst_add, Prod.snd_add]
          abel
      map_smul' := fun a x => by
        refine Prod.ext ?_ ?_
        · simp
        · simp
      left_inv := fun x => by
        refine Prod.ext ?_ ?_
        · simp
        · simp
      right_inv := fun x => by
        refine Prod.ext ?_ ?_
        · simp
        · simp }

/-- The linear involution `(p, q) ↦ (p + q, -q)` of pairs of plane vectors. -/
noncomputable def pairAddNeg : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1 + x.2, -x.2)
      invFun := fun x => (x.1 + x.2, -x.2)
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.snd_add]
          abel
        · simp only [Prod.snd_add, neg_add]
      map_smul' := fun a x => by
        refine Prod.ext ?_ ?_
        · simp
        · simp
      left_inv := fun x => by
        refine Prod.ext ?_ ?_
        · simp
        · simp
      right_inv := fun x => by
        refine Prod.ext ?_ ?_
        · simp
        · simp }

variable {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ} {i j k : Fin n} {s t r : ℝ}

/-- The first two branches of a nondegenerate triple point may be exchanged. -/
theorem IsTripleTime.swap₁₂ (h : IsTripleTime c e i j k s t r) : IsTripleTime c e j i k t s r where
  not_sameParam₁₂ := fun h' => h.not_sameParam₁₂ h'.symm
  not_sameParam₁₃ := h.not_sameParam₂₃
  not_sameParam₂₃ := h.not_sameParam₁₃
  eq₁₂ := h.eq₁₂.symm
  eq₂₃ := h.eq₁₂.trans h.eq₂₃
  injective_fderiv := by
    have h1 : (fun x : ℝ × ℝ × ℝ × ℝ =>
        (c x.1 j x.2.1 - c x.1 i x.2.2.1, c x.1 i x.2.2.1 - c x.1 k x.2.2.2)) =
        fun x => pairNegAdd ((fun x : ℝ × ℝ × ℝ × ℝ =>
          (c x.1 i x.2.1 - c x.1 j x.2.2.1, c x.1 j x.2.2.1 - c x.1 k x.2.2.2))
            (tripleSwapMid x)) := by
      funext x
      exact Prod.ext (neg_sub _ _).symm (sub_add_sub_cancel _ _ _).symm
    rw [h1]
    exact injective_fderiv_equiv_comp pairNegAdd tripleSwapMid (y := (e, t, s, r))
      h.injective_fderiv
  deriv_ne_zero := h.deriv_ne_zero
  transversal := h.transversal
  sameParam_of_eq := fun l q hq => by
    rcases h.sameParam_of_eq l q (hq.trans h.eq₁₂.symm) with h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
  eq_of_triple := fun l m o q q' q'' h1 h2 h3 h4 h5 =>
    (h.eq_of_triple l m o q q' q'' h1 h2 h3 h4 h5).trans h.eq₁₂

/-- The last two branches of a nondegenerate triple point may be exchanged. -/
theorem IsTripleTime.swap₂₃ (h : IsTripleTime c e i j k s t r) : IsTripleTime c e i k j s r t where
  not_sameParam₁₂ := h.not_sameParam₁₃
  not_sameParam₁₃ := h.not_sameParam₁₂
  not_sameParam₂₃ := fun h' => h.not_sameParam₂₃ h'.symm
  eq₁₂ := h.eq₁₂.trans h.eq₂₃
  eq₂₃ := h.eq₂₃.symm
  injective_fderiv := by
    have h1 : (fun x : ℝ × ℝ × ℝ × ℝ =>
        (c x.1 i x.2.1 - c x.1 k x.2.2.1, c x.1 k x.2.2.1 - c x.1 j x.2.2.2)) =
        fun x => pairAddNeg ((fun x : ℝ × ℝ × ℝ × ℝ =>
          (c x.1 i x.2.1 - c x.1 j x.2.2.1, c x.1 j x.2.2.1 - c x.1 k x.2.2.2))
            (tripleSwapLast x)) := by
      funext x
      exact Prod.ext (sub_add_sub_cancel _ _ _).symm (neg_sub _ _).symm
    rw [h1]
    exact injective_fderiv_equiv_comp pairAddNeg tripleSwapLast (y := (e, s, r, t))
      h.injective_fderiv
  deriv_ne_zero := h.deriv_ne_zero
  transversal := h.transversal
  sameParam_of_eq := fun l q hq => by
    rcases h.sameParam_of_eq l q hq with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h')
  eq_of_triple := h.eq_of_triple

/-- The three branches of a nondegenerate triple point of the vertical projections of a family of
links can be listed from the top to the bottom: three different points of a link over one point
of the plane have three different heights. -/
theorem IsTripleTime.exists_height_lt
    {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s t r) :
    ∃ i' j' k' s' t' r', IsTripleTime (fun u i t => vertProj (F u i t)) e i' j' k' s' t' r' ∧
      F e j' t' 2 < F e i' s' 2 ∧ F e k' r' 2 < F e j' t' 2 ∧
      vertProj (F e i' s') = vertProj (F e i s) := by
  have e12 : vertProj (F e i s) = vertProj (F e j t) := h.eq₁₂
  have e23 : vertProj (F e j t) = vertProj (F e k r) := h.eq₂₃
  have hab : F e i s 2 ≠ F e j t 2 := fun h' =>
    h.not_sameParam₁₂ ((F e).injective (eq_of_vertProj_eq_of_apply_two_eq e12 h'))
  have hbd : F e j t 2 ≠ F e k r 2 := fun h' =>
    h.not_sameParam₂₃ ((F e).injective (eq_of_vertProj_eq_of_apply_two_eq e23 h'))
  have had : F e i s 2 ≠ F e k r 2 := fun h' =>
    h.not_sameParam₁₃ ((F e).injective (eq_of_vertProj_eq_of_apply_two_eq (e12.trans e23) h'))
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbd with h2 | h2 <;>
    rcases lt_or_gt_of_ne had with h3 | h3
  · exact ⟨k, j, i, r, t, s, h.swap₁₂.swap₂₃.swap₁₂, h2, h1, (e12.trans e23).symm⟩
  · linarith
  · exact ⟨j, k, i, t, r, s, h.swap₁₂.swap₂₃, h2, h3, e12.symm⟩
  · exact ⟨j, i, k, t, s, r, h.swap₁₂, h1, h3, e12.symm⟩
  · exact ⟨k, i, j, r, s, t, h.swap₂₃.swap₁₂, h3, h1, (e12.trans e23).symm⟩
  · exact ⟨i, k, j, s, r, t, h.swap₂₃, h3, h2, rfl⟩
  · linarith
  · exact ⟨i, j, k, s, t, r, h, h1, h2, rfl⟩

end Diagram
