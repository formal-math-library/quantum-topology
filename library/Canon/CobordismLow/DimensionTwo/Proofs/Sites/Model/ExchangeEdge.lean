import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Exchange

/-!
# The signs of the saddle passing a cusp

Over the one-simplex the coefficient of the square term runs from one sign to the other.  Members
with the same coefficients along two simplices of parameters are the same.

## Main definitions

* `CobordismLow.Sites.Exchange.edgeSign`, `endSign`: the running sign and its values at the ends.

## Main results

* `CobordismLow.Sites.Exchange.IsAdmissible.labelled_congr`
* `CobordismLow.Sites.Exchange.map_const_apply_one`: the running sign at the vertices.
-/

open CategoryTheory Simplicial Opposite Set Function Canon.Bordism
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites.Exchange

variable {P P' : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace P'] [T2Space P']
  {r s : C(P, ℝ)} {M : C(P, Fin 2 → Fin 2 → ℝ)} {r' s' : C(P', ℝ)}
  {M' : C(P', Fin 2 → Fin 2 → ℝ)} {k : Fin 2 → ℕ} {D : MovingGrid P k} {D' : MovingGrid P' k}
  {num m : ℕ} {R : Fin num → Set ((Fin 2 → ℝ) × P)} {R' : Fin num → Set ((Fin 2 → ℝ) × P')}
  {a : SimplexCategory}

/-- Members with the same coefficients, frames, grid and regions along two simplices of
parameters are the same. -/
theorem IsAdmissible.labelled_congr (h : IsAdmissible r s M D R)
    (h' : IsAdmissible r' s' M' D' R') (label : Fin num → Fin m)
    (g : C(Canon.TopologicalSimplex a.len, P)) (g' : C(Canon.TopologicalSimplex a.len, P'))
    (hr : ∀ x, r (g x) = r' (g' x)) (hs : ∀ x, s (g x) = s' (g' x))
    (hM : ∀ x, M (g x) = M' (g' x)) (hI : D.grid g = D'.grid g')
    (hspan : ∀ x, D.span (g x) = D'.span (g' x))
    (hR : ∀ i u x, (u, g x) ∈ R i ↔ (u, g' x) ∈ R' i) :
    h.labelled label g = h'.labelled label g' := by
  have ht : ∀ u x, times r s (u, g x) = times r' s' (u, g' x) := fun u x ↦ by
    simp only [times, hr, hs]
  refine (h.isPlaced (label := label)).labelled_congr (fun _ ↦ (continuous_tag M).continuousOn) g
    (h'.isPlaced (label := label)) (fun _ ↦ (continuous_tag M').continuousOn) g' (Equiv.refl _)
    (fun _ ↦ rfl) (fun i u x ↦ ?_) hI (fun i u x _ ↦ ?_) (fun i u x j _ ↦ ?_) fun i u x _ ↦ ?_
  · simp only [Equiv.refl_apply, mem_inter_iff, mem_ofPred_eq, ht, hspan, hR]
  · show inclLinear 2 1 (fun _ ↦ u 1, times r' s' (u, g' x)) =
      inclLinear 2 1 (fun _ ↦ u 1, times r s (u, g x))
    rw [ht]
  · show inclLinear 2 1 ((patches r' s' M' D' R' label).deriv i (u, g' x) (M' (g' x) j)) =
      inclLinear 2 1 ((patches r s M D R label).deriv i (u, g x) (M (g x) j))
    rw [deriv_patches, deriv_patches, hr, hs, hM]
  · simp only [tag, hM]

/-- The sign running from one to minus one along the one-simplex. -/
def edgeSign : C(Canon.TopologicalSimplex 1, ℝ) :=
  ⟨fun x ↦ 1 - 2 * x.1 1,
    continuous_const.sub
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

/-- The sign stays between minus one and one. -/
theorem abs_edgeSign_le (x : Canon.TopologicalSimplex 1) : |edgeSign x| ≤ 1 := by
  have h₀ := x.2.1 1
  have h₁ : x.1 1 ≤ 1 := x.2.2 ▸ Finset.single_le_sum (fun i _ ↦ x.2.1 i) (Finset.mem_univ 1)
  show abs (1 - 2 * x.1 1) ≤ 1
  rw [abs_le]
  constructor <;> linarith

/-- The sign at the two ends. -/
def endSign : Fin 2 → ℝ := ![1, -1]

/-- The end signs are signs. -/
theorem endSign_eq (j : Fin 2) : endSign j = 1 ∨ endSign j = -1 := by
  fin_cases j <;> simp [endSign]

/-- A vertex of the one-simplex. -/
theorem map_const_apply_one (j : Fin 2) (x : Canon.TopologicalSimplex 0) :
    edgeSign (Canon.TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) x) = endSign j := by
  have hx : x = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subtype.ext (funext fun i ↦ by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simpa using x.2.2)
  have h : Canon.TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) x =
      stdSimplex.vertex (S := ℝ) j := by
    rw [hx]
    exact stdSimplex.map_vertex _ _
  rw [h]
  show 1 - 2 * (stdSimplex.vertex (S := ℝ) j : Fin 2 → ℝ) 1 = endSign j
  fin_cases j <;> norm_num [endSign]

end CobordismLow.Sites.Exchange
