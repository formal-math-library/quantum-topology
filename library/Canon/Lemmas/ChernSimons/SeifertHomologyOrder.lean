/-
The order of the first homology of a Seifert space.
-/
import Canon.ChernSimons.SeifertEigenvalue
import Canon.Lemmas.Aarhus.SeifertHomology
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Manifold3.RationalHomologySphere

/-!
# The order of the first homology of a Seifert space

The Seifert space `X (p₁/q₁, …, p_n/q_n)` is the surgery on `n` unlinked circles with the
coefficients `p_j / q_j` and one further circle with coefficient `0` that links each of them once.
Its first homology has the order `|H|`, where `H = P ∑ q_j / p_j` and `P = ∏ p_j`.

## Main results

* `ChernSimons.firstHomologyOrder_eq_natAbs_seifertH`: the order of the first homology is `|H|`.
* `ChernSimons.isRationalHomologySphere_iff_seifertH_ne_zero`: the Seifert space is a rational
  homology sphere if and only if `H ≠ 0`.
-/

universe u

open scoped Manifold ContDiff

namespace ChernSimons

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
  {T : Knot.Tube L.toSphere} {p : Fin n → ℕ} {q : Fin n → ℤ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The order of the first homology of a Seifert space is `|H|`.**  Let the component `0` of a
link have linking number `1` with every other component, and let the other components have linking
number `0` with each other.  The surgery with coefficient `0` on the component `0` and `p j / q j`
on the others has first homology of order `|seifertH p q|`, `0` standing for an infinite group. -/
theorem firstHomologyOrder_eq_natAbs_seifertH (h1 : ∀ j : Fin n, L.linkingNumber 0 j.succ = 1)
    (h0 : ∀ i j : Fin n, i ≠ j → L.linkingNumber i.succ j.succ = 0) (hT : T.IsZeroFramed)
    (hp : ∀ j, p j ≠ 0)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (Fin.cons 0 fun j => (p j : ℤ)) (Fin.cons 1 q) o) :
    Manifold3.firstHomologyOrder M = (seifertH p q).natAbs := by
  have h := hs.firstHomologyOrder_of_star h1 h0 hT fun j => Int.natCast_ne_zero.2 (hp j)
  have hH : (∑ j, (q j : ℚ) / ((p j : ℤ) : ℚ)) * ∏ j, ((p j : ℤ) : ℚ) = seifertH p q := by
    rw [seifertH, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : p j ∣ ∏ m, p m := Finset.dvd_prod_of_mem p (Finset.mem_univ j)
    have hj : (p j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hp j)
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd hj, Nat.cast_prod]
    ring
  rw [Int.cast_zero, zero_sub, abs_neg, ← Finset.abs_prod, ← abs_mul, hH, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast] at h
  exact_mod_cast h

/-- A Seifert space, as the surgery on a circle with coefficient `0` and unlinked circles around it
with coefficients `p j / q j`, is a rational homology sphere if and only if `H` does not vanish. -/
theorem isRationalHomologySphere_iff_seifertH_ne_zero
    (h1 : ∀ j : Fin n, L.linkingNumber 0 j.succ = 1)
    (h0 : ∀ i j : Fin n, i ≠ j → L.linkingNumber i.succ j.succ = 0) (hT : T.IsZeroFramed)
    (hp : ∀ j, p j ≠ 0)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (Fin.cons 0 fun j => (p j : ℤ)) (Fin.cons 1 q) o) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M ↔ seifertH p q ≠ 0 := by
  rw [← Int.natAbs_ne_zero, ← firstHomologyOrder_eq_natAbs_seifertH h1 h0 hT hp hs]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2.2.2.2.2
    exact Nat.card_pos.ne'
  · have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    have := hs.pathConnectedSpace
    obtain ⟨hM, -, e, g, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := hs
    exact ⟨by simp, hM, Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue,
      inferInstance, inferInstance, Nat.finite_of_card_ne_zero h⟩

end ChernSimons
