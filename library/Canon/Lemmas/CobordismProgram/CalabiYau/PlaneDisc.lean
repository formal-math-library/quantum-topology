import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscReaches
import Canon.Lemmas.CobordismSingularities.MoveBody

/-!
# Round discs in every plane with every tilt

The linear map of the first two coordinates onto the plane of an orthonormal pair of `ℝ^∞` takes
the graph of the tilted times to a round disc in that plane.

## Main results

* `CobordismProgram.exists_roundDisc`: a round disc in the plane of a given orthonormal pair with
  a given tilt.
* `CobordismProgram.exists_roundDisc_plane`: the same with the tilt along the first coordinate.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))

/-- For every orthonormal pair of `ℝ^∞` and every tilt of length at most one there is a round disc
whose triples are the round points of radius less than two with that plane and tilt. -/
theorem exists_roundDisc {v : Fin 2 → ℕ → ℝ} (hv : IsOrthonormalPair v) {c : Fin 2 → ℝ}
    (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) :
    ∃ k : (roundDiscs E : SSet.{0}) _⦋0⦌,
      ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0,
        z ∈ k.1.1.1.2 (0 : Fin 1) ↔ ∃ (s : ExtSimplex 0) (w a : Fin 2 → ℝ),
          w 0 ^ 2 + w 1 ^ 2 < 4 ∧ z = roundPoint E v c p e s w a := by
  obtain ⟨N, hzero, horth⟩ := id hv
  let A : (Fin 2 → ℝ) →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun u (i : Fin N) => u 0 * v 0 i + u 1 * v 1 i
      map_add' := fun u u' => funext fun i => by simp only [Pi.add_apply]; ring
      map_smul' := fun t u => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let P : (Fin N → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun y j => ∑ i : Fin N, v j i * y i
      map_add' := fun y y' => funext fun j => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t y => funext fun j => by simp [Finset.mul_sum, mul_left_comm] }
  have hPA : ∀ u, P (A u) = u := fun u => funext fun j => by
    have h : ∀ i, ∑ r : Fin N, v j r * v i r = if j = i then 1 else 0 := fun i =>
      (Fin.sum_univ_eq_sum_range (fun r => v j r * v i r) N).trans (horth j i)
    show ∑ r : Fin N, v j r * (u 0 * v 0 r + u 1 * v 1 r) = u j
    calc ∑ r : Fin N, v j r * (u 0 * v 0 r + u 1 * v 1 r)
        = u 0 * (∑ r : Fin N, v j r * v 0 r) + u 1 * ∑ r : Fin N, v j r * v 1 r := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = u j := by
          rw [h, h]
          fin_cases j <;> simp
  have hA : ∀ u, extendZero N (A u) = u 0 • v 0 + u 1 • v 1 := fun u => funext fun r => by
    by_cases hr : r < N
    · simp [extendZero, hr, A]
    · simp [extendZero, hr, hzero _ r (not_lt.1 hr)]
  have hgraph := isDiscIntervals_discIntervals.isCutGraph_tilted hc
  obtain ⟨τ, hI, hG⟩ := CobordismSingularities.exists_strSimplex_push A P hPA
    (StrSimplex.graphSurface discIntervals (tiltedTimes c) hgraph p e)
  have hmem : ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0, z ∈ τ.graphInf ↔
      ∃ (s : ExtSimplex 0) (w a : Fin 2 → ℝ),
        w 0 ^ 2 + w 1 ^ 2 < 4 ∧ z = roundPoint E v c p e s w a := by
    have he : ∀ a : Fin 2 → ℝ, e.toBasis.equivFun.symm a = a 0 • e 0 + a 1 • e 1 := fun a => by
      simp [← e.sum_repr_symm, Fin.sum_univ_two]
    intro z
    rw [hG]
    constructor
    · rintro ⟨⟨⟨⟨w, t, s⟩, u⟩, ⟨ht, hb⟩, hu⟩, rfl⟩
      obtain rfl : t = tiltedTimes c w := ht
      refine ⟨s, w, u.1, ?_, ?_⟩
      · have h := (hb 1).1
        rw [(isDiscIntervals_discIntervals.first 1 s).1] at h
        simp [tiltedTimes] at h
        linarith
      · have hu2 : u.2 = fderiv ℝ (tiltedTimes c) w u.1 :=
          (hgraph.mem_verticalSpace ⟨rfl, hb⟩ u).1 hu
        rw [fderiv_tiltedTimes] at hu2
        exact Prod.ext (Prod.ext (Prod.ext (hA w) rfl) (Prod.ext (hA u.1) hu2))
          (congrArg (TotalSpace.mk' _ p) (he u.1))
    · rintro ⟨s, w, a, hw, rfl⟩
      have hcw : (c 0 * w 0 + c 1 * w 1) ^ 2 < 4 := by
        nlinarith [sq_nonneg (c 0 * w 1 - c 1 * w 0), sq_nonneg (c 0), sq_nonneg (c 1)]
      have hb : (tiltedTimes c w, s) ∈ boxFamily discIntervals := by
        intro i
        rw [(isDiscIntervals_discIntervals.first i s).1,
          (isDiscIntervals_discIntervals.last i s).2]
        revert i
        refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [tiltedTimes] <;>
          nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      refine ⟨⟨((w, tiltedTimes c w, s), (a, fderiv ℝ (tiltedTimes c) w a)), ⟨rfl, hb⟩,
        (hgraph.mem_verticalSpace ⟨rfl, hb⟩ _).2 rfl⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext (hA w) rfl)
        (Prod.ext (hA a) (fderiv_tiltedTimes c w a))) (congrArg (TotalSpace.mk' _ p) (he a))
  let T : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
      (fun i => (cellTop.2.unop i).len) 0 :=
    ⟨(discIntervals, fun _ : Fin 1 => τ.graphInf),
      ⟨N, fun _ => ⟨τ, hI, rfl⟩⟩, Subsingleton.pairwise⟩
  have hround : IsRoundDiscFamily E T.1.1 (T.1.2 (0 : Fin 1)) := by
    refine ⟨isDiscIntervals_discIntervals.2, fun s =>
      ⟨v, c, p, e, hv, hc, e.orthonormal, fun z hz => ?_⟩⟩
    refine (hmem z).trans ⟨?_, fun ⟨w, a, hw, h⟩ => ⟨s, w, a, hw, h⟩⟩
    rintro ⟨s', w, a, hw, rfl⟩
    obtain rfl : s' = s := hz
    exact ⟨w, a, hw, rfl⟩
  exact ⟨⟨⟨T, isNoncompactTuple_of_isRoundDiscFamily hround⟩, hround⟩, hmem⟩

/-- For every orthonormal pair of `ℝ^∞` there is a round disc in its plane tilted along the first
coordinate. -/
theorem exists_roundDisc_plane {v : Fin 2 → ℕ → ℝ} (hv : IsOrthonormalPair v) :
    ∃ k : (roundDiscs E : SSet.{0}) _⦋0⦌,
      ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0,
        z ∈ k.1.1.1.2 (0 : Fin 1) ↔ ∃ (s : ExtSimplex 0) (w a : Fin 2 → ℝ),
          w 0 ^ 2 + w 1 ^ 2 < 4 ∧ z = roundPoint E v ![1, 0] p e s w a :=
  exists_roundDisc p e hv (by simp)

end CobordismProgram
