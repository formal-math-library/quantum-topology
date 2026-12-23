/-
The two cores of the pair: explicit curves in the model of the sheet.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RoundedCorners
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunsAlong
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CoreRibbons

/-!
# The two cores of the pair

The cores are the polygons `pairCorePolygons` with the corners rounded.  Each turn is split at a
share of the next edge, one half but at seven vertices; then on two intervals between breaks in a
row an integer functional that vanishes on the field is positive on the velocity, which is decided
by comparisons of integers.  So the ribbons and the strands of curves near the polygons apply.

## Main definitions and results

* `FarFloer.HaydenSundberg.pairCore`;
* `FarFloer.HaydenSundberg.exists_pairCore_breaks`;
* `FarFloer.HaydenSundberg.pairCore_mem_region`, `FarFloer.HaydenSundberg.slabFun_pairCore`,
  `FarFloer.HaydenSundberg.pairCore_injective`, `FarFloer.HaydenSundberg.exists_pairCore_strands`.
-/

open Set Knot Knot.PolygonChain
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The radius of the turns on the scale of the edges. -/
def pairRounding : ℝ :=
  1/1000000000000

/-- The vertices of a core in space, numbered by the integers. -/
def coreVertex (i : Fin 2) : ℤ → E3 :=
  cyclicPoint ((200000 : ℕ) : ℝ)⁻¹ (pairCorePolygons i)

/-- **The cores.** -/
def pairCore (i : Fin 2) (t : ℝ) : E3 :=
  cornerRun pairRounding (coreVertex i) (t * (pairCorePolygons i).length / (2 * Real.pi))

/-- The radius is positive and small. -/
theorem pairRounding_mem : 0 < pairRounding ∧ pairRounding < 1/2 := by
  norm_num [pairRounding]

/-- The cores have vertices. -/
theorem length_pairCorePolygons_pos (i : Fin 2) : 0 < (pairCorePolygons i).length := by
  fin_cases i <;> simp [pairCorePolygons]

/-- The vertices come back. -/
theorem coreVertex_add_length (i : Fin 2) (k : ℤ) :
    coreVertex i (k + (pairCorePolygons i).length) = coreVertex i k := by
  simp only [coreVertex, cyclicPoint, Int.add_emod_right]

/-- The vertex with the number `a` of a core. -/
def coreEnd (i : Fin 2) (a : ℕ) : Point :=
  (pairCorePolygons i).getD (a % (pairCorePolygons i).length) (0, 0, 0)

/-- The vertices in space by their numbers. -/
theorem exists_coreEnd (i : Fin 2) (k : ℤ) :
    ∃ a < (pairCorePolygons i).length, (a : ℤ) = k % (pairCorePolygons i).length ∧
      ∀ j : ℕ, coreVertex i (k + j) = point ((200000 : ℕ) : ℝ)⁻¹ (coreEnd i (a + j)) := by
  have hpos := length_pairCorePolygons_pos i
  set N := (pairCorePolygons i).length
  have h₀ := Int.emod_nonneg k (show (N : ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos k (show (0 : ℤ) < N by omega)
  refine ⟨(k % N).toNat, by omega, Int.toNat_of_nonneg h₀, fun j => ?_⟩
  rw [coreVertex, cyclicPoint, coreEnd, ← Int.toNat_natCast (((k % N).toNat + j) % N),
    Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg h₀, Int.emod_add_emod]

/-- The share of the next edge at the break in a turn, in fortieths. -/
def breakShare (i : Fin 2) (a : ℕ) : ℕ :=
  match (i : ℕ), a with
  | 0, 41 => 4
  | 0, 81 => 23
  | 0, 82 => 2
  | 0, 84 => 1
  | 0, 86 => 38
  | 0, 88 => 15
  | 0, 89 => 6
  | _, _ => 20

/-- A share is neither nothing nor all. -/
theorem breakShare_mem (i : Fin 2) (a : ℕ) : 0 < breakShare i a ∧ breakShare i a < 40 := by
  unfold breakShare
  split <;> norm_num

/-- Integer vectors normal to the field. -/
def normalVectors : List Point :=
  [(-3, 20, -33), (1, -18, 31), (-11, -6, 19), (9, 8, -21), (-31, 14, -1), (42, -25, 12),
    (-2, -15, 28), (33, 1, -27), (18, -1, -12), (-19, 2, 11), (-16, -1, 14), (7, 10, -23),
    (1, 16, -29), (-49, 66, -79)]

/-- The value of the vector `w` on the edge from the vertex `a` of a core. -/
def edgeDot (w : Point) (i : Fin 2) (a : ℕ) : ℤ :=
  dot w (diff (coreEnd i (a + 1)) (coreEnd i a))

set_option maxRecDepth 100000 in
/-- Between two breaks a normal vector is positive on both edges and at both breaks. -/
theorem pairCore_turns : ∀ (i : Fin 2) (a : Fin (pairCorePolygons i).length),
    ∃ w ∈ normalVectors, dot w (13, 30, 17) = 0 ∧
      0 < edgeDot w i a ∧ 0 < edgeDot w i (a + 1) ∧
      0 < breakShare i a * edgeDot w i a +
        (40 - breakShare i a : ℤ) * edgeDot w i (a + ((pairCorePolygons i).length - 1)) ∧
      0 < breakShare i ((a + 2) % (pairCorePolygons i).length) * edgeDot w i (a + 2) +
        (40 - breakShare i ((a + 2) % (pairCorePolygons i).length) : ℤ) * edgeDot w i (a + 1) := by
  decide +kernel

/-- An edge is at most 3000 units of the sheet long. -/
theorem coreEdge_small : ∀ (i : Fin 2) (a : Fin (pairCorePolygons i).length),
    |(coreEnd i (a + 1)).1 - (coreEnd i a).1| + |(coreEnd i (a + 1)).2.1 - (coreEnd i a).2.1| +
      |(coreEnd i (a + 1)).2.2 - (coreEnd i a).2.2| ≤ 600000000 := by
  decide +kernel

/-- An edge is at most 3000 units long. -/
theorem norm_coreVertex_sub_le (i : Fin 2) (k : ℤ) :
    ‖coreVertex i (k + 1) - coreVertex i k‖ ≤ 3000 := by
  obtain ⟨a, ha, -, he⟩ := exists_coreEnd i k
  have h₀ := he 0
  have h₁ := he 1
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h₀ h₁
  have h := (Int.cast_le (R := ℝ)).2 (coreEdge_small i ⟨a, ha⟩)
  push_cast at h
  rw [h₁, h₀, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, point_zero, point_one,
    point_two]
  generalize hx : ((coreEnd i (a + 1)).1 : ℝ) - (coreEnd i a).1 = x at h
  generalize hy : ((coreEnd i (a + 1)).2.1 : ℝ) - (coreEnd i a).2.1 = y at h
  generalize hz : ((coreEnd i (a + 1)).2.2 : ℝ) - (coreEnd i a).2.2 = z at h
  simp only [← mul_sub, hx, hy, hz, mul_pow, ← mul_add]
  have h2 := mul_self_le_mul_self (by positivity) h
  norm_num
  linarith [sq_abs x, sq_abs y, sq_abs z, mul_nonneg (abs_nonneg x) (abs_nonneg y),
    mul_nonneg (abs_nonneg x) (abs_nonneg z), mul_nonneg (abs_nonneg y) (abs_nonneg z)]

/-! ### The curves -/

/-- The cores are smooth. -/
theorem contDiff_pairCore (i : Fin 2) : ContDiff ℝ ∞ (pairCore i) :=
  (contDiff_cornerRun pairRounding_mem.1 pairRounding_mem.2).comp
    ((contDiff_id.mul contDiff_const).div_const _)

/-- The cores are closed. -/
theorem periodic_pairCore (i : Fin 2) : Function.Periodic (pairCore i) (2 * Real.pi) := fun t => by
  rw [pairCore, show (t + 2 * Real.pi) * (pairCorePolygons i).length / (2 * Real.pi) =
    t * (pairCorePolygons i).length / (2 * Real.pi) + (pairCorePolygons i).length by
      field_simp [Real.pi_ne_zero]]
  exact periodic_cornerRun (coreVertex_add_length i) _

/-- **Between two turns a core is straight.** -/
theorem pairCore_eq_line (i : Fin 2) (k : ℤ) {t : ℝ}
    (h : t * (pairCorePolygons i).length / (2 * Real.pi) ∈
      Icc (k + pairRounding) (k + 1 - pairRounding)) :
    pairCore i t = coreVertex i k + (t * (pairCorePolygons i).length / (2 * Real.pi) - k) •
      (coreVertex i (k + 1) - coreVertex i k) :=
  cornerRun_eq_line pairRounding_mem.1 pairRounding_mem.2 h

/-- The velocity of a core. -/
theorem hasDerivAt_pairCore (i : Fin 2) (t : ℝ) : HasDerivAt (pairCore i)
    (((pairCorePolygons i).length / (2 * Real.pi) : ℝ) • deriv (cornerRun pairRounding
      (coreVertex i)) (t * (pairCorePolygons i).length / (2 * Real.pi))) t := by
  have h := (((contDiff_cornerRun pairRounding_mem.1 pairRounding_mem.2).differentiable
    (by simp)) _).hasDerivAt.scomp t (h := fun t : ℝ =>
      t * (pairCorePolygons i).length / (2 * Real.pi))
    (((hasDerivAt_id t).mul_const _).div_const _) (g₁ := cornerRun pairRounding (coreVertex i))
  rwa [one_mul] at h

/-- **Breaks in the turns**: between two in a row a core is within `1/10000000` of the edge and
of the vertices at its ends, and over two intervals in a row a vector normal to the field is
positive on both edges and on the velocity; the breaks are within less than the radius of the
vertices on the scale of the edges. -/
theorem exists_pairCore_breaks : ∃ e : Fin 2 → ℤ → ℝ, (∀ i k, e i k < e i (k + 1)) ∧
    (∀ i k, e i (k + (pairCorePolygons i).length) = e i k + 2 * Real.pi) ∧
    (∀ i k, ∀ t ∈ Icc (e i k) (e i (k + 1)),
      ∃ x ∈ segment ℝ (coreVertex i k) (coreVertex i (k + 1)),
        ‖pairCore i t - x‖ ≤ 1/10000000) ∧
    (∀ i k, ‖pairCore i (e i k) - coreVertex i k‖ ≤ 1/10000000) ∧
    (∀ i k, ∃ w : E3, ⟪pairCoreField, w⟫_ℝ = 0 ∧
      0 < ⟪coreVertex i (k + 1) - coreVertex i k, w⟫_ℝ ∧
      0 < ⟪coreVertex i (k + 2) - coreVertex i (k + 1), w⟫_ℝ ∧
      ∀ t ∈ Icc (e i k) (e i (k + 2)), 0 < ⟪deriv (pairCore i) t, w⟫_ℝ) ∧
    ∀ i k, |e i k * (pairCorePolygons i).length / (2 * Real.pi) - k| < pairRounding := by
  obtain ⟨hρ, hρ4⟩ := pairRounding_mem
  have hr : pairRounding = 1/1000000000000 := rfl
  set ρ := pairRounding
  have hπ := Real.two_pi_pos
  have hsh : ∀ (i : Fin 2) (a : ℕ), ∃ d ∈ Icc (-ρ) ρ, turnShare ρ d = breakShare i a / 40 :=
    fun i a => by
    refine intermediate_value_Icc (by linarith) contDiff_turnShare.continuous.continuousOn ⟨?_, ?_⟩
    · rw [turnShare_of_le hρ le_rfl]
      positivity
    · rw [turnShare_of_ge hρ le_rfl, div_le_one (by norm_num)]
      exact_mod_cast (breakShare_mem i a).2.le
  choose d hd hdv using hsh
  let N : Fin 2 → ℕ := fun i => (pairCorePolygons i).length
  have hN : ∀ i, (0 : ℝ) < N i := fun i => Nat.cast_pos.2 (length_pairCorePolygons_pos i)
  let δ : Fin 2 → ℤ → ℝ := fun i k => d i (k % N i).toNat
  have hδ : ∀ i k, |δ i k| ≤ ρ := fun i k => abs_le.2 (hd i _)
  have hscale : ∀ i (x : ℝ), x * (2 * Real.pi) / N i * N i / (2 * Real.pi) = x := fun i x => by
    have := (hN i).ne'
    field_simp
  have hconv : ∀ i (a b t : ℝ), t ∈ Icc (a * (2 * Real.pi) / N i) (b * (2 * Real.pi) / N i) →
      t * N i / (2 * Real.pi) ∈ Icc a b := fun i a b t ht => by
    rw [mem_Icc, div_le_iff₀ (hN i), le_div_iff₀ (hN i)] at ht
    rwa [mem_Icc, le_div_iff₀ hπ, div_le_iff₀ hπ]
  refine ⟨fun i k => ((k : ℝ) + δ i k) * (2 * Real.pi) / N i, fun i k => ?_, fun i k => ?_,
    fun i k t ht => ?_, fun i k => ?_, fun i k => ?_, fun i k => ?_⟩
  · refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ hπ) (hN i)
    push_cast
    linarith [(abs_le.1 (hδ i k)).2, (abs_le.1 (hδ i (k + 1))).1]
  · have := (hN i).ne'
    simp only [δ, N, Int.add_emod_right] at this ⊢
    push_cast
    field_simp
    ring
  · obtain ⟨h₁, h₂⟩ := hconv i _ _ t ht
    push_cast at h₂
    obtain ⟨x, hx, hd'⟩ := exists_mem_segment_near hρ hρ4 (norm_coreVertex_sub_le i) (k := k)
      (τ := t * N i / (2 * Real.pi))
      ⟨by linarith [(abs_le.1 (hδ i k)).1], by linarith [(abs_le.1 (hδ i (k + 1))).2]⟩
    exact ⟨x, hx, hd'.trans (by rw [hr]; norm_num)⟩
  · show ‖cornerRun ρ (coreVertex i) (_ * (N i : ℝ) / (2 * Real.pi)) - _‖ ≤ _
    rw [hscale, cornerRun_eq_piece hρ hρ4 (k := k) (by
      rw [add_sub_cancel_left]; linarith [hδ i k]), cornerPiece]
    obtain ⟨a₀, a₁⟩ := softRamp_mem hρ (s := (k : ℝ) + δ i k - k)
      (by rw [add_sub_cancel_left]; exact (le_abs_self _).trans (hδ i k))
    obtain ⟨b₀, b₁⟩ := softRamp_mem hρ (s := (k : ℝ) - (k + δ i k))
      (by rw [sub_add_cancel_left]; exact (neg_le_abs _).trans (hδ i k))
    rw [add_sub_assoc, add_sub_cancel_left]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg a₀, Real.norm_of_nonneg b₀]
    have hk := norm_coreVertex_sub_le i (k - 1)
    rw [sub_add_cancel] at hk
    linarith [mul_le_mul a₁ (norm_coreVertex_sub_le i k) (norm_nonneg _) hρ.le,
      mul_le_mul b₁ hk (norm_nonneg _) hρ.le, hr]
  · obtain ⟨a, ha, hak, he⟩ := exists_coreEnd i k
    obtain ⟨w, -, hw, hw₁, hw₂, hw₀, hw₃⟩ := pairCore_turns i ⟨a, ha⟩
    refine ⟨point 1 w, ?_⟩
    set f : E3 →L[ℝ] ℝ := innerSL ℝ (point 1 w) with hfdef
    have hin : ∀ p : E3, ⟪p, point 1 w⟫_ℝ = f p := fun p => by
      rw [hfdef, innerSL_apply_apply, real_inner_comm]
    have hf : ∀ A : Point, f (point ((200000 : ℕ) : ℝ)⁻¹ A) = 1/200000 * ((dot w A : ℤ) : ℝ) :=
      fun A => by
      simp [hfdef, PiLp.inner_apply, Fin.sum_univ_three, dot]
      ring
    have hedge : ∀ j : ℕ, f (coreVertex i (k + j + 1) - coreVertex i (k + j)) =
        1/200000 * (edgeDot w i (a + j) : ℝ) := fun j => by
      rw [show k + j + 1 = k + ((j + 1 : ℕ) : ℤ) by push_cast; ring, he, he, map_sub, hf, hf,
        edgeDot, ← add_assoc]
      simp only [dot, diff]
      push_cast
      ring
    have e₀ := hedge 0
    have e₁ := hedge 1
    have e₂ := hedge 2
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
      show k + 1 + 1 = k + 2 by ring, show k + 2 + 1 = k + 3 by ring] at e₀ e₁ e₂
    have e₉ := hedge (N i - 1)
    have hlast : k + ((N i - 1 : ℕ) : ℤ) = k - 1 + N i := by
      have : 0 < N i := length_pairCorePolygons_pos i
      omega
    rw [hlast, coreVertex_add_length, show k - 1 + (N i : ℤ) + 1 = k + N i by ring,
      coreVertex_add_length] at e₉
    rify at hw₀ hw₁ hw₂ hw₃
    have hs₀ : turnShare ρ (δ i k) = breakShare i a / 40 := by
      simp only [δ, hdv]
      rw [← hak]
      simp
    have hs₂ : turnShare ρ (δ i (k + 2)) = breakShare i ((a + 2) % N i) / 40 := by
      simp only [δ, hdv]
      rw [show ((k + 2) % (N i : ℤ)).toNat = (a + 2) % N i by
        rw [← Int.emod_add_emod, ← hak,
          show ((a : ℤ) + 2) % (N i : ℤ) = (((a + 2) % N i : ℕ) : ℤ) by push_cast; ring_nf,
          Int.toNat_natCast]]
    simp only [hin]
    refine ⟨?_, by rw [e₀]; linarith, by rw [e₁]; linarith, fun t ht => ?_⟩
    · rw [pairCoreField, hf, hw]
      norm_num
    · rw [(hasDerivAt_pairCore i t).deriv, map_smul, smul_eq_mul]
      have h' := hconv i _ _ t ht
      push_cast at h'
      refine mul_pos (div_pos (hN i) hπ) (cornerRun_advances_between hρ hρ4
        (by rw [e₀]; linarith) (by rw [e₁]; linarith) (hδ i k) (hδ i (k + 2)) ?_ ?_ h')
      · rw [e₀, e₉, hs₀]
        linarith
      · rw [e₂, e₁, hs₂]
        linarith
  · rw [hscale, add_sub_cancel_left]
    have hv := hdv i (k % N i).toNat
    obtain ⟨hs₀, hs₁⟩ := breakShare_mem i (k % N i).toNat
    have hs₀ : (0 : ℝ) < breakShare i (k % N i).toNat := Nat.cast_pos.2 hs₀
    have hs₁ : (breakShare i (k % N i).toNat : ℝ) < 40 := by exact_mod_cast hs₁
    refine abs_lt.2 ⟨(lt_of_le_of_ne (abs_le.1 (hδ i k)).1 fun h => ?_),
      (lt_of_le_of_ne (abs_le.1 (hδ i k)).2 fun h => ?_)⟩
    · rw [turnShare_of_le hρ h.symm.le] at hv
      linarith
    · rw [turnShare_of_ge hρ h.ge] at hv
      linarith

/-- The cores are immersed. -/
theorem deriv_pairCore_ne_zero (i : Fin 2) (t : ℝ) : deriv (pairCore i) t ≠ 0 := by
  obtain ⟨hρ, hρ4⟩ := pairRounding_mem
  set τ := t * (pairCorePolygons i).length / (2 * Real.pi) with hτ
  set k := ⌊τ - pairRounding⌋
  obtain ⟨e, -, -, -, -, hw, -⟩ := exists_pairCore_breaks
  obtain ⟨w, -, h₁, h₂, -⟩ := hw i k
  rw [real_inner_comm] at h₁ h₂
  have hpos := cornerRun_advances (f := innerSL ℝ w) hρ hρ4 (v := coreVertex i) (τ := τ) h₁ h₂
    ⟨by linarith [Int.floor_le (τ - pairRounding)],
      by linarith [Int.lt_floor_add_one (τ - pairRounding)]⟩
  rw [(hasDerivAt_pairCore i t).deriv]
  refine smul_ne_zero (div_ne_zero ?_ Real.two_pi_pos.ne') fun h => ?_
  · exact Nat.cast_ne_zero.2 (length_pairCorePolygons_pos i).ne'
  · rw [← hτ] at h
    rw [h, map_zero] at hpos
    exact lt_irrefl _ hpos

/-! ### What the tower takes -/

/-- Breaks of the cores numbered by natural numbers, in the shape of the lemmas on curves near
the two polygons. -/
theorem exists_pairCore_natBreaks : ∃ e : Fin 2 → ℕ → ℝ, (∀ i, StrictMono (e i)) ∧
    (∀ i k, e i (k + (pairCorePolygons i).length) = e i k + 2 * Real.pi) ∧
    (∀ i k, ∀ t ∈ Icc (e i k) (e i (k + 1)), ∃ x ∈ segment ℝ
      (point ((200000 : ℕ) : ℝ)⁻¹
        ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0)))
      (point ((200000 : ℕ) : ℝ)⁻¹
        ((pairCorePolygons i).getD ((k + 1) % (pairCorePolygons i).length) (0, 0, 0))),
      ‖pairCore i t - x‖ ≤ 1/10000000) ∧
    (∀ i k, ‖pairCore i (e i k) - point ((200000 : ℕ) : ℝ)⁻¹
      ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0))‖ ≤ 1/10000000) ∧
    ∀ i k, ∃ w : E3, ⟪pairCoreField, w⟫_ℝ = 0 ∧
      ∀ t ∈ Icc (e i k) (e i (k + 2)), 0 < ⟪deriv (pairCore i) t, w⟫_ℝ := by
  obtain ⟨e, hlt, hper, hnear, hvert, hturn, -⟩ := exists_pairCore_breaks
  have hv : ∀ i (k : ℕ), coreVertex i k = point ((200000 : ℕ) : ℝ)⁻¹
      ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0)) := fun i k => by
    rw [coreVertex, cyclicPoint, ← Int.natCast_emod, Int.toNat_natCast]
  refine ⟨fun i k => e i k, fun i => strictMono_nat_of_lt_succ fun k => by
    push_cast; exact hlt i k, fun i k => by push_cast; exact hper i k, fun i k => ?_,
    fun i k => hv i k ▸ hvert i k, fun i k => ?_⟩
  · rw [← hv, ← hv]
    push_cast
    exact hnear i k
  · obtain ⟨w, hw₀, -, -, hw⟩ := hturn i k
    exact ⟨w, hw₀, by push_cast; exact hw⟩

/-- **The ribbons, as wide again, are in the region that is placed.** -/
theorem pairCore_mem_region (i : Fin 2) (t : ℝ) {s : ℝ} (hs : |s| ≤ 2) :
    pairCore i t + s • pairCoreField ∈ pairSheet.modelRegion := by
  obtain ⟨e, -, hper, hnear, -⟩ := exists_pairCore_natBreaks
  exact coreRibbon_mem_region periodic_pairCore hper (fun i k t ht =>
    (hnear i k t ht).imp fun x h => ⟨h.1, h.2.trans (by norm_num)⟩) i t hs

/-- **Along the ribbons the outer slab has its least value.** -/
theorem slabFun_pairCore (i : Fin 2) (t : ℝ) {s : ℝ} (hs : |s| ≤ 2) :
    pairSheet.slabFun (pairCore i t + s • pairCoreField) = 1/2 := by
  obtain ⟨e, -, hper, hnear, -⟩ := exists_pairCore_natBreaks
  exact coreRibbon_slabFun periodic_pairCore hper (fun i k t ht =>
    (hnear i k t ht).imp fun x h => ⟨h.1, h.2.trans (by norm_num)⟩) i t hs

/-- **The ribbons of the cores are embedded.** -/
theorem pairCore_injective (i j : Fin 2) (t s t' s' : ℝ) (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : pairCore i t + s • pairCoreField = pairCore j t' + s' • pairCoreField) :
    i = j ∧ s = s' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  obtain ⟨e, he, hper, hnear, -, hturn⟩ := exists_pairCore_natBreaks
  exact coreRibbon_injective periodic_pairCore he hper
    (fun i k t ht => (hnear i k t ht).imp fun x h => ⟨h.1, h.2.trans (by norm_num)⟩)
    (fun i => (contDiff_pairCore i).differentiable (by simp)) hturn i j t s t' s' hs hs' h

/-- **The strands of the cores.** -/
theorem exists_pairCore_strands :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (strand : σ → Fin 2)
      (p q rep : σ → E3) (src tgt : σ → σ) (w : Fin 2 → σ → ℤ),
      (∀ s, 0 < pairSheet.across (p s)) ∧ (∀ s, pairSheet.across (q s) < 0) ∧
      (∀ s, JoinedIn ((⋃ i, range (pairCore i)) ∩ pairSheet.bore (![2, 3] (strand s)))
        (p s) (q s)) ∧
      (∀ s, JoinedIn ((⋃ i, range (pairCore i)) ∩ pairSheet.core) (p s) (rep (src s))) ∧
      (∀ s, JoinedIn ((⋃ i, range (pairCore i)) ∩ pairSheet.core) (q s) (rep (tgt s))) ∧
      (∀ i j, ∑ s, (if strand s = i then w j s else 0) = if i = j then 1 else 0) ∧
      ∀ j l, ∑ s, (if src s = l then w j s else 0) = ∑ s, if tgt s = l then w j s else 0 := by
  obtain ⟨e, he, hper, hnear, hvert, -⟩ := exists_pairCore_natBreaks
  refine exists_pairStrands (fun i => (contDiff_pairCore i).continuous) (fun i t => ?_) e he
    (fun i k => by rw [hper]; exact periodic_pairCore i _)
    (fun i k t ht => (hnear i k t ht).imp fun x h => ⟨h.1, h.2.trans (by norm_num)⟩)
    fun i k => (hvert i k).trans (by norm_num)
  have h := slabFun_pairCore i t (s := 0) (by simp)
  rw [zero_smul, add_zero] at h
  rw [h]
  norm_num

end FarFloer.HaydenSundberg

end
