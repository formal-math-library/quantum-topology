/-
The images of the passages under the map of the profiles, piece by piece.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageBlocks
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairBundles

/-!
# The profiles on the passages

The map of the profiles takes a passage through the moving bore at the offset `δ` to a curve over
the height `u`.  Its point in the plane is put together from three runs, for the centre, the scale
and the frame, whose knots and values are integers in the units of the polygons.  Between two times
of change at most one of them moves, so there the point goes straight from one vertex of the image
polygon to the next and the curve advances along that piece.

## Main definitions and results

* `FarFloer.HaydenSundberg.profileCurve`, `FarFloer.HaydenSundberg.profilePlace_passage`.
* `FarFloer.HaydenSundberg.exists_profilePlane_piece`,
  `FarFloer.HaydenSundberg.hasDerivAt_profileCurve`.
-/

open Set Filter Complex
open Knot.PolygonChain (Point)
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The runs in integers -/

/-- The times of the stops of the centre in units of `1/3931200`. -/
def pathKnotTime (p : ℕ) : ℤ :=
  -3144960 + 3328 * (pathKnot.getD p 1890 : ℕ)

/-- The stops of the centre as offsets, in fine units. -/
def pathKnotValue (s : Fin 2) (p : ℕ) : ℤ × ℤ :=
  (pathOffsets s).getD
    ([0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 11, 12, 13, 13, 14, 15, 15, 16, 17, 18, 19, 19,
      20, 21, 21].getD p 21) (0, 0)

/-- The times of the knots of the scale. -/
def scaleKnotTime (j : ℕ) : ℤ :=
  if j < 10 then -3931200 + 60480 * (([0, 1, 3, 4, 6, 7, 9, 10, 12, 13].getD j 13 : ℕ) : ℤ)
  else 3538080 + 30240 * (([0, 1, 3, 4, 6, 7, 9, 10, 12, 13].getD (j - 10) 13 : ℕ) : ℤ)

/-- The values of the scale in `20000`ths. -/
def scaleKnotValue (j : ℕ) : ℤ :=
  [20000, 20000, 10000, 10000, 5000, 5000, 2500, 2500, 1000, 1000,
    1000, 1000, 2500, 2500, 5000, 5000, 10000, 10000].getD j 20000

/-- The times of the knots of the frame. -/
def frameKnotTime (j : ℕ) : ℤ :=
  3144960 + 4095 * ((j / 7 * 12 + [0, 1, 4, 5, 7, 8].getD (j % 7) 11 : ℕ) : ℤ)

/-- The frames of a quarter as pairs of integer vectors. -/
def quarterValue (r : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  [((1, 0), (0, 1)), ((1, 0), (0, 1)), ((1, 0), (-1, 1)), ((1, 0), (-1, 1)), ((1, 1), (-1, 0)),
    ((1, 1), (-1, 0))].getD r ((0, 1), (-1, 0))

/-- The frames at the knots. -/
def frameKnotValue (j : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (quarterTurn (j / 7) (quarterValue (j % 7)).1, quarterTurn (j / 7) (quarterValue (j % 7)).2)

/-- The point that the values of the three runs give to the coarse offset `d`, in fine units. -/
def knotPlane (s : Fin 2) (d : ℤ × ℤ) (p q f : ℕ) : ℤ × ℤ :=
  let F := frameKnotValue f
  (fineCentre s + (pathKnotValue s p).1 + scaleKnotValue q * (d.1 * F.1.1 + d.2 * F.2.1),
    (pathKnotValue s p).2 + scaleKnotValue q * (d.1 * F.1.2 + d.2 * F.2.2))

/-- The interval `j` between the times of change lies between the knots `k` and `l`. -/
def InKnots (t : ℕ → ℤ) (n k l j : ℕ) : Prop :=
  (k = 0 ∨ (0 < j ∧ t k ≤ pieceTimes.getD (j - 1) 0)) ∧
    (l = n ∨ (j < 86 ∧ pieceTimes.getD j 0 ≤ t l))

instance (t : ℕ → ℤ) (n k l j : ℕ) : Decidable (InKnots t n k l j) := by
  unfold InKnots
  infer_instance

/-- A run is between two knots on the interval `j`, or between three where it stands. -/
def InRun {α : Type} (t : ℕ → ℤ) (v : ℕ → α) (n k j : ℕ) : Prop :=
  InKnots t n k (k + 1) j ∨
    (k + 2 ≤ n ∧ v k = v (k + 1) ∧ v (k + 1) = v (k + 2) ∧ InKnots t n k (k + 2) j)

instance {α : Type} [DecidableEq α] (t : ℕ → ℤ) (v : ℕ → α) (n k j : ℕ) :
    Decidable (InRun t v n k j) := by
  unfold InRun
  infer_instance

/-- Two of the three runs stand after the knots `p`, `q`, `f`. -/
def TwoStand (s : Fin 2) (p q f : ℕ) : Prop :=
  (scaleKnotValue q = scaleKnotValue (q + 1) ∧ frameKnotValue f = frameKnotValue (f + 1)) ∨
    (pathKnotValue s p = pathKnotValue s (p + 1) ∧ frameKnotValue f = frameKnotValue (f + 1)) ∨
    (pathKnotValue s p = pathKnotValue s (p + 1) ∧ scaleKnotValue q = scaleKnotValue (q + 1))

instance (s : Fin 2) (p q f : ℕ) : Decidable (TwoStand s p q f) := by
  unfold TwoStand
  infer_instance

/-- The knots of the three runs before the interval `j`. -/
def pieceKnot (j : ℕ) : ℕ × ℕ × ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 22, 23, 24,
      25, 27].getD j 28,
    if j < 78 then min j 8 else if j = 78 then 9 else j - 68,
    if j < 31 then 0 else min 55 ((j - 31) / 6 * 7 + (j - 31) % 6 + 1))

set_option maxRecDepth 100000 in
/-- **Between two times of change each run is between two knots, and at most one of them moves.** -/
theorem pieceKnot_facts : ∀ (s : Fin 2) (j : Fin 87),
    (pieceKnot j).1 < 29 ∧ (pieceKnot j).2.1 < 19 ∧ (pieceKnot j).2.2 < 56 ∧
      InRun pathKnotTime (pathKnotValue s) 29 (pieceKnot j).1 j ∧
      InRun scaleKnotTime scaleKnotValue 19 (pieceKnot j).2.1 j ∧
      InRun frameKnotTime frameKnotValue 56 (pieceKnot j).2.2 j ∧
      TwoStand s (pieceKnot j).1 (pieceKnot j).2.1 (pieceKnot j).2.2 := by
  decide +kernel

/-- The points that the runs give to the offset `d` at the two ends of the interval `j`. -/
def pieceEnds (s : Fin 2) (d : ℤ × ℤ) (j : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let k := pieceKnot j
  (knotPlane s d k.1 k.2.1 k.2.2, knotPlane s d (k.1 + 1) (k.2.1 + 1) (k.2.2 + 1))

set_option maxRecDepth 100000 in
/-- The values of the runs at the ends of the intervals are the plane points of the vertices. -/
theorem pieceEnds_vertices : ∀ s i : Fin 2, ∀ h ∈ [(-1 : ℤ), 1], ∀ e ∈ movedPassages s i,
    let V := (risingVertices s (edgeStart h i e) (edgeEnd h i e)).map Prod.snd
    V.zip V.tail = (List.range 87).map (pieceEnds s (passageOffset s (edgeStart h i e))) := by
  decide +kernel

/-- The plane points of two vertices in a row. -/
theorem pieceEnds_getD {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {e : ℕ}
    (he : e ∈ movedPassages s i) {j : ℕ} (hj : j < 87) :
    let A := edgeStart h i e
    let V := risingVertices s A (edgeEnd h i e)
    (V.getD j (0, 0, 0)).2 = (pieceEnds s (passageOffset s A) j).1 ∧
      (V.getD (j + 1) (0, 0, 0)).2 = (pieceEnds s (passageOffset s A) j).2 := by
  intro A V
  have hz := pieceEnds_vertices s i h hh e he
  have hlen : j + 1 < V.length := by
    have := congrArg List.length hz
    simp at this
    simp only [V, A]
    omega
  have hget := congrArg (fun l => l.getD j ((0, 0), (0, 0))) hz
  simp [List.getD_eq_getElem?_getD, hj, Nat.lt_of_succ_lt hlen,
    V, A] at hget hlen ⊢
  rw [← hget]
  simp [List.zip, List.getElem?_zipWith, hlen, Nat.lt_of_succ_lt hlen]

/-- A pair of fine units as a point of the plane. -/
def finePlane (z : ℤ × ℤ) : ℂ :=
  ⟨z.1 / 4000000000, z.2 / 4000000000⟩

/-- A pair of integers as a complex number. -/
def intComplex (z : ℤ × ℤ) : ℂ :=
  ⟨z.1, z.2⟩

theorem pathTime_eq (p : ℕ) : pathTime p = (pathKnotTime p : ℝ) / 3931200 := by
  rw [pathTime, pathKnotTime]
  push_cast
  ring

theorem scaleTime_eq (j : ℕ) : scaleTime j = (scaleKnotTime j : ℝ) / 3931200 := by
  unfold scaleTime scaleKnotTime
  split_ifs <;> push_cast <;> ring

theorem frameTime_eq (j : ℕ) : frameTime j = (frameKnotTime j : ℝ) / 3931200 := by
  rw [frameTime, frameKnotTime]
  generalize j / 7 * 12 + [0, 1, 4, 5, 7, 8].getD (j % 7) 11 = n
  push_cast
  ring

theorem pathStop_eq (s : Fin 2) {p : ℕ} (hp : p ≤ 29) :
    pathStop s p = ⟨movingCentre s, 0⟩ + finePlane (pathKnotValue s p) := by
  interval_cases p <;> fin_cases s <;>
    simp [pathStop, pathKnotValue, pathOffsets, fingerPoint, finePlane, movingCentre, fingerCentre,
      fineFinger, fineCentre, fineUnit, Complex.ext_iff] <;> norm_num

theorem scaleStop_eq {j : ℕ} (hj : j ≤ 19) :
    scaleStop j = (scaleKnotValue j : ℝ) / 20000 := by
  interval_cases j <;> norm_num [scaleStop, scaleKnotValue]

theorem intComplex_quarterTurn (n : ℕ) (z : ℤ × ℤ) :
    intComplex (quarterTurn n z) = I ^ n * intComplex z := by
  induction n with
  | zero => simp [quarterTurn]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← ih]
    apply Complex.ext <;> simp [quarterTurn, intComplex]

theorem frameStop_eq (j : ℕ) :
    frameStop j = (intComplex (frameKnotValue j).1, intComplex (frameKnotValue j).2) := by
  rw [frameStop, frameKnotValue, intComplex_quarterTurn, intComplex_quarterTurn]
  have h := Nat.mod_lt j (show 7 > 0 by norm_num)
  interval_cases j % 7 <;>
    simp [quarterStop, quarterValue, intComplex, Complex.ext_iff, Prod.ext_iff]

/-! ### One run -/

/-- **A run between two knots, also before the first and after the last**: it is on the segment of
their values and its velocity is a nonnegative multiple of their difference. -/
theorem exists_knotRun_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℕ → ℝ}
    {v : ℕ → E} {n k : ℕ} (ht : ∀ i < n, t i < t (i + 1)) (hk : k < n) {u : ℝ}
    (h : k = 0 ∨ t k ≤ u) (h' : k + 1 = n ∨ u ≤ t (k + 1)) :
    ∃ σ ∈ Icc (0 : ℝ) 1, ∃ a ≥ (0 : ℝ), knotRun t v n u = v k + σ • (v (k + 1) - v k) ∧
      HasDerivAt (knotRun t v n) (a • (v (k + 1) - v k)) u := by
  rcases lt_or_ge u (t k) with hlt | hle
  · obtain rfl : k = 0 := h.resolve_right (not_le.2 hlt)
    refine ⟨0, left_mem_Icc.2 zero_le_one, 0, le_rfl, by simp [knotRun_of_le ht hlt.le], ?_⟩
    rw [zero_smul]
    exact (hasDerivAt_const u (v 0)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun x hx => knotRun_of_le ht (le_of_lt hx))
  rcases le_or_gt u (t (k + 1)) with hle' | hlt
  · obtain ⟨a, ha, hd⟩ := exists_deriv_knotRun (v := v) ht hk hle hle'
    exact ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, a, ha,
      knotRun_eq_of_mem ht hk hle hle', hd⟩
  · obtain rfl : k + 1 = n := h'.resolve_right (not_le.2 hlt)
    refine ⟨1, right_mem_Icc.2 zero_le_one, 0, le_rfl, by simp [knotRun_of_ge ht hlt.le], ?_⟩
    rw [zero_smul]
    exact (hasDerivAt_const u (v (k + 1))).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hlt) fun x hx => knotRun_of_ge ht (le_of_lt hx))

/-! ### The image of a passage -/

/-- The point in the plane to which the profiles take the offset `δ` at the height `u`. -/
def profilePlane (s : Fin 2) (δ : ℂ) (u : ℝ) : ℂ :=
  profilePath s u + (δ.re • (profileScale u • (profileFrame u).1) +
    δ.im • (profileScale u • (profileFrame u).2))

/-- The image of the passage at the offset `δ`, by the height over the sheet. -/
def profileCurve (s : Fin 2) (δ : ℂ) (u : ℝ) : E3 :=
  (sheetCoord pairX).symm (u, profilePlane s δ u)

/-- The coordinates of the curve. -/
@[simp] theorem profileCurve_apply (s : Fin 2) (δ : ℂ) (u : ℝ) :
    profileCurve s δ u 0 = u + pairX (profilePlane s δ u).re ∧
      profileCurve s δ u 1 = (profilePlane s δ u).re ∧
      profileCurve s δ u 2 = (profilePlane s δ u).im := by
  simp [profileCurve, sheetCoord]

/-- **Near the axis of the moving bore the map of the profiles is this curve.** -/
theorem profilePlace_passage {s : Fin 2} {p : E3} (hy : |p 1 - movingCentre s| ≤ 1/10)
    (hz : |p 2| ≤ 1/10) :
    profilePlace s p = profileCurve s ⟨p 1 - movingCentre s, p 2⟩ (p 0 - pairX (p 1)) := by
  have hb : p ∈ pairSheet.boreSet (movingBore s) := by
    obtain ⟨y₁, y₂⟩ := abs_le.1 hy
    obtain ⟨z₁, z₂⟩ := abs_le.1 hz
    show pairSheet.holeQ _ (sheetPlane p) < 4
    fin_cases s <;> simp [SheetData.holeQ, SheetData.boreHole, pairSheet, movingBore,
      movingCentre] at y₁ y₂ ⊢ <;> nlinarith
  rw [profilePlace, bundlePlace_of_mem hb, bundleMove, profileCurve, profilePlane]
  have e : (sheetCoord pairSheet.X p).2 - ⟨movingCentre s, 0⟩ =
      (⟨p 1 - movingCentre s, p 2⟩ : ℂ) := by
    apply Complex.ext <;> simp [sheetCoord]
  rw [e]
  simp [sheetCoord, pairSheet]

/-- **The velocity of the curve over the sheet.** -/
theorem hasDerivAt_profileCurve {s : Fin 2} {δ : ℂ} {u a : ℝ} {D : ℤ × ℤ}
    (h : HasDerivAt (profilePlane s δ) (a • intComplex D) u) :
    HasDerivAt (profileCurve s δ)
      !₂[1 + deriv pairX (profilePlane s δ u).re * (a * D.1), a * D.1, a * D.2] u := by
  have hXd : Differentiable ℝ pairX := pairSheet_isGood.contDiff_X.differentiable (by simp)
  have hre : HasDerivAt (fun u => (profilePlane s δ u).re) (a * D.1) u := by
    simpa [Function.comp_def, intComplex] using reCLM.hasFDerivAt.comp_hasDerivAt u h
  have him : HasDerivAt (fun u => (profilePlane s δ u).im) (a * D.2) u := by
    simpa [Function.comp_def, intComplex] using imCLM.hasFDerivAt.comp_hasDerivAt u h
  have hx : HasDerivAt (fun u => u + pairX (profilePlane s δ u).re)
      (1 + deriv pairX (profilePlane s δ u).re * (a * D.1)) u :=
    (hasDerivAt_id u).add ((hXd _).hasDerivAt.comp u hre)
  have h' : HasDerivAt (fun u => ![u + pairX (profilePlane s δ u).re, (profilePlane s δ u).re,
      (profilePlane s δ u).im])
      ![1 + deriv pairX (profilePlane s δ u).re * (a * D.1), a * D.1, a * D.2] u :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt).comp_hasDerivAt u h'

/-- The height `u` lies in the interval `j` between the times of change. -/
def InPiece (j : ℕ) (u : ℝ) : Prop :=
  (0 < j → (pieceTimes.getD (j - 1) 0 : ℝ) / 3931200 ≤ u) ∧
    (j < 86 → u ≤ (pieceTimes.getD j 0 : ℝ) / 3931200)

/-- The coarse offset in space. -/
def coarseOffset (d : ℤ × ℤ) : ℂ :=
  ⟨d.1 / 200000, d.2 / 200000⟩

/-- **A run on an interval between the times of change.** -/
theorem InRun.exists_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type}
    {tZ : ℕ → ℤ} {vZ : ℕ → α} {t : ℕ → ℝ} {v : ℕ → E} {n k j : ℕ}
    (ht : ∀ m, t m = (tZ m : ℝ) / 3931200) (hlt : ∀ m < n, t m < t (m + 1))
    (hv : ∀ a b, a ≤ n → b ≤ n → vZ a = vZ b → v a = v b) (hk : k < n)
    (h : InRun tZ vZ n k j) {u : ℝ} (hu : InPiece j u) :
    ∃ σ ∈ Icc (0 : ℝ) 1, ∃ a ≥ (0 : ℝ), knotRun t v n u = v k + σ • (v (k + 1) - v k) ∧
      HasDerivAt (knotRun t v n) (a • (v (k + 1) - v k)) u := by
  have key : ∀ {k l : ℕ}, InKnots tZ n k l j → (k = 0 ∨ t k ≤ u) ∧ (l = n ∨ u ≤ t l) :=
    fun {k l} h => by
    refine ⟨h.1.imp id fun ⟨hj, hle⟩ => ?_, h.2.imp id fun ⟨hj, hle⟩ => ?_⟩
    · rw [ht]
      exact le_trans (by gcongr) (hu.1 hj)
    · rw [ht]
      exact (hu.2 hj).trans (by gcongr)
  rcases h with h | ⟨h2, e₀, e₁, h⟩
  · exact exists_knotRun_piece hlt hk (key h).1 (key h).2
  obtain ⟨h₀, h₂⟩ := key h
  have e₀' := hv k (k + 1) hk.le hk e₀
  have e₁' := hv (k + 1) (k + 2) hk h2 e₁
  rcases le_or_gt u (t (k + 1)) with hle | hgt
  · exact exists_knotRun_piece hlt hk h₀ (Or.inr hle)
  · obtain ⟨σ, hσ, a, ha, e, d⟩ := exists_knotRun_piece (v := v) hlt (show k + 1 < n from h2)
      (Or.inr hgt.le) h₂
    rw [← e₁', sub_self, smul_zero] at d e
    refine ⟨σ, hσ, a, ha, ?_, ?_⟩
    · rw [e, ← e₀', sub_self, smul_zero]
    · rwa [← e₀', sub_self, smul_zero]

/-- **Between two times of change** the point in the plane goes straight from one vertex of the
image polygon to the next, forwards. -/
theorem exists_profilePlane_piece {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) {e : ℕ}
    (he : e ∈ movedPassages s i) {j : ℕ} (hj : j < 87) {u : ℝ} (hu : InPiece j u) :
    let A := edgeStart h i e
    let V := risingVertices s A (edgeEnd h i e)
    let P := (V.getD j (0, 0, 0)).2
    let Q := (V.getD (j + 1) (0, 0, 0)).2
    ∃ σ ∈ Icc (0 : ℝ) 1, ∃ a ≥ (0 : ℝ),
      profilePlane s (coarseOffset (passageOffset s A)) u =
          finePlane P + σ • (finePlane Q - finePlane P) ∧
        HasDerivAt (profilePlane s (coarseOffset (passageOffset s A)))
          (a • intComplex (Q - P)) u := by
  intro A V P Q
  set d := passageOffset s A with hd
  obtain ⟨hp₀, hq₀, hf₀, hp, hq, hf, hstand⟩ := pieceKnot_facts s ⟨j, hj⟩
  obtain ⟨hP, hQ⟩ := pieceEnds_getD hh he hj
  set p := (pieceKnot j).1
  set q := (pieceKnot j).2.1
  set f := (pieceKnot j).2.2
  obtain ⟨σp, hσp, ap, hap, ep, dp⟩ := hp.exists_piece (v := pathStop s) pathTime_eq pathTime_lt
    (fun a b ha hb e => by rw [pathStop_eq s ha, pathStop_eq s hb, e]) hp₀ hu
  obtain ⟨σq, hσq, aq, haq, eq, dq⟩ := hq.exists_piece (v := scaleStop) scaleTime_eq scaleTime_lt
    (fun a b ha hb e => by rw [scaleStop_eq ha, scaleStop_eq hb, e]) hq₀ hu
  obtain ⟨σf, hσf, af, haf, ef, df⟩ := hf.exists_piece (v := frameStop) frameTime_eq frameTime_lt
    (fun a b _ _ e => by rw [frameStop_eq, frameStop_eq, e]) hf₀ hu
  set δ := coarseOffset d with hδ
  have hval : ∀ p' q' f', p' ≤ 29 → q' ≤ 19 → finePlane (knotPlane s d p' q' f') =
      pathStop s p' + (δ.re • (scaleStop q' • (frameStop f').1) +
        δ.im • (scaleStop q' • (frameStop f').2)) := by
    intro p' q' f' hp' hq'
    rw [pathStop_eq s hp', scaleStop_eq hq', frameStop_eq]
    have hc : (movingCentre s : ℝ) = (fineCentre s : ℤ) / 4000000000 := by
      fin_cases s <;> norm_num [movingCentre, fineCentre]
    apply Complex.ext <;> simp [finePlane, knotPlane, intComplex, hδ, coarseOffset, hc] <;> ring
  have hd' : HasDerivAt (profilePlane s δ) (ap • (pathStop s (p + 1) - pathStop s p) +
      (δ.re • (profileScale u • (af • (frameStop (f + 1) - frameStop f)).1 +
        (aq • (scaleStop (q + 1) - scaleStop q)) • (profileFrame u).1) +
      δ.im • (profileScale u • (af • (frameStop (f + 1) - frameStop f)).2 +
        (aq • (scaleStop (q + 1) - scaleStop q)) • (profileFrame u).2))) u :=
    dp.add (((dq.smul df.fst).const_smul δ.re).add ((dq.smul df.snd).const_smul δ.im))
  have e₀ : profilePlane s δ u = (pathStop s p + σp • (pathStop s (p + 1) - pathStop s p)) +
      (δ.re • ((scaleStop q + σq • (scaleStop (q + 1) - scaleStop q)) •
          (frameStop f + σf • (frameStop (f + 1) - frameStop f)).1) +
        δ.im • ((scaleStop q + σq • (scaleStop (q + 1) - scaleStop q)) •
          (frameStop f + σf • (frameStop (f + 1) - frameStop f)).2)) := by
    rw [← ep, ← eq, ← ef]
    rfl
  rw [show profileScale u = scaleStop q + σq • (scaleStop (q + 1) - scaleStop q) from eq,
    show profileFrame u = frameStop f + σf • (frameStop (f + 1) - frameStop f) from ef] at hd'
  have hdiff : intComplex (Q - P) = (4000000000 : ℝ) • (finePlane Q - finePlane P) := by
    apply Complex.ext <;> simp [intComplex, finePlane] <;> ring
  rw [hdiff, show P = knotPlane s d p q f from hP,
    show Q = knotPlane s d (p + 1) (q + 1) (f + 1) from hQ,
    hval _ _ _ hp₀.le hq₀.le, hval _ _ _ hp₀ hq₀]
  simp only [TwoStand] at hstand
  rcases hstand with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h₁' : scaleStop (q + 1) = scaleStop q := by
      rw [scaleStop_eq hq₀, scaleStop_eq hq₀.le, h₁]
    have h₂' : frameStop (f + 1) = frameStop f := by rw [frameStop_eq, frameStop_eq, h₂]
    simp only [h₁', h₂', sub_self, smul_zero, zero_smul, add_zero, Prod.fst_zero,
      Prod.snd_zero] at hd' e₀ ⊢
    refine ⟨σp, hσp, ap / 4000000000, by positivity, ?_, hd'.congr_deriv ?_⟩
    · rw [e₀]; module
    · conv_rhs => rw [smul_smul, div_mul_cancel₀ _ (by norm_num)]
      module
  · have h₁' : pathStop s (p + 1) = pathStop s p := by
      rw [pathStop_eq s hp₀, pathStop_eq s hp₀.le, h₁]
    have h₂' : frameStop (f + 1) = frameStop f := by rw [frameStop_eq, frameStop_eq, h₂]
    simp only [h₁', h₂', sub_self, smul_zero, add_zero, zero_add, Prod.fst_zero,
      Prod.snd_zero] at hd' e₀ ⊢
    refine ⟨σq, hσq, aq / 4000000000, by positivity, ?_, hd'.congr_deriv ?_⟩
    · rw [e₀]; simp only [smul_eq_mul]; module
    · conv_rhs => rw [smul_smul, div_mul_cancel₀ _ (by norm_num)]
      simp only [smul_eq_mul]
      module
  · have h₁' : pathStop s (p + 1) = pathStop s p := by
      rw [pathStop_eq s hp₀, pathStop_eq s hp₀.le, h₁]
    have h₂' : scaleStop (q + 1) = scaleStop q := by
      rw [scaleStop_eq hq₀, scaleStop_eq hq₀.le, h₂]
    simp only [h₁', h₂', sub_self, smul_zero, zero_smul, add_zero, zero_add,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub] at hd' e₀ ⊢
    refine ⟨σf, hσf, af / 4000000000, by positivity, ?_, hd'.congr_deriv ?_⟩
    · rw [e₀]; module
    · conv_rhs => rw [smul_smul, div_mul_cancel₀ _ (by norm_num)]
      module

end FarFloer.HaydenSundberg

end
