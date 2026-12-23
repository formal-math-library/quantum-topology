import Canon.BordismPresentation.StringNet.Decomposition
import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.BordismPresentation.StringNet.Planar.OctahedronDisc
import Canon.Lemmas.CombinatorialMap.EdgeWord

/-!
# The sphere cut along a meridian

The octahedral sphere has a cell decomposition with the two poles as vertices, the meridian
through the first axis as the one edge and the rest of the sphere as the one polygon, a square
that runs down one side of the meridian and up the other.

## Main definitions and results

* `BordismPresentation.StringNets.Octahedron.meridianMap`: the combinatorics.
* `BordismPresentation.StringNets.Octahedron.meridianCells`: the decomposition.
* `BordismPresentation.StringNets.Octahedron.range_meridianCells_point`: its vertices.
-/

namespace BordismPresentation.StringNets.Octahedron

open Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

/-- Two darts at two vertices, one edge and one face. -/
def meridianMap : CombinatorialMapB (Fin 2) (Fin 2) (Fin 1) (Fin 1) :=
  CombinatorialMapB.ofTables ⟨![0, 1], ![0, 1], by decide, by decide⟩
    ⟨![1, 0], ![1, 0], by decide, by decide⟩
    ![0, 1] ![0, 0] ![0, 0] 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The first side of the face: the dart that runs south. -/
def meridianBase : {b : Fin 1 → Fin 2 // ∀ f, meridianMap.face (b f) = f} :=
  ⟨fun _ => 0, by decide⟩

/-- The sides of the face. -/
theorem walk_meridianBase :
    _root_.StringNet.walk meridianMap (meridianBase.1 0) = [0, 1] := by
  have h2 : Function.minimalPeriod (⇑(meridianMap.rot⁻¹ * meridianMap.flip)) (0 : Fin 2) ∣
      2 ^ 1 := Function.IsPeriodicPt.minimalPeriod_dvd (by decide)
  obtain ⟨i, hi, hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
  have hper := Function.isPeriodicPt_minimalPeriod
    (⇑(meridianMap.rot⁻¹ * meridianMap.flip)) (0 : Fin 2)
  show List.iterate _ _ _ = _
  rw [show meridianBase.1 0 = (0 : Fin 2) from rfl]
  interval_cases i
  · rw [hp] at hper; exact absurd hper (by decide)
  · rw [hp]; decide

/-- The half of the sphere in front, as a disc. -/
noncomputable def front : ℂ → Octahedron :=
  liftPoint (0, true) ∘ diamondMap 1

theorem size_diamondMap_le {y : ℂ} (hy : y ∈ unitSquare) : size (diamondMap 1 y) ≤ 1 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hy
  rw [diamondMap_apply, size]
  simp only [one_mul]
  rcases abs_cases (y.re - y.im) with ⟨p, _⟩ | ⟨p, _⟩ <;>
    rcases abs_cases (y.re + y.im - 1) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [p, q] <;> linarith

theorem isEmbeddedDisc_front : IsEmbeddedDisc orientation univ front :=
  isEmbeddedDisc_liftPoint _ _ (det_diamondMap_pos one_ne_zero) fun _ => size_diamondMap_le

/-- The point of the diagonal of the front at a height. -/
theorem front_diag_val {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (front ⟨s, s⟩).1 = ![1 - |2 * s - 1|, 0, 2 * s - 1] := by
  have hz : diamondMap 1 ⟨s, s⟩ = ⟨0, 2 * s - 1⟩ := by
    rw [diamondMap_apply]
    apply Complex.ext <;> simp
    ring
  show (liftPoint (0, true) (diamondMap 1 ⟨s, s⟩)).1 = _
  rw [liftPoint_val _ (size_diamondMap_le ⟨hs, hs⟩), hz]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [lift, sgn]

/-- The northern point. -/
noncomputable def north : Octahedron :=
  liftPoint (2, true) 0

theorem north_val : north.1 = ![0, 0, 1] := by
  rw [north, liftPoint_val _ (by simp)]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [lift, sgn]

theorem south_eq : south.1 = ![0, 0, -1] := by
  rw [south, liftPoint_val _ (by simp)]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [lift, sgn]

theorem north_ne_south : north ≠ south := fun h => by
  have := congrArg (fun v : Octahedron => v.1 2) h
  simp [north_val, south_eq] at this
  linarith

/-- The place along the diagonal of a time on a dart. -/
def meridianTime (d : Fin 2) (t : ℝ) : ℝ :=
  if d = 0 then 1 - t else t

theorem meridianTime_mem (d : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    meridianTime d t ∈ Icc (0 : ℝ) 1 := by
  unfold meridianTime
  split_ifs <;> constructor <;> linarith [ht.1, ht.2]

/-- The meridian, from either pole. -/
noncomputable def meridianArc (d : Fin 2) (t : ℝ) : Octahedron :=
  front ⟨meridianTime d t, meridianTime d t⟩

theorem meridianArc_val (d : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (meridianArc d t).1 =
      ![1 - |2 * meridianTime d t - 1|, 0, 2 * meridianTime d t - 1] :=
  front_diag_val (meridianTime_mem d ht)

/-- The meridian is piecewise linear. -/
theorem isPLPath_meridianArc (d : Fin 2) : IsPLPath (meridianArc d) := by
  refine isPLPath_comp isEmbeddedDisc_front
    (γ := fun t => ⟨meridianTime d t, meridianTime d t⟩) ?_ fun t ht =>
      ⟨meridianTime_mem d ht, meridianTime_mem d ht⟩
  refine RimLoop.isPLMap_plane ?_ fun p => ?_
  · have : Continuous fun t : ℝ => Complex.equivRealProdCLM.symm
        (meridianTime d t, meridianTime d t) := by
      unfold meridianTime
      split_ifs <;> fun_prop
    exact (this.comp continuous_subtype_val).congr fun t => Complex.ext (by simp) (by simp)
  · refine PL.isAffineSelectionAt_of_eventually_eq_affine
      (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
        ((if d = 0 then -1 else 1 : ℝ) • (⟨1, 1⟩ : ℂ))).toAffineMap +
        AffineMap.const ℝ ℝ ((if d = 0 then 1 else 0 : ℝ) • (⟨1, 1⟩ : ℂ)))
      (Eventually.of_forall fun t => ?_)
    apply Complex.ext <;> by_cases h : d = 0 <;> simp [meridianTime, h] <;> ring

/-- The height of the polygon. -/
def cellHeight (z : ℂ) : ℝ :=
  1 - (z.re + z.im)

/-- The first coordinate of the polygon. -/
noncomputable def cellX (z : ℂ) : ℝ :=
  2 * |z.re - z.im| - (1 - |cellHeight z|)

/-- The coordinates of the polygon. -/
noncomputable def cellVal (z : ℂ) : Fin 3 → ℝ :=
  ![cellX z, clampAbs (1 - |cellHeight z| - |cellX z|) (2 * (z.re - z.im)), cellHeight z]

/-- In the square the polygon runs over the faces. -/
theorem cellVal_spec {z : ℂ} (hz : z ∈ unitSquare) {q : Bool}
    (hq : sgn q * (z.re - z.im) = |z.re - z.im|) :
    |z.re - z.im| ≤ 1 - |cellHeight z| ∧ |cellX z| ≤ 1 - |cellHeight z| ∧
      cellVal z = ![cellX z, sgn q * (1 - |cellHeight z| - |cellX z|), cellHeight z] := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  have hv : |z.re - z.im| ≤ 1 - |cellHeight z| := by
    rw [cellHeight]
    rcases abs_cases (z.re - z.im) with ⟨p, _⟩ | ⟨p, _⟩ <;>
      rcases abs_cases (1 - (z.re + z.im)) with ⟨r, _⟩ | ⟨r, _⟩ <;> rw [p, r] <;> linarith
  have hx : |cellX z| ≤ 1 - |cellHeight z| := by
    rw [cellX]
    exact abs_le.2 ⟨by linarith [abs_nonneg (z.re - z.im)], by linarith⟩
  refine ⟨hv, hx, ?_⟩
  have hq2 : sgn q * (2 * (z.re - z.im)) = |2 * (z.re - z.im)| := by
    rw [abs_mul, abs_two, ← hq]
    ring
  rw [cellVal, clampAbs_eq hq2 (by linarith), min_eq_right]
  rw [abs_mul, abs_two, cellX]
  rcases abs_cases (2 * |z.re - z.im| - (1 - |cellHeight z|)) with ⟨p, _⟩ | ⟨p, _⟩ <;> rw [p] <;>
    linarith

/-- The polygon lands in the sphere. -/
theorem sum_abs_cellVal {z : ℂ} (hz : z ∈ unitSquare) :
    |cellVal z 0| + |cellVal z 1| + |cellVal z 2| = 1 := by
  obtain ⟨q, hq⟩ := exists_sgn_mul_eq_abs (z.re - z.im)
  obtain ⟨-, hx, hv⟩ := cellVal_spec hz hq
  rw [hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_mul, abs_sgn,
    one_mul, abs_of_nonneg (sub_nonneg.2 hx)]
  ring

/-- The polygon, and the point of the first axis outside the square. -/
noncomputable def meridianCell (z : ℂ) : Octahedron :=
  if h : |cellVal z 0| + |cellVal z 1| + |cellVal z 2| = 1 then ⟨cellVal z, h⟩ else firstPoint

theorem meridianCell_val {z : ℂ} (hz : z ∈ unitSquare) : (meridianCell z).1 = cellVal z :=
  congrArg Subtype.val (dif_pos (sum_abs_cellVal hz))

/-- The eight triangles of the polygon. -/
noncomputable def cellPiece (q : Bool × Bool × Bool) :
    (Fin 3 → ℝ) × (ℂ →ᵃ[ℝ] (Fin 3 → ℝ)) :=
  (![sgn q.2.1, sgn q.2.2, sgn q.1],
    affineOf ![-1 + sgn q.1, sgn q.2.2 * (1 + sgn q.2.1) * (1 - sgn q.1), 1]
      ![2 * sgn q.2.2 - sgn q.1,
        sgn q.2.2 * (sgn q.1 + sgn q.2.1 * sgn q.1 - 2 * sgn q.2.1 * sgn q.2.2), -1]
      ![-(2 * sgn q.2.2) - sgn q.1,
        sgn q.2.2 * (sgn q.1 + sgn q.2.1 * sgn q.1 + 2 * sgn q.2.1 * sgn q.2.2), -1])

theorem isFaceMap_cellPiece (q : Bool × Bool × Bool) :
    IsFaceMap (cellPiece q).1 (cellPiece q).2 := by
  obtain ⟨q₀, q₁, q₂⟩ := q
  refine ⟨fun j => ?_, 4, by norm_num, fun j => ?_⟩
  · fin_cases j <;> simp [cellPiece, abs_sgn]
  · simp only [cellPiece, affineOf_linear_one, affineOf_linear_I]
    cases q₀ <;> cases q₁ <;> cases q₂ <;> fin_cases j <;> simp [sgn] <;> norm_num

/-- In the square the polygon is affine along faces. -/
theorem exists_cellPiece_eq {z : ℂ} (hz : z ∈ unitSquare) :
    ∃ q, (meridianCell z).1 = (cellPiece q).2 z ∧
      ∀ j, 0 ≤ (cellPiece q).1 j * (meridianCell z).1 j := by
  obtain ⟨q₂, h₂⟩ := exists_sgn_mul_eq_abs (z.re - z.im)
  obtain ⟨q₀, h₀⟩ := exists_sgn_mul_eq_abs (cellHeight z)
  obtain ⟨q₁, h₁⟩ := exists_sgn_mul_eq_abs (cellX z)
  obtain ⟨-, hx, hv⟩ := cellVal_spec hz h₂
  refine ⟨(q₀, q₁, q₂), ?_⟩
  rw [meridianCell_val hz, hv]
  refine ⟨funext (forall_cyclic 0 ?_ ?_ ?_), forall_cyclic 0 ?_ ?_ ?_⟩
  · simp [cellPiece, affineOf_apply, cellX, cellHeight, ← h₂] at h₀ ⊢
    linear_combination -h₀
  · simp [cellPiece, affineOf_apply]
    simp only [cellX, ← h₂, ← h₀] at h₁ ⊢
    rw [← h₁]
    simp only [cellHeight]
    ring
  · simp [cellPiece, affineOf_apply, cellHeight]
    ring
  · simp only [cellPiece, Matrix.cons_val_zero, h₁]
    exact abs_nonneg _
  · simp only [cellPiece, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero, ← mul_assoc,
      sgn_mul_self, one_mul]
    linarith
  · simp only [cellPiece, zero_add, Matrix.cons_val, h₀]
    exact abs_nonneg _

theorem continuousOn_meridianCell : ContinuousOn meridianCell unitSquare := by
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
  have : Continuous cellVal := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp only [cellVal, cellX, cellHeight, clampAbs] <;> simp <;> fun_prop
  exact (this.comp continuous_subtype_val).congr fun z => (meridianCell_val z.2).symm

/-- Inside, the height is strict and the polygon is off the front meridian. -/
theorem cell_open_facts {z : ℂ} (hz : z ∈ openUnitSquare) :
    |z.re - z.im| < 1 - |cellHeight z| := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  rw [cellHeight]
  rcases abs_cases (z.re - z.im) with ⟨p, _⟩ | ⟨p, _⟩ <;>
    rcases abs_cases (1 - (z.re + z.im)) with ⟨r, _⟩ | ⟨r, _⟩ <;> rw [p, r] <;> linarith

/-- The polygon is injective inside. -/
theorem injOn_meridianCell : InjOn meridianCell openUnitSquare := by
  intro z hz w hw h
  have hzs : z ∈ unitSquare := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hws : w ∈ unitSquare := ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  obtain ⟨a, ha⟩ := exists_sgn_mul_eq_abs (z.re - z.im)
  obtain ⟨b, hb⟩ := exists_sgn_mul_eq_abs (w.re - w.im)
  have hv : cellVal z = cellVal w := by rw [← meridianCell_val hzs, h, meridianCell_val hws]
  rw [(cellVal_spec hzs ha).2.2, (cellVal_spec hws hb).2.2] at hv
  have h0 : cellX z = cellX w := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 : cellHeight z = cellHeight w := congrFun hv 2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← h0, ← h2] at h1
  have habs : |z.re - z.im| = |w.re - w.im| := by
    unfold cellX at h0
    rw [h2] at h0
    linarith
  have hdiff : z.re - z.im = w.re - w.im := by
    by_cases h0' : z.re - z.im = 0
    · rw [h0', abs_zero, eq_comm, abs_eq_zero] at habs
      rw [h0', habs]
    have hpos : 0 < 1 - |cellHeight z| - |cellX z| := by
      have := cell_open_facts hz
      have hv0 : 0 < |z.re - z.im| := abs_pos.2 h0'
      rw [cellX]
      rcases abs_cases (2 * |z.re - z.im| - (1 - |cellHeight z|)) with ⟨p, _⟩ | ⟨p, _⟩ <;>
        rw [p] <;> linarith
    have hab : sgn a = sgn b := mul_right_cancel₀ hpos.ne' h1
    refine mul_left_cancel₀ (fun e => by simpa [e] using sgn_mul_self a) (ha.trans ?_)
    rw [habs, ← hb, hab]
  unfold cellHeight at h2
  exact Complex.ext (by linarith) (by linarith)

/-- The polygon runs along the meridian on the rim. -/
theorem meridianCell_rim {j : ℕ} (hj : j < 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    meridianCell (rim ((j + t) / 2)) = meridianArc ⟨j, hj⟩ t := by
  have hs : ((j : ℝ) + t) / 2 ∈ Icc (0 : ℝ) 1 := by
    have : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hj
    constructor <;> linarith [ht.1, ht.2, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  refine Subtype.ext ?_
  rw [meridianCell_val (RimLoop.rim_mem hs), meridianArc_val _ ht]
  have key : ∀ (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      |(rim r).re - (rim r).im| = 1 - |cellHeight (rim r)| ∧
      cellHeight (rim r) = 2 * (if r ≤ 1 / 2 then 1 - 2 * r else 2 * r - 1) - 1 := fun r hr => by
    unfold cellHeight
    simp only [rim]
    split_ifs <;> simp only <;> refine ⟨?_, ?_⟩ <;> try linarith
    all_goals
      rcases hr with ⟨r0, r1⟩
      rw [eq_sub_iff_add_eq]
      first
        | (rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
        | (rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith)
        | (rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith)
        | (rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
  obtain ⟨hside, hh⟩ := key _ hs
  have hheight : cellHeight (rim ((j + t) / 2)) = 2 * meridianTime ⟨j, hj⟩ t - 1 := by
    rw [hh]
    interval_cases j <;> simp [meridianTime] <;> split_ifs <;> linarith [ht.1, ht.2]
  obtain ⟨q, hq⟩ := exists_sgn_mul_eq_abs ((rim ((j + t) / 2)).re - (rim ((j + t) / 2)).im)
  obtain ⟨-, hxle, hv⟩ := cellVal_spec (RimLoop.rim_mem hs) hq
  have hx : cellX (rim ((j + t) / 2)) = 1 - |cellHeight (rim ((j + t) / 2))| := by
    rw [cellX, hside]
    ring
  have h0 : 0 ≤ 1 - |cellHeight (rim ((j + t) / 2))| :=
    (abs_nonneg _).trans hxle
  rw [hv, hx, abs_of_nonneg h0, sub_self, mul_zero, hheight]

/-- Inside, the polygon is off the meridian. -/
theorem meridianCell_notMem {z : ℂ} (hz : z ∈ openUnitSquare) :
    ¬((meridianCell z).1 1 = 0 ∧ 0 ≤ (meridianCell z).1 0) := by
  rintro ⟨h1, h0⟩
  have hzs : z ∈ unitSquare := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  obtain ⟨q, hq⟩ := exists_sgn_mul_eq_abs (z.re - z.im)
  rw [meridianCell_val hzs, (cellVal_spec hzs hq).2.2] at h0 h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0 h1
  have hlt := cell_open_facts hz
  rcases mul_eq_zero.1 h1 with h | h
  · have := sgn_mul_self q
    simp [h] at this
  · rw [abs_of_nonneg h0, cellX] at h
    linarith

/-- Off the meridian every point is inside the polygon. -/
theorem exists_meridianCell_eq {v : Octahedron} (hv : ¬(v.1 1 = 0 ∧ 0 ≤ v.1 0)) :
    ∃ z ∈ openUnitSquare, meridianCell z = v := by
  have hsum := v.2
  obtain ⟨q, hq⟩ := exists_sgn_mul_eq_abs (v.1 1)
  set ρ := |v.1 0| + |v.1 1| with hρ
  set w := (v.1 0 + ρ) / 2 with hw
  have hw0 : 0 ≤ w := by rw [hw, hρ]; linarith [neg_abs_le (v.1 0), abs_nonneg (v.1 1)]
  have hwρ : w < ρ := by
    by_contra hge
    refine hv ⟨abs_eq_zero.1 ?_, ?_⟩
    · linarith [le_abs_self (v.1 0), abs_nonneg (v.1 1), hρ, hw]
    · linarith [abs_nonneg (v.1 0), abs_nonneg (v.1 1), hρ, hw]
  have hh : ρ = 1 - |v.1 2| := by linarith
  set z : ℂ := ⟨(1 - v.1 2 + sgn q * w) / 2, (1 - v.1 2 - sgn q * w) / 2⟩
  have hdiff : z.re - z.im = sgn q * w := by simp [z]; ring
  have hcell : cellHeight z = v.1 2 := by simp [cellHeight, z]; ring
  have hz : z ∈ openUnitSquare := by
    have hb : |sgn q * w| = w := by rw [abs_mul, abs_sgn, one_mul, abs_of_nonneg hw0]
    have := abs_le.1 hb.le
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z] <;>
      linarith [le_abs_self (v.1 2), neg_abs_le (v.1 2)]
  have hzs : z ∈ unitSquare := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have habs : |z.re - z.im| = w := by
    rw [hdiff, abs_mul, abs_sgn, one_mul, abs_of_nonneg hw0]
  have hq' : sgn q * (z.re - z.im) = |z.re - z.im| := by
    rw [habs, hdiff, ← mul_assoc, sgn_mul_self, one_mul]
  refine ⟨z, hz, Subtype.ext ?_⟩
  have hx : cellX z = v.1 0 := by rw [cellX, habs, hcell, ← hh, hw]; ring
  rw [meridianCell_val hzs, (cellVal_spec hzs hq').2.2, hx, hcell, ← hh, hρ,
    add_sub_cancel_left, ← hq, ← mul_assoc, sgn_mul_self, one_mul]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp

/-- On the meridian every point is on an edge. -/
theorem exists_meridianArc_eq {v : Octahedron} (hv : v.1 1 = 0 ∧ 0 ≤ v.1 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, meridianArc 1 t = v := by
  have hsum := v.2
  rw [hv.1, abs_zero, add_zero, abs_of_nonneg hv.2] at hsum
  have hmem : (v.1 2 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hv.2, le_abs_self (v.1 2), neg_abs_le (v.1 2)]
  refine ⟨_, hmem, Subtype.ext ?_⟩
  rw [meridianArc_val 1 hmem]
  have : 2 * meridianTime 1 ((v.1 2 + 1) / 2) - 1 = v.1 2 := by simp [meridianTime]; ring
  rw [this]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [hv.1]
  linarith

/-- **The sphere cut along the meridian.** -/
noncomputable def meridianCells : CellDecomposition orientation meridianMap meridianBase where
  point := ![north, south]
  arc := meridianArc
  cell _ := meridianCell
  point_injective := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd h north_ne_south | exact absurd h.symm north_ne_south
  isPLPath := isPLPath_meridianArc
  arc_flip d t _ := by
    have h0 : meridianMap.flip (0 : Fin 2) = 1 := rfl
    have h1 : meridianMap.flip (1 : Fin 2) = 0 := rfl
    fin_cases d <;> simp [meridianArc, meridianTime, h0, h1]
  arc_zero d := by
    refine Subtype.ext ?_
    rw [meridianArc_val d (left_mem_Icc.2 zero_le_one)]
    have h0 : meridianMap.vert (0 : Fin 2) = 0 := rfl
    have h1 : meridianMap.vert (1 : Fin 2) = 1 := rfl
    fin_cases d <;> simp [meridianTime, h0, h1, north_val, south_eq]
    norm_num
  arc_injOn d s hs t ht h := by
    have hm : ∀ r ∈ Ioo (0 : ℝ) 1, (⟨meridianTime d r, meridianTime d r⟩ : ℂ) ∈ unitSquare :=
      fun r hr => ⟨meridianTime_mem d (Ioo_subset_Icc_self hr),
        meridianTime_mem d (Ioo_subset_Icc_self hr)⟩
    have := congrArg Complex.re (isEmbeddedDisc_front.injOn (hm s hs) (hm t ht) h)
    fin_cases d <;> simpa [meridianTime] using this
  arc_notMem d t ht := by
    rintro ⟨i, hi⟩
    have := congrFun (congrArg Subtype.val hi) 2
    rw [meridianArc_val d (Ioo_subset_Icc_self ht)] at this
    fin_cases i <;> fin_cases d <;>
      simp [meridianTime, north_val, south_eq] at this <;> linarith [ht.1, ht.2]
  arc_disjoint d d' h := absurd (Subsingleton.elim _ _) h
  isPLMap_cell _ := by
    classical
    exact isPLMap_of_isFaceSelection
      (continuousOn_iff_continuous_domRestrict.1 continuousOn_meridianCell) fun p =>
      ⟨univ, univ_mem, Finset.univ.image cellPiece, fun x hx => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
        exact isFaceMap_cellPiece q,
        fun y _ => by
          obtain ⟨q, hq⟩ := exists_cellPiece_eq y.2
          exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ q), hq⟩⟩
  cell_injOn _ := injOn_meridianCell
  cell_positive _ z hz := by
    classical
    have hn : unitSquare ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 (by
      rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
      exact hz)
    refine isPositiveAt_of_isFaceSelection (continuousOn_meridianCell.continuousAt hn)
      ⟨_, hn, Finset.univ.image cellPiece, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
      exact isFaceMap_cellPiece q
    · obtain ⟨q, hq⟩ := exists_cellPiece_eq hy
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ q), hq⟩
  cell_rim f := by
    obtain rfl := Subsingleton.elim f 0
    rw [walk_meridianBase]
    intro j t ht
    obtain ⟨j, hj⟩ := j
    simp only [List.length_cons, List.length_nil] at hj
    simp only [List.length_cons, List.length_nil]
    norm_num
    rw [meridianCell_rim hj ht]
    interval_cases j <;> rfl
  cell_notMem _ z hz := by
    rintro (⟨i, hi⟩ | h)
    · refine meridianCell_notMem hz ?_
      rw [← hi]
      fin_cases i <;> simp [north_val, south_eq]
    · obtain ⟨d, t, ht, hd⟩ := mem_iUnion.1 h
      refine meridianCell_notMem hz ?_
      rw [← hd, meridianArc_val d ht]
      have := meridianTime_mem d ht
      refine ⟨rfl, ?_⟩
      simp only [Matrix.cons_val_zero, sub_nonneg]
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  cell_disjoint f f' h := absurd (Subsingleton.elim _ _) h
  cover v := by
    by_cases hv : v.1 1 = 0 ∧ 0 ≤ v.1 0
    · obtain ⟨t, ht, h⟩ := exists_meridianArc_eq hv
      exact .inl (.inr (mem_iUnion.2 ⟨1, t, ht, h⟩))
    · obtain ⟨z, hz, h⟩ := exists_meridianCell_eq hv
      exact .inr (mem_iUnion.2 ⟨0, z, hz, h⟩)

/-- The vertices are the poles. -/
theorem range_meridianCells_point : range meridianCells.point = {north, south} := by
  show range ![north, south] = _
  simp [Matrix.range_cons]
  exact pair_comm south north

end BordismPresentation.StringNets.Octahedron
