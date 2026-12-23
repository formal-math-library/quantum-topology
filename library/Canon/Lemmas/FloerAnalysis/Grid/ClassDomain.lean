/-
The domain of a class of Whitney disks on the grid torus is a chain with the corners of its ends.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.Grid.CellDomain
import Canon.Lemmas.FloerAnalysis.Grid.TorusStates
import Canon.Lemmas.FloerAnalysis.TRI.CornerIdentity

/-!
# Domains of classes on the grid torus

The domain of a class of Whitney disks between two grid states is constant on the open squares,
and around each lattice point its alternating sum is one at a point of the first state alone,
minus one at a point of the second state alone and zero elsewhere.  So it is recorded by a chain
with the corners of the two states, to which the formulas for the gradings apply.

## Main results

* `FloerAnalysis.Grid.eq_cellValue_of_isDomain`: constancy on the squares.
* `FloerAnalysis.Grid.cornerDiff_cellValue_eq`: the corners.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set Metric HeegaardFloer HeegaardFloer.DivisorLift
open _root_.Grid (State)
open scoped Real Topology ComplexConjugate

variable {n : ℕ}

/-- A point next to a lattice point lies in the square on its side. -/
theorem gridPoint_mem_sideSquare (hn : n ≠ 0) (i j : Fin n) {s t : ℝ} (hs : s ≠ 0) (hs' : |s| < 1)
    (ht : t ≠ 0) (ht' : |t| < 1) :
    gridPoint n ((i : ℝ) + s, (j : ℝ) + t) ∈
      openSquare n (sideSquare i j (decide (s < 0), decide (t < 0))).1
        (sideSquare i j (decide (s < 0), decide (t < 0))).2 := by
  obtain ⟨x, hx, hxe⟩ := exists_mem_Ioo_gridAngle hn i (decide (s < 0)) |s| ⟨abs_pos.2 hs, hs'⟩
  obtain ⟨y, hy, hye⟩ := exists_mem_Ioo_gridAngle hn j (decide (t < 0)) |t| ⟨abs_pos.2 ht, ht'⟩
  have key : ∀ (a : ℝ) {u : ℝ}, u ≠ 0 →
      (if decide (u < 0) then a - |u| else a + |u|) = a + u := by
    intro a u hu
    rcases lt_or_gt_of_ne hu with h | h
    · rw [decide_eq_true h, if_pos rfl, abs_of_neg h]
      ring
    · rw [decide_eq_false h.not_gt, if_neg Bool.false_ne_true, abs_of_pos h]
  rw [key _ hs] at hxe
  rw [key _ ht] at hye
  exact ⟨(x, y), ⟨hx, hy⟩, Prod.ext hxe hye⟩

/-- Turning the angle of a grid coordinate moves it proportionally. -/
theorem gridAngle_mul_exp (hn : n ≠ 0) (x θ : ℝ) :
    gridAngle n x * Circle.exp θ = gridAngle n (x + θ * n / (2 * π)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [gridAngle, gridAngle, ← Circle.exp_add]
  congr 1
  field_simp

/-- A circle whose angle is less than one step away from that of another is that circle, and its
angle coordinate there is zero. -/
theorem eq_of_abs_angleChart_lt (a i : Fin n)
    (h : |AngleTorus.angleChart (gridAngle n i) (gridAngle n a)| < π / n) :
    a = i ∧ AngleTorus.angleChart (gridAngle n i) (gridAngle n a) = 0 := by
  have hn : n ≠ 0 := fun e => (e ▸ i).elim0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set θ := AngleTorus.angleChart (gridAngle n i) (gridAngle n a) with hθ
  have he : gridAngle n (a : ℝ) = gridAngle n ((i : ℝ) + θ * n / (2 * π)) := by
    rw [← gridAngle_mul_exp hn, hθ, AngleTorus.angleChart_apply, Circle.exp_arg, mul_div_cancel]
  obtain ⟨m, hm⟩ := (gridAngle_eq_iff hn).1 he
  have hw : |θ * n / (2 * π)| < 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hn0, abs_of_pos Real.two_pi_pos,
      div_lt_iff₀ Real.two_pi_pos]
    calc |θ| * n < π / n * n := mul_lt_mul_of_pos_right h hn0
      _ = 1 / 2 * (2 * π) := by field_simp
  set k : ℤ := (a : ℕ) - (i : ℕ) - m * n with hk
  have hk' : (k : ℝ) = θ * n / (2 * π) := by
    rw [hk]
    push_cast
    linarith
  have hk0 : k = 0 := by
    rw [← hk', ← Int.cast_abs] at hw
    have h5 : |k| < 1 := Int.cast_lt.1 (hw.trans (by norm_num : (1 / 2 : ℝ) < ((1 : ℤ) : ℝ)))
    exact Int.abs_lt_one_iff.1 h5
  rw [hk0, Int.cast_zero, eq_comm] at hk'
  refine ⟨gridAngle_natCast_injective ?_, ?_⟩
  · simp only
    rw [he, hk', add_zero]
  · rcases div_eq_zero_iff.1 hk' with h | h
    · exact (mul_eq_zero.1 h).resolve_right hn0.ne'
    · exact absurd h Real.two_pi_pos.ne'

/-- The coordinate at a lattice point of the point itself is zero. -/
theorem chartAt_gridPoint_self (x : ℝ × ℝ) :
    chartAt ℂ (gridPoint n x) (gridPoint n x) = 0 := by
  rw [gridPoint, AngleTorus.chartAt_mk_apply, div_self', div_self']
  simp

/-- The parts of the coordinate at a point are the two angle coordinates. -/
theorem re_im_chartAt (p q : AngleTorus) :
    (chartAt ℂ p q).re = AngleTorus.angleChart p.1 q.1 ∧
      (chartAt ℂ p q).im = AngleTorus.angleChart p.2 q.2 := by
  rw [show chartAt ℂ p = AngleTorus.chart p from rfl, AngleTorus.chart_apply]
  simp

/-- A grid circle through a point near a lattice point passes through the lattice point, and the
coordinate across it of the point is zero. -/
theorem eq_of_isNear {i j : Fin n} {δ : ℝ} (hδ : δ ≤ π / n) {q : AngleTorus}
    (h : IsNear (gridPoint n (i, j)) δ q) :
    (∀ a : Fin n, q.1 = gridAngle n a →
      a = i ∧ (chartAt ℂ (gridPoint n (i, j)) q).re = 0) ∧
    ∀ b : Fin n, q.2 = gridAngle n b →
      b = j ∧ (chartAt ℂ (gridPoint n (i, j)) q).im = 0 := by
  have hd := h.2
  rw [chartAt_gridPoint_self, sub_zero] at hd
  obtain ⟨hre, him⟩ := re_im_chartAt (gridPoint n (i, j)) q
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h1 := ((Complex.abs_re_le_norm _).trans_lt hd).trans_le hδ
    rw [hre, ha] at h1
    rw [hre, ha]
    exact eq_of_abs_angleChart_lt a i h1
  · have h1 := ((Complex.abs_im_le_norm _).trans_lt hd).trans_le hδ
    rw [him, hb] at h1
    rw [him, hb]
    exact eq_of_abs_angleChart_lt b j h1

/-- A point whose coordinate at `p` is zero is `p`. -/
theorem eq_gridPoint_of_chartAt_eq_zero {x : ℝ × ℝ} {q : AngleTorus}
    (hq : q ∈ (chartAt ℂ (gridPoint n x)).source) (h : chartAt ℂ (gridPoint n x) q = 0) :
    q = gridPoint n x :=
  (chartAt ℂ (gridPoint n x)).injOn hq (mem_chart_source ℂ _)
    (h.trans (chartAt_gridPoint_self x).symm)

/-- Near a lattice point the horizontal circles are on the positive and the vertical circles on
the negative side of the square of `c (1 - i)`. -/
theorem hasCornerSide_grid {i j : Fin n} {δ c : ℝ} (hδ : δ ≤ π / n) (hc : 0 < c) :
    HasCornerSide (gridPoint n (i, j)) ((c : ℂ) * (1 - Complex.I)) δ
        (Manifold3.circleSet (horizontal n)) 1 ∧
      HasCornerSide (gridPoint n (i, j)) ((c : ℂ) * (1 - Complex.I)) δ
        (Manifold3.circleSet (vertical n)) (-1) := by
  have hK : conj (((c : ℂ) * (1 - Complex.I)) ^ 2) = ((2 * c ^ 2 : ℝ) : ℂ) * Complex.I := by
    simp only [map_pow, map_mul, map_sub, Complex.conj_ofReal, map_one, Complex.conj_I]
    push_cast
    linear_combination (c : ℂ) ^ 2 * Complex.I_sq
  refine ⟨⟨Or.inr (Or.inl rfl), fun q hq hnear => ⟨one_ne_zero, fun hne => ?_⟩⟩,
    ⟨Or.inr (Or.inr rfl), fun q hq hnear => ⟨by norm_num, fun hne => ?_⟩⟩⟩
  · obtain ⟨b, hb⟩ := mem_circleSet_horizontal.1 hq
    obtain ⟨-, him⟩ := (eq_of_isNear hδ hnear).2 b hb
    have hre : (chartAt ℂ (gridPoint n (i, j)) q).re ≠ 0 := fun h0 =>
      hne (eq_gridPoint_of_chartAt_eq_zero hnear.1 (Complex.ext h0 him))
    rw [sqCoord, chartAt_gridPoint_self, sub_zero, hK]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, him]
    push_cast
    ring_nf
    positivity
  · obtain ⟨a, ha⟩ := mem_circleSet_vertical.1 hq
    obtain ⟨-, hre⟩ := (eq_of_isNear hδ hnear).1 a ha
    have him : (chartAt ℂ (gridPoint n (i, j)) q).im ≠ 0 := fun h0 =>
      hne (eq_gridPoint_of_chartAt_eq_zero hnear.1 (Complex.ext hre h0))
    rw [sqCoord, chartAt_gridPoint_self, sub_zero, hK]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hre]
    push_cast
    ring_nf
    positivity

/-- The point of a small parameter of the pencil at a lattice point is in the square of its
quadrant. -/
theorem pencilPoint_mem_sideSquare (i j : Fin n) {δ : ℝ} (hδ : δ ≤ π / n) {κ : ℂ}
    (hre : κ.re ≠ 0) (him : κ.im ≠ 0) (hκ : ‖κ‖ * radius (gridPoint n (i, j)) < δ) :
    pencilPoint (gridPoint n (i, j)) κ ∈
      openSquare n (sideSquare i j (decide (κ.re < 0), decide (κ.im < 0))).1
        (sideSquare i j (decide (κ.re < 0), decide (κ.im < 0))).2 := by
  have hn : n ≠ 0 := fun e => (e ▸ i).elim0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hr := radius_pos (gridPoint n ((i : ℝ), (j : ℝ)))
  set r := radius (gridPoint n ((i : ℝ), (j : ℝ))) / (1 + ‖κ‖) with hr'
  have hrpos : 0 < r := by positivity
  set F : ℝ := r * n / (2 * π) with hF
  have hFpos : 0 < F := by positivity
  have hpt : pencilPoint (gridPoint n ((i : ℝ), (j : ℝ))) κ =
      gridPoint n ((i : ℝ) + κ.re * F, (j : ℝ) + κ.im * F) := by
    rw [pencilPoint, chartAt_gridPoint_self, zero_add,
      show chartAt ℂ (gridPoint n ((i : ℝ), (j : ℝ))) =
        AngleTorus.chart (gridPoint n ((i : ℝ), (j : ℝ))) from rfl,
      AngleTorus.chart_symm_apply, pencilCoord, ← hr']
    simp only [gridPoint, AngleTorus.mk, gridAngle_mul_exp hn, Complex.re_mul_ofReal,
      Complex.im_mul_ofReal, hF]
    refine Prod.ext ?_ ?_ <;> simp [mul_div_assoc, mul_assoc]
  have hsmall : ∀ u : ℝ, |u| ≤ ‖κ‖ → |u * F| < 1 := by
    intro u hu
    have h1 : ‖κ‖ * r < π / n := by
      refine lt_of_le_of_lt ?_ (hκ.trans_le hδ)
      refine mul_le_mul_of_nonneg_left (div_le_self hr.le ?_) (norm_nonneg _)
      linarith [norm_nonneg κ]
    rw [abs_mul, abs_of_pos hFpos, hF]
    calc |u| * (r * n / (2 * π)) ≤ ‖κ‖ * (r * n / (2 * π)) :=
          mul_le_mul_of_nonneg_right hu (by positivity)
      _ = ‖κ‖ * r * (n / (2 * π)) := by ring
      _ < π / n * (n / (2 * π)) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ ≤ 1 := by field_simp; norm_num
  have hsign : ∀ u : ℝ, decide (u * F < 0) = decide (u < 0) := fun u =>
    decide_eq_decide.2 ⟨fun h => (mul_neg_iff.1 h).elim (fun h => absurd h.2 hFpos.not_gt) And.left,
      fun h => mul_neg_of_neg_of_pos h hFpos⟩
  have h := gridPoint_mem_sideSquare hn i j (mul_ne_zero hre hFpos.ne')
    (hsmall _ (Complex.abs_re_le_norm κ)) (mul_ne_zero him hFpos.ne')
    (hsmall _ (Complex.abs_im_le_norm κ))
  rw [hsign, hsign] at h
  rw [hpt]
  exact h

/-- The open squares avoid the grid circles. -/
theorem openSquare_subset_offCurves (a b : Fin n) :
    openSquare n a b ⊆ offCurves (range ∘ horizontal n) (range ∘ vertical n) :=
  openSquare_subset_compl a b

/-- The grid circles are closed. -/
theorem isClosed_range_circles :
    (∀ k, IsClosed ((range ∘ horizontal n) k)) ∧ ∀ k, IsClosed ((range ∘ vertical n) k) :=
  ⟨fun k => (isCompact_range (isCurveFamily_horizontal.continuous k)).isClosed,
    fun k => (isCompact_range (isCurveFamily_vertical.continuous k)).isClosed⟩

/-- **The domain of a class is constant on the squares.** -/
theorem eq_cellValue_of_isDomain {s t : SymmetricProductSpace AngleTorus n}
    {φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n)) s t}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f)
    (a b : Fin n) : ∀ q ∈ openSquare n a b, f q = cellValue n f (a, b) := by
  intro q hq
  have hn : n ≠ 0 := fun e => (e ▸ a).elim0
  have hc := gridPoint_mem_openSquare a b (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  refine hf.eq_of_mem_connectedComponentIn isClosed_range_circles.1 isClosed_range_circles.2
    (openSquare_subset_offCurves a b hc) ?_
  rw [show offCurves (range ∘ horizontal n) (range ∘ vertical n) =
    (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n))ᶜ from rfl,
    connectedComponentIn_eq_openSquare hn hc]
  exact hq

/-- The number of points of a state at a lattice point. -/
theorem entryCount_stateTuple (x : State n) (i j : Fin n) :
    FloerAnalysis.entryCount (gridPoint n ((i : ℝ), (j : ℝ))) (stateTuple n x) =
      if x i = j then 1 else 0 := by
  classical
  have hmem : ∀ k, stateTuple n x k = gridPoint n ((i : ℝ), (j : ℝ)) ↔ k = i ∧ x i = j :=
    fun k => ⟨fun h => by
      obtain ⟨h1, h2⟩ := gridPoint_natCast_inj h
      subst h1
      exact ⟨rfl, h2⟩, fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl⟩
  rw [FloerAnalysis.entryCount, Finset.filter_congr fun k _ => hmem k]
  split_ifs with h
  · simp [h, Finset.filter_eq']
  · simp [h]

/-- **The corners of the domain of a class.**  Around every lattice point the chain of the domain
has as alternating sum the required corners of the two states. -/
theorem cornerDiff_cellValue_eq {x y : State n}
    {φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))
      (SymmetricProductSpace.mk (stateTuple n x)) (SymmetricProductSpace.mk (stateTuple n y))}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f)
    (i j : Fin n) : cornerDiff (cellValue n f) i j = stateDiff x y i j := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have hn : n ≠ 0 := fun e => (e ▸ i).elim0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set p := gridPoint n ((i : ℝ), (j : ℝ))
  have hr := radius_pos p
  set δ : ℝ := min (radius p) (π / n) with hδdef
  have hδ : 0 < δ := lt_min hr (by positivity)
  set c : ℝ := δ / (4 * radius p) with hcdef
  have hc : 0 < c := by positivity
  set κ : ℂ := (c : ℂ) * (1 - Complex.I) with hκdef
  have hκ1 : κ.re = c ∧ κ.im = -c := by simp [hκdef]
  have hκ : κ ≠ 0 := fun h => hc.ne' (hκ1.1.symm.trans (by simp [h]))
  have hκn : ‖κ‖ * radius p < δ := by
    have h1 : ‖κ‖ ≤ 2 * c := by
      refine (Complex.norm_le_abs_re_add_abs_im κ).trans ?_
      rw [hκ1.1, hκ1.2, abs_neg, abs_of_pos hc]
      linarith
    calc ‖κ‖ * radius p ≤ 2 * c * radius p := mul_le_mul_of_nonneg_right h1 hr.le
      _ = δ / 2 := by rw [hcdef]; field_simp; ring
      _ < δ := half_lt_self hδ
  have hwind : ∀ (e : Bool × Bool) (κ' : ℂ), ‖κ'‖ = ‖κ‖ → κ'.re ≠ 0 → κ'.im ≠ 0 →
      (decide (κ'.re < 0), decide (κ'.im < 0)) = e →
      HasDiscWinding SymmetricProductSpace.mk (pencilPoint p κ') (diskExtension u)
        (cellValue n f (sideSquare i j e)) := by
    intro e κ' hnorm h1 h2 he
    have hm := pencilPoint_mem_sideSquare i j (min_le_right _ _) h1 h2 (hnorm ▸ hκn)
    rw [he] at hm
    have hoff := openSquare_subset_offCurves _ _ hm
    rw [← eq_cellValue_of_isDomain hf _ _ _ hm]
    exact (CLS.hasClassMultiplicity_iff_hasWindingAt (notMem_of_mem_offCurves hoff).1
      (notMem_of_mem_offCurves hoff).2 hu).1 ((hf _ hoff _).2 rfl)
  have w₀ := hwind (false, true) κ rfl (by simp [hκ1, hc.ne']) (by simp [hκ1, hc.ne'])
    (by simp [hκ1, hc, hc.le])
  have w₁ := hwind (false, false) (Complex.I * κ) (by simp) (by simp [hκ1, hc.ne'])
    (by simp [hκ1, hc.ne']) (by simp [hκ1, hc.le])
  have w₂ := hwind (true, false) (-κ) (by simp) (by simp [hκ1, hc.ne']) (by simp [hκ1, hc.ne'])
    (by simp [hκ1, hc, hc.le])
  have w₃ := hwind (true, true) (-(Complex.I * κ)) (by simp) (by simp [hκ1, hc.ne'])
    (by simp [hκ1, hc.ne']) (by simp [hκ1, hc])
  have hre : ∀ t : ℝ, (Complex.exp (t * Complex.I)).re = Real.cos t :=
    Complex.exp_ofReal_mul_I_re
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hext : ∀ t : ℝ, diskExtension u (Complex.exp (t * Complex.I)) = u ⟨_, hball t⟩ :=
    fun t => by rw [diskExtension, dif_pos (hball t)]
  obtain ⟨a, ha⟩ := exists_isBoundaryLift isCurveFamily_horizontal (u := u) (t₀ := -(π / 2))
    (t₁ := π / 2) fun t ht => hext t ▸ hu.2.2.1 _ (Complex.norm_exp_ofReal_mul_I t)
      (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc ht)
  obtain ⟨b, hb⟩ := exists_isBoundaryLift isCurveFamily_vertical (u := u) (t₀ := π / 2)
    (t₁ := π + π / 2) fun t ht => hext t ▸ hu.2.2.2 _ (Complex.norm_exp_ofReal_mul_I t)
      (by rw [hre]; exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 ht.2)
  set τ : ℕ → ℝ := fun k => -(π / 2) + k * π with hτ
  have t0 : τ 0 = -(π / 2) := by simp [hτ]
  have t1 : τ 1 = π / 2 := by simp [hτ]; ring
  have t2 : τ 2 = π + π / 2 := by simp [hτ]; ring
  set P : ℕ → ℝ → Fin n → AngleTorus := fun k s l =>
    if k = 0 then horizontal n l (Circle.exp (a l s)) else vertical n l (Circle.exp (b l s)) with hP
  have hx : diskExtension u (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) =
      SymmetricProductSpace.mk (stateTuple n x) := by
    rw [hext]
    refine hu.1 _ ?_
    show Complex.exp _ = _
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  have hx' : diskExtension u (Complex.exp ((π + π / 2 : ℝ) * Complex.I)) =
      SymmetricProductSpace.mk (stateTuple n x) := by
    rw [← hx]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    push_cast
    ring
  have hy : diskExtension u (Complex.exp ((π / 2 : ℝ) * Complex.I)) =
      SymmetricProductSpace.mk (stateTuple n y) := by
    rw [hext]
    refine hu.2.1 _ ?_
    show Complex.exp _ = _
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hends : ∀ (z : State n) (Q : Fin n → AngleTorus),
      SymmetricProductSpace.mk Q = SymmetricProductSpace.mk (stateTuple n z) →
      (∀ l, Q l = p ∨ ¬ IsNear p δ (Q l)) ∧
        FloerAnalysis.entryCount p Q = if z i = j then 1 else 0 := by
    intro z Q hQ
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQ.symm
    refine ⟨fun l => (em (IsNear p δ (stateTuple n z (σ l)))).elim (fun h => Or.inl ?_) Or.inr,
      by rw [entryCount_comp_perm, entryCount_stateTuple]⟩
    obtain ⟨h1, h2⟩ := eq_of_isNear (min_le_right _ _) h
    exact Prod.ext ((congrArg (fun k : Fin n => gridAngle n k) (h1 _ rfl).1))
      (congrArg (fun k : Fin n => gridAngle n k) (h2 _ rfl).1)
  have e0 := hends x (P 0 (τ 0)) (by
    simpa [hP, t0] using (ha.2 _ (left_mem_Icc.2 (by linarith [Real.pi_pos]))).trans hx)
  have e1 := hends y (P 0 (τ 1)) (by
    simpa [hP, t1] using (ha.2 _ (right_mem_Icc.2 (by linarith [Real.pi_pos]))).trans hy)
  have f1 := hends y (P 1 (τ 1)) (by
    simpa [hP, t1] using (hb.2 _ (left_mem_Icc.2 (by linarith [Real.pi_pos]))).trans hy)
  have f2 := hends x (P 1 (τ 2)) (by
    simpa [hP, t2] using (hb.2 _ (right_mem_Icc.2 (by linarith [Real.pi_pos]))).trans hx')
  obtain ⟨hA, hB⟩ := hasCornerSide_grid (i := i) (j := j) (min_le_right (radius p) _) hc
  have key := corner_identity hκ hδ (min_le_left _ _) hκn w₀ w₁ w₂ w₃ (m := 2) (t := τ)
    (fun k _ => by simp only [hτ]; push_cast; nlinarith [Real.pi_pos])
    (by rw [t0, t2]; ring)
    (C := fun k => if k = 0 then Manifold3.circleSet (horizontal n)
      else Manifold3.circleSet (vertical n))
    (ν := fun k => if k = 0 then 1 else -1) (P := P)
    (fun k hk => by
      interval_cases k
      · exact hA
      · exact hB)
    (fun k hk => by
      interval_cases k <;> simp only [zero_add, Nat.reduceAdd, t0, t1, t2, hP]
      · exact continuousOn_pi.2 fun l => (isCurveFamily_horizontal.continuous l).comp_continuousOn
          (Circle.exp.continuous.comp_continuousOn (ha.1 l))
      · exact continuousOn_pi.2 fun l => (isCurveFamily_vertical.continuous l).comp_continuousOn
          (Circle.exp.continuous.comp_continuousOn (hb.1 l)))
    (fun k hk s hs => by
      interval_cases k
      · exact ha.2 s (by rwa [zero_add, t0, t1] at hs)
      · exact hb.2 s (by rwa [t1, show (1 : ℕ) + 1 = 2 from rfl, t2] at hs))
    (fun k hk s _ l => by
      interval_cases k
      · exact mem_iUnion.2 ⟨l, mem_range_self _⟩
      · exact mem_iUnion.2 ⟨l, mem_range_self _⟩)
    (fun k hk l => by
      interval_cases k
      · exact ⟨e0.1 l, e1.1 l⟩
      · exact ⟨f1.1 l, f2.1 l⟩)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, if_pos,
    if_neg one_ne_zero, e0.2, e1.2, f1.2, f2.2, zero_add] at key
  simp only [sideSquare, if_true, if_false, Bool.false_eq_true] at key
  rw [cornerDiff, stateDiff]
  omega

end FloerAnalysis.Grid
