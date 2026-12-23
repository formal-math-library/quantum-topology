/-
Tests for flow spaces.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.IntegerFlowSpace
import Canon.Lemmas.FurtherNotions.FlowSpace.Nonempty
import Canon.FurtherNotions.AnosovFlow.FlowSpace
import Canon.FurtherNotions.AnosovFlow.GromovBoundary.Sanity

/-!
# Tests for flow spaces
-/

namespace FurtherNotions.FlowSpaceSanity

open FockGoncharov IntegerLines
open DehnFilling (wordMetric)
open Published.Geometry (IsQuasiIsometricEmbedding)

universe u v w

variable {G : Type u} [Group G] {S : Set G}

/-- Every word-hyperbolic group has a flow space. -/
theorem nonempty (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) : Nonempty (FlowSpace.{u, u} S) :=
  FlowSpace.nonempty hG hS hgen

/-- Only the flow spaces of a finite group are empty. -/
theorem isEmpty_iff (Φ : FlowSpace S) : IsEmpty Φ.Point ↔ Finite G := by
  refine ⟨fun _ => not_infinite_iff_finite.1 fun _ => ?_, fun _ =>
    ⟨fun u => (GromovBoundarySanity.isEmpty_of_finite (S := S)).false (Φ.ends u).1.1⟩⟩
  obtain ⟨l, -, hl⟩ := FlowSpace.exists_line Φ.finite Φ.closure_eq_top
  have h : ∀ e : ℤ, e.natAbs = 1 → ∃ r : GeodesicRay S, r.1 = fun n : ℕ => l (e * n) := fun e he =>
    (GromovBoundarySanity.exists_ray_iff Φ.closure_eq_top _).2 fun i j => by
      rw [hl, ← mul_sub, Int.natAbs_mul, he, one_mul, Nat.dist]
      omega
  obtain ⟨r, hr⟩ := h 1 rfl
  obtain ⟨r', hr'⟩ := h (-1) rfl
  obtain ⟨u, -⟩ := Φ.isQuotientMap_ends.surjective ⟨(Quot.mk _ r, Quot.mk _ r'), fun h => by
    obtain ⟨C, hC⟩ := (GromovBoundarySanity.mk_eq_mk_iff Φ.closure_eq_top r r').1 h
    have := hC (C + 1)
    rw [← GromovBoundarySanity.dist_mulCayley Φ.closure_eq_top, hr, hr', hl] at this
    omega⟩
  exact isEmptyElim u

/-- No point flows back to itself. -/
theorem eq_zero_of_flow_eq (Φ : FlowSpace S) {u : Φ.Point} {t : ℝ} (h : Φ.flow t u = u) :
    t = 0 := by
  obtain ⟨L, C, hL⟩ := Φ.isQuasiIsometricEmbedding_flow u
  have hn : ∀ n : ℕ, Φ.flow (n * t) u = u := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_one_mul, Φ.flow.map_add, h, ih]
  by_contra h0
  obtain ⟨n, hn'⟩ := exists_nat_gt (L * C / |t|)
  have h1 := hL.le_dist (n * t) 0
  rw [hn, Φ.flow.map_zero_apply, dist_self, dist_zero_right, norm_mul, Real.norm_natCast,
    Real.norm_eq_abs, sub_nonpos, inv_mul_le_iff₀ (one_pos.trans_le hL.one_le)] at h1
  exact h1.not_gt ((div_lt_iff₀ (abs_pos.2 h0)).1 hn')

/-- The metric `|s - t| + √|s - t|` of the line is not hyperbolic, so that no orbit carries it. -/
theorem not_dist_flow_eq (Φ : FlowSpace S) (u : Φ.Point) :
    ¬ ∀ s t, dist (Φ.flow s u) (Φ.flow t u) = |s - t| + √|s - t| := by
  intro h
  have hd (s t a : ℝ) (ha : 0 ≤ a) (hst : t - s = a ^ 2) :
      dist (Φ.flow s u) (Φ.flow t u) = a ^ 2 + a := by
    rw [h, abs_sub_comm, hst, abs_of_nonneg (sq_nonneg a), Real.sqrt_sq ha]
  obtain ⟨δ, hδ⟩ := Φ.exists_fourPoint
  obtain ⟨n, hn, hn1⟩ : ∃ n : ℝ, δ < n ∧ 1 ≤ n := ⟨max (δ + 1) 1, by simp, le_max_right _ _⟩
  have h0 : (0 : ℝ) ≤ n := zero_le_one.trans hn1
  have h1 := hδ (Φ.flow 0 u) (Φ.flow (24 * n ^ 2) u) (Φ.flow (25 * n ^ 2) u) (Φ.flow (49 * n ^ 2) u)
  have h2 (s t : ℝ) (hst : t - s = 24 * n ^ 2) :
      dist (Φ.flow s u) (Φ.flow t u) ≤ 24 * n ^ 2 + 5 * n := by
    rw [h, abs_sub_comm, hst, abs_of_nonneg (by positivity), add_le_add_iff_left,
      Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [hd 0 _ (5 * n) (by positivity) (by ring), hd _ (49 * n ^ 2) (5 * n) (by positivity) (by ring),
    hd 0 (49 * n ^ 2) (7 * n) (by positivity) (by ring), hd _ (25 * n ^ 2) n h0 (by ring),
    ← sub_le_iff_le_add, le_max_iff] at h1
  have h3 := h2 0 (24 * n ^ 2) (by ring)
  have h4 := h2 (25 * n ^ 2) (49 * n ^ 2) (by ring)
  rcases h1 with h1 | h1 <;> nlinarith

/-- Rays that an orbit follows for positive times have the same end. -/
theorem mk_eq_mk_of_dist_le (Φ : FlowSpace S) (u : Φ.Point) {r r' : GeodesicRay S} {D : ℝ}
    (h : ∀ t, 0 ≤ t → ∃ n, dist (Φ.flow t u) (r.1 n • u) ≤ D)
    (h' : ∀ t, 0 ≤ t → ∃ n, dist (Φ.flow t u) (r'.1 n • u) ≤ D) :
    (Quot.mk _ r : GromovBoundary S) = Quot.mk _ r' := by
  let _ := wordMetric Φ.closure_eq_top
  have hd (g h : G) : dist g h = wordLength S (g⁻¹ * h) := by
    rw [← FlowSpace.dist_one_eq_wordLength Φ.closure_eq_top,
      ← SimpleGraph.dist_mulCayley_eq_dist_one Φ.closure_eq_top]
    rfl
  obtain ⟨L, C, hLC⟩ := Φ.exists_dist_smul_le u
  obtain ⟨L', C', hL'⟩ := Φ.isQuasiIsometricEmbedding_flow u
  have hL (g h : G) : dist g h ≤ |L| * dist (g • u) (h • u) + |C| := by
    rw [hd, ← dist_smul g⁻¹, inv_smul_smul, ← mul_smul]
    exact (hLC _).2.trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg)
      (le_abs_self C))
  choose n hn using fun k : ℕ => h k k.cast_nonneg
  choose n' hn' using fun k : ℕ => h' k k.cast_nonneg
  have hr := FlowSpace.dist_ray hd r
  have hr' := FlowSpace.dist_ray hd r'
  -- the times at which the orbit passes near the ray leave no large gaps
  have hstep (k : ℕ) : (n (k + 1) : ℝ) ≤ n k + (|L| * (L' + C' + 2 * D) + |C|) := by
    have h1 := hL'.dist_le k (k + 1 : ℕ)
    have h2 := dist_triangle4 (r.1 (n k) • u) (Φ.flow k u) (Φ.flow (k + 1 : ℕ) u)
      (r.1 (n (k + 1)) • u)
    have h3 := hL (r.1 (n k)) (r.1 (n (k + 1)))
    have h4 : dist (k : ℝ) (k + 1 : ℕ) = 1 := by simp
    have h5 := hn k
    rw [h4, mul_one] at h1
    rw [dist_comm] at h5
    have h6 : dist (r.1 (n k) • u) (r.1 (n (k + 1)) • u) ≤ L' + C' + 2 * D := by
      linarith [hn (k + 1)]
    rw [hr] at h3
    linarith [neg_le_abs ((n k : ℝ) - n (k + 1)), mul_le_mul_of_nonneg_left h6 (abs_nonneg L)]
  have hlarge (m : ℕ) : ∃ k, m ≤ n k := by
    by_contra! hm
    obtain ⟨k, hk⟩ := exists_nat_gt (L' * (|L| * (dist 1 (r.1 0) + m) + |C| + D + C'))
    have h0 := one_pos.trans_le hL'.one_le
    have h1 := hL'.le_dist 0 k
    have h2 := dist_triangle_right (Φ.flow 0 u) (Φ.flow k u) (r.1 (n k) • u)
    have h3 := (hLC (r.1 (n k))).1
    have h4 := dist_triangle 1 (r.1 0) (r.1 (n k))
    have h5 : (n k : ℝ) ≤ m := by exact_mod_cast (hm k).le
    have h6 : (wordLength S (r.1 (n k)) : ℝ) = dist 1 (r.1 (n k)) := by rw [hd, inv_one, one_mul]
    rw [hr, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at h4
    rw [Φ.flow.map_zero_apply] at h1 h2
    rw [dist_comm, dist_zero_right, Real.norm_natCast, sub_le_iff_le_add, inv_mul_le_iff₀ h0] at h1
    have h7 : L * wordLength S (r.1 (n k)) ≤ |L| * (dist 1 (r.1 0) + m) := by
      rw [h6]
      exact mul_le_mul (le_abs_self L) (by linarith) dist_nonneg (abs_nonneg L)
    refine hk.not_ge (h1.trans (mul_le_mul_of_nonneg_left ?_ h0.le))
    linarith [hn k, le_abs_self C]
  -- so every member of the ray is near the orbit
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ m : ℕ, ∃ k, |(m : ℝ) - n k| ≤ B := by
    refine ⟨max (n 0) (|L| * (L' + C' + 2 * D) + |C|), fun m => ?_⟩
    classical
    have h1 := Nat.find_spec (hlarge m)
    refine ⟨Nat.find (hlarge m), ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h1))]
    rcases hk : Nat.find (hlarge m) with _ | k
    · exact le_max_of_le_left (by simp)
    · have h2 : (n k : ℝ) ≤ m := by
        exact_mod_cast (not_le.1 (Nat.find_min (hlarge m) (k.lt_succ_self.trans_eq hk.symm))).le
      exact le_max_of_le_right (by linarith [hstep k])
  obtain ⟨E, hE⟩ := exists_nat_ge (2 * B + dist (r.1 0) (r'.1 0) + 2 * (|L| * (2 * D) + |C|))
  refine Quot.sound ⟨E, fun m => ?_⟩
  obtain ⟨k, hk⟩ := hB m
  have h1 : dist (r.1 (n k)) (r'.1 (n' k)) ≤ |L| * (2 * D) + |C| := by
    refine (hL _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg L)) _)
    have := dist_triangle_left (r.1 (n k) • u) (r'.1 (n' k) • u) (Φ.flow k u)
    linarith [hn k, hn' k]
  have h2 := dist_triangle4 (r.1 m) (r.1 (n k)) (r'.1 (n' k)) (r'.1 m)
  have h3 := dist_triangle4_right (r.1 0) (r.1 (n k)) (r'.1 0) (r'.1 (n' k))
  have h4 := dist_triangle4_left (r.1 0) (r.1 (n k)) (r'.1 0) (r'.1 (n' k))
  have h5 : |(n' k : ℝ) - n k| ≤ dist (r.1 0) (r'.1 0) + (|L| * (2 * D) + |C|) := by
    rw [hr, hr', Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast, zero_sub, abs_neg,
      Nat.abs_cast] at h3 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [hr, hr'] at h2
  rw [← Nat.cast_le (α := ℝ), ← hd]
  refine (h2.trans ?_).trans hE
  linarith [abs_sub_le (n' k : ℝ) (n k) m, abs_sub_comm (m : ℝ) (n k)]

/-- The involution exchanges the two ends of an orbit. -/
theorem ends_reverse (Φ : FlowSpace S) (u : Φ.Point) :
    (Φ.ends (Φ.reverse u)).1 = (Φ.ends u).1.swap := by
  have key : ∀ u, (Φ.ends (Φ.reverse u)).1.1 = (Φ.ends u).1.2 := fun u => by
    obtain ⟨r, hr⟩ := Quot.exists_rep (Φ.ends (Φ.reverse u)).1.1
    obtain ⟨r', hr'⟩ := Quot.exists_rep (Φ.ends u).1.2
    obtain ⟨D, hD⟩ := Φ.exists_dist_le_of_nonneg _ r hr
    obtain ⟨D', hD'⟩ := Φ.exists_dist_le_of_nonpos u r' hr'
    rw [← hr, ← hr']
    refine mk_eq_mk_of_dist_le Φ (Φ.reverse u) (D := max D D')
      (fun t ht => (hD t ht).imp fun n hn => hn.trans (le_max_left _ _)) fun t ht => ?_
    obtain ⟨n, hn⟩ := hD' (-t) (neg_nonpos.2 ht)
    rw [← Φ.reverse.dist_eq, Φ.reverse_flow, Φ.reverse_smul, neg_neg] at hn
    exact ⟨n, hn.trans (le_max_right _ _)⟩
  refine Prod.ext (key u) ?_
  rw [Prod.snd_swap, ← key, Φ.reverse_reverse]

/-- The flow that runs backward, with the two ends exchanged, is a flow space again. -/
def reverse (Φ : FlowSpace S) : FlowSpace S where
  finite := Φ.finite
  closure_eq_top := Φ.closure_eq_top
  Point := Φ.Point
  exists_fourPoint := Φ.exists_fourPoint
  exists_dist_smul_le := Φ.exists_dist_smul_le
  flow := Φ.flow.reverse
  flow_smul t := Φ.flow_smul (-t)
  reverse := Φ.reverse
  reverse_reverse := Φ.reverse_reverse
  reverse_smul := Φ.reverse_smul
  reverse_flow t := Φ.reverse_flow (-t)
  ends u := ⟨(Φ.ends u).1.swap, (Φ.ends u).2.symm⟩
  isQuotientMap_ends :=
    ((Homeomorph.prodComm _ _).subtype fun _ => ne_comm).isQuotientMap.comp Φ.isQuotientMap_ends
  ends_eq_ends_iff u v := by
    have h : (∃ t, Φ.flow.reverse t u = v) ↔ ∃ t, Φ.flow t u = v :=
      (Equiv.neg ℝ).exists_congr fun _ => Iff.rfl
    rw [h, ← Φ.ends_eq_ends_iff, Subtype.ext_iff, Subtype.ext_iff, Prod.swap_inj]
  ends_smul g u := congrArg Prod.swap (Φ.ends_smul g u)
  isQuasiIsometricEmbedding_flow u := by
    obtain ⟨L, C, h⟩ := Φ.isQuasiIsometricEmbedding_flow u
    exact ⟨L, C, h.one_le, h.nonneg, fun s t => dist_neg_neg s t ▸ h.le_dist (-s) (-t),
      fun s t => dist_neg_neg s t ▸ h.dist_le (-s) (-t)⟩
  exists_dist_le_of_nonneg u r h := by
    obtain ⟨D, hD⟩ := Φ.exists_dist_le_of_nonpos u r h
    exact ⟨D, fun t ht => hD (-t) (neg_nonpos.2 ht)⟩
  exists_dist_le_of_nonpos u r h := by
    obtain ⟨D, hD⟩ := Φ.exists_dist_le_of_nonneg u r h
    exact ⟨D, fun t ht => hD (-t) (neg_nonneg.2 ht)⟩

/-- The space `X` with its metric multiplied by the factor `c`. -/
def Scaled (X : Type*) {c : ℝ} (_ : 0 < c) : Type _ := X

noncomputable instance (X : Type*) [MetricSpace X] {c : ℝ} (hc : 0 < c) :
    MetricSpace (Scaled X hc) :=
  @MetricSpace.ofDistTopology X _ (fun u v => c * dist u v) (by simp)
    (fun u v => by rw [dist_comm])
    (fun u v w => (mul_le_mul_of_nonneg_left (dist_triangle u v w) hc.le).trans_eq (mul_add _ _ _))
    (fun s => by
      rw [Metric.isOpen_iff]
      refine forall₂_congr fun u _ => ⟨fun ⟨ε, hε, h⟩ => ⟨c * ε, mul_pos hc hε, fun v hv => h ?_⟩,
        fun ⟨ε, hε, h⟩ => ⟨ε / c, div_pos hε hc, fun v hv => h v ?_⟩⟩
      · exact Metric.mem_ball'.2 (lt_of_mul_lt_mul_left hv hc.le)
      · exact (lt_div_iff₀' hc).1 (Metric.mem_ball'.1 hv))
    fun u v h => dist_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc.ne')

instance (X : Type*) [MulAction G X] {c : ℝ} (hc : 0 < c) : MulAction G (Scaled X hc) :=
  inferInstanceAs (MulAction G X)

/-- The metric of a flow space may be multiplied by a positive factor. -/
theorem exists_rescaled (Φ : FlowSpace.{u, v} S) {c : ℝ} (hc : 0 < c) :
    ∃ (Ψ : FlowSpace.{u, v} S) (e : Φ.Point ≃ Ψ.Point), (∀ (g : G) u, e (g • u) = g • e u) ∧
      ∀ u v, dist (e u) (e v) = c * dist u v := by
  obtain ⟨M, h1, h2, h3⟩ : ∃ M, 1 ≤ M ∧ c ≤ M ∧ 1 ≤ M * c :=
    ⟨max 1 (max c c⁻¹), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), by
      rw [← inv_mul_cancel₀ hc.ne']
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hc.le⟩
  exact ⟨{
    finite := Φ.finite
    closure_eq_top := Φ.closure_eq_top
    Point := Scaled Φ.Point hc
    properSpace := ⟨fun u r => by
      have h : Metric.closedBall u r = (Metric.closedBall u (r / c) : Set Φ.Point) :=
        Set.ext fun v => (le_div_iff₀' hc).symm
      exact h ▸ isCompact_closedBall (α := Φ.Point) u (r / c)⟩
    exists_fourPoint := by
      obtain ⟨δ, hδ⟩ := Φ.exists_fourPoint
      refine ⟨c * δ, fun w x y z => ?_⟩
      have := mul_le_mul_of_nonneg_left (hδ w x y z) hc.le
      rw [mul_add, mul_add, mul_max_of_nonneg _ _ hc.le, mul_add, mul_add] at this
      exact this
    isIsometricSMul := ⟨fun g => Isometry.of_dist_eq fun u v =>
      congrArg (c * ·) (dist_smul (X := Φ.Point) g u v)⟩
    properlyDiscontinuousSMul := Φ.properlyDiscontinuousSMul
    compactSpace := Φ.compactSpace
    exists_dist_smul_le u := by
      obtain ⟨L, C, h⟩ := Φ.exists_dist_smul_le u
      have h' : ∀ x : ℝ, 0 ≤ x → L * x + C ≤ |L| * x + |C| := fun x hx =>
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self L) hx) (le_abs_self C)
      refine ⟨M * |L|, M * |C|, fun g => ⟨?_, ?_⟩⟩
      · refine (mul_le_mul h2 ((h g).1.trans (h' _ (Nat.cast_nonneg _))) dist_nonneg
          (hc.le.trans h2)).trans_eq ?_
        rw [mul_add, mul_assoc]
      · exact ((h g).2.trans (h' _ dist_nonneg)).trans (add_le_add
          ((le_mul_of_one_le_left (mul_nonneg (abs_nonneg L) dist_nonneg) h3).trans_eq
            (mul_mul_mul_comm M c |L| _)) (le_mul_of_one_le_left (abs_nonneg C) h1))
    flow := Φ.flow
    flow_smul := Φ.flow_smul
    reverse := ⟨Φ.reverse.toEquiv, Isometry.of_dist_eq fun u v =>
      congrArg (c * ·) (Φ.reverse.dist_eq u v)⟩
    reverse_reverse := Φ.reverse_reverse
    reverse_smul := Φ.reverse_smul
    reverse_flow := Φ.reverse_flow
    ends := Φ.ends
    isQuotientMap_ends := Φ.isQuotientMap_ends
    ends_eq_ends_iff := Φ.ends_eq_ends_iff
    ends_smul := Φ.ends_smul
    isQuasiIsometricEmbedding_flow u := by
      obtain ⟨L, C, h⟩ := Φ.isQuasiIsometricEmbedding_flow u
      refine ⟨M * L, c * C, one_le_mul_of_one_le_of_one_le h1 h.one_le,
        mul_nonneg hc.le h.nonneg, fun s t => ?_, fun s t => ?_⟩
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.le_dist s t) hc.le)
        rw [mul_sub, mul_inv, ← mul_assoc]
        refine sub_le_sub_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (inv_nonneg.2 (zero_le_one.trans h.one_le))) dist_nonneg) _
        exact (inv_le_iff_one_le_mul₀' (one_pos.trans_le h1)).2 h3
      · refine (mul_le_mul_of_nonneg_left (h.dist_le s t) hc.le).trans ?_
        rw [mul_add, ← mul_assoc]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
          (zero_le_one.trans h.one_le)) dist_nonneg) _
    exists_dist_le_of_nonneg u r h := by
      obtain ⟨D, hD⟩ := Φ.exists_dist_le_of_nonneg u r h
      exact ⟨c * D, fun t ht => (hD t ht).imp fun n hn => mul_le_mul_of_nonneg_left hn hc.le⟩
    exists_dist_le_of_nonpos u r h := by
      obtain ⟨D, hD⟩ := Φ.exists_dist_le_of_nonpos u r h
      exact ⟨c * D, fun t ht => (hD t ht).imp fun n hn => mul_le_mul_of_nonneg_left hn hc.le⟩ },
    .refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every orbit of the group comes within a bounded distance of all points. -/
theorem exists_forall_dist_smul_le (Φ : FlowSpace S) (u : Φ.Point) :
    ∃ R, ∀ v, ∃ g : G, dist v (g • u) ≤ R := by
  obtain ⟨F, -, hF⟩ := Φ.exists_cocompactFlow
  obtain ⟨R, hR⟩ := F.isCompact_core.isBounded.subset_closedBall u
  refine ⟨R, fun v => (F.exists_mem_interior v).imp fun g hg => ?_⟩
  rw [← (F.hol g).apply_symm_apply v, hF, dist_smul]
  exact hR (interior_subset hg)

/-- The orbits of the group in two flow spaces are quasi-isometric. -/
theorem exists_dist_smul_smul_le (Φ : FlowSpace.{u, v} S) (Ψ : FlowSpace.{u, w} S) (u : Φ.Point)
    (v : Ψ.Point) :
    ∃ A, 0 ≤ A ∧ ∀ (g h : G) D, dist (g • u) (h • u) ≤ D → dist (g • v) (h • v) ≤ A * (D + 1) := by
  obtain ⟨L, C, hL⟩ := Φ.exists_dist_smul_le u
  obtain ⟨L', C', hL'⟩ := Ψ.exists_dist_smul_le v
  refine ⟨|L'| * (|L| + |C|) + |C'|, by positivity, fun g k D h => ?_⟩
  have h1 := (hL (g⁻¹ * k)).2
  have h2 := (hL' (g⁻¹ * k)).1
  rw [← dist_smul g, smul_smul, mul_inv_cancel_left] at h1 h2
  have h0 : 0 ≤ D := dist_nonneg.trans h
  have h3 : (wordLength S (g⁻¹ * k) : ℝ) ≤ |L| * D + |C| := h1.trans (add_le_add
    (mul_le_mul (le_abs_self L) h dist_nonneg (abs_nonneg L)) (le_abs_self C))
  have h4 := mul_le_mul (le_abs_self L') h3 (Nat.cast_nonneg _) (abs_nonneg L')
  have h5 : 0 ≤ |L'| * |L| + |L'| * |C| * D + |C'| * D := by positivity
  linarith [le_abs_self C']

/-- A flow space is unique up to quasi-isometry: any two are related by a map that changes distances
by bounded factors and summands, comes near to all points and nearly commutes with the group. -/
theorem exists_quasiIsometry (Φ : FlowSpace.{u, v} S) (Ψ : FlowSpace.{u, w} S) :
    ∃ f : Φ.Point → Ψ.Point, IsQuasiIsometricEmbedding f ∧
      ∃ C, (∀ v, ∃ u, dist (f u) v ≤ C) ∧ ∀ (g : G) u, dist (f (g • u)) (g • f u) ≤ C := by
  obtain h | ⟨⟨u₀⟩⟩ := isEmpty_or_nonempty Φ.Point
  · have : IsEmpty Ψ.Point := (isEmpty_iff Ψ).2 ((isEmpty_iff Φ).1 h)
    exact ⟨isEmptyElim, ⟨1, 0, le_rfl, le_rfl, fun u => isEmptyElim u, fun u => isEmptyElim u⟩, 0,
      fun v => isEmptyElim v, fun _ u => isEmptyElim u⟩
  obtain ⟨v₀⟩ : Nonempty Ψ.Point := by
    rw [← not_isEmpty_iff, isEmpty_iff, ← isEmpty_iff Φ, not_isEmpty_iff]
    exact ⟨u₀⟩
  obtain ⟨R, hR⟩ := exists_forall_dist_smul_le Φ u₀
  obtain ⟨R', hR'⟩ := exists_forall_dist_smul_le Ψ v₀
  obtain ⟨A, hA, h⟩ := exists_dist_smul_smul_le Φ Ψ u₀ v₀
  obtain ⟨A', hA', h'⟩ := exists_dist_smul_smul_le Ψ Φ v₀ u₀
  choose k hk using hR
  have hR0 : 0 ≤ R := dist_nonneg.trans (hk u₀)
  refine ⟨fun u => k u • v₀, ⟨A + A' + 1, A * (2 * R + 1) + 2 * R + 1, by linarith, by positivity,
    fun u v => ?_, fun u v => ?_⟩, A * (2 * R + 1) + |R'|, fun v => ?_, fun g u => ?_⟩
  · have h1 := h' (k u) (k v) _ le_rfl
    have h2 := dist_triangle4_right u v (k u • u₀) (k v • u₀)
    have h3 : 0 ≤ (A + 1) * dist (k u • v₀) (k v • v₀) +
      (A + A' + 1) * (A * (2 * R + 1)) + (A + A') * (2 * R) + A + 1 := by positivity
    rw [sub_le_iff_le_add, inv_mul_le_iff₀ (by positivity)]
    linarith [hk u, hk v]
  · have h1 := h (k u) (k v) (dist u v + 2 * R) (by
      linarith [dist_triangle4_left u v (k u • u₀) (k v • u₀), hk u, hk v])
    have h2 : 0 ≤ (A' + 1) * dist u v + 2 * R + 1 := by positivity
    linarith
  · obtain ⟨g, hg⟩ := hR' v
    have h1 := h (k (g • u₀)) g R ((dist_comm _ _).trans_le (hk _))
    refine ⟨g • u₀, ?_⟩
    linarith [dist_triangle_right (k (g • u₀) • v₀) v (g • v₀), le_abs_self R', mul_nonneg hA hR0]
  · have h1 := h (k (g • u)) (g * k u) (2 * R) (by
      have h2 := hk u
      rw [← dist_smul g, smul_smul] at h2
      linarith [dist_triangle_left (k (g • u) • u₀) ((g * k u) • u₀) (g • u), hk (g • u)])
    rw [smul_smul]
    linarith [abs_nonneg R']

/-! ### The integers -/

/-- The integers have a flow space. -/
theorem nonempty_int : Nonempty (FlowSpace.{0, 0} gens) :=
  ⟨flowSpace⟩

/-- In a flow space of the integers the generator moves the points of an orbit by a fixed time,
forward if the orbit ends above and backward if it ends below. -/
theorem exists_smul_flow_eq (Φ : FlowSpace gens) (u : Φ.Point) :
    ∃ s : ℝ, (∀ t, gen • Φ.flow t u = Φ.flow (t + s) u) ∧
      ((Φ.ends u).1.1 = intEnd true → 0 < s) ∧ ((Φ.ends u).1.1 = intEnd false → s < 0) := by
  have h1 : Φ.ends u = Φ.ends (gen • u) := Subtype.ext (by
    rw [Φ.ends_smul]
    exact Prod.ext (smul_eq_self gen _).symm (smul_eq_self gen _).symm)
  obtain ⟨s, hs⟩ := (Φ.ends_eq_ends_iff _ _).1 h1
  have key : ∀ b, (Φ.ends u).1.1 = intEnd b → 0 < if b then s else -s := fun b hb => by
    obtain ⟨D, hD⟩ := Φ.exists_dist_le_of_nonneg u (intRay b) hb.symm
    refine pos_of_dist_le (Φ.isQuasiIsometricEmbedding_flow u) (D := D) fun t ht => ?_
    obtain ⟨n, hn⟩ := hD t ht
    exact ⟨n, intRay_smul Φ.flow_smul hs.symm b n ▸ hn⟩
  exact ⟨s, fun t => by rw [← Φ.flow_smul, ← hs, ← Φ.flow.map_add], key true,
    fun h => neg_pos.1 (key false h)⟩

/-- Every flow space of the integers has two orbits. -/
theorem card_orbits (Φ : FlowSpace gens) :
    Nat.card (Quot fun u v : Φ.Point => ∃ t, Φ.flow t u = v) = 2 := by
  let f : (Quot fun u v : Φ.Point => ∃ t, Φ.flow t u = v) →
      {x : GromovBoundary gens × GromovBoundary _ // x.1 ≠ x.2} :=
    Quot.lift Φ.ends fun u v h => (Φ.ends_eq_ends_iff u v).2 h
  have hf : Function.Bijective f := by
    refine ⟨?_, fun x => (Φ.isQuotientMap_ends.surjective x).imp' (Quot.mk _) fun _ h => h⟩
    rintro ⟨u⟩ ⟨v⟩ h
    exact Quot.sound ((Φ.ends_eq_ends_iff u v).1 h)
  let g : Bool → {x : GromovBoundary gens × GromovBoundary _ //
      x.1 ≠ x.2} := fun b => ⟨(intEnd b, intEnd !b), fun h => by
    simpa using bijective_intEnd.injective h⟩
  have hg : Function.Bijective g := by
    refine ⟨fun b c h => bijective_intEnd.injective (congrArg (fun x => x.1.1) h), ?_⟩
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨x, rfl⟩ := bijective_intEnd.surjective a
    obtain ⟨y, rfl⟩ := bijective_intEnd.surjective b
    obtain rfl : y = !x := Bool.eq_not_iff.2 fun h => hab (congrArg intEnd h.symm)
    exact ⟨x, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), ← Nat.card_congr (Equiv.ofBijective g hg)]
  simp

/-! ### The lattice in the plane -/

/-- The generators of the lattice in the plane. -/
abbrev latticeGens : Set (Multiplicative (ℤ × ℤ)) := {.ofAdd (1, 0), .ofAdd (0, 1)}

theorem eq_zpow_mul_zpow (g : Multiplicative (ℤ × ℤ)) :
    Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ g.toAdd.1 *
      Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ g.toAdd.2 = g := by
  rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  simp

theorem closure_latticeGens : Subgroup.closure latticeGens = ⊤ :=
  eq_top_iff.2 fun g _ => Subgroup.mem_closure_pair.2 ⟨_, _, eq_zpow_mul_zpow g⟩

/-- The word length of a lattice point is the sum of its coordinates without their signs. -/
theorem wordLength_lattice (g : Multiplicative (ℤ × ℤ)) :
    wordLength latticeGens g = g.toAdd.1.natAbs + g.toAdd.2.natAbs := by
  have h : ∀ s ∈ latticeGens, ∀ n : ℤ, wordLength latticeGens (s ^ n) ≤ n.natAbs := fun s hs n => by
    rcases Int.natAbs_eq n with h | h
    · refine (AnosovSanity.wordLength_le _ (.replicate n.natAbs s) (fun x hx => ?_) ?_).trans_eq
        List.length_replicate
      · exact List.eq_of_mem_replicate hx ▸ Or.inl hs
      · rw [List.prod_replicate, ← zpow_natCast, ← h]
    · refine (AnosovSanity.wordLength_le _ (.replicate n.natAbs s⁻¹) (fun x hx => ?_) ?_).trans_eq
        List.length_replicate
      · exact List.eq_of_mem_replicate hx ▸ Or.inr (by rwa [inv_inv])
      · rw [List.prod_replicate, ← zpow_natCast, inv_zpow', ← h]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← eq_zpow_mul_zpow g]
    exact (AnosovSanity.wordLength_mul_le closure_latticeGens _ _).trans
      (add_le_add (h _ (by simp) _) (h _ (by simp) _))
  · obtain ⟨l, hl, hmem, rfl⟩ := AnosovSanity.exists_word closure_latticeGens g
    refine le_of_le_of_eq ?_ hl
    clear hl
    induction l with
    | nil => simp
    | cons x l ih =>
      have h1 := ih fun y hy => hmem y (List.mem_cons_of_mem _ hy)
      have h2 : x.toAdd.1.natAbs + x.toAdd.2.natAbs = 1 := by
        rcases hmem x List.mem_cons_self with (rfl | rfl) | h | h
        · simp
        · simp
        · rw [inv_eq_iff_eq_inv.1 h]; rfl
        · rw [inv_eq_iff_eq_inv.1 h]; rfl
      rw [List.prod_cons, toAdd_mul, List.length_cons, Prod.fst_add, Prod.snd_add]
      omega

/-- The ray of lattice points that goes to the right, or to the left. -/
def latticeRay (b : Bool) : GeodesicRay latticeGens :=
  ⟨fun n => .ofAdd (if b then (n : ℤ) else -n, 0), fun i j => by
    rw [wordLength_lattice, ← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd]
    cases b <;> simp⟩

/-- The two rays have different ends. -/
theorem latticeRay_ne : (Quot.mk _ (latticeRay true) : GromovBoundary latticeGens) ≠
    Quot.mk _ (latticeRay false) := by
  let f : GromovBoundary latticeGens → Prop := Quot.lift
    (fun r => ∃ B, ∀ n, (r.1 n).toAdd.1 ≤ B) fun r r' ⟨C, hC⟩ => by
      have h : ∀ n, (-(r.1 n).toAdd.1 + (r'.1 n).toAdd.1).natAbs ≤ C := fun n =>
        (Nat.le_add_right _ _).trans ((wordLength_lattice _).symm.trans_le (hC n))
      refine propext ⟨fun ⟨B, hB⟩ => ⟨B + C, fun n => ?_⟩, fun ⟨B, hB⟩ => ⟨B + C, fun n => ?_⟩⟩
      · have := h n; have := hB n; omega
      · have := h n; have := hB n; omega
  intro h
  have h1 : f (Quot.mk _ (latticeRay false)) := ⟨0, fun n => by simp [latticeRay]⟩
  obtain ⟨B, hB⟩ : f (Quot.mk _ (latticeRay true)) := h ▸ h1
  have h2 : ((B.natAbs + 1 : ℕ) : ℤ) ≤ B := hB _
  omega

/-- The lattice in the plane has no flow space: it moves every orbit into itself, so that infinitely
many of its points would move a point by a bounded distance. -/
theorem isEmpty_lattice : IsEmpty (FlowSpace latticeGens) := by
  refine ⟨fun Φ => ?_⟩
  obtain ⟨u, -⟩ := Φ.isQuotientMap_ends.surjective ⟨(_, _), latticeRay_ne⟩
  have h1 : ∀ g : Multiplicative (ℤ × ℤ), ∃ t, Φ.flow t u = g • u := fun g =>
    (Φ.ends_eq_ends_iff _ _).1 (Subtype.ext (by
      rw [Φ.ends_smul]
      exact Prod.ext (smul_eq_self g _).symm (smul_eq_self g _).symm))
  choose s hs using h1
  let f : ℤ × ℤ →+ ℝ := .mk' (fun x => s (.ofAdd x)) fun x y => by
    rw [← sub_eq_zero]
    refine eq_zero_of_flow_eq Φ (u := u) ?_
    rw [sub_eq_neg_add, Φ.flow.map_add, hs, ofAdd_add, mul_smul, ← hs (.ofAdd y), ← Φ.flow_smul,
      ← hs (.ofAdd x), ← Φ.flow.map_add, ← Φ.flow.map_add]
    convert Φ.flow.map_zero_apply u using 2
    ring
  obtain ⟨L, C, hL⟩ := Φ.exists_dist_smul_le u
  obtain ⟨L', C', hL'⟩ := Φ.isQuasiIsometricEmbedding_flow u
  have h2 : ∀ m n : ℤ, |(m : ℝ)| + |(n : ℝ)| ≤
      |L| * (L' * |m * f (1, 0) + n * f (0, 1)| + C') + C := fun m n => by
    have h3 := (hL (.ofAdd (m, n))).2
    have h4 := hL'.dist_le 0 (f (m, n))
    have h5 : f (m, n) = m * f (1, 0) + n * f (0, 1) := by
      rw [← zsmul_eq_mul, ← zsmul_eq_mul, ← map_zsmul, ← map_zsmul, ← map_add]
      congr 1
      simp
    change dist (Φ.flow 0 u) (Φ.flow (s (.ofAdd (m, n))) u) ≤ _ at h4
    rw [hs, Φ.flow.map_zero_apply, dist_comm 0, dist_zero_right, h5, Real.norm_eq_abs] at h4
    rw [wordLength_lattice] at h3
    push_cast [Nat.cast_natAbs] at h3
    refine h3.trans (add_le_add_left ?_ C)
    exact mul_le_mul (le_abs_self L) h4 dist_nonneg (abs_nonneg L)
  have h0 := one_pos.trans_le hL'.one_le
  -- so many multiples of the first generator are undone by multiples of the second
  obtain ⟨B, hB⟩ := exists_nat_gt (|L| * (L' * |f (0, 1)| + C') + C)
  by_cases hb : f (0, 1) = 0
  · have h3 := h2 0 B
    rw [hb] at h3 hB
    simp at h3 hB
    linarith
  · have h3 := h2 B (-⌊B * f (1, 0) / f (0, 1)⌋)
    rw [Int.cast_natCast, Nat.abs_cast] at h3
    have h4 : |(B : ℝ) * f (1, 0) + ((-⌊B * f (1, 0) / f (0, 1)⌋ : ℤ) : ℝ) * f (0, 1)| ≤
        |f (0, 1)| := by
      have h5 : (B : ℝ) * f (1, 0) + ((-⌊B * f (1, 0) / f (0, 1)⌋ : ℤ) : ℝ) * f (0, 1) =
          Int.fract (B * f (1, 0) / f (0, 1)) * f (0, 1) := by
        rw [Int.fract, sub_mul, div_mul_cancel₀ _ hb]
        push_cast
        ring
      rw [h5, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
    have h6 := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left h4 h0.le) C')
      (abs_nonneg L)
    linarith [abs_nonneg ((-⌊B * f (1, 0) / f (0, 1)⌋ : ℤ) : ℝ)]

end FurtherNotions.FlowSpaceSanity
