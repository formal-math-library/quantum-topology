/-
The turning of the arcs of a drawing about the origin, read off the meetings with a half-line.
-/
import Canon.Lemmas.Checks.AnnularDiagrams.Turns
import Canon.Lemmas.Diagram.Raw.Drawing.InnerFace

/-!
# The turning of arcs about the origin

Let a half-line from the origin meet the arcs of a drawing away from the crossings, transversally.
The change of a logarithm along an arc is read off the sides from which the half-line reaches the
arc.  Round a closed chain of arcs the ends of the arcs cancel, and the signs of the meetings are
left.

## Main definitions and results

* `Checks.AnnularDiagrams.IsRay`: the record of the meetings of a half-line with a drawing.
* `Checks.AnnularDiagrams.IsRay.log_sub_log_arc`: the change of a logarithm along an arc.
* `Checks.AnnularDiagrams.chainCurve`: the closed curve along a chain of arcs.
* `Checks.AnnularDiagrams.IsRay.boundsDisc_chainCurve_iff`: when it bounds a disc.
-/

open Set Filter Topology Diagram ComplexCurve

noncomputable section

namespace Checks.AnnularDiagrams

variable {P : RawPD} {o : P.Orientation} {k L n : ℕ} {W : P.ComplexDrawing o k} {u : ℂ}
  {r : Fin n → ℝ} {side : Fin n → P.Dart ⊕ (Fin L × Bool)}

/-- The half-line of the direction `u` meets the arcs of the drawing away from the crossings and
transversally, at the distances `r m`, where it comes from the side `side m`: the point is inside
the arc that leaves its crossing at the dart, on the right of this arc. -/
structure IsRay (W : P.ComplexDrawing o k) (u : ℂ) (r : Fin n → ℝ)
    (side : Fin n → P.Dart ⊕ (Fin L × Bool)) : Prop where
  /-- The direction has length one. -/
  norm_eq : ‖u‖ = 1
  /-- The distances are positive. -/
  pos : ∀ m, 0 < r m
  /-- The distances are different. -/
  injective : Function.Injective r
  /-- The half-line passes from the right of the arc to its left. -/
  meeting : ∀ m d, side m = .inl d → ∃ θ ∈ Ioo 0 (W.len d), W.arcPoint d θ = r m * u ∧
    0 < cross (o.sgn d * W.velocity (W.comp d) (W.par d + o.sgn d * θ)) u
  /-- Every point of an arc on the half-line is a meeting. -/
  exhaust : ∀ d, ∀ θ ∈ Icc 0 (W.len d), ∀ ρ : ℝ, 0 < ρ → W.arcPoint d θ = ρ * u →
    θ ∈ Ioo 0 (W.len d) ∧ ∃ m, r m = ρ ∧ (side m = .inl d ∨ side m = .inl (P.edge d))

/-- The velocity along the arc of a dart. -/
theorem hasDerivAt_arcPoint (d : P.Dart) (θ : ℝ) : HasDerivAt (W.arcPoint d)
    (o.sgn d * W.velocity (W.comp d) (W.par d + o.sgn d * θ)) θ := by
  have h1 : HasDerivAt (fun τ : ℝ => W.par d + o.sgn d * τ) (o.sgn d) θ := by
    simpa using ((hasDerivAt_id θ).const_mul (o.sgn d)).const_add (W.par d)
  have h2 := (W.hasDerivAt (W.comp d) (W.par d + o.sgn d * θ)).scomp θ h1
  rw [Complex.real_smul] at h2
  exact h2

/-- A point is on the half-line of the direction `u` exactly when its quotient by `u` is a positive
number. -/
theorem exists_eq_mul_of_div_pos (hu : ‖u‖ = 1) {z : ℂ} (hre : 0 < (z / u).re)
    (him : (z / u).im = 0) : ∃ ρ : ℝ, 0 < ρ ∧ z = ρ * u := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  refine ⟨(z / u).re, hre, ?_⟩
  rw [← div_mul_cancel₀ z hu0]
  congr 1
  exact Complex.ext (by simp [div_mul_cancel₀ z hu0]) (by simp [div_mul_cancel₀ z hu0, him])

/-- The imaginary part of a quotient by a number of length one. -/
theorem im_div_eq (hu : ‖u‖ = 1) (v : ℂ) : (v / u).im = -cross v u := by
  rw [Complex.div_im, Complex.normSq_eq_norm_sq, hu, cross]
  ring

open Classical in
/-- The sign of the `m`-th meeting with respect to the arc that leaves its crossing at `d`. -/
def arcSign (side : Fin n → P.Dart ⊕ (Fin L × Bool)) (d : P.Dart) (m : Fin n) : ℤ :=
  (if side m = .inl (P.edge d) then 1 else 0) - if side m = .inl d then 1 else 0

namespace IsRay

variable (h : IsRay W u r side)
include h

/-- The direction is not zero. -/
theorem ne_zero : u ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_eq]; exact one_ne_zero)

/-- The meetings on the arc of a dart, with the time at which the arc is there and its direction. -/
theorem exists_time (d : P.Dart) {m : Fin n} (hm : side m = .inl d ∨ side m = .inl (P.edge d)) :
    ∃ θ ∈ Ioo 0 (W.len d), W.arcPoint d θ = r m * u ∧
      (arcSign side d m = 1 ∨ arcSign side d m = -1) ∧
      ∃ v, HasDerivAt (fun θ => W.arcPoint d θ / u) v θ ∧ 0 < arcSign side d m * v.im := by
  have hne := P.edge_ne d
  rcases hm with hm | hm
  · obtain ⟨θ, hθ, hp, hv⟩ := h.meeting m d hm
    have hs : arcSign side d m = -1 := by
      simp [arcSign, hm, hne.symm]
    refine ⟨θ, hθ, hp, .inr hs, _, (hasDerivAt_arcPoint d θ).div_const u, ?_⟩
    rw [hs, im_div_eq h.norm_eq]
    push_cast
    linarith
  · obtain ⟨θ, hθ, hp, hv⟩ := h.meeting m _ hm
    have hs : arcSign side d m = 1 := by
      simp [arcSign, hm, hne]
    rw [W.len_edge] at hθ
    have hθ' : W.len d - θ ∈ Ioo 0 (W.len d) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hfun : W.arcPoint d = fun t => W.arcPoint (P.edge d) (W.len d - t) :=
      funext fun t => (W.arcPoint_edge d t).symm
    refine ⟨W.len d - θ, hθ', ?_, .inl hs, _, (hasDerivAt_arcPoint d _).div_const u, ?_⟩
    · rw [hfun]
      simp only [sub_sub_cancel]
      exact hp
    · have h1 := hasDerivAt_arcPoint (W := W) d (W.len d - θ)
      have h2 : HasDerivAt (fun t => W.arcPoint (P.edge d) (W.len d - t))
          (-(o.sgn (P.edge d) * W.velocity (W.comp (P.edge d))
            (W.par (P.edge d) + o.sgn (P.edge d) * θ))) (W.len d - θ) := by
        have h3 := hasDerivAt_arcPoint (W := W) (P.edge d) θ
        have h4 : HasDerivAt (fun t : ℝ => W.len d - t) (-1) (W.len d - θ) := by
          simpa using (hasDerivAt_id (W.len d - θ)).const_sub (W.len d)
        have h5 := HasDerivAt.scomp (W.len d - θ) (h := fun t : ℝ => W.len d - t)
          (by rw [sub_sub_cancel]; exact h3) h4
        rw [neg_one_smul] at h5
        exact h5
      rw [← hfun] at h2
      rw [h1.unique h2, hs, im_div_eq h.norm_eq, cross_neg_left]
      push_cast
      linarith

/-- **The change of a logarithm along an arc** is that of the principal logarithm of the opposites
of its ends, seen from the direction `u`, and `2πi` for every meeting, with its sign. -/
theorem log_sub_log_arc (d : P.Dart) {M : ℝ → ℂ} (hM : Continuous M)
    (hexp : ∀ θ, Complex.exp (M θ) = W.arcPoint d θ) :
    M (W.len d) - M 0 = Complex.log (-(W.point (P.edge d) / u)) - Complex.log (-(W.point d / u)) +
      (∑ m, arcSign side d m : ℤ) * (2 * Real.pi * Complex.I) := by
  classical
  choose! τ hτ hp hs v hv hpos using fun m => h.exists_time d (m := m)
  set S : Finset (Fin n) :=
    Finset.univ.filter fun m => side m = .inl d ∨ side m = .inl (P.edge d) with hS
  have hmem : ∀ m ∈ S, side m = .inl d ∨ side m = .inl (P.edge d) := fun m hm =>
    (Finset.mem_filter.1 hm).2
  have hray : ∀ m ∈ S, W.arcPoint d (τ m) / u = r m := fun m hm => by
    rw [hp m (hmem m hm), mul_div_cancel_right₀ _ h.ne_zero]
  have key := log_sub_log_eq_sum (γ := fun θ => W.arcPoint d θ / u)
    (L := fun θ => M θ - Complex.log u) (hM.sub continuous_const) (fun θ => by
      rw [Complex.exp_sub, hexp, Complex.exp_log h.ne_zero]) (W.len_pos d).le S (τ := τ)
    (ε := arcSign side d) (fun m hm m' hm' e => by
      have h1 := hray m hm
      rw [e, hray m' hm'] at h1
      exact h.injective (by exact_mod_cast h1.symm)) (fun m hm => hτ m (hmem m hm))
    (fun t ht hre him => by
      obtain ⟨ρ, hρ, he⟩ := exists_eq_mul_of_div_pos h.norm_eq hre him
      obtain ⟨-, m, hm, hside⟩ := h.exhaust d t ht ρ hρ he
      have hmS : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hside⟩
      refine ⟨m, hmS, ?_⟩
      have h1 : W.arcPoint d t = W.arcPoint d (τ m) := by rw [he, hp m hside, hm]
      rcases RawPD.ComplexDrawing.eq_or_eq_edge (hτ m hside) ht h1 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2.symm
      · exact absurd h2.symm (P.edge_ne d))
    fun m hm => by
      rw [hray m hm]
      exact ⟨by simpa using h.pos m, by simp, hs m (hmem m hm), v m, hv m (hmem m hm),
        hpos m (hmem m hm)⟩
  simp only [W.arcPoint_len, W.arcPoint_zero, sub_sub_sub_cancel_right] at key
  rw [key, Finset.sum_subset (Finset.subset_univ S) fun m _ hm => ?_]
  have h1 : ¬ (side m = .inl d ∨ side m = .inl (P.edge d)) := fun h' =>
    hm (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
  push Not at h1
  simp [arcSign, h1.1, h1.2]

end IsRay

/-- Curves that fit together at the integers make a continuous curve. -/
theorem continuous_floor_fract {E : Type*} [TopologicalSpace E] {g : ℤ → ℝ → E}
    (hg : ∀ n, Continuous (g n)) (h : ∀ n, g n 1 = g (n + 1) 0) :
    Continuous fun t : ℝ => g ⌊t⌋ (Int.fract t) := by
  refine continuous_iff_continuousAt.2 fun t => continuousAt_iff_continuous_left_right.2 ?_
  have hpiece : ∀ (n : ℤ) (s : ℝ), s ∈ Ico (n : ℝ) (n + 1) →
      g ⌊s⌋ (Int.fract s) = g n (s - n) := fun n s hs => by
    have h1 : ⌊s⌋ = n := Int.floor_eq_iff.2 hs
    rw [Int.fract, h1]
  have hc : ∀ n : ℤ, Continuous fun s : ℝ => g n (s - n) := fun n =>
    (hg n).comp (continuous_id.sub continuous_const)
  have ht : t ∈ Ico (⌊t⌋ : ℝ) (⌊t⌋ + 1) := ⟨Int.floor_le t, Int.lt_floor_add_one t⟩
  constructor
  · rcases ht.1.eq_or_lt with he | hlt
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, ⌊t⌋ = n + 1 := ⟨⌊t⌋ - 1, by ring⟩
      rw [hn] at he
      push_cast at he
      have hend : g ⌊t⌋ (Int.fract t) = g n (t - n) := by
        rw [hpiece ⌊t⌋ t ht, hn, ← he, show (n : ℝ) + 1 - n = 1 by ring, h n]
        push_cast
        rw [sub_self]
      refine (hc n).continuousWithinAt.congr_of_eventuallyEq ?_ hend
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (n : ℝ) < t by linarith))] with s hs hs'
      rcases (show s ≤ t from hs).eq_or_lt with rfl | hs
      exacts [hend, hpiece n s ⟨hs'.le, by linarith⟩]
    · refine (hc ⌊t⌋).continuousWithinAt.congr_of_eventuallyEq ?_ (hpiece _ t ht)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt)] with s hs hs'
      exact hpiece _ s ⟨hs'.le, (show s ≤ t from hs).trans_lt ht.2⟩
  · refine (hc ⌊t⌋).continuousWithinAt.congr_of_eventuallyEq ?_ (hpiece _ t ht)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with s hs hs'
    exact hpiece _ s ⟨ht.1.trans hs, hs'⟩

/-- The closed curve that runs along the arcs of the darts `d`, `τ d`, `τ (τ d)` and so on, each in
one unit of time. -/
def chainCurve (W : P.ComplexDrawing o k) (τ : Equiv.Perm P.Dart) (d : P.Dart) (t : ℝ) : ℂ :=
  W.arcPoint ((τ ^ ⌊t⌋) d) (Int.fract t * W.len ((τ ^ ⌊t⌋) d))

/-- If every arc starts where the last one ended, the curve is continuous. -/
theorem continuous_chainCurve {τ : Equiv.Perm P.Dart}
    (hτ : ∀ d, W.point (τ d) = W.point (P.edge d)) (d : P.Dart) :
    Continuous (chainCurve W τ d) :=
  continuous_floor_fract (g := fun n θ => W.arcPoint ((τ ^ n) d) (θ * W.len ((τ ^ n) d)))
    (fun n => (W.continuous_arcPoint _).comp (continuous_id.mul continuous_const)) fun n => by
      rw [one_mul, zero_mul, W.arcPoint_len, W.arcPoint_zero, ← hτ, add_comm, zpow_add, zpow_one,
        Equiv.Perm.mul_apply]

/-- The curve is closed. -/
theorem periodic_chainCurve (τ : Equiv.Perm P.Dart) (d : P.Dart) :
    Function.Periodic (chainCurve W τ d) (Function.minimalPeriod τ d) := fun t => by
  set N := Function.minimalPeriod τ d
  have h1 : ⌊t + (N : ℝ)⌋ = ⌊t⌋ + (N : ℤ) := by exact_mod_cast Int.floor_add_natCast t N
  have h2 : Int.fract (t + (N : ℝ)) = Int.fract t := Int.fract_add_natCast t N
  have h3 : (τ ^ (⌊t⌋ + (N : ℤ))) d = (τ ^ ⌊t⌋) d := by
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow,
      Function.iterate_minimalPeriod]
  unfold chainCurve
  rw [h1, h2, h3]

/-- Among the members of a cycle, listed once, every element of the cycle occurs once. -/
theorem sum_range_minimalPeriod {α : Type*} [Finite α] [DecidableEq α] (τ : Equiv.Perm α)
    [DecidableRel τ.SameCycle] (x y : α) :
    ∑ j ∈ Finset.range (Function.minimalPeriod τ x), (if (τ ^ j) x = y then (1 : ℤ) else 0) =
      if τ.SameCycle x y then 1 else 0 := by
  split_ifs with hxy
  · obtain ⟨i, -, hi⟩ := hxy.exists_pow_eq'
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts x)
    have hmod : (τ ^ (i % Function.minimalPeriod τ x)) x = y := by
      rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]
    rw [Finset.sum_eq_single (i % Function.minimalPeriod τ x)]
    · exact if_pos hmod
    · intro j hj hne
      refine if_neg fun h => hne (Function.iterate_injOn_Iio_minimalPeriod (f := τ) (x := x)
        (Finset.mem_range.1 hj) (Nat.mod_lt _ hpos) ?_)
      simp only [← Equiv.Perm.coe_pow]
      exact h.trans hmod.symm
    · exact fun h => absurd (Finset.mem_range.2 (Nat.mod_lt _ hpos)) h
  · exact Finset.sum_eq_zero fun j _ => if_neg fun h => hxy ⟨j, by exact_mod_cast h⟩

/-- **When the closed curve along a chain of arcs bounds a disc.**  The chain consists of the cycle
of the dart `d` under `τ`; a meeting counts `1` if the chain runs along the dart of its side, and
`-1` if it runs along the same arc the other way. -/
theorem IsRay.boundsDisc_chainCurve_iff (h : IsRay W u r side) (h0 : (0 : ℂ) ∉ W.support)
    {τ : Equiv.Perm P.Dart} (hτ : ∀ d, W.point (τ d) = W.point (P.edge d)) (d : P.Dart)
    {sgn : P.Dart ⊕ (Fin L × Bool) → ℤ}
    (hsgn : ∀ e, sgn (.inl e) = open Classical in (if τ.SameCycle d e then 1 else 0) -
      if τ.SameCycle d (P.edge e) then 1 else 0) (hsgn0 : ∀ p, sgn (.inr p) = 0) :
    BoundsDisc (chainCurve W τ d) (Function.minimalPeriod τ d) ↔ ∑ m, sgn (side m) = 0 := by
  classical
  set N := Function.minimalPeriod τ d with hN
  have hNpos : 0 < N :=
    Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts d)
  have hne : ∀ i t, W.curve i t ≠ 0 := fun i t ht => h0 ⟨i, t, ht⟩
  have hτN : (τ ^ N) d = d := by
    rw [Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  obtain ⟨M, hM, hMexp⟩ := exists_log (continuous_chainCurve (W := W) hτ d) fun t => hne _ _
  rw [boundsDisc_iff (by exact_mod_cast hNpos) (periodic_chainCurve τ d) hM hMexp]
  -- the change along one arc
  have hstep : ∀ j : ℕ, M (j + 1) - M j =
      Complex.log (-(W.point ((τ ^ (j + 1)) d) / u)) - Complex.log (-(W.point ((τ ^ j) d) / u)) +
        (∑ m, arcSign side ((τ ^ j) d) m : ℤ) * (2 * Real.pi * Complex.I) := by
    intro j
    set e := (τ ^ j) d with he
    have hnext : (τ ^ (j + 1)) d = τ e := by rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨M', hM', hMexp'⟩ := exists_log (W.continuous_arcPoint e) fun t => hne _ _
    have hcurve : ∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 →
        chainCurve W τ d (j + θ) = W.arcPoint e (θ * W.len e) := by
      intro θ hθ
      rcases hθ.2.eq_or_lt with rfl | hlt
      · have h1 : ⌊(j : ℝ) + 1⌋ = ((j + 1 : ℕ) : ℤ) := by
          rw [Int.floor_add_one, Int.floor_natCast]
          push_cast
          ring
        have h2 : Int.fract ((j : ℝ) + 1) = 0 := by
          rw [Int.fract_add_one, Int.fract_natCast]
        unfold chainCurve
        rw [h1, h2, zpow_natCast, hnext, zero_mul, one_mul, W.arcPoint_zero, W.arcPoint_len, hτ]
      · have h1 : ⌊(j : ℝ) + θ⌋ = (j : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith [hθ.1]
        have h2 : Int.fract ((j : ℝ) + θ) = θ := by
          rw [Int.fract, h1]
          push_cast
          ring
        unfold chainCurve
        rw [h1, h2, zpow_natCast]
    have hdiff := sub_eq_sub_of_exp_eq (A := Icc (0 : ℝ) 1) (L := fun θ => M (j + θ.1))
      (M := fun θ => M' (θ.1 * W.len e)) (by fun_prop) (by fun_prop)
      (fun θ => by rw [hMexp, hMexp', hcurve θ.1 θ.2])
      ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
    simp only [one_mul, zero_mul, add_zero] at hdiff
    have harc := h.log_sub_log_arc e hM' hMexp'
    rw [hnext, hτ]
    linear_combination hdiff + harc
  -- the sum over the chain
  have hsum : ∀ n : ℕ, M n - M 0 =
      Complex.log (-(W.point ((τ ^ n) d) / u)) - Complex.log (-(W.point d / u)) +
        (∑ j ∈ Finset.range n, ∑ m, arcSign side ((τ ^ j) d) m : ℤ) *
          (2 * Real.pi * Complex.I) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      have := hstep n
      push_cast at this
      linear_combination ih + this
  have hT : ∑ j ∈ Finset.range N, ∑ m, arcSign side ((τ ^ j) d) m = -∑ m, sgn (side m) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases hm : side m with e | p
    · have h1 : ∀ j, arcSign side ((τ ^ j) d) m =
          (if (τ ^ j) d = P.edge e then 1 else 0) - if (τ ^ j) d = e then 1 else 0 := fun j => by
        have h2 : e = P.edge ((τ ^ j) d) ↔ (τ ^ j) d = P.edge e :=
          ⟨fun h => by rw [h, P.edge_edge], fun h => by rw [h, P.edge_edge]⟩
        simp only [arcSign, hm, Sum.inl.injEq, h2, eq_comm (a := e)]
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib,
        sum_range_minimalPeriod, sum_range_minimalPeriod, hsgn]
      ring
    · rw [hsgn0, neg_zero]
      exact Finset.sum_eq_zero fun j _ => by simp [arcSign, hm]
  have hfinal := hsum N
  rw [hτN, sub_self, zero_add, hT] at hfinal
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← sub_eq_zero, hfinal, mul_eq_zero, or_iff_left hpi, Int.cast_eq_zero, neg_eq_zero]

/-- **When a closed curve of a drawing without crossings bounds a disc.**  A meeting with the curve
counts `1` if the half-line comes from its left and `-1` if it comes from its right. -/
theorem boundsDisc_curve_iff (hu : ‖u‖ = 1) (hr : ∀ m, 0 < r m) (hinj : Function.Injective r)
    (h0 : (0 : ℂ) ∉ W.support) {i : Fin k} (hi : ∀ t, W.IsSimple i t) {sgn : Fin n → ℤ}
    (hmeet : ∀ m, sgn m ≠ 0 → (sgn m = 1 ∨ sgn m = -1) ∧ ∃ t, W.curve i t = r m * u ∧
      sgn m * cross (W.velocity i t) u < 0)
    (hexh : ∀ t, ∀ ρ : ℝ, 0 < ρ → W.curve i t = ρ * u → ∃ m, r m = ρ ∧ sgn m ≠ 0) :
    BoundsDisc (W.curve i) (2 * Real.pi) ↔ ∑ m, sgn m = 0 := by
  classical
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hne : ∀ t, W.curve i t ≠ 0 := fun t ht => h0 ⟨i, t, ht⟩
  obtain ⟨M, hM, hMexp⟩ := exists_log (W.continuous_curve i) hne
  rw [boundsDisc_iff Real.two_pi_pos (W.periodic i) hM hMexp]
  have hoff : ∀ t, (0 < (W.curve i t / u).re ∧ (W.curve i t / u).im = 0) →
      ∃ m, sgn m ≠ 0 ∧ W.curve i t = r m * u := by
    rintro t ⟨h1, h2⟩
    obtain ⟨ρ, hρ, he⟩ := exists_eq_mul_of_div_pos hu h1 h2
    obtain ⟨m, rfl, hm⟩ := hexh t ρ hρ he
    exact ⟨m, hm, he⟩
  -- a point of the curve off the half-line
  obtain ⟨a, ha⟩ : ∃ a, ¬ (0 < (W.curve i a / u).re ∧ (W.curve i a / u).im = 0) := by
    by_contra hall
    push Not at hall
    obtain ⟨m, hm, -⟩ := hoff 0 (hall 0)
    obtain ⟨-, t, -, hcr⟩ := hmeet m hm
    have h1 : HasDerivAt (fun s => (W.curve i s / u).im) (W.velocity i t / u).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((W.hasDerivAt i t).div_const u)
    have h2 : (fun s => (W.curve i s / u).im) = fun _ => 0 := funext fun s => (hall s).2
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const t (0 : ℝ))
    rw [im_div_eq hu, neg_eq_zero] at h3
    rw [h3, mul_zero] at hcr
    exact lt_irrefl _ hcr
  have hτ : ∀ m, sgn m ≠ 0 → ∃ t ∈ Ioo a (a + 2 * Real.pi), W.curve i t = r m * u ∧
      sgn m * cross (W.velocity i t) u < 0 := by
    intro m hm
    obtain ⟨-, t, ht, hv⟩ := hmeet m hm
    obtain ⟨z, hz, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t a
    have h1 : W.curve i (t + z • (2 * Real.pi)) = r m * u := by
      rw [← ht]
      exact (W.periodic i).zsmul z t
    have h2 : W.velocity i (t + z • (2 * Real.pi)) = W.velocity i t :=
      (W.periodic_velocity i).zsmul z t
    refine ⟨_, ⟨hz.1.lt_of_ne fun h => ha ?_, hz.2⟩, h1, by rwa [h2]⟩
    rw [h, h1, mul_div_cancel_right₀ _ hu0]
    exact ⟨by simpa using hr m, by simp⟩
  choose! τ hmem hp hv using hτ
  set S : Finset (Fin n) := Finset.univ.filter fun m => sgn m ≠ 0 with hS
  have hSm : ∀ m ∈ S, sgn m ≠ 0 := fun m hm => (Finset.mem_filter.1 hm).2
  have hray : ∀ m ∈ S, W.curve i (τ m) / u = r m := fun m hm => by
    rw [hp m (hSm m hm), mul_div_cancel_right₀ _ hu0]
  have hend : W.curve i (a + 2 * Real.pi) = W.curve i a := W.periodic i a
  have key := log_sub_log_eq_sum (γ := fun t => W.curve i t / u) (L := fun t => M t - Complex.log u)
    (hM.sub continuous_const) (fun t => by rw [Complex.exp_sub, hMexp, Complex.exp_log hu0])
    (show a ≤ a + 2 * Real.pi by linarith [Real.two_pi_pos]) S (τ := τ) (ε := sgn)
    (fun m hm m' hm' e => by
      have h1 := hray m hm
      rw [e, hray m' hm'] at h1
      exact hinj (by exact_mod_cast h1.symm)) (fun m hm => hmem m (hSm m hm))
    (fun t ht hre him => by
      obtain ⟨m, hm, he⟩ := hoff t ⟨hre, him⟩
      refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, ?_⟩
      obtain ⟨-, z, hz⟩ := hi t i (τ m) ((hp m hm).trans he.symm)
      have hta : a ≠ t := fun h => ha (h ▸ ⟨hre, him⟩)
      have htb : t ≠ a + 2 * Real.pi := fun h => ha (by rw [← hend, ← h]; exact ⟨hre, him⟩)
      have h1 := lt_of_le_of_ne ht.1 hta
      have h2 := lt_of_le_of_ne ht.2 htb
      have h3 := hmem m hm
      have hz1 : |(z : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> by_contra hc <;> nlinarith [Real.two_pi_pos, h3.1, h3.2]
      have hz0 : z = 0 := by
        rw [← Int.cast_abs] at hz1
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast hz1)
      rw [hz0, Int.cast_zero, zero_mul] at hz
      linarith)
    fun m hm => by
      rw [hray m hm]
      refine ⟨by simpa using hr m, by simp, (hmeet m (hSm m hm)).1, _,
        (W.hasDerivAt i (τ m)).div_const u, ?_⟩
      rw [im_div_eq hu]
      linarith [hv m (hSm m hm)]
  have hsum : ∑ m ∈ S, sgn m = ∑ m, sgn m := Finset.sum_filter_ne_zero _
  have hconst := sub_eq_sub_of_exp_eq (L := fun t => M (t + 2 * Real.pi)) (M := M)
    (hM.comp (by fun_prop)) hM (fun t => by rw [hMexp, hMexp]; exact W.periodic i t) a 0
  rw [hend, sub_self, zero_add, hsum] at key
  simp only [zero_add] at hconst
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← sub_eq_zero, ← hconst, show M (a + 2 * Real.pi) - M a =
    (∑ m, sgn m : ℤ) * (2 * Real.pi * Complex.I) by linear_combination key, mul_eq_zero,
    or_iff_left hpi, Int.cast_eq_zero]

end Checks.AnnularDiagrams
