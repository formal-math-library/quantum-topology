/-
Tests of `Knot.Link.IsCriticalPointMovement`: raising the maximum of the round unknot is a
movement of that maximum, and so is the constant isotopy; a movement gives an isotopic knot,
changes the knot only inside the neighbourhood, moves no other critical point and creates none,
so that no movement takes the round unknot to the hump; the neighbourhood is small: a point that
moves is joined to the critical point by an arc of the knot with no other critical point, so
that on the hump nothing beyond the two minima next to a maximum moves with it; lifting the whole
knot, even for a moment, is not a movement, nor is raising the maximum a movement of the minimum;
a point that is not critical, or not isolated among the critical points, has no movement; the
condition that the moving part of the knot stays in the neighbourhood costs nothing, because a
neighbourhood outside of which nothing moves can be enlarged to one that the moving part does not
leave.
-/
import Canon.Knot.CriticalMovement
import Canon.Kontsevich.Integral
import Canon.Kontsevich.Normalized
import Canon.Lemmas.Knot.CriticalMovement
import Canon.Lemmas.Knot.RaiseMaximum
import Canon.Lemmas.Knot.RoundArc
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts

namespace Knot.CriticalMovementSanity

open scoped Manifold ContDiff Topology

open Kontsevich (roundUnknot hump numCritical)

variable {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {C : EuclideanSpace ℝ (Fin 3)}
  {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-! ### Examples -/

/-- A looser test for a movement: it suffices to know a compact neighbourhood `N₀` of the
critical point `C`, meeting `K` in one arc, such that at every time of `[0, 1]` the points of `K`
outside `N₀` do not move and at most one of the points that started in `N₀` is critical.  The
neighbourhood of the definition is then `N₀` together with the compact set swept out by the part
of the knot that starts in `N₀`, which meets `K` in the same arc. -/
theorem isCriticalPointMovement_of_forall_notMem
    (hC : ∃ s, K 0 s = C ∧ deriv (K.height 0) s = 0) (hF : Link.IsSmoothFamily F) (hF0 : F 0 = K)
    {N₀ : Set (EuclideanSpace ℝ (Fin 3))} (hN₀ : IsCompact N₀) (hN₀C : N₀ ∈ 𝓝 C)
    (harc : ∃ a b : ℝ, N₀ ∩ Set.range (K 0) = K 0 '' Set.Icc a b)
    (hmov : ∀ u ∈ Set.Icc (0 : ℝ) 1, (∀ s, K 0 s ∉ N₀ → F u 0 s = K 0 s) ∧
      ∀ s s', K 0 s ∈ N₀ → K 0 s' ∈ N₀ → deriv ((F u).height 0) s = 0 →
        deriv ((F u).height 0) s' = 0 → F u 0 s = F u 0 s') :
    K.IsCriticalPointMovement C F := by
  obtain ⟨N, hN, hsub, hfix, hstay, hstart⟩ :=
    Link.exists_isCompact_forall_mem_of_forall_notMem (K := K) (hF 0).continuous hN₀
      fun u hu => (hmov u hu).1
  obtain ⟨a, b, hab⟩ := harc
  have htrace : N ∩ Set.range (K 0) = N₀ ∩ Set.range (K 0) := by
    ext x
    constructor
    · rintro ⟨hx, s, rfl⟩
      have h0 := hstart 0 ⟨le_rfl, zero_le_one⟩ s
      rw [hF0] at h0
      exact ⟨h0 hx, s, rfl⟩
    · rintro ⟨hx, hr⟩
      exact ⟨hsub hx, hr⟩
  exact ⟨hC, hF, hF0, N, hN, Filter.mem_of_superset hN₀C hsub, ⟨a, b, htrace.trans hab⟩,
    fun u hu => ⟨hfix u hu, hstay u hu, fun s s' hs hs' =>
      (hmov u hu).2 s s' (hstart u hu s hs) (hstart u hu s' hs')⟩⟩

/-- Example.  Raising the maximum of the round unknot `s ↦ (cos s, 0, sin s)` is a movement of
its highest point `(0, 0, 1)`: the family `raiseMaximum` pushes the part of the circle above the
height `1 / 2` upwards, nothing moves outside the closed unit ball about the highest point, which
meets the circle in the arc of the parameters `[π / 6, 5π / 6]`, and at every time the highest
point of the knot is the only critical point on the part that moves. -/
theorem isCriticalPointMovement_raiseMaximum :
    roundUnknot.IsCriticalPointMovement (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
      raiseMaximum :=
  isCriticalPointMovement_of_forall_notMem
    ⟨Real.pi / 2, roundUnknot_apply_pi_div_two 0, by
      rw [Kontsevich.deriv_height_roundUnknot, Real.cos_pi_div_two]⟩
    isSmoothFamily_raiseMaximum raiseMaximum_zero (N₀ := Metric.closedBall _ 1)
    (isCompact_closedBall _ _) (Metric.closedBall_mem_nhds _ one_pos)
    ⟨_, _, inter_range_roundUnknot_of_sin roundCurve_mem_closedBall_top_iff⟩ fun u _ =>
      ⟨fun _ hs => raiseMaximum_apply_of_notMem u hs, fun _ _ hs hs' hc hc' =>
        raiseMaximum_apply_eq_of_deriv_height_eq_zero u hs hs' hc hc'⟩

/-- Values.  The movement `raiseMaximum` starts at the round unknot, carries the maximum from the
height `1` to the height `2`, and leaves the minimum `(0, 0, -1)` in place at every time. -/
theorem raiseMaximum_values :
    raiseMaximum 0 = roundUnknot ∧
      raiseMaximum 1 0 (Real.pi / 2) = (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u, raiseMaximum u 0 (-(Real.pi / 2)) = (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) :=
  ⟨raiseMaximum_zero, raiseMaximum_one_apply_pi_div_two 0,
    fun u => raiseMaximum_apply_neg_pi_div_two u 0⟩

/-- Example.  The constant isotopy of the round unknot is a movement of its highest point: the
closed unit ball about it meets the circle in one arc, on which the highest point is the only
critical point. -/
theorem isCriticalPointMovement_const_roundUnknot :
    roundUnknot.IsCriticalPointMovement (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
      fun _ => roundUnknot := by
  refine ⟨⟨Real.pi / 2, roundUnknot_apply_pi_div_two 0, by
      rw [Kontsevich.deriv_height_roundUnknot, Real.cos_pi_div_two]⟩,
    Link.isSmoothFamily_const roundUnknot, rfl, Metric.closedBall _ 1,
    isCompact_closedBall _ _, Metric.closedBall_mem_nhds _ one_pos,
    ⟨_, _, inter_range_roundUnknot_of_sin roundCurve_mem_closedBall_top_iff⟩, fun _ _ =>
      ⟨fun _ _ => rfl, fun _ hs => hs, fun s s' hs hs' hc hc' => ?_⟩⟩
  have h := raiseMaximum_apply_eq_of_deriv_height_eq_zero 0 (s := s) (s' := s') hs hs'
  rw [raiseMaximum_zero] at h
  exact h hc hc'

/-! ### Properties -/

/-- Property.  The knot at the end of a movement of a critical point of `K` is isotopic to `K`:
a movement is an isotopy. -/
theorem isotopicB_of_isCriticalPointMovement (h : K.IsCriticalPointMovement C F) :
    K.IsotopicB (F 1) :=
  ⟨F, h.2.1, h.2.2.1, rfl⟩

/-- Property.  A movement of the critical point `C` moves no other critical point of the knot: a
critical point of `K` that is not at its place at some time of the movement is `C`. -/
theorem eq_of_apply_ne (h : K.IsCriticalPointMovement C F) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hc : deriv (K.height 0) s = 0)
    (hne : F u 0 s ≠ K 0 s) : K 0 s = C := by
  obtain ⟨⟨s₁, hs₁C, hs₁⟩, -, hF0, N, hN, hNC, -, hmov⟩ := h
  have hsN : K 0 s ∈ N := by
    by_contra hsN
    exact hne ((hmov u hu).1 s hsN)
  have hCN : K 0 s₁ ∈ N := hs₁C ▸ mem_of_mem_nhds hNC
  have h0 := (hmov 0 ⟨le_rfl, zero_le_one⟩).2.2
  rw [hF0] at h0
  exact (h0 s s₁ hsN hCN hc hs₁).trans hs₁C

/-- Property: the neighbourhood is small.  A point of `K` that is not at its place at some time
of a movement of the critical point `C` is joined to `C` by an arc of `K` with no critical point
but `C`: if `C` is the point of parameter `s₁` and the point of parameter `s` has moved, then,
for some number `k` of turns, every critical point of a parameter between `s₁` and `s + 2πk` is
`C`. -/
theorem exists_int_forall_mem_uIcc_of_apply_ne (h : K.IsCriticalPointMovement C F) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {s₁ s : ℝ} (hs₁ : K 0 s₁ = C) (hne : F u 0 s ≠ K 0 s) :
    ∃ k : ℤ, ∀ c ∈ Set.uIcc s₁ (s + k * (2 * Real.pi)),
      deriv (K.height 0) c = 0 → K 0 c = C := by
  obtain ⟨⟨s₀, hs₀C, hs₀⟩, -, hF0, N, hN, hNC, ⟨a, b, hab⟩, hmov⟩ := h
  have hsN : K 0 s ∈ N := by
    by_contra hsN
    exact hne ((hmov u hu).1 s hsN)
  have hCN : C ∈ N := mem_of_mem_nhds hNC
  obtain ⟨t, ht, hts⟩ : K 0 s ∈ K 0 '' Set.Icc a b := hab ▸ ⟨hsN, s, rfl⟩
  obtain ⟨t₁, ht₁, hts₁⟩ : K 0 s₁ ∈ K 0 '' Set.Icc a b := hab ▸ ⟨hs₁ ▸ hCN, s₁, rfl⟩
  obtain ⟨-, m, hm⟩ := K.injective hts
  obtain ⟨-, m₁, hm₁⟩ := K.injective hts₁
  refine ⟨m - m₁, fun c hc hcrit => ?_⟩
  push_cast at hc
  have hc' : c + m₁ * (2 * Real.pi) ∈ Set.Icc a b := by
    refine Set.uIcc_subset_Icc ht₁ ht ?_
    rw [Set.mem_uIcc] at hc ⊢
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hcN : K 0 c ∈ N := by
    have hmem : K 0 (c + m₁ * (2 * Real.pi)) ∈ N ∩ Set.range (K 0) := hab ▸ ⟨_, hc', rfl⟩
    rw [(K.periodic 0).int_mul m₁ c] at hmem
    exact hmem.1
  have h0 := (hmov 0 ⟨le_rfl, zero_le_one⟩).2.2
  rw [hF0] at h0
  exact (h0 c s₀ hcN (hs₀C ▸ hCN) hcrit hs₀).trans hs₀C

/-- Property of the source: no new critical points are created.  During a movement of a critical
point of a Morse knot `K` the number of critical points of the height never exceeds that of
`K`. -/
theorem numCritical_le_of_isCriticalPointMovement (hK : K.IsMorse)
    (h : K.IsCriticalPointMovement C F) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    numCritical (F u) 0 ≤ numCritical K 0 := by
  obtain ⟨⟨s₁, hs₁C, hs₁⟩, -, -, N, hN, hNC, -, hmov⟩ := h
  obtain ⟨hfix, hstay, hone⟩ := hmov u hu
  refine Link.ncard_critical_le_of_forall_notMem hN.isClosed (hs₁C ▸ mem_of_mem_nhds hNC) hs₁ hfix
    (fun s s' hs hs' => hone s s' (hstay s hs) (hstay s' hs')) ((hK.finite_critical 0).subset ?_)
  rintro s ⟨⟨h0, h1⟩, hc⟩
  exact ⟨⟨h0, h1.le⟩, hc⟩

/-- Property.  The critical point of a movement is isolated: if `C` has a movement at all, then
the constant isotopy is a movement of `C`, with the same neighbourhood. -/
theorem isCriticalPointMovement_const (h : K.IsCriticalPointMovement C F) :
    K.IsCriticalPointMovement C fun _ => K := by
  obtain ⟨hC, -, hF0, N, hN, hNC, harc, hmov⟩ := h
  have h0 := (hmov 0 ⟨le_rfl, zero_le_one⟩).2.2
  rw [hF0] at h0
  exact ⟨hC, Link.isSmoothFamily_const K, rfl, N, hN, hNC, harc, fun _ _ =>
    ⟨fun _ _ => rfl, fun _ hs => hs, h0⟩⟩

/-- Property of the source: a movement leaves everything unchanged away from a neighbourhood of
the critical point.  The critical point `C` has a compact neighbourhood outside of which the knot
of every time of the movement is the knot `K`, as a set of points. -/
theorem exists_range_diff_eq_of_isCriticalPointMovement (h : K.IsCriticalPointMovement C F) :
    ∃ N : Set (EuclideanSpace ℝ (Fin 3)), IsCompact N ∧ N ∈ 𝓝 C ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, Set.range (F u 0) \ N = Set.range (K 0) \ N := by
  obtain ⟨-, -, -, N, hN, hNC, -, hmov⟩ := h
  refine ⟨N, hN, hNC, fun u hu => ?_⟩
  obtain ⟨hfix, hstay, -⟩ := hmov u hu
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, hx⟩
    have hs : K 0 s ∉ N := fun hs => hx (hstay s hs)
    exact ⟨⟨s, (hfix s hs).symm⟩, hx⟩
  · rintro ⟨⟨s, rfl⟩, hx⟩
    exact ⟨⟨s, hfix s hx⟩, hx⟩

/-- The condition that the moving part of the knot stays in the neighbourhood is harmless: it can
be dropped if the neighbourhood is allowed to grow.  A family `F` is a movement of the critical
point `C` of `K` exactly when it is an isotopy of `K` and `C` has a compact neighbourhood `N₀`,
meeting `K` in one arc, such that at every time of `[0, 1]` the points of `K` outside `N₀` do not
move and at most one of the points that started in `N₀` is a critical point of the height on the
knot of that time. -/
theorem isCriticalPointMovement_iff_forall_notMem :
    K.IsCriticalPointMovement C F ↔
      (∃ s, K 0 s = C ∧ deriv (K.height 0) s = 0) ∧ Link.IsSmoothFamily F ∧ F 0 = K ∧
        ∃ N₀ : Set (EuclideanSpace ℝ (Fin 3)), IsCompact N₀ ∧ N₀ ∈ 𝓝 C ∧
          (∃ a b : ℝ, N₀ ∩ Set.range (K 0) = K 0 '' Set.Icc a b) ∧
          ∀ u ∈ Set.Icc (0 : ℝ) 1, (∀ s, K 0 s ∉ N₀ → F u 0 s = K 0 s) ∧
            ∀ s s', K 0 s ∈ N₀ → K 0 s' ∈ N₀ → deriv ((F u).height 0) s = 0 →
              deriv ((F u).height 0) s' = 0 → F u 0 s = F u 0 s' := by
  constructor
  · rintro ⟨hC, hF, hF0, N, hN, hNC, harc, hmov⟩
    refine ⟨hC, hF, hF0, N, hN, hNC, harc, fun u hu => ?_⟩
    obtain ⟨hfix, hstay, hone⟩ := hmov u hu
    exact ⟨hfix, fun s s' hs hs' => hone s s' (hstay s hs) (hstay s' hs')⟩
  · rintro ⟨hC, hF, hF0, N₀, hN₀, hN₀C, harc, hmov⟩
    exact isCriticalPointMovement_of_forall_notMem hC hF hF0 hN₀ hN₀C harc hmov

/-! ### Non-examples -/

/-- Non-example.  No movement of a critical point takes the round unknot, with two critical
points, to the hump, with four: that would create two critical points. -/
theorem ne_hump_of_isCriticalPointMovement (h : roundUnknot.IsCriticalPointMovement C F) :
    F 1 ≠ hump := by
  intro hF
  have h1 := numCritical_le_of_isCriticalPointMovement Kontsevich.isMorse_roundUnknot h
    (u := 1) ⟨zero_le_one, le_rfl⟩
  rw [hF, Kontsevich.Invariance.numCritical_hump, Kontsevich.numCritical_roundUnknot] at h1
  norm_num at h1

/-- Non-example: the neighbourhood is small.  On the hump `s ↦ (cos s, 0, sin s + cos² s - 1/2)`
the height has the maxima of the parameters `π / 6` and `5π / 6` and the minima of the parameters
`π / 2` and `3π / 2`.  A family that at some time of `[0, 1]` moves the point of parameter `π` is
not a movement of the first maximum: each of the two arcs of the knot from that maximum to the
point passes through a minimum, which a small neighbourhood of the maximum does not hold. -/
theorem not_isCriticalPointMovement_hump_of_apply_pi_ne {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hne : F u 0 Real.pi ≠ hump 0 Real.pi) :
    ¬ hump.IsCriticalPointMovement (hump 0 (Real.pi / 6)) F := by
  intro h
  obtain ⟨k, hk⟩ := exists_int_forall_mem_uIcc_of_apply_ne h hu rfl hne
  have hh : deriv (hump.height 0) = fun s => Real.cos s * (1 - 2 * Real.sin s) :=
    Kontsevich.deriv_humpHeight
  have hcrit : deriv (hump.height 0) (Real.pi / 2) = 0 := by
    rw [hh]
    simp
  have hcrit' : deriv (hump.height 0) (-(Real.pi / 2)) = 0 := by
    rw [hh]
    simp
  have hpos : (0 : ℝ) < Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    positivity
  have hpi := Real.pi_pos
  rcases le_or_gt 0 k with hk0 | hk0
  · have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    have e := hk (Real.pi / 2) (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by nlinarith⟩)) hcrit
    have e0 : Real.cos (Real.pi / 2) = Real.cos (Real.pi / 6) :=
      congrFun (congrArg WithLp.ofLp e) 0
    rw [Real.cos_pi_div_two] at e0
    linarith
  · have hk0' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    have e := hk (-(Real.pi / 2)) (Set.mem_uIcc.2 (Or.inr ⟨by nlinarith, by linarith⟩)) hcrit'
    have e0 : Real.cos (-(Real.pi / 2)) = Real.cos (Real.pi / 6) :=
      congrFun (congrArg WithLp.ofLp e) 0
    rw [Real.cos_neg, Real.cos_pi_div_two] at e0
    linarith

/-- Non-example.  Raising the maximum of the round unknot is not a movement of its minimum
`(0, 0, -1)`: the maximum, another critical point, moves. -/
theorem not_isCriticalPointMovement_raiseMaximum_bottom :
    ¬ roundUnknot.IsCriticalPointMovement (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3))
      raiseMaximum := by
  intro h
  have hc : deriv (roundUnknot.height 0) (Real.pi / 2) = 0 := by
    rw [Kontsevich.deriv_height_roundUnknot, Real.cos_pi_div_two]
  have hne : raiseMaximum 1 0 (Real.pi / 2) ≠ roundUnknot 0 (Real.pi / 2) := by
    rw [raiseMaximum_one_apply_pi_div_two, roundUnknot_apply_pi_div_two]
    intro e
    have e2 : (2 : ℝ) = 1 := congrFun (congrArg WithLp.ofLp e) 2
    norm_num at e2
  have e := eq_of_apply_ne h ⟨zero_le_one, le_rfl⟩ hc hne
  rw [roundUnknot_apply_pi_div_two] at e
  have e2 : (1 : ℝ) = -1 := congrFun (congrArg WithLp.ofLp e) 2
  norm_num at e2

/-- Non-example.  A family that lifts the whole round unknot at some time of `[0, 1]`, by a
vector `c • (0, 0, 1)` with `c ≠ 0`, is not a movement of its maximum: the minimum has moved
too. -/
theorem not_isCriticalPointMovement_of_lift {u c : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ≠ 0)
    (hF : ∀ s, F u 0 s = roundUnknot 0 s + c • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) :
    ¬ roundUnknot.IsCriticalPointMovement (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) F := by
  intro h
  have hcrit : deriv (roundUnknot.height 0) (-(Real.pi / 2)) = 0 := by
    rw [Kontsevich.deriv_height_roundUnknot, Real.cos_neg, Real.cos_pi_div_two]
  have hne : F u 0 (-(Real.pi / 2)) ≠ roundUnknot 0 (-(Real.pi / 2)) := by
    rw [hF]
    intro e
    have e2 : (roundUnknot 0 (-(Real.pi / 2)) +
        c • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) 2 = (roundUnknot 0 (-(Real.pi / 2))) 2 :=
      congrFun (congrArg WithLp.ofLp e) 2
    simp at e2
    exact hc e2
  have e := eq_of_apply_ne h hu hcrit hne
  rw [roundUnknot_apply_neg_pi_div_two] at e
  have e2 : (-1 : ℝ) = 1 := congrFun (congrArg WithLp.ofLp e) 2
  norm_num at e2

/-- Non-example.  Lifting the whole round unknot, by `u • (0, 0, 1)` at the time `u`, is not a
movement of its maximum: the isotopy is not the identity away from the maximum. -/
theorem not_isCriticalPointMovement_translate :
    ¬ roundUnknot.IsCriticalPointMovement (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
      fun u => roundUnknot.translate (u • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) :=
  not_isCriticalPointMovement_of_lift (u := 1) ⟨zero_le_one, le_rfl⟩ one_ne_zero fun _ => rfl

/-- Non-example.  Lifting the whole round unknot and bringing it back, by `u (1 - u) • (0, 0, 1)`
at the time `u`, is not a movement of its maximum, although the knot at the end is the knot at
the start: the conditions bear on every time of the isotopy. -/
theorem not_isCriticalPointMovement_lift_and_return :
    ¬ roundUnknot.IsCriticalPointMovement (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
      fun u => roundUnknot.translate ((u * (1 - u)) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) :=
  not_isCriticalPointMovement_of_lift (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    (c := 1 / 2 * (1 - 1 / 2)) (by norm_num) fun _ => rfl

/-- Non-example.  The circle `(cos s, sin s, 0)` of a horizontal plane has no movement of a
critical point: all its points are critical points of the height, and every neighbourhood of one
of them contains others. -/
theorem not_isCriticalPointMovement_unknot : ¬ unknot.IsCriticalPointMovement C F := by
  rintro ⟨⟨s₁, hs₁C, -⟩, -, hF0, N, -, hNC, -, hmov⟩
  have hcrit : ∀ s, deriv (unknot.height 0) s = 0 := fun s => by
    have hh : unknot.height 0 = fun _ => 0 := rfl
    rw [hh]
    simp
  obtain ⟨s₂, hs₂N, hs₂ne⟩ := Link.exists_apply_mem_ne (K := unknot) (s₁ := s₁) (hs₁C ▸ hNC)
  have h0 := (hmov 0 ⟨le_rfl, zero_le_one⟩).2.2
  rw [hF0] at h0
  exact hs₂ne (h0 s₂ s₁ hs₂N (hs₁C ▸ mem_of_mem_nhds hNC) (hcrit _) (hcrit _))

/-- Non-example.  The point `(1, 0, 0)` of the round unknot, where the knot is vertical, is not a
critical point, so nothing is a movement of it, not even the constant isotopy. -/
theorem not_isCriticalPointMovement_of_not_critical :
    ¬ roundUnknot.IsCriticalPointMovement (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) F := by
  rintro ⟨⟨s, hs, hc⟩, -⟩
  rw [Kontsevich.deriv_height_roundUnknot] at hc
  have h0 : Real.cos s = 1 := congrFun (congrArg WithLp.ofLp hs) 0
  rw [hc] at h0
  norm_num at h0

end Knot.CriticalMovementSanity
