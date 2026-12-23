/-
The lines of a covering space over a simple loop of the base.
-/
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lines over a simple loop

Let `p : E → X` be a covering map and `c : ℝ → X` a *simple loop*: a continuous map of period
`1` which takes the same value only at parameters that differ by an integer.  A *line* over `c`
is the image of a continuous lift `K : ℝ → E` of `c`; the lines form the set
`Separation.lines p c`.  They are the pieces of the preimage of the loop:

* `IsCoveringMap.exists_lift_of_eq`: through every point over the loop there is a line;
* `IsCoveringMap.range_eq_of_lift_eq`, `IsCoveringMap.eq_of_mem_lines_of_inter_nonempty`: two
  lines which meet are equal, the two lifts differing by an integer translation of the
  parameter (`IsCoveringMap.exists_int_forall_eq_add_of_lift_eq`);
* `IsCoveringMap.eventually_mem_range_of_lift`, `IsCoveringMap.isClosed_range_of_lift`: for a
  Hausdorff base, a line is open in the preimage of the loop, and closed in `E`;
* `IsCoveringMap.finite_setOf_mem_lines_inter_nonempty`: the lines are locally finite: a
  compact subset of `E` meets finitely many of them;
* `Separation.isPathConnected_of_mem_lines`: a line is path-connected;
* `IsQuotientCoveringMap.smul_mem_lines`: for the quotient covering map of a group action, the
  group permutes the lines.
-/

open Set Topology Pointwise

namespace Separation

/-- The *lines* over a curve `c` of the base of a map `p`: the images of the continuous lifts
of `c` through `p`. -/
def lines {E X : Type*} [TopologicalSpace E] (p : E → X) (c : ℝ → X) : Set (Set E) :=
  {L | ∃ K : ℝ → E, Continuous K ∧ (∀ t, p (K t) = c t) ∧ L = range K}

variable {E X : Type*} [TopologicalSpace E] {p : E → X} {c : ℝ → X}

/-- The image of a continuous lift of a curve is a line over the curve. -/
theorem range_mem_lines {K : ℝ → E} (hK : Continuous K) (hpK : ∀ t, p (K t) = c t) :
    range K ∈ lines p c :=
  ⟨K, hK, hpK, rfl⟩

/-- A line over a curve is path-connected. -/
theorem isPathConnected_of_mem_lines {L : Set E} (hL : L ∈ lines p c) : IsPathConnected L := by
  obtain ⟨K, hK, -, rfl⟩ := hL
  exact isPathConnected_range hK

/-- The points of a line over a curve lie over the curve. -/
theorem apply_mem_range_of_mem_lines {L : Set E} (hL : L ∈ lines p c) {e : E} (he : e ∈ L) :
    p e ∈ range c := by
  obtain ⟨K, -, hpK, rfl⟩ := hL
  obtain ⟨t, rfl⟩ := he
  exact ⟨t, (hpK t).symm⟩

/-- A line over a curve is not empty. -/
theorem nonempty_of_mem_lines {L : Set E} (hL : L ∈ lines p c) : L.Nonempty := by
  obtain ⟨K, -, -, rfl⟩ := hL
  exact range_nonempty K

end Separation

open Separation

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {c : ℝ → X}

/-- Through every point of a covering space over a point `c t₀` of a curve of the base there is
a continuous lift of the curve. -/
theorem exists_lift_of_eq (hp : IsCoveringMap p) (hc : Continuous c) (t₀ : ℝ) (e₀ : E)
    (he₀ : p e₀ = c t₀) : ∃ K : ℝ → E, Continuous K ∧ (∀ t, p (K t) = c t) ∧ K t₀ = e₀ := by
  obtain ⟨K, ⟨hK0, hK⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨c, hc⟩ t₀ e₀ he₀
  exact ⟨K, K.continuous, fun t => congrFun hK t, hK0⟩

omit [TopologicalSpace X] in
/-- A map of period `1` is unchanged by an integer translation of the parameter. -/
private theorem apply_add_intCast (hper : ∀ t, c (t + 1) = c t) (t : ℝ) (k : ℤ) :
    c (t + k) = c t := by
  have h : Function.Periodic c 1 := hper
  simpa using h.int_mul k t

/-- Two lifts of a simple loop (a loop of period `1` taking the same value only at parameters
which differ by an integer) which meet differ by an integer translation of the parameter. -/
theorem exists_int_forall_eq_add_of_lift_eq (hp : IsCoveringMap p)
    (hper : ∀ t, c (t + 1) = c t) (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k)
    {K K' : ℝ → E} (hK : Continuous K) (hK' : Continuous K') (hpK : ∀ t, p (K t) = c t)
    (hpK' : ∀ t, p (K' t) = c t) {s s' : ℝ} (h : K s = K' s') :
    ∃ k : ℤ, s' = s + k ∧ ∀ t, K' (t + k) = K t := by
  obtain ⟨k, rfl⟩ := hinj s s' (by rw [← hpK, ← hpK', h])
  refine ⟨k, rfl, fun t => congrFun (hp.eq_of_comp_eq (g₁ := fun t => K' (t + k)) (g₂ := K)
    (hK'.comp (by fun_prop)) hK ?_ s h.symm) t⟩
  funext t
  simp [hpK, hpK', apply_add_intCast hper]

/-- The lines over a simple loop are equal or disjoint: two lifts of a simple loop which meet
have the same image. -/
theorem range_eq_of_lift_eq (hp : IsCoveringMap p)
    (hper : ∀ t, c (t + 1) = c t) (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k)
    {K K' : ℝ → E} (hK : Continuous K) (hK' : Continuous K') (hpK : ∀ t, p (K t) = c t)
    (hpK' : ∀ t, p (K' t) = c t) {s s' : ℝ} (h : K s = K' s') : range K = range K' := by
  obtain ⟨k, -, hk⟩ := hp.exists_int_forall_eq_add_of_lift_eq hper hinj hK hK' hpK hpK' h
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨t + k, hk t⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t - k, by rw [← hk, sub_add_cancel]⟩

/-- The image of a loop of period `1` in a Hausdorff space is closed. -/
private theorem isClosed_range [T2Space X] (hc : Continuous c) (hper : ∀ t, c (t + 1) = c t) :
    IsClosed (range c) := by
  have hP : Function.Periodic c 1 := hper
  rw [← hP.image_Icc one_pos 0]
  exact (isCompact_Icc.image hc).isClosed

/-- Near a point of the line `range K` over a simple loop in a Hausdorff space, every point of
the covering space which lies over the loop is on that line: the line is open in the preimage
of the loop. -/
theorem eventually_mem_range_of_lift [T2Space X] (hp : IsCoveringMap p)
    (hc : Continuous c) (hper : ∀ t, c (t + 1) = c t)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k) {K : ℝ → E} (hK : Continuous K)
    (hpK : ∀ t, p (K t) = c t) (t : ℝ) : ∀ᶠ e in 𝓝 (K t), p e ∈ range c → e ∈ range K := by
  -- a sheet around `K t` on which `p` is injective
  obtain ⟨φ, hφt, hφ⟩ := hp.isLocalHomeomorph (K t)
  -- the lift stays in the sheet for parameters within `δ` of `t`
  obtain ⟨δ, hδ, hδ1, hKδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ s, |s - t| ≤ δ → K s ∈ φ.source := by
    have hmem : K ⁻¹' φ.source ∈ 𝓝 t := hK.continuousAt (φ.open_source.mem_nhds hφt)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    refine ⟨min (ε / 2) (1 / 4), by positivity, by
      have := min_le_right (ε / 2) (1 / 4 : ℝ); linarith, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have := min_le_left (ε / 2) (1 / 4 : ℝ)
    linarith
  -- the rest of the loop is a closed set which misses `c t`
  have hC : IsClosed (c '' Icc (t + δ) (t + 1 - δ)) :=
    (isCompact_Icc.image hc).isClosed
  have htC : c t ∉ c '' Icc (t + δ) (t + 1 - δ) := by
    rintro ⟨s, hs, hst⟩
    obtain ⟨k, hk⟩ := hinj s t hst
    have h1 : (k : ℝ) < 0 := by linarith [hs.1]
    have h2 : (-1 : ℝ) < k := by linarith [hs.2]
    have h3 : k < 0 := by exact_mod_cast h1
    have h4 : -1 < k := by exact_mod_cast h2
    omega
  have hN : φ.source ∩ p ⁻¹' (c '' Icc (t + δ) (t + 1 - δ))ᶜ ∈ 𝓝 (K t) :=
    Filter.inter_mem (φ.open_source.mem_nhds hφt)
      ((hC.isOpen_compl.preimage hp.continuous).mem_nhds (by simpa [hpK] using htC))
  filter_upwards [hN] with e he hec
  obtain ⟨s, hs⟩ := hec
  -- bring the parameter into `[t - δ, t + 1 - δ)`
  set m : ℤ := ⌊s - t + δ⌋ with hm
  have hm1 : (m : ℝ) ≤ s - t + δ := Int.floor_le _
  have hm2 : s - t + δ < m + 1 := Int.lt_floor_add_one _
  have hs' : c (s - m) = p e := by
    have h := apply_add_intCast hper (s - m) m
    rw [sub_add_cancel] at h
    rw [← h, hs]
  have hlt : s - m < t + δ := by
    by_contra hge
    exact he.2 ⟨s - m, ⟨by linarith, by linarith⟩, hs'⟩
  refine ⟨s - m, ?_⟩
  have hsrc : K (s - m) ∈ φ.source := hKδ _ (abs_le.2 ⟨by linarith, by linarith⟩)
  have hpe : p (K (s - m)) = p e := by rw [hpK, hs']
  rw [hφ] at hpe
  exact φ.injOn hsrc he.1 hpe

/-- The line over a simple loop in a Hausdorff space is a closed subset of the covering
space. -/
theorem isClosed_range_of_lift [T2Space X] (hp : IsCoveringMap p)
    (hc : Continuous c) (hper : ∀ t, c (t + 1) = c t)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k) {K : ℝ → E} (hK : Continuous K)
    (hpK : ∀ t, p (K t) = c t) : IsClosed (range K) := by
  refine isClosed_of_closure_subset fun e he => ?_
  -- the point `e` lies over the loop, which is closed
  have hcl : IsClosed (range c) := isClosed_range hc hper
  have hpe : p e ∈ range c := by
    have h1 : p e ∈ closure (p '' range K) :=
      image_closure_subset_closure_image hp.continuous (mem_image_of_mem p he)
    have h2 : p '' range K ⊆ range c := by
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, (hpK s).symm⟩
    exact (closure_minimal h2 hcl) h1
  obtain ⟨t₀, ht₀⟩ := hpe
  -- the line through `e`
  obtain ⟨K', ⟨hK'0, hK'⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨c, hc⟩ t₀ e ht₀.symm
  have hpK' : ∀ s, p (K' s) = c s := fun s => congrFun hK' s
  have hev := hp.eventually_mem_range_of_lift hc hper hinj K'.continuous hpK' t₀
  rw [hK'0] at hev
  obtain ⟨e', he'1, ⟨s, rfl⟩⟩ := mem_closure_iff_nhds.1 he _ hev
  obtain ⟨s', hs'⟩ := he'1 ⟨s, (hpK s).symm⟩
  rw [hp.range_eq_of_lift_eq hper hinj hK K'.continuous hpK hpK' hs'.symm]
  exact ⟨t₀, hK'0⟩

/-- Every point of a covering space over a point of a curve lies on a line over the curve. -/
theorem exists_mem_lines_of_apply_mem_range (hp : IsCoveringMap p) (hc : Continuous c) {e : E}
    (he : p e ∈ range c) : ∃ L ∈ lines p c, e ∈ L := by
  obtain ⟨t₀, ht₀⟩ := he
  obtain ⟨K, hK, hpK, hK0⟩ := hp.exists_lift_of_eq hc t₀ e ht₀.symm
  exact ⟨range K, range_mem_lines hK hpK, t₀, hK0⟩

/-- Two lines over a simple loop which meet are equal. -/
theorem eq_of_mem_lines_of_inter_nonempty (hp : IsCoveringMap p)
    (hper : ∀ t, c (t + 1) = c t) (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k)
    {L L' : Set E} (hL : L ∈ lines p c) (hL' : L' ∈ lines p c) (h : (L ∩ L').Nonempty) :
    L = L' := by
  obtain ⟨K, hK, hpK, rfl⟩ := hL
  obtain ⟨K', hK', hpK', rfl⟩ := hL'
  obtain ⟨_, ⟨s, rfl⟩, ⟨s', hs'⟩⟩ := h
  exact hp.range_eq_of_lift_eq hper hinj hK hK' hpK hpK' hs'.symm

/-- The lines over a simple loop in a Hausdorff space are locally finite: only finitely many of
them meet a given compact subset of the covering space. -/
theorem finite_setOf_mem_lines_inter_nonempty [T2Space X] (hp : IsCoveringMap p)
    (hc : Continuous c) (hper : ∀ t, c (t + 1) = c t)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k) {Q : Set E} (hQ : IsCompact Q) :
    {M ∈ lines p c | (M ∩ Q).Nonempty}.Finite := by
  have hcl : IsClosed (range c) := isClosed_range hc hper
  -- every point has a neighbourhood which meets at most one line
  have hloc : ∀ e : E, ∃ U ∈ 𝓝 e, ∃ L₀ : Set E, ∀ L ∈ lines p c, (L ∩ U).Nonempty → L = L₀ := by
    intro e
    by_cases hpe : p e ∈ range c
    · obtain ⟨t₀, ht₀⟩ := hpe
      obtain ⟨K', hK', hpK', hK'0⟩ := hp.exists_lift_of_eq hc t₀ e ht₀.symm
      have hev := hp.eventually_mem_range_of_lift hc hper hinj hK' hpK' t₀
      rw [hK'0] at hev
      refine ⟨_, hev, range K', ?_⟩
      rintro L hL ⟨e', he'L, he'⟩
      obtain ⟨K, hK, hpK, rfl⟩ := id hL
      obtain ⟨s, rfl⟩ := he'L
      exact hp.eq_of_mem_lines_of_inter_nonempty hper hinj hL (range_mem_lines hK' hpK')
        ⟨K s, mem_range_self s, he' ⟨s, (hpK s).symm⟩⟩
    · refine ⟨p ⁻¹' (range c)ᶜ, (hcl.isOpen_compl.preimage hp.continuous).mem_nhds hpe, ∅, ?_⟩
      rintro L ⟨K, hK, hpK, rfl⟩ ⟨_, ⟨s, rfl⟩, hs⟩
      exact absurd ⟨s, (hpK s).symm⟩ hs
  choose U hU L₀ hL₀ using hloc
  obtain ⟨T, -, hT⟩ := hQ.elim_nhds_subcover U fun e _ => hU e
  refine (T.finite_toSet.image L₀).subset ?_
  rintro L ⟨hL, e, heL, heQ⟩
  obtain ⟨e₁, he₁, he₁U⟩ := mem_iUnion₂.1 (hT heQ)
  exact ⟨e₁, he₁, (hL₀ e₁ L hL ⟨e, heL, he₁U⟩).symm⟩

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} {c : ℝ → X}

/-- For the quotient covering map of a group action, the group permutes the lines over a curve
of the base. -/
theorem smul_mem_lines (hp : IsQuotientCoveringMap p G) (g : G) {L : Set E}
    (hL : L ∈ lines p c) : g • L ∈ lines p c := by
  obtain ⟨K, hK, hpK, rfl⟩ := hL
  refine ⟨fun t => g • K t, (hp.continuous_const_smul g).comp hK,
    fun t => by rw [hp.map_smul, hpK], ?_⟩
  ext e
  simp [mem_smul_set]

end IsQuotientCoveringMap
