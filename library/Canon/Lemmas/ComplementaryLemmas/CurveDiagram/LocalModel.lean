/-
The local shape of a curve diagram.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Branches
import Canon.Skein.Diagram.Curve
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The local shape of a curve diagram

Near a point that is not marked a curve diagram is empty, or a simple arc, or the union of two
simple arcs that meet in the point.

* `ComplementaryLemmas.CurveBranches.innerDom` : the parameters of the inner points of a component; for a
  loop these are all real numbers.
* `ComplementaryLemmas.CurveBranches.exists_radius` : near a point that is not marked the strands through
  it are simple and meet in this point only.
* `ComplementaryLemmas.CurveBranches.eventually_mem_strand` : near a point that is not marked the diagram
  consists of the strands through it.
-/

open Set Topology Filter CurveDiagram

namespace ComplementaryLemmas.CurveBranches

/-- The parameters of the inner points of a component: `0 < s < 1` for an arc, every real number
for a loop. -/
def innerDom {α β : Type*} : α ⊕ β → Set ℝ := Sum.elim (fun _ ↦ Ioo 0 1) fun _ ↦ univ

/-- The position of the parameter `s` on the abstract component: the number `s` for an arc, a
point of the circle for a loop. -/
noncomputable def pos {α β : Type*} (c : α ⊕ β) (s : ℝ) : ℂ :=
  Sum.elim (fun _ ↦ (s : ℂ)) (fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * s)) c

/-- The representative in `openDom c` of a parameter: `s` itself for an arc, the fractional part
for a loop. -/
noncomputable def rep {α β : Type*} (c : α ⊕ β) (s : ℝ) : ℝ :=
  Sum.elim (fun _ ↦ s) (fun _ ↦ Int.fract s) c

section Parameters

variable {α β : Type*} (c : α ⊕ β)

theorem isOpen_innerDom : IsOpen (innerDom c) := by
  rcases c with i | j
  · exact isOpen_Ioo
  · exact isOpen_univ

theorem isPreconnected_innerDom : IsPreconnected (innerDom c) := by
  rcases c with i | j
  · exact isPreconnected_Ioo
  · exact isPreconnected_univ

theorem openDom_subset_innerDom : openDom c ⊆ innerDom c := by
  rcases c with i | j
  · exact Subset.rfl
  · exact subset_univ _

theorem innerDom_subset_dom : innerDom c ⊆ dom c := by
  rcases c with i | j
  · exact Ioo_subset_Icc_self
  · exact Subset.rfl

theorem rep_mem {s : ℝ} (hs : s ∈ innerDom c) : rep c s ∈ openDom c := by
  rcases c with i | j
  · exact hs
  · exact ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩

theorem rep_of_mem {s : ℝ} (hs : s ∈ openDom c) : rep c s = s := by
  rcases c with i | j
  · rfl
  · exact Int.fract_eq_self.2 hs

theorem pos_rep (s : ℝ) : pos c (rep c s) = pos c s := by
  rcases c with i | j
  · rfl
  · change Complex.exp _ = Complex.exp _
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-⌊s⌋, ?_⟩
    have : ((Int.fract s : ℝ) : ℂ) = s - ⌊s⌋ := by
      rw [Int.fract]; push_cast; ring
    change 2 * Real.pi * Complex.I * ((Int.fract s : ℝ) : ℂ) = _
    rw [this]
    push_cast
    ring

theorem continuous_pos : Continuous (pos c) := by
  rcases c with i | j
  · exact Complex.continuous_ofReal
  · change Continuous fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s)
    fun_prop

theorem eq_of_pos_eq {s t : ℝ} (h : pos c s = pos c t) (hst : |s - t| < 1) : s = t := by
  rcases c with i | j
  · exact Complex.ofReal_injective h
  · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h1 : (s : ℂ) = t + n := by
      have h2 : 2 * Real.pi * Complex.I * (s : ℂ) = 2 * Real.pi * Complex.I * ((t : ℂ) + n) := by
        rw [hn]; ring
      exact mul_left_cancel₀ Complex.two_pi_I_ne_zero h2
    have h3 : s = t + n := by exact_mod_cast h1
    have h4 : |(n : ℝ)| < 1 := by rwa [h3, add_sub_cancel_left] at hst
    have h5 : n = 0 := by
      rw [← Int.cast_abs] at h4
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [h3, h5, Int.cast_zero, add_zero]

theorem pos_injOn_openDom : InjOn (pos c) (openDom c) := by
  intro s hs t ht h
  refine eq_of_pos_eq c h ?_
  have h1 : s ∈ Ico (0 : ℝ) 1 := by
    rcases c with i | j
    · exact ⟨hs.1.le, hs.2⟩
    · exact hs
  have h2 : t ∈ Ico (0 : ℝ) 1 := by
    rcases c with i | j
    · exact ⟨ht.1.le, ht.2⟩
    · exact ht
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Parameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

theorem path_rep (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) : D.path c (rep c s) = D.path c s := by
  rcases c with i | j
  · rfl
  · have h := (D.periodic j).sub_zsmul_eq ⌊s⌋ (x := s)
    rwa [zsmul_one] at h

theorem notMem_marks {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ} (hs : s ∈ innerDom c) :
    D.path c s ∉ (P : Set S) := by
  rw [← path_rep]
  exact fun h ↦ D.notMem c _ (rep_mem c hs) (Or.inr h)

theorem continuousOn_path (c : Fin D.nA ⊕ Fin D.nL) : ContinuousOn (D.path c) (dom c) :=
  (D.contMDiffOn c).continuousOn

/-- Two inner parameters with the same image, which is not a crossing, have the same position. -/
theorem pos_eq_of_path_eq {a b : Fin D.nA ⊕ Fin D.nL} {s t : ℝ} (hs : s ∈ innerDom a)
    (ht : t ∈ innerDom b) (h : D.path a s = D.path b t) (hx : D.path a s ∉ D.cross) :
    a = b ∧ pos a s = pos b t := by
  by_contra hne
  refine hx ⟨(a, rep a s), (b, rep b t), fun heq ↦ hne ?_, rep_mem a hs, rep_mem b ht,
    path_rep D a s, (path_rep D b t).trans h.symm⟩
  obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
  exact ⟨rfl, by rw [← pos_rep, h2, pos_rep]⟩

/-- Only finitely many inner parameters belong to crossings. -/
theorem finite_crossing_parameters (c : Fin D.nA ⊕ Fin D.nL) :
    {s | s ∈ openDom c ∧ D.path c s ∈ D.cross}.Finite := by
  have h1 : {s | s ∈ openDom c ∧ D.path c s ∈ D.cross} =
      ⋃ x ∈ D.cross, {s | s ∈ openDom c ∧ D.path c s = x} := by
    ext s
    simp
  rw [h1]
  refine D.doublePoints_finite.biUnion fun x _ ↦ ?_
  -- at most two parameters lie over one point
  by_contra hinf
  obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 htc
  have hu := ht (Finset.mem_coe.2 (by simp : u ∈ ({u, v, w} : Finset ℝ)))
  have hv := ht (Finset.mem_coe.2 (by simp : v ∈ ({u, v, w} : Finset ℝ)))
  have hw := ht (Finset.mem_coe.2 (by simp : w ∈ ({u, v, w} : Finset ℝ)))
  rcases D.simple (c, u) (c, v) (c, w) hu.1 hv.1 hw.1 (hu.2.trans hv.2.symm)
    (hu.2.trans hw.2.symm) with h | h | h
  · exact huv (congrArg Prod.snd h)
  · exact huw (congrArg Prod.snd h)
  · exact hvw (congrArg Prod.snd h)

/-- Near an inner parameter no other parameter belongs to a crossing. -/
theorem eventually_notMem_cross {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ} (hs : s ∈ innerDom c) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), D.path c (s + h) ∉ D.cross := by
  have hcont : Tendsto (fun h : ℝ ↦ s + h) (𝓝[≠] 0) (𝓝 s) := by
    have : Tendsto (fun h : ℝ ↦ s + h) (𝓝 0) (𝓝 (s + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), s + h ∈ innerDom c :=
    hcont ((isOpen_innerDom c).mem_nhds hs)
  have h2 : ∀ u ∈ {s | s ∈ openDom c ∧ D.path c s ∈ D.cross}, ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      pos c (s + h) ≠ pos c u := by
    intro u _
    by_cases hu : pos c u = pos c s
    · have h3 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < 1 := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
        rwa [Metric.mem_ball, Real.dist_0_eq_abs] at hh
      filter_upwards [h3, self_mem_nhdsWithin] with h h4 h5 h6
      refine h5 ?_
      have h7 := eq_of_pos_eq c (h6.trans hu) (by rwa [add_sub_cancel_left])
      simpa using h7
    · exact ((continuous_pos c).continuousAt.tendsto.comp hcont).eventually_ne fun h ↦ hu h.symm
  have h3 := (Filter.eventually_all_finite (finite_crossing_parameters D c)).2 h2
  filter_upwards [h1, h3] with h h4 h5 h6
  exact h5 (rep c (s + h)) ⟨rep_mem c h4, by rwa [path_rep]⟩ (pos_rep c _).symm

/-- Two strands through a point: near their parameters they have no other common point, unless
they are the same strand. -/
theorem eventually_simple {a b : Fin D.nA ⊕ Fin D.nL} {s t : ℝ} (hs : s ∈ openDom a)
    (ht : t ∈ openDom b) (hst : D.path a s = D.path b t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h ∈ Icc (-δ) δ, ∀ h' ∈ Icc (-δ) δ,
      D.path a (s + h) = D.path b (t + h') → h = 0 ∧ h' = 0 ∨ a = b ∧ s = t ∧ h = h' := by
  have hball : ∀ {p : ℝ × ℝ → Prop}, (∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), p q) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h ∈ Icc (-δ) δ, ∀ h' ∈ Icc (-δ) δ, p (h, h') := by
    intro p hp
    obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 hp
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ h hh h' hh'
    refine hεp ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
    exact ⟨(abs_le.2 hh).trans_lt hδ.2, (abs_le.2 hh').trans_lt hδ.2⟩
  have hfst : Tendsto (fun q : ℝ × ℝ ↦ s + q.1) (𝓝 (0, 0)) (𝓝 s) := by
    have : Continuous fun q : ℝ × ℝ ↦ s + q.1 := by fun_prop
    simpa using this.tendsto (0, 0)
  have hsnd : Tendsto (fun q : ℝ × ℝ ↦ t + q.2) (𝓝 (0, 0)) (𝓝 t) := by
    have : Continuous fun q : ℝ × ℝ ↦ t + q.2 := by fun_prop
    simpa using this.tendsto (0, 0)
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), s + q.1 ∈ innerDom a :=
    hfst ((isOpen_innerDom a).mem_nhds (openDom_subset_innerDom a hs))
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), t + q.2 ∈ innerDom b :=
    hsnd ((isOpen_innerDom b).mem_nhds (openDom_subset_innerDom b ht))
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), q.1 ≠ 0 → D.path a (s + q.1) ∉ D.cross :=
    (continuous_fst.tendsto (0, 0)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_notMem_cross D (openDom_subset_innerDom a hs)))
  have h4 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), q.2 ≠ 0 → D.path b (t + q.2) ∉ D.cross :=
    (continuous_snd.tendsto (0, 0)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_notMem_cross D (openDom_subset_innerDom b ht)))
  have h5 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), a = b → pos a (s + q.1) = pos b (t + q.2) →
      s = t ∧ q.1 = q.2 := by
    by_cases hab : a = b
    · subst hab
      by_cases hst' : s = t
      · subst hst'
        have h6 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), |q.1 - q.2| < 1 := by
          have hc : Continuous fun q : ℝ × ℝ ↦ |q.1 - q.2| := by fun_prop
          exact (hc.tendsto (0, 0)).eventually (gt_mem_nhds (by simp))
        filter_upwards [h6] with q hq _ h
        refine ⟨rfl, ?_⟩
        have := eq_of_pos_eq a h (by rwa [add_sub_add_left_eq_sub])
        linarith
      · have h6 : pos a s ≠ pos a t := fun h ↦ hst' (pos_injOn_openDom a hs ht h)
        have h7 : Tendsto (fun q : ℝ × ℝ ↦ pos a (s + q.1) - pos a (t + q.2)) (𝓝 (0, 0))
            (𝓝 (pos a s - pos a t)) :=
          ((continuous_pos a).continuousAt.tendsto.comp hfst).sub
            ((continuous_pos a).continuousAt.tendsto.comp hsnd)
        filter_upwards [h7.eventually_ne (sub_ne_zero.2 h6)] with q hq _ h
        exact absurd (sub_eq_zero.2 h) hq
    · exact Eventually.of_forall fun q h ↦ absurd h hab
  filter_upwards [hball (h1.and (h2.and (h3.and (h4.and h5))))] with δ hδ h hh h' hh' heq
  obtain ⟨k1, k2, k3, k4, k5⟩ := hδ h hh h' hh'
  by_cases hh0 : h = 0 ∧ h' = 0
  · exact Or.inl hh0
  right
  have hx : D.path a (s + h) ∉ D.cross := by
    by_cases h0 : h = 0
    · rw [heq]
      exact k4 fun h0' ↦ hh0 ⟨h0, h0'⟩
    · exact k3 h0
  obtain ⟨hab, hpos⟩ := pos_eq_of_path_eq D k1 k2 heq hx
  obtain ⟨k6, k7⟩ := k5 hab hpos
  exact ⟨hab, k6, k7⟩

/-- The strands of the diagram through `x`: the pairs of a component and of a parameter in its
`openDom` that lie over `x`. -/
def strands (x : S) : Set ((Fin D.nA ⊕ Fin D.nL) × ℝ) :=
  {q | q.2 ∈ openDom q.1 ∧ D.path q.1 q.2 = x}

theorem finite_strands (x : S) : (strands D x).Finite := by
  by_contra hinf
  obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 htc
  have hu := ht (Finset.mem_coe.2 (by simp : u ∈ ({u, v, w} : Finset _)))
  have hv := ht (Finset.mem_coe.2 (by simp : v ∈ ({u, v, w} : Finset _)))
  have hw := ht (Finset.mem_coe.2 (by simp : w ∈ ({u, v, w} : Finset _)))
  rcases D.simple u v w hu.1 hv.1 hw.1 (hu.2.trans hv.2.symm) (hu.2.trans hw.2.symm) with h | h | h
  · exact huv h
  · exact huw h
  · exact hvw h

/-- Near a point the strands through it are simple arcs which meet in this point only: there is a
radius `δ`, as small as we like, such that the strands of radius `δ` about two parameters over `x`
have a common point other than `x` only if they are one strand and the common point has one
parameter. -/
theorem exists_radius (x : S) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : ∃ δ ∈ Ioo 0 δ₀,
    (∀ q ∈ strands D x, Icc (q.2 - δ) (q.2 + δ) ⊆ innerDom q.1) ∧
    ∀ q ∈ strands D x, ∀ r ∈ strands D x, ∀ h ∈ Icc (-δ) δ, ∀ h' ∈ Icc (-δ) δ,
      D.path q.1 (q.2 + h) = D.path r.1 (r.2 + h') → h = 0 ∧ h' = 0 ∨ q = r ∧ h = h' := by
  have h1 : ∀ q ∈ strands D x, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Icc (q.2 - δ) (q.2 + δ) ⊆ innerDom q.1 := by
    intro q hq
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (isOpen_innerDom q.1) q.2
      (openDom_subset_innerDom _ hq.1)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    rw [← Real.closedBall_eq_Icc]
    exact (Metric.closedBall_subset_ball hδ.2).trans hεs
  have h2 : ∀ q ∈ strands D x, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ strands D x,
      ∀ h ∈ Icc (-δ) δ, ∀ h' ∈ Icc (-δ) δ,
        D.path q.1 (q.2 + h) = D.path r.1 (r.2 + h') → h = 0 ∧ h' = 0 ∨ q = r ∧ h = h' := by
    intro q hq
    refine (Filter.eventually_all_finite (finite_strands D x)).2 fun r hr ↦ ?_
    filter_upwards [eventually_simple D hq.1 hr.1 (hq.2.trans hr.2.symm)] with δ hδ h hh h' hh' heq
    exact (hδ h hh h' hh' heq).imp id fun ⟨k1, k2, k3⟩ ↦ ⟨Prod.ext k1 k2, k3⟩
  have h3 := (Filter.eventually_all_finite (finite_strands D x)).2 h1
  have h4 := (Filter.eventually_all_finite (finite_strands D x)).2 h2
  obtain ⟨δ, h5, h6, h7⟩ := (h3.and (h4.and (Ioo_mem_nhdsGT hδ₀))).exists
  exact ⟨δ, h7, h5, h6⟩

/-- Near a point that is not marked the diagram consists of the strands through this point. -/
theorem eventually_mem_strand [T2Space S] {x : S} (hx : x ∉ (P : Set S)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, y ∈ D.support →
      ∃ q ∈ strands D x, y ∈ D.path q.1 '' Ioo (q.2 - δ) (q.2 + δ) := by
  have key : ∀ c : Fin D.nA ⊕ Fin D.nL, ∀ᶠ y in 𝓝 x, ∀ v : unitInterval, D.path c v = y →
      ∃ q ∈ strands D x, D.path c v ∈ D.path q.1 '' Ioo (q.2 - δ) (q.2 + δ) := by
    intro c
    have hcont : Continuous fun v : unitInterval ↦ D.path c v := by
      refine (continuousOn_path D c).comp_continuous continuous_subtype_val fun v ↦ ?_
      rcases c with i | j
      · exact v.2
      · exact mem_univ _
    refine hcont.isClosedMap.eventually_nhds_fiber x fun v hv ↦ ?_
    have hv : D.path c v = x := hv
    by_cases hvd : (v : ℝ) ∈ openDom c
    · have h1 : Ioo ((v : ℝ) - δ) (v + δ) ∈ 𝓝 (v : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [continuous_subtype_val.continuousAt h1] with w hw
      exact ⟨(c, v), ⟨hvd, hv⟩, mem_image_of_mem _ hw⟩
    · rcases c with i | j
      · -- the ends of an arc are marked
        refine absurd ?_ hx
        have h0 : (v : ℝ) = 0 ∨ (v : ℝ) = 1 := by
          by_contra hne
          rw [not_or] at hne
          exact hvd ⟨lt_of_le_of_ne v.2.1 (Ne.symm hne.1), lt_of_le_of_ne v.2.2 hne.2⟩
        rcases h0 with h0 | h0
        · rw [← hv, h0]; exact (D.end_mem i).1
        · rw [← hv, h0]; exact (D.end_mem i).2
      · have h0 : (v : ℝ) = 1 := by
          by_contra hne
          exact hvd ⟨v.2.1, lt_of_le_of_ne v.2.2 hne⟩
        have h2 : D.path (.inr j) 0 = x := by
          have := D.periodic j 0
          rw [zero_add] at this
          rw [← this, ← h0, hv]
        have h1 : Ioo ((v : ℝ) - δ) (v + δ) ∈ 𝓝 (v : ℝ) :=
          Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [continuous_subtype_val.continuousAt h1] with w hw
        refine ⟨(.inr j, 0), ⟨⟨le_rfl, one_pos⟩, h2⟩, (w : ℝ) - 1, ?_, ?_⟩
        · have hw' : (w : ℝ) ∈ Ioo ((v : ℝ) - δ) (v + δ) := hw
          rw [h0] at hw'
          constructor <;> [linarith [hw'.1]; linarith [hw'.2]]
        · have := D.periodic j ((w : ℝ) - 1)
          rw [sub_add_cancel] at this
          exact this.symm
  filter_upwards [eventually_all.2 key] with y hy hyD
  obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 hyD
  rcases c with i | j
  · obtain ⟨q, hq, h⟩ := hy (.inl i) ⟨s, hs⟩ rfl
    exact ⟨q, hq, h⟩
  · have h1 := path_rep D (.inr j) s
    obtain ⟨q, hq, h⟩ := hy (.inr j) ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ h1
    exact ⟨q, hq, by rwa [← h1]⟩

end ComplementaryLemmas.CurveBranches
