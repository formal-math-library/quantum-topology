/-
A knot with tunnels is a spine of its regular neighbourhood.
-/
import Canon.Lemmas.Checks.Spine.Tube
import Canon.Lemmas.Checks.Spine.TunnelModel

/-!
# Regular neighbourhoods of a knot with tunnels

The set `N` of `Knot.Link.IsTunnelNeighbourhood` is a neighbourhood of the graph formed by the knot
and its tunnels, and this graph is a strong deformation retract of `N`, a spine.

## Main results

* `Checks.Spine.graph_subset_interior`: it is a neighbourhood of the graph.
* `Checks.Spine.exists_homotopicRel_graph`: the graph is a strong deformation retract.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Checks.Spine

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {τ : Fin t → ℝ → M} {N : Set M}

/-- The graph formed by a knot and arcs attached to it. -/
def graph (K : Knot.Link (𝓡 3) M 1) (τ : Fin t → ℝ → M) : Set M :=
  range (K 0) ∪ ⋃ i, τ i '' Icc 0 1

/-- The segment `|z| ≤ 1` of the axis. -/
def axisSegment : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1}

/-- The segment lies in the rounded tube. -/
theorem axisSegment_subset : axisSegment ⊆ tunnelCore := fun q hq => by
  refine ⟨?_, hq.2.2, by rw [hq.1, hq.2.1]; norm_num⟩
  show 1 ≤ q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2))
  rw [hq.1, hq.2.1]
  norm_num [Real.smoothTransition.zero]
  nlinarith [sq_nonneg (q 2)]

/-- The segment is compact. -/
theorem isCompact_axisSegment : IsCompact axisSegment := by
  refine isCompact_tunnelCore.of_isClosed_subset ?_ axisSegment_subset
  have h1 : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 1 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {q : EuclideanSpace ℝ (Fin 3) | |q 2| ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- The radius of a meridian disc of a tube over the parameter `a`, in the direction `v`. -/
def radius (T : Knot.Tube K) (a : ℝ) (v : ℂ) : Set M := (fun r : ℝ => T 0 (a, r * v)) '' Icc 0 1

/-- A radius is compact. -/
theorem isCompact_radius (T : Knot.Tube K) (a : ℝ) (v : ℂ) : IsCompact (radius T a v) := by
  have := T.continuous 0
  exact isCompact_Icc.image (by fun_prop)

/-- A radius lies in the closed tube. -/
theorem radius_subset (T : Knot.Tube K) {a : ℝ} {v : ℂ} (hv : ‖v‖ = 1) :
    radius T a v ⊆ T.closedTube := by
  rintro _ ⟨r, hr, rfl⟩
  exact T.apply_mem_closedTube_iff.2 (by simpa [hv, abs_of_nonneg hr.1] using hr.2)

/-- A radius meets the knot only at its foot. -/
theorem eq_of_mem_radius (T : Knot.Tube K) {a : ℝ} {v : ℂ} {x : M} (hx : x ∈ radius T a v)
    (hK : x ∈ range (K 0)) : x = K 0 a := by
  obtain ⟨r, -, rfl⟩ := hx
  obtain ⟨s, hs⟩ := hK
  rw [← T.core 0 s] at hs
  have h : (r : ℂ) * v = 0 := (T.injective hs).2.1.symm
  show T 0 (a, r * v) = K 0 a
  rw [h, T.core]

section Arc

variable {T : Knot.Tube K} {φ : EuclideanSpace ℝ (Fin 3) → M} {σ : ℝ → M} {a b : ℝ} {v w : ℂ}

/-- The part `|z| ≤ 1` of a chart of a tunnel does not meet the open tube. -/
theorem apply_notMem_openTube [T2Space M] (hφ : Continuous φ)
    (hpre : φ ⁻¹' T.closedTube = {q | 1 ≤ |q 2|}) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : |q 2| ≤ 1) : φ q ∉ T.openTube := by
  intro ho
  have hopen : IsOpen {s : ℝ | φ (s • q) ∈ T.openTube} :=
    T.isOpen_openTube.preimage (by fun_prop)
  have h1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), φ (s • q) ∈ T.openTube :=
    nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using ho))
  obtain ⟨s, hs, hs1, hs0⟩ := (h1.and (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))))).exists
  have hmem : s • q ∈ φ ⁻¹' T.closedTube := (T.closedTube_eq ▸ subset_union_left) hs
  rw [hpre, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (mem_Ioi.1 hs0)] at hmem
  nlinarith [mem_Iio.1 hs1, abs_nonneg (q 2)]

variable [T2Space M] (hφ : Continuous φ) (hpre : φ ⁻¹' T.closedTube = {q | 1 ≤ |q 2|})
  (himg : σ '' Icc 0 1 = φ '' axisSegment ∪ (radius T a v ∪ radius T b w))

include hφ hpre himg

/-- The two ends of an arc attached to the knot are distinct points of the knot. -/
theorem foot_ne (hinj : InjOn σ (Icc 0 1)) (hK : Icc (0 : ℝ) 1 ∩ σ ⁻¹' range (K 0) = {0, 1}) :
    K 0 a ≠ K 0 b := by
  intro hab
  have key : ∀ s ∈ ({0, 1} : Set ℝ), σ s = K 0 a := fun s hs => by
    rw [← hK] at hs
    rcases himg ▸ mem_image_of_mem σ hs.1 with ⟨q, hq, he⟩ | h | h
    · obtain ⟨u, hu⟩ := hs.2
      refine absurd ?_ (apply_notMem_openTube hφ hpre hq.2.2)
      rw [he, ← hu, ← T.core 0 u]
      exact T.apply_mem_openTube_iff.2 (by simp)
    · exact eq_of_mem_radius T h hs.2
    · exact (eq_of_mem_radius T h hs.2).trans hab.symm
  exact zero_ne_one (hinj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    ((key 0 (mem_insert _ _)).trans (key 1 (mem_insert_of_mem _ rfl)).symm))

/-- The outer part of the arc ends at the end of the first radius. -/
theorem exists_end (hc : ContinuousOn σ (Icc 0 1)) (hv : ‖v‖ = 1) (hab : K 0 a ≠ K 0 b) :
    ∃ p ∈ axisSegment, |p 2| = 1 ∧ φ p = T 0 (a, v) := by
  have hdis : ∀ x ∈ radius T a v, x ∉ radius T b w := by
    rintro _ ⟨r, -, rfl⟩ ⟨u, -, he⟩
    obtain ⟨-, -, k, hk⟩ := T.injective he
    refine hab ?_
    rw [← T.core 0 a, ← T.core 0 b, ← tube_add_period T a 0 k]
    congr 2
    linarith
  have hcon : IsPreconnected (σ '' Icc 0 1) := isPreconnected_Icc.image σ hc
  rw [himg, isPreconnected_closed_iff] at hcon
  have hne : ∀ (c : ℝ) (u : ℂ), (radius T c u).Nonempty := fun c u =>
    (nonempty_Icc.2 zero_le_one).image _
  obtain ⟨x, -, hx, hx'⟩ := hcon (radius T a v) (φ '' axisSegment ∪ radius T b w)
    (isCompact_radius T a v).isClosed ((isCompact_axisSegment.image hφ).isClosed.union
      (isCompact_radius T b w).isClosed) (by rintro x (h | h | h) <;> simp [h])
    ((hne a v).imp fun x hx => ⟨Or.inr (Or.inl hx), hx⟩)
    ((hne b w).imp fun x hx => ⟨Or.inr (Or.inr hx), Or.inr hx⟩)
  obtain ⟨p, hp, rfl⟩ := hx'.resolve_right (hdis x hx)
  have h1 : p ∈ φ ⁻¹' T.closedTube := radius_subset T hv hx
  rw [hpre] at h1
  obtain ⟨r, hr, he⟩ := hx
  have hr1 : r = 1 := hr.2.antisymm (not_lt.1 fun hlt => apply_notMem_openTube hφ hpre hp.2.2
    (he ▸ T.apply_mem_openTube_iff.2 (by simpa [hv, abs_of_nonneg hr.1] using hlt)))
  exact ⟨p, hp, hp.2.2.antisymm h1, by simpa [hr1] using he.symm⟩

/-- The outer part of the arc ends at the ends of the two radii. -/
theorem apply_eq_or_eq (hc : ContinuousOn σ (Icc 0 1)) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hab : K 0 a ≠ K 0 b) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ axisSegment)
    (hq1 : 1 ≤ |q 2|) : φ q = T 0 (a, v) ∨ φ q = T 0 (b, w) := by
  obtain ⟨p, hp, hp1, hpa⟩ := exists_end hφ hpre himg hc hv hab
  obtain ⟨p', hp', hp1', hpb⟩ := exists_end hφ hpre (union_comm (radius T a v) _ ▸ himg) hc hw
    hab.symm
  have heq : ∀ {p p' : EuclideanSpace ℝ (Fin 3)}, p ∈ axisSegment → p' ∈ axisSegment →
      p 2 = p' 2 → p = p' := fun {p p'} h h' h2 => by
    ext i
    fin_cases i
    exacts [h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm, h2]
  by_cases h : q 2 = p 2
  · exact Or.inl (heq hq hp h ▸ hpa)
  by_cases h' : p 2 = p' 2
  · obtain ⟨-, -, k, hk⟩ := T.injective (hpa.symm.trans (heq hp hp' h' ▸ hpb))
    refine absurd ?_ hab
    rw [← T.core 0 a, ← T.core 0 b, ← tube_add_period T b 0 k]
    congr 2
    linarith
  · refine Or.inr (heq hq hp' ?_ ▸ hpb)
    rcases (abs_eq zero_le_one).1 (hq.2.2.antisymm hq1) with h1 | h1 <;>
      rcases (abs_eq zero_le_one).1 hp1 with h2 | h2 <;>
        rcases (abs_eq zero_le_one).1 hp1' with h3 | h3 <;> simp_all

end Arc

/-- Between the planes `|z| = 1` the model of a tunnel is the rounded tube. -/
theorem mem_tunnelCore {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ tunnelModel) (h : |q 2| ≤ 1) :
    1 ≤ |q 2| ∨ q ∈ tunnelCore := by
  by_cases hr : q 0 ^ 2 + q 1 ^ 2 ≤ 1
  · exact Or.inr ⟨hq, h, hr⟩
  · have hq' : 1 ≤ q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2)) := hq
    rw [Real.smoothTransition.one_of_one_le (not_le.1 hr).le, sub_self, mul_zero, add_zero] at hq'
    exact Or.inl ((one_le_sq_iff_one_le_abs _).1 hq')

/-- The graph is a strong deformation retract of the neighbourhood. -/
theorem isRetract_graph [T2Space M] (h : K.IsTunnelNeighbourhood τ N) :
    IsRetract (graph K τ) N := by
  obtain ⟨harc, hpair, T, φ, hφ, hdis, hpre, hform, rfl⟩ := h
  have hφc : ∀ i, Continuous (φ i) := fun i => (hφ i).1.contMDiff.continuous
  choose a b v w hv hw himg using hform
  have himg' : ∀ i, τ i '' Icc 0 1 =
    φ i '' axisSegment ∪ (radius T (a i) (v i) ∪ radius T (b i) (w i)) := himg
  have hab : ∀ i, K 0 (a i) ≠ K 0 (b i) := fun i =>
    foot_ne (hφc i) (hpre i) (himg' i) (harc i).2.1 (harc i).2.2
  set A : Fin t × Bool → ℝ := fun j => if j.2 then b j.1 else a j.1
  set V : Fin t × Bool → ℂ := fun j => if j.2 then w j.1 else v j.1
  have hV : ∀ j, ‖V j‖ = 1 := fun ⟨i, c⟩ => by
    cases c
    exacts [hv i, hw i]
  have hfoot : ∀ j, K 0 (A j) ∈ τ j.1 '' Icc 0 1 := fun ⟨i, c⟩ => by
    have h0 : ∀ (c : ℝ) (u : ℂ), K 0 c ∈ radius T c u := fun c u =>
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [T.core]⟩
    rw [himg']
    cases c
    exacts [Or.inr (Or.inl (h0 _ _)), Or.inr (Or.inr (h0 _ _))]
  have hA : ∀ j j', ∀ k : ℤ, A j - A j' = k * (2 * Real.pi) → j = j' := by
    intro j j' k hk
    have he : K 0 (A j) = K 0 (A j') := by
      rw [← T.core 0 (A j), ← T.core 0 (A j'), ← tube_add_period T (A j') 0 k]
      congr 2
      linarith
    have h1 : j.1 = j'.1 := by
      by_contra hne
      exact disjoint_left.1 (hpair hne) (hfoot j) (he ▸ hfoot j')
    obtain ⟨i, c⟩ := j
    obtain ⟨i', c'⟩ := j'
    obtain rfl : i = i' := h1
    cases c <;> cases c'
    exacts [rfl, absurd he (hab i), absurd he.symm (hab i), rfl]
  have hclosed : IsClosed T.closedTube := T.isCompact_closedTube.isClosed
  -- the tube retracts to the knot and the radii, while the outer parts of the arcs stay
  have h1 : IsRetract (graph K τ) (T.closedTube ∪ ⋃ i, φ i '' axisSegment) := by
    have h := isRetract_union (ι := Unit) (C := ⋃ i, φ i '' axisSegment)
      (isClosed_iUnion_of_finite fun i => (isCompact_axisSegment.image (hφc i)).isClosed)
      (fun _ => hclosed) (Subsingleton.pairwise) (fun _ x hx => ?_)
      fun _ => isRetract_closedTube T hV hA
    · have he : graph K τ = (⋃ i, φ i '' axisSegment) ∪ ⋃ _ : Unit, (range (K 0) ∪
          ⋃ j, radius T (A j) (V j)) := by
        simp only [graph, himg']
        ext x
        simp only [mem_union, mem_iUnion, Prod.exists, Bool.exists_bool, exists_const,
          exists_or, A, V, if_true, Bool.false_eq_true, if_false]
        tauto
      rw [he, union_comm T.closedTube, ← iUnion_const (ι := Unit) T.closedTube]
      exact h
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx.2
      have hq1 : q ∈ φ i ⁻¹' T.closedTube := hx.1
      rw [hpre i] at hq1
      have hend : ∀ j, T 0 (A j, V j) ∈ ⋃ j, radius T (A j) (V j) := fun j =>
        mem_iUnion.2 ⟨j, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      rcases apply_eq_or_eq (hφc i) (hpre i) (himg' i) (harc i).1 (hv i) (hw i) (hab i) hq hq1
        with h | h
      exacts [Or.inr (h ▸ hend (i, false)), Or.inr (h ▸ hend (i, true))]
  -- the rounded tubes retract to their axes, while the tube of the knot stays
  have h2 : IsRetract (T.closedTube ∪ ⋃ i, φ i '' axisSegment)
      (T.closedTube ∪ ⋃ i, φ i '' tunnelModel) := by
    have h := isRetract_union hclosed (fun i => (isCompact_tunnelCore.image (hφc i)).isClosed)
      (fun i j hij => (hdis hij).mono (image_subset_range _ _) (image_subset_range _ _))
      (fun i x hx => ?_) fun i => isRetract_tunnelCore (hφc i) (hφ i).2
    · have he1 : T.closedTube ∪ ⋃ i, φ i '' {q ∈ tunnelCore | |q 2| = 1 ∨ q 0 = 0 ∧ q 1 = 0} =
          T.closedTube ∪ ⋃ i, φ i '' axisSegment := by
        refine subset_antisymm (union_subset subset_union_left (iUnion_subset fun i => ?_))
          (union_subset_union_right _ (iUnion_mono fun i => image_mono fun q hq =>
            ⟨axisSegment_subset hq, Or.inr ⟨hq.1, hq.2.1⟩⟩))
        rintro _ ⟨q, ⟨hq, h | h⟩, rfl⟩
        · exact Or.inl ((hpre i).symm ▸ h.ge : q ∈ φ i ⁻¹' T.closedTube)
        · exact Or.inr (mem_iUnion.2 ⟨i, q, ⟨h.1, h.2, hq.2.1⟩, rfl⟩)
      have he2 : T.closedTube ∪ ⋃ i, φ i '' tunnelCore =
          T.closedTube ∪ ⋃ i, φ i '' tunnelModel := by
        refine subset_antisymm (union_subset_union_right _ (iUnion_mono fun i => image_mono
          fun q hq => hq.1)) (union_subset subset_union_left (iUnion_subset fun i => ?_))
        rintro _ ⟨q, hq, rfl⟩
        have hin : 1 ≤ |q 2| → φ i q ∈ T.closedTube := fun h =>
          ((hpre i).symm ▸ h : q ∈ φ i ⁻¹' T.closedTube)
        rcases le_total 1 |q 2| with h | h
        · exact Or.inl (hin h)
        · exact (mem_tunnelCore hq h).imp hin fun h => mem_iUnion.2 ⟨i, q, h, rfl⟩
      rw [← he1, ← he2]
      exact h
    · obtain ⟨q, hq, rfl⟩ := hx.1
      have hq1 : q ∈ φ i ⁻¹' T.closedTube := hx.2
      rw [hpre i] at hq1
      exact ⟨q, ⟨hq, Or.inl (hq.2.1.antisymm hq1)⟩, rfl⟩
  exact h1.trans h2

/-- **The spine of a knot with tunnels**: the graph formed by the knot and the tunnels is a strong
deformation retract of its neighbourhood. -/
theorem exists_homotopicRel_graph [T2Space M] (h : K.IsTunnelNeighbourhood τ N) :
    ∃ r : C(N, N), (∀ x, (r x : M) ∈ graph K τ) ∧
      (ContinuousMap.id N).HomotopicRel r ((↑) ⁻¹' graph K τ) :=
  (isRetract_graph h).exists_homotopicRel

/-- The neighbourhood is a neighbourhood of the graph formed by the knot and the tunnels. -/
theorem graph_subset_interior [T2Space M] (h : K.IsTunnelNeighbourhood τ N) :
    graph K τ ⊆ interior N := by
  obtain ⟨harc, -, T, φ, hφ, -, hpre, hform, rfl⟩ := h
  have hopen : T.openTube ⊆ interior (T.closedTube ∪ ⋃ i, φ i '' tunnelModel) :=
    interior_maximal ((T.closedTube_eq ▸ subset_union_left).trans subset_union_left)
      T.isOpen_openTube
  have hseg : ∀ i, φ i '' axisSegment ⊆ interior (T.closedTube ∪ ⋃ i, φ i '' tunnelModel) := by
    intro i
    have hχ := Real.smoothTransition.continuous
    have hU : IsOpen {q : EuclideanSpace ℝ (Fin 3) |
        1 < q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2))} :=
      isOpen_lt continuous_const (by fun_prop)
    refine (image_mono fun q hq => ?_).trans (interior_maximal ?_ ((hφ i).1.isOpenMap _ hU))
    · show 1 < q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2))
      rw [hq.1, hq.2.1]
      norm_num [Real.smoothTransition.zero]
      nlinarith [sq_nonneg (q 2)]
    · rintro _ ⟨q, hq, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨i, q, (mem_ofPred_eq ▸ hq).le, rfl⟩)
  rintro x (⟨s, rfl⟩ | hx)
  · exact hopen (T.core 0 s ▸ T.apply_mem_openTube_iff.2 (by simp))
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨a, b, v, w, hv, hw, himg⟩ := hform i
  have hφc := (hφ i).1.contMDiff.continuous
  have hab := foot_ne hφc (hpre i) himg (harc i).2.1 (harc i).2.2
  have hrad : ∀ {c : ℝ} {u : ℂ}, ‖u‖ = 1 → (∃ p ∈ axisSegment, |p 2| = 1 ∧ φ i p = T 0 (c, u)) →
      radius T c u ⊆ interior (T.closedTube ∪ ⋃ i, φ i '' tunnelModel) := by
    rintro c u hu ⟨p, hp, -, he⟩ _ ⟨r, hr, rfl⟩
    rcases hr.2.lt_or_eq with hlt | rfl
    · exact hopen (T.apply_mem_openTube_iff.2 (by simpa [hu, abs_of_nonneg hr.1] using hlt))
    · exact hseg i ⟨p, hp, by simpa using he⟩
  rw [himg] at hi
  rcases hi with h | h | h
  · exact hseg i h
  · exact hrad hv (exists_end hφc (hpre i) himg (harc i).1 hv hab) h
  · exact hrad hw (exists_end hφc (hpre i) (union_comm (radius T a v) _ ▸ himg) (harc i).1 hw
      hab.symm) h

end Checks.Spine
