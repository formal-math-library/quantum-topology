/-
The marked diagrams on a surface are its graphs with double points and marked corners.
-/
import Canon.Lemmas.Diagram.GraphCurves.MarkedGraph
import Canon.Lemmas.Diagram.MarkedImageUnique
import Canon.Lemmas.SurfaceDiagram.Marks
import Canon.Skein.LinkDiagramOn

/-!
# Marked diagrams are graphs with marked corners

A marked diagram on a surface is a four-valent graph, loops without vertices being allowed, with a
marked corner at each vertex. `Diagram.MarkedDiagram` describes it by curves that run through the
graph. Here both are compared: the curves of a marked diagram form such a graph, and every such
graph arises in this way. The same holds for the link diagrams `Skein.IsLinkDiagram`, in which the
marked corner is taken together with the opposite one.

## Main statements

* `Diagram.MarkedDiagram.exists_markedDiagram_iff_corners`: graphs with a marked corner at each
  vertex.
* `Diagram.MarkedDiagram.isLinkDiagram_iff_exists_markedDiagram`: link diagrams.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedDiagram

open GraphCurves Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The points with second or first coordinate zero as multiples of the unit vectors. -/
theorem eq_smul_axisVec (v : Plane) :
    (v = v 0 • axisVec 0 ↔ v 1 = 0) ∧ (v = v 1 • axisVec 1 ↔ v 0 = 0) := by
  constructor <;> rw [PiLp.ext_iff] <;> simp [axisVec, Fin.forall_fin_two]

/-- In coordinates in which the two branches at a vertex are the axes, the diagram consists of the
axes near the vertex. -/
theorem eventually_mem_iff [T2Space F] {n : ℕ} (D : MarkedDiagram (𝓡∂ 2) F n) {i j : Fin n}
    {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t) {e : OpenPartialHomeomorph F Plane}
    (hp : D i s ∈ e.source)
    (hev : ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
      e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ]) :
    e (D i s) = 0 ∧
      ∀ᶠ q in 𝓝 (D i s), q ∈ (⋃ k, range (D k)) ↔ e q 0 = 0 ∨ e q 1 = 0 := by
  have hz : (!₂[(0 : ℝ), 0] : Plane) = 0 := by ext k; fin_cases k <;> simp
  have h0 : e (D i s) = 0 := by simpa [hz] using hev.self_of_nhds.1
  refine ⟨h0, ?_⟩
  have hc (i s) : Tendsto (fun τ : ℝ => D i (s + D.aheadSign i s * τ)) (𝓝 0) (𝓝 (D i s)) := by
    have h1 : Continuous fun τ : ℝ => D i (s + D.aheadSign i s * τ) :=
      (D.contMDiff i).continuous.comp (by fun_prop)
    simpa using h1.tendsto 0
  have hsrc := e.open_source.mem_nhds hp
  obtain ⟨δ, hδ, hτ⟩ := Metric.eventually_nhds_iff.1 (hev.and (((hc i s).eventually_mem hsrc).and
    ((hc j t).eventually_mem (h ▸ hsrc))))
  obtain ⟨N, hN, hpN, hK⟩ := D.exists_isOpen_forall_branches h hne hδ
  have hsmall (k : Fin 2) : ∀ᶠ q in 𝓝 (D i s), |e q k| < δ := by
    have h1 : ContinuousAt (fun q => |e q k|) (D i s) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp (e.continuousAt hp)).abs
    exact h1.eventually_lt continuousAt_const (by simpa [h0] using hδ)
  have hsq (i s) (u : ℝ) : D i (s + D.aheadSign i s * (D.aheadSign i s * (u - s))) = D i u := by
    rw [← mul_assoc, D.aheadSign_mul_self, one_mul, add_sub_cancel]
  have habs (i s) {u : ℝ} (hu : |u - s| < δ) : dist (D.aheadSign i s * (u - s)) 0 < δ := by
    rwa [Real.dist_eq, sub_zero, abs_mul, D.abs_aheadSign, one_mul]
  filter_upwards [hN.mem_nhds hpN, hsrc, hsmall 0, hsmall 1] with q hqN hq hq0 hq1
  constructor
  · rintro hqK
    obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hqK
    rcases hK k u hqN with ⟨u', hu', h1⟩ | ⟨u', hu', h1⟩
    · right
      have h2 := (hτ (habs i s hu')).1.1
      rw [hsq] at h2
      simp [h1, h2]
    · left
      have h2 := (hτ (habs j t hu')).1.2
      rw [hsq] at h2
      simp [h1, h2]
  · rintro (h1 | h1)
    · obtain ⟨⟨-, h2⟩, -, h3⟩ := hτ (y := e q 1) (by simpa [Real.dist_eq] using hq1)
      refine mem_iUnion.2 ⟨j, _, e.injOn h3 hq (h2.trans ?_)⟩
      ext k
      fin_cases k <;> simp [h1]
    · obtain ⟨⟨h2, -⟩, h3, -⟩ := hτ (y := e q 0) (by simpa [Real.dist_eq] using hq0)
      refine mem_iUnion.2 ⟨i, _, e.injOn h3 hq (h2.trans ?_)⟩
      ext k
      fin_cases k <;> simp [h1]

/-- In coordinates in which a curve is an axis it starts along the positive half-axis. -/
theorem hasDerivAt_axis {c : ℝ → Plane} {k : Fin 2} (h : ∀ᶠ τ in 𝓝 (0 : ℝ), c τ = τ • axisVec k) :
    HasDerivAt c ((1 : ℝ) • axisVec k) 0 :=
  ((hasDerivAt_id (0 : ℝ)).smul_const (axisVec k)).congr_of_eventuallyEq h

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The first quadrant of coordinates centred at `x` has points near `x`. -/
theorem frequently_quadrant {x : F} {e : OpenPartialHomeomorph F Plane} (hx : x ∈ e.source)
    (hx0 : e x = 0) : ∃ᶠ q in 𝓝 x, 0 < e q 0 ∧ 0 < e q 1 := by
  have hz : (!₂[(0 : ℝ), 0] : Plane) = 0 := by ext k; fin_cases k <;> simp
  have h0 : (0 : Plane) ∈ e.target := hx0 ▸ e.map_source hx
  have h1 : Tendsto (fun τ : ℝ => (!₂[τ, τ] : Plane)) (𝓝[>] 0) (𝓝 0) :=
    hz ▸ (show Continuous fun τ : ℝ => (!₂[τ, τ] : Plane) by fun_prop).continuousWithinAt
  have h2 : Tendsto e.symm (𝓝 0) (𝓝 x) := by
    have h3 := e.tendsto_symm hx
    rwa [hx0] at h3
  refine (h2.comp h1).frequently (Eventually.frequently ?_)
  filter_upwards [h1.eventually_mem (e.open_target.mem_nhds h0), self_mem_nhdsWithin] with τ h4 h5
  rw [comp_apply, e.right_inv h4]
  exact ⟨h5, h5⟩

/-- The local form of the curves of a marked diagram whose vertices carry the germs given by a
subset `P` of the plane in the adapted coordinates. -/
theorem isCompact_and_forall_chart [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {n : ℕ}
    (D : MarkedDiagram (𝓡∂ 2) F n) {P : Plane → Prop} {c : (p : F) → Filter.Germ (𝓝 p) Prop}
    (hc0 : ∀ x, (¬ ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t) →
      c x = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 x) Prop))
    (hc : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e : OpenPartialHomeomorph F Plane, IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
        c (D i s) = ((fun q => P (e q) : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
        ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
          e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ]) :
    IsCompact (⋃ k, range (D k)) ∧ ∀ p : F, (p ∉ (⋃ k, range (D k)) ∧
        c p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∨
      ∃ e : OpenPartialHomeomorph F Plane, IsSmoothChart (𝓡 2) e ∧ p ∈ e.source ∧ e p = 0 ∧
        (((∀ q ∈ e.source, q ∈ (⋃ k, range (D k)) ↔ e q 1 = 0) ∧
            c p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∨
          ((∀ q ∈ e.source, q ∈ (⋃ k, range (D k)) ↔ e q 0 = 0 ∨ e q 1 = 0) ∧
            c p = ((fun q => P (e q) : F → Prop) : Filter.Germ (𝓝 p) Prop))) := by
  refine ⟨D.isCompact_iUnion_range, fun p => ?_⟩
  by_cases hp : ∃ i j s t, D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t
  · obtain ⟨i, j, s, t, rfl, hj, hne⟩ := hp
    obtain ⟨e, he, hpe, h1, hev⟩ := hc i j s t hj.symm hne
    obtain ⟨h0, h2⟩ := D.eventually_mem_iff hj.symm hne hpe hev
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 h2
    exact Or.inr ⟨e.restrOpen U hUo, he.restrOpen U hUo, ⟨hpe, hpU⟩, h0,
      Or.inr ⟨fun q hq => hU q hq.2, h1⟩⟩
  · by_cases hpK : p ∈ ⋃ k, range (D k)
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hpK
      obtain ⟨e, he, hpe, h0, h1⟩ := isArcAt_iff.1 (D.isArcAt_of_forall_sameParam (i := i) (s := s)
        fun j t h => by_contra fun hne => hp ⟨j, i, t, s, h, rfl, hne⟩)
      exact Or.inr ⟨e, he, hpe, h0, Or.inl ⟨h1, hc0 _ hp⟩⟩
    · exact Or.inl ⟨hpK, hc0 p hp⟩

/-- **The marked diagrams on a surface are its four-valent graphs with a marked corner at each
vertex.** Let `K` be a subset of a Hausdorff surface, with a germ `c` of a subset at each point.
Then `K` consists of the curves of a marked diagram, and `c` is its marked corner at each vertex and
empty elsewhere, if and only if `K` is compact and every point is of one of three kinds: it lies off
`K`, or in coordinates centred at it `K` is an axis, with `c` empty in both cases, or `K` is the
union of both axes and `c` is the open first quadrant. -/
theorem exists_markedDiagram_iff_corners [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {K : Set F}
    {c : (p : F) → Filter.Germ (𝓝 p) Prop} :
    (∃ (n : ℕ) (D : MarkedDiagram (𝓡∂ 2) F n), K = (⋃ k, range (D k)) ∧
      (∀ x, (¬ ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t) →
        c x = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 x) Prop)) ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        ∃ e : OpenPartialHomeomorph F Plane, IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
          c (D i s) =
            ((fun q => 0 < e q 0 ∧ 0 < e q 1 : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
          ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
            e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ]) ↔
    IsCompact K ∧ ∀ p : F, (p ∉ K ∧
        c p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∨
      ∃ e : OpenPartialHomeomorph F Plane, IsSmoothChart (𝓡 2) e ∧ p ∈ e.source ∧ e p = 0 ∧
        (((∀ q ∈ e.source, q ∈ K ↔ e q 1 = 0) ∧
            c p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∨
          ((∀ q ∈ e.source, q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0) ∧
            c p = ((fun q => 0 < e q 0 ∧ 0 < e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop))) := by
  refine ⟨?_, fun ⟨hK, h⟩ => ?_⟩
  · rintro ⟨n, D, rfl, hc0, hc⟩
    exact D.isCompact_and_forall_chart (P := fun y => 0 < y 0 ∧ 0 < y 1) hc0 hc
  have hx (x : K) : ∃ (e : OpenPartialHomeomorph F Plane) (A : Set (Fin 2)),
      IsSmoothChart (𝓡 2) e ∧ x.1 ∈ e.source ∧ e x.1 = 0 ∧ 0 ∈ A ∧
      (∀ q ∈ e.source, q ∈ K ↔ ∃ k ∈ A, e q = e q k • axisVec k) ∧
      ((1 ∉ A ∧ c x.1 = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 x.1) Prop)) ∨
        (1 ∈ A ∧ (∀ q ∈ e.source, q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0) ∧
          c x.1 = ((fun q => 0 < e q 0 ∧ 0 < e q 1 : F → Prop) : Filter.Germ (𝓝 x.1) Prop))) := by
    obtain ⟨e, he, hxe, hx0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (h x).resolve_left fun h => h.1 x.2
    · refine ⟨e, {0}, he, hxe, hx0, rfl, fun q hq => ?_, Or.inl ⟨by simp, h2⟩⟩
      simp only [mem_singleton_iff, exists_eq_left, (eq_smul_axisVec _).1]
      exact h1 q hq
    · refine ⟨e, univ, he, hxe, hx0, mem_univ _, fun q hq => ?_, Or.inr ⟨mem_univ _, h1, h2⟩⟩
      simp only [mem_univ, true_and, Fin.exists_fin_two, (eq_smul_axisVec _).1,
        (eq_smul_axisVec _).2]
      rw [h1 q hq, or_comm]
  choose e A he hxe hx0 hA0 hA hc using hx
  obtain ⟨n, D, hKD, hv, hD⟩ := exists_markedDiagram_hasDerivAt hK he hxe hx0 hA0 hA
  refine ⟨n, D, hKD, fun x hx => ?_, fun i j s t hst hne => ?_⟩
  · by_cases hxK : x ∈ K
    · exact ((hc ⟨x, hxK⟩).resolve_right fun h1 => hx ((hv ⟨x, hxK⟩).1 h1.1)).2
    · refine ((h x).resolve_right fun ⟨e, _, hxe, hx0, h1⟩ => hxK ?_).2
      rcases h1 with h1 | h1 <;> simp [h1.1 x hxe, hx0]
  · have hxK : D i s ∈ K := hKD ▸ mem_iUnion.2 ⟨i, s, rfl⟩
    obtain ⟨-, h1, h2⟩ := (hc ⟨_, hxK⟩).resolve_left fun h => h.1
      ((hv ⟨_, hxK⟩).2 ⟨i, j, s, t, rfl, hst.symm, hne⟩)
    obtain ⟨k, l, hkl, r, hr, r', hr', hd1, hd2⟩ := hD ⟨_, hxK⟩ i j s t rfl hst.symm hne
    obtain ⟨e', he', hxe', -, hev⟩ := D.exists_isCrossingAt hst hne
    refine ⟨e', he', hxe', h2.trans ?_, hev⟩
    obtain ⟨hx0', h3⟩ := D.eventually_mem_iff hst hne hxe' hev
    have h4 : ∀ᶠ q in 𝓝 (D i s), e ⟨_, hxK⟩ q 0 = 0 ∨ e ⟨_, hxK⟩ q 1 = 0 ↔
        e' q 0 = 0 ∨ e' q 1 = 0 := by
      filter_upwards [h3, (e ⟨_, hxK⟩).open_source.mem_nhds (hxe ⟨_, hxK⟩)] with q h5 h6
      rw [← h5, ← hKD, h1 q h6]
    have hcont (i s) : ContinuousAt (fun τ : ℝ => D i (s + D.aheadSign i s * τ)) 0 :=
      ((D.contMDiff i).continuous.comp (by fun_prop)).continuousAt
    have hd1' := hasDerivAt_axis (k := 0) (hev.mono fun τ h => h.1.trans
      (by ext k; fin_cases k <;> simp [axisVec] : !₂[τ, 0] = τ • axisVec 0))
    have hd2' := hasDerivAt_axis (k := 1) (hev.mono fun τ h => h.2.trans
      (by ext k; fin_cases k <;> simp [axisVec] : !₂[0, τ] = τ • axisVec 1))
    have h5 := eventually_quadrant (he ⟨_, hxK⟩) he' (hxe ⟨_, hxK⟩) hxe' (hx0 ⟨_, hxK⟩) hx0'
      (h4.mono fun q h => h.1) (hcont i s) (hcont j t) (by simp) (by simp [hst]) hkl zero_ne_one
      hr hr' one_pos one_pos hd1 hd2 hd1' hd2'
    have h6 := eventually_quadrant he' (he ⟨_, hxK⟩) hxe' (hxe ⟨_, hxK⟩) hx0' (hx0 ⟨_, hxK⟩)
      (h4.mono fun q h => h.2) (hcont i s) (hcont j t) (by simp) (by simp [hst]) zero_ne_one hkl
      one_pos one_pos hr hr' hd1' hd2' hd1 hd2
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [h5, h6] with q h7 h8
    exact propext ⟨h8, h7⟩

/-- **The link diagrams on a surface are those of its marked diagrams.** A graph with marks on a
Hausdorff surface is a link diagram if and only if it consists of the curves of a marked diagram,
the marks at the double points of these curves are the corner between the half-branches given by the
marked diagram and the corner opposite to it, and there are no other marks. -/
theorem isLinkDiagram_iff_exists_markedDiagram [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {K : Set F}
    {m : (p : F) → Filter.Germ (𝓝 p) Prop} :
    IsLinkDiagram K m ↔ ∃ (n : ℕ) (D : MarkedDiagram (𝓡∂ 2) F n), K = (⋃ k, range (D k)) ∧
      (∀ x, (¬ ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t) →
        m x = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 x) Prop)) ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
          IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
          m (D i s) =
            ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
          ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
            e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] := by
  refine ⟨fun h => ?_, ?_⟩
  · have hne {p : F} {e : OpenPartialHomeomorph F Plane} (hpe : p ∈ e.source) (hp0 : e p = 0) :
        ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) ≠
          ((fun q => 0 < e q 0 ∧ 0 < e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) := fun h1 =>
      frequently_quadrant hpe hp0 ((Filter.Germ.coe_eq.1 h1).mono fun q h2 h3 => h2.mpr h3)
    -- one of the two marked corners at each vertex
    have hc (p : F) : ∃ c : Filter.Germ (𝓝 p) Prop, ((p ∉ K ∧
        c = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∨
      ∃ e : OpenPartialHomeomorph F Plane, IsSmoothChart (𝓡 2) e ∧ p ∈ e.source ∧ e p = 0 ∧
        (((∀ q ∈ e.source, q ∈ K ↔ e q 1 = 0) ∧
            c = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∨
          ((∀ q ∈ e.source, q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0) ∧
            c = ((fun q => 0 < e q 0 ∧ 0 < e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop)))) ∧
      (c = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) →
        m p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∧
      ∀ e : OpenPartialHomeomorph F Plane, IsSmoothChart (𝓡 2) e → p ∈ e.source → e p = 0 →
        (∀ᶠ q in 𝓝 p, q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0) →
        c = ((fun q => 0 < e q 0 ∧ 0 < e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) →
        m p = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
      obtain ⟨h1, h2⟩ | ⟨e, he, hpe, hp0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h.2 p
      · exact ⟨_, Or.inl ⟨h1, rfl⟩, fun _ => h2, fun e _ hpe hp0 _ h3 => absurd h3 (hne hpe hp0)⟩
      · exact ⟨_, Or.inr ⟨e, he, hpe, hp0, Or.inl ⟨h1, rfl⟩⟩, fun _ => h2,
          fun e _ hpe hp0 _ h3 => absurd h3 (hne hpe hp0)⟩
      · refine ⟨_, Or.inr ⟨e, he, hpe, hp0, Or.inr ⟨h1, rfl⟩⟩,
          fun h3 => absurd h3.symm (hne hpe hp0), fun e' he' hpe' hp0' h3 h4 => ?_⟩
        obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 h3
        have h5 : IsCrossingAt K p
            ((fun q => 0 < e' q 0 * e' q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
          isCrossingAt_iff.2 ⟨e'.restrOpen U hUo, he'.restrOpen U hUo, ⟨hpe', hpU⟩, hp0',
            fun q hq => hU q hq.2, rfl⟩
        refine h2.trans (((isCrossingAt_iff_of_isSmoothChart he hpe hp0 h1).1 h5).resolve_right
          fun h6 => ?_).symm
        refine frequently_quadrant hpe hp0 ?_
        filter_upwards [Filter.Germ.coe_eq.1 h4, Filter.Germ.coe_eq.1 h6] with q h7 h8 h9
        have h10 := h7.mp h9
        exact lt_asymm (mul_pos h9.1 h9.2) (h8.mp (mul_pos h10.1 h10.2))
    choose c hcK hc0 hc using hc
    obtain ⟨n, D, hK, h0, hD⟩ := exists_markedDiagram_iff_corners.2 ⟨h.1, hcK⟩
    refine ⟨n, D, hK, fun x hx => hc0 x (h0 x hx), fun i j s t hst hne => ?_⟩
    obtain ⟨e, he, hxe, h1, hev⟩ := hD i j s t hst hne
    obtain ⟨hx0, h2⟩ := D.eventually_mem_iff hst hne hxe hev
    exact ⟨e, he, hxe, hc _ e he hxe hx0 (hK ▸ h2) h1, hev⟩
  · rintro ⟨n, D, rfl, hm0, hm⟩
    exact D.isCompact_and_forall_chart (P := fun y => 0 < y 0 * y 1) hm0 hm

end Diagram.MarkedDiagram
