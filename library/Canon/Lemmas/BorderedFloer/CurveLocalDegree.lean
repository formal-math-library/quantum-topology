/-
Local degree of the surface projection of a curve of a bordered diagram, and the domain it has.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.BorderedFloer.WeakCurve.LocalDegree

/-!
# The surface projection of a curve

A curve between two generators is weakly boundary monotone, so its surface projection has finite
fibres off the curves of the diagram, the number of preimages is locally constant at most values,
and the curve has a domain.  The domain is unique off the curves.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.local_cases`: constant, or isolated, open and regular
  nearby, for simple curves; `BorderedFloer.CurveLocalDegree.local_cases` for curves.
* `BorderedFloer.CurveLocalDegree.finite_fibre`: finite fibres off the curves.
* `BorderedFloer.CurveLocalDegree.exists_isDomain`: every simple curve has a domain.
* `BorderedFloer.CurveLocalDegree.eqOn_of_isDomain`: it is unique off the curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer EuclideanHalfSpace

noncomputable section

namespace BorderedFloer

open DiscBranchedCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- A point whose image is off the curves is interior. -/
theorem Strips.IsSimpleCurve.notMem_boundary (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
    {q : X} (hq : u q ∉ H.alphaSet ∪ H.betaSet) : q ∉ (𝓡∂ 2).boundary X :=
  h.isWeakCurve.notMem_boundary hq

variable [CompactSpace X] [BorderedRiemannSurface X]
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hJ

omit [CompactSpace X] in
/-- In a chart the surface projection is a curve into the surface. -/
theorem Strips.IsCurveData.isSurfaceCurveOn_param
    (h : Strips.IsCurveData H J x y ρs Pm Pp E u v)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) :
    CauchyTransform.IsSurfaceCurveOn J (u ∘ param e) (v ∘ param e)
      {z | 0 < z.im ∧ ofComplex z ∈ e.target} :=
  h.isWeakCurve.isSurfaceCurveOn_param hJ he

omit [CompactSpace X] in
/-- The local behaviour inside, for a simple curve. -/
theorem Strips.IsSimpleCurve.local_cases (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∉ (𝓡∂ 2).boundary X) :
    (∀ᶠ r in 𝓝 q, u r = u q) ∨ (∀ᶠ r in 𝓝[≠] q, u r ≠ u q) ∧
      (∀ N ∈ 𝓝 q, u '' N ∈ 𝓝 (u q)) ∧
      ∀ᶠ r in 𝓝[≠] q, (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 (u r) :=
  h.isWeakCurve.local_cases hJ hq

omit [CompactSpace X] in
/-- Near a point over a point off the curves the surface projection is not constant. -/
theorem Strips.IsSimpleCurve.not_eventually_eq (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
    {q : X} (hq : u q ∉ H.alphaSet ∪ H.betaSet) : ¬∀ᶠ r in 𝓝 q, u r = u q :=
  h.isWeakCurve.not_eventually_eq hJ hq

/-- The fibres of a simple curve off the curves of the diagram are finite. -/
theorem Strips.IsSimpleCurve.finite_fibre (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
    {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) : (u ⁻¹' {a}).Finite :=
  h.isWeakCurve.finite_fibre hJ ha

/-- The regular values of a simple curve. -/
theorem Strips.IsSimpleCurve.eventually_regular_fibre
    (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    ∀ᶠ b in 𝓝[≠] a, ∀ r, u r = b → (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 b :=
  h.isWeakCurve.eventually_regular_fibre hJ ha

namespace CurveLocalDegree

omit hJ [CompactSpace X] [BorderedRiemannSurface X] in
/-- A point of a curve whose image is off the curves of the diagram is interior. -/
theorem notMem_boundary (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : u q ∉ H.alphaSet ∪ H.betaSet) : q ∉ (𝓡∂ 2).boundary X :=
  (Strips.isSimpleCurve_of_isCurve h).notMem_boundary hq

omit [CompactSpace X] in
/-- The local behaviour inside, for an embedded curve. -/
theorem local_cases (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∉ (𝓡∂ 2).boundary X) :
    (∀ᶠ r in 𝓝 q, u r = u q) ∨ (∀ᶠ r in 𝓝[≠] q, u r ≠ u q) ∧
      (∀ N ∈ 𝓝 q, u '' N ∈ 𝓝 (u q)) ∧
      ∀ᶠ r in 𝓝[≠] q, (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 (u r) :=
  (Strips.isSimpleCurve_of_isCurve h).local_cases hJ hq

omit [CompactSpace X] in
/-- Near a point over a point off the curves the surface projection of a curve is not constant. -/
theorem not_eventually_eq (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : u q ∉ H.alphaSet ∪ H.betaSet) : ¬∀ᶠ r in 𝓝 q, u r = u q :=
  (Strips.isSimpleCurve_of_isCurve h).not_eventually_eq hJ hq

/-- The fibres of a curve off the curves of the diagram are finite. -/
theorem finite_fibre (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) : (u ⁻¹' {a}).Finite :=
  (Strips.isSimpleCurve_of_isCurve h).finite_fibre hJ ha

/-- The regular values of a curve. -/
theorem eventually_regular_fibre (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    ∀ᶠ b in 𝓝[≠] a, ∀ r, u r = b → (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 b :=
  (Strips.isSimpleCurve_of_isCurve h).eventually_regular_fibre hJ ha

/-- **Every simple curve has a domain**; it is non-negative, and zero at the points off the curves
that the curve does not meet. -/
theorem exists_isDomain (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v) :
    ∃ n : H.Surface → ℤ, H.IsDomain u n ∧ (∀ a, 0 ≤ n a) ∧
      ∀ a ∉ H.alphaSet ∪ H.betaSet, a ∉ range u → n a = 0 :=
  h.isWeakCurve.exists_isDomain hJ

omit hJ [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] in
/-- **The domain is unique off the curves.** -/
theorem eqOn_of_isDomain {n n' : H.Surface → ℤ} (hn : H.IsDomain u n) (hn' : H.IsDomain u n') :
    EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := by
  intro a ha
  obtain ⟨hc, B, hB, hBn⟩ := hn
  obtain ⟨hc', B', hB', hBn'⟩ := hn'
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a
  have hCc : IsOpen (H.alphaSet ∪ H.betaSet)ᶜ := by
    refine isOpen_compl_iff.2 (IsClosed.union ?_ ?_)
    · exact (isClosed_singleton.union (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed)).union
        (isClosed_iUnion_of_finite fun i =>
          (isCompact_range (H.arc_spec.1 i).1.continuous).isClosed)
    · exact isClosed_iUnion_of_finite fun j =>
        (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  have hR : R ∈ 𝓝 a := hCc.connectedComponentIn.mem_nhds (mem_connectedComponentIn ha)
  obtain ⟨b, hbR, hb⟩ : ∃ b ∈ R, b ∉ B ∪ B' := by
    by_contra hcon
    push Not at hcon
    set φ := chartAt ℂ a
    have hpre : φ.target ∩ φ.symm ⁻¹' R ∈ 𝓝 (φ a) :=
      inter_mem (φ.open_target.mem_nhds (φ.map_source (mem_chart_source ℂ a)))
        ((φ.continuousAt_symm (φ.map_source (mem_chart_source ℂ a))).preimage_mem_nhds
          (by rwa [φ.left_inv (mem_chart_source ℂ a)]))
    have hsub : φ.target ∩ φ.symm ⁻¹' R ⊆ φ '' (B ∪ B') := fun z hz =>
      ⟨φ.symm z, hcon _ hz.2, φ.right_inv hz.1⟩
    have hcount := ((hB.union hB').image φ).mono hsub
    obtain ⟨z, hz, hz'⟩ := (hcount.dense_compl ℝ).inter_open_nonempty _ isOpen_interior
      ⟨_, mem_interior_iff_mem_nhds.2 hpre⟩
    exact hz' (interior_subset hz)
  have hbC : b ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hbR
  rw [← hc a ha b hbR, ← hc' a ha b hbR, hBn b (fun h' => h'.elim hbC fun h'' => hb (Or.inl h'')),
    hBn' b (fun h' => h'.elim hbC fun h'' => hb (Or.inr h''))]

end CurveLocalDegree

end BorderedFloer
