/-
The germs of a ribbon graph at the marked points of one end.
-/
import Canon.Lemmas.CGP.FigureSeam
import Canon.Lemmas.CGP.GluingExists.Ends

/-!
# The germs of a graph at an end

The marked points of an end of a bordism correspond to the points of a face of the drawing; at
each of them there is a germ, and a small part of the collar meets the graph over the marked
points only.

## Main results

* `CGP.GluingExists.exists_topGerms`, `CGP.GluingExists.exists_bottomGerms`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP.GluingExists

variable {r : ℕ} [NeZero r] {F F' : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {A B : Boundary (WeightModuleB r)}

/-- What is known of the germ at a marked point. -/
def IsGoodGerm (D : Diagram A B) {c : EuclideanHalfSpace 1 × F.carrier → X}
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (G : FaceGerm c N φ top a p) (ε : ℝ) : Prop :=
  (∃ z ∈ nearLevel top G.width, ε < G.height z) ∧
  (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ nearLevel top G.width,
    D.strand ρ s = (a.1.1, a.1.2, z) → D.IsVerticalAt top ρ s) ∧
  (∀ z ∈ nearLevel top G.width, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1, D.strand ρ s = (a.1.1, a.1.2, z)) ∧
  ∀ i, ∀ q ∈ unitSquare, ∀ z ∈ nearLevel top G.width, D.plaque i q ≠ (a.1.1, a.1.2, z)

/-- **The germs at the marked points of a face.** -/
theorem exists_markedGerms [T2Space X] (D : Diagram A B) (top : Bool)
    {c : EuclideanHalfSpace 1 × F.carrier → X} {c' : EuclideanHalfSpace 1 × F'.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Function.Injective c) (hdisj : Disjoint (range c) (range c'))
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} (hN : IsOpen N)
    (hsub : D.support ∩ openCube ⊆ N) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    (hφi : InjOn φ N) (hne : ∀ z ∈ N, ∀ y, φ z ≠ c (halfLineMk 0, y))
    {P : Set (MarkedPoint r F)} (hP : P.Finite) (hPinj : InjOn MarkedPoint.pt P)
    (hpts : ∀ a ∈ (if top then B else A).pts, ∃ p ∈ P, IsProductEnd c N φ top a p)
    (hmarks : ∀ p ∈ P, ∃ a ∈ (if top then B else A).pts, IsProductEnd c N φ top a p)
    (hpts' : ∀ a ∈ (if !top then B else A).pts, ∃ q, IsProductEnd c' N φ (!top) a q) :
    ∃ ε > (0 : ℝ), ∃ a : ↥P → (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool,
      range a = (if top then B else A).pts ∧ Function.Injective a ∧
      (∀ i, (a i).2.2.1 = i.1.colour ∧ (a i).2.2.2 = i.1.positive) ∧
      (∀ i, ∃ G : FaceGerm c N φ top (a i) i.1, IsGoodGerm D G ε) ∧
      ∀ x ∈ D.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ ε → φ x = c q →
        ∃ i : ↥P, q.2 = i.1.pt := by
  obtain ⟨ε, hε, hG, hnear⟩ :=
    exists_faceGerms D top hc hinj hdisj hN hsub hφ hφd hφi hne hP hpts hpts'
  choose a ha hend using fun i : ↥P => hmarks i.1 i.2
  have hgerm := fun i => hG (a i) (ha i) i.1 i.2 (hend i)
  refine ⟨ε, hε, a, ?_, fun i j e => ?_, fun i => ⟨(hend i).1, (hend i).2.1⟩,
    fun i => ?_, fun x hx q hq e => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 ha) fun b hb => ?_
    obtain ⟨p, hp, hbp⟩ := hpts b hb
    obtain ⟨G, -⟩ := hgerm ⟨p, hp⟩
    obtain ⟨H, -⟩ := hG b hb p hp hbp
    exact ⟨⟨p, hp⟩, (if top then B else A).position_injective _ (ha _) _ hb
      (G.position_eq hφi H rfl)⟩
  · obtain ⟨G, -⟩ := hgerm i
    obtain ⟨H, -⟩ := hgerm j
    exact Subtype.ext (hPinj i.2 j.2 (G.pt_eq hinj H (congrArg Prod.fst e)))
  · obtain ⟨G, hG⟩ := hgerm i
    exact ⟨G, hG⟩
  · obtain ⟨b, -, p, hp, -, e'⟩ := hnear x hx q hq e
    exact ⟨⟨p, hp⟩, e'⟩

variable {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- **The germs of a graph at its outgoing end.** -/
theorem exists_topGerms (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ ε > (0 : ℝ), ∃ a : ↥S'.marks → (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool,
      range a = T.top.pts ∧ Function.Injective a ∧
      (∀ i, (a i).2.2.1 = i.1.colour ∧ (a i).2.2.2 = i.1.positive) ∧
      (∀ i, ∃ (h : T.nhd.Nonempty) (G : FaceGerm W.outCollar T.nhd (T.chart h) true (a i) i.1),
        IsGoodGerm T.diagram G ε) ∧
      ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ ε →
        T.chart h x = W.outCollar q → ∃ i : ↥S'.marks, q.2 = i.1.pt := by
  by_cases h : T.nhd.Nonempty
  · obtain ⟨ε, hε, a, h1, h2, h3, h4, h5⟩ := exists_markedGerms (P := S'.marks)
      (c' := W.inCollar) T.diagram true W.isLocalDiffeomorph_outCollar W.injective_outCollar
      W.disjoint_range.symm T.isOpen_nhd T.support_subset_nhd (T.contMDiffOn_chart h)
      (fun z hz => (T.bijective_mfderiv_chart h hz).injective) (T.injOn_chart h)
      (fun z hz => T.chart_ne_outEnd h hz) S'.finite_marks S'.injOn_pt
      (fun b hb => by obtain ⟨p, hp, _, e⟩ := T.top_end b hb; exact ⟨p, hp, e⟩)
      (fun p hp => by obtain ⟨b, hb, _, e⟩ := T.marks_top p hp; exact ⟨b, hb, e⟩)
      (fun b hb => by obtain ⟨p, _, _, e⟩ := T.bottom_end b hb; exact ⟨p, e⟩)
    exact ⟨ε, hε, a, h1, h2, h3, fun i => ⟨h, h4 i⟩, fun _ => h5⟩
  · have hno : ∀ i : ↥S'.marks, False := fun i => by
      obtain ⟨_, _, h', -⟩ := T.marks_top i.1 i.2
      exact h h'
    refine ⟨1, one_pos, fun i => (hno i).elim, ?_, fun i => (hno i).elim,
      fun i => (hno i).elim, fun i => (hno i).elim, fun h' => absurd h' h⟩
    refine Subset.antisymm (range_subset_iff.2 fun i => (hno i).elim) fun b hb => ?_
    obtain ⟨_, _, h', -⟩ := T.top_end b hb
    exact absurd h' h

/-- **The germs of a graph at its incoming end.** -/
theorem exists_bottomGerms (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ ε > (0 : ℝ), ∃ a : ↥S.marks → (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool,
      range a = T.bottom.pts ∧ Function.Injective a ∧
      (∀ i, (a i).2.2.1 = i.1.colour ∧ (a i).2.2.2 = i.1.positive) ∧
      (∀ i, ∃ (h : T.nhd.Nonempty) (G : FaceGerm W.inCollar T.nhd (T.chart h) false (a i) i.1),
        IsGoodGerm T.diagram G ε) ∧
      ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ ε →
        T.chart h x = W.inCollar q → ∃ i : ↥S.marks, q.2 = i.1.pt := by
  by_cases h : T.nhd.Nonempty
  · obtain ⟨ε, hε, a, h1, h2, h3, h4, h5⟩ := exists_markedGerms (P := S.marks)
      (c' := W.outCollar) T.diagram false W.isLocalDiffeomorph_inCollar W.injective_inCollar
      W.disjoint_range T.isOpen_nhd T.support_subset_nhd (T.contMDiffOn_chart h)
      (fun z hz => (T.bijective_mfderiv_chart h hz).injective) (T.injOn_chart h)
      (fun z hz => T.chart_ne_inEnd h hz) S.finite_marks S.injOn_pt
      (fun b hb => by obtain ⟨p, hp, _, e⟩ := T.bottom_end b hb; exact ⟨p, hp, e⟩)
      (fun p hp => by obtain ⟨b, hb, _, e⟩ := T.marks_bottom p hp; exact ⟨b, hb, e⟩)
      (fun b hb => by obtain ⟨p, _, _, e⟩ := T.top_end b hb; exact ⟨p, e⟩)
    exact ⟨ε, hε, a, h1, h2, h3, fun i => ⟨h, h4 i⟩, fun _ => h5⟩
  · have hno : ∀ i : ↥S.marks, False := fun i => by
      obtain ⟨_, _, h', -⟩ := T.marks_bottom i.1 i.2
      exact h h'
    refine ⟨1, one_pos, fun i => (hno i).elim, ?_, fun i => (hno i).elim,
      fun i => (hno i).elim, fun i => (hno i).elim, fun h' => absurd h' h⟩
    refine Subset.antisymm (range_subset_iff.2 fun i => (hno i).elim) fun b hb => ?_
    obtain ⟨_, _, h', -⟩ := T.bottom_end b hb
    exact absurd h' h

end CGP.GluingExists
