/-
Graphs in the members from figures off the slot lines.
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.PartDiagram
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.OffLines
import Canon.Manifold.Orientation.Euclidean

/-!
# Graphs in the members

The part of a diagram beside straight slot lines is a diagram without free ends.  A bordism that is
read in space by an injective map, an oriented local diffeomorphism over an open part of space,
gets from it a graph without free ends, placed by any oriented embedding of coordinates into that
part.  Such graphs give the vectors of the members in either category.

## Main results

* `FieldTheoryResults.Orbifold.exists_closedPartDiagram`: a separated part of a figure as a closed diagram.
* `FieldTheoryResults.Orbifold.exists_offLinesDiagram`: the part beside slot lines.
* `FieldTheoryResults.Orbifold.exists_graph_of_chart`: a closed diagram in a chart as a graph.
* `FieldTheoryResults.Orbifold.exists_memberGraph`: the graph in a bordism read in space.
* `FieldTheoryResults.Orbifold.exists_slotMemberGraph`: the same for the figure beside slot lines.
-/

open CategoryTheory Set Filter Function RibbonGraphB DGGPR
open SkeinStructure.GraphBasis (IsEndsIn partDiagram figure_partDiagram support_partDiagram_subset)
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **A separated part of a figure is drawn by a diagram without free ends.**  If the figure of a
diagram is a part in a closed subset of the open cube with ribbons that stay in a disjoint closed
set, then the part is the figure of a closed diagram in that subset. -/
theorem exists_closedPartDiagram {D : Diagram A B} {T T' : Figure C} (hD : D.figure = T ⊔ T')
    {K K' : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K) (hK' : IsClosed K') (hKK' : Disjoint K K')
    (hKo : K ⊆ openCube) (hT : LiesIn T K) (hT' : ∀ z ∈ T'.1, z.1 ∈ K') (hT'2 : T'.2 = ∅) :
    ∃ D' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D'.figure = T ∧ D'.support ⊆ K := by
  have hcov : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ K ∪ K' := fun r s hs => by
    have hz : (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
          D.figure.1 :=
      ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hD] at hz
    exact hz.imp (hT.1 _) (hT' _)
  have hside : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      D.strand r s ∈ K → D.strand r t ∈ K := by
    intro r s hs t ht hsK
    by_contra htK
    obtain ⟨u, -, huK, huK'⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
      (hK.preimage (D.strand_contDiff r).continuous)
      (hK'.preimage (D.strand_contDiff r).continuous) (hcov r)
      ⟨s, hs, hsK⟩ ⟨t, ht, (hcov r t ht).resolve_left htK⟩
    exact hKK'.notMem_of_mem_left huK huK'
  have hsquare : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ K := fun c q hq => by
    have hw : ((fun p : unitSquare => D.plaque c p), Arrow.mk (D.colouring.coupon c)) ∈
        D.figure.2 := ⟨c, rfl⟩
    rw [hD] at hw
    refine hT.2 _ (hw.resolve_right fun h => ?_) ⟨q, hq⟩
    rw [hT'2] at h
    exact h
  have hsep : D.Separates K :=
    ⟨fun r s hs => ⟨hside r s hs 0 ⟨le_rfl, zero_le_one⟩,
      hside r 0 ⟨le_rfl, zero_le_one⟩ s hs⟩,
      fun c q hq => iff_of_true (hsquare c q hq)
        (hsquare c _ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)⟩
  have hends : IsEndsIn D K (Boundary.empty : Boundary C) Boundary.empty := by
    refine ⟨fun top a ha => ?_, fun b hb hbK top a _ h => ?_⟩
    · cases top <;> exact (notMem_empty a ha).elim
    · have hl : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
      have := (hKo (hside b.1 0 ⟨le_rfl, zero_le_one⟩ _ hl hbK)).2
      rw [h] at this
      cases top <;> simp [level] at this
  refine ⟨partDiagram D hsep hends, ?_,
    (support_partDiagram_subset hsep hends).trans inter_subset_right⟩
  rw [figure_partDiagram]
  refine Prod.ext (Set.ext fun z => ⟨fun h => ?_, fun hz => ⟨?_, hT.1 z hz⟩⟩)
    (Set.ext fun w => ⟨fun h => ?_, fun hw => ⟨?_, hT.2 w hw⟩⟩)
  · obtain ⟨hz, hzK⟩ := h
    rw [hD] at hz
    exact hz.resolve_right fun hz' => hKK'.notMem_of_mem_left hzK (hT' z hz')
  · rw [hD]
    exact Or.inl hz
  · obtain ⟨hw, -⟩ := h
    rw [hD] at hw
    refine hw.resolve_right fun hw' => ?_
    rw [hT'2] at hw'
    exact hw'
  · rw [hD]
    exact Or.inl hw

/-- **The figure beside slot lines is drawn by a diagram without free ends.** -/
theorem exists_offLinesDiagram {n : ℕ} {a : Fin n → ℝ × ℝ} {σ : ℝ} {col : Fin n → C}
    {D : Diagram A B} {T : Figure C}
    (hD : D.figure = T ⊔ ⨆ j, lineFigure (fun _ => a j) σ (col j)) {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hKo : K ⊆ openCube) (hKa : ∀ p ∈ K, (p.1, p.2.1) ∉ range a)
    (hT : LiesIn T K) :
    ∃ D' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D'.figure = T ∧ D'.support ⊆ K := by
  refine exists_closedPartDiagram hD hK.isClosed
    (K' := (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) ⁻¹' range a)
    ((finite_range a).isClosed.preimage (by fun_prop))
    (disjoint_left.2 fun p hp hp' => hKa p hp hp') hKo hT (fun z hz => ?_) ?_
  · rw [Prod.fst_iSup, iSup_eq_iUnion] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨s, -, x, -, y, -, e, rfl⟩ := hj
    exact ⟨j, rfl⟩
  · rw [Prod.snd_iSup, iSup_eq_iUnion]
    exact iUnion_eq_empty.2 fun j => rfl

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **A closed diagram in a chart is a graph without free ends.** -/
theorem exists_graph_of_chart (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hDU : D.support ⊆ U) {χ : ℝ × ℝ × ℝ → W.carrier}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hor : ∀ p ∈ U, Manifold.Orientation.PreservesAt
        ( (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)) W.orientation χ p) :
    ∃ G : CobordismGraph (S := S) (S' := S') W,
      G.figure = Figure.image (𝓡∂ (2 + 1)) χ D.figure ∧
        ∀ h, ∀ p ∈ G.nhd, G.chart h p ∈ χ '' U := by
  let G : CobordismGraph (S := S) (S' := S') W :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := D
      nhd := U
      chart := fun _ => χ
      isOpen_nhd := hU
      support_subset_nhd := inter_subset_left.trans hDU
      contMDiffOn_chart := fun _ => hχ
      injOn_chart := fun _ => hinj
      preservesAt_chart := fun _ => hor
      bottom_end := fun a ha => (notMem_empty a ha).elim
      marks_bottom := fun p hp => by rw [hS] at hp; exact (notMem_empty p hp).elim
      top_end := fun a ha => (notMem_empty a ha).elim
      marks_top := fun p hp => by rw [hS'] at hp; exact (notMem_empty p hp).elim }
  have hmem : ∀ z ∈ D.figure.1, z.1 ∈ D.support := fun z hz => by
    rw [D.support_eq_figure]
    exact Or.inl ⟨z, hz, rfl⟩
  refine ⟨G, Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_), fun _ p hp => ⟨p, hp, rfl⟩⟩
  · rw [CobordismGraph.mem_figure_fst_iff]
    constructor
    · rintro ⟨-, w, hw, -, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w.1, hDU (hmem w hw)⟩, w, hw,
        support_subset_openCube_of_pts_eq_empty D rfl rfl (hmem w hw), rfl⟩
  · rw [CobordismGraph.mem_figure_snd_iff]
    refine ⟨fun h => h.choose_spec, fun ⟨w, hw, h⟩ =>
      ⟨⟨w.1 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, hDU ?_⟩, w, hw, h⟩⟩
    rw [D.support_eq_figure]
    exact Or.inr (mem_biUnion hw ⟨_, rfl⟩)

/-- **A figure gives a graph in a bordism read in space.**  If `ι` reads `W` in space and is an
oriented local diffeomorphism over the open set `O`, and `h` embeds the neighbourhood `U` of a
closed diagram into `O`, then there is a graph in `W` whose image under every map of `W` that
extends along `ι` to space is the image of the diagram by the extension and `h`. -/
theorem exists_memberGraph (hS : S.marks = ∅) (hS' : S'.marks = ∅) [Nonempty W.carrier]
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3)} (hι : Injective ι)
        {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hOι : O ⊆ range ι)
    (hloc : ∀ w, ι w ∈ O → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ ι w ∧
      W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) ι w)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hDU : D.support ⊆ U) {h : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ h U) (hinj : InjOn h U) (hhO : MapsTo h U O)
    (hor : ∀ p ∈ U,
      Manifold.Orientation.PreservesAt ( (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
          spaceOrientation)) (Manifold.Orientation.euclidean 3) h p) :
    ∃ G : CobordismGraph (S := S) (S' := S') W,
      (∀ hn, ∀ p ∈ G.nhd, ι (G.chart hn p) ∈ h '' U) ∧
      G.figure = Figure.image (𝓡∂ (2 + 1)) (invFun ι ∘ h) D.figure ∧
      ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
        (j : W.carrier → X) (e : EuclideanSpace ℝ (Fin 3) → X), MDifferentiable (𝓡∂ (2 + 1))
            (𝓡∂ (2 + 1)) j →
          e ∘ ι = j → G.figure.map j = Figure.image (𝓡∂ (2 + 1)) (e ∘ h) D.figure := by
  have hιi : ∀ x ∈ O, ι (invFun ι x) = x := fun x hx => invFun_eq (hOι hx)
  have hsm : ContMDiffOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ (invFun ι) O := by
    intro x hx
    have e := hιi x hx
    have hd := (hloc (invFun ι x) (e.symm ▸ hx)).1
    have hs := hd.localInverse_mem_source
    rw [e] at hs
    have hi := hd.localInverse_isLocalDiffeomorphAt.contMDiffAt
    rw [e] at hi
    refine (hi.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hd.localInverse.open_source.mem_nhds hs] with q hq
    rw [← hd.localInverse_right_inv hq, leftInverse_invFun hι _, hd.localInverse_right_inv hq]
  have hpres : ∀ x ∈ O,
      (Manifold.Orientation.euclidean 3).PreservesAt W.orientation (invFun ι) x := by
    intro x hx
    have hd := hloc (invFun ι x) ((hιi x hx).symm ▸ hx)
    refine Manifold.Orientation.PreservesAt.of_comp_left hd.2 ?_
      (hd.1.mdifferentiableAt (by simp))
      ((hsm.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
    refine (Manifold.Orientation.preservesAt_id _ x).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hx] with q hq
    exact (hιi q hq).symm
  have hd₁ : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) h p := fun p hp =>
    (hh.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd₂ : ∀ p ∈ U, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) (invFun ι) (h p) := fun p hp =>
    (hsm.contMDiffAt (hO.mem_nhds (hhO hp))).mdifferentiableAt (by simp)
  obtain ⟨G, hG, hGU⟩ := exists_graph_of_chart (W := W) hS hS' D hU hDU
    (χ := invFun ι ∘ h) (hsm.comp hh hhO)
    (fun p hp q hq e => hinj hp hq (by
      rw [← hιi _ (hhO hp), ← hιi _ (hhO hq)]
      exact congrArg ι e))
    fun p hp => (hpres _ (hhO hp)).comp (hor p hp) (hd₂ p hp) (hd₁ p hp)
  refine ⟨G, fun hn p hp => ?_, hG, ?_⟩
  · obtain ⟨q, hq, e⟩ := hGU hn p hp
    rw [← e]
    exact ⟨q, hq, (hιi _ (hhO hq)).symm⟩
  intro X _ _ j e hj he
  have hsup : ∀ z ∈ D.figure.1, z.1 ∈ U := fun z hz => hDU (by
    rw [D.support_eq_figure]
    exact Or.inl ⟨z, hz, rfl⟩)
  have heq : ∀ p ∈ U, (j ∘ invFun ι ∘ h) p = (e ∘ h) p := fun p hp => by
    rw [← he]
    simp [hιi _ (hhO hp)]
  rw [hG, BordismFigure.map]
  refine (Figure.image_comp (invFun ι ∘ h) j D.figure (fun z hz => ?_)
    fun z _ => hj _).symm.trans ?_
  · exact (hd₂ _ (hsup z hz)).comp z.1 (hd₁ _ (hsup z hz))
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun v => exists_congr fun w =>
    and_congr_right fun hw => and_congr_right fun _ => ?_)
  · refine Sigma.ext (heq _ (hsup z hz)) (heq_of_eq ?_)
    simp only
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := j ∘ invFun ι ∘ h) (f := e ∘ h)
      (eventuallyEq_of_mem (hU.mem_nhds (hsup z hz)) heq)]
    rfl
  · rw [show (j ∘ invFun ι ∘ h) ∘ w.1 = (e ∘ h) ∘ w.1 from funext fun q => heq _ (hDU (by
      rw [D.support_eq_figure]
      exact Or.inr (mem_biUnion hw ⟨q, rfl⟩)))]

/-- **The figure beside slot lines gives a graph in a member.**  A figure in a compact part of the
open cube off the slot lines, completed by these lines to a diagram, is carried by `h` into the
part read in space, with any map of the member that extends to space. -/
theorem exists_slotMemberGraph (hS : S.marks = ∅) (hS' : S'.marks = ∅) [Nonempty W.carrier]
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3)} (hι : Injective ι)
        {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hOι : O ⊆ range ι)
    (hloc : ∀ w, ι w ∈ O → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ ι w ∧
      W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) ι w)
    {n : ℕ} {a : Fin n → ℝ × ℝ} {σ : ℝ} {col : Fin n → C} {D : Diagram A B} {T : Figure C}
    (hD : D.figure = T ⊔ ⨆ j, lineFigure (fun _ => a j) σ (col j)) {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hKo : K ⊆ openCube) (hKa : ∀ p ∈ K, (p.1, p.2.1) ∉ range a)
    (hT : LiesIn T K) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hKU : K ⊆ U)
    {h : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ h U)
        (hinj : InjOn h U)
    (hhO : MapsTo h U O) (hor : ∀ p ∈ U,
      Manifold.Orientation.PreservesAt ( (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
          spaceOrientation)) (Manifold.Orientation.euclidean 3) h p) :
    ∃ G : CobordismGraph (S := S) (S' := S') W,
      (∀ hn, ∀ p ∈ G.nhd, ι (G.chart hn p) ∈ h '' U) ∧
      G.figure = Figure.image (𝓡∂ (2 + 1)) (invFun ι ∘ h) T ∧
      ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
        (j : W.carrier → X) (e : EuclideanSpace ℝ (Fin 3) → X), MDifferentiable (𝓡∂ (2 + 1))
            (𝓡∂ (2 + 1)) j →
          e ∘ ι = j → G.figure.map j = Figure.image (𝓡∂ (2 + 1)) (e ∘ h) T := by
  obtain ⟨D', hfig, hDK⟩ := exists_offLinesDiagram hD hK hKo hKa hT
  subst hfig
  exact exists_memberGraph hS hS' hι hO hOι hloc D' hU (hDK.trans hKU) hh hinj hhO hor

end FieldTheoryResults.Orbifold

end
