/-
A larger graph pushed off the link and bands of a presentation.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Bands
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.PushBands
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.PushBox
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# A larger graph on the link of a presentation

Let a graph on the manifold of a presented closed filling contain the boxes of the filling's
graph.  An isotopy that fixes a neighbourhood of these boxes moves the other boxes into the part
reached from space and there away from the strands of the link, page by page.  So the larger graph
lifts to space along the same link, the old boxes where they are drawn, off the drawn bands.

## Main definitions

* `ShortProofs.SurgeryHQFT.BoxInclusion`: a graph with the boxes of a filling among its own.
* `ShortProofs.SurgeryHQFT.PushedLift`: the isotopy, with its lift `PushedLift.lift` and bands
  `PushedLift.bands`.

## Main results

* `ShortProofs.SurgeryHQFT.nonempty_pushedLift`: it exists.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- Distances along one page are those of space. -/
theorem dist_spacePoint {n : ℕ} (p q : ℂ) (θ : ℝ) :
    dist (spacePoint n p θ) (spacePoint n q θ) = ‖p - q‖ := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Complex.norm_def]
  congr 1
  simp [Fin.sum_univ_three, spacePoint, Braid.ClosedBraid.pagePos, Braid.ClosedBraid.cyl,
    Complex.normSq_apply]
  linear_combination (p.re - q.re) ^ 2 * Real.cos_sq_add_sin_sq θ

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- A graph on the manifold of a filling with the boxes of the filling's graph among its own. -/
structure BoxInclusion (P : Filling S φ) (Γ : RibbonGraph P.bare.toCobordism) where
  /-- The coupon that is a given coupon of the filling. -/
  index : Fin P.graph.coupons → Fin Γ.coupons
  index_injective : Function.Injective index
  size_eq : ∀ c, P.graph.size c = Γ.size (index c)
  perm_eq : ∀ a : P.graph.Arc, Γ.perm ⟨index a.1, Fin.cast (size_eq a.1) a.2⟩ =
    ⟨index (P.graph.perm a).1, Fin.cast (size_eq _) (P.graph.perm a).2⟩
  coupon_eq : ∀ c, ∀ q ∈ box, Γ.coupon (index c) q = P.graph.coupon c q
  arc_eq : ∀ a : P.graph.Arc, ∀ q ∈ box,
    Γ.arc ⟨index a.1, Fin.cast (size_eq a.1) a.2⟩ q = P.graph.arc a q

namespace BoxInclusion

variable {Γ : RibbonGraph P.bare.toCobordism} (ι : BoxInclusion P Γ)

/-- The arc that is a given arc of the filling. -/
def arcIndex (a : P.graph.Arc) : Γ.Arc :=
  ⟨ι.index a.1, Fin.cast (ι.size_eq a.1) a.2⟩

/-- An arc at an old coupon is an old arc. -/
theorem exists_arcIndex_eq {a : Γ.Arc} (h : a.1 ∈ range ι.index) : ∃ a₀, ι.arcIndex a₀ = a := by
  obtain ⟨c, i⟩ := a
  obtain ⟨c₀, rfl⟩ := h
  exact ⟨⟨c₀, Fin.cast (ι.size_eq c₀).symm i⟩, rfl⟩

/-- An arc from a new coupon ends at a new coupon. -/
theorem perm_fst_notMem {a : Γ.Arc} (h : a.1 ∉ range ι.index) :
    (Γ.perm a).1 ∉ range ι.index := fun h' => by
  obtain ⟨b, hb⟩ := ι.exists_arcIndex_eq h'
  obtain ⟨b', rfl⟩ := P.graph.perm.surjective b
  refine h ⟨b'.1, congrArg Sigma.fst (Γ.perm.injective (?_ : Γ.perm (ι.arcIndex b') = Γ.perm a))⟩
  exact (ι.perm_eq b').trans hb

end BoxInclusion

/-- The boxes of the graph of a filling. -/
def graphBoxes (P : Filling S φ) : Set P.bare.W :=
  (⋃ c, P.graph.coupon c '' box) ∪ ⋃ a, P.graph.arc a '' box

/-- The boxes of a filling are compact. -/
theorem isCompact_graphBoxes (P : Filling S φ) : IsCompact (graphBoxes P) := by
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hb : ∀ e : ℝ × ℝ × ℝ → P.bare.W, IsBoxEmbedding P.bare.toCobordism e →
      IsCompact (e '' box) := fun e he => by
    obtain ⟨U, -, hbU, hs, -⟩ := he
    exact hbox.image_of_continuousOn (hs.continuousOn.mono hbU)
  exact (isCompact_iUnion fun c => hb _ (P.graph.isBoxEmbedding_coupon c)).union
    (isCompact_iUnion fun a => hb _ (P.graph.isBoxEmbedding_arc a))

/-- The new boxes keep apart from the old ones. -/
theorem BoxInclusion.disjoint_graphBoxes {Γ : RibbonGraph P.bare.toCobordism}
    (ι : BoxInclusion P Γ) :
    (∀ c ∉ range ι.index, Disjoint (Γ.coupon c '' box) (graphBoxes P)) ∧
      ∀ a : Γ.Arc, a.1 ∉ range ι.index → Disjoint (Γ.arc a '' box) (graphBoxes P) := by
  refine ⟨fun c hc => disjoint_left.2 ?_, fun a ha => disjoint_left.2 ?_⟩ <;>
    rintro _ ⟨q, hq, rfl⟩ hmem <;> rcases hmem with hm | hm <;>
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
  · rw [← ι.coupon_eq i p hp] at e
    exact (Γ.coupon_disjoint (ι.index i) c fun h => hc ⟨i, h⟩).notMem_of_mem_left
      (mem_image_of_mem _ hp) (e ▸ mem_image_of_mem _ hq)
  · rw [← ι.arc_eq i p hp] at e
    rcases Γ.arc_coupon _ _ p hp q hq e with ⟨-, h⟩ | ⟨-, h⟩
    · exact hc ⟨_, h.symm⟩
    · rw [ι.perm_eq] at h
      exact hc ⟨_, h.symm⟩
  · rw [← ι.coupon_eq i p hp] at e
    rcases Γ.arc_coupon _ _ q hq p hp e.symm with ⟨-, h⟩ | ⟨-, h⟩
    · exact ha ⟨i, h⟩
    · exact ι.perm_fst_notMem ha ⟨i, h⟩
  · rw [← ι.arc_eq i p hp] at e
    exact (Γ.arc_disjoint (ι.arcIndex i) a fun h =>
      ha ⟨i.1, congrArg Sigma.fst h⟩).notMem_of_mem_left
      (mem_image_of_mem _ hp) (e ▸ mem_image_of_mem _ hq)

variable (Q : SurgeryPresentation P) {Γ : RibbonGraph P.bare.toCobordism}

/-- An isotopy that fixes a neighbourhood of the boxes of a filling and moves a larger graph into
the part reached from space, at distance `2 / 5` or more from the strands of the link. -/
structure PushedLift (ι : BoxInclusion P Γ) where
  /-- The end of the isotopy. -/
  push : P.bare.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P.bare.W
  isPush : Manifold.IsPush P.bare.orientation.toOrientation (graphBoxes P)ᶜ push
  coupon_apart : ∀ c, ∀ q ∈ box, ∃ v, IsApartFrom Q (2 / 5) v ∧
    spaceSurgery Q v = push (Γ.coupon c q)
  arc_apart : ∀ a, ∀ q ∈ box, ∃ v, IsApartFrom Q (2 / 5) v ∧
    spaceSurgery Q v = push (Γ.arc a q)

/-- The points of the drawn boxes of a presentation. -/
def drawnBoxes : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ c, drawnCoupon Q.slots (P.firstSlot Q.segments c) (P.graph.size c) '' box) ∪
    ⋃ a, drawnArc Q.word (Q.slot a) (Q.turns a) '' box

/-- The drawn boxes go onto the boxes of the filling and keep apart from the link. -/
theorem exists_drawn_of_mem_graphBoxes {y : P.bare.W} (hy : y ∈ graphBoxes P) :
    ∃ v ∈ drawnBoxes Q, IsApartFrom Q (1 / 2) v ∧ spaceSurgery Q v = y := by
  rcases hy with hm | hm <;> obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hm
  · exact ⟨_, Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩), isApartFrom_drawnCoupon Q i hq,
      (Q.coupon_eq i q hq).symm⟩
  · exact ⟨_, Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩), isApartFrom_drawnArc Q i hq,
      (Q.arc_eq i q hq).symm⟩

/-- The punctured tubes about the link keep off the drawn boxes. -/
theorem notMem_strandTubes_of_mem_drawnBoxes {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ drawnBoxes Q) : v ∉ strandTubes Q.word (linkSlots Q) := by
  rcases hv with hm | hm <;> obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hm
  · exact (isApartFrom_drawnCoupon Q i hq).notMem_strandTubes
  · exact (isApartFrom_drawnArc Q i hq).notMem_strandTubes

/-- **A larger graph is pushed off the link and its bands.** -/
theorem nonempty_pushedLift (h : IsEmpty P.surface.M) (ι : BoxInclusion P Γ) :
    Nonempty (PushedLift Q ι) := by
  classical
  set o := P.bare.orientation.toOrientation
  set A := offLink Q
  set F := spaceSurgery Q
  set K := graphBoxes P
  have hFA : IsOpen (F '' A) := isOpen_image_spaceSurgery Q h
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hold : ∀ y ∈ K, ∃ v ∈ drawnBoxes Q, IsApartFrom Q (1 / 2) v ∧ F v = y := fun y hy =>
    exists_drawn_of_mem_graphBoxes Q hy
  -- into the part reached from space
  obtain ⟨γ, hγ, hZγ⟩ := exists_curves_spaceSurgery Q
  obtain ⟨hKc, hKa⟩ := ι.disjoint_graphBoxes
  set J : Finset (Fin Γ.coupons) := Finset.univ.filter fun c => c ∉ range ι.index
  have hJ : ∀ c, c ∈ J ↔ c ∉ range ι.index := fun c => by simp [J]
  obtain ⟨Φ₀, hΦ₀, hΦc, hΦa⟩ := exists_isPush_graph_avoid Γ J
    (fun a ha => (hJ _).2 (ι.perm_fst_notMem ((hJ _).1 ha))) (isCompact_graphBoxes P).isClosed
    (fun c hc => hKc c ((hJ c).1 hc)) (fun a ha => hKa a ((hJ _).1 ha)) hFA.isClosed_compl hγ hZγ
  -- the new boxes lifted
  set JA : Finset Γ.Arc := Finset.univ.filter fun a => a.1 ∈ J
  have hJA : ∀ a, a ∈ JA ↔ a.1 ∈ J := fun a => by simp [JA]
  set M : Set P.bare.W :=
    (⋃ c ∈ J, (fun q => Φ₀ (Γ.coupon c q)) '' box) ∪
      ⋃ a ∈ JA, (fun q => Φ₀ (Γ.arc a q)) '' box with hMdef
  have hb : ∀ e : ℝ × ℝ × ℝ → P.bare.W, IsBoxEmbedding P.bare.toCobordism e →
      IsCompact ((fun q => Φ₀ (e q)) '' box) := fun e he => by
    obtain ⟨U, -, hbU, hs, -⟩ := he
    exact hbox.image_of_continuousOn (Φ₀.continuous.comp_continuousOn
      (hs.continuousOn.mono hbU))
  have hMc : IsCompact M :=
    (J.isCompact_biUnion fun c _ => hb _ (Γ.isBoxEmbedding_coupon c)).union
      (JA.isCompact_biUnion fun a _ => hb _ (Γ.isBoxEmbedding_arc a))
  have hM : ∀ y ∈ M, y ∈ F '' A ∧ y ∉ K := by
    rintro y (hm | hm) <;> obtain ⟨i, hi, q, hq, rfl⟩ := mem_iUnion₂.1 hm
    · exact ⟨not_notMem.1 (hΦc i hi q hq), (hΦ₀.mem_iff _).2
        ((hKc i ((hJ _).1 hi)).notMem_of_mem_left (mem_image_of_mem _ hq))⟩
    · exact ⟨not_notMem.1 (hΦa i ((hJA i).1 hi) q hq), (hΦ₀.mem_iff _).2
        ((hKa i ((hJ _).1 ((hJA i).1 hi))).notMem_of_mem_left (mem_image_of_mem _ hq))⟩
  set N : Set (EuclideanSpace ℝ (Fin 3)) := invFunOn F A '' M
  have hNc : IsCompact N := hMc.image_of_continuousOn
    ((continuousOn_invFunOn_spaceSurgery Q h).mono fun y hy => (hM y hy).1)
  have hNA : N ⊆ A := by
    rintro _ ⟨y, hy, rfl⟩
    exact invFunOn_mem (hM y hy).1
  obtain ⟨δ, hδ, hδA⟩ := hNc.exists_cthickening_subset_open (isOpen_offLink Q) hNA
  have hNδ : ∀ v ∈ N, IsApartFrom Q δ v := fun v hv p θ i hi e => le_of_not_gt fun hlt => by
    obtain ⟨c, s, hs⟩ := exists_link_eq Q hi θ
    refine hδA (Metric.mem_cthickening_of_dist_le _ v δ _ hv ?_) c s hs
    rw [e, dist_comm, dist_spacePoint]
    exact hlt.le
  -- away from the strands
  obtain ⟨Θ, hΘ, hΘδ⟩ := exists_strandStretch Q.word (zpow_mem_linkSlots Q) hδ
  have hdc : IsCompact (drawnBoxes Q) :=
    (isCompact_iUnion fun c => hbox.image (contDiff_drawnCoupon _ _ _).continuous).union
      (isCompact_iUnion fun a => hbox.image (Exact.contDiff_drawnArc _ _ _).continuous)
  set W := A ∩ (drawnBoxes Q)ᶜ
  have hW : IsOpen W := (isOpen_offLink Q).inter hdc.isClosed.isOpen_compl
  have hΘW : Manifold.IsSupportedFamily W Θ := hΘ.mono fun v hv =>
    ⟨strandTubes_subset_offLink Q hv,
      fun hm => notMem_strandTubes_of_mem_drawnBoxes Q hm hv⟩
  obtain ⟨Φ₁, hΦ₁, hΦq⟩ := hΘW.exists_isPush (o := o) _ hW
    (fun z hz => (spaceSurgery_localDiffeomorph Q h hz.1).1.contMDiffAt.contMDiffWithinAt)
    (fun z hz => (spaceSurgery_localDiffeomorph Q h hz.1).2)
    ((injOn_spaceSurgery Q).mono inter_subset_left)
  have hΦ₁K : Manifold.IsPush o Kᶜ Φ₁ := hΦ₁.mono <| by
    rintro _ ⟨z, hz, rfl⟩ hK
    obtain ⟨v, hv, hva, e⟩ := hold _ hK
    exact hz.2 (injOn_spaceSurgery Q (hva.mem_offLink Q (by norm_num)) hz.1 e ▸ hv)
  have hkeep : ∀ y ∈ K, ∃ v, IsApartFrom Q (2 / 5) v ∧ F v = Φ₁ (Φ₀ y) := fun y hy => by
    obtain ⟨v, -, hva, e⟩ := hold y hy
    refine ⟨v, fun p θ i hi e' => le_trans (by norm_num) (hva p θ i hi e'), ?_⟩
    rw [hΦ₀.eq_of_notMem (notMem_compl_iff.2 hy), hΦ₁K.eq_of_notMem (notMem_compl_iff.2 hy), e]
  have hmove : ∀ y ∈ M, ∃ v, IsApartFrom Q (2 / 5) v ∧ F v = Φ₁ y := fun y hy => by
    have hvA : invFunOn F A y ∈ A := invFunOn_mem (hM y hy).1
    have hvy : F (invFunOn F A y) = y := invFunOn_eq (hM y hy).1
    have hvW : invFunOn F A y ∈ W := ⟨hvA, fun hm => (hM y hy).2 <| by
      rcases hm with hm | hm <;> obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hm
      · exact Or.inl (mem_iUnion.2 ⟨i, q, hq, (Q.coupon_eq i q hq).trans
          ((congrArg F e).trans hvy)⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, q, hq, (Q.arc_eq i q hq).trans
          ((congrArg F e).trans hvy)⟩)⟩
    refine ⟨Θ 1 (invFunOn F A y), hΘδ _ (hNδ _ (mem_image_of_mem _ hy)), ?_⟩
    exact (hΦq _ hvW).symm.trans (congrArg Φ₁ hvy)
  refine ⟨⟨Φ₀.trans Φ₁, hΦ₀.trans hΦ₁K, fun c q hq => ?_, fun a q hq => ?_⟩⟩
  · by_cases hc : c ∈ range ι.index
    · obtain ⟨c₀, rfl⟩ := hc
      exact hkeep _ (Or.inl (mem_iUnion.2 ⟨c₀, q, hq, (ι.coupon_eq c₀ q hq).symm⟩))
    · exact hmove _ (Or.inl (mem_iUnion₂.2 ⟨c, (hJ c).2 hc, q, hq, rfl⟩))
  · by_cases ha : a.1 ∈ range ι.index
    · obtain ⟨a₀, rfl⟩ := ι.exists_arcIndex_eq ha
      exact hkeep _ (Or.inr (mem_iUnion.2 ⟨a₀, q, hq, (ι.arc_eq a₀ q hq).symm⟩))
    · exact hmove _ (Or.inr (mem_iUnion₂.2 ⟨a, (hJA a).2 ((hJ a.1).2 ha), q, hq, rfl⟩))

namespace PushedLift

variable {Q} {ι : BoxInclusion P Γ} (L : PushedLift Q ι)

/-- The lift of a moved point keeps apart from the link. -/
theorem isApartFrom_spaceLift {g : ℝ × ℝ × ℝ → P.bare.W} {q : ℝ × ℝ × ℝ}
    (hg : ∃ v, IsApartFrom Q (2 / 5) v ∧ spaceSurgery Q v = L.push (g q)) :
    IsApartFrom Q (2 / 5) (spaceLift Q (fun q => L.push (g q)) q) := by
  obtain ⟨v, hv, e⟩ := hg
  rwa [spaceLift_eq Q (g := fun q => L.push (g q)) (hv.mem_offLink Q (by norm_num)) e]

/-- The isotopy fixes the boxes of the filling. -/
theorem push_eq {y : P.bare.W} (hy : y ∈ graphBoxes P) : L.push y = y :=
  L.isPush.eq_of_notMem (notMem_compl_iff.2 hy)

/-- The lift of an old coupon is the drawn one. -/
theorem spaceLift_coupon (c : Fin P.graph.coupons) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    spaceLift Q (fun q => L.push (Γ.coupon (ι.index c) q)) q =
      drawnCoupon Q.slots (P.firstSlot Q.segments c) (P.graph.size c) q :=
  spaceLift_eq Q ((isApartFrom_drawnCoupon Q c hq).mem_offLink Q (by norm_num)) <| by
    rw [ι.coupon_eq c q hq, L.push_eq (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))]
    exact (Q.coupon_eq c q hq).symm

/-- The lift of an old arc is the drawn one. -/
theorem spaceLift_arc (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    spaceLift Q (fun q => L.push (Γ.arc (ι.arcIndex a) q)) q =
      drawnArc Q.word (Q.slot a) (Q.turns a) q :=
  spaceLift_eq Q ((isApartFrom_drawnArc Q a hq).mem_offLink Q (by norm_num)) <| by
    rw [BoxInclusion.arcIndex, ι.arc_eq a q hq,
      L.push_eq (Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ hq⟩))]
    exact (Q.arc_eq a q hq).symm

variable (h : IsEmpty P.surface.M) (f : C(↥Γ.supportᶜ, X))
  (hf : ∀ p ∈ P.bare.base₁.basepoints,
    ∀ h : P.bare.incl₁ p ∈ Γ.supportᶜ, f ⟨P.bare.incl₁ p, h⟩ = x)
  (col : Colouring S φ Γ f)

/-- **The lift of the larger graph** along the link of the presentation. -/
def lift : GraphLift (⟨P.bare, P.isEmpty₀, Γ, f, hf, col⟩ : Filling S φ) where
  components := Q.components
  link := Q.link
  tube := Q.tube
  surgery y := L.push.symm (Q.surgery y)
  isSurgeryMap := Q.isSurgeryMap.comp_diffeomorph L.push.symm L.isPush.preserves.diffeomorph_symm
  coupon c := spaceLift Q fun q => L.push (Γ.coupon c q)
  arc a := spaceLift Q fun q => L.push (Γ.arc a q)
  isSpaceBox_coupon c := (isSpaceBox_spaceLift Q h L.isPush.preserves
    (Γ.isBoxEmbedding_coupon c) fun q hq => by
      obtain ⟨v, hv, e⟩ := L.coupon_apart c q hq
      exact ⟨v, hv.mem_offLink Q (by norm_num), e⟩).1
  isSpaceBox_arc a := (isSpaceBox_spaceLift Q h L.isPush.preserves
    (Γ.isBoxEmbedding_arc a) fun q hq => by
      obtain ⟨v, hv, e⟩ := L.arc_apart a q hq
      exact ⟨v, hv.mem_offLink Q (by norm_num), e⟩).1
  coupon_eq c := (isSpaceBox_spaceLift Q h L.isPush.preserves
    (Γ.isBoxEmbedding_coupon c) fun q hq => by
      obtain ⟨v, hv, e⟩ := L.coupon_apart c q hq
      exact ⟨v, hv.mem_offLink Q (by norm_num), e⟩).2
  arc_eq a := (isSpaceBox_spaceLift Q h L.isPush.preserves
    (Γ.isBoxEmbedding_arc a) fun q hq => by
      obtain ⟨v, hv, e⟩ := L.arc_apart a q hq
      exact ⟨v, hv.mem_offLink Q (by norm_num), e⟩).2

/-- **The drawn bands** of the presentation as bands of the lift. -/
def bands : LoopBands (L.lift h f hf col) where
  coupon := bandCouponBox Q
  arc := bandArcBox Q
  isSpaceBox_coupon := isSpaceBox_bandCouponBox Q
  isSpaceBox_arc := isSpaceBox_bandArcBox Q
  arc_start := bandArcBox_start Q
  arc_end := bandArcBox_end Q
  arc_coupon c _ hp _ hq e := bandArcBox_coupon Q c hp hq e
  disjoint _ _ hc := disjoint_bands Q hc
  disjoint_coupon c d := disjoint_left.2 fun _ hy ⟨_, hq, e⟩ =>
    IsApartFrom.notMem_band Q le_rfl
      (L.isApartFrom_spaceLift (g := Γ.coupon d) (L.coupon_apart d _ hq)) c
      ((congrArg (· ∈ _) e).mpr hy)
  disjoint_arc c a := disjoint_left.2 fun _ hy ⟨_, hq, e⟩ =>
    IsApartFrom.notMem_band Q le_rfl
      (L.isApartFrom_spaceLift (g := Γ.arc a) (L.arc_apart a _ hq)) c
      ((congrArg (· ∈ _) e).mpr hy)
  link_subset := exists_band_eq_link Q
  middle_subset c _ hτ :=
    ⟨⟨_, (bandCouponBox_middle Q c hτ).symm⟩, ⟨_, (bandArcBox_middle Q c _).symm⟩⟩
  forward := exists_deriv_link Q
  framing := exists_band_framing Q

end PushedLift

end ShortProofs.SurgeryHQFT

end
