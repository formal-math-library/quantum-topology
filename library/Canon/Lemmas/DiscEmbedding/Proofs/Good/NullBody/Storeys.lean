/-
Storeys of any height rebuilt on three levels in a thin open set.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Assembly
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Extend
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Seeds
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.StoreyExistence

/-!
# Storeys rebuilt round the body of three levels

Let three levels of a storey lie in a connected open set round them in which the small pushes of
the sockets of the third level die off the levels. Then on the roots, one after another and with
their tori turned, storeys of every height are built in that set, negligible there off the levels,
each off the ones before. With the levels they form a storey of three more on the old circles. If
the set carries a section of a covering by a simply connected space, its caps have double point
loops which die.

## Main results

* `DiscEmbedding.StoreyLevels.exists_isStorey_in`: the storey in the open set.
* `DiscEmbedding.StoreyLevels.exists_isStorey_nullLoops`: negligible, with null double point loops.
-/

open Set Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M] [IsManifold J ∞ M]
  [T2Space M] [SecondCountableTopology M] [LocallyPathConnectedSpace M]

/-- A union over two Booleans, in order. -/
private theorem iUnion_bool₂ {α : Type*} (f : Bool → Bool → Set α) :
    (⋃ h, ⋃ h', f h h') = f false false ∪ f false true ∪ f true false ∪ f true true := by
  ext y
  simp [Bool.exists_bool, or_assoc]

omit [IsManifold J 1 M] [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M] [LocallyPathConnectedSpace M] in
/-- The caps of a storey lie in it. -/
private theorem IsStorey.image_ball_subset [CompleteSpace EM] [IsManifold J ∞ M] [T2Space M]
    {κ : Type} {X : Set M} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    {d : Σ ι : Type, PlumbedDiscs J M ι} (hd : d ∈ P) (i : d.1) :
    (fun x : ℂ => d.2.toFun i (x, 0)) '' Metric.ball 0 1 ⊆ S := by
  obtain ⟨_, -, -, -, -, -, -, hcaps, -⟩ := h.exists_components
  exact ((image_mono Metric.ball_subset_closedBall).trans
    (subset_iUnion (fun j => (fun x : ℂ => d.2.toFun j (x, 0)) '' Metric.closedBall 0 1) i)).trans
      (hcaps d hd).2

namespace StoreyLevels

variable {κ : Type} [Finite κ] {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M}
  (L : StoreyLevels J X C S)

omit [FiniteDimensional ℝ EM] [IsManifold J 1 M] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M] [LocallyPathConnectedSpace M] [Finite κ] in
/-- The tubes and tori of a root miss the rest of the body. -/
theorem disjoint_bulges_otherBody (h h' : Bool) :
    Disjoint (L.node h h').root.bulges (L.otherBody h h') :=
  disjoint_left.2 fun _ hy hm => disjoint_left.1 (L.bulges_node h h') hy
    (L.root_inter_otherBody_subset h h' ⟨TubedDiscs.bulges_subset_stages hy, hm⟩)

variable {U : Set M} (hdim : finrank ℝ EM = 4) (hU : IsOpen U) (hUc : IsPathConnected U)
  (hUi : U ⊆ J.interior M \ X) (hGU : L.body \ X ⊆ U)
  (hnull : ∀ h h' t pq, ∀ᶠ η : ℝ in 𝓝[≠] 0,
    IsNullIn (U \ L.body) ((L.node h h').root.socket t pq) 0 1 ((η : ℂ) * Complex.I))
  {o : Manifold.Orientation J M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
  (hν : L.first.PreservesOrientation ν o)

include hdim hU hUc hUi hGU hnull hν

/-- Storeys on one root, off a set built before and missing the root and its second stages. -/
private theorem exists_storeys_on_root (m : ℕ) {Z : Set M} (hZ : IsClosed Z)
    (hZs : IsSurfaceCovered J Z) (hZn : IsNegligible (U \ L.body) Z) (h h' : Bool)
    (hZb : Disjoint Z ((L.node h h').root.stages ∪ (L.second h).stages)) :
    ∃ T : TubedDiscs J M {pq // pq ∈ (L.second h).pairs},
      (T.toPlumbedDiscs = (L.node h h').root.toPlumbedDiscs ∧
        T.kept = (L.node h h').root.kept ∧ T.bulges = (L.node h h').root.bulges ∧
        T.stages = (L.node h h').root.stages) ∧
      ∃ PA A PB B, IsStorey J (Uᶜ ∪ L.otherBody h h' ∪ Z ∪ T.stages) (T.socket true) m PA A ∧
        IsStorey J (Uᶜ ∪ L.otherBody h h' ∪ Z ∪ T.stages ∪ A) (T.socket false) m PB B ∧
        (IsClosed (A ∪ B) ∧ A ∪ B ⊆ U ∧ IsSurfaceCovered J (A ∪ B) ∧
          IsNegligible ((U \ L.body) \ Z) (A ∪ B)) ∧
        ∀ d d', (d, d') ≠ (h, h') →
          Disjoint (A ∪ B) ((L.node d d').root.stages ∪ (L.second d).stages) := by
  have hdim' : 3 < finrank ℝ EM := by omega
  have hgood := L.isGoodStage_root hdim' hU hUi hGU hnull hZ hUc hν hZs hZn h h' hZb
  obtain ⟨T, hTD, hTst, ⟨hTk, hTt, hTp⟩, -, PA, A, PB, B, hA, hB, hneg, -⟩ :=
    hgood.exists_storeys hdim (L.isPathConnected_root_compl hdim' hU hUi hZ hUc hZs h h') m
  have hstages : T.stages = (L.node h h').root.stages := iUnion_congr hTst
  have hbulges : T.bulges = (L.node h h').root.bulges := by
    simp only [TubedDiscs.bulges, hTt, hTp, hTD]
  -- what is built meets the rest in sockets alone
  have hcore : ∀ y ∈ A ∪ B, y ∈ Uᶜ ∪ L.otherBody h h' ∪ Z →
      y ∈ (L.node h h').root.bulges := fun y hy hm => by
    rw [← hbulges]
    rcases hy with hy | hy
    · obtain ⟨q, hq⟩ := mem_iUnion.1 (hA.inter_eq_cores.subset ⟨hy, Or.inl hm⟩)
      exact T.socket_core_subset_bulges _ q hq
    · obtain ⟨q, hq⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hy, Or.inl (Or.inl hm)⟩)
      exact T.socket_core_subset_bulges _ q hq
  refine ⟨T, ⟨hTD, hTk, hbulges, hstages⟩, PA, A, PB, B, hA, hB,
    ⟨(hA.isCompact.union hB.isCompact).isClosed, fun y hy => ?_,
      hA.isSurfaceCovered.union hB.isSurfaceCovered, ?_⟩, fun d d' hne => ?_⟩
  · by_contra hyU
    have hb := hcore y hy (Or.inl (Or.inl hyU))
    exact hyU (hGU ⟨(L.body_eq_union_otherBody h h').superset
      (Or.inl (TubedDiscs.bulges_subset_stages hb)), fun hX =>
        disjoint_left.1 (L.bulges_node h h') hb (Or.inl (Or.inl hX))⟩)
  · convert hneg using 1
    ext y
    simp only [L.body_eq_union_otherBody h h', Set.mem_sdiff, mem_union, mem_compl_iff,
      show (⋃ i, T.stage i) = (L.node h h').root.stages from hstages, not_or, not_not]
    exact ⟨fun hy => ⟨⟨(hUi hy.1.1).1, ⟨hy.1.1, hy.1.2.2⟩, hy.2⟩, hy.1.2.1⟩,
      fun hy => ⟨⟨hy.1.2.1.1, hy.2, hy.1.2.1.2⟩, hy.1.2.2⟩⟩
  · refine disjoint_left.2 fun y hy hm => ?_
    have ho : y ∈ L.otherBody h h' :=
      union_subset (L.root_subset_otherBody hne) (L.second_subset_otherBody h h' d) hm
    exact disjoint_left.1 (L.disjoint_bulges_otherBody h h')
      (hcore y hy (Or.inl (Or.inr ho))) ho

/-- **A storey built in the open set on the levels**, negligibly off them, with its caps in the
set. -/
theorem exists_isStorey_in (m : ℕ) :
    ∃ P Z, IsStorey J X C (m + 3) P (L.body ∪ Z) ∧ IsClosed Z ∧ Z ⊆ U ∧ IsSurfaceCovered J Z ∧
      IsNegligible (U \ L.body) Z ∧
      ∀ d ∈ P, ∀ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' Metric.ball 0 1 ⊆ U := by
  classical
  have step := fun {Z : Set M} => L.exists_storeys_on_root hdim hU hUc hUi hGU hnull hν m (Z := Z)
  obtain ⟨T₀, hT₀, PA₀, A₀, PB₀, B₀, hA₀, hB₀, ⟨hc₀, hu₀, hs₀, hn₀⟩, hd₀⟩ :=
    step isClosed_empty ⟨∅, countable_empty, by simp, empty_subset _⟩ (isNegligible_empty _)
      false false disjoint_bot_left
  rw [sdiff_empty] at hn₀
  obtain ⟨T₁, hT₁, PA₁, A₁, PB₁, B₁, hA₁, hB₁, ⟨hc₁, hu₁, hs₁, hn₁⟩, hd₁⟩ :=
    step hc₀ hs₀ hn₀ false true (hd₀ _ _ (by simp))
  set Z₁ := A₀ ∪ B₀ ∪ (A₁ ∪ B₁) with hZ₁
  obtain ⟨T₂, hT₂, PA₂, A₂, PB₂, B₂, hA₂, hB₂, ⟨hc₂, hu₂, hs₂, hn₂⟩, hd₂⟩ :=
    step (hc₀.union hc₁) (hs₀.union hs₁) (hn₀.union hn₁) true false
      ((hd₀ _ _ (by simp)).union_left (hd₁ _ _ (by simp)))
  obtain ⟨T₃, hT₃, PA₃, A₃, PB₃, B₃, hA₃, hB₃, ⟨hc₃, hu₃, hs₃, hn₃⟩, hd₃⟩ :=
    step ((hc₀.union hc₁).union hc₂) ((hs₀.union hs₁).union hs₂) ((hn₀.union hn₁).union hn₂)
      true true (((hd₀ _ _ (by simp)).union_left (hd₁ _ _ (by simp))).union_left
        (hd₂ _ _ (by simp)))
  have hst := L.exists_storey_of_roots (m := m)
    (fun | false, false => T₀ | false, true => T₁ | true, false => T₂ | true, true => T₃)
    (fun | false, false => hT₀ | false, true => hT₁ | true, false => hT₂ | true, true => hT₃)
    (fun h h' => Uᶜ ∪ L.otherBody h h' ∪ match h, h' with
      | false, false => ∅ | false, true => A₀ ∪ B₀ | true, false => Z₁
      | true, true => Z₁ ∪ (A₂ ∪ B₂))
    (fun | false, false => A₀ | false, true => A₁ | true, false => A₂ | true, true => A₃)
    (fun | false, false => B₀ | false, true => B₁ | true, false => B₂ | true, true => B₃)
    (fun | false, false => PA₀ | false, true => PA₁ | true, false => PA₂ | true, true => PA₃)
    (fun | false, false => PB₀ | false, true => PB₁ | true, false => PB₂ | true, true => PB₃)
    (fun | false, false => hA₀ | false, true => hA₁ | true, false => hA₂ | true, true => hA₃)
    (fun | false, false => hB₀ | false, true => hB₁ | true, false => hB₂ | true, true => hB₃)
    (fun h h' y hy => hy.elim (fun hX => Or.inl (Or.inl fun hyU => (hUi hyU).2 hX))
      fun ho => Or.inl (Or.inr ho))
    (fun | false => fun y hy => Or.inr hy | true => fun y hy => Or.inr (Or.inr hy))
    (fun
      | false, false => fun y hy => Or.inr (Or.inl hy)
      | false, true => fun y hy => Or.inr (Or.inl (Or.inl hy))
      | true, false => fun y hy => Or.inr (Or.inr hy)
      | true, true => fun y hy => Or.inr (Or.inl (Or.inr hy)))
  simp only [iUnion_bool₂] at hst
  refine ⟨_, Z₁ ∪ (A₂ ∪ B₂) ∪ (A₃ ∪ B₃), hst, ((hc₀.union hc₁).union hc₂).union hc₃,
    union_subset (union_subset (union_subset hu₀ hu₁) hu₂) hu₃,
    ((hs₀.union hs₁).union hs₂).union hs₃, ((hn₀.union hn₁).union hn₂).union hn₃, ?_⟩
  rintro d ((((hd | hd) | hd | hd) | hd | hd) | hd | hd) i
  exacts [(hA₀.image_ball_subset hd i).trans (subset_union_left.trans hu₀),
    (hB₀.image_ball_subset hd i).trans (subset_union_right.trans hu₀),
    (hA₁.image_ball_subset hd i).trans (subset_union_left.trans hu₁),
    (hB₁.image_ball_subset hd i).trans (subset_union_right.trans hu₁),
    (hA₂.image_ball_subset hd i).trans (subset_union_left.trans hu₂),
    (hB₂.image_ball_subset hd i).trans (subset_union_right.trans hu₂),
    (hA₃.image_ball_subset hd i).trans (subset_union_left.trans hu₃),
    (hB₃.image_ball_subset hd i).trans (subset_union_right.trans hu₃)]

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → M}

/-- **A negligible storey with null double point loops on the levels** of a negligible one, when
the open set carries a section over a simply connected space. -/
theorem exists_isStorey_nullLoops (hp : Continuous p) {P : Set (Σ ι : Type, PlumbedDiscs J M ι)}
    (h : IsStorey J X C 4 P S) (hX : IsClosed X) (hc : IsPathConnected (J.interior M \ X))
    (hS : IsNegligible (J.interior M \ X) S) {s : M → E} (hs : ContinuousOn s U)
    (hps : ∀ a ∈ U, p (s a) = a) (m : ℕ) :
    ∃ P' S', IsStorey J X C (m + 3) P' S' ∧ IsNegligible (J.interior M \ X) S' ∧
      ∀ d ∈ P', d.2.HasNullDoubleLoops univ := by
  obtain ⟨P', Z, h', hZ, hZU, hZs, hneg, hcap⟩ :=
    L.exists_isStorey_in hdim hU hUc hUi hGU hnull hν m
  exact L.exists_negligible_nullLoops hp (by omega) h hX hc hS hU hUc hUi hs hps h' hZ hZU hZs hneg
    hcap

end StoreyLevels

end DiscEmbedding
