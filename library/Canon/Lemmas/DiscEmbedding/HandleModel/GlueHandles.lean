/-
Embeddings of handle models glued over child handles.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.BlockHandles

/-!
# Gluing handle models

The model of handle maps is the handle less the open parts of their images. If the model of a
family of children is embedded in a space, and the model of the grandchildren in each child is
embedded to agree on the attaching edge and with new parts off what is there and off each other,
the glued map embeds the model of the composed handles.

## Main definitions

* `DiscEmbedding.handleModel`, `DiscEmbedding.handleEdge`: models and their attaching edge.
* `DiscEmbedding.IsHandleFamily`: disjoint child handles.

## Main results

* `DiscEmbedding.IsHandleFamily.exists_glue`: one gluing step.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus)

noncomputable section

/-- The handle less the open parts of the images of child handles. -/
def handleModel {C : Type*} (F : C → ℂ × ℂ → ℂ × ℂ) : Set (ℂ × ℂ) :=
  closedBall 0 1 \ ⋃ c, F c '' (closedBall 0 1 ∩ {z | ‖z.1‖ < 1})

/-- The attaching edge of the handle. -/
def handleEdge : Set (ℂ × ℂ) := closedBall 0 1 ∩ {z | ‖z.1‖ = 1}

/-- Disjoint handle maps. -/
structure IsHandleFamily {C : Type*} (F : C → ℂ × ℂ → ℂ × ℂ) : Prop where
  isHandleMap : ∀ c, ∃ g, IsHandleMap (F c) g
  disjoint : Pairwise (Disjoint on fun c => F c '' closedBall 0 1)

theorem handleModel_congr {C C' : Type*} {F : C → ℂ × ℂ → ℂ × ℂ} {F' : C' → ℂ × ℂ → ℂ × ℂ}
    {e : C' → C} (he : Surjective e) (h : ∀ c, F' c = F (e c)) :
    handleModel F' = handleModel F := by
  rw [handleModel, handleModel, ← he.iUnion_comp fun c => F c '' _]
  simp only [h]

/-- The part of the model off the edge lies over the open disc. -/
theorem handleModel_cases {C : Type*} {F : C → ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ}
    (hz : z ∈ handleModel F) : z ∈ handleEdge ∨ z ∈ handleModel F ∩ {z | ‖z.1‖ < 1} :=
  (handle_bound hz.1).1.lt_or_eq.symm.imp (fun h => ⟨hz.1, h⟩) fun h => ⟨hz, h⟩

namespace IsHandleFamily

variable {C : Type*} {F : C → ℂ × ℂ → ℂ × ℂ} (hF : IsHandleFamily F)
include hF

theorem mapsTo (c : C) : MapsTo (F c) (closedBall 0 1) (closedBall 0 1) :=
  (hF.isHandleMap c).choose_spec.mapsTo

theorem injOn (c : C) : InjOn (F c) (closedBall 0 1) := (hF.isHandleMap c).choose_spec.injOn

theorem continuousOn (c : C) : ContinuousOn (F c) (closedBall 0 1) :=
  (hF.isHandleMap c).choose_spec.continuousOn

theorem eq_of_apply_eq {c d : C} {z w : ℂ × ℂ} (hz : z ∈ closedBall 0 1) (hw : w ∈ closedBall 0 1)
    (h : F c z = F d w) : c = d := by
  by_contra hne
  exact disjoint_left.1 (hF.disjoint hne) ⟨z, hz, rfl⟩ ⟨w, hw, h.symm⟩

theorem mapsTo_edge (c : C) : MapsTo (F c) handleEdge (handleModel F) := fun z hz => by
  refine ⟨hF.mapsTo c hz.1, fun h => ?_⟩
  obtain ⟨d, u, hu, he⟩ := mem_iUnion.1 h
  obtain rfl := hF.eq_of_apply_eq hu.1 hz.1 he
  rw [hF.injOn d hu.1 hz.1 he] at hu
  exact (ne_of_lt (α := ℝ) hu.2) hz.2

theorem isCompact_handleModel : IsCompact (handleModel F) := by
  choose g hg using hF.isHandleMap
  choose O hO hOe using fun c => (hg c).exists_isOpen
  refine (congrArg IsCompact ?_).mpr
    ((isCompact_closedBall (0 : ℂ × ℂ) 1).diff (isOpen_iUnion hO))
  ext z
  refine and_congr_right fun hz => not_congr ?_
  simp only [mem_iUnion]
  refine exists_congr fun c => ⟨fun h => ((hOe c).symm.subset h).1, fun h => ?_⟩
  exact (hOe c).subset ⟨h, hz⟩

variable {C' : C → Type*} {F' : ∀ c, C' c → ℂ × ℂ → ℂ × ℂ} (hF' : ∀ c, IsHandleFamily (F' c))
include hF'

/-- The model of the grandchildren is that of the children and, in each child, that of its
children. -/
theorem handleModel_comp :
    handleModel (fun p : Σ c, C' c => F p.1 ∘ F' p.1 p.2) =
      handleModel F ∪ ⋃ c, F c '' handleModel (F' c) := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    by_cases h : z ∈ ⋃ c, F c '' (closedBall 0 1 ∩ {z | ‖z.1‖ < 1})
    · obtain ⟨c, u, hu, rfl⟩ := mem_iUnion.1 h
      refine Or.inr (mem_iUnion.2 ⟨c, u, ⟨hu.1, fun h' => hn ?_⟩, rfl⟩)
      obtain ⟨d, v, hv, rfl⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨⟨c, d⟩, v, hv, rfl⟩
    · exact Or.inl ⟨hz, h⟩
  · rintro (⟨hz, hn⟩ | h)
    · refine ⟨hz, fun h => hn ?_⟩
      obtain ⟨⟨c, d⟩, v, hv, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨c, _, ⟨(hF' c).mapsTo d hv.1,
        ((hF' c).isHandleMap d).choose_spec.norm_fst_lt v hv.1 hv.2⟩, rfl⟩
    · obtain ⟨c, u, hu, rfl⟩ := mem_iUnion.1 h
      refine ⟨hF.mapsTo c hu.1, fun h' => hu.2 ?_⟩
      obtain ⟨⟨c', d⟩, v, hv, e⟩ := mem_iUnion.1 h'
      obtain rfl := hF.eq_of_apply_eq ((hF' c').mapsTo d hv.1) hu.1 e
      exact mem_iUnion.2 ⟨d, v, hv, hF.injOn c' ((hF' c').mapsTo d hv.1) hu.1 e⟩

/-- **One gluing step.** -/
theorem exists_glue [Finite C] {X : Type*} [TopologicalSpace X] {E : ℂ × ℂ → X}
    {E' : C → ℂ × ℂ → X} (hEc : ContinuousOn E (handleModel F))
    (hEi : InjOn E (handleModel F)) (hEc' : ∀ c, ContinuousOn (E' c) (handleModel (F' c)))
    (hEi' : ∀ c, InjOn (E' c) (handleModel (F' c))) (hedge : ∀ c, EqOn (E' c) (E ∘ F c) handleEdge)
    (hnew : ∀ c, Disjoint (E' c '' (handleModel (F' c) ∩ {z | ‖z.1‖ < 1})) (E '' handleModel F))
    (hsib : Pairwise (Disjoint on fun c => E' c '' (handleModel (F' c) ∩ {z | ‖z.1‖ < 1}))) :
    ∃ H : ℂ × ℂ → X,
      ContinuousOn H (handleModel fun p : Σ c, C' c => F p.1 ∘ F' p.1 p.2) ∧
      InjOn H (handleModel fun p : Σ c, C' c => F p.1 ∘ F' p.1 p.2) ∧
      EqOn H E (handleModel F) ∧ ∀ c, EqOn (H ∘ F c) (E' c) (handleModel (F' c)) := by
  classical
  let H : ℂ × ℂ → X := fun z =>
    if h : ∃ c, z ∈ F c '' (closedBall 0 1 ∩ {z | ‖z.1‖ < 1}) then
      E' h.choose (invFunOn (F h.choose) (closedBall 0 1) z)
    else E z
  have hold : EqOn H E (handleModel F) := fun z hz =>
    dif_neg fun ⟨c, hc⟩ => hz.2 (mem_iUnion.2 ⟨c, hc⟩)
  have hin : ∀ c, EqOn (H ∘ F c) (E' c) (handleModel (F' c)) := fun c u hu => by
    rcases handleModel_cases hu with he | ⟨-, hlt⟩
    · rw [comp_apply, hold (hF.mapsTo_edge c he)]
      exact (hedge c he).symm
    · have hex : ∃ d, F c u ∈ F d '' (closedBall 0 1 ∩ {z | ‖z.1‖ < 1}) :=
        ⟨c, u, ⟨hu.1, hlt⟩, rfl⟩
      show H (F c u) = _
      simp only [H, dif_pos hex]
      obtain ⟨v, hv, hvu⟩ := hex.choose_spec
      have hc : hex.choose = c := hF.eq_of_apply_eq hv.1 hu.1 hvu
      rw [hc, (hF.injOn c).leftInvOn_invFunOn hu.1]
  have hcl : ∀ c, IsClosed (F c '' handleModel (F' c)) := fun c =>
    ((hF' c).isCompact_handleModel.image_of_continuousOn
      ((hF.continuousOn c).mono fun _ hu => hu.1)).isClosed
  have hcont : ∀ c, ContinuousOn H (F c '' handleModel (F' c)) := fun c => by
    refine continuousOn_iff_isClosed.2 fun t ht => ?_
    obtain ⟨v, hv, he⟩ := continuousOn_iff_isClosed.1 ((hEc' c).congr (hin c)) t ht
    refine ⟨F c '' (v ∩ handleModel (F' c)),
      (((hF' c).isCompact_handleModel.inter_left hv).image_of_continuousOn
        ((hF.continuousOn c).mono fun _ hu => hu.2.1)).isClosed, ?_⟩
    rw [← he, inter_eq_left.2 (image_mono inter_subset_right)]
    ext z
    constructor
    · rintro ⟨hzt, u, hu, rfl⟩
      exact ⟨u, ⟨hzt, hu⟩, rfl⟩
    · rintro ⟨u, ⟨hut, hu⟩, rfl⟩
      exact ⟨hut, u, hu, rfl⟩
  refine ⟨H, ?_, ?_, hold, hin⟩
  · rw [hF.handleModel_comp hF']
    exact (hEc.congr hold).union_of_isClosed
      ((locallyFinite_of_finite _).continuousOn_iUnion hcl hcont)
      hF.isCompact_handleModel.isClosed (isClosed_iUnion_of_finite hcl)
  · rw [hF.handleModel_comp hF']
    have key : ∀ z ∈ handleModel F ∪ ⋃ c, F c '' handleModel (F' c), z ∈ handleModel F ∨
        ∃ c, ∃ u ∈ handleModel (F' c) ∩ {z | ‖z.1‖ < 1}, F c u = z := by
      rintro z (h | h)
      · exact Or.inl h
      obtain ⟨c, u, hu, rfl⟩ := mem_iUnion.1 h
      exact (handleModel_cases hu).imp (fun he => hF.mapsTo_edge c he)
        fun hu => ⟨c, u, hu, rfl⟩
    intro z hz w hw he
    rcases key z hz with h | ⟨c, u, hu, rfl⟩ <;> rcases key w hw with h' | ⟨d, v, hv, rfl⟩
    · rw [hold h, hold h'] at he
      exact hEi h h' he
    · rw [hold h, show H (F d v) = E' d v from hin d hv.1] at he
      exact absurd ⟨z, h, he⟩ (disjoint_left.1 (hnew d) ⟨v, hv, rfl⟩)
    · rw [hold h', show H (F c u) = E' c u from hin c hu.1] at he
      exact absurd ⟨w, h', he.symm⟩ (disjoint_left.1 (hnew c) ⟨u, hu, rfl⟩)
    · rw [show H (F c u) = E' c u from hin c hu.1, show H (F d v) = E' d v from hin d hv.1] at he
      obtain rfl : c = d := by_contra fun hne =>
        disjoint_left.1 (hsib hne) ⟨u, hu, rfl⟩ ⟨v, hv, he.symm⟩
      rw [hEi' c hu.1 hv.1 he]

end IsHandleFamily

end

end DiscEmbedding
