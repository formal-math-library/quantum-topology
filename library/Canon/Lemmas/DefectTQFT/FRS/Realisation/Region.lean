/-
Open regions of the surface over open sets, in a model.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Model

/-!
# Regions in a model

The region over an open set is its image under the embedding of the model, with the collar over
its boundary points down to a depth `c < 1`.

## Main definitions

* `DefectTQFT.FRS.Model.openReach P c S`: the region.

## Main results

* `DefectTQFT.FRS.Model.isOpen_openReach`, `DefectTQFT.FRS.Model.frontier_openReach_subset`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Model

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  (P : Model D)

theorem continuous_depth : Continuous P.depth :=
  P.isCollar.1.contMDiff.continuous

theorem continuous_push : Continuous P.push :=
  P.contMDiff_push.continuous

theorem isClosedEmbedding_push : Topology.IsClosedEmbedding P.push :=
  P.continuous_push.isClosedEmbedding P.injective_push

theorem continuousAt_proj {x : X.carrier} (hx : P.depth x ≤ 1) : ContinuousAt P.proj x :=
  (P.isCollar.2.1 x hx).continuousAt

theorem one_le_depth_push (x : X.carrier) : 1 ≤ P.depth (P.push x) := by
  have : P.push x ∈ range P.push := mem_range_self x
  rwa [P.range_push] at this

theorem proj_mem_boundary {x : X.carrier} (hx : P.depth x ≤ 1) :
    P.proj x ∈ (𝓡∂ 2).boundary X.carrier :=
  (P.isCollar.2.2.2.2.mapsTo hx).1

/-- The points of depth `1` are the pushed boundary points. -/
theorem eq_push_proj {x : X.carrier} (hx : P.depth x = 1) : x = P.push (P.proj x) := by
  obtain ⟨h1, h2⟩ := P.push_boundary _ (P.proj_mem_boundary hx.le)
  exact P.isCollar.2.2.2.2.injOn hx.le h1.le (Prod.ext h2.symm (hx.trans h1.symm))

/-- The boundary points are pushed to depth `1`, the others deeper. -/
theorem depth_push_eq_one_iff {x : X.carrier} :
    P.depth (P.push x) = 1 ↔ x ∈ (𝓡∂ 2).boundary X.carrier := by
  refine ⟨fun h => ?_, fun h => (P.push_boundary x h).1⟩
  rw [P.injective_push (P.eq_push_proj h)]
  exact P.proj_mem_boundary h.le

theorem one_lt_depth_push {x : X.carrier} (hx : x ∈ (𝓡∂ 2).interior X.carrier) :
    1 < P.depth (P.push x) := by
  refine lt_of_le_of_ne (P.one_le_depth_push x) fun e => ?_
  have := P.depth_push_eq_one_iff.1 e.symm
  rw [← ModelWithCorners.compl_interior] at this
  exact this hx

/-- The pushed set over `S` with the collar over its boundary points deeper than `c`. -/
def openReach (c : ℝ) (S : Set X.carrier) : Set X.carrier :=
  P.push '' S ∪ {x | c < P.depth x ∧ P.depth x < 1 ∧ P.proj x ∈ S}

theorem openReach_subset_reach {c : ℝ} (hc : 1 / 2 ≤ c) (S : Set X.carrier) :
    P.openReach c S ⊆ P.reach S :=
  union_subset_union_right _ fun _ hx => ⟨hc.trans hx.1.le, hx.2⟩

theorem reach_mono {S T : Set X.carrier} (h : S ⊆ T) : P.reach S ⊆ P.reach T :=
  union_subset_union (image_mono h) fun _ hx => ⟨hx.1, hx.2.1, h hx.2.2⟩

/-- A pushed point lies in the region over `S` when the point lies in `S`. -/
theorem push_mem_openReach_iff {c : ℝ} {S : Set X.carrier} {x : X.carrier} :
    P.push x ∈ P.openReach c S ↔ x ∈ S := by
  refine ⟨?_, fun h => Or.inl (mem_image_of_mem _ h)⟩
  rintro (⟨y, hy, e⟩ | ⟨-, h, -⟩)
  · exact P.injective_push e ▸ hy
  · exact absurd h (not_lt.2 (P.one_le_depth_push x))

theorem push_mem_reach_iff {S : Set X.carrier} {x : X.carrier} :
    P.push x ∈ P.reach S ↔ x ∈ S := by
  refine ⟨?_, fun h => Or.inl (mem_image_of_mem _ h)⟩
  rintro (⟨y, hy, e⟩ | ⟨-, h, -⟩)
  · exact P.injective_push e ▸ hy
  · exact absurd h (not_lt.2 (P.one_le_depth_push x))

/-- **The region over an open set is open.** -/
theorem isOpen_openReach {c : ℝ} (hc : c < 1) {S : Set X.carrier} (hS : IsOpen S) :
    IsOpen (P.openReach c S) := by
  rw [isOpen_iff_mem_nhds]
  obtain ⟨T, hT, hTS⟩ := P.isClosedEmbedding_push.isInducing.isOpen_iff.1 hS
  rintro x (⟨y, hy, rfl⟩ | ⟨hcx, hx1, hxS⟩)
  · have hyT : P.push y ∈ T := by rwa [← hTS] at hy
    have hin : ∀ z, z ∈ T → 1 ≤ P.depth z → z ∈ P.openReach c S := fun z hzT hz => by
      obtain ⟨y', rfl⟩ : z ∈ range P.push := by rw [P.range_push]; exact hz
      exact Or.inl ⟨y', hTS ▸ hzT, rfl⟩
    rcases eq_or_lt_of_le (P.one_le_depth_push y) with h | h
    · have hb := P.depth_push_eq_one_iff.1 h.symm
      have hpS : P.proj (P.push y) ∈ S := (P.push_boundary y hb).2.symm ▸ hy
      filter_upwards [hT.mem_nhds hyT,
        (P.continuousAt_proj h.symm.le).preimage_mem_nhds (hS.mem_nhds hpS),
        P.continuous_depth.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (h ▸ hc))] with z h1 h2 h3
      rcases lt_or_ge (P.depth z) 1 with hz | hz
      · exact Or.inr ⟨h3, hz, h2⟩
      · exact hin z h1 hz
    · filter_upwards [hT.mem_nhds hyT,
        P.continuous_depth.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with z h1 h2
      exact hin z h1 (le_of_lt h2)
  · filter_upwards [(P.continuousAt_proj hx1.le).preimage_mem_nhds (hS.mem_nhds hxS),
      P.continuous_depth.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hcx hx1)] with z h1 h2
    exact Or.inr ⟨h2.1, h2.2, h1⟩

/-- The closure of the region lies over that of the set, down to the depth `c`. -/
theorem closure_openReach_subset (c : ℝ) (S : Set X.carrier) :
    closure (P.openReach c S) ⊆
      P.push '' closure S ∪ {x | c ≤ P.depth x ∧ P.depth x ≤ 1 ∧ P.proj x ∈ closure S} := by
  rw [openReach, closure_union]
  refine union_subset_union (P.isClosedEmbedding_push.closure_image_eq S).subset fun x hx => ?_
  have h1 : x ∈ {x | c ≤ P.depth x ∧ P.depth x ≤ 1} :=
    closure_minimal (t := {x | c ≤ P.depth x} ∩ {x | P.depth x ≤ 1})
      (fun z hz => ⟨hz.1.le, hz.2.1.le⟩)
      ((isClosed_le continuous_const P.continuous_depth).inter
        (isClosed_le P.continuous_depth continuous_const)) hx
  refine ⟨h1.1, h1.2, closure_mono ?_ ((P.continuousAt_proj h1.2).continuousWithinAt.mem_closure_image
    hx)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hz.2.2

/-- **The frontier of the region**: over the frontier of the set, or at depth `c`. -/
theorem frontier_openReach_subset {c : ℝ} (hc : c < 1) {S : Set X.carrier} (hS : IsOpen S) :
    frontier (P.openReach c S) ⊆ P.push '' frontier S ∪
      ({x | c ≤ P.depth x ∧ P.depth x < 1 ∧ P.proj x ∈ frontier S} ∪
        {x | P.depth x = c ∧ P.proj x ∈ closure S}) := by
  rintro x hx
  rw [(P.isOpen_openReach hc hS).frontier_eq] at hx
  have hpush : ∀ y ∈ closure S, x = P.push y →
      x ∈ P.push '' frontier S := fun y hy e => by
    refine ⟨y, ?_, e.symm⟩
    rw [hS.frontier_eq]
    exact ⟨hy, fun hyS => hx.2 (e ▸ Or.inl (mem_image_of_mem _ hyS))⟩
  rcases P.closure_openReach_subset c S hx.1 with ⟨y, hy, rfl⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (hpush y hy rfl)
  rcases eq_or_lt_of_le h2 with h | h
  · exact Or.inl (hpush _ h3 (P.eq_push_proj h))
  refine Or.inr ?_
  rcases eq_or_lt_of_le h1 with h' | h'
  · exact Or.inr ⟨h'.symm, h3⟩
  · refine Or.inl ⟨h1, h, ?_⟩
    rw [hS.frontier_eq]
    exact ⟨h3, fun hpS => hx.2 (Or.inr ⟨h', h, hpS⟩)⟩

end DefectTQFT.FRS.Model

end
