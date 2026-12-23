/-
The ends of the lifts of an arc to a covering space.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# The ends of the lifts of an arc

Two curves in a covering space that lie over the same arc and leave all compact sets at both ends
have the same ends, up to the group of the covering and up to the direction.

## Main result

* `ComplementaryLemmas.exists_smul_map_eq`: the filters of the two ends agree.
-/

open Filter Topology Set

namespace ComplementaryLemmas

/-- A continuous function on the line that leaves all compact sets at `∞` tends to `∞` or to `-∞`
there, and takes all values near that end. -/
theorem map_atTop_eq_or {u : ℝ → ℝ} (hu : Continuous u) (h : Tendsto u atTop (cocompact ℝ)) :
    map u atTop = atTop ∨ map u atTop = atBot := by
  have key : ∀ v : ℝ → ℝ, Continuous v → Tendsto v atTop atTop → map v atTop = atTop := by
    refine fun v hv h => le_antisymm h fun s hs => ?_
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 (mem_map.1 hs)
    refine mem_atTop_sets.2 ⟨v N, fun y hy => ?_⟩
    obtain ⟨M, hM⟩ := ((h.eventually_ge_atTop y).and (eventually_ge_atTop N)).exists
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hM.2 hv.continuousOn ⟨hy, hM.1⟩
    exact hN t ht.1
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 (h (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact)
  have habs : Tendsto (fun t => |u t|) atTop atTop := by
    rwa [cocompact_eq_atBot_atTop, ← comap_abs_atTop, tendsto_comap_iff] at h
  have hsub : u '' Ici N ⊆ Ioi 0 ∪ Iio 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact (ne_iff_lt_or_gt.1 (hN t ht)).symm
  rcases (isPreconnected_Ici.image u hu.continuousOn).subset_or_subset isOpen_Ioi isOpen_Iio
    (Ioi_disjoint_Iio_same) hsub with h1 | h1
  · refine .inl (key u hu (habs.congr' ?_))
    filter_upwards [eventually_ge_atTop N] with t ht
    exact abs_of_pos (h1 ⟨t, ht, rfl⟩)
  · have h2 := key (fun t => -u t) hu.neg (habs.congr' (by
      filter_upwards [eventually_ge_atTop N] with t ht
      exact abs_of_neg (h1 ⟨t, ht, rfl⟩)))
    refine .inr ?_
    rw [← map_neg_atTop]
    nth_rw 2 [← h2]
    simp only [map_map, Function.comp_def, neg_neg]

/-- A continuous map of the line onto itself that leaves all compact sets at both ends permutes the
two ends. -/
theorem map_ends_eq {u : ℝ → ℝ} (hu : Continuous u) (hs : Function.Surjective u)
    (hb : Tendsto u atBot (cocompact ℝ)) (ht : Tendsto u atTop (cocompact ℝ)) :
    (map u atBot = atBot ∧ map u atTop = atTop) ∨ (map u atBot = atTop ∧ map u atTop = atBot) := by
  have hb' : map u atBot = atTop ∨ map u atBot = atBot := by
    have := map_atTop_eq_or (hu.comp continuous_neg) (hb.comp tendsto_neg_atTop_atBot)
    rwa [← map_map, map_neg_atTop] at this
  rcases hb' with h1 | h1 <;> rcases map_atTop_eq_or hu ht with h2 | h2
  · obtain ⟨x, hx⟩ := hu.exists_forall_le
      (by rw [cocompact_eq_atBot_atTop]; exact tendsto_sup.2 ⟨h1.le, h2.le⟩)
    obtain ⟨y, hy⟩ := hs (u x - 1)
    linarith [hx y]
  · exact .inr ⟨h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · obtain ⟨x, hx⟩ := hu.exists_forall_ge
      (by rw [cocompact_eq_atBot_atTop]; exact tendsto_sup.2 ⟨h1.le, h2.le⟩)
    obtain ⟨y, hy⟩ := hs (u x + 1)
    linarith [hx y]

variable {E Y G : Type*} [TopologicalSpace E] [TopologicalSpace Y] [Group G] [MulAction G E]
  {p : E → Y}

/-- Let `c` be a lift of an arc `a`. Every curve `δ` that lies over the same arc and leaves all
compact sets at both ends has the ends of a translate of `c`. -/
theorem exists_map_eq_smul_lift (hp : IsQuotientCoveringMap p G) {a : ℝ → Y} (ha : IsEmbedding a)
    {c : ℝ → E} (hc : Continuous c) (hca : p ∘ c = a) {δ : ℝ → E} (hδ : Continuous δ)
    (hr : range (p ∘ δ) = range a) (hb : Tendsto δ atBot (cocompact E))
    (ht : Tendsto δ atTop (cocompact E)) :
    ∃ g : G, (map δ atBot = map (fun s => g • c s) atBot ∧
        map δ atTop = map (fun s => g • c s) atTop) ∨
      (map δ atBot = map (fun s => g • c s) atTop ∧
        map δ atTop = map (fun s => g • c s) atBot) := by
  have := hp.toContinuousConstSMul
  have hmem : ∀ t, p (δ t) ∈ range a := fun t => hr ▸ ⟨t, rfl⟩
  set u : ℝ → ℝ := fun t => ha.toHomeomorph.symm ⟨p (δ t), hmem t⟩ with hu
  have hau : ∀ t, a (u t) = p (δ t) := fun t =>
    congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply ⟨p (δ t), hmem t⟩)
  have huc : Continuous u := ha.toHomeomorph.symm.continuous.comp
    ((hp.isCoveringMap.continuous.comp hδ).subtype_mk hmem)
  have hus : Function.Surjective u := fun s => by
    obtain ⟨t, ht⟩ : a s ∈ range (p ∘ δ) := hr ▸ ⟨s, rfl⟩
    exact ⟨t, ha.injective ((hau t).trans ht)⟩
  have hcu : ∀ t, p (c (u t)) = p (δ t) := fun t => (congrFun hca _).trans (hau t)
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (hcu 0).symm
  have hgc : Continuous fun s => g • c s := hc.const_smul g
  have key : (fun t => g • c (u t)) = δ := hp.isCoveringMap.eq_of_comp_eq (hgc.comp huc) hδ
    (funext fun t => (hp.map_smul g).trans (hcu t)) 0 hg
  have hlim : ∀ l : Filter ℝ, Tendsto δ l (cocompact E) → Tendsto u l (cocompact ℝ) := by
    intro l hl
    rw [← key] at hl
    exact (tendsto_comap_iff (g := fun s => g • c s).2 hl).mono_right (comap_cocompact_le hgc)
  have hmap : ∀ l : Filter ℝ, map δ l = map (fun s => g • c s) (map u l) := fun l => by
    rw [map_map, ← key]
    rfl
  refine ⟨g, (map_ends_eq huc hus (hlim _ hb) (hlim _ ht)).imp ?_ ?_⟩ <;>
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [hmap, h1], by rw [hmap, h2]⟩

/-- **Two lifts of one arc have the same ends up to the group.** Let `δ₁` and `δ₂` be curves in a
covering space that lie over one arc and leave all compact sets at both ends. Then a translate of
`δ₁` has the same two ends as `δ₂`, perhaps in the other order. -/
theorem exists_smul_map_eq (hp : IsQuotientCoveringMap p G) {a : ℝ → Y} (ha : IsEmbedding a)
    {δ₁ δ₂ : ℝ → E} (h₁ : Continuous δ₁) (h₂ : Continuous δ₂) (hr₁ : range (p ∘ δ₁) = range a)
    (hr₂ : range (p ∘ δ₂) = range a) (hb₁ : Tendsto δ₁ atBot (cocompact E))
    (ht₁ : Tendsto δ₁ atTop (cocompact E)) (hb₂ : Tendsto δ₂ atBot (cocompact E))
    (ht₂ : Tendsto δ₂ atTop (cocompact E)) :
    ∃ g : G, (map (fun t => g • δ₁ t) atBot = map δ₂ atBot ∧
        map (fun t => g • δ₁ t) atTop = map δ₂ atTop) ∨
      (map (fun t => g • δ₁ t) atBot = map δ₂ atTop ∧
        map (fun t => g • δ₁ t) atTop = map δ₂ atBot) := by
  obtain ⟨e, he⟩ := hp.surjective (a 0)
  obtain ⟨c, ⟨-, hc⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨a, ha.continuous⟩ 0 e he
  obtain ⟨g₁, hg₁⟩ := exists_map_eq_smul_lift hp ha c.continuous hc h₁ hr₁ hb₁ ht₁
  obtain ⟨g₂, hg₂⟩ := exists_map_eq_smul_lift hp ha c.continuous hc h₂ hr₂ hb₂ ht₂
  have key : ∀ l : Filter ℝ, map (fun e => (g₂ * g₁⁻¹) • e) (map (fun s => g₁ • c s) l) =
      map (fun s => g₂ • c s) l := fun l => by
    simp only [map_map, Function.comp_def, mul_smul, inv_smul_smul]
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  have hm : ∀ l : Filter ℝ, map (fun t => (g₂ * g₁⁻¹) • δ₁ t) l =
    map (fun e => (g₂ * g₁⁻¹) • e) (map δ₁ l) := fun l => map_map.symm
  rcases hg₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hg₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp only [hm, h1, h2, h3, h4, key, and_self, true_or, or_true]

end ComplementaryLemmas
