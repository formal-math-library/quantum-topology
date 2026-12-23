/-
A surface of triangles near a vertex, seen from the vertex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CycleSide
import Canon.Lemmas.Jordan.ArcCycles
import Canon.Lemmas.Jordan.ArcChain
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A surface of triangles near a vertex

A convex body round a vertex `v` of a closed surface of triangles, missing the triangles away from
`v`, meets the surface in the cone from `v` on a Jordan curve, the part of its frontier on the
surface: seen from `v` this curve is the link of the vertex.

## Main results

* `LowDimensionalTopology.Tower.eq_of_mem_segment_frontier`: the frontier of a convex body seen from inside.
* `LowDimensionalTopology.Tower.inter_eq_convexJoin`, `LowDimensionalTopology.Tower.isJordanCurve_frontier_inter`.
-/

open Set Canon.TriangleSurface NormedSpace

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Two points of the frontier of a convex body on one ray from an interior point are equal. -/
theorem eq_of_mem_segment_frontier {P : Set Space3} (hP : Convex ℝ P) {v x y : Space3}
    (hv : v ∈ interior P) (hx : x ∈ frontier P) (hy : y ∈ P)
    (hxy : x ∈ segment ℝ v y) : x = y := by
  by_contra hne
  rcases eq_or_ne x v with rfl | hxv
  · exact hx.2 hv
  exact hx.2 (hP.openSegment_interior_closure_subset_interior hv (subset_closure hy)
    (mem_openSegment_of_ne_left_right (Ne.symm hxv) (Ne.symm hne) hxy))

/-- Points away from `v` in one direction from `v` lie on one segment from it. -/
theorem mem_segment_or_of_normalize_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v x y : E} (hx : x ≠ v) (hy : y ≠ v) (h : normalize (x - v) = normalize (y - v)) :
    x ∈ segment ℝ v y ∨ y ∈ segment ℝ v x := by
  have key : ∀ {a b : E}, b ≠ v → normalize (a - v) = normalize (b - v) → ‖a - v‖ ≤ ‖b - v‖ →
      a ∈ segment ℝ v b := fun {a b} hb hab hle => by
    have hb0 : 0 < ‖b - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
    refine ⟨1 - ‖a - v‖ / ‖b - v‖, ‖a - v‖ / ‖b - v‖, sub_nonneg.2 ((div_le_one hb0).2 hle),
      by positivity, sub_add_cancel _ _, ?_⟩
    have : (‖a - v‖ / ‖b - v‖) • (b - v) = a - v := by
      calc (‖a - v‖ / ‖b - v‖) • (b - v)
          = (‖a - v‖ / ‖b - v‖) • (‖b - v‖ • normalize (b - v)) := by rw [norm_smul_normalize]
        _ = ‖a - v‖ • normalize (a - v) := by rw [smul_smul, div_mul_cancel₀ _ hb0.ne', hab]
        _ = a - v := norm_smul_normalize _
    calc (1 - ‖a - v‖ / ‖b - v‖) • v + (‖a - v‖ / ‖b - v‖) • b
        = v + (‖a - v‖ / ‖b - v‖) • (b - v) := by module
      _ = a := by rw [this, add_sub_cancel]
  rcases le_total ‖x - v‖ ‖y - v‖ with hle | hle
  · exact .inl (key hy h hle)
  · exact .inr (key hx h.symm hle)

/-- A point of a segment from `v`, other than `v`, is in the direction of its end. -/
theorem normalize_eq_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v x y : E} (hx : x ≠ v) (h : x ∈ segment ℝ v y) :
    normalize (x - v) = normalize (y - v) := by
  obtain ⟨a, b, -, hb, hab, rfl⟩ := h
  have he : a • v + b • y - v = b • (y - v) := by
    rw [show a = 1 - b by linarith]
    module
  rw [he]
  refine normalize_smul_of_pos (hb.lt_of_ne fun hb0 => hx ?_) _
  rw [show a = 1 by linarith, ← hb0]
  simp

variable {T : Finset (Finset Space3)} (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
  (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
    convexHull ℝ ((s : Set Space3) ∩ t))
  (hS : IsSurface T) (hb : boundary T = ∅) {v : Space3} (hv : v ∈ vertices T) {P : Set Space3}
  (hP : Convex ℝ P) (hPc : IsCompact P) (hvP : v ∈ interior P)
  (hfar : ∀ t ∈ T, v ∉ t → Disjoint P (convexHull ℝ (t : Set Space3)))

include hS hb in
/-- The side opposite to `v` of a triangle at `v` is in a triangle away from `v`. -/
theorem exists_triangle_across {t : Finset Space3} (ht : t ∈ T) (hvt : v ∈ t) :
    ∃ s ∈ T, v ∉ s ∧ t.erase v ⊆ s := by
  have he2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, hS.card_eq t ht]
  have hdeg : degree T (t.erase v) = 2 := degree_eq_two_of_closed hS hb
    (mem_edges.2 ⟨he2, t, ht, Finset.erase_subset _ _⟩)
  obtain ⟨s, hs, hst⟩ := Finset.exists_mem_ne
    (show 1 < (T.filter (t.erase v ⊆ ·)).card by rw [← degree, hdeg]; norm_num) t
  obtain ⟨hsT, hes⟩ := Finset.mem_filter.1 hs
  refine ⟨s, hsT, fun hvs => hst (Finset.eq_of_subset_of_card_le ?_ (by
    rw [hS.card_eq s hsT, hS.card_eq t ht])).symm, hes⟩
  rw [← Finset.insert_erase hvt]
  exact Finset.insert_subset hvs hes

include hind in
/-- The vertex is off the hull of the opposite side. -/
theorem ne_of_mem_opposite {t : Finset Space3} (ht : t ∈ T) (hvt : v ∈ t) {y : Space3}
    (hy : y ∈ convexHull ℝ (t.erase v : Set Space3)) : y ≠ v := by
  rintro rfl
  have := ((hind t ht).convexHull_inter (t₁ := {y}) (t₂ := t.erase y) (by simpa using hvt)
    (Finset.erase_subset _ _)).symm.subset ⟨by simp, hy⟩
  simp at this

include hind hint in
/-- Two points of the link in one direction from the vertex are equal. -/
theorem eq_of_normalize_eq {t t' : Finset Space3} (ht : t ∈ T) (ht' : t' ∈ T) (hvt : v ∈ t)
    (hvt' : v ∈ t') {y y' : Space3} (hy : y ∈ convexHull ℝ (t.erase v : Set Space3))
    (hy' : y' ∈ convexHull ℝ (t'.erase v : Set Space3))
    (h : normalize (y - v) = normalize (y' - v)) : y = y' := by
  wlog hseg : y' ∈ segment ℝ v y generalizing t t' y y'
  · refine (this ht' ht hvt' hvt hy' hy h.symm ?_).symm
    exact (mem_segment_or_of_normalize_eq (ne_of_mem_opposite hind ht hvt hy)
      (ne_of_mem_opposite hind ht' hvt' hy') h).resolve_right hseg
  have hy't : y' ∈ convexHull ℝ (t : Set Space3) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hvt)
      (convexHull_mono (by simp) hy) hseg
  have hint' := hint t' ht' t ht
    ⟨convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset v t')) hy', hy't⟩
  rw [← Finset.coe_inter] at hint'
  have h₁ := ((hind t' ht').convexHull_inter (Finset.erase_subset v t')
    Finset.inter_subset_left).symm.subset ⟨hy', hint'⟩
  rw [← Finset.coe_inter] at h₁
  have hy'o : y' ∈ convexHull ℝ (t.erase v : Set Space3) := by
    refine convexHull_mono (Finset.coe_subset.2 fun z hz => ?_) h₁
    simp only [Finset.mem_inter, Finset.mem_erase] at hz
    exact Finset.mem_erase.2 ⟨hz.1.1, hz.2.2⟩
  by_contra hne
  obtain ⟨a, b, ha, hb', hab, he⟩ := hseg
  have ha0 : a ≠ 0 := fun ha0 => hne <| by
    rw [← he, ha0, show b = 1 by linarith]
    simp
  -- so `v` is on the line of the opposite side
  have hspan : v ∈ affineSpan ℝ (t.erase v : Set Space3) := by
    have hv' : v = AffineMap.lineMap y y' a⁻¹ := by
      have : y' - y = a • (v - y) := by
        rw [← he, show b = 1 - a by linarith]
        module
      rw [AffineMap.lineMap_apply_module', this, smul_smul, inv_mul_cancel₀ ha0, one_smul,
        sub_add_cancel]
    have hm := AffineMap.lineMap_mem (a⁻¹ : ℝ) (convexHull_subset_affineSpan (𝕜 := ℝ) _ hy)
      (convexHull_subset_affineSpan (𝕜 := ℝ) _ hy'o)
    rwa [← hv'] at hm
  have himg : ((↑) : t → Space3) '' (univ \ {⟨v, hvt⟩}) = (t.erase v : Set Space3) := by
    ext z
    simp [and_comm]
  exact (hind t ht).notMem_affineSpan_sdiff ⟨v, hvt⟩ univ (himg ▸ hspan)

include hS hb hP hPc hvP hfar in
/-- The link is outside the body, and each ray to it crosses the frontier once. -/
theorem exists_frontier_point {t : Finset Space3} (ht : t ∈ T) (hvt : v ∈ t) {y : Space3}
    (hy : y ∈ convexHull ℝ (t.erase v : Set Space3)) :
    ∃ x ∈ frontier P, x ∈ segment ℝ v y ∧ ∀ z ∈ segment ℝ v y, z ∈ P → z ∈ segment ℝ v x := by
  obtain ⟨s, hs, hvs, hes⟩ := exists_triangle_across hS hb ht hvt
  have hyP : y ∉ P := fun hyP => Set.disjoint_left.1 (hfar s hs hvs) hyP
    (convexHull_mono (Finset.coe_subset.2 hes) hy)
  obtain ⟨x, hxy, hx⟩ : ∃ x ∈ segment ℝ v y, x ∈ frontier P := by
    by_contra! hnone
    have hsub : segment ℝ v y ⊆ interior P ∪ Pᶜ := fun x hx => by
      by_cases hxP : x ∈ P
      · exact .inl (by_contra fun h => hnone x hx ⟨subset_closure hxP, h⟩)
      · exact .inr hxP
    rcases (convex_segment v y).isPreconnected.subset_or_subset isOpen_interior
        hPc.isClosed.isOpen_compl (Set.disjoint_left.2 fun z hz h => h (interior_subset hz)) hsub
      with h | h
    · exact hyP (interior_subset (h (right_mem_segment ℝ v y)))
    · exact h (left_mem_segment ℝ v y) (interior_subset hvP)
  refine ⟨x, hx, hxy, fun z hz hzP => ?_⟩
  rcases eq_or_ne z v with rfl | hzv
  · exact left_mem_segment ℝ _ x
  have hxv : x ≠ v := fun e => hx.2 (e ▸ hvP)
  rcases mem_segment_or_of_normalize_eq hzv hxv ((normalize_eq_of_mem_segment hzv hz).trans
    (normalize_eq_of_mem_segment hxv hxy).symm) with h | h
  · exact h
  · rw [eq_of_mem_segment_frontier hP hvP hx hzP h]
    exact right_mem_segment ℝ v z

include hS hb hP hPc hvP hfar in
/-- Near the vertex the surface is the cone on its part of the frontier. -/
theorem inter_eq_convexJoin :
    (⋃ t ∈ T, convexHull ℝ (t : Set Space3)) ∩ P =
      convexJoin ℝ {v} (frontier P ∩ ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) := by
  have hat : ∀ {t}, t ∈ T → ∀ {x}, x ∈ P → x ∈ convexHull ℝ (t : Set Space3) → v ∈ t :=
    fun ht x hxP hx => by_contra fun h => Set.disjoint_left.1 (hfar _ ht h) hxP hx
  ext x
  constructor
  · rintro ⟨hxS, hxP⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxS
    have hvt := hat ht hxP hxt
    have hrest : (t.erase v : Set Space3).Nonempty := Finset.coe_nonempty.2 (Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hvt, hS.card_eq t ht]; norm_num))
    have hjoin : convexHull ℝ (t : Set Space3) =
        convexJoin ℝ {v} (convexHull ℝ (t.erase v : Set Space3)) := by
      rw [← convexHull_insert hrest, ← Finset.coe_insert, Finset.insert_erase hvt]
    obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.1 (hjoin.subset hxt)
    rw [mem_singleton_iff.1 ha] at hxy
    obtain ⟨w, hw, hwy, hseg⟩ := exists_frontier_point hS hb hP hPc hvP hfar ht hvt hy
    refine mem_convexJoin.2 ⟨v, rfl, w, ⟨hw, mem_biUnion ht ?_⟩, hseg x hxy hxP⟩
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hvt)
      (convexHull_mono (by simp) hy) hwy
  · intro hx
    obtain ⟨a, ha, w, ⟨hw, hwS⟩, hxw⟩ := mem_convexJoin.1 hx
    rw [mem_singleton_iff.1 ha] at hxw
    obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 hwS
    have hwP : w ∈ P := hPc.isClosed.frontier_subset hw
    refine ⟨mem_biUnion ht ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (hat ht hwP hwt)) hwt hxw), ?_⟩
    exact hP.segment_subset (interior_subset hvP) hwP hxw

include hind hint hS hb hv in
/-- The link of a vertex is a Jordan curve. -/
theorem isJordanCurve_link :
    Jordan.IsJordanCurve
      (⋃ e ∈ (T.filter (v ∈ ·)).image fun t => t.erase v, convexHull ℝ (e : Set Space3)) := by
  classical
  set L := (T.filter (v ∈ ·)).image fun t => t.erase v with hL
  have hLmem : ∀ {e}, e ∈ L ↔ ∃ t ∈ T, v ∈ t ∧ t.erase v = e := by simp [hL, and_assoc]
  have hcard : ∀ e ∈ L, e.card = 2 := fun e he => by
    obtain ⟨t, ht, hvt, rfl⟩ := hLmem.1 he
    rw [Finset.card_erase_of_mem hvt, hS.card_eq t ht]
  choose! a b hab using fun e he => Finset.card_eq_two.1 (hcard e he)
  have hseg : ∀ e ∈ L, convexHull ℝ (e : Set Space3) = segment ℝ (a e) (b e) := fun e he => by
    conv_lhs => rw [(hab e he).2, Finset.coe_pair]
    exact convexHull_pair ..
  have hends : ∀ e ∈ L, ∀ x, x = a e ∨ x = b e ↔ x ∈ e := fun e he x => by
    conv_rhs => rw [(hab e he).2]
    simp
  obtain ⟨𝒞, hfin, hcur, hdis, hun⟩ := Jordan.exists_curves_of_arc_cycles (I := L)
    (A := fun e => convexHull ℝ (e : Set Space3)) (a := a) (b := b)
    (fun e he => by rw [hseg e he]; exact Jordan.isArc_segment (hab e he).1)
    (fun e he f hf hef x hx => by
      rw [hends e he]
      obtain ⟨t, ht, hvt, rfl⟩ := hLmem.1 he
      obtain ⟨t', ht', hvt', rfl⟩ := hLmem.1 hf
      have h := hint t ht t' ht' ⟨convexHull_mono (by simp) hx.1, convexHull_mono (by simp) hx.2⟩
      rw [← Finset.coe_inter] at h
      have h₁ := ((hind t ht).convexHull_inter (Finset.erase_subset v t)
        Finset.inter_subset_left).symm.subset ⟨hx.1, h⟩
      rw [← Finset.coe_inter] at h₁
      have hlt : (t.erase v ∩ (t ∩ t')).card ≤ 1 := by
        by_contra hgt
        refine hef (Finset.eq_of_subset_of_card_le (fun z hz => ?_)
          (by rw [hcard _ he, hcard _ hf]))
        have := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
          rw [hcard _ he]; omega) : t.erase v ∩ (t ∩ t') = t.erase v) ▸ hz
        simp only [Finset.mem_inter, Finset.mem_erase] at this ⊢
        exact ⟨this.1.1, this.2.2⟩
      obtain ⟨z, hz⟩ : (t.erase v ∩ (t ∩ t')).Nonempty := by
        by_contra h'
        simp [Finset.not_nonempty_iff_eq_empty.1 h'] at h₁
      rw [show t.erase v ∩ (t ∩ t') = {z} from Finset.eq_singleton_iff_unique_mem.2
        ⟨hz, fun y hy => Finset.card_le_one.1 hlt y hy z hz⟩] at h₁
      rw [show x = z by simpa using h₁]
      exact (Finset.mem_inter.1 hz).1)
    (fun e he x hx => by
      rw [hends e he] at hx
      obtain ⟨t, ht, hvt, rfl⟩ := hLmem.1 he
      obtain ⟨hxv, hxt⟩ := Finset.mem_erase.1 hx
      have he' : ({v, x} : Finset Space3) ∈ edges T :=
        mem_edges.2 ⟨Finset.card_pair hxv.symm, t, ht, by simp [Finset.insert_subset_iff, hvt, hxt]⟩
      have hdeg := degree_eq_two_of_closed hS hb he'
      obtain ⟨s, hs, hst⟩ := Finset.exists_mem_ne
        (show 1 < (T.filter (({v, x} : Finset Space3) ⊆ ·)).card by rw [← degree, hdeg]; norm_num) t
      obtain ⟨hsT, hvxs⟩ := Finset.mem_filter.1 hs
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hvxs
      have hsL : s.erase v ∈ L := hLmem.2 ⟨s, hsT, hvxs.1, rfl⟩
      refine ⟨s.erase v, ⟨hsL, fun h => hst ?_, (hends _ hsL x).2
        (Finset.mem_erase.2 ⟨hxv, hvxs.2⟩)⟩, ?_⟩
      · rw [← Finset.insert_erase hvxs.1, h, Finset.insert_erase hvt]
      rintro f ⟨hf, hfe, hxf⟩
      rw [hends f hf] at hxf
      obtain ⟨u, hu, hvu, rfl⟩ := hLmem.1 hf
      have hcard2 : T.filter (({v, x} : Finset Space3) ⊆ ·) = {t, s} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by
          rw [← degree, hdeg, Finset.card_pair hst.symm])).symm
        simp [Finset.insert_subset_iff, ht, hvt, hxt, hsT, hvxs.1, hvxs.2]
      have hu' : u ∈ T.filter (({v, x} : Finset Space3) ⊆ ·) := Finset.mem_filter.2
        ⟨hu, by simp [Finset.insert_subset_iff, hvu, (Finset.mem_erase.1 hxf).2]⟩
      rw [hcard2] at hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      exact hu'.elim (fun h => absurd (by rw [h]) hfe) fun h => by rw [h])
  -- the link is connected
  have hpre : IsPreconnected (⋃ e ∈ (L : Set (Finset Space3)), convexHull ℝ (e : Set Space3)) := by
    refine IsPreconnected.biUnion_of_reflTransGen
      (fun e _ => (convex_convexHull ℝ _).isPreconnected) fun e he f hf => ?_
    obtain ⟨t, ht, hvt, rfl⟩ := hLmem.1 he
    obtain ⟨t', ht', hvt', rfl⟩ := hLmem.1 hf
    induction hS.star_connected v t ht hvt t' ht' hvt' with
    | refl => exact .refl
    | @tail y z hy hyz ih =>
      obtain ⟨hyT, hzT, g, hg, hvg, hgy, hgz⟩ := hyz
      have hvy : v ∈ y := hgy hvg
      refine (ih hyT hvy (hLmem.2 ⟨y, hyT, hvy, rfl⟩)).tail ?_
      obtain ⟨p, hp⟩ : (g.erase v).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hvg, (mem_edges.1 hg).1]; norm_num)
      exact ⟨⟨p, subset_convexHull ℝ _ (Finset.erase_subset_erase v hgy hp),
        subset_convexHull ℝ _ (Finset.erase_subset_erase v hgz hp)⟩, hLmem.2 ⟨y, hyT, hvy, rfl⟩⟩
  have hne : (⋃ e ∈ L, convexHull ℝ (e : Set Space3)).Nonempty := by
    obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
    obtain ⟨y, hy⟩ : (t.erase v).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hvt, hS.card_eq t ht]; norm_num)
    exact ⟨y, mem_biUnion (hLmem.2 ⟨t, ht, hvt, rfl⟩) (subset_convexHull ℝ _ hy)⟩
  rw [← hun] at hne ⊢
  obtain ⟨x, C, hC, hxC⟩ := hne
  have hclosed : ∀ D ∈ 𝒞, IsClosed D := fun D hD => by
    obtain ⟨γ, hγ, -, rfl⟩ := hcur D hD
    exact (isCompact_range hγ).isClosed
  convert hcur C hC
  refine Subset.antisymm (fun z ⟨D, hD, hzD⟩ => ?_) (subset_sUnion_of_mem hC)
  by_contra hzC
  have hrest : IsClosed (⋃ D ∈ 𝒞 \ {C}, D) :=
    hfin.sdiff.isClosed_biUnion fun D hD => hclosed D hD.1
  rw [show (⋃ e ∈ (L : Set (Finset Space3)), convexHull ℝ (e : Set Space3)) = ⋃₀ 𝒞 by
    rw [hun]; rfl, isPreconnected_closed_iff] at hpre
  obtain ⟨y, -, hyC, hyr⟩ := hpre C _ (hclosed C hC) hrest (fun y ⟨E, hE, hyE⟩ => by
      by_cases h : E = C
      · exact .inl (h ▸ hyE)
      · exact .inr (mem_biUnion ⟨hE, h⟩ hyE))
    ⟨x, ⟨C, hC, hxC⟩, hxC⟩
    ⟨z, ⟨D, hD, hzD⟩, mem_biUnion ⟨hD, fun h => hzC (h ▸ hzD)⟩ hzD⟩
  obtain ⟨E, ⟨hE, hEC⟩, hyE⟩ := mem_iUnion₂.1 hyr
  exact Set.disjoint_left.1 (hdis hE hC hEC) hyE hyC

include hind hint hS hb hv hP hPc hvP hfar in
/-- The part of the frontier on the surface is a Jordan curve. -/
theorem isJordanCurve_frontier_inter :
    Jordan.IsJordanCurve (frontier P ∩ ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) := by
  classical
  obtain ⟨γ, hγ, hγi, hγr⟩ := isJordanCurve_link hind hint hS hb hv
  set W := frontier P ∩ ⋃ t ∈ T, convexHull ℝ (t : Set Space3)
  have hW : IsCompact W := by
    refine (hPc.of_isClosed_subset isClosed_frontier hPc.isClosed.frontier_subset).inter_right ?_
    exact T.finite_toSet.isClosed_biUnion fun t _ =>
      (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hWv : ∀ x ∈ W, x ≠ v := fun x hx e => hx.1.2 (e ▸ hvP)
  have hinj : InjOn (fun x => normalize (x - v)) W := fun x hx y hy h => by
    rcases mem_segment_or_of_normalize_eq (hWv x hx) (hWv y hy) h with h | h
    · exact eq_of_mem_segment_frontier hP hvP hx.1
        (hPc.isClosed.frontier_subset hy.1) h
    · exact (eq_of_mem_segment_frontier hP hvP hy.1
        (hPc.isClosed.frontier_subset hx.1) h).symm
  have hlink : ∀ z, ∃ t ∈ T, v ∈ t ∧ γ z ∈ convexHull ℝ (t.erase v : Set Space3) := fun z => by
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (hγr.subset (mem_range_self z))
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
    exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2, hze⟩
  have hexit : ∀ z, ∃ x ∈ W, normalize (x - v) = normalize (γ z - v) := fun z => by
    obtain ⟨t, ht, hvt, hz⟩ := hlink z
    obtain ⟨x, hx, hxz, -⟩ := exists_frontier_point hS hb hP hPc hvP hfar ht hvt hz
    have hxW : x ∈ W := ⟨hx, mem_biUnion ht ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ hvt) (convexHull_mono (by simp) hz) hxz)⟩
    exact ⟨x, hxW, normalize_eq_of_mem_segment (hWv x hxW) hxz⟩
  have hback : ∀ x ∈ W, ∃ z, normalize (x - v) = normalize (γ z - v) := fun x hx => by
    have hxJ := (inter_eq_convexJoin hS hb hP hPc hvP hfar).symm.subset
      (subset_convexJoin_right (singleton_nonempty v) hx)
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxJ.1
    have hvt : v ∈ t := by_contra fun h => Set.disjoint_left.1 (hfar t ht h) hxJ.2 hxt
    have hrest : (t.erase v : Set Space3).Nonempty := Finset.coe_nonempty.2 (Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hvt, hS.card_eq t ht]; norm_num))
    rw [← Finset.insert_erase hvt, Finset.coe_insert, convexHull_insert hrest,
      mem_convexJoin] at hxt
    obtain ⟨a, ha, y, hy, hxy⟩ := hxt
    rw [mem_singleton_iff.1 ha] at hxy
    obtain ⟨z, rfl⟩ := hγr.symm.subset
      (mem_biUnion (Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, hvt⟩, rfl⟩) hy)
    exact ⟨z, normalize_eq_of_mem_segment (hWv x hx) hxy⟩
  choose f hf hfn using hexit
  have hrange : range f = W := Subset.antisymm (range_subset_iff.2 hf) fun x hx => by
    obtain ⟨z, hz⟩ := hback x hx
    exact ⟨z, hinj (hf z) hx ((hfn z).trans hz.symm)⟩
  refine ⟨f, ?_, fun z z' h => hγi ?_, hrange⟩
  · -- the inverse of a map of a compact set
    have : CompactSpace W := isCompact_iff_compactSpace.1 hW
    let g : W → Space3 := fun x => normalize ((x : Space3) - v)
    have hg : Continuous g := by
      show Continuous fun x : W => ‖(x : Space3) - v‖⁻¹ • ((x : Space3) - v)
      exact ((continuous_subtype_val.sub continuous_const).norm.inv₀ fun x =>
        norm_ne_zero_iff.2 (sub_ne_zero.2 (hWv x x.2))).smul
          (continuous_subtype_val.sub continuous_const)
    have hemb : Topology.IsClosedEmbedding g :=
      hg.isClosedEmbedding fun x y h => Subtype.ext (hinj x.2 y.2 h)
    refine continuous_subtype_val.comp (f := fun z => (⟨f z, hf z⟩ : W)) ?_
    rw [hemb.isInducing.continuous_iff]
    have hγv : ∀ z, γ z ≠ v := fun z => by
      obtain ⟨t, ht, hvt, hz⟩ := hlink z
      exact ne_of_mem_opposite hind ht hvt hz
    refine Continuous.congr (f := fun z => ‖γ z - v‖⁻¹ • (γ z - v)) ?_ fun z => (hfn z).symm
    exact ((hγ.sub continuous_const).norm.inv₀ fun z =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 (hγv z))).smul (hγ.sub continuous_const)
  · obtain ⟨t, ht, hvt, hz⟩ := hlink z
    obtain ⟨t', ht', hvt', hz'⟩ := hlink z'
    exact eq_of_normalize_eq hind hint ht ht' hvt hvt' hz hz'
      ((hfn z).symm.trans ((congrArg (fun x => normalize (x - v)) h).trans (hfn z')))

end LowDimensionalTopology.Tower
