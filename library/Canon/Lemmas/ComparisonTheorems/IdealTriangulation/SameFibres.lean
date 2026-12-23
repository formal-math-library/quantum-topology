/-
Continuous maps from a compact space with the same fibres.
-/
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# Maps with the same fibres

Two continuous maps from a compact space into Hausdorff spaces that identify the same points have
homeomorphic images.  When the images are neighbourhoods, this gives a chart of the first space with
values in the second.
-/

open Set Topology

namespace ComparisonTheorems.IdealTriangulation

variable {K X H : Type*} [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace H]
  [CompactSpace K] [T2Space X] [T2Space H] {g : K → X} {q : K → H}

/-- Two continuous maps from a compact space into Hausdorff spaces that identify the same points
have homeomorphic images. -/
theorem exists_range_homeomorph (hg : Continuous g) (hq : Continuous q)
    (h : ∀ a b, g a = g b ↔ q a = q b) :
    ∃ e : range g ≃ₜ range q, ∀ a, e ⟨g a, mem_range_self a⟩ = ⟨q a, mem_range_self a⟩ := by
  have hg' : IsQuotientMap (rangeFactorization g) :=
    .of_surjective_continuous rangeFactorization_surjective (hg.subtype_mk _)
  have hq' : IsQuotientMap (rangeFactorization q) :=
    .of_surjective_continuous rangeFactorization_surjective (hq.subtype_mk _)
  have h1 : ∀ a, q (mem_range_self (f := g) a).choose = q a := fun a =>
    (h _ _).1 (mem_range_self (f := g) a).choose_spec
  have h2 : ∀ a, g (mem_range_self (f := q) a).choose = g a := fun a =>
    (h _ _).2 (mem_range_self (f := q) a).choose_spec
  refine ⟨{
    toFun := fun y => ⟨q y.2.choose, mem_range_self _⟩
    invFun := fun y => ⟨g y.2.choose, mem_range_self _⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := hg'.continuous_iff.2 ?_
    continuous_invFun := hq'.continuous_iff.2 ?_ }, fun a => Subtype.ext (h1 a)⟩
  · rintro ⟨_, a, rfl⟩
    exact Subtype.ext ((h2 _).trans ((h _ _).2 (h1 a)))
  · rintro ⟨_, a, rfl⟩
    exact Subtype.ext ((h1 _).trans ((h _ _).1 (h2 a)))
  · exact (hq.subtype_mk fun a => mem_range_self a).congr fun a => Subtype.ext (h1 a).symm
  · exact (hg.subtype_mk fun a => mem_range_self a).congr fun a => Subtype.ext (h2 a).symm

/-- If two continuous maps from a compact space into Hausdorff spaces identify the same points, and
their images are neighbourhoods of the values at a point, then there is a chart that takes one value
to the other. -/
theorem exists_chart_of_same_fibres (hg : Continuous g) (hq : Continuous q)
    (h : ∀ a b, g a = g b ↔ q a = q b) {a : K} (ha : range g ∈ 𝓝 (g a)) (hb : range q ∈ 𝓝 (q a)) :
    ∃ Φ : OpenPartialHomeomorph X H, g a ∈ Φ.source ∧ Φ (g a) = q a := by
  obtain ⟨e, he⟩ := exists_range_homeomorph hg hq h
  let S : Set (range q) := Subtype.val ⁻¹' interior (range q)
  have hS : Subtype.val '' S = interior (range q) := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 interior_subset]
  have hmem : (⟨g a, mem_range_self a⟩ : range g) ∈ e ⁻¹' S := by
    rw [mem_preimage, he]
    exact mem_interior_iff_mem_nhds.2 hb
  have hU : Subtype.val '' (e ⁻¹' S) ∈ 𝓝 (g a) := by
    rw [← map_nhds_subtype_coe_eq_nhds (mem_range_self a) ha]
    exact Filter.image_mem_map
      (((isOpen_interior.preimage continuous_subtype_val).preimage e.continuous).mem_nhds hmem)
  let E : ↥(Subtype.val '' (e ⁻¹' S)) ≃ₜ ↥(interior (range q)) :=
    (IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
      ((e.subtype fun _ => Iff.rfl).trans
        ((IsEmbedding.subtypeVal.homeomorphImage S).trans (Homeomorph.setCongr hS)))
  obtain ⟨Φ, h1, h2, h3⟩ := TopManifold.exists_chart_of_nhds_homeomorph hU isOpen_interior E
  refine ⟨Φ, h1, (h3 _ (mem_of_mem_nhds hU) h1).trans ?_⟩
  have h4 : (IsEmbedding.subtypeVal.homeomorphImage (e ⁻¹' S)).symm ⟨g a, mem_of_mem_nhds hU⟩ =
      ⟨⟨g a, mem_range_self a⟩, hmem⟩ := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  change ((e ((IsEmbedding.subtypeVal.homeomorphImage (e ⁻¹' S)).symm _).1).1 : H) = q a
  rw [h4, he]

end ComparisonTheorems.IdealTriangulation
