/-
Oriented charts of the strata of a bordism off its ends.
-/
import Canon.Lemmas.DefectTQFT.Bord.TopIsoGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.VertexCharts

/-!
# The strata of a bordism off the ends

Every point of a decorated bordism off the two ends has an oriented chart of its stratum.  After a
cylinder is attached at each end such a point lies near a vertex off the ends, and there the bordism
is modelled on the defect data.

## Main result

* `DefectTQFT.DefectBordism.exists_isOriented`
-/

open SignedModel OrientedStratified
open scoped Manifold

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P R : StratifiedComplex L c}

/-- An isomorphism carries oriented charts at a point to oriented charts at its image. -/
theorem exists_isOriented_of_iso (E : Iso R P) {i k : ℕ} (hk : k + c = i) {z : R.indexSet i}
    {w : P.indexSet i} (hzw : E.toHomeomorph z.1 = w.1)
    {e : OpenPartialHomeomorph (R.indexSet i) (SignedModel (fullSpace k))} (hz : z ∈ e.source)
    (he : R.IsOriented Subtype.val e) :
    ∃ d : OpenPartialHomeomorph (P.indexSet i) (SignedModel (fullSpace k)),
      w ∈ d.source ∧ P.IsOriented Subtype.val d := by
  have hlab : ∀ z, z ∈ P.indexSet i ↔ E.toHomeomorph.symm z ∈ R.indexSet i := fun z => by
    have h := E.labelAt_eq (E.toHomeomorph.symm z)
    rw [E.toHomeomorph.apply_symm_apply] at h
    simp only [indexSet, Set.mem_ofPred_eq, h]
  refine ⟨(E.toHomeomorph.symm.subtype hlab).toOpenPartialHomeomorph ≫ₕ e,
    ⟨Set.mem_univ _, ?_⟩, (he.comp_iso (isPart_subtype hk) E).trans (fun z _ => ?_)
      (fun _ _ => rfl) fun _ _ h => ⟨h, rfl⟩⟩
  · change E.toHomeomorph.symm.subtype hlab w ∈ e.source
    convert hz
    exact Subtype.ext (by rw [← E.toHomeomorph.symm_apply_apply z.1, hzw]; rfl)
  · exact congrArg Subtype.val (E.toHomeomorph.apply_symm_apply z.1).symm

end StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- An isomorphism relative to the ends takes ends to ends. -/
theorem mem_ends_of_fixes {W V : DefectBordism M N} {e : Iso V.complex W.complex}
    (hM : e.Fixes M.complex.faces V.inMap W.inMap) (hN : e.Fixes N.complex.faces V.outMap W.outMap)
    {x : V.complex.Space} (hx : x ∈ V.ends) : e.toHomeomorph x ∈ W.ends := by
  have key : ∀ {B : Set (Finset ℕ)} {f g : ℕ → ℕ}, e.Fixes B f g → ∀ s ∈ B, Set.InjOn f s →
      V.complex.support x.1 = s.image f →
        W.complex.support (e.toHomeomorph x).1 = s.image g := by
    intro B f g h s hs hf hx
    obtain ⟨h1, h2⟩ := eq_markPoint_of_support x (hx ▸ x.2.2.2.1) hx.subset hf
    obtain ⟨z, hz, hz'⟩ := h s hs _ (fun v => x.2.1 (f v)) h2
    obtain rfl : z = x := Subtype.ext (hz.trans h1.symm)
    have h0 : ∀ v ∈ s, z.1 (f v) ≠ 0 := fun v hv =>
      (ne_zero_iff_mem_support z _).2 (hx ▸ Finset.mem_image_of_mem f hv)
    ext p
    rw [← ne_zero_iff_mem_support, hz', markPoint, Ne,
      Finset.sum_eq_zero_iff_of_nonneg fun v _ => z.2.1 (f v), Finset.mem_image]
    push Not
    exact ⟨fun ⟨v, hv, _⟩ => ⟨v, Finset.mem_filter.1 hv⟩,
      fun ⟨v, hv⟩ => ⟨v, Finset.mem_filter.2 hv, h0 v hv.1⟩⟩
  rcases hx with ⟨s, hs, hx⟩ | ⟨s, hs, hx⟩
  · exact .inl ⟨s, hs, key hM s hs (V.injOn_in.mono (coe_subset_vertices hs)) hx⟩
  · exact .inr ⟨s, hs, key hN s hs (V.injOn_out.mono (coe_subset_vertices hs)) hx⟩

/-- With a cylinder attached at each end, every point off the ends has a vertex off the ends. -/
theorem exists_notMem_endVertices (W : DefectBordism M N)
    {x : (((cylinder M).comp W).comp (cylinder N)).complex.Space}
    (hx : x ∉ (((cylinder M).comp W).comp (cylinder N)).ends) :
    ∃ v ∉ (((cylinder M).comp W).comp (cylinder N)).endVertices, 0 < x.1 v := by
  have hM := Prebordism.hasEnds_cylinder M
  have hN := Prebordism.hasEnds_cylinder N
  by_contra! h
  have hs := x.2.2.2.1
  have h' : ∀ v ∈ (((cylinder M).comp W).comp (cylinder N)).complex.support x.1,
      v ∈ (((cylinder M).comp W).comp (cylinder N)).endVertices := fun v hv => by_contra fun hv' =>
    (ne_zero_iff_mem_support x v).2 hv ((h v hv').antisymm (x.2.1 v))
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  rcases h' v hv with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
  · obtain ⟨t, ht, hts⟩ := Prebordism.exists_image_three (hM.comp W.hasEnds) hN hs
      (u := 3 * (3 * a)) hv fun v _ => by
        change 3 * W.outMap v + 2 ≠ _
        omega
    have hat : 3 * (3 * a) ∈ t := by
      rw [← hts] at hv
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hv
      obtain rfl : b = 3 * (3 * a) := Nat.eq_of_mul_eq_mul_left three_pos hab
      exact hb
    obtain ⟨q, hq, rfl⟩ := Prebordism.exists_image_three hM W.hasEnds ht hat fun v _ => by
      change 3 * v + 2 ≠ _
      omega
    have h0 : ∀ p ∈ q, p % 3 = 0 := fun p hp => by
      rcases h' (3 * (3 * p)) (hts ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)) with
        ⟨b, -, hb⟩ | ⟨b, -, hb⟩
      · change 3 * (3 * (3 * b)) = _ at hb
        omega
      · change 3 * (3 * b + 2) + 2 = _ at hb
        omega
    obtain ⟨h1, h2, -⟩ := Prebordism.exists_of_level hq h0
    refine hx (.inl ⟨_, h1, ?_⟩)
    conv_lhs => rw [← hts, ← h2, Finset.image_image, Finset.image_image]
    rfl
  · obtain ⟨t, ht, hts⟩ := Prebordism.exists_image_three_add_two (hM.comp W.hasEnds) hN hs
      (u := 3 * a + 2) hv fun v _ => by
        change 3 * v ≠ _
        omega
    have h0 : ∀ p ∈ t, p % 3 = 2 := fun p hp => by
      rcases h' (3 * p + 2) (hts ▸ Finset.mem_image_of_mem _ hp) with ⟨b, -, hb⟩ | ⟨b, -, hb⟩
      · change 3 * (3 * (3 * b)) = _ at hb
        omega
      · change 3 * (3 * b + 2) + 2 = _ at hb
        omega
    obtain ⟨h1, h2, -⟩ := Prebordism.exists_of_level ht h0
    refine hx (.inr ⟨_, h1, ?_⟩)
    conv_lhs => rw [← hts, ← h2, Finset.image_image]
    rfl

/-- Every point of a bordism off the ends has an oriented chart of its stratum. -/
theorem exists_isOriented (W : DefectBordism M N) {i : ℕ} {w : W.complex.indexSet i}
    (hw : w.1 ∉ W.ends) : ∃ e : OpenPartialHomeomorph (W.complex.indexSet i)
      (SignedModel (fullSpace i)), w ∈ e.source ∧ W.complex.IsOriented Subtype.val e := by
  obtain ⟨E, hM, hN⟩ := isoRelEnds_collared W
  let V := ((cylinder M).comp W).comp (cylinder N)
  change Iso V.complex W.complex at E
  let x : V.complex.Space := E.toHomeomorph.symm w.1
  have hx : x ∉ V.ends := fun h => hw (by
    have h' := mem_ends_of_fixes hM hN h
    rwa [E.toHomeomorph.apply_symm_apply] at h')
  obtain ⟨v, hv, hxv⟩ := exists_notMem_endVertices W hx
  rw [endVertices, Set.mem_union, not_or] at hv
  have hxi : x ∈ V.complex.indexSet i := by
    obtain ⟨y, hy, hyi⟩ := w.2
    refine ⟨y, ?_, hyi⟩
    rw [← hy, ← E.labelAt_eq, E.toHomeomorph.apply_symm_apply]
  obtain ⟨k, rfl, e, he, heo⟩ := StratifiedComplex.exists_isOriented (w := ⟨x, hxi⟩)
    (V.isModelled v (mem_vertices_of_mem x.2.2.2.1 ((ne_zero_iff_mem_support x v).1 hxv.ne'))
      hv.1 hv.2) hxv
  exact exists_isOriented_of_iso E rfl (E.toHomeomorph.apply_symm_apply w.1) he heo

end DefectBordism

end DefectTQFT
