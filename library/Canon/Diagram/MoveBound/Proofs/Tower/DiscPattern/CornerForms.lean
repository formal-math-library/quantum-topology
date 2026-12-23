/-
Forms, corners and faces of a truncated tetrahedron.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Placed
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.TruncatedTetrahedron
import Canon.Lemmas.StateCircles.ThreeTransitions
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Corners of truncated tetrahedra

Three sides meet at a corner of a truncated tetrahedron and determine it, a face is the hull of its
corners, and some form vanishes at a point of the intrinsic frontier.

## Main definitions

* `LowDimensionalTopology.Tower.formMap`, `LowDimensionalTopology.Tower.sumMap`: the forms as linear maps.

## Main results

* `LowDimensionalTopology.Tower.face_eq_convexHull`: a face is the hull of its corners.
-/

open Set NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {L : ι → Fin 4 → ℝ}

/-- A form as a linear map. -/
def formMap (L : ι → Fin 4 → ℝ) (i : Fin 4 ⊕ ι) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun := cutForm L i
  map_add' y z := by
    rcases i with a | i <;> simp [cutForm, add_mul, Finset.sum_add_distrib]
  map_smul' r y := by
    rcases i with a | i <;> simp [cutForm, Finset.mul_sum, mul_assoc]

/-- The values of a form as a linear map. -/
theorem formMap_apply (L : ι → Fin 4 → ℝ) (i : Fin 4 ⊕ ι) (y : Fin 4 → ℝ) :
    formMap L i y = cutForm L i y :=
  rfl

/-- The sum of the coordinates. -/
def sumMap : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ b, LinearMap.proj b

/-- The sum of the coordinates, written out. -/
theorem sumMap_apply (y : Fin 4 → ℝ) : sumMap y = ∑ b, y b := by
  simp [sumMap]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- No direction keeps the forms of a corner. -/
theorem eq_zero_of_cutSides (j : CutCorner L) {d : Fin 4 → ℝ} (hd : ∑ b, d b = 0)
    (hz : ∀ i ∈ cutSides L j, cutForm L i d = 0) : d = 0 := by
  rcases j with ⟨a, ha⟩ | ⟨⟨k, a, b⟩, ha, hb, hk⟩
  · have h0 : ∀ c, c ≠ a → d c = 0 := fun c hc => hz (.inl c) (by simp [cutSides, hc])
    rw [Finset.sum_eq_single a (fun c _ hc => h0 c hc) (by simp)] at hd
    funext c
    rcases eq_or_ne c a with rfl | hc
    · exact hd
    · exact h0 c hc
  · have hab : a ≠ b := by rintro rfl; linarith
    have h0 : ∀ c, c ≠ a → c ≠ b → d c = 0 := fun c h1 h2 =>
      hz (.inl c) (by simp [cutSides, h1, h2])
    have hs : ∀ g : Fin 4 → ℝ, ∑ c, d c * g c = d a * g a + d b * g b := fun g => by
      rw [← Finset.sum_pair (f := fun c => d c * g c) hab]
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [h0 c hc.1 hc.2]
    have e1 := hz (.inr k) (by simp [cutSides])
    change ∑ c, d c * L k c = 0 at e1
    have e2 := hs 1
    simp only [Pi.one_apply, mul_one, hd] at e2
    rw [hs, show d b = -d a by linarith] at e1
    have hda : d a * (L k a - L k b) = 0 := by linarith
    have hda' : d a = 0 := (mul_eq_zero.1 hda).resolve_right (by linarith)
    funext c
    rcases eq_or_ne c a with rfl | hca
    · exact hda'
    rcases eq_or_ne c b with rfl | hcb
    · show d c = 0; linarith
    · exact h0 c hca hcb

omit [Fintype ι] in
/-- A point with the forms of a corner is the corner. -/
theorem eq_cutPoint_of_cutSides (j : CutCorner L) {y : Fin 4 → ℝ} (hy : y ∈ sumOne)
    (hz : ∀ i ∈ cutSides L j, cutForm L i y = 0) : y = cutPoint L j := by
  refine sub_eq_zero.1 (eq_zero_of_cutSides j ?_ fun i hi => ?_)
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [show ∑ b, y b = 1 from hy, show ∑ b, cutPoint L j b = 1 from cutPoint_mem j, sub_self]
  · rw [← formMap_apply, map_sub, formMap_apply, formMap_apply, hz i hi,
      (cutForm_cutPoint j i).1 hi, sub_self]

omit [Fintype ι] in
/-- A corner has three forms. -/
theorem card_cutSides (j : CutCorner L) : (cutSides L j).card = 3 := by
  rcases j with ⟨a, ha⟩ | ⟨⟨k, a, b⟩, ha, hb, hk⟩
  · rw [cutSides, Finset.card_image_of_injective _ Sum.inl_injective]
    simp
  · have hab : a ≠ b := by rintro rfl; linarith
    rw [cutSides, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (by simp)]
    simp

omit [DecidableEq ι] in
/-- **A face of the body is the hull of its corners.** -/
theorem face_eq_convexHull [DecidableEq ι] (hL : IsSeparatedCuts L) (S : Set (Fin 4 ⊕ ι)) :
    {y | y ∈ cutBody L ∧ ∀ i ∈ S, cutForm L i y = 0} =
      convexHull ℝ (cutPoint L '' {j | ∀ i ∈ S, i ∈ cutSides L j}) := by
  refine Subset.antisymm (fun y hy => by_contra fun hn => ?_) (convexHull_min ?_ ?_)
  · obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((Set.toFinite _).isClosed_convexHull ℝ) hn
    have hF : IsAffineForm fun z => f z := fun a b r => by
      simp [map_add, map_smul]
    obtain ⟨j, hj, hle⟩ := hL.exists_corner_isMaxOn hF hy.1 hy.2
    have := hf _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
    linarith
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨cutPoint_mem_cutBody j, fun i hi => (cutForm_cutPoint j i).1 (hj i hi)⟩
  · intro a ha b hb r s hr hs hrs
    refine ⟨⟨?_, fun i => ?_⟩, fun i hi => ?_⟩
    · show ∑ c, (r • a + s • b) c = 1
      rw [← sumMap_apply, map_add, map_smul, map_smul, sumMap_apply, sumMap_apply,
        show ∑ c, a c = 1 from ha.1.1, show ∑ c, b c = 1 from hb.1.1]
      simpa using hrs
    · rw [← formMap_apply, map_add, map_smul, map_smul]
      exact add_nonneg (mul_nonneg hr (ha.1.2 i)) (mul_nonneg hs (hb.1.2 i))
    · rw [← formMap_apply, map_add, map_smul, map_smul, formMap_apply, formMap_apply,
        ha.2 i hi, hb.2 i hi]
      simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] [DecidableEq ι] in
/-- A nonnegative linear map that is positive somewhere is positive at the inner points. -/
theorem pos_of_mem_intrinsicInterior {s : Set E} {f : E →ₗ[ℝ] ℝ} (hs : ∀ z ∈ s, 0 ≤ f z)
    {y v : E} (hy : y ∈ intrinsicInterior ℝ s) (hv : v ∈ s) (hpos : 0 < f v) : 0 < f y := by
  obtain ⟨y', hy', rfl⟩ := mem_intrinsicInterior.1 hy
  let c : ℝ → affineSpan ℝ s := fun r =>
    ⟨AffineMap.lineMap (y' : E) v r,
      AffineMap.lineMap_mem r y'.2 (subset_affineSpan ℝ s hv)⟩
  have hc : Continuous c :=
    Continuous.subtype_mk AffineMap.lineMap_continuous _
  have h0 : c 0 = y' := Subtype.ext (by simp [c])
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto' 0 y' h0).eventually (mem_interior_iff_mem_nhds.1 hy'))
  have hm : (AffineMap.lineMap (y' : E) v (-(ε / 2)) : E) ∈ s :=
    hball (show dist (-(ε / 2)) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos] <;> linarith)
  have h1 := hs _ hm
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    at h1
  nlinarith [mul_pos hε hpos]

omit [DecidableEq ι] in
/-- A point on the rim of a face of a polytope has a further form vanishing. -/
theorem exists_zero_of_mem_intrinsicFrontier [DecidableEq ι] (hL : IsSeparatedCuts L)
    {e : (Fin 4 → ℝ) →ₗ[ℝ] E} (he : Function.Injective e) [FiniteDimensional ℝ E]
    (S : Set (Fin 4 ⊕ ι)) {z : E}
    (hz : z ∈ intrinsicFrontier ℝ (e '' {y | y ∈ cutBody L ∧ ∀ i ∈ S, cutForm L i y = 0})) :
    ∃ y ∈ cutBody L, (∀ i ∈ S, cutForm L i y = 0) ∧ e y = z ∧
      ∃ i ∉ S, cutForm L i y = 0 := by
  classical
  set A := e '' {y | y ∈ cutBody L ∧ ∀ i ∈ S, cutForm L i y = 0} with hA
  have hAc : IsClosed A := by
    rw [hA, face_eq_convexHull hL, e.image_convexHull]
    exact ((Set.toFinite _).image _).isClosed_convexHull ℝ
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 he)
  have hge : ∀ y, g (e y) = y := LinearMap.congr_fun hg
  rw [← intrinsicClosure_sdiff_intrinsicInterior,
    (hAc.preimage continuous_subtype_val).intrinsicClosure] at hz
  obtain ⟨⟨y, ⟨hy, hyS⟩, rfl⟩, hni⟩ := hz
  refine ⟨y, hy, hyS, rfl, by_contra fun hcon => hni ?_⟩
  push Not at hcon
  let M : AffineSubspace ℝ E :=
    { carrier := {w | e (g w) = w ∧ sumMap (g w) = 1 ∧ ∀ i ∈ S, formMap L i (g w) = 0}
      smul_vsub_vadd_mem' := fun r a b c ha hb hc => by
        simp only [vsub_eq_sub, vadd_eq_add, mem_ofPred_eq, map_add, map_smul, map_sub] at *
        refine ⟨by rw [ha.1, hb.1, hc.1], by rw [ha.2.1, hb.2.1, hc.2.1]; simp, fun i hi => ?_⟩
        rw [ha.2.2 i hi, hb.2.2 i hi, hc.2.2 i hi]
        simp }
  have hle : affineSpan ℝ A ≤ M := affineSpan_le.2 fun w hw => by
    obtain ⟨u, ⟨hu, huS⟩, rfl⟩ := hw
    exact ⟨by rw [hge], by rw [hge, sumMap_apply]; exact hu.1,
      fun i hi => by rw [hge]; exact huS i hi⟩
  refine mem_intrinsicInterior.2 ⟨⟨e y, subset_affineSpan ℝ A ⟨y, ⟨hy, hyS⟩, rfl⟩⟩, ?_, rfl⟩
  let U : Set (affineSpan ℝ A) := ⋂ i : {i // i ∉ S}, {w | 0 < formMap L i.1 (g (w : E))}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (((formMap L i.1).continuous_of_finiteDimensional.comp
      g.continuous_of_finiteDimensional).comp continuous_subtype_val)
  refine interior_maximal (fun w hw => ?_) hU (mem_iInter.2 fun i => ?_)
  · obtain ⟨h1, h2, h3⟩ := hle w.2
    refine ⟨g w, ⟨⟨by simpa [sumOne, sumMap_apply] using h2, fun i => ?_⟩, h3⟩, h1⟩
    by_cases hi : i ∈ S
    · exact (h3 i hi).ge
    · exact (mem_iInter.1 hw ⟨i, hi⟩).le
  · show 0 < formMap L i.1 (g (e y))
    rw [hge]
    exact (hy.2 i.1).lt_of_ne' (hcon i.1 i.2)

omit [Fintype ι] [DecidableEq ι] in
/-- A linear map carries segments to segments. -/
theorem image_segment_map (f : (Fin 4 → ℝ) →ₗ[ℝ] E) (a b : Fin 4 → ℝ) :
    f '' segment ℝ a b = segment ℝ (f a) (f b) :=
  image_segment ℝ f.toAffineMap a b

omit [Fintype ι] [DecidableEq ι] in
/-- A linear map carries open segments to open segments. -/
theorem image_openSegment_map (f : (Fin 4 → ℝ) →ₗ[ℝ] E) (a b : Fin 4 → ℝ) :
    f '' openSegment ℝ a b = openSegment ℝ (f a) (f b) :=
  image_openSegment ℝ f.toAffineMap a b

end LowDimensionalTopology.Tower
