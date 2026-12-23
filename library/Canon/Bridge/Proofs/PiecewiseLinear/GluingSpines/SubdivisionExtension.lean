/-
Subdivisions of full subcomplexes extend, and piecewise affine bijections are linear on faces.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Vocabulary
import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex

/-!
# Extending subdivisions

Let the faces of a complex with all vertices in a set `Q` fill `Q`.  A subdivision of this
subcomplex extends to the whole complex: a new face is a face of the given subdivision together
with the centres of a chain of faces outside the subcomplex, each of them containing it.

## Main results

* `Canon.GluingSpines.exists_extension`: the extension.
* `Canon.GluingSpines.exists_extension_of_centres`: the extension with given centres.
* `Canon.GluingSpines.exists_common_subdivisions`: a piecewise affine bijection of finite
  polyhedra carries the faces of a subdivision affinely onto those of a subdivision.
-/

noncomputable section

open Set Geometry Function
open Canon.Ends

namespace Canon.GluingSpines

/-- A mean of a point and some values in a convex hull is in it. -/
theorem add_sum_smul_mem_convexHull {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {z : E} {C : Finset ι} {l : ι → ℝ} {f : ι → E} {a : ℝ}
    (hz : z ∈ convexHull ℝ S) (hf : ∀ i ∈ C, f i ∈ convexHull ℝ S) (ha : 0 ≤ a)
    (hl : ∀ i ∈ C, 0 ≤ l i) (h1 : a + ∑ i ∈ C, l i = 1) :
    a • z + ∑ i ∈ C, l i • f i ∈ convexHull ℝ S := by
  have key := (convex_convexHull ℝ S).sum_mem (t := Finset.insertNone C)
    (w := fun o ↦ o.elim a l) (z := fun o ↦ o.elim z f) ?_ ?_ ?_
  · simpa [Finset.sum_insertNone] using key
  · rintro (_ | i) hi
    · exact ha
    · exact hl i (Finset.some_mem_insertNone.1 hi)
  · simpa [Finset.sum_insertNone] using h1
  · rintro (_ | i) hi
    · exact hz
    · exact hf i (Finset.some_mem_insertNone.1 hi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {Q : Set E}

/-- The weights of a point on chains are the same for any two chains. -/
theorem chain_weights_unique (hc : IsCentreMap K c) {C D : Finset (Finset E)}
    (hC : IsFaceChain K C) (hD : IsFaceChain K D) {l m : Finset E → ℝ}
    (hl : ∀ s, 0 ≤ l s) (hm : ∀ s, 0 ≤ m s) (hl0 : ∀ s ∉ C, l s = 0) (hm0 : ∀ s ∉ D, m s = 0)
    (hl1 : ∑ s ∈ C, l s = 1) (hm1 : ∑ s ∈ D, m s = 1)
    (h : ∑ s ∈ C, l s • c s = ∑ s ∈ D, m s • c s) : l = m := by
  have hext := hc.weights_ext (F := C ∪ D)
    (fun s hs ↦ (Finset.mem_union.1 hs).elim (hC.1 s) (hD.1 s))
    (fun s _ ↦ hl s) (fun s _ ↦ hm s)
    (fun s _ t _ hs ht ↦ hC.2 s (by_contra fun h ↦ hs (hl0 s h)) t
      (by_contra fun h ↦ ht (hl0 t h)))
    (fun s _ t _ hs ht ↦ hD.2 s (by_contra fun h ↦ hs (hm0 s h)) t
      (by_contra fun h ↦ ht (hm0 t h))) fun z ↦ ?_
  · funext s
    by_cases hs : s ∈ C ∪ D
    · exact hext s hs
    · rw [Finset.notMem_union] at hs
      rw [hl0 s hs.1, hm0 s hs.2]
  · rw [← Finset.sum_subset Finset.subset_union_left (fun s _ hs ↦ by rw [hl0 s hs, zero_mul]),
      ← Finset.sum_subset Finset.subset_union_right (fun s _ hs ↦ by rw [hm0 s hs, zero_mul])]
    obtain ⟨t, ht, hlt⟩ := hC.exists_top (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
    obtain ⟨t', ht', hmt⟩ := hD.exists_top (Finset.nonempty_of_sum_ne_zero (hm1 ▸ one_ne_zero))
    rw [← (hc.bary_sum (hC.1 t ht) (fun s hs ↦ ⟨hC.1 s hs, hlt s hs⟩) (fun s _ ↦ hl s) hl1).2,
      ← (hc.bary_sum (hD.1 t' ht') (fun s hs ↦ ⟨hD.1 s hs, hmt s hs⟩) (fun s _ ↦ hm s) hm1).2, h]

omit [DecidableEq E] in
/-- The space of the faces with vertices in a set. -/
theorem space_restrict : (restrict K Q).space = fullSet K Q :=
  rfl

omit [DecidableEq E] in
/-- A face with a point of its open part in the subcomplex is in it. -/
theorem coe_subset_of_mem_openFace (hQ : fullSet K Q = Q) {s : Finset E} (hs : s ∈ K.faces)
    {z : E} (hz : z ∈ openFace s) (hzQ : z ∈ Q) : ↑s ⊆ Q := by
  rw [← hQ] at hzQ
  obtain ⟨t, ⟨ht, htQ⟩, hzt⟩ := mem_iUnion₂.1 hzQ
  exact (Finset.coe_subset.2 (face_subset_of_mem hs ht hz hzt)).trans htQ

variable {L' : SimplicialComplex ℝ E}

/-- A face of the given subdivision and a chain of faces outside the subcomplex that contain it. -/
structure IsExtensionPair (K L' : SimplicialComplex ℝ E) (Q : Set E) (T : Finset E)
    (C : Finset (Finset E)) : Prop where
  /-- The first part is a face of the subdivision or empty. -/
  base : T ∈ L'.faces ∨ T = ∅
  /-- The second part is a chain. -/
  chain : IsFaceChain K C
  /-- The faces of the chain are outside. -/
  outside : ∀ s ∈ C, ¬ ↑s ⊆ Q
  /-- They contain the first part. -/
  base_subset : ∀ s ∈ C, ↑T ⊆ convexHull ℝ (s : Set E)

omit [DecidableEq E] in
/-- The vertices of the first part lie in the subcomplex. -/
theorem IsExtensionPair.subset_set (hQ : fullSet K Q = Q)
    (hsub : IsSubdivision L' (restrict K Q)) {T : Finset E} {C : Finset (Finset E)}
    (h : IsExtensionPair K L' Q T C) : ↑T ⊆ Q := by
  rcases h.base with hT | rfl
  · rw [← hQ, ← space_restrict, ← hsub.space_eq]
    exact fun v hv ↦ L'.convexHull_subset_space hT (subset_convexHull ℝ _ hv)
  · simp

omit [DecidableEq E] in
/-- The centres of the chain lie outside the subcomplex. -/
theorem IsExtensionPair.centre_notMem (hc : IsCentreMap K c) (hQ : fullSet K Q = Q)
    {T : Finset E} {C : Finset (Finset E)} (h : IsExtensionPair K L' Q T C) {s : Finset E}
    (hs : s ∈ C) : c s ∉ Q :=
  fun hcs ↦ h.outside s hs
    (coe_subset_of_mem_openFace hQ (h.chain.1 s hs) (hc s (h.chain.1 s hs)) hcs)

/-- The vertices of both parts lie in the largest face of the chain. -/
theorem IsExtensionPair.subset_top (hc : IsCentreMap K c) {T : Finset E}
    {C : Finset (Finset E)} (h : IsExtensionPair K L' Q T C) {t : Finset E} (ht : t ∈ C)
    (hle : ∀ s ∈ C, s ⊆ t) : ((T ∪ C.image c : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) := by
  rw [Finset.coe_union, Finset.coe_image, union_subset_iff]
  refine ⟨h.base_subset t ht, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact convexHull_mono (Finset.coe_subset.2 (hle s hs))
    (openFace_subset_convexHull s (hc s (h.chain.1 s hs)))

/-- The two parts are disjoint. -/
theorem IsExtensionPair.disjoint (hc : IsCentreMap K c) (hQ : fullSet K Q = Q)
    (hsub : IsSubdivision L' (restrict K Q)) {T : Finset E} {C : Finset (Finset E)}
    (h : IsExtensionPair K L' Q T C) : Disjoint T (C.image c) := by
  rw [Finset.disjoint_left]
  intro v hv hvC
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hvC
  exact h.centre_notMem hc hQ hs (h.subset_set hQ hsub hv)

/-- A sum over both parts is the sum over the first and that over the chain. -/
theorem IsExtensionPair.sum_eq (hc : IsCentreMap K c) (hQ : fullSet K Q = Q)
    (hsub : IsSubdivision L' (restrict K Q)) {T : Finset E} {C : Finset (Finset E)}
    (h : IsExtensionPair K L' Q T C) {M : Type*} [AddCommMonoid M] (f : E → M) :
    ∑ v ∈ T ∪ C.image c, f v = ∑ v ∈ T, f v + ∑ s ∈ C, f (c s) := by
  rw [Finset.sum_union (h.disjoint hc hQ hsub), Finset.sum_image (hc.injOn.mono h.chain.1)]

open Classical in
/-- A combination on both parts as one on a chain: the weights at the chain stay, the faces in
the subcomplex take the rest. -/
theorem IsExtensionPair.exists_split (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (hQ : fullSet K Q = Q) (hsub : IsSubdivision L' (restrict K Q)) {T : Finset E}
    {C : Finset (Finset E)} (h : IsExtensionPair K L' Q T C) {w : E → ℝ}
    (hw : ∀ v ∈ T ∪ C.image c, 0 ≤ w v) (hw1 : ∑ v ∈ T ∪ C.image c, w v = 1) :
    ∃ (D : Finset (Finset E)) (l : Finset E → ℝ), IsFaceChain K D ∧
      (∀ s, 0 ≤ l s) ∧ (∀ s ∉ D, l s = 0) ∧ ∑ s ∈ D, l s = 1 ∧
      ∑ s ∈ D, l s • c s = ∑ v ∈ T ∪ C.image c, w v • v ∧
      (∀ s, ¬ ↑s ⊆ Q → l s = if s ∈ C then w (c s) else 0) ∧
      ∑ s ∈ hK.toFinset.filter (fun s : Finset E ↦ ↑s ⊆ Q), l s = ∑ v ∈ T, w v ∧
      ∑ s ∈ hK.toFinset.filter (fun s : Finset E ↦ ↑s ⊆ Q), l s • c s = ∑ v ∈ T, w v • v := by
  set P := hK.toFinset.filter (fun s : Finset E ↦ ↑s ⊆ Q)
  rw [h.sum_eq hc hQ hsub] at hw1 ⊢
  have hwC : ∀ s ∈ C, 0 ≤ w (c s) := fun s hs ↦
    hw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c hs))
  have hwT : ∀ v ∈ T, 0 ≤ w v := fun v hv ↦ hw v (Finset.mem_union_left _ hv)
  have hCP : Disjoint P C := Finset.disjoint_left.2 fun s hs hsC ↦
    h.outside s hsC (Finset.mem_filter.1 hs).2
  -- a chain in the subcomplex for the first part
  obtain ⟨R, m, hR, hRP, hRC, hm, hm0, hm1, hmz⟩ : ∃ (R : Finset (Finset E))
      (m : Finset E → ℝ), IsFaceChain K R ∧ R ⊆ P ∧
      (∀ r ∈ R, ∀ s ∈ C, r ⊆ s) ∧ (∀ s, (0 : ℝ) ≤ m s) ∧ (∀ s ∉ R, m s = 0) ∧
      ∑ s ∈ R, m s = ∑ v ∈ T, w v ∧ ∑ s ∈ R, m s • c s = ∑ v ∈ T, w v • v := by
    set a := ∑ v ∈ T, w v
    by_cases ha : a = 0
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg hwT).1 ha
      refine ⟨∅, 0, ⟨by simp, by simp⟩, by simp, by simp, fun _ ↦ le_rfl, fun _ _ ↦ rfl,
        by simp [ha], ?_⟩
      rw [Finset.sum_empty, Finset.sum_eq_zero fun v hv ↦ by rw [hz v hv, zero_smul]]
    have hT : T ∈ L'.faces := h.base.resolve_right fun h0 ↦ ha (by simp [a, h0])
    set z := ∑ v ∈ T, (w v / a) • v with hzdef
    have hzT : z ∈ convexHull ℝ (T : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun v hv ↦ div_nonneg (hwT v hv) (Finset.sum_nonneg hwT))
        (by rw [← Finset.sum_div, div_self ha]) fun v hv ↦ subset_convexHull ℝ _ hv
    have hzQ : z ∈ Q := by
      rw [← hQ, ← space_restrict, ← hsub.space_eq]
      exact L'.convexHull_subset_space hT hzT
    obtain ⟨u, hu, hzu⟩ := exists_face_mem_openFace K
      (mem_iUnion₂.2 (by
        obtain ⟨t, ⟨ht, -⟩, hzt⟩ := mem_iUnion₂.1 (hQ.symm ▸ hzQ : z ∈ fullSet K Q)
        exact ⟨t, ht, hzt⟩))
    have huQ := coe_subset_of_mem_openFace hQ hu hzu hzQ
    obtain ⟨R, hR, -, hRu, hzR⟩ := exists_chain_mem_convexHull hc hu hzu
    obtain ⟨m, hm, hm0, hm1, hmz⟩ := hc.exists_weights hR.1 hzR
    refine ⟨R, fun s ↦ a * m s, hR, fun r hr ↦ Finset.mem_filter.2 ⟨hK.mem_toFinset.2 (hR.1 r hr),
      (Finset.coe_subset.2 (hRu r hr)).trans huQ⟩, fun r hr s hs ↦ (hRu r hr).trans
        (face_subset_of_mem hu (h.chain.1 s hs) hzu (convexHull_min (h.base_subset s hs)
          (convex_convexHull ℝ _) hzT)),
      fun s ↦ mul_nonneg (Finset.sum_nonneg hwT) (hm s), fun s hs ↦ by simp [hm0 s hs],
      by rw [← Finset.mul_sum, hm1, mul_one], ?_⟩
    simp only [mul_smul]
    rw [← Finset.smul_sum, hmz, hzdef, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul, mul_div_cancel₀ _ ha]
  have hRC' : Disjoint R C := Finset.disjoint_of_subset_left hRP hCP
  refine ⟨R ∪ C, fun s ↦ m s + if s ∈ C then w (c s) else 0, ?_, fun s ↦ ?_, fun s hs ↦ ?_,
    ?_, ?_, fun s hs ↦ ?_, ?_, ?_⟩
  · refine ⟨fun s hs ↦ (Finset.mem_union.1 hs).elim (hR.1 s) (h.chain.1 s), fun s hs t ht ↦ ?_⟩
    rcases Finset.mem_union.1 hs with hs | hs <;> rcases Finset.mem_union.1 ht with ht | ht
    · exact hR.2 s hs t ht
    · exact .inl (hRC s hs t ht)
    · exact .inr (hRC t ht s hs)
    · exact h.chain.2 s hs t ht
  · refine add_nonneg (hm s) ?_
    split_ifs with hs
    exacts [hwC s hs, le_rfl]
  · rw [Finset.notMem_union] at hs
    simp [hm0 s hs.1, hs.2]
  · rw [Finset.sum_add_distrib,
      ← Finset.sum_subset Finset.subset_union_left (fun s _ hs ↦ hm0 s hs), hm1,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_right, hw1]
  · simp only [add_smul, ite_smul, zero_smul]
    rw [Finset.sum_add_distrib,
      ← Finset.sum_subset Finset.subset_union_left (fun s _ hs ↦ by rw [hm0 s hs, zero_smul]),
      hmz, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_right]
  · simp [hm0 s fun hsR ↦ hs (Finset.mem_filter.1 (hRP hsR)).2]
  · rw [Finset.sum_add_distrib, ← Finset.sum_subset hRP (fun s _ hs ↦ hm0 s hs), hm1,
      Finset.sum_ite_mem, Finset.disjoint_iff_inter_eq_empty.1 hCP, Finset.sum_empty, add_zero]
  · simp only [add_smul, ite_smul, zero_smul]
    rw [Finset.sum_add_distrib,
      ← Finset.sum_subset hRP (fun s _ hs ↦ by rw [hm0 s hs, zero_smul]), hmz,
      Finset.sum_ite_mem, Finset.disjoint_iff_inter_eq_empty.1 hCP, Finset.sum_empty, add_zero]

/-- Two combinations with one value have the same weights at the chains and the same part in the
subcomplex. -/
theorem IsExtensionPair.weights_unique (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (hQ : fullSet K Q = Q) (hsub : IsSubdivision L' (restrict K Q)) {T T' : Finset E}
    {C C' : Finset (Finset E)} (h : IsExtensionPair K L' Q T C)
    (h' : IsExtensionPair K L' Q T' C') {w w' : E → ℝ}
    (hw : ∀ v ∈ T ∪ C.image c, 0 ≤ w v) (hw1 : ∑ v ∈ T ∪ C.image c, w v = 1)
    (hw' : ∀ v ∈ T' ∪ C'.image c, 0 ≤ w' v) (hw1' : ∑ v ∈ T' ∪ C'.image c, w' v = 1)
    (he : ∑ v ∈ T ∪ C.image c, w v • v = ∑ v ∈ T' ∪ C'.image c, w' v • v) :
    (∀ s ∈ C, w (c s) = if s ∈ C' then w' (c s) else 0) ∧
      ∑ v ∈ T, w v = ∑ v ∈ T', w' v ∧ ∑ v ∈ T, w v • v = ∑ v ∈ T', w' v • v := by
  classical
  obtain ⟨D, l, hD, hl, hl0, hl1, hly, hlC, hla, hlz⟩ := h.exists_split hK hc hQ hsub hw hw1
  obtain ⟨D', l', hD', hl', hl0', hl1', hly', hlC', hla', hlz'⟩ :=
    h'.exists_split hK hc hQ hsub hw' hw1'
  obtain rfl : l = l' := chain_weights_unique hc hD hD' hl hl' hl0 hl0' hl1 hl1'
    (hly.trans (he.trans hly'.symm))
  refine ⟨fun s hs ↦ ?_, hla.symm.trans hla', hlz.symm.trans hlz'⟩
  rw [← hlC' s (h.outside s hs), hlC s (h.outside s hs), if_pos hs]

/-- The vertices of a new face are affinely independent. -/
theorem IsExtensionPair.affineIndependent (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (hQ : fullSet K Q = Q) (hsub : IsSubdivision L' (restrict K Q)) {T : Finset E}
    {C : Finset (Finset E)} (h : IsExtensionPair K L' Q T C) :
    AffineIndependent ℝ ((↑) : (T ∪ C.image c : Finset E) → E) := by
  classical
  suffices key : ∀ x, x = T ∪ C.image c → AffineIndependent ℝ ((↑) : x → E) from key _ rfl
  intro x hx
  refine (affineIndependent_iff_of_fintype _ _).2 fun f hf hf' i ↦ ?_
  rw [Finset.weightedVSub_eq_linear_combination _ hf] at hf'
  let a : E → ℝ := fun v ↦ if hv : v ∈ x then f ⟨v, hv⟩ else 0
  have hfa : ∀ j : x, f j = a j := fun j ↦ by simp [a, j.2]
  have ha0 : ∑ v ∈ x, a v = 0 := by
    rw [← Finset.sum_coe_sort]
    exact (Finset.sum_congr rfl fun j _ ↦ (hfa j).symm).trans hf
  have ha' : ∑ v ∈ x, a v • v = 0 := by
    rw [← Finset.sum_coe_sort]
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [hfa j]).trans hf'
  suffices hz : ∀ v ∈ x, a v = 0 by rw [hfa i]; exact hz _ i.2
  set S := ∑ v ∈ x, max (a v) 0 with hS
  have hsplit : ∀ v, max (a v) 0 - max (-a v) 0 = a v := fun v ↦
    max_zero_sub_max_neg_zero_eq_self (a v)
  have hS' : ∑ v ∈ x, max (-a v) 0 = S := by
    rw [eq_comm, hS, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun v _ ↦ hsplit v).trans ha0
  by_cases hS0 : S = 0
  · intro v hv
    rw [← hsplit v, (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ le_max_right (a u) 0).1 hS0 v hv,
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ le_max_right (-a u) 0).1 (hS'.trans hS0) v hv,
      sub_zero]
  have hSpos : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ le_max_right _ _
  obtain ⟨hC, -, -⟩ := h.weights_unique hK hc hQ hsub h
    (w := fun v ↦ max (a v) 0 / S) (w' := fun v ↦ max (-a v) 0 / S)
    (fun v _ ↦ div_nonneg (le_max_right _ _) hSpos)
    (by rw [← hx, ← Finset.sum_div, div_self hS0])
    (fun v _ ↦ div_nonneg (le_max_right _ _) hSpos)
    (by rw [← hx, ← Finset.sum_div, hS', div_self hS0])
    (by
      simp only [← hx, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      congr 1
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      exact (Finset.sum_congr rfl fun v _ ↦ by rw [← sub_smul, hsplit]).trans ha')
  have haC : ∀ s ∈ C, a (c s) = 0 := fun s hs ↦ by
    have := hC s hs
    rw [if_pos hs, div_left_inj' hS0] at this
    rw [← hsplit (c s), this, sub_self]
  intro v hv
  subst hx
  rcases Finset.mem_union.1 hv with hvT | hvC
  · have hT : T ∈ L'.faces := h.base.resolve_right fun h0 ↦ by simp [h0] at hvT
    have h0 : ∑ v ∈ T, a v = 0 ∧ ∑ v ∈ T, a v • v = 0 := by
      rw [h.sum_eq hc hQ hsub, Finset.sum_eq_zero (s := C) haC, add_zero] at ha0
      rw [h.sum_eq hc hQ hsub, Finset.sum_eq_zero (s := C) fun s hs ↦ by
        rw [haC s hs, zero_smul], add_zero] at ha'
      exact ⟨ha0, ha'⟩
    exact Canon.weights_unique (L'.indep hT) (w := a) (w' := fun _ ↦ 0) (by simpa using h0.1)
      (by simpa using h0.2) v hvT
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hvC
    exact haC s hs

/-- Two new faces meet in their common vertices. -/
theorem IsExtensionPair.inter_subset (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (hQ : fullSet K Q = Q) (hsub : IsSubdivision L' (restrict K Q)) {T T' : Finset E}
    {C C' : Finset (Finset E)} (h : IsExtensionPair K L' Q T C)
    (h' : IsExtensionPair K L' Q T' C') {y : E}
    (hy : y ∈ convexHull ℝ ((T ∪ C.image c : Finset E) : Set E))
    (hy' : y ∈ convexHull ℝ ((T' ∪ C'.image c : Finset E) : Set E)) :
    y ∈ convexHull ℝ
      (((T ∪ C.image c : Finset E) : Set E) ∩ ((T' ∪ C'.image c : Finset E) : Set E)) := by
  classical
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
  obtain ⟨w', hw', hw1', he⟩ := Finset.mem_convexHull'.1 hy'
  obtain ⟨hC, ha, hz⟩ := h.weights_unique hK hc hQ hsub h' hw hw1 hw' hw1' he.symm
  set S : Set E := ((T ∪ C.image c : Finset E) : Set E) ∩ ((T' ∪ C'.image c : Finset E) : Set E)
  have hwT : ∀ v ∈ T, 0 ≤ w v := fun v hv ↦ hw v (Finset.mem_union_left _ hv)
  have hCC : ∀ s ∈ C ∩ C', c s ∈ convexHull ℝ S := fun s hs ↦ subset_convexHull ℝ _
    ⟨Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem c (Finset.mem_inter.1 hs).1)),
      Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image_of_mem c (Finset.mem_inter.1 hs).2))⟩
  have hwC : ∀ s ∈ C ∩ C', 0 ≤ w (c s) := fun s hs ↦ hw _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem c (Finset.mem_inter.1 hs).1))
  have hout : ∀ s ∈ C, s ∉ C ∩ C' → w (c s) = 0 := fun s hs hs' ↦ by
    rw [hC s hs, if_neg fun hC' ↦ hs' (Finset.mem_inter.2 ⟨hs, hC'⟩)]
  rw [h.sum_eq hc hQ hsub, ← Finset.sum_subset Finset.inter_subset_left hout] at hw1
  rw [h.sum_eq hc hQ hsub, ← Finset.sum_subset Finset.inter_subset_left
    fun (s : Finset E) hs hs' ↦ show w (c s) • c s = 0 by rw [hout s hs hs', zero_smul]]
  by_cases ha0 : ∑ v ∈ T, w v = 0
  · have hz0 := (Finset.sum_eq_zero_iff_of_nonneg hwT).1 ha0
    rw [Finset.sum_eq_zero fun v hv ↦ by rw [hz0 v hv, zero_smul], zero_add]
    exact (convex_convexHull ℝ _).sum_mem hwC (by rwa [ha0, zero_add] at hw1) hCC
  have ha' : ∑ v ∈ T', w' v ≠ 0 := ha ▸ ha0
  have hT : T ∈ L'.faces := h.base.resolve_right fun h0 ↦ ha0 (by simp [h0])
  have hT' : T' ∈ L'.faces := h'.base.resolve_right fun h0 ↦ ha' (by simp [h0])
  set a := ∑ v ∈ T, w v
  have hapos : 0 ≤ a := Finset.sum_nonneg hwT
  have h1 : a⁻¹ • ∑ v ∈ T, w v • v ∈ convexHull ℝ (T : Set E) := by
    rw [Finset.smul_sum]
    simp only [smul_smul]
    exact (convex_convexHull ℝ _).sum_mem (fun v hv ↦ mul_nonneg (inv_nonneg.2 hapos) (hwT v hv))
      (by rw [← Finset.mul_sum, inv_mul_cancel₀ ha0]) fun v hv ↦ subset_convexHull ℝ _ hv
  have h2 : a⁻¹ • ∑ v ∈ T, w v • v ∈ convexHull ℝ (T' : Set E) := by
    rw [hz, Finset.smul_sum]
    simp only [smul_smul]
    exact (convex_convexHull ℝ _).sum_mem (fun v hv ↦ mul_nonneg (inv_nonneg.2 hapos)
      (hw' v (Finset.mem_union_left _ hv)))
      (by rw [← Finset.mul_sum, ← ha, inv_mul_cancel₀ ha0]) fun v hv ↦ subset_convexHull ℝ _ hv
  have hTT : (T : Set E) ∩ T' ⊆ S := fun v hv ↦
    ⟨Finset.mem_coe.2 (Finset.mem_union_left _ hv.1),
      Finset.mem_coe.2 (Finset.mem_union_left _ hv.2)⟩
  have := add_sum_smul_mem_convexHull
    (convexHull_mono hTT (L'.inter_subset_convexHull hT hT' ⟨h1, h2⟩)) hCC hapos hwC hw1
  rwa [smul_smul, mul_inv_cancel₀ ha0, one_smul] at this

/-- A subdivision of a full subcomplex extends to the complex, with given centres of the faces
outside. -/
theorem exists_extension_of_centres (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (hQ : fullSet K Q = Q) (hL' : L'.faces.Finite) (hsub : IsSubdivision L' (restrict K Q)) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      (restrict K' Q).faces = L'.faces ∧ fullSet K' Q = Q ∧
      ∀ x ∈ K'.faces, ∃ T C, IsExtensionPair K L' Q T C ∧ T ∪ C.image c = x := by
  classical
  let K' : SimplicialComplex ℝ E :=
    { faces := {x | ∃ T C, IsExtensionPair K L' Q T C ∧ (T ∪ C.image c).Nonempty ∧
        T ∪ C.image c = x}
      isRelLowerSet_faces := by
        rintro _ ⟨T, C, h, hne, rfl⟩
        refine ⟨hne, fun x hx hxne ↦
          ⟨T.filter (· ∈ x), C.filter (c · ∈ x), ⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
        · rcases (T.filter (· ∈ x)).eq_empty_or_nonempty with h0 | h0
          · exact .inr h0
          · exact .inl (L'.down_closed (h.base.resolve_right fun e ↦ by simp [e] at h0)
              (Finset.filter_subset _ _) h0)
        · exact h.chain.mono (Finset.filter_subset _ _)
        · exact fun s hs ↦ h.outside s (Finset.mem_filter.1 hs).1
        · exact fun s hs ↦ (Finset.coe_subset.2 (Finset.filter_subset _ _)).trans
            (h.base_subset s (Finset.mem_filter.1 hs).1)
        · suffices he : T.filter (· ∈ x) ∪ (C.filter (c · ∈ x)).image c = x from
            ⟨he.symm ▸ hxne, he⟩
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
          refine ⟨?_, fun hv ↦ ?_⟩
          · rintro (⟨-, hv⟩ | ⟨s, ⟨-, hs⟩, rfl⟩) <;> assumption
          · rcases Finset.mem_union.1 (hx hv) with hvT | hvC
            · exact .inl ⟨hvT, hv⟩
            · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hvC
              exact .inr ⟨s, ⟨hs, hv⟩, rfl⟩
      indep := by
        rintro _ ⟨T, C, h, -, rfl⟩
        exact h.affineIndependent hK hc hQ hsub
      inter_subset_convexHull := by
        rintro _ _ ⟨T, C, h, -, rfl⟩ ⟨T', C', h', -, rfl⟩ y ⟨hy, hy'⟩
        exact h.inter_subset hK hc hQ hsub h' hy hy' }
  have hface : ∀ x ∈ K'.faces, ∃ t ∈ K.faces, (x : Set E) ⊆ convexHull ℝ (t : Set E) := by
    rintro _ ⟨T, C, h, hne, rfl⟩
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · obtain ⟨t, ⟨ht, -⟩, hTt⟩ := hsub.exists_face T
        (h.base.resolve_right fun e ↦ by simp [e] at hne)
      exact ⟨t, ht, by simpa using hTt⟩
    · obtain ⟨t, ht, hle⟩ := h.chain.exists_top hCne
      exact ⟨t, h.chain.1 t ht, h.subset_top hc ht hle⟩
  have hspace : L'.space = Q := hsub.space_eq.trans hQ
  have hrestrict : (restrict K' Q).faces = L'.faces := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨x, ∅, ⟨.inl hx, ⟨by simp, by simp⟩, by simp, by simp⟩,
      by simpa using L'.nonempty_of_mem_faces hx, by simp⟩, ?_⟩⟩
    · rintro ⟨⟨T, C, h, hne, rfl⟩, hxQ⟩
      obtain rfl : C = ∅ := Finset.eq_empty_of_forall_notMem fun s hs ↦ h.centre_notMem hc hQ hs
        (hxQ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem c hs))))
      simpa using h.base.resolve_right fun e ↦ by simp [e] at hne
    · exact fun v hv ↦ hspace.subset (L'.convexHull_subset_space hx (subset_convexHull ℝ _ hv))
  refine ⟨K', ?_, ⟨Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_, hface⟩, hrestrict, ?_,
    fun x ⟨T, C, h, _, hx⟩ ↦ ⟨T, C, h, hx⟩⟩
  · refine (((insert ∅ hL'.toFinset) ×ˢ hK.toFinset.powerset).image
      fun p ↦ p.1 ∪ p.2.image c).finite_toSet.subset ?_
    rintro _ ⟨T, C, h, -, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(T, C), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩)
    · rcases h.base with hT | rfl <;> simp [*]
    · exact Finset.mem_powerset.2 fun s hs ↦ hK.mem_toFinset.2 (h.chain.1 s hs)
  · obtain ⟨x, hx, hyx⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨t, ht, hxt⟩ := hface x hx
    exact K.convexHull_subset_space ht (convexHull_min hxt (convex_convexHull ℝ _) hyx)
  · obtain ⟨D, hD, -, hyD⟩ := exists_chain_openFace hc hy
    obtain ⟨l, hl, -, hl1, hly⟩ := hc.exists_weights hD.1 (openFace_subset_convexHull _ hyD)
    set R := D.filter (fun s : Finset E ↦ ↑s ⊆ Q)
    set C := D.filter (fun s : Finset E ↦ ¬ ↑s ⊆ Q)
    have hCchain : IsFaceChain K C := hD.mono (Finset.filter_subset _ _)
    have hCout : ∀ s ∈ C, ¬ ↑s ⊆ Q := fun s hs ↦ (Finset.mem_filter.1 hs).2
    rw [← Finset.sum_filter_add_sum_filter_not D (fun s : Finset E ↦ ↑s ⊆ Q)] at hl1 hly
    have hlC : ∀ s ∈ C, c s ∈ convexHull ℝ ((C.image c : Finset E) : Set E) := fun s hs ↦
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem c hs))
    by_cases ha : ∑ s ∈ R, l s = 0
    · rw [ha, zero_add] at hl1
      rw [Finset.sum_eq_zero (s := R) fun s hs ↦ by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hl r).1 ha s hs, zero_smul],
        zero_add] at hly
      refine K'.convexHull_subset_space (s := ∅ ∪ C.image c) ⟨∅, C,
        ⟨.inr rfl, hCchain, hCout, by simp⟩, ?_, rfl⟩ ?_
      · rw [Finset.empty_union]
        exact (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero)).image c
      · rw [Finset.empty_union, ← hly]
        exact (convex_convexHull ℝ _).sum_mem (fun s _ ↦ hl s) hl1 hlC
    set a := ∑ s ∈ R, l s
    have hapos : 0 ≤ a := Finset.sum_nonneg fun s _ ↦ hl s
    set z := ∑ s ∈ R, (l s / a) • c s with hzdef
    have hRne : R.Nonempty := Finset.nonempty_of_sum_ne_zero ha
    obtain ⟨q, hq, hqle⟩ := (hD.mono (Finset.filter_subset _ _) : IsFaceChain K R).exists_top hRne
    have hqQ := (Finset.mem_filter.1 hq).2
    have hqK := hD.1 q (Finset.mem_filter.1 hq).1
    have hzq : z ∈ convexHull ℝ (q : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun s _ ↦ div_nonneg (hl s) hapos)
        (by rw [← Finset.sum_div, div_self ha]) fun s hs ↦
          convexHull_mono (Finset.coe_subset.2 (hqle s hs)) (openFace_subset_convexHull s
            (hc s (hD.1 s (Finset.mem_filter.1 hs).1)))
    obtain ⟨T, hT, hzT⟩ := exists_face_mem_openFace L'
      (hsub.space_eq.symm ▸ mem_iUnion₂.2 ⟨q, ⟨hqK, hqQ⟩, hzq⟩ : z ∈ L'.space)
    obtain ⟨u, ⟨hu, -⟩, hTu⟩ := hsub.exists_openFace_subset hT
    have hTC : ∀ s ∈ C, ↑T ⊆ convexHull ℝ (s : Set E) := fun s hs ↦ by
      obtain ⟨hsD, hsQ⟩ := Finset.mem_filter.1 hs
      have hqs : q ⊆ s := (hD.2 q (Finset.mem_filter.1 hq).1 s hsD).resolve_right
        fun hsq ↦ hsQ ((Finset.coe_subset.2 hsq).trans hqQ)
      exact ((subset_convexHull ℝ _).trans (convexHull_subset_of_openFace_subset hTu)).trans
        (convexHull_mono (Finset.coe_subset.2
          ((face_subset_of_mem hu hqK (hTu hzT) hzq).trans hqs)))
    refine K'.convexHull_subset_space (s := T ∪ C.image c)
      ⟨T, C, ⟨.inl hT, hCchain, hCout, hTC⟩,
        (L'.nonempty_of_mem_faces hT).mono Finset.subset_union_left, rfl⟩ ?_
    have hz : a • z = ∑ s ∈ R, l s • c s := by
      rw [hzdef, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul, mul_div_cancel₀ _ ha]
    rw [← hly, ← hz]
    refine add_sum_smul_mem_convexHull ?_ (fun s hs ↦ convexHull_mono ?_ (hlC s hs)) hapos
      (fun s _ ↦ hl s) hl1
    · exact convexHull_mono (Finset.coe_subset.2 Finset.subset_union_left)
        (openFace_subset_convexHull T hzT)
    · exact Finset.coe_subset.2 Finset.subset_union_right
  · rw [← space_restrict]
    refine Eq.trans ?_ hspace
    simp only [SimplicialComplex.space, hrestrict]

/-- A subdivision of a full subcomplex extends to the complex. -/
theorem exists_extension (hK : K.faces.Finite) (hQ : fullSet K Q = Q) (hL' : L'.faces.Finite)
    (hsub : IsSubdivision L' (restrict K Q)) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      (restrict K' Q).faces = L'.faces ∧ fullSet K' Q = Q := by
  obtain ⟨c, hc⟩ : ∃ c, IsCentreMap K c := by
    choose c hc using fun s : Finset E ↦ show ∃ z, s ∈ K.faces → z ∈ openFace s by
      by_cases hs : s ∈ K.faces
      · exact (openFace_nonempty (K.nonempty_of_mem_faces hs)).imp fun z hz _ ↦ hz
      · exact ⟨0, fun h ↦ absurd h hs⟩
    exact ⟨c, hc⟩
  obtain ⟨K', h₁, h₂, h₃, h₄, -⟩ := exists_extension_of_centres hK hc hQ hL' hsub
  exact ⟨K', h₁, h₂, h₃, h₄⟩

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DecidableEq F] [FiniteDimensional ℝ F] {L : SimplicialComplex ℝ E}
  {M' : SimplicialComplex ℝ F} {φ : E → F}

/-- A piecewise affine bijection of finite polyhedra carries the faces of a subdivision affinely
onto those of a subdivision. -/
theorem exists_common_subdivisions (hL : L.faces.Finite) (hM' : M'.faces.Finite)
    (hφ : IsPiecewiseAffineBijOn φ L.space M'.space) :
    ∃ (L₁ : SimplicialComplex ℝ E) (M₁ : SimplicialComplex ℝ F), L₁.faces.Finite ∧
      M₁.faces.Finite ∧ IsSubdivision L₁ L ∧ IsSubdivision M₁ M' ∧
      M₁.faces = Finset.image φ '' L₁.faces ∧
      ∀ s ∈ L₁.faces, ∃ g : E →ᴬ[ℝ] F, EqOn φ g (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨L₀, hL₀, hsub₀, haff₀⟩ := exists_subdivision_affineOn hL hφ.isPiecewiseAffineOn
  have hin : ∀ s ∈ L₀.faces, convexHull ℝ (s : Set E) ⊆ L.space := fun s hs ↦
    hsub₀.space_eq ▸ L₀.convexHull_subset_space hs
  obtain ⟨M, hMf, hMfin, hMs⟩ := exists_imageComplex hL₀ haff₀
    (fun s hs ↦ hφ.bijOn.injOn.mono (hin s hs)) fun s hs t ht x hx y hy h ↦
      ⟨t, ht, rfl, hφ.bijOn.injOn (hin s hs hx) (hin t ht hy) h ▸ hy⟩
  rw [hsub₀.space_eq, hφ.bijOn.image_eq] at hMs
  obtain ⟨M₁, hM₁, hsub₁, -, hfull⟩ := exists_subdivision hMfin ∅ hM'
  have hM₁M : IsSubdivision M₁ M' := by
    refine ⟨hsub₁.space_eq.trans hMs, fun s hs ↦ ?_⟩
    obtain ⟨x, hx⟩ := openFace_nonempty (M₁.nonempty_of_mem_faces hs)
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1
      ((hsub₁.space_eq.trans hMs) ▸ openFace_subset_space hs hx : x ∈ M'.space)
    have := hfull {t} (by simpa using ht) s hs (.inr ⟨x, hx, by simpa using hxt⟩)
    exact ⟨t, ht, (subset_convexHull ℝ _).trans (by simpa using this)⟩
  -- the inverse is affine on the faces
  set ψ := invFunOn φ L.space
  have hψφ : ∀ x ∈ L.space, ψ (φ x) = x := fun x hx ↦ hφ.bijOn.injOn.leftInvOn_invFunOn hx
  have hφψ : ∀ y ∈ M'.space, φ (ψ y) = y := fun y hy ↦
    hφ.bijOn.surjOn.rightInvOn_invFunOn hy
  have hψinj : InjOn ψ M'.space := fun x hx y hy h ↦ by rw [← hφψ x hx, h, hφψ y hy]
  have hψimg : ψ '' M'.space = L.space := by
    rw [← hφ.bijOn.image_eq, image_image, image_congr fun x hx ↦ hψφ x hx, image_id']
  have hin₁ : ∀ u ∈ M₁.faces, convexHull ℝ (u : Set F) ⊆ M'.space := fun u hu ↦
    hM₁M.space_eq ▸ M₁.convexHull_subset_space hu
  have key : ∀ u ∈ M₁.faces, ∃ s ∈ L₀.faces, ∃ a : F →ᴬ[ℝ] E,
      EqOn ψ a (convexHull ℝ (u : Set F)) ∧
        ψ '' convexHull ℝ (u : Set F) ⊆ convexHull ℝ (s : Set E) := by
    intro u hu
    obtain ⟨r, hr, hur⟩ := hsub₁.exists_face u hu
    obtain ⟨s, hs, rfl⟩ := (hMf ▸ hr : r ∈ Finset.image φ '' L₀.faces)
    obtain ⟨g, hg⟩ := haff₀ s hs
    obtain ⟨a, ha⟩ := exists_affine_interpolation (affineIndependent_image_of_injOn
      (L₀.indep hs) hg (hφ.bijOn.injOn.mono (hin s hs))) ψ
    have himg : ∀ y ∈ convexHull ℝ ((s.image φ : Finset F) : Set F),
        ψ y = a y ∧ ψ y ∈ convexHull ℝ (s : Set E) := by
      intro y hy
      rw [Finset.coe_image, image_congr (f := φ) (g := g) fun v hv ↦
          hg (subset_convexHull ℝ (s : Set E) hv),
        show (g : E → F) = (g : E →ᵃ[ℝ] F) from rfl, ← AffineMap.image_convexHull] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      show ψ (g x) = a (g x) ∧ ψ (g x) ∈ _
      have hgx : ψ (g x) = x := by rw [← hg hx, hψφ x (hin s hs hx)]
      refine ⟨hgx.trans ?_, hgx.symm ▸ hx⟩
      obtain ⟨w, -, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
      rw [← ContinuousAffineMap.comp_apply, affine_sum_smul (a.comp g) hw1]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [ContinuousAffineMap.comp_apply, ← hg (subset_convexHull ℝ _ hv),
        ha _ (Finset.mem_image_of_mem φ hv), hψφ v (hin s hs (subset_convexHull ℝ _ hv))]
    have hu' := convexHull_min hur (convex_convexHull ℝ _)
    exact ⟨s, hs, a, fun y hy ↦ (himg y (hu' hy)).1,
      image_subset_iff.2 fun y hy ↦ (himg y (hu' hy)).2⟩
  obtain ⟨L₁, hLf, hLfin, hLs⟩ := exists_imageComplex hM₁
    (fun u hu ↦ (key u hu).elim fun s h ↦ h.2.elim fun a ha ↦ ⟨a, ha.1⟩)
    (fun u hu ↦ hψinj.mono (hin₁ u hu)) fun u hu v hv x hx y hy h ↦
      ⟨v, hv, rfl, hψinj (hin₁ u hu hx) (hin₁ v hv hy) h ▸ hy⟩
  rw [hM₁M.space_eq, hψimg] at hLs
  have himgu : ∀ u ∈ M₁.faces, ∃ s ∈ L₀.faces,
      convexHull ℝ ((u.image ψ : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) := fun u hu ↦ by
    obtain ⟨s, hs, a, -, hsub⟩ := key u hu
    refine ⟨s, hs, convexHull_min ?_ (convex_convexHull ℝ _)⟩
    rw [Finset.coe_image]
    exact (image_mono (subset_convexHull ℝ _)).trans hsub
  refine ⟨L₁, M₁, hLfin, hM₁, ⟨hLs, fun x hx ↦ ?_⟩, hM₁M, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (hLf ▸ hx : x ∈ Finset.image ψ '' M₁.faces)
    obtain ⟨s, hs, hus⟩ := himgu u hu
    obtain ⟨t, ht, hst⟩ := hsub₀.exists_face s hs
    exact ⟨t, ht, (subset_convexHull ℝ _).trans
      (hus.trans (convexHull_min hst (convex_convexHull ℝ _)))⟩
  · rw [hLf, image_image]
    refine ((image_congr fun u hu ↦ ?_).trans (image_id' _)).symm
    rw [Finset.image_image]
    exact (Finset.image_congr fun v hv ↦
      hφψ v (hin₁ u hu (subset_convexHull ℝ _ hv))).trans Finset.image_id'
  · obtain ⟨u, hu, rfl⟩ := (hLf ▸ hx : x ∈ Finset.image ψ '' M₁.faces)
    obtain ⟨s, hs, hus⟩ := himgu u hu
    obtain ⟨g, hg⟩ := haff₀ s hs
    exact ⟨g, hg.mono hus⟩

end Canon.GluingSpines
