import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarComplex
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Vocabulary

/-!
# The level set around a polyhedron and its pieces

Let the vertices of a complex `K` in a set `X` span a subcomplex of dimension at most two.  The
points at which these vertices have total weight one half form the boundary of a neighbourhood of
`X`.  It falls into one piece for each face `s` of the subcomplex, where just the vertices of `s`
have weight at least one eighth, and each piece is the product of a simplex with the fibre where
these weights are equal, inside the faces of `K`.

## Main definitions

* `Canon.ShadowRow.weightIn`, `Canon.ShadowRow.levelSet`: the total weight and the level set.
* `Canon.ShadowRow.levelPiece`, `Canon.ShadowRow.levelFibre`: the pieces and their fibres.
* `Canon.ShadowRow.piecePoint`, `Canon.ShadowRow.pieceWeight`, `Canon.ShadowRow.fibrePoint`: the
  product.

## Main results

* `Canon.ShadowRow.levelSet_eq_iUnion`: the pieces cover.
* `Canon.ShadowRow.levelPiece_inter`: where two pieces meet.
* `Canon.ShadowRow.bijOn_piecePoint`: a piece is a product.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The total weight of the vertices in `X`. -/
def weightIn (K : SimplicialComplex ℝ E) (X : Set E) (x : E) : ℝ :=
  vertexMap K (X.indicator 1) x

/-- Where the vertices in `X` have total weight one half. -/
def levelSet (K : SimplicialComplex ℝ E) (X : Set E) : Set E :=
  {x | x ∈ K.space ∧ weightIn K X x = 1 / 2}

/-- The part of the level set where the weights at least one eighth in `X` are those of `s`. -/
def levelPiece (K : SimplicialComplex ℝ E) (X : Set E) (s : Finset E) : Set E :=
  {x | x ∈ levelSet K X ∧ (∀ u ∈ s, 1 / 8 ≤ bary K u x) ∧
    ∀ u ∈ X, u ∉ s → bary K u x ≤ 1 / 8}

/-- The points of a piece with equal weights at the vertices of its face. -/
def levelFibre (K : SimplicialComplex ℝ E) (X : Set E) (s : Finset E) : Set E :=
  {x | x ∈ levelPiece K X s ∧ ∀ u ∈ s, ∀ w ∈ s, bary K u x = bary K w x}

/-- The mean weight of the vertices of a face. -/
def meanWeight (K : SimplicialComplex ℝ E) (s : Finset E) (x : E) : ℝ :=
  (∑ u ∈ s, bary K u x) / s.card

/-- The point of the fibre under a point of a piece. -/
def fibrePoint (K : SimplicialComplex ℝ E) (s : Finset E) (x : E) : E :=
  x + ∑ u ∈ s, (meanWeight K s x - bary K u x) • u

/-- The place of a point of a piece in the simplex of its face. -/
def pieceWeight (K : SimplicialComplex ℝ E) (s : Finset E) (x : E) (u : E) : ℝ :=
  (bary K u x - 1 / 8) / (s.card * (meanWeight K s x - 1 / 8))

/-- The point of a piece over a point of the fibre at given weights. -/
def piecePoint (K : SimplicialComplex ℝ E) (s : Finset E) (w : E → ℝ) (z : E) : E :=
  z + ∑ u ∈ s, ((meanWeight K s z - 1 / 8) * (s.card * w u - 1)) • u

variable {K : SimplicialComplex ℝ E} {X : Set E} {x z : E} {s t : Finset E}

omit [DecidableEq E] in
/-- In a face the weight in `X` is the sum over its vertices in `X`. -/
theorem weightIn_eq_sum [DecidablePred (· ∈ X)] (ht : t ∈ K.faces)
    (hx : x ∈ convexHull ℝ (t : Set E)) :
    weightIn K X x = ∑ u ∈ t with u ∈ X, bary K u x := by
  rw [weightIn, vertexMap_eq_sum ht hx, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ X <;> simp [hu]

omit [DecidableEq E] in
/-- The carrier of a point of the level set is a face whose part in `X` is a face. -/
theorem exists_carrier [DecidablePred (· ∈ X)] (hx : x ∈ levelSet K X) :
    ∃ t ∈ K.faces, x ∈ openFace t ∧ t.filter (· ∈ X) ∈ (restrict K X).faces ∧
      ∑ u ∈ t with u ∈ X, bary K u x = 1 / 2 := by
  obtain ⟨t, ht, hxt⟩ := exists_face_mem_openFace K hx.1
  have hsum := (weightIn_eq_sum (X := X) ht (openFace_subset_convexHull t hxt)).symm.trans hx.2
  have hne : (t.filter (· ∈ X)).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [hsum]; norm_num)
  exact ⟨t, ht, hxt, ⟨K.down_closed ht (Finset.filter_subset _ _) hne,
    fun u hu ↦ (Finset.mem_filter.1 hu).2⟩, hsum⟩

/-- The pieces cover the level set. -/
theorem levelSet_eq_iUnion (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) :
    levelSet K X = ⋃ s ∈ (restrict K X).faces, levelPiece K X s := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun s _ y hy ↦ hy.1)
  obtain ⟨t, ht, hxt, hr, hsum⟩ := exists_carrier hx
  set r := t.filter (· ∈ X)
  have hne : (r.filter fun u ↦ 1 / 8 ≤ bary K u x).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have := Finset.sum_le_card_nsmul r (fun u ↦ bary K u x) (1 / 8) fun u hu ↦
      (not_le.1 (h hu)).le
    have h3 : ((r.card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hcard r hr
    rw [hsum, nsmul_eq_mul] at this
    linarith
  refine mem_biUnion ⟨K.down_closed hr.1 (Finset.filter_subset _ _) hne,
    fun u hu ↦ hr.2 (Finset.mem_filter.1 hu).1⟩ ⟨hx, fun u hu ↦ (Finset.mem_filter.1 hu).2,
    fun u huX hu ↦ ?_⟩
  by_cases hut : u ∈ t
  · exact (not_le.1 fun h ↦ hu (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hut, huX⟩, h⟩)).le
  · rw [(bary_spec ht (openFace_subset_convexHull t hxt)).2.1 u hut]
    norm_num

/-- Two pieces meet where the weights in both faces are at least one eighth and the others at
most, those in one face only being exactly one eighth. -/
theorem levelPiece_inter :
    levelPiece K X s ∩ levelPiece K X t =
      {x | x ∈ levelSet K X ∧ (∀ u ∈ s ∪ t, 1 / 8 ≤ bary K u x) ∧
        ∀ u ∈ X, u ∉ s ∩ t → bary K u x ≤ 1 / 8} := by
  ext x
  refine ⟨fun ⟨h, h'⟩ ↦ ⟨h.1, fun u hu ↦ (Finset.mem_union.1 hu).elim (h.2.1 u) (h'.2.1 u),
    fun u huX hu ↦ ?_⟩, fun ⟨hx, hge, hle⟩ ↦ ⟨⟨hx, fun u hu ↦ hge u (Finset.mem_union_left _ hu),
      fun u huX hu ↦ hle u huX fun h ↦ hu (Finset.mem_inter.1 h).1⟩,
      ⟨hx, fun u hu ↦ hge u (Finset.mem_union_right _ hu),
        fun u huX hu ↦ hle u huX fun h ↦ hu (Finset.mem_inter.1 h).2⟩⟩⟩
  by_cases hs : u ∈ s
  · exact h'.2.2 u huX fun ht ↦ hu (Finset.mem_inter.2 ⟨hs, ht⟩)
  · exact h.2.2 u huX hs

/-- The carrier of a point of a piece contains its face. -/
theorem subset_carrier_of_mem_levelPiece (ht : t ∈ K.faces)
    (hxt : x ∈ convexHull ℝ (t : Set E)) (hx : x ∈ levelPiece K X s) : s ⊆ t := fun u hu ↦ by
  by_contra h
  have := hx.2.1 u hu
  rw [(bary_spec ht hxt).2.1 u h] at this
  norm_num at this

/-- Two pieces that meet are those of two parts of one face. -/
theorem union_mem_faces_of_mem_inter (hx : x ∈ levelPiece K X s ∩ levelPiece K X t)
    (hs : s.Nonempty) : s ∪ t ∈ K.faces := by
  obtain ⟨r, hr, hxr⟩ := SimplicialComplex.mem_space_iff.1 hx.1.1.1
  exact K.down_closed hr (Finset.union_subset (subset_carrier_of_mem_levelPiece hr hxr hx.1)
    (subset_carrier_of_mem_levelPiece hr hxr hx.2)) (hs.mono Finset.subset_union_left)

/-- In a piece the mean weight of its face is more than one eighth. -/
theorem lt_meanWeight (hX : (s : Set E) ⊆ X) (hne : s.Nonempty)
    (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hx : x ∈ levelPiece K X s) :
    1 / 8 < meanWeight K s x := by
  classical
  obtain ⟨t, ht, hxt, hr, hsum⟩ := exists_carrier hx.1
  have hst : s ⊆ t.filter (· ∈ X) := fun u hu ↦ Finset.mem_filter.2
    ⟨subset_carrier_of_mem_levelPiece ht (openFace_subset_convexHull t hxt) hx hu, hX hu⟩
  rw [← Finset.sum_sdiff hst] at hsum
  have h' := Finset.sum_le_card_nsmul (t.filter (· ∈ X) \ s) (fun u ↦ bary K u x) (1 / 8)
    fun u hu ↦ hx.2.2 u (Finset.mem_filter.1 (Finset.mem_sdiff.1 hu).1).2 (Finset.mem_sdiff.1 hu).2
  rw [Finset.card_sdiff_of_subset hst, nsmul_eq_mul, Nat.cast_sub (Finset.card_le_card hst)] at h'
  have h3 : (((t.filter (· ∈ X)).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hcard _ hr
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 hne.card_pos
  rw [meanWeight, lt_div_iff₀ hk]
  linarith

/-- Weights moved inside a face of the carrier, keeping their sum, keep the other weights. -/
theorem bary_add_sum {δ : E → ℝ} (ht : t ∈ K.faces) (hxt : x ∈ convexHull ℝ (t : Set E))
    (hst : s ⊆ t) (hδ : ∑ u ∈ s, δ u = 0) (hge : ∀ u ∈ s, 0 ≤ bary K u x + δ u) :
    x + ∑ u ∈ s, δ u • u ∈ convexHull ℝ (t : Set E) ∧
      ∀ u, bary K u (x + ∑ v ∈ s, δ v • v) = bary K u x + if u ∈ s then δ u else 0 := by
  obtain ⟨hnn, hout, hsum, hrep⟩ := bary_spec ht hxt
  let w : E → ℝ := fun u ↦ bary K u x + if u ∈ s then δ u else 0
  have hw : ∀ u ∈ t, 0 ≤ w u := fun u _ ↦ by
    by_cases hu : u ∈ s
    · simpa [w, hu] using hge u hu
    · simpa [w, hu] using hnn u
  have h1 : ∑ u ∈ t, w u = 1 := by
    simp [w, Finset.sum_add_distrib, hsum, Finset.sum_ite_mem, Finset.inter_eq_right.2 hst, hδ]
  have he : ∑ u ∈ t, w u • u = x + ∑ u ∈ s, δ u • u := by
    simp [w, add_smul, ite_smul, Finset.sum_add_distrib, hrep, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hst]
  refine ⟨Finset.mem_convexHull'.2 ⟨w, hw, h1, he⟩, fun u ↦ ?_⟩
  rw [← he, bary_eq ht hw h1]
  split_ifs with h h'
  · simp [w, h']
  · simp [w, h']
  · exact absurd (hst ‹_›) h
  · simp [hout u h]

/-- Moving the weights inside the face keeps the level set. -/
theorem add_sum_mem_levelSet {δ : E → ℝ} (hX : (s : Set E) ⊆ X) (ht : t ∈ K.faces)
    (hxt : x ∈ convexHull ℝ (t : Set E)) (hst : s ⊆ t) (hδ : ∑ u ∈ s, δ u = 0)
    (hge : ∀ u ∈ s, 0 ≤ bary K u x + δ u) (hx : x ∈ levelSet K X) :
    x + ∑ u ∈ s, δ u • u ∈ levelSet K X := by
  classical
  obtain ⟨hmem, hb⟩ := bary_add_sum ht hxt hst hδ hge
  refine ⟨K.convexHull_subset_space ht hmem, ?_⟩
  rw [weightIn_eq_sum ht hmem, Finset.sum_congr rfl fun u _ ↦ hb u, Finset.sum_add_distrib,
    ← weightIn_eq_sum ht hxt, hx.2, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 fun u hu ↦ Finset.mem_filter.2 ⟨hst hu, hX hu⟩, hδ, add_zero]

omit [DecidableEq E] in
/-- The weights of a face add up to its size times their mean. -/
theorem sum_bary_eq (hne : s.Nonempty) :
    ∑ u ∈ s, bary K u x = s.card * meanWeight K s x := by
  have : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  rw [meanWeight]
  field_simp

variable (hX : (s : Set E) ⊆ X) (hne : s.Nonempty)
include hX hne

/-- The fibre point has equal weights at the face and the others unchanged. -/
theorem fibrePoint_spec (hx : x ∈ levelPiece K X s) :
    fibrePoint K s x ∈ levelFibre K X s ∧
      ∀ u, bary K u (fibrePoint K s x) = if u ∈ s then meanWeight K s x else bary K u x := by
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx.1.1
  have hst := subset_carrier_of_mem_levelPiece ht hxt hx
  have hδ : ∑ u ∈ s, (meanWeight K s x - bary K u x) = 0 := by
    rw [Finset.sum_sub_distrib, sum_bary_eq hne, Finset.sum_const, nsmul_eq_mul, sub_self]
  have hm : 1 / 8 ≤ meanWeight K s x := by
    rw [meanWeight, le_div_iff₀ (Nat.cast_pos.2 hne.card_pos)]
    have := Finset.card_nsmul_le_sum s (fun u ↦ bary K u x) (1 / 8) hx.2.1
    rw [nsmul_eq_mul] at this
    linarith
  have hge : ∀ u ∈ s, 0 ≤ bary K u x + (meanWeight K s x - bary K u x) := fun u _ ↦ by linarith
  have hb : ∀ u, bary K u (fibrePoint K s x) =
      if u ∈ s then meanWeight K s x else bary K u x := fun u ↦ by
    rw [fibrePoint, (bary_add_sum ht hxt hst hδ hge).2 u]
    split_ifs <;> ring
  refine ⟨⟨⟨add_sum_mem_levelSet hX ht hxt hst hδ hge hx.1, fun u hu ↦ ?_, fun u huX hu ↦ ?_⟩,
    fun u hu w hw ↦ by rw [hb, hb, if_pos hu, if_pos hw]⟩, hb⟩
  · rwa [hb, if_pos hu]
  · rw [hb, if_neg hu]
    exact hx.2.2 u huX hu

variable (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
include hcard

/-- The place in the simplex and the fibre point determine a point of a piece, and all occur. -/
theorem bijOn_piecePoint :
    BijOn (fun x ↦ (fun u : s ↦ pieceWeight K s x u, fibrePoint K s x)) (levelPiece K X s)
        (stdSimplex ℝ s ×ˢ levelFibre K X s) ∧
      (∀ x ∈ levelPiece K X s, piecePoint K s (pieceWeight K s x) (fibrePoint K s x) = x) ∧
      ∀ (w : E → ℝ), (∀ u ∈ s, 0 ≤ w u) → ∑ u ∈ s, w u = 1 → ∀ z ∈ levelFibre K X s,
        piecePoint K s w z ∈ levelPiece K X s ∧
          (∀ u ∈ s, pieceWeight K s (piecePoint K s w z) u = w u) ∧
          fibrePoint K s (piecePoint K s w z) = z := by
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 hne.card_pos
  have hleft : ∀ x ∈ levelPiece K X s,
      piecePoint K s (pieceWeight K s x) (fibrePoint K s x) = x := fun x hx ↦ by
    obtain ⟨-, hb⟩ := fibrePoint_spec hX hne hx
    have hm := lt_meanWeight hX hne hcard hx
    have hm' : meanWeight K s (fibrePoint K s x) = meanWeight K s x := by
      rw [meanWeight, Finset.sum_congr rfl fun u hu ↦ (hb u).trans (if_pos hu), Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel_left₀ _ hk.ne']
    rw [piecePoint, hm', fibrePoint, add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero, add_zero]
    intro u _
    rw [← add_smul, pieceWeight]
    have h1 : meanWeight K s x - 1 / 8 ≠ 0 := (sub_pos.2 hm).ne'
    have h2 : (meanWeight K s x - 1 / 8) *
        (s.card * ((bary K u x - 1 / 8) / (s.card * (meanWeight K s x - 1 / 8))) - 1) =
        bary K u x - meanWeight K s x := by
      rw [mul_div_assoc', mul_div_mul_left _ _ hk.ne', mul_sub, mul_div_cancel₀ _ h1]
      ring
    rw [h2, sub_add_sub_cancel', sub_self, zero_smul]
  have hright : ∀ (w : E → ℝ), (∀ u ∈ s, 0 ≤ w u) → ∑ u ∈ s, w u = 1 → ∀ z ∈ levelFibre K X s,
      piecePoint K s w z ∈ levelPiece K X s ∧
        (∀ u ∈ s, pieceWeight K s (piecePoint K s w z) u = w u) ∧
        fibrePoint K s (piecePoint K s w z) = z := by
    intro w hw hw1 z hz
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.1 hz.1.1.1
    have hst := subset_carrier_of_mem_levelPiece ht hzt hz.1
    have hm := lt_meanWeight hX hne hcard hz.1
    have heq : ∀ u ∈ s, bary K u z = meanWeight K s z := fun u hu ↦ by
      rw [meanWeight, Finset.sum_congr rfl fun v hv ↦ hz.2 v hv u hu, Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel_left₀ _ hk.ne']
    set c := meanWeight K s z - 1 / 8
    have hc : 0 < c := sub_pos.2 hm
    have hδ : ∑ u ∈ s, c * (s.card * w u - 1) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, Finset.sum_const,
        nsmul_eq_mul, sub_self, mul_zero]
    have hval : ∀ u ∈ s, bary K u z + c * (s.card * w u - 1) = 1 / 8 + c * s.card * w u :=
      fun u hu ↦ by rw [heq u hu]; simp only [c]; ring
    have hge : ∀ u ∈ s, 0 ≤ bary K u z + c * (s.card * w u - 1) := fun u hu ↦ by
      rw [hval u hu]
      have := hw u hu
      positivity
    have hb : ∀ u, bary K u (piecePoint K s w z) =
        if u ∈ s then 1 / 8 + c * s.card * w u else bary K u z := fun u ↦ by
      rw [piecePoint, (bary_add_sum ht hzt hst hδ hge).2 u]
      split_ifs with hu
      · exact hval u hu
      · rw [add_zero]
    have hmem : piecePoint K s w z ∈ levelPiece K X s := by
      refine ⟨add_sum_mem_levelSet hX ht hzt hst hδ hge hz.1.1, fun u hu ↦ ?_,
        fun u huX hu ↦ ?_⟩
      · rw [hb, if_pos hu]
        have := hw u hu
        nlinarith [mul_nonneg (mul_nonneg hc.le hk.le) this]
      · rw [hb, if_neg hu]
        exact hz.1.2.2 u huX hu
    have hmean : meanWeight K s (piecePoint K s w z) = meanWeight K s z := by
      rw [meanWeight, Finset.sum_congr rfl fun u hu ↦ (hb u).trans (if_pos hu),
        Finset.sum_add_distrib, ← Finset.mul_sum, hw1, Finset.sum_const, nsmul_eq_mul]
      simp only [c]
      field_simp
      ring
    refine ⟨hmem, fun u hu ↦ ?_, ?_⟩
    · rw [pieceWeight, hb, if_pos hu, hmean, add_sub_cancel_left, mul_comm c,
        mul_div_cancel_left₀ _ (mul_pos hk hc).ne']
    · rw [fibrePoint, hmean, Finset.sum_congr rfl fun u hu ↦ by rw [hb u, if_pos hu],
        piecePoint, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
      intro u _
      rw [← add_smul]
      simp only [c]
      ring_nf
      exact zero_smul ℝ u
  refine ⟨⟨fun x hx ↦ ⟨⟨fun u ↦ ?_, ?_⟩, (fibrePoint_spec hX hne hx).1⟩,
    fun x hx y hy h ↦ ?_, ?_⟩, hleft, hright⟩
  · exact div_nonneg (sub_nonneg.2 (hx.2.1 u u.2))
      (mul_nonneg hk.le (sub_pos.2 (lt_meanWeight hX hne hcard hx)).le)
  · show ∑ u : s, pieceWeight K s x u = 1
    rw [Finset.univ_eq_attach, Finset.sum_attach s (pieceWeight K s x)]
    simp only [pieceWeight]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_bary_eq hne, Finset.sum_const, nsmul_eq_mul,
      ← mul_sub]
    exact div_self (mul_ne_zero hk.ne' (sub_pos.2 (lt_meanWeight hX hne hcard hx)).ne')
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← hleft x hx, ← hleft y hy, h2, piecePoint, piecePoint,
      Finset.sum_congr rfl fun u hu ↦ by rw [show pieceWeight K s x u = pieceWeight K s y u from
        congrFun h1 ⟨u, hu⟩]]
  · rintro ⟨w, z⟩ ⟨⟨hw, hw1⟩, hz⟩
    have hsum : ∑ u ∈ s, (fun u ↦ if h : u ∈ s then w ⟨u, h⟩ else 0) u = 1 := by
      rw [← Finset.sum_attach, ← hw1, Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
    obtain ⟨hm, hwt, hfib⟩ := hright (fun u ↦ if h : u ∈ s then w ⟨u, h⟩ else 0)
      (fun u hu ↦ by simp only [dif_pos hu]; exact hw _) hsum z hz
    exact ⟨_, hm, Prod.ext (funext fun u ↦ (hwt u u.2).trans (by simp [u.2])) hfib⟩

end Canon.ShadowRow

end
