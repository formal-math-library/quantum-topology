/-
The product structure of a piece of the level set, and the meets of fibres with pieces.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.Halves

/-!
# The product of a piece

The coordinates of the product of a piece are continuous and keep every full subcomplex, and a
fibre meets the piece of another face just when this face contains its own, in a copy of the fibre
of that face.

## Main results

* `Canon.ShadowRow.continuousOn_fibrePoint`, `Canon.ShadowRow.continuousOn_pieceWeight`,
  `Canon.ShadowRow.continuousOn_piecePoint`: continuity.
* `Canon.ShadowRow.fibrePoint_mem_iff`, `Canon.ShadowRow.piecePoint_mem_iff`: full subcomplexes.
* `Canon.ShadowRow.levelFibre_inter_levelPiece`: the meets.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X Q : Set E} {x z : E} {s t : Finset E} {w : E → ℝ}

section Continuity

variable [FiniteDimensional ℝ E]

/-- The mean weight is continuous. -/
theorem continuousOn_meanWeight (hK : K.faces.Finite) (s : Finset E) :
    ContinuousOn (meanWeight K s) K.space :=
  (continuousOn_sum_bary hK s).div_const _

/-- The fibre point is continuous. -/
theorem continuousOn_fibrePoint (hK : K.faces.Finite) (s : Finset E) :
    ContinuousOn (fibrePoint K s) K.space :=
  continuousOn_id.add <| continuousOn_finsetSum _ fun u _ ↦
    ((continuousOn_meanWeight hK s).sub (continuousOn_bary hK u)).smul continuousOn_const

/-- The place in the simplex is continuous on the piece. -/
theorem continuousOn_pieceWeight (hK : K.faces.Finite) (hX : (s : Set E) ⊆ X) (hne : s.Nonempty)
    (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (u : E) :
    ContinuousOn (fun x ↦ pieceWeight K s x u) (levelPiece K X s) := by
  have hsub : levelPiece K X s ⊆ K.space := fun x hx ↦ hx.1.1
  refine (((continuousOn_bary hK u).mono hsub).sub continuousOn_const).div
    (continuousOn_const.mul (((continuousOn_meanWeight hK s).mono hsub).sub continuousOn_const))
    fun x hx ↦ mul_ne_zero (Nat.cast_ne_zero.2 hne.card_pos.ne')
      (sub_pos.2 (lt_meanWeight hX hne hcard hx)).ne'

/-- The point of a piece is continuous in the weights and the point of the fibre. -/
theorem continuousOn_piecePoint (hK : K.faces.Finite) {Z : Type*} [TopologicalSpace Z]
    {S : Set Z} {ω : Z → E → ℝ} {f : Z → E} (hω : ∀ u ∈ s, ContinuousOn (fun a ↦ ω a u) S)
    (hf : ContinuousOn f S) (hfK : MapsTo f S K.space) :
    ContinuousOn (fun a ↦ piecePoint K s (ω a) (f a)) S :=
  hf.add <| continuousOn_finsetSum _ fun u hu ↦
    ((((continuousOn_meanWeight hK s).comp hf hfK).sub continuousOn_const).mul
      ((continuousOn_const.mul (hω u hu)).sub continuousOn_const)).smul continuousOn_const

/-- A piece is compact. -/
theorem isCompact_levelPiece (hK : K.faces.Finite) (s : Finset E) :
    IsCompact (levelPiece K X s) := by
  have hcpt : IsCompact K.space :=
    hK.isCompact_biUnion fun r _ ↦ r.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have : levelPiece K X s = (K.space ∩ weightIn K X ⁻¹' {1 / 2}) ∩
      ((⋂ u ∈ s, K.space ∩ bary K u ⁻¹' Ici (1 / 8)) ∩
        ⋂ u ∈ X \ s, K.space ∩ bary K u ⁻¹' Iic (1 / 8)) := by
    ext x
    simp only [levelPiece, levelSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_singleton_iff, mem_Ici, mem_Iic, mem_sdiff, Finset.mem_coe, and_imp]
    exact ⟨fun h ↦ ⟨h.1, fun u hu ↦ ⟨h.1.1, h.2.1 u hu⟩, fun u hu hu' ↦ ⟨h.1.1, h.2.2 u hu hu'⟩⟩,
      fun h ↦ ⟨h.1, fun u hu ↦ (h.2.1 u hu).2, fun u hu hu' ↦ (h.2.2 u hu hu').2⟩⟩
  rw [this]
  exact (hcpt.of_isClosed_subset ((isPiecewiseAffineOn_vertexMap hK _).1.preimage_isClosed_of_isClosed
    hcpt.isClosed isClosed_singleton) inter_subset_left).inter_right
    ((isClosed_biInter fun u _ ↦ (continuousOn_bary hK u).preimage_isClosed_of_isClosed
      hcpt.isClosed isClosed_Ici).inter (isClosed_biInter fun u _ ↦
        (continuousOn_bary hK u).preimage_isClosed_of_isClosed hcpt.isClosed isClosed_Iic))

/-- A fibre is compact. -/
theorem isCompact_levelFibre (hK : K.faces.Finite) (hX : (s : Set E) ⊆ X) (hne : s.Nonempty)
    (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) : IsCompact (levelFibre K X s) := by
  convert (isCompact_levelPiece (X := X) hK s).image_of_continuousOn
    ((continuousOn_fibrePoint hK s).mono fun x hx ↦ hx.1.1)
  refine Subset.antisymm (fun z hz ↦ ⟨z, hz.1, ?_⟩) ?_
  · have h := (bijOn_piecePoint hX hne hcard).2.1 z hz.1
    have hm : ∀ u ∈ s, meanWeight K s z - bary K u z = 0 := fun u hu ↦ by
      rw [meanWeight, Finset.sum_congr rfl fun v hv ↦ hz.2 v hv u hu, Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hne.card_pos.ne'), sub_self]
    rw [fibrePoint, Finset.sum_eq_zero fun u hu ↦ by rw [hm u hu, zero_smul], add_zero]
  · rintro _ ⟨x, hx, rfl⟩
    exact (fibrePoint_spec hX hne hx).1

end Continuity

/-- A full subcomplex holds a point of a piece when it holds its fibre point. -/
theorem fibrePoint_mem_iff (hQ : fullSet K Q = Q) (hX : (s : Set E) ⊆ X) (hne : s.Nonempty)
    (hx : x ∈ levelPiece K X s) : fibrePoint K s x ∈ Q ↔ x ∈ Q := by
  obtain ⟨hf, hb⟩ := fibrePoint_spec hX hne hx
  rw [mem_iff_bary_eq_zero hQ hf.1.1.1, mem_iff_bary_eq_zero hQ hx.1.1]
  refine forall₂_congr fun u _ ↦ ?_
  by_cases hu : u ∈ s
  · refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
    · linarith [hf.1.2.1 u hu]
    · linarith [hx.2.1 u hu]
  · rw [hb, if_neg hu]

/-- A full subcomplex holds a point of a piece when it holds the point of the fibre it comes
from. -/
theorem piecePoint_mem_iff (hQ : fullSet K Q = Q) (hX : (s : Set E) ⊆ X) (hne : s.Nonempty)
    (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hw : ∀ u ∈ s, 0 ≤ w u)
    (hw1 : ∑ u ∈ s, w u = 1) (hz : z ∈ levelFibre K X s) : piecePoint K s w z ∈ Q ↔ z ∈ Q := by
  obtain ⟨hmem, -, hfib⟩ := (bijOn_piecePoint hX hne hcard).2.2 w hw hw1 z hz
  rw [← fibrePoint_mem_iff hQ hX hne hmem, hfib]

/-- The face of a piece which meets a fibre contains the face of the fibre. -/
theorem subset_of_mem_levelFibre (hs : s ∈ (restrict K X).faces)
    (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
    (hx : x ∈ levelFibre K X s ∩ levelPiece K X t) : s ⊆ t := fun u hu ↦ by
  by_contra hut
  have hne := K.nonempty_of_mem_faces hs.1
  have := hx.2.2.2 u (hs.2 hu) hut
  have hm := lt_meanWeight hs.2 hne hcard hx.1.1
  rw [meanWeight, Finset.sum_congr rfl fun v hv ↦ hx.1.2 v hv u hu, Finset.sum_const,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hne.card_pos.ne')] at hm
  linarith

/-- **The meet of a fibre with a piece**, in a full subcomplex: a copy of that part of the fibre of
the larger face, at the middle of the smaller. -/
theorem levelFibre_inter_levelPiece (hQ : fullSet K Q = Q) (hs : s ∈ (restrict K X).faces)
    (ht : t ∈ (restrict K X).faces) (hst : s ⊆ t) (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) :
    levelFibre K X s ∩ levelPiece K X t ∩ Q =
      piecePoint K t (fun u ↦ if u ∈ s then (s.card : ℝ)⁻¹ else 0) ''
        (levelFibre K X t ∩ Q) := by
  have hne := K.nonempty_of_mem_faces ht.1
  have hk : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (K.nonempty_of_mem_faces hs.1).card_pos.ne'
  set ω : E → ℝ := fun u ↦ if u ∈ s then (s.card : ℝ)⁻¹ else 0
  have hω : ∀ u ∈ t, 0 ≤ ω u := fun u _ ↦ by
    simp only [ω]
    split_ifs <;> positivity
  have hω1 : ∑ u ∈ t, ω u = 1 := by
    simp only [ω]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hst, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hk]
  obtain ⟨hbij, hleft, hright⟩ := bijOn_piecePoint ht.2 hne hcard
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨⟨hxs, hxt⟩, hxQ⟩
    refine ⟨fibrePoint K t x, ⟨(fibrePoint_spec ht.2 hne hxt).1,
      (fibrePoint_mem_iff hQ ht.2 hne hxt).2 hxQ⟩, ?_⟩
    have h0 : ∀ u ∈ t, u ∉ s → pieceWeight K t x u = 0 := fun u hu hus ↦ by
      rw [pieceWeight, le_antisymm (hxs.1.2.2 u (ht.2 hu) hus) (hxt.2.1 u hu), sub_self, zero_div]
    have h1 : ∑ u ∈ s, pieceWeight K t x u = 1 := by
      rw [Finset.sum_subset hst fun u hu hus ↦ h0 u hu hus, ← Finset.sum_attach]
      exact ((hbij.mapsTo hxt).1).2
    have heq : ∀ u ∈ t, pieceWeight K t x u = ω u := fun u hu ↦ by
      simp only [ω]
      split_ifs with hus
      · rw [Finset.sum_congr rfl fun v hv ↦ show pieceWeight K t x v = pieceWeight K t x u by
          rw [pieceWeight, pieceWeight, hxs.2 v hv u hus], Finset.sum_const, nsmul_eq_mul] at h1
        rw [eq_inv_of_mul_eq_one_right h1]
      · exact h0 u hu hus
    conv_rhs => rw [← hleft x hxt]
    exact congrArg (fibrePoint K t x + ·) (Finset.sum_congr rfl fun u hu ↦ by rw [heq u hu])
  · rintro _ ⟨z, ⟨hz, hzQ⟩, rfl⟩
    obtain ⟨hmem, hpw, -⟩ := hright ω hω hω1 z hz
    set x := piecePoint K t ω z
    set d := (t.card : ℝ) * (meanWeight K t x - 1 / 8)
    have hd : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hne.card_pos.ne')
      (sub_pos.2 (lt_meanWeight ht.2 hne hcard hmem)).ne'
    have hb : ∀ u ∈ t, bary K u x = 1 / 8 + ω u * d := fun u hu ↦ by
      rw [← hpw u hu, pieceWeight, div_mul_cancel₀ _ hd]
      ring
    refine ⟨⟨⟨⟨hmem.1, fun u hu ↦ hmem.2.1 u (hst hu), fun u huX hu ↦ ?_⟩, fun u hu v hv ↦ ?_⟩,
      hmem⟩, (piecePoint_mem_iff hQ ht.2 hne hcard hω hω1 hz).2 hzQ⟩
    · by_cases hut : u ∈ t
      · rw [hb u hut]
        simp [ω, hu]
      · exact hmem.2.2 u huX hut
    · rw [hb u (hst hu), hb v (hst hv)]
      simp [ω, hu, hv]

end Canon.ShadowRow

end
