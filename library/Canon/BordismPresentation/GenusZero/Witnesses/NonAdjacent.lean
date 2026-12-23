/-
Two markings of the four-holed sphere which no single move joins.
-/
import Canon.BordismPresentation.GenusZero
import Canon.Lemmas.BordismPresentation.GenusZero.PantsMoves
import Canon.Surface.LegoGraph.Witnesses.FusionMove

/-!
# Two markings which are not adjacent

Cut the four-holed sphere along `|z + 1| = 2`, with standard seams in both pieces, or with half
twisted seams in both pieces.  A twist moves all seams by one homeomorphism fixing the boundary,
a braiding keeps the seams of one piece, and either would undo the parity of a half twist.  A
fusion changes the pairs of holes which lie on one side of the curve.

* `BordismPresentation.NonAdjacent.exists_not_adj`: two different vertices which are not adjacent.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness
open BordismPresentation.SeamOrientation

noncomputable section

namespace BordismPresentation.NonAdjacent

/-- A homeomorphism `a` of the standard pants which can be put before the charts of the pieces. -/
def IsPrechart (a : ℂ ≃ₜ ℂ) : Prop :=
  ∀ {ψ : ℂ ≃ₜ ℂ} {W : Set ℂ}, IsPiece ψ W fusionCurve fusionPoint →
    IsPiece (a.trans ψ) W fusionCurve fusionPoint

/-- The identity may be put before the charts. -/
theorem isPrechart_refl : IsPrechart (Homeomorph.refl ℂ) := fun h => h

/-- The half twist may be put before the charts. -/
theorem isPrechart_halfTwist : IsPrechart halfTwistHomeo := by
  intro ψ W ⟨ho, hmem, hcirc, hvert, v, hv, hvp⟩
  have hcoe : ⇑(halfTwistHomeo.trans ψ) = ψ ∘ halfTwist := rfl
  have hC : ∀ C ∈ circles 2 pantsHoles, halfTwist '' C ∈ circles 2 pantsHoles := by
    rw [circles_pants]
    rintro C (rfl | rfl | rfl)
    · left
      exact (image_congr fun z hz => halfTwist_outer (mem_sphere_zero_iff_norm.1 hz).ge).trans
        (image_id' _)
    · right; right
      rw [mem_singleton_iff, image_congr fun z hz => halfTwist_left
        (z := z) (sub_neg_eq_add z 1 ▸ (mem_sphere_iff_norm.1 hz).le), image_add_right]
      ext z
      simp only [mem_preimage, mem_sphere_iff_norm]
      ring_nf
    · right; left
      simp only [image_congr fun z hz => halfTwist_right (z := z) (mem_sphere_iff_norm.1 hz).le,
        sub_eq_add_neg, image_add_right]
      ext z
      simp only [mem_preimage, mem_sphere_iff_norm]
      ring_nf
  have hV : ∀ u ∈ vertices 2 pantsHoles, halfTwist u ∈ vertices 2 pantsHoles := by
    rw [← PantsParity.range_corner]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, (PantsParity.halfTwist_corner k).symm⟩
  refine ⟨fun z => ?_, fun z => ?_, fun C h => ?_, fun u hu => ?_, ?_⟩
  · exact (ho _).comp (isOrientationPreservingAt_halfTwist z)
  · exact (hmem _).trans halfTwist_mem_iff
  · rw [hcoe, image_comp]
    exact hcirc _ (hC C h)
  · exact hvert (hV u hu)
  · rw [← PantsParity.range_corner] at hv ⊢
    obtain ⟨k, rfl⟩ := hv
    refine ⟨_, mem_range_self (Equiv.swap 0 2 k), ?_⟩
    rw [hcoe, Function.comp_apply, PantsParity.halfTwist_corner, Equiv.swap_apply_self, hvp]

/-- The marking with curve `|z + 1| = 2` and in both pieces the standard seams moved by `a`. -/
def marking {a : ℂ ≃ₜ ℂ} (ha : IsPrechart a) : Marking eSurface :=
  markingOf isCut_fusion (ha isPiece_inner) (ha isPiece_outer) isPantsSeams_standardSeams
    isPantsSeams_standardSeams

/-- A marking of two pieces is standard when charts of the pieces carry the standard seams onto
the seams of the marking there. -/
theorem isStandard_markingOf {ψA ψB χA χB : ℂ ≃ₜ ℂ} {WA WB c : Set ℂ} {p : ℂ}
    (hc : IsCut c p WA WB) (hA : IsPiece ψA WA c p) (hB : IsPiece ψB WB c p)
    (hA' : IsPiece χA WA c p) (hB' : IsPiece χB WB c p) {TA TB : Set (Set ℂ)}
    (hTA : Planar.IsPantsSeams TA) (hTB : Planar.IsPantsSeams TB)
    (eA : (fun s => χA '' s) '' standardSeams = (fun s => ψA '' s) '' TA)
    (eB : (fun s => χB '' s) '' standardSeams = (fun s => ψB '' s) '' TB) :
    (markingOf hc hA hB hTA hTB).IsStandard := by
  have key : ∀ {ψ ψ' χ : ℂ ≃ₜ ℂ} {W W' : Set ℂ} (hc : IsCut c p W W') (h : IsPiece ψ W c p)
      (h' : IsPiece ψ' W' c p) (hχ : IsPiece χ W c p) {T T' : Set (Set ℂ)},
      Planar.IsPantsSeams T → Planar.IsPantsSeams T' →
      (fun s => χ '' s) '' standardSeams = (fun s => ψ '' s) '' T →
      seamsIn (seams ψ ψ' T T') ((lift ∘ χ) '' openHoledDisc 2 pantsHoles) =
        (fun s => (lift ∘ χ) '' s) '' standardSeams := by
    intro ψ ψ' χ W W' hc h h' hχ T T' hT hT' e
    have h1 : (lift ∘ χ) '' openHoledDisc 2 pantsHoles = (lift ∘ ψ) '' openHoledDisc 2 pantsHoles := by
      rw [image_comp, image_comp, image_open hχ, image_open h]
    rw [h1, seamsIn_eq hc h h' hT hT']
    have h2 := congrArg (fun F => (fun s => lift '' s) '' F) e
    simp only [image_image] at h2 ⊢
    exact h2.symm
  intro x hx
  change x ∈ ((𝓡∂ 2).boundary Sphere4 ∪ ⋃₀ {lift '' c})ᶜ at hx
  rw [cut_complement hc.1, mem_preimage, hc.2.2.2.2.2.2.2] at hx
  rcases hx with hx | hx
  · refine ⟨lift ∘ χA, ⟨isPieceChart hc hA', key hc hA hB hA' hTA hTB eA⟩, ?_⟩
    rw [image_comp, image_open hA', lift_image (subset_carrier hc)]
    exact hx
  · refine ⟨lift ∘ χB, ⟨isPieceChart (isCut_symm hc) hB', ?_⟩, ?_⟩
    · change seamsIn (seams _ _ _ _) _ = _
      rw [seams_comm]
      exact key (isCut_symm hc) hB hA hB' hTB hTA eB
    · rw [image_comp, image_open hB', lift_image (subset_carrier (isCut_symm hc))]
      exact hx

/-- These markings are standard. -/
theorem isStandard_marking {a : ℂ ≃ₜ ℂ} (ha : IsPrechart a) : (marking ha).IsStandard :=
  isStandard_markingOf isCut_fusion _ _ (ha isPiece_inner) (ha isPiece_outer) _ _ rfl rfl

/-- Positive maps which send the seams into the seams with the corners exchanged as by a
transposition do not exist. -/
theorem false_of_swap {g g' : ℂ → ℂ} (hg : Positive g) (hg' : Positive g') {i j : Fin 3}
    (hij : i ≠ j) (hc : ∀ k, g' (corner k) = g (corner (Equiv.swap i j k)))
    (h : ∀ k, ∃ m, g' '' edge k = g '' edge m) : False := by
  refine not_positive_swap hg hg' hij fun k => ?_
  obtain ⟨m, hm⟩ := h k
  suffices m = Equiv.swap i j k by rw [hm, this]
  by_contra hne
  have hk : Equiv.swap i j m ≠ k := fun e => hne (by rw [← e, Equiv.swap_apply_self])
  obtain ⟨q, hq, he⟩ := hm ▸ mem_image_of_mem g' (PantsParity.corner_mem_edge_iff.2 hk)
  rw [hc, Equiv.swap_apply_self] at he
  have hcm : corner m ∈ triangle :=
    edge_subset (m + 1) (PantsParity.corner_mem_edge_iff.2 (by fin_cases m <;> decide))
  exact PantsParity.corner_mem_edge_iff.1 (hg.injOn (edge_subset _ hq) hcm he ▸ hq) rfl

/-- The chart of a piece of the standard cut is positive. -/
theorem positive_piece {ψ : ℂ ≃ₜ ℂ} {W : Set ℂ} (h : IsPiece ψ W fusionCurve fusionPoint) :
    Positive ψ :=
  positive_of_isOrientationPreservingAt ψ.continuous.continuousOn ψ.injective.injOn (h.1 _)

/-- The inner chart sends a corner to the point of the curve or inside the curve. -/
theorem inner_corner (k : Fin 3) :
    innerChart (corner k) = fusionPoint ∨ ‖innerChart (corner k) + 1‖ < 2 := by
  fin_cases k
  · refine Or.inr ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    simp [innerChart, corner, leftPoint]; norm_num
  · exact Or.inl (by simp [innerChart, corner, outerPoint, fusionPoint]; ring)
  · refine Or.inr ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    simp [innerChart, corner, rightPoint]; norm_num

/-- The outer chart sends a corner to the point of the curve or outside the curve. -/
theorem outer_corner (k : Fin 3) :
    outerChart (corner k) = fusionPoint ∨ 2 < ‖outerChart (corner k) + 1‖ := by
  fin_cases k
  · exact Or.inl outerChart_leftPoint
  · refine Or.inr (lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _))
    simp [corner, outerChart_outerPoint]
    norm_num
  · refine Or.inr (lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _))
    simp [corner, outerChart_rightPoint]; norm_num

/-- The two charts share no corner value but the point of the curve. -/
theorem inner_ne_outer {i j : Fin 3} (h : innerChart (corner i) = outerChart (corner j)) :
    innerChart (corner i) = fusionPoint := by
  rcases inner_corner i with e | e
  · exact e
  rcases outer_corner j with e' | e'
  · exact h.trans e'
  · exact absurd (h ▸ e) (not_lt.2 e'.le)

/-- The chart of a piece takes each standard seam into the piece and the images of the corners. -/
theorem image_edge_subset {ψ : ℂ ≃ₜ ℂ} {W : Set ℂ} (h : IsPiece ψ W fusionCurve fusionPoint)
    (k : Fin 3) : ψ '' edge k ⊆ W ∪ range (ψ ∘ corner) := by
  rintro _ ⟨z, hz, rfl⟩
  rcases PantsParity.triangle_subset (edge_subset k hz) with h' | ⟨i, rfl⟩
  · exact Or.inl ((h.2.1 z).2 h')
  · exact Or.inr (mem_range_self i)

/-- The seams of a marking, edge by edge. -/
theorem mem_seams_iff {a : ℂ ≃ₜ ℂ} (ha : IsPrechart a) {A : Set Sphere4} :
    A ∈ (marking ha).seams ↔ ∃ k, lift '' (a.trans innerChart '' edge k) = A ∨
      lift '' (a.trans outerChart '' edge k) = A := by
  change A ∈ (fun s => lift '' s) '' (_ ∪ _) ↔ _
  simp only [← PantsParity.range_edge, mem_image, mem_union, mem_range]
  aesop

/-- A homeomorphism fixing the boundary and the point of the curve, extended to the plane. -/
theorem exists_extension_fixing {k : Sphere4 ≃ₜ Sphere4}
    (hk : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4))
    (hp : k (lift fusionPoint) = lift fusionPoint) :
    ∃ (K : ℂ ≃ₜ ℂ) (R : ℝ), (∀ z, R ≤ ‖z‖ → K z = z) ∧
      (∀ v, v = fusionPoint ∨ v ∈ vertices 4 fourHoles → K v = v) ∧
      ∀ s ⊆ sphere4.carrier, Subtype.val '' (k '' (lift '' s)) = K '' s := by
  have hb : Bornology.IsBounded sphere4.carrier :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := 4)).subset
      (FusionWitness.carrier_eq ▸ fun z hz => hz.1)
  obtain ⟨K, R, hR, hK⟩ := PantsParity.exists_extension sphere4.isClosed_carrier hb
    sphere4.isOpen_inner sphere4.inner_subset_carrier k fun x hx => hk x (by
      rw [FusionWitness.boundary_eq]; exact ⟨x.2, hx⟩)
  refine ⟨K, R, hR, fun v hv => ?_, fun s hs => ?_⟩
  · rcases hv with rfl | hv
    · have hc := sphere4.inner_subset_carrier (fusionCurve_subset_inner fusionPoint_mem)
      have h := hK (lift fusionPoint)
      rwa [hp, FusionWitness.val_lift hc] at h
    · obtain ⟨j, rfl⟩ := FusionWitness.vertices_eq ▸ hv
      have h := hK (lift (vertex j))
      rwa [hk _ (eSurface.markedPoints_subset (by
        show (lift (vertex j) : ℂ) ∈ vertices 4 fourHoles
        rwa [FusionWitness.val_lift (vertex_mem_carrier j)])),
        FusionWitness.val_lift (vertex_mem_carrier j)] at h
  · rw [image_image, image_image]
    exact image_congr fun z hz => by rw [← hK, FusionWitness.val_lift (hs hz)]

/-- The seams of a piece lie in the four-holed sphere. -/
theorem subset_carrier_seam {a : ℂ ≃ₜ ℂ} (ha : IsPrechart a) {ψ : ℂ ≃ₜ ℂ} {W W' : Set ℂ}
    (hc : IsCut fusionCurve fusionPoint W W') (h : IsPiece ψ W fusionCurve fusionPoint)
    (k : Fin 3) : a.trans ψ '' edge k ⊆ sphere4.carrier := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ PantsModel.pants.carrier := (PantsModel.seams_subset isPantsSeams_standardSeams
    (PantsParity.range_edge ▸ mem_range_self k)).1 hz
  rcases mapsTo_carrier (ha h) hz' with (e | e) | e
  · exact subset_carrier hc e
  · exact sphere4.inner_subset_carrier (hc.1 e)
  · exact e.1

/-- A homeomorphism fixing the boundary and the point does not carry all seams of one piece, moved
by `a`, to seams moved by `b`, when `a` and `b` differ in parity. -/
theorem false_of_piece {k : Sphere4 ≃ₜ Sphere4}
    (hk : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4))
    (hp : k (lift fusionPoint) = lift fusionPoint) {a b : ℂ ≃ₜ ℂ} (ha : IsPrechart a)
    (hb : IsPrechart b) (hab : ∀ j, a (corner j) = b (corner (Equiv.swap 0 2 j)))
    {ψ ψ' : ℂ ≃ₜ ℂ} {W W' : Set ℂ} (hc : IsCut fusionCurve fusionPoint W W')
    (hψ : IsPiece ψ W fusionCurve fusionPoint) (hψ' : IsPiece ψ' W' fusionCurve fusionPoint)
    (hsep : ∀ i j, ψ (corner i) = ψ' (corner j) → ψ (corner i) = fusionPoint)
    (hba : ∀ j, ∃ i, b (corner j) = corner i)
    (h : ∀ i, ∃ m, k '' (lift '' (a.trans ψ '' edge i)) = lift '' (b.trans ψ '' edge m) ∨
      k '' (lift '' (a.trans ψ '' edge i)) = lift '' (b.trans ψ' '' edge m)) : False := by
  obtain ⟨K, R, hR, hKv, hKs⟩ := exists_extension_fixing hk hp
  have hfix : ∀ j, K (ψ (b (corner j))) = ψ (b (corner j)) := fun j => by
    refine hKv _ ?_
    have hv : corner j ∈ vertices 2 pantsHoles := PantsParity.range_corner ▸ mem_range_self j
    exact (hb hψ).2.2.2.1 hv
  refine false_of_swap (g := b.trans ψ) (g' := K ∘ a.trans ψ) (i := 0) (j := 2)
    (positive_piece (hb hψ)) ((positive_piece (ha hψ)).homeo_comp K hR) (by decide) (fun j => ?_)
    fun i => ?_
  · change K (ψ (a (corner j))) = ψ (b (corner _))
    rw [hab, hfix]
  obtain ⟨m, hm⟩ := h i
  refine ⟨m, ?_⟩
  have hsub := subset_carrier_seam ha hc hψ i
  have e : ∀ s ⊆ sphere4.carrier, k '' (lift '' (a.trans ψ '' edge i)) = lift '' s →
      K '' (a.trans ψ '' edge i) = s := fun s hs e => by
    rw [← hKs _ hsub, e, FusionWitness.lift_image hs, Subtype.image_preimage_coe,
      inter_eq_right.2 hs]
  rcases hm with hm | hm
  · rw [image_comp]
    exact e _ (subset_carrier_seam hb hc hψ m) hm
  exfalso
  have he := e _ (subset_carrier_seam hb (isCut_symm hc) hψ' m) hm
  obtain ⟨j, hj, hne⟩ : ∃ j, corner j ∈ edge i ∧ ψ (a (corner j)) ≠ fusionPoint := by
    by_cases hone : ψ (a (corner (i + 1))) = fusionPoint
    · refine ⟨i + 2, PantsParity.corner_mem_edge_iff.2 (by fin_cases i <;> decide), fun h2 => ?_⟩
      have := PantsParity.corner_injective (a.injective (ψ.injective (h2.trans hone.symm)))
      fin_cases i <;> simp at this
    · exact ⟨i + 1, PantsParity.corner_mem_edge_iff.2 (by fin_cases i <;> decide), hone⟩
  have hmem : ψ (a (corner j)) ∈ b.trans ψ' '' edge m := by
    rw [← he]
    refine ⟨ψ (a (corner j)), mem_image_of_mem _ hj, ?_⟩
    rw [hab, hfix]
  have hv : ψ (a (corner j)) ∈ vertices 4 fourHoles := by
    have h1 : ψ (a (corner j)) ∈ insert fusionPoint (vertices 4 fourHoles) :=
      (ha hψ).2.2.2.1 (PantsParity.range_corner ▸ mem_range_self j)
    exact h1.resolve_left hne
  obtain ⟨q, hq⟩ := FusionWitness.vertices_eq ▸ hv
  rcases image_edge_subset (hb hψ') m hmem with hW | ⟨l, hl⟩
  · exact (sphere4.mem_sdiff_inner.2 ⟨q, hq ▸ vertex_mem_sphere q⟩).2
      (hc.2.2.2.2.2.2.2.symm.subset (Or.inr hW)).1
  · obtain ⟨l', hl'⟩ := hba l
    obtain ⟨i', hi'⟩ := hba (Equiv.swap 0 2 j)
    rw [hab, hi'] at hl hne
    exact hne (hsep i' l' (by simpa [hl'] using hl.symm))

/-- The same for either piece, with the seams of the whole marking as targets. -/
theorem false_of_inner_or_outer {k : Sphere4 ≃ₜ Sphere4}
    (hk : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4))
    (hp : k (lift fusionPoint) = lift fusionPoint) {a b : ℂ ≃ₜ ℂ} (ha : IsPrechart a)
    (hb : IsPrechart b) (hab : ∀ j, a (corner j) = b (corner (Equiv.swap 0 2 j)))
    (hba : ∀ j, ∃ i, b (corner j) = corner i)
    (h : (∀ i, k '' (lift '' (a.trans innerChart '' edge i)) ∈ (marking hb).seams) ∨
      ∀ i, k '' (lift '' (a.trans outerChart '' edge i)) ∈ (marking hb).seams) : False := by
  rcases h with h | h
  · exact false_of_piece hk hp ha hb hab isCut_fusion isPiece_inner isPiece_outer
      (fun _ _ => inner_ne_outer) hba fun i => by
        obtain ⟨m, hm⟩ := (mem_seams_iff hb).1 (h i)
        exact ⟨m, hm.imp Eq.symm Eq.symm⟩
  · exact false_of_piece hk hp ha hb hab (isCut_symm isCut_fusion) isPiece_outer isPiece_inner
      (fun _ _ e => e.trans (inner_ne_outer e.symm)) hba fun i => by
        obtain ⟨m, hm⟩ := (mem_seams_iff hb).1 (h i)
        exact ⟨m, (hm.imp Eq.symm Eq.symm).symm⟩

/-- With no curve left, the interior is the only piece. -/
theorem eq_of_isCutComponent {U : Set Sphere4} (hU : IsCutComponent (𝓡∂ 2) ∅ U) :
    U = ((𝓡∂ 2).boundary Sphere4)ᶜ := by
  obtain ⟨x, hx, rfl⟩ := hU
  obtain ⟨y, -, hy⟩ := (isPieceChart_whole (V := eSurface.markedPoints) subset_rfl).2.2.1
  simp only [sUnion_empty, union_empty] at hx hy ⊢
  rw [← FusionWitness.inner_eq, FusionWitness.lift_image sphere4.inner_subset_carrier] at hy
  have e : ((𝓡∂ 2).boundary Sphere4)ᶜ = Subtype.val ⁻¹' sphere4.inner := by
    ext q
    simp [FusionWitness.boundary_eq]
  rw [e] at hx hy ⊢
  rw [connectedComponentIn_eq (show x ∈ connectedComponentIn _ y from hy ▸ hx) |>.symm, ← hy]

/-- Two marked points joined off an image of the standard curve are on one side of it. -/
theorem same_side {k : Sphere4 ≃ₜ Sphere4}
    (hk : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4)) {Z : Set Sphere4}
    (hZ : IsPreconnected Z) (hd : Disjoint Z (k '' (lift '' fusionCurve))) {u v : Sphere4}
    (hu : u ∈ Z) (hv : v ∈ Z) (hub : u ∈ (𝓡∂ 2).boundary Sphere4)
    (hvb : v ∈ (𝓡∂ 2).boundary Sphere4) (h : ‖(u : ℂ) + 1‖ < 2) : ‖(v : ℂ) + 1‖ < 2 := by
  let f : Sphere4 → ℝ := fun q => ‖((k.symm q : Sphere4) : ℂ) + 1‖
  have hf : Continuous f :=
    ((continuous_subtype_val.comp k.symm.continuous).add continuous_const).norm
  have e : ∀ q, q ∈ (𝓡∂ 2).boundary Sphere4 → f q = ‖(q : ℂ) + 1‖ := fun q hq => by
    simp only [f, (Homeomorph.symm_apply_eq k).2 (hk q hq).symm]
  rw [← e v hvb]
  rw [← e u hub] at h
  by_contra hn
  obtain ⟨q, hq, hq2⟩ := hZ.intermediate_value hu hv hf.continuousOn ⟨h.le, not_lt.1 hn⟩
  refine disjoint_left.1 hd hq ⟨k.symm q, ?_, k.apply_symm_apply q⟩
  rw [FusionWitness.lift_image (fusionCurve_subset_inner.trans sphere4.inner_subset_carrier),
    mem_preimage, fusionCurve, mem_sphere_iff_norm, sub_neg_eq_add]
  exact hq2

/-- The standard seams of the four-holed sphere lie in its interior, apart from the lowest points
of its circles. -/
theorem fusionSeams_subset : ∀ s ∈ fusionSeams, s ⊆ sphere4.inner ∪ vertices 4 fourHoles := by
  have key : ∀ {ψ : ℂ ≃ₜ ℂ} {W W' : Set ℂ}, IsCut fusionCurve fusionPoint W W' →
      IsPiece ψ W fusionCurve fusionPoint → ∀ {T : Set (Set ℂ)}, Planar.IsPantsSeams T →
      ∀ A ∈ T, ψ '' A ⊆ sphere4.inner ∪ vertices 4 fourHoles := by
    rintro ψ W W' hcut h T ⟨A, B, C, hA, hB, hC, -, -, -, rfl⟩ D hD _ ⟨z, hz, rfl⟩
    have harc : ∀ {A : Set ℂ} {p q : ℂ}, Planar.IsPantsArc A p q →
        p ∈ vertices 2 pantsHoles → q ∈ vertices 2 pantsHoles → z ∈ A →
        ψ z ∈ sphere4.inner ∪ vertices 4 fourHoles := by
      rintro A p q ⟨γ, -, rfl, rfl, rfl, hin⟩ hp hq ⟨t, rfl⟩
      have hvert : ∀ u ∈ vertices 2 pantsHoles, ψ u ∈ sphere4.inner ∪ vertices 4 fourHoles :=
        fun u hu => by
          rcases h.2.2.2.1 hu with e | e
          · exact Or.inl (e ▸ fusionCurve_subset_inner fusionPoint_mem)
          · exact Or.inr e
      by_cases t0 : t = 0
      · exact t0 ▸ hvert _ hp
      by_cases t1 : t = 1
      · exact t1 ▸ hvert _ hq
      exact Or.inl (hcut.2.2.2.2.2.2.2.symm.subset (Or.inl ((h.2.1 _).2 (hin t t0 t1)))).1
    simp only [mem_insert_iff, mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl
    · exact harc hA (by simp [vertices_pants]) (by simp [vertices_pants]) hz
    · exact harc hB (by simp [vertices_pants]) (by simp [vertices_pants]) hz
    · exact harc hC (by simp [vertices_pants]) (by simp [vertices_pants]) hz
  rw [fusionSeams_eq]
  rintro _ (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
  · exact key isCut_fusion isPiece_inner Planar.isPantsSeams_standardSeams A hA
  · exact key (isCut_symm isCut_fusion) isPiece_outer isPantsSeams_outerSeams A hA

/-- Each marked point lies on a seam of the markings. -/
theorem exists_seam_vertex {a : ℂ ≃ₜ ℂ} (ha : IsPrechart a)
    (hsurj : ∀ j, ∃ i, a (corner i) = corner j) (j : Fin 4) :
    ∃ A ∈ (marking ha).seams, lift (vertex j) ∈ A := by
  have hv : ∃ l, innerChart (corner l) = vertex j ∨ outerChart (corner l) = vertex j := by
    fin_cases j
    · exact ⟨1, Or.inr (by simp [corner, vertex, outerChart_outerPoint])⟩
    · exact ⟨0, Or.inl (by simp [corner, vertex, innerChart, leftPoint]; ring)⟩
    · exact ⟨2, Or.inl (by simp [corner, vertex, innerChart, rightPoint]; ring)⟩
    · exact ⟨2, Or.inr (by simp [corner, vertex, outerChart_rightPoint])⟩
  obtain ⟨l, hl⟩ := hv
  obtain ⟨i, hi⟩ := hsurj l
  obtain ⟨m, hm⟩ : ∃ m, corner i ∈ edge m :=
    ⟨i + 1, PantsParity.corner_mem_edge_iff.2 (by fin_cases i <;> decide)⟩
  rcases hl with hl | hl
  · exact ⟨_, (mem_seams_iff ha).2 ⟨m, Or.inl rfl⟩,
      mem_image_of_mem _ ⟨corner i, hm, by rw [Homeomorph.trans_apply, hi, hl]⟩⟩
  · exact ⟨_, (mem_seams_iff ha).2 ⟨m, Or.inr rfl⟩,
      mem_image_of_mem _ ⟨corner i, hm, by rw [Homeomorph.trans_apply, hi, hl]⟩⟩

/-- The horizontal segment under the holes lies in the four-holed sphere. -/
theorem line_mem_holedDisc {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ 2) :
    ((x : ℂ) - Complex.I / 2) ∈ holedDisc 4 fourHoles := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (norm_sub_le _ _).trans ?_
    simp
    linarith [abs_le.2 ⟨h1, h2⟩]
  · simp only [mem_iUnion, mem_ball, not_exists, not_lt]
    intro y hy
    rw [dist_eq_norm]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [fourHoles] at hy
    rcases hy with rfl | rfl | rfl <;> simp

/-- Away from the lowest points of the holes this segment is inside. -/
theorem line_mem_openHoledDisc {x : ℝ} (h1 : -2 < x) (h2 : x < 2) (h0 : x ≠ 0) :
    ((x : ℂ) - Complex.I / 2) ∈ openHoledDisc 4 fourHoles := by
  have hb : ∀ c : ℝ, x ≠ c → 1 / 2 < ‖(x : ℂ) - Complex.I / 2 - c‖ := fun c hc => by
    have e := Complex.sq_norm ((x : ℂ) - Complex.I / 2 - c)
    simp [Complex.normSq_apply] at e
    nlinarith [norm_nonneg ((x : ℂ) - Complex.I / 2 - c), mul_self_pos.2 (sub_ne_zero.2 hc)]
  rw [FusionWitness.mem_openHoledDisc_iff]
  have e2 := hb (-2) h1.ne'
  have e0 := hb 0 h0
  have e3 := hb 2 h2.ne
  push_cast at e2 e0 e3
  refine ⟨(norm_sub_le _ _).trans_lt ?_, by simpa using e2, by simpa using e0, e3⟩
  simp
  have := abs_lt.2 ⟨h1, h2⟩
  linarith

/-- A fusion does not lead from one image of the two markings to another. -/
theorem not_isFusionMove {a b : ℂ ≃ₜ ℂ} (ha : IsPrechart a) (hb : IsPrechart b)
    (hsurj : ∀ j, ∃ i, a (corner i) = corner j) {k₀ k₁ : Sphere4 ≃ₜ Sphere4}
    (h₀ : k₀ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4))
    (h₁ : k₁ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4)) {M M' : Marking eSurface}
    (i₀ : Marking.IsImage k₀ (marking ha) M) (i₁ : Marking.IsImage k₁ (marking hb) M') :
    ¬ M.IsFusionMove M' := by
  rintro ⟨c, hcm, φ, hφ, hφc, -, hs, hcur, -, -⟩
  have hc₀ : M.curves = {k₀ '' (lift '' fusionCurve)} := i₀.1.trans image_singleton
  obtain rfl : c = k₀ '' (lift '' fusionCurve) := by rwa [hc₀] at hcm
  rw [hc₀, Set.sdiff_self] at hφ hcur
  have hφc' : φ '' (mirror '' fusionCurve) = k₁ '' (lift '' fusionCurve) := by
    have h := (i₁.1.trans image_singleton).symm.trans hcur
    rw [insert_empty_eq, singleton_eq_singleton_iff] at h
    exact h.symm
  obtain ⟨hc, hi, hcut, -, hcirc, -⟩ := hφ
  have hU := eq_of_isCutComponent hcut
  have hint : ∀ z ∈ openHoledDisc 4 fourHoles, φ z ∉ (𝓡∂ 2).boundary Sphere4 := fun z hz =>
    (hU.subset (mem_image_of_mem φ hz))
  have hbd : ∀ j, φ (vertex j) ∈ (𝓡∂ 2).boundary Sphere4 := fun j => by
    have hC : sphere (sphere4.centre j) (sphere4.radius j) ∈ circles 4 fourHoles :=
      FusionWitness.circles_eq ▸ mem_range_self j
    rcases (hcirc _ hC).2 with h | ⟨x, -, h⟩
    · exact absurd h (notMem_empty _)
    · exact connectedComponentIn_subset _ _ (h ▸ mem_image_of_mem φ (vertex_mem_sphere j))
  have hall : M.seams = (fun s => φ '' s) '' fusionSeams := by
    rw [← hs, eq_comm]
    refine subset_antisymm (fun A h => h.1) fun A hA => ⟨hA, ?_⟩
    obtain ⟨q, hq, hq'⟩ := M.seam_meets A hA
    exact ⟨q, hq, hU ▸ fun h => hq' (Or.inl h)⟩
  have hcover : ∀ j, ∃ i, φ (vertex i) = lift (vertex j) := by
    intro j
    have hvb : lift (vertex j) ∈ (𝓡∂ 2).boundary Sphere4 :=
      eSurface.markedPoints_subset (by
        show (lift (vertex j) : ℂ) ∈ vertices 4 fourHoles
        rw [FusionWitness.val_lift (vertex_mem_carrier j), FusionWitness.vertices_eq]
        exact mem_range_self j)
    obtain ⟨A₀, hA₀, hj⟩ := exists_seam_vertex ha hsurj j
    obtain ⟨A, hA, hjA⟩ : ∃ A ∈ M.seams, lift (vertex j) ∈ A :=
      ⟨_, i₀.2.2 ▸ mem_image_of_mem _ hA₀, h₀ _ hvb ▸ mem_image_of_mem _ hj⟩
    rw [hall] at hA
    obtain ⟨s, hs', rfl⟩ := hA
    obtain ⟨z, hz, hzv⟩ := hjA
    rcases fusionSeams_subset s hs' hz with h | h
    · exact absurd (hzv ▸ hvb) (hint z (FusionWitness.inner_eq ▸ h))
    · obtain ⟨i, rfl⟩ := FusionWitness.vertices_eq ▸ h
      exact ⟨i, hzv⟩
  have hv : vertex 1 = ((-2 : ℝ) : ℂ) - Complex.I / 2 ∧
      vertex 2 = ((0 : ℝ) : ℂ) - Complex.I / 2 ∧ vertex 3 = ((2 : ℝ) : ℂ) - Complex.I / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [vertex]
    ring
  have side : ∀ {k : Sphere4 ≃ₜ Sphere4}, k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4) →
      ∀ {C : Set ℂ} {l u : ℝ}, l ≤ u → -2 ≤ l → u ≤ 2 → C ⊆ openHoledDisc 4 fourHoles →
      φ '' C = k '' (lift '' fusionCurve) →
      φ ((l : ℂ) - Complex.I / 2) ∈ (𝓡∂ 2).boundary Sphere4 →
      φ ((u : ℂ) - Complex.I / 2) ∈ (𝓡∂ 2).boundary Sphere4 →
      (∀ x ∈ Ioo l u, x ≠ 0 ∧ ((x : ℂ) - Complex.I / 2) ∉ C) →
      (‖(φ ((l : ℂ) - Complex.I / 2) : ℂ) + 1‖ < 2 ↔
        ‖(φ ((u : ℂ) - Complex.I / 2) : ℂ) + 1‖ < 2) := by
    intro k hk C l u hlu hl hu hCU hC hlb hub hoff
    let γ : ℝ → Sphere4 := fun x => φ ((x : ℂ) - Complex.I / 2)
    have hγ : IsPreconnected (γ '' Icc l u) :=
      isPreconnected_Icc.image γ (hc.comp (by fun_prop) fun x hx =>
        line_mem_holedDisc (hl.trans hx.1) (hx.2.trans hu))
    have hd : Disjoint (γ '' Icc l u) (k '' (lift '' fusionCurve)) := by
      rw [← hC, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, e⟩
      have hxb : γ x ∉ (𝓡∂ 2).boundary Sphere4 := e ▸ hint w (hCU hw)
      have hxo : x ∈ Ioo l u :=
        ⟨lt_of_le_of_ne hx.1 fun h => hxb (by subst h; exact hlb),
          lt_of_le_of_ne hx.2 fun h => hxb (by subst h; exact hub)⟩
      obtain ⟨h0, hnC⟩ := hoff x hxo
      exact hnC (hi (line_mem_openHoledDisc (by linarith [hxo.1]) (by linarith [hxo.2]) h0)
        (hCU hw) e.symm ▸ hw)
    have hlm := mem_image_of_mem γ (left_mem_Icc.2 hlu)
    have hum := mem_image_of_mem γ (right_mem_Icc.2 hlu)
    exact ⟨same_side hk hγ hd hlm hum hlb hub, same_side hk hγ hd hum hlm hub hlb⟩
  have hCi : fusionCurve ⊆ openHoledDisc 4 fourHoles :=
    FusionWitness.inner_eq ▸ fusionCurve_subset_inner
  have hCm : mirror '' fusionCurve ⊆ openHoledDisc 4 fourHoles := by
    rintro _ ⟨z, hz, rfl⟩
    exact FusionWitness.inner_eq ▸ mirror_mem_inner.2 (fusionCurve_subset_inner hz)
  obtain ⟨hv1, hv2, hv3⟩ := hv
  have near : ∀ {x a : ℝ}, |x - a| < 1 → ‖(x : ℂ) - Complex.I / 2 - (a : ℂ)‖ < 2 := fun h =>
    (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp; linarith)
  have s12 := side h₀ (C := fusionCurve) (l := -2) (u := 0) (by norm_num) le_rfl (by norm_num)
    hCi hφc (hv1 ▸ hbd 1) (hv2 ▸ hbd 2) fun x hx => ⟨hx.2.ne, fun h => by
      rw [fusionCurve, mem_sphere_iff_norm] at h
      have := near (x := x) (a := -1) (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
      push_cast at this
      linarith⟩
  have s23 := side h₁ (C := mirror '' fusionCurve) (l := 0) (u := 2) (by norm_num) (by norm_num)
    le_rfl hCm hφc' (hv2 ▸ hbd 2) (hv3 ▸ hbd 3) fun x hx => ⟨hx.1.ne', fun h => by
      rw [fusionCurve, mirror_image_sphere, show mirror (-1) = ((1 : ℝ) : ℂ) by simp [mirror],
        mem_sphere_iff_norm] at h
      have := near (x := x) (a := 1) (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
      linarith⟩
  rw [← hv1, ← hv2] at s12
  rw [← hv2, ← hv3] at s23
  choose f hf using hcover
  have hval : ∀ j, (φ (vertex (f j)) : ℂ) = vertex j := fun j => by
    rw [hf, FusionWitness.val_lift (vertex_mem_carrier j)]
  have hf0 : ∀ j, f j ≠ 0 → (‖vertex j + 1‖ < 2 ↔ ‖(φ (vertex 1) : ℂ) + 1‖ < 2) := by
    intro j hj
    rw [← hval j]
    generalize f j = m at hj
    fin_cases m
    · exact absurd rfl hj
    · rfl
    · exact s12.symm
    · exact s23.symm.trans s12.symm
  have hnorm : ‖vertex 1 + 1‖ < 2 ∧ ‖vertex 2 + 1‖ < 2 ∧ ¬ ‖vertex 0 + 1‖ < 2 ∧
      ¬ ‖vertex 3 + 1‖ < 2 := by
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp [vertex]; norm_num),
      (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp [vertex]; norm_num),
      not_lt.2 ((Complex.abs_im_le_norm _).trans' (by simp [vertex]; norm_num)),
      not_lt.2 ((Complex.abs_re_le_norm _).trans' (by simp [vertex]; norm_num))⟩
  have hinj : ∀ i j, f i = f j → i ≠ j → False := fun i j h hij => by
    have e := hval i
    rw [h, hval j] at e
    revert e
    fin_cases i <;> fin_cases j <;> simp [vertex, Complex.ext_iff] at hij ⊢ <;> norm_num
  rcases em (∃ j, (j = 1 ∨ j = 2) ∧ f j ≠ 0) with ⟨j, hj, hj0⟩ | hin
  · have hin' : ‖(φ (vertex 1) : ℂ) + 1‖ < 2 := by
      rcases hj with rfl | rfl
      · exact (hf0 _ hj0).1 hnorm.1
      · exact (hf0 _ hj0).1 hnorm.2.1
    by_cases h0 : f 0 = 0
    · refine hnorm.2.2.2 ((hf0 3 fun h3 => hinj 0 3 (h0.trans h3.symm) (by decide)).2 hin')
    · exact hnorm.2.2.1 ((hf0 0 h0).2 hin')
  · push Not at hin
    exact hinj 1 2 ((hin 1 (Or.inl rfl)).trans (hin 2 (Or.inr rfl)).symm) (by decide)

/-- No twist, braiding or fusion leads from one of the two markings to the other, even after
homeomorphisms fixing the boundary. -/
theorem not_move {a b : ℂ ≃ₜ ℂ} (ha : IsPrechart a) (hb : IsPrechart b)
    (hab : ∀ j, a (corner j) = b (corner (Equiv.swap 0 2 j)))
    (hba : ∀ j, ∃ i, b (corner j) = corner i) (hsurj : ∀ j, ∃ i, a (corner i) = corner j)
    {M M' : Marking eSurface} (hM : M.toClass = (marking ha).toClass)
    (hM' : M'.toClass = (marking hb).toClass) :
    ¬ (M.IsTwistMove M' ∨ M.IsBraidingMove M' ∨ M.IsFusionMove M') := by
  obtain ⟨k₀, h₀, i₀⟩ := PantsMoves.exists_isImage_of_toClass_eq hM.symm
  obtain ⟨k₁, h₁, i₁⟩ := PantsMoves.exists_isImage_of_toClass_eq hM'.symm
  rintro (⟨-, h, -, -, hi⟩ | ⟨φ, ⟨hφ, -⟩, hcur, hpts, hs⟩ | h)
  · have e := (i₀.trans hi).trans i₁.symm
    have hp := e.2.1
    refine false_of_inner_or_outer (mul_mem (inv_mem h₁) (mul_mem h.2.2.1 h₀)) ?_ ha hb hab hba
      (Or.inl fun i => e.2.2 ▸ mem_image_of_mem _ ((mem_seams_iff ha).2 ⟨i, Or.inl rfl⟩))
    exact (singleton_eq_singleton_iff.1 (hp.trans image_singleton)).symm
  · refine false_of_inner_or_outer (k := k₁⁻¹ * k₀) (mul_mem (inv_mem h₁) h₀) ?_ ha hb hab hba ?_
    · have h := i₁.2.1.symm.trans (hpts.symm.trans i₀.2.1)
      change k₁ '' {lift fusionPoint} = k₀ '' {lift fusionPoint} at h
      rw [image_singleton, image_singleton, singleton_eq_singleton_iff] at h
      exact (Homeomorph.symm_apply_eq k₁).2 h.symm
    obtain ⟨x, -, hU⟩ := hφ.2.2.1
    have hpre : IsPreconnected
        (Subtype.val '' (k₀.symm '' (φ '' openHoledDisc 2 pantsHoles)) : Set ℂ) := by
      rw [hU]
      exact (isPreconnected_connectedComponentIn.image _ k₀.symm.continuous.continuousOn).image _
        continuous_subtype_val.continuousOn
    have hsub : (Subtype.val '' (k₀.symm '' (φ '' openHoledDisc 2 pantsHoles)) : Set ℂ) ⊆
        innerPiece ∪ outerPiece := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hq' := connectedComponentIn_subset _ _ (hU ▸ hq)
      rw [← inner_diff_fusionCurve]
      show k₀.symm q ∈ Subtype.val ⁻¹' (sphere4.inner \ fusionCurve)
      rw [← cut_complement fusionCurve_subset_inner]
      rintro (hb' | hb')
      · refine hq' (Or.inl ?_)
        rw [← k₀.apply_symm_apply q, h₀ _ hb']
        exact hb'
      · refine hq' (Or.inr ?_)
        rw [sUnion_singleton] at hb'
        rw [← hcur, i₀.1]
        exact ⟨_, mem_image_of_mem _ (mem_singleton _), k₀.symm q, hb', k₀.apply_symm_apply q⟩
    have retained : ∀ {ψ : ℂ ≃ₜ ℂ} {W W' : Set ℂ}, IsCut fusionCurve fusionPoint W W' →
        IsPiece ψ W fusionCurve fusionPoint →
        (Subtype.val '' (k₀.symm '' (φ '' openHoledDisc 2 pantsHoles)) : Set ℂ) ⊆ W' →
        ∀ i, lift '' (a.trans ψ '' edge i) ∈ (marking ha).seams →
        (k₁⁻¹ * k₀) '' (lift '' (a.trans ψ '' edge i)) ∈ (marking hb).seams := by
      intro ψ W W' hcut hψ hW i hmem
      have hM : k₀ '' (lift '' (a.trans ψ '' edge i)) ∈ M'.seams := by
        have hA : k₀ '' (lift '' (a.trans ψ '' edge i)) ∈ M.seams :=
          i₀.2.2 ▸ mem_image_of_mem _ hmem
        rw [hs] at hA
        refine hA.elim And.left fun ⟨t, ht, e⟩ => absurd ?_ (show
          ¬ (k₀ '' (lift '' (a.trans ψ '' edge i)) ∩
            φ '' openHoledDisc 2 pantsHoles).Nonempty from ?_)
        · obtain ⟨-, z, hzt, hz⟩ := PantsModel.seams_subset isPantsSeams_standardSeams ht
          exact ⟨φ (halfTwist z), e ▸ mem_image_of_mem _ (mem_image_of_mem _ hzt),
            mem_image_of_mem _ (halfTwist_mem_iff.2 (PantsModel.inner_eq ▸ hz))⟩
        rintro ⟨_, ⟨y, hy, rfl⟩, hyU⟩
        refine disjoint_left.1 (seam_meets_only hcut (ha hψ) isPantsSeams_standardSeams
          (PantsParity.range_edge ▸ mem_range_self i)).2 hy ?_
        exact hW ⟨y, ⟨_, hyU, k₀.symm_apply_apply y⟩, rfl⟩
      rw [i₁.2.2] at hM
      obtain ⟨B, hB, hBe⟩ := hM
      have : (k₁⁻¹ * k₀) '' (lift '' (a.trans ψ '' edge i)) = B := by
        rw [show ⇑(k₁⁻¹ * k₀) = k₁.symm ∘ k₀ from rfl, image_comp, ← hBe, Homeomorph.image_symm,
          preimage_image_eq _ k₁.injective]
      rwa [this]
    rcases isPreconnected_iff_subset_of_disjoint.1 hpre _ _ isCut_fusion.2.2.2.2.1
        isCut_fusion.2.2.2.2.2.1 hsub
        (by rw [isCut_fusion.2.2.2.2.2.2.1.inter_eq, inter_empty]) with hW | hW
    · exact Or.inr fun i => retained (isCut_symm isCut_fusion) isPiece_outer hW i
        ((mem_seams_iff ha).2 ⟨i, Or.inr rfl⟩)
    · exact Or.inl fun i => retained isCut_fusion isPiece_inner hW i
        ((mem_seams_iff ha).2 ⟨i, Or.inl rfl⟩)
  · exact not_isFusionMove ha hb hsurj h₀ h₁ i₀ i₁ h

/-- Two different vertices of the four-holed sphere are not adjacent. -/
theorem exists_not_adj :
    ∃ a b : StandardMarkingClass eSurface, a ≠ b ∧ ¬ (planarMoveGraph eSurface).Adj a b := by
  let X := marking isPrechart_refl
  let Y := marking isPrechart_halfTwist
  have h1 : ∀ j, Homeomorph.refl ℂ (corner j) = halfTwistHomeo (corner (Equiv.swap 0 2 j)) :=
    fun j => by
      rw [coe_halfTwistHomeo, PantsParity.halfTwist_corner, Equiv.swap_apply_self]
      rfl
  have h2 : ∀ j, halfTwistHomeo (corner j) = Homeomorph.refl ℂ (corner (Equiv.swap 0 2 j)) :=
    fun j => by rw [coe_halfTwistHomeo, PantsParity.halfTwist_corner]; rfl
  have hne : X.toClass ≠ Y.toClass := fun e => by
    obtain ⟨k, hk, i⟩ := PantsMoves.exists_isImage_of_toClass_eq e
    exact false_of_inner_or_outer hk (singleton_eq_singleton_iff.1 (i.2.1.trans image_singleton)).symm
      isPrechart_refl isPrechart_halfTwist h1 (fun j => ⟨_, (h2 j).trans rfl⟩)
      (Or.inl fun m => i.2.2 ▸ mem_image_of_mem _ ((mem_seams_iff _).2 ⟨m, Or.inl rfl⟩))
  refine ⟨⟨_, X, rfl, isStandard_marking _⟩, ⟨_, Y, rfl, isStandard_marking _⟩,
    fun e => hne (congrArg Subtype.val e), fun h => ?_⟩
  simp only [planarMoveGraph] at h
  obtain ⟨-, ⟨M, M', hM, hM', hm⟩ | ⟨M, M', hM, hM', hm⟩⟩ := h
  · exact not_move _ _ h1 (fun j => ⟨_, (h2 j).trans rfl⟩) (fun j => ⟨j, rfl⟩) hM hM' hm
  · exact not_move _ _ h2 (fun j => ⟨j, rfl⟩)
      (fun j => ⟨Equiv.swap 0 2 j, by rw [h2, Equiv.swap_apply_self]; rfl⟩) hM hM' hm

end BordismPresentation.NonAdjacent
