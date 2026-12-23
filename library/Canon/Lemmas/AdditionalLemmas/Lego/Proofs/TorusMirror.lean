/-
The type and the mirror of the torus with one hole.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Orientation
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.InsideWalks
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Transfer
import Canon.Lemmas.StatementNotions.OpenModuli.LoopsComponents

/-!
# The mirror of the torus with one hole

Conjugation of the first coordinate is an orientation-reversing homeomorphism of the torus with one
hole which fixes the marked point.  So all surfaces of type `(1, 1)` have a simply connected complex
of moves if this one has.

## Main results

* `AdditionalLemmas.Lego.isOfType_body`: the type.
* `AdditionalLemmas.Lego.isSimplyConnectedType_one_one`: the complexes of moves.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Metric Surface Surface.Planar SimpleGraph BordismPresentation BordismPresentation.Markings
  BordismPresentation.OneHoledTorus

noncomputable section

namespace AdditionalLemmas.Lego

/-- The torus with one hole is of type `(1, 1)`. -/
theorem isOfType_body : IsOfType Body 1 1 0 := by
  have hu : chart '' Planar.holedDisc 2 Planar.pantsHoles = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hb : x ∈ (𝓡∂ 2).boundary Body
    · exact image_mono outer_subset (image_chart_outer.symm ▸ hb)
    by_cases hc : x ∈ curve
    · exact image_mono (hole_subset (Or.inl rfl)) ((chart_hole (Or.inl rfl)).2.symm ▸ hc)
    · refine image_mono openHoledDisc_subset (image_chart_open.symm ▸ ?_)
      rw [sUnion_singleton]
      exact fun h => h.elim hb hc
  have : ConnectedSpace Body := by
    have := PantsModel.isOfType_pantsSurface.connectedSpace
    have h := (isConnected_iff_connectedSpace.2 this).image chart
      (PantsModel.carrier_eq ▸ continuousOn_chart)
    rw [PantsModel.carrier_eq, hu] at h
    exact connectedSpace_iff_univ.2 h
  obtain ⟨g, n, -, h⟩ := StatementNotions.OpenModuli.exists_isOfType orientation
    ⟨_, eSurface.markedPoints_subset (mem_singleton _)⟩
  -- one marked point
  obtain ⟨γ, -, hi, -, hd, -, hm⟩ := exists_marked_circles eSurface h
  have hn : n = 1 := by
    have h1 : (range fun i => γ i 1).ncard = n := by
      rw [← image_univ, ncard_image_of_injective _ fun i j e => by_contra fun hij =>
        disjoint_left.1 (hd hij) (mem_range_self 1) ⟨1, e.symm⟩, ncard_univ, Nat.card_fin]
    rw [← h1, ← hm]
    exact ncard_singleton _
  -- one curve
  have hint := isConnected_interior eSurface h
  obtain ⟨g', b, hU, hb⟩ := exists_isOfType (isAdapted_interior hint marking)
  have hin : inner marking ((𝓡∂ 2).interior Body) = {curve} :=
    Subset.antisymm (fun c hc => hc.1) fun c hc =>
      ⟨hc, curve_subset_interior marking (show c ∈ marking.curves from hc)⟩
  rw [hin, ncard_singleton] at hb
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType hU (h.interior (𝓡∂ 2) eSurface.finrank_eq_two)
  subst hn
  obtain rfl : g' = 1 := by omega
  exact h

/-- Conjugation of the first coordinate. -/
def mirror : Body ≃ₜ Body :=
  Homeomorph.subtype ((Homeomorph.prodCongr Complex.conjCLE.toHomeomorph (.refl ℂ))) fun x => by
    simp [mem_bodySet, torusEqn, level]

/-- The mirror fixes the marked point. -/
theorem mirror_markedPoints : mirror '' eSurface.markedPoints = eSurface.markedPoints := by
  show mirror '' {chart outerPoint} = {chart outerPoint}
  rw [image_singleton]
  congr 1
  refine Subtype.ext (Prod.ext ?_ rfl)
  show conj (chart outerPoint : ℂ × ℂ).1 = _
  rw [chart_fst (outer_subset (by simp [outerPoint]))]
  apply Complex.ext <;> simp [rawU, outerPoint]

/-- The mirror reverses orientation. -/
theorem preservesInside_mirror :
    PreservesInside eSurface.orientation (-eSurface.orientation) mirror := by
  have hc : IsPreconnected ((𝓡∂ 2).boundary Body)ᶜ := by
    rw [ModelWithCorners.compl_boundary]
    exact (isConnected_interior eSurface isOfType_body).isPreconnected
  refine (preservesInside_or_neg eSurface.finrank_eq_two eSurface.finrank_eq_two
    (-eSurface.orientation) eSurface.orientation mirror.continuous mirror.injective.injOn
    hc).resolve_right fun h => ?_
  -- the two angles near the point `(1, -1)`
  set W : Set ℂ := ball 0 1 ∩ {v | 0 < level (coords (anglesTorus v))}
  have hW : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const (continuous_level.comp
    (continuous_coords.comp contMDiff_anglesTorus.continuous)))
  have h0 : (0 : ℂ) ∈ W := ⟨mem_ball_self one_pos, eventually_level_anglesTorus.self_of_nhds⟩
  have ht : ∀ v ∈ W, toTorus (angles v) = anglesTorus v := fun v hv => toTorus_ofTorus hv.2.le
  have hcW : ContinuousOn angles W := isEmbedding_toTorus.isInducing.continuousOn_iff.2
    (contMDiff_anglesTorus.continuous.continuousOn.congr ht)
  have hiW : InjOn angles W := fun v hv w hw e => injOn_anglesTorus 0 hv.1 hw.1 (by
    rw [← ht v hv, ← ht w hw, e])
  have hW' : IsOpen (conj ⁻¹' W) := hW.preimage Complex.continuous_conj
  have h0' : (0 : ℂ) ∈ conj ⁻¹' W := by simpa using h0
  have hb : angles 0 ∉ (𝓡∂ 2).boundary Body := by
    rw [boundary_eq]
    exact fun e => (show 0 < level (coords (anglesTorus 0)) from h0.2).ne'
      (by rw [← ht 0 h0]; exact e)
  obtain ⟨f, u, N, hN, hu, hf, hfi, hfu, h₁, h₂⟩ := h _ hb
  have key := (preservesOrientationAt_comp_iff eSurface.finrank_eq_two hN hf hfi hu h₁ h₂ hW'
    (hcW.comp Complex.continuous_conj.continuousOn fun _ h => h)
    (hiW.comp star_injective.injOn fun _ h => h) h0' (by simp [hfu])).2
    (preservesOrientationAt_neg (by rw [map_zero]; exact preservesOrientationAt_angles))
  have hn : IsOrientationPreservingAt (fun w : ℂ => -w) 0 :=
    Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_id _).neg (by norm_num)
      (Filter.Eventually.of_forall fun _ => continuous_neg.continuousAt)
  refine not_preservesOrientationAt_neg ?_ key
  refine ((show PreservesOrientationAt orientation angles (-0) by
    rw [neg_zero]; exact preservesOrientationAt_angles).comp_right hn).congr ?_
  have hN' : IsOpen {v : ℂ | -v ∈ W ∧ conj v ∈ W} :=
    (hW.preimage continuous_neg).inter (hW.preimage Complex.continuous_conj)
  filter_upwards [hN'.mem_nhds (by simpa using h0)] with v hv
  refine injective_toTorus ?_
  show toTorus (angles (-v)) = toTorus (mirror (angles (conj v)))
  have e : ∀ x : Body, toTorus (mirror x) = ((toTorus x).1⁻¹, (toTorus x).2) := fun x =>
    Prod.ext (Circle.ext (Circle.coe_inv_eq_conj (toTorus x).1).symm) rfl
  rw [e, ht _ hv.1, ht _ hv.2]
  simp [anglesTorus]

/-- **Tori with one hole.**  If the complex of moves of one surface of type `(1, 1)` is simply
connected, then so are those of all others. -/
theorem isSimplyConnectedType_one_one
    (h : (Surface.legoGraph OneHoledTorus.eSurface).IsSimplyConnectedWith (relatorCells _)) :
    IsSimplyConnectedType 1 1 := fun _ hY =>
  isSimplyConnectedWith_of_mirror isOfType_body hY (by norm_num) preservesInside_mirror
    mirror_markedPoints h

end AdditionalLemmas.Lego
