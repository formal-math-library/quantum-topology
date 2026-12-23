/-
The stages of two diagrams with a common basepoint joined by moves which keep it.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStagesMoved
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MOV.Proofs.KnotDiagramSide
import Canon.Lemmas.Knot.CarrierRange

/-!
# Based connectedness of stages

Two diagrams of a connected manifold with their basepoints at one point `w` are carried, by
isotopies fixing `w`, and one move of circles to stages with an invariant property which are
joined through stages with the property by moves fixing `w`.  The knots of the two diagrams are
small unknots through `w` in one chart about `w`, so every isotopy in the construction moves `w`
inside the chart, where translations bring it back.

This is the connectedness of based diagrams in Juhász, Thurston and Zemke, *Naturality and mapping
class groups in Heegaard Floer homology*, with the places of the diagrams remembered.

## Main results

* `FloerAnalysis.MOV.Stage.IsInvariant.exists_joinedAtPoint`: the chain.
-/

noncomputable section

open Set Function Metric Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3} {D D' : PointedDiagram}
  {H₁ H₂ H₁' H₂' : Set M.carrier} {ι : D.Surface → M.carrier} {ι' : D'.Surface → M.carrier}
  {w : M.carrier}

/-- The end of a family supported in a bounded part of a chart about `w`, which fixes `w`, is the
end of a family fixing `w`. -/
private theorem exists_family_fixing_of_supported {χ : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ) (hinj : Injective χ)
    {Ψ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M.carrier => Ψ p.1 p.2)
    (h0 : ∀ x, Ψ 0 x = x) (hsupp : ∀ t, ∀ x ∉ χ '' ball 0 1, Ψ t x = x)
    (h1 : Ψ 1 (χ 0) = χ 0) :
    ∃ Ψ' : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => Ψ' p.1 p.2) ∧
      (∀ x, Ψ' 0 x = x) ∧ (∀ t, Ψ' t '' {χ 0} = {χ 0}) ∧ ⇑(Ψ' 1) = Ψ 1 := by
  obtain ⟨T, hT, hT0, hTR⟩ := _root_.Manifold.exists_chartTranslations hχ hinj 1
  have htrack : ∀ t, Ψ t (χ 0) ∈ χ '' closedBall 0 1 := fun t => by
    by_contra hn
    have hn' : Ψ t (χ 0) ∉ χ '' ball 0 1 := fun h => hn (image_mono ball_subset_closedBall h)
    have h := (Ψ t).injective (hsupp t _ hn')
    exact hn' (h.symm ▸ mem_image_of_mem χ (mem_ball_self one_pos))
  obtain ⟨Ψ', hΨ', h0', hfix, hend⟩ :=
    _root_.Manifold.exists_family_fixing hχ hinj hT hTR hΨ h0 htrack
  refine ⟨Ψ', hΨ', h0', fun t => by rw [image_singleton, hfix], funext fun x => ?_⟩
  have h := hend x
  rwa [h1, leftInverse_invFun hinj, neg_zero, hT0, hT0] at h

/-- **Based diagrams of a manifold are joined by moves fixing the basepoint.** The stages of two
diagrams with basepoint at `w` are carried keeping `w` and by one move of circles to stages with
the invariant property, and these are joined through stages at `w` with the property by moves
keeping `w`. -/
theorem Stage.IsInvariant.exists_joinedAtPoint [ConnectedSpace M.carrier]
    {P : Stage M → Prop} (hP : IsInvariant P) (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hk' : D'.k = 1)
    (hD' : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D'.genus D'.k H₁' H₂' (fun i => ι' ∘ D'.lower (Fin.cast D'.genus_add_k_sub_one i))
      (fun i => ι' ∘ D'.upper (Fin.cast D'.genus_add_k_sub_one i)) (ι' ∘ D'.w) ι')
    (hw : ∀ i, ι (D.w i) = w) (hw' : ∀ i, ι' (D'.w i) = w) :
    ∃ A B A' B' : Stage M, IsCarriedKeeping {w} (ofDiagram hk hD) A ∧ IsCircleStep A B ∧ P B ∧
      IsCarriedKeeping {w} (ofDiagram hk' hD') A' ∧ IsCircleStep A' B' ∧ P B' ∧
      AreJoinedBy (IsStepKeeping {w}) (fun X => P X ∧ X.IsAtPoint w) B B' := by
  have hi : ∀ {k : ℕ}, k = 1 → Nonempty (Fin k) := fun h => ⟨⟨0, h ▸ one_pos⟩⟩
  obtain ⟨i₀⟩ := hi hk
  obtain ⟨i₀'⟩ := hi hk'
  -- the chart about the point, and the two small unknots in it
  obtain ⟨χ, hχ, hχinj, -, -, -, hχ0, -⟩ :=
    exists_isKnotDiagram_smallUnknot_within hk hD fun _ => Filter.univ_mem
  obtain rfl : χ 0 = w := (hχ0 i₀).trans (hw i₀)
  set U := χ '' ball 0 1
  have hU : IsOpen U := hχ.isOpenMap _ isOpen_ball
  have hUc : IsPreconnected U :=
    (convex_ball _ _).isPreconnected.image _ hχ.contMDiff.continuous.continuousOn
  have hN : U ∈ 𝓝 (χ 0) := hU.mem_nhds (mem_image_of_mem χ (mem_ball_self one_pos))
  obtain ⟨ψ, hψ, hinj, z, ho, hψU, hψ0, hK⟩ :=
    exists_isKnotDiagram_smallUnknot_within hk hD (N := U) fun i => by rw [hw i]; exact hN
  obtain ⟨ψ', hψ', hinj', z', ho', hψU', hψ0', hK'⟩ :=
    exists_isKnotDiagram_smallUnknot_within hk' hD' (N := U) fun i => by rw [hw' i]; exact hN
  set K := smallUnknot ψ hψ hinj
  set K' := smallUnknot ψ' hψ' hinj'
  have hrange : ∀ {f : EuclideanSpace ℝ (Fin 3) → M.carrier} (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
      (hfi : Injective f), (smallUnknot f hf hfi).carrier ⊆ range f := fun {f} hf hfi => by
    rw [Knot.Link.carrier_eq_range]
    rintro - ⟨t, rfl⟩
    exact ⟨_, (smallUnknot_apply (hψ := hf) (hinj := hfi) 0 t).symm⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨU, hΨw, hside, hpl⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.MOV.exists_family_isKnotSide_isKnotPlaced hk hD hK hU
    fun x hx => hψU (hrange hψ hinj (hK.carrier_inter.ge hx).1)
  obtain ⟨Ψ', hΨ', hΨ0', hΨU', hΨw', hside', hpl'⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.MOV.exists_family_isKnotSide_isKnotPlaced hk' hD' hK'
      hU
      fun x hx => hψU' (hrange hψ' hinj' (hK'.carrier_inter.ge hx).1)
  obtain ⟨G, hG, hG0, hGU, hG1, hGK⟩ :=
    exists_family_smallUnknot hU hUc hψ' hinj' ho' hψ hinj ho hψU' hψU
  -- the family for the second diagram
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × M.carrier => ((Ψ' p.1).trans (G p.1)) p.2 :=
    hG.comp (contMDiff_fst.prodMk hΨ')
  have hΘ1 : ((Ψ' 1).trans (G 1)) (χ 0) = χ 0 := by
    show G 1 (Ψ' 1 (χ 0)) = χ 0
    rw [← hw' i₀', hΨw' i₀', ← hψ0' i₀', hG1, hψ0 i₀, hw i₀, hψ0' i₀', hw' i₀']
  obtain ⟨Φ, hΦ, hΦ0, hΦw, hΦ1⟩ := exists_family_fixing_of_supported hχ hχinj hΨ hΨ0 hΨU
    (by rw [← hw i₀, hΨw i₀])
  obtain ⟨Φ', hΦ', hΦ0', hΦw', hΦ1'⟩ := exists_family_fixing_of_supported
    (Ψ := fun t => (Ψ' t).trans (G t)) hχ hχinj hΘ
    (fun x => (congrArg (G 0) (hΨ0' x)).trans (hG0 x))
    (fun t x hx => (congrArg (G t) (hΨU' t x hx)).trans (hGU t x hx)) hΘ1
  have hgo := isOrientationPreserving_of_family hG hG0
  have hside'' := hside'.map (G 1) hgo
  have hpl'' := hpl'.map (G 1) hgo
  rw [hGK, image_image] at hside'' hpl''
  have hopen : ∀ (F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) {S : Set M.carrier}, IsOpen S →
      IsOpen (F '' S) := fun F {S} hS => F.toHomeomorph.isOpenMap _ hS
  have hA : IsCarriedKeeping {χ 0} (ofDiagram hk hD) (hpl.stage hside.isOpen) :=
    ⟨Φ, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞, hΦ, hΦ0, hΦw,
      ⟨isOrientationPreservingOn_refl D, rfl, rfl, image_id _⟩, by rw [hΦ1]; rfl, by rw [hΦ1]; rfl⟩
  have hA' : IsCarriedKeeping {χ 0} (ofDiagram hk' hD') (hpl''.stage hside''.isOpen) :=
    ⟨Φ', Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞, hΦ', hΦ0', hΦw',
      ⟨isOrientationPreservingOn_refl D', rfl, rfl, image_id _⟩, by rw [hΦ1']; rfl,
      by rw [hΦ1']; rfl⟩
  obtain ⟨B, hB, hBK, hAB⟩ := hP.partners.exists_atKnot hside.isSide
    (A := hpl.stage hside.isOpen) ⟨rfl, _, hpl⟩
  obtain ⟨B', hB', hBK', hAB'⟩ := hP.partners.exists_atKnot hside''.isSide
    (A := hpl''.stage hside''.isOpen) ⟨rfl, _, hpl''⟩
  have hat : ∀ {E : PointedDiagram} {e : E.Surface → M.carrier}, E.k = 1 →
      (∀ i, e (E.w i) = χ 0) → e '' range E.w = {χ 0} := fun {E e} hE he => by
    obtain ⟨i⟩ := hi hE
    exact subset_antisymm (by rintro - ⟨-, ⟨j, rfl⟩, rfl⟩; exact he j)
      (singleton_subset_iff.2 ⟨_, mem_range_self i, he i⟩)
  have hBw : B.IsAtPoint (χ 0) := hAB.isAtPoint_iff.2 (hA.isAtPoint (hat hk hw))
  have hBw' : B'.IsAtPoint (χ 0) := hAB'.isAtPoint_iff.2 (hA'.isAtPoint (hat hk' hw'))
  refine ⟨_, B, _, B', hA, hAB, hB, hA', hAB', hB', ?_⟩
  refine (hP.areJoined (K.isSmoothEmbedding_toCircle 0) hside hside'' hBK hBK' hB hB').keepingPoint
    (fun h => hP.carried h) hχ hχinj (R := 1) ?_ ?_ hBw hBw'
  · rw [Knot.Link.range_toCircle, ← K.carrier_eq_range]
    exact (hrange hψ hinj).trans (hψU.trans (image_mono ball_subset_closedBall))
  · refine ⟨Circle.exp 0, ?_⟩
    rw [Knot.Link.toCircle_exp, smallUnknot_apply, show unknotCurve 0 = 0 from ?_, hψ0 i₀, hw i₀]
    ext i
    fin_cases i <;> simp [unknotCurve]

end FloerAnalysis.MOV

end
