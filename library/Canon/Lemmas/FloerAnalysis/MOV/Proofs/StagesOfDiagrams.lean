/-
The diagrams of a manifold as stages, joined through stages with a given property.
-/
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MOV.Proofs.KnotDiagramSide
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknot
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesConnected
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Balls
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramSide

/-!
# Diagrams of a manifold as stages

A diagram of a manifold on its Heegaard surface is a stage at the interior of its lower
handlebody.  It is a diagram of a small unknot, is placed for the unknot after an isotopy of the
manifold, and two small unknots differ by one.  So any two such stages with an invariant
property are joined through stages with it: Proposition 7.2 of Ozsváth and Szabó with the places
of the diagrams remembered.

## Main definitions

* `FloerAnalysis.MOV.Stage.ofDiagram`: the stage of a diagram of the manifold.

## Main results

* `FloerAnalysis.MOV.isPlaced_of_isComplexHeegaardDiagram`: a diagram is placed at the interior
  of its lower handlebody.
* `FloerAnalysis.MOV.exists_isotopic_smallUnknot`: two small unknots differ by an isotopy;
  `FloerAnalysis.MOV.exists_family_smallUnknot`: one supported in a connected open set.
* `FloerAnalysis.MOV.Stage.IsInvariant.areJoinedBy_ofDiagram`,
  `FloerAnalysis.MOV.Stage.IsInvariant.areJoined_ofDiagram`: the stages of two diagrams are
  joined.
-/

noncomputable section

open Set Function Metric Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3} {D D' : PointedDiagram}
  {H₁ H₂ H₁' H₂' : Set M.carrier} {ι : D.Surface → M.carrier} {ι' : D'.Surface → M.carrier}

/-- A diffeomorphism smoothly isotopic to the identity preserves the orientation. -/
theorem isOrientationPreserving_of_isotopic {Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (h : _root_.Manifold.IsSmoothlyIsotopicRefl Φ) :
    IsOrientationPreserving M.orientation M.orientation Φ := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h.exists_family
  rw [show (Φ : M.carrier → M.carrier) = Ψ 1 from funext fun x => (h1 x).symm]
  exact isOrientationPreserving_of_family hΨ h0

/-- Two small unknots in a connected open set differ by the end of a family from the identity
supported in the set, which carries the centre of the one ball to that of the other. -/
theorem exists_family_smallUnknot {U : Set M.carrier} (hU : IsOpen U) (hUc : IsPreconnected U)
    {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M.carrier} (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hinj : Injective ψ)
    (ho : (_root_.Manifold.Orientation.euclidean 3).Preserves
      (_root_.Manifold.Orientation.ofOther M.orientation) ψ)
    (hψ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ') (hinj' : Injective ψ')
    (ho' : (_root_.Manifold.Orientation.euclidean 3).Preserves
      (_root_.Manifold.Orientation.ofOther M.orientation) ψ')
    (hψU : range ψ ⊆ U) (hψU' : range ψ' ⊆ U) :
    ∃ G : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => G p.1 p.2) ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ U, G t x = x) ∧ G 1 (ψ 0) = ψ' 0 ∧
      G 1 ∘ (smallUnknot ψ hψ hinj).toCircle 0 = (smallUnknot ψ' hψ' hinj').toCircle 0 := by
  have hat : ∀ {e : EuclideanSpace ℝ (Fin 3) → M.carrier},
      (_root_.Manifold.Orientation.euclidean 3).Preserves
        (_root_.Manifold.Orientation.ofOther M.orientation) e →
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace
        ((standardOrientation 3).orient 0)) M.orientation e 0 := fun {e} he => by
    have h := ((_root_.Manifold.Orientation.euclidean 3).preserves_toOther_iff
      (_root_.Manifold.Orientation.ofOther M.orientation) e).2 he 0
    rwa [_root_.Manifold.Orientation.toOther_euclidean] at h
  obtain ⟨f, ⟨Φ, hΦ, -, hΦ0, hΦ1, K, -, hKU, hΦK⟩, hf⟩ :=
    HandleCalculus.exists_isIsotopicToIdIn_ball hU hUc hψ hinj hψU hψ' hinj' hψU' (hat ho)
      (hat ho') 1
  refine ⟨Φ, hΦ, hΦ0, fun t x hx => hΦK t x fun h => hx (hKU h),
    by rw [hΦ1]; exact hf _ (mem_closedBall_self zero_le_one), funext fun c => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = c := ⟨_, Circle.exp_arg c⟩
  rw [comp_apply, Knot.Link.toCircle_exp, Knot.Link.toCircle_exp, smallUnknot_apply,
    smallUnknot_apply, hΦ1]
  exact hf _ (mem_closedBall_zero_iff.2 (norm_unknotCurve_le t))

/-- Two small unknots of a connected manifold differ by a diffeomorphism smoothly isotopic to the
identity. -/
theorem exists_isotopic_smallUnknot [ConnectedSpace M.carrier]
    {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M.carrier} (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hinj : Injective ψ)
    (ho : (_root_.Manifold.Orientation.euclidean 3).Preserves
      (_root_.Manifold.Orientation.ofOther M.orientation) ψ)
    (hψ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ') (hinj' : Injective ψ')
    (ho' : (_root_.Manifold.Orientation.euclidean 3).Preserves
      (_root_.Manifold.Orientation.ofOther M.orientation) ψ') :
    ∃ g : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, _root_.Manifold.IsSmoothlyIsotopicRefl g ∧
      g ∘ (smallUnknot ψ hψ hinj).toCircle 0 = (smallUnknot ψ' hψ' hinj').toCircle 0 := by
  obtain ⟨G, hG, h0, -, -, h⟩ := exists_family_smallUnknot isOpen_univ isPreconnected_univ hψ hinj
    ho hψ' hinj' ho' (subset_univ _) (subset_univ _)
  exact ⟨G 1, .of_family hG h0 fun _ => rfl, h⟩

/-- A diagram of the manifold is placed at the interior of its lower handlebody. -/
theorem isPlaced_of_isComplexHeegaardDiagram
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι) :
    IsPlaced D ∅ (interior H₁) ι := by
  have h := hD.complexStructure
  obtain ⟨hcl, hfr⟩ := closure_interior_fst h.isHeegaardSplitting
  have hU : (interior H₁)ᶜ = H₂ := by
    rw [interior_fst_eq h.isHeegaardSplitting, compl_compl]
  refine ⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv, h.range_eq.trans hfr.symm,
    isPositiveFrame_of_isSurfaceComplexStructure h, fun i => ?_, fun i => ?_⟩
  · obtain ⟨F, hF, hFA, -, hFe⟩ :=
      hD.isPointed.lower_bounds (Fin.cast D.genus_add_k_sub_one.symm i)
    refine ⟨⟨F, hF.continuous⟩, ?_, fun ζ u hu => ?_⟩
    · rw [hcl, sdiff_empty]
      exact hFA
    · simpa using hFe ζ u hu
  · obtain ⟨F, hF, hFA, -, hFe⟩ :=
      hD.isPointed.upper_bounds (Fin.cast D.genus_add_k_sub_one.symm i)
    refine ⟨⟨F, hF.continuous⟩, ?_, fun ζ u hu => ?_⟩
    · rw [hU, sdiff_empty]
      exact hFA
    · simpa using hFe ζ u hu

/-- The stage of a diagram of the manifold on its Heegaard surface. -/
def Stage.ofDiagram (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι) : Stage M where
  diagram := D
  k_eq_one := hk
  side := interior H₁
  isOpen_side := isOpen_interior
  map := ι
  placed := isPlaced_of_isComplexHeegaardDiagram hD

/-- A stage carried by an isotopy to a diagram placed for a knot is joined, through stages with a
weaker property which follows isotopies, to one placed for the knot with the property. -/
theorem Stage.IsInvariant.exists_carried_atKnot {P Q : Stage M → Prop}
    {r : Stage M → Stage M → Prop} (hP : IsInvariant P)
    (hr : ∀ X Y, IsCarried X Y ∨ IsCircleStep X Y → r X Y)
    (hPQ : ∀ X, P X → Q X) (hQ : ∀ {X Y : Stage M}, IsCarried X Y → Q X → Q Y)
    {A : Stage M} (hQA : Q A) {K : Circle → M.carrier} {z : Set A.diagram.Surface}
    {F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier} (hF : _root_.Manifold.IsSmoothlyIsotopicRefl F)
    (hside : IsKnotSide K (F '' A.side))
    (h : IsKnotPlaced A.diagram z K (F '' A.side) (F ∘ A.map)) :
    ∃ B, P B ∧ B.IsAtKnot K (F '' A.side) ∧ AreJoinedBy r Q A B := by
  have hc : IsCarried A (h.stage (F.toHomeomorph.isOpenMap _ A.isOpen_side)) :=
    ⟨F, Diffeomorph.refl 𝓘(ℝ, ℂ) A.diagram.Surface ∞, hF,
      ⟨isOrientationPreservingOn_refl A.diagram, rfl, rfl, image_id _⟩, rfl, rfl⟩
  obtain ⟨B, hB, hBK, hs⟩ := hP.partners.exists_atKnot hside.isSide
    (A := h.stage (F.toHomeomorph.isOpenMap _ A.isOpen_side)) ⟨rfl, z, h⟩
  exact ⟨B, hB, hBK, (AreJoinedBy.of_step (hr _ _ (.inl hc)) hQA (hQ hc hQA)).trans
    (.of_step (hr _ _ (.inr hs)) (hQ hc hQA) (hPQ _ hB))⟩

/-- **The stages of two diagrams of a connected manifold with a property weaker than an invariant
one, which follows isotopies, are joined through stages with it**, by moves of which those that
are neither isotopies nor moves of circles join stages with the invariant one. -/
theorem Stage.IsInvariant.areJoinedBy_ofDiagram [ConnectedSpace M.carrier]
    {P Q : Stage M → Prop} {r : Stage M → Stage M → Prop} (hP : IsInvariant P)
    (hr : ∀ X Y, IsCarried X Y ∨ IsCircleStep X Y → r X Y) (hrsymm : ∀ X Y, r X Y → r Y X)
    (hrP : ∀ X Y, IsStep X Y → P X → P Y → r X Y) (hPQ : ∀ X, P X → Q X)
    (hQ : ∀ {X Y : Stage M}, IsCarried X Y → Q X → Q Y) (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hk' : D'.k = 1)
    (hD' : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D'.genus D'.k H₁' H₂' (fun i => ι' ∘ D'.lower (Fin.cast D'.genus_add_k_sub_one i))
      (fun i => ι' ∘ D'.upper (Fin.cast D'.genus_add_k_sub_one i)) (ι' ∘ D'.w) ι')
    (hQA : Q (ofDiagram hk hD)) (hQB : Q (ofDiagram hk' hD')) :
    AreJoinedBy r Q (ofDiagram hk hD) (ofDiagram hk' hD') := by
  obtain ⟨ψ, hψ, hinj, z, ho, hK⟩ := exists_isKnotDiagram_smallUnknot hk hD
  obtain ⟨ψ', hψ', hinj', z', ho', hK'⟩ := exists_isKnotDiagram_smallUnknot hk' hD'
  obtain ⟨Φ, hΦ, hU, hpl⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.MOV.exists_isotopic_isKnotSide_isKnotPlaced hk hD hK
  obtain ⟨Φ', hΦ', hU', hpl'⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.MOV.exists_isotopic_isKnotSide_isKnotPlaced hk' hD' hK'
  obtain ⟨g, hg, hgK⟩ := exists_isotopic_smallUnknot hψ' hinj' ho' hψ hinj ho
  have hgo := isOrientationPreserving_of_isotopic hg
  have hside' := hU'.map g hgo
  have hplaced' := hpl'.map g hgo
  rw [hgK] at hside' hplaced'
  rw [image_image] at hside' hplaced'
  obtain ⟨A, hA, hAK, hjA⟩ := hP.exists_carried_atKnot (A := ofDiagram hk hD)
    hr hPQ hQ hQA hΦ hU hpl
  obtain ⟨B, hB, hBK, hjB⟩ := hP.exists_carried_atKnot (A := ofDiagram hk' hD')
    hr hPQ hQ hQB
    (hΦ'.trans hg) hside' hplaced'
  refine hjA.trans (AreJoinedBy.trans ?_ (hjB.symm hrsymm))
  obtain ⟨hA', hc⟩ :=
    (hP.areJoined ((smallUnknot ψ hψ hinj).isSmoothEmbedding_toCircle 0) hU hside' hAK hBK hA
      hB).areJoined
  suffices key : ∀ X, Relation.ReflTransGen (fun X Y => IsStep X Y ∧ P Y) A X →
      P X ∧ AreJoinedBy r Q A X from (key B hc).2
  intro X hX
  induction hX with
  | refl => exact ⟨hA', .refl (hPQ _ hA')⟩
  | tail _ hs ih => exact ⟨hs.2, ih.2.trans
      (.of_step (hrP _ _ hs.1 ih.1 hs.2) (hPQ _ ih.1) (hPQ _ hs.2))⟩

/-- Forgetting which moves join which stages. -/
theorem Stage.IsInvariant.areJoined_ofDiagram [ConnectedSpace M.carrier] {P Q : Stage M → Prop}
    (hP : IsInvariant P) (hPQ : ∀ X, P X → Q X)
    (hQ : ∀ {X Y : Stage M}, IsCarried X Y → Q X → Q Y) (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hk' : D'.k = 1)
    (hD' : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D'.genus D'.k H₁' H₂' (fun i => ι' ∘ D'.lower (Fin.cast D'.genus_add_k_sub_one i))
      (fun i => ι' ∘ D'.upper (Fin.cast D'.genus_add_k_sub_one i)) (ι' ∘ D'.w) ι')
    (hQA : Q (ofDiagram hk hD)) (hQB : Q (ofDiagram hk' hD')) :
    AreJoined Q (ofDiagram hk hD) (ofDiagram hk' hD') :=
  hP.areJoinedBy_ofDiagram (fun _ _ h => .inl (h.imp_right .inl)) (fun _ _ => IsStep.symm)
    (fun _ _ h _ _ => h) hPQ hQ hk hD hk' hD' hQA hQB

end FloerAnalysis.MOV

end
