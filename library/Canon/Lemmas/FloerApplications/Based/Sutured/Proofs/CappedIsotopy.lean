/-
Isotopic balanced diagrams have linked partners, from the moves of based diagrams on one capped
surface.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DiagramPushforward
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Isotopy.OneBasepoint
import Canon.Lemmas.FloerApplications.Based.Isotopy.Reduction
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedPartners
import Canon.Lemmas.FloerAnalysis.ISO.FourMoves
import Canon.Lemmas.Sutured.Isotopy.Proofs.CappedIsotopy
import Canon.Lemmas.Sutured.Moves.MoveAlgebra

/-!
# Isotopies of balanced diagrams on a capped surface

An isotopy of admissible balanced diagrams becomes, on one capped surface, an isotopy of based
diagrams off the basepoint.  So if diffeomorphisms, small translates and small fingers of based
diagrams keep the hat groups, and systems pass between a diagram and its capping, isotopic
diagrams have linked partners in both directions.

## Main results

* `FarFloer.Based.exists_capped_isotopic`: the move on the capped surface.
* `FarFloer.Based.hasLinkedPartners_of_isIsotopy`: isotopic diagrams have linked partners.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **An isotopy of admissible diagrams on one capped surface.**  A relation that holds for
diffeomorphisms, small translates and small fingers of based diagrams holds between cappings of
the two diagrams around any compact sets. -/
theorem exists_capped_isotopic {R : BasedDiagram → BasedDiagram → Prop}
    (hR : Isotopy.IsMoveRelation R) (htr : Isotopy.IsTranslateInvariant R)
    (hfi : Isotopy.IsFingerInvariant R) {D D' : BalancedDiagram γ} [Nonempty D.Surface]
    [Nonempty D'.Surface] (h : BalancedDiagram.IsIsotopy D D') (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) {K : Set D.Surface} (hK : IsCompact K) {K₁ : Set D'.Surface}
    (hK₁ : IsCompact K₁) (hs : 0 < D.size) (hs' : 0 < D'.size) :
    ∃ (C : D.Capping K) (C' : D'.Capping K₁),
      R (cappedDiagram C hs) (cappedDiagram C' hs') := by
  obtain ⟨-, C, C', f, -, -, hf, hbase, -, hl, hu⟩ := h.exists_capping hK hK₁
  refine ⟨C, C', ?_⟩
  have hsz : D.size = D'.size := h.1.symm
  set B := cappedDiagram C hs
  set B' := cappedDiagram C' hs'
  have hw : range B'.w = {C'.base} := by simp [B', cappedDiagram]
  -- the circles of the first diagram carried to the second surface
  set a₁ : Fin D'.size → Circle → C'.Closed := fun i => f ∘ C.lower (Fin.cast hsz.symm i)
  set c₁ : Fin D'.size → Circle → C'.Closed := fun i => f ∘ C.upper (Fin.cast hsz.symm i)
  have Hl : IsSmoothCircleIsotopy (range B'.w) B'.lower a₁ := by
    rw [hw]
    exact Isotopy.isSmoothCircleIsotopy_symm_cast hl hsz
  have Hu : IsSmoothCircleIsotopy (range B'.w) B'.upper c₁ := by
    rw [hw]
    exact Isotopy.isSmoothCircleIsotopy_symm_cast hu hsz
  have hdis : ∀ {c : Fin D.size → Circle → C.Closed},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (f ∘ c (Fin.cast hsz.symm i)))
        (range (f ∘ c (Fin.cast hsz.symm j))) := fun {c} hc i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective f.injective (hc fun he => hij (Fin.cast_injective _ he))
  have hfa : Isotopy.IsDiagramFamily B' a₁ := (Isotopy.isDiagramFamily_lower B').move
    (finite_range B'.w).isClosed subset_rfl Hl
    (fun i => (C.lower_isSmoothEmbedding _).diffeomorph_comp f) (hdis C.lower_disjoint)
  have hfc : Isotopy.IsDiagramFamily B' c₁ := (Isotopy.isDiagramFamily_upper B').move
    (finite_range B'.w).isClosed subset_rfl Hu
    (fun i => (C.upper_isSmoothEmbedding _).diffeomorph_comp f) (hdis C.upper_disjoint)
  have hx : CurveFamily.Crosses a₁ c₁ := fun i j =>
    MOV.crosses_comp f (fun i => (C.lower_isSmoothEmbedding i).contMDiff)
      (fun j => (C.upper_isSmoothEmbedding j).contMDiff) C.transverse _ _
  have hrl : range (fun i => range (f ∘ C.lower i)) = range (range ∘ a₁) :=
    ((finCongr hsz.symm).surjective.range_comp fun i => range (f ∘ C.lower i)).symm
  have hru : range (fun i => range (f ∘ C.upper i)) = range (range ∘ c₁) :=
    ((finCongr hsz.symm).surjective.range_comp fun i => range (f ∘ C.upper i)).symm
  have hB : B.IsAdmissible := isAdmissible_cappedDiagram C hs hD
  have hB' : B'.IsAdmissible := isAdmissible_cappedDiagram C' hs' hD'
  -- the carried diagram is admissible
  have hB₁ : (Isotopy.withCircles hfa hfc hx).IsAdmissible := by
    have hset : ∀ {c : Fin D.size → Circle → C.Closed},
        Manifold3.circleSet (fun i => f ∘ c (Fin.cast hsz.symm i)) =
          Manifold3.circleSet fun i => f ∘ c i := fun {c} =>
      (finCongr hsz.symm).surjective.iUnion_comp fun i => range (f ∘ c i)
    have hp := B.isAdmissible_pushforward f hf hB
    intro φ hφ
    refine fun hpos y hy => hp φ ?_ (fun z hz => hpos z ?_) y ?_
    · simp only [B, BasedDiagram.pushforward, Isotopy.withCircles, a₁, c₁] at hφ ⊢
      rw [hset, hset, hw] at hφ
      simpa [Matrix.range_cons, Matrix.range_empty, ← hbase, range_comp] using hφ
    · simp only [B, BasedDiagram.pushforward, Isotopy.withCircles, a₁, c₁, hset] at hz ⊢
      exact hz
    · simp only [B, BasedDiagram.pushforward, Isotopy.withCircles, a₁, c₁, hset] at hy ⊢
      exact hy
  refine hR.trans (hR.diffeomorphism (P := B) (Q := Isotopy.withCircles hfa hfc hx) f hB hB₁
    ⟨hf, hrl, hru, ?_⟩) (hR.symm (hR.of_isotopic htr hfi hB' hfa hfc hx hB₁ Hl Hu))
  show f '' range ![C.base] = range ![C'.base]
  simp [Matrix.range_cons, Matrix.range_empty, hbase]

/-- **Isotopic diagrams have linked partners** in both directions, from the three moves of based
diagrams and the transfer of systems to cappings. -/
theorem hasLinkedPartners_of_isIsotopy (htrans : HasSystemTransfer γ)
    (hR : Isotopy.IsMoveRelation HasSameHatGroups)
    (htr : Isotopy.IsTranslateInvariant (Isotopy.OneBasepoint HasSameHatGroups))
    (hfi : Isotopy.IsFingerInvariant (Isotopy.OneBasepoint HasSameHatGroups))
    {D D' : BalancedDiagram γ}
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (h : BalancedDiagram.IsIsotopy D D') :
    Sutured.HasLinkedPartners D D' ∧ Sutured.HasLinkedPartners D' D := by
  suffices key : ∀ {D D' : BalancedDiagram γ}, D.IsAdmissible → D'.IsAdmissible →
      BalancedDiagram.IsIsotopy D D' → Sutured.HasLinkedPartners D D' from
    ⟨key hD hD' h, key hD' hD h.symm⟩
  clear hD hD' h D D'
  intro D D' hD hD' h
  refine hasLinkedPartners_of_capped htrans hD hD' h.1
    (fun ⟨x⟩ => ⟨(h.2.1.subset (mem_range_self x)).choose⟩) ?_
  intro _ _ K hK K₁ hK' hs hs'
  obtain ⟨C, C', hsame⟩ := exists_capped_isotopic hR.oneBasepoint htr hfi h hD hD' hK hK' hs hs'
  exact ⟨C, C', (hsame.2 rfl).1⟩

end FarFloer.Based

end
