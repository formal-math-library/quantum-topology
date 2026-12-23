/-
Handleslides of balanced diagrams give linked partners, from the moves of based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.OneBasepoint
import Canon.Lemmas.FloerApplications.Based.Isotopy.Slide
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedPartners
import Canon.Lemmas.Sutured.Handleslide.Proofs.CappedSlide

/-!
# Handleslides of balanced diagrams on a capped surface

A handleslide of admissible balanced diagrams becomes, on one capped surface, a slide of one family
of a based diagram off the basepoint with the other family unchanged.  So if based diagrams keep
their hat groups across diffeomorphisms, small translates, small fingers, some position of each
slide and the interchange of the families, and systems pass between a diagram and its capping,
diagrams related by a handleslide have linked partners in both directions.

## Main results

* `FarFloer.Based.exists_capped_slide`: the move on the capped surface.
* `FarFloer.Based.hasLinkedPartners_of_isHandleslide`: a slide gives linked partners.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A handleslide of admissible diagrams on one capped surface.**  A relation that is traced
through the moves of based diagrams, holds for some position of each slide and is kept by the
interchange of the families holds between cappings of the two diagrams around any compact sets. -/
theorem exists_capped_slide {R : BasedDiagram → BasedDiagram → Prop}
    (hR : Isotopy.IsMoveRelation R) (htr : Isotopy.IsTranslateInvariant R)
    (hfi : Isotopy.IsFingerInvariant R) (hsl : Isotopy.IsSlideInvariant R)
    (hdual : ∀ P Q : BasedDiagram, P.IsAdmissible → Q.IsAdmissible → R P.dual Q.dual → R P Q)
    {D D' : BalancedDiagram γ} [Nonempty D.Surface] [Nonempty D'.Surface]
    (h : BalancedDiagram.IsHandleslide D D') (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    {K : Set D.Surface} (hK : IsCompact K) {K₁ : Set D'.Surface} (hK₁ : IsCompact K₁)
    (hs : 0 < D.size) (hs' : 0 < D'.size) :
    ∃ (C : D.Capping K) (C' : D'.Capping K₁),
      R (cappedDiagram C hs) (cappedDiagram C' hs') := by
  obtain ⟨hsz, e, -, he, K₀, hK₀, hcirc, hslide⟩ := h.exists_capped
  obtain ⟨C, C'', hfa, hfc, hx, g, hB, hadm, hg⟩ :=
    exists_capped_pair e he h.2.1 hsz hD hK₀ hcirc hK hK₁ hs hs'
  refine ⟨C, cappingOfSubset C'' (subset_union_left.trans subset_union_right),
    hR.trans (hR.diffeomorphism (P := cappedDiagram C hs)
      (Q := Isotopy.withCircles hfa hfc hx) g hB hadm hg) ?_⟩
  set B' := cappedDiagram C'' hs'
  have hB' : B'.IsAdmissible := isAdmissible_cappedDiagram C'' hs' hD'
  have hw : range B'.w = {C''.base} := by simp [B', cappedDiagram]
  have hcast : ∀ {n m k : ℕ} (hn : m = n) {A : Set C''.Closed}
      {c₀ : Fin n → Circle → C''.Closed} {c' : Fin k → Circle → C''.Closed},
      IsSmoothHandleslide A c₀ c' → IsSmoothHandleslide A (fun i => c₀ (Fin.cast hn i)) c' := by
    rintro _ _ _ rfl _ _ _ hs
    exact hs
  rcases hslide _ subset_union_left C'' with ⟨hl, hu⟩ | ⟨hu, hl⟩
  · refine hR.of_lowerSlide (D := B') htr hfi hsl hdual hB' hfa hfc hx hadm
      (congrArg range (funext fun i => ?_)) ?_
    · simpa [B', cappedDiagram] using (hu (Fin.cast hsz i)).symm
    · rw [hw]
      exact hcast hsz hl
  · refine hR.of_upperSlide (D := B') htr hfi hsl hB' hfa hfc hx hadm
      (congrArg range (funext fun i => ?_)) ?_
    · simpa [B', cappedDiagram] using (hl (Fin.cast hsz i)).symm
    · rw [hw]
      exact hcast hsz hu

/-- **Diagrams related by a handleslide have linked partners** in both directions, from the moves
of based diagrams and the transfer of systems to cappings. -/
theorem hasLinkedPartners_of_isHandleslide (htrans : HasSystemTransfer γ)
    (hR : Isotopy.IsMoveRelation HasSameHatGroups)
    (htr : Isotopy.IsTranslateInvariant (Isotopy.OneBasepoint HasSameHatGroups))
    (hfi : Isotopy.IsFingerInvariant (Isotopy.OneBasepoint HasSameHatGroups))
    (hsl : Isotopy.IsSlideInvariant (Isotopy.OneBasepoint HasSameHatGroups))
    (hdual : ∀ P Q : BasedDiagram, P.IsAdmissible → Q.IsAdmissible →
      HasSameHatGroups P.dual Q.dual → HasSameHatGroups P Q)
    {D D' : BalancedDiagram γ} (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : BalancedDiagram.IsHandleslide D D') :
    Sutured.HasLinkedPartners D D' ∧ Sutured.HasLinkedPartners D' D := by
  obtain ⟨hsz, hrange, -⟩ := id h
  have hdual₁ : ∀ P Q : BasedDiagram, P.IsAdmissible → Q.IsAdmissible →
      Isotopy.OneBasepoint HasSameHatGroups P.dual Q.dual →
        Isotopy.OneBasepoint HasSameHatGroups P Q :=
    fun P Q hP hQ hd => ⟨hd.1, fun hk => hdual P Q hP hQ (hd.2 hk)⟩
  refine ⟨hasLinkedPartners_of_capped htrans hD hD' hsz
      (fun ⟨x⟩ => ⟨(hrange.subset (mem_range_self x)).choose⟩) ?_,
    hasLinkedPartners_of_capped htrans hD' hD hsz.symm
      (fun ⟨x⟩ => ⟨(hrange.superset (mem_range_self x)).choose⟩) ?_⟩
  · intro _ _ K hK K₁ hK₁ hs hs'
    obtain ⟨C, C', hsame⟩ :=
      exists_capped_slide hR.oneBasepoint htr hfi hsl hdual₁ h hD hD' hK hK₁ hs hs'
    exact ⟨C, C', (hsame.2 rfl).1⟩
  · intro _ _ K₁ hK₁ K hK hs' hs
    obtain ⟨C, C', hsame⟩ :=
      exists_capped_slide hR.oneBasepoint htr hfi hsl hdual₁ h hD hD' hK hK₁ hs hs'
    exact ⟨C', C, (hR.symm (hsame.2 rfl)).1⟩

end FarFloer.Based

end
