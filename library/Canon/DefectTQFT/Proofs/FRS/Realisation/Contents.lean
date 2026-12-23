/-
Contents of discs taken from another drawn network.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.DiscStep
import Canon.DefectTQFT.Proofs.FRS.Filling.Compare
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Same

/-!
# Contents of discs

When the content of one disc may be exchanged, so may those of all the discs which two drawn
networks have in common; two drawings of one division with the same discs have equal vectors.

## Main definitions

* `DefectTQFT.FRS.CanExchange Z P`: replacements keep vectors.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_sameContents`: all common discs at once, with the vector of
  the second network if replacements keep vectors.
* `DefectTQFT.FRS.IsDrawnAlong.haveEqualVectors`: drawings of one division with the same discs.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {P : Model D}

/-- Replacing the content of a small disc of a carried network drawn along a net keeps its
vector. -/
def CanExchange (P : Model D) : Prop :=
  ∀ {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}
    {G' V' E' : Set X.carrier} {disc' : X.carrier → Net.Disc X.carrier} {K' : Network X}
    {q : X.carrier} {c : ℝ} {H : Network X},
    IsReplacement P G V E disc K G' V' E' disc' K' q c H → Net.IsNet G' → K.IsInRegion D →
      K'.IsInRegion D →
      (∃ M, IsCarried D K M) → (∃ M, IsCarried D K' M) → HaveEqualVectors Z.map Z.unit D H K'

variable {Z}

/-- A carried or uncarried network has the vectors of itself. -/
theorem HaveEqualVectors.refl (Z : RTTheory k θ d) (N : Network X) :
    HaveEqualVectors Z.map Z.unit D N N :=
  ⟨Iff.rfl, fun _ _ h h' => h.fillingVector_eq Z h'⟩

/-- A network agreeing with a carried one everywhere is carried by the same filling. -/
theorem IsCarried.of_agreeOn_univ {N N' : Network X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} (h : IsCarried D N M)
    (e : Network.AgreeOn D.height N N' univ) : IsCarried D N' M := by
  obtain ⟨hw, f, hf, h1, h2⟩ := h
  have e1 : N.strandFigure D.height = N'.strandFigure D.height := by
    simpa only [mem_univ, and_true, ofPred_mem_eq] using e.1
  have e2 : N.couponFigure = N'.couponFigure := by
    have hq : ∀ (w : (RibbonGraphB.unitSquare → X.carrier × ℝ) × Arrow C),
        ∃ q, (w.1 q).1 ∈ (univ : Set X.carrier) :=
      fun _ => ⟨⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩, trivial⟩
    ext w
    have := Set.ext_iff.1 e.2 w
    exact ⟨fun hw => (this.1 ⟨hw, hq w⟩).1, fun hw => (this.2 ⟨hw, hq w⟩).1⟩
  exact ⟨hw, f, hf, h1.trans e1, h2.trans e2⟩

namespace IsDrawnAlong

variable {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

/-- **The contents of common discs may be taken from the other network.** -/
theorem exists_sameContents (hK : IsDrawnAlong P G V E disc K)
    (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M)
    (hK' : IsDrawnAlong P G' V' E' disc' K') (hK'r : K'.IsInRegion D)
    (hK'c : ∃ M, IsCarried D K' M) {S : Set X.carrier} (hS : S.Finite)
    (hside : ∀ q ∈ S, (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E'))
    (hdisc : ∀ q ∈ S, disc' q = disc q)
    (hnear : ∀ q ∈ S, ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hbulk : ∀ b, X.bulkPt b ∈ S →
      G ∩ (disc (X.bulkPt b)).carrier = G' ∩ (disc (X.bulkPt b)).carrier) :
    ∃ H, IsDrawnAlong P G' V' E' disc' H ∧ H.IsInRegion D ∧ (∃ M, IsCarried D H M) ∧
      (CanExchange Z P → Net.IsNet G' → HaveEqualVectors Z.map Z.unit D H K') ∧
      Network.AgreeOn D.height H K (P.reach (⋃ q ∈ S, (disc q).openPart)) ∧
      Network.AgreeOn D.height H K' (P.reach (⋃ q ∈ S, (disc q).openPart))ᶜ := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    have he : P.reach (⋃ q ∈ (∅ : Set X.carrier), (disc q).openPart) = ∅ := by
      simp [Model.reach]
    refine ⟨K', hK', hK'r, hK'c, fun _ _ => HaveEqualVectors.refl Z K', ?_, ⟨rfl, rfl⟩⟩
    rw [he]
    exact ⟨by simp, by simp⟩
  | @insert q S hqS hS ih =>
    obtain ⟨H₀, hH₀, hH₀r, hH₀c, hv₀, hin₀, hout₀⟩ := ih (fun p hp => hside p (Or.inr hp))
      (fun p hp => hdisc p (Or.inr hp)) (fun p hp => hnear p (Or.inr hp))
      fun b hb => hbulk b (Or.inr hb)
    obtain ⟨c, H, hR⟩ := exists_isReplacement hK hH₀ (hside q (Or.inl rfl))
      (hdisc q (Or.inl rfl)) (hnear q (Or.inl rfl)) fun b e => e ▸ hbulk b (Or.inl e)
    obtain ⟨M, hM⟩ := hKc
    obtain ⟨M₀, hM₀⟩ := hH₀c
    refine ⟨H, hR.isDrawnAlong, hR.isInRegion hKr hH₀r,
      hR.exists_isCarried hKr hH₀r hM hM₀,
      fun hex hG => (hex hR hG hKr hH₀r ⟨M, hM⟩ ⟨M₀, hM₀⟩).trans (hv₀ hex hG), ?_, ?_⟩
    · refine Network.AgreeOn.of_inter_of_sdiff (O := P.reach (disc q).openPart)
        (hR.agreeOn_reach.mono inter_subset_right) ?_
      refine ((hR.agreeOn_compl.mono fun x hx => hx.2).trans (hin₀.mono fun x hx => ?_))
      rcases hx.1 with ⟨y, hy, rfl⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
        rcases hp with rfl | hp
        · exact absurd (P.push_mem_reach_iff.2 hyp) hx.2
        · exact Or.inl ⟨y, mem_iUnion₂.2 ⟨p, hp, hyp⟩, rfl⟩
      · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 h3
        rcases hp with rfl | hp
        · exact absurd (Or.inr ⟨h1, h2, hyp⟩) hx.2
        · exact Or.inr ⟨h1, h2, mem_iUnion₂.2 ⟨p, hp, hyp⟩⟩
    · have h1 : P.reach (disc q).openPart ⊆ P.reach (⋃ p ∈ insert q S, (disc p).openPart) :=
        P.reach_mono (subset_biUnion_of_mem (u := fun p => (disc p).openPart) (mem_insert q S))
      have h2 : P.reach (⋃ p ∈ S, (disc p).openPart) ⊆
          P.reach (⋃ p ∈ insert q S, (disc p).openPart) :=
        P.reach_mono (biUnion_subset_biUnion_left (subset_insert q S))
      exact (hR.agreeOn_compl.mono (compl_subset_compl.2 h1)).trans
        (hout₀.mono (compl_subset_compl.2 h2))

/-- **Two drawings of one division with the same discs have equal vectors.** -/
theorem haveEqualVectors (hex : CanExchange Z P) (hG : Net.IsNet G)
    (hK : IsDrawnAlong P G V E disc K)
    (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M) (hK' : IsDrawnAlong P G V E disc' K')
    (hK'r : K'.IsInRegion D) (hK'c : ∃ M, IsCarried D K' M)
    (hd : ∀ q ∈ V ∪ E, disc' q = disc q) : HaveEqualVectors Z.map Z.unit D K K' := by
  obtain ⟨H, hH, -, hHc, hv, hin, hout⟩ := hK.exists_sameContents (Z := Z) hKr hKc hK' hK'r hK'c
    (hK.division.finite.union hK.division.finite') (fun q hq => hq.imp (fun h => ⟨h, h⟩)
      fun h => ⟨h, h⟩) hd (fun _ _ _ _ => Eventually.of_forall fun _ => Iff.rfl) fun _ _ => rfl
  have he : Network.AgreeOn D.height H K univ :=
    Network.AgreeOn.of_inter_of_sdiff (O := P.reach (⋃ q ∈ V ∪ E, (disc q).openPart))
      (hin.mono inter_subset_right)
      ((hout.mono fun x hx => hx.2).trans
        ((hK.agreeOn_off_discs hK' hd).symm.mono fun x hx => hx.2))
  obtain ⟨M, hM⟩ := hHc
  refine HaveEqualVectors.trans ⟨iff_of_true hKc ⟨M, hM⟩, fun M₀ M₁ h₀ h₁ => ?_⟩ (hv hex hG)
  exact h₀.fillingVector_eq Z (h₁.of_agreeOn_univ he)

end IsDrawnAlong

end DefectTQFT.FRS

end
