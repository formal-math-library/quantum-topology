/-
Maps of Reidemeister moves that keep the winding colours: the proof.
-/
import Canon.Bridge.Proofs.Export.LinkHom.KinkStepMap
import Canon.Bridge.Proofs.Export.LinkHom.MoveDegree
import Canon.Bridge.Proofs.Export.LinkHom.MoveLiftValue
import Canon.Bridge.Proofs.Export.LinkHom.ThirdCommonReading
import Canon.Export.LinkHom.MoveLifts.Statements
import Canon.Export.LinkHom.SecondMoveMaps.Proofs

/-!
# Maps of moves as lifts of value one: proof

The colours read from the regions are the left colours of the two records, every step map of a
move has the reading of the move in common with the formal map, and so is homotopic to the lift
of the formal map by the inverse of its value.

## Main result

* `Export.exists_isLiftOfValueOne_proved`.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory BarNatan

attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

namespace Export

/-- Every step map of a step with a common reading is, between coloured and twisted comparisons at
colours read from the regions, a lift of value one. -/
theorem isLiftOfValueOne_of_hasCommonReading {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    (hσ : HasCommonReading σ)
    (hsupp : ∀ a a', Y.toCode.1.stateHeight Y.toCode.2 a' ≠
      X.toCode.1.stateHeight X.toCode.2 a → σ.entry a a' = 0)
    {k : ClarkMorrisonWalker.CodePoint X.toCode → Bool}
    {k' : ClarkMorrisonWalker.CodePoint Y.toCode → Bool}
    (hr : IsRegionColour X k) (hr' : IsRegionColour Y k')
    {κ : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI X}
    {κ' : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI Y}
    (hκ : κ.IsColouredBy k) (ht : κ.IsTwistedBy k) (hκ' : κ'.IsColouredBy k')
    (ht' : κ'.IsTwistedBy k')
    (φ : ClarkMorrisonWalker.recordComplex GaussianInt ClarkMorrisonWalker.gaussianI X ⟶
      ClarkMorrisonWalker.recordComplex GaussianInt ClarkMorrisonWalker.gaussianI Y)
    (hφ : ClarkMorrisonWalker.IsStepMap σ φ) :
    IsLiftOfValueOne κ κ' φ σ.entry := by
  have eX := hr.eq_leftColour
  have eY := hr'.eq_leftColour
  have hl : X.linkCode.IsLeftColouring fun p => k (ClarkMorrisonWalker.codePoint X p) :=
    eX ▸ X.isLeftColouring_leftColour
  have hl' : Y.linkCode.IsLeftColouring fun p => k' (ClarkMorrisonWalker.codePoint Y p) :=
    eY ▸ Y.isLeftColouring_leftColour
  obtain ⟨κ₀, hκ₀, e⟩ :=
    κ.exists_isComparisonAt (isPlanar_linkTangle X) k hκ ht rfl hl.isCanonicalColour
  obtain ⟨κ₀', hκ₀', e'⟩ :=
    κ'.exists_isComparisonAt (isPlanar_linkTangle Y) k' hκ' ht' rfl hl'.isCanonicalColour
  obtain ⟨u, Φ, hh, hent, hval⟩ := exists_lift_valueOne hσ hsupp hl hl'
    (fun μ _ h => eY ▸ eX ▸ h) hκ₀ hκ₀' φ hφ
  exact ⟨k, k', u, Φ, hr, hr', hh, fun a a' => (hent a a').trans (by rw [e, e']), hval⟩

/-- Proof of `Export.exists_isLiftOfValueOne`.

Route: the colours read from the regions are the left colours of the records
(`Export.IsRegionColour.eq_leftColour`); each of the six kinds of move has a common reading
(`Export.hasCommonReading_r1Inv` and its companions up to `Export.hasCommonReading_r3Inv`), so
`Export.exists_lift_valueOne` gives the lift by the inverse of the value; the maps that put in a
curl or a bigon are unique, hence lifts on the nose (`Export.exists_kinkStepMap`,
`Export.isLiftUpToUnit_of_isSecondMove`).
Departure: the value is computed on the translated codes, through colour cycles. -/
theorem exists_isLiftOfValueOne_proved :
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    (IsFirstMove σ τ ∨ IsFirstMove τ σ ∨ IsSecondMove σ τ ∨ IsSecondMove τ σ ∨
      ∃ h, IsThirdMove h σ τ ∨ IsThirdMove h τ σ) →
    ∀ (F : Knot.Frame X.toCode) (G : Knot.Frame Y.toCode)
      (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
    IsRegionColour X k → IsWindingColour F k →
    IsRegionColour Y k' → IsWindingColour G k' →
    ColoursAgreeOutside σ k k' →
    ∀ (κ : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI X)
      (κ' : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI Y),
    κ.IsColouredBy k → κ.IsTwistedBy k →
    κ'.IsColouredBy k' → κ'.IsTwistedBy k' →
    ∀ φ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
          ClarkMorrisonWalker.gaussianI).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).1,
      ClarkMorrisonWalker.IsStepMap σ φ →
      ((IsFirstMove σ τ ∨ IsSecondMove σ τ) → IsLiftUpToUnit κ κ' φ σ.entry) ∧
        (∃ φ₁ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
              ClarkMorrisonWalker.gaussianI).1 ⟶
            (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt
              ClarkMorrisonWalker.gaussianI).1,
          Nonempty (Homotopy φ φ₁) ∧ IsLiftUpToUnit κ κ' φ₁ σ.entry) ∧
        IsLiftOfValueOne κ κ' φ σ.entry := by
  intro X Y σ τ hστ F G k k' hr hw hr' hw' hkk κ κ' hκ ht hκ' ht' φ hφ
  have hω : (ClarkMorrisonWalker.gaussianI : GaussianInt) ^ 2 = -1 := by decide
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · cases h with
      | curl b a D T J ν hJ J' ν' hJ' =>
        obtain ⟨φ₀, h₀, -, -, hlift⟩ :=
          exists_kinkStepMap D T J ν hJ J' ν' hJ' hω k k' hkk κ κ' hκ hκ'
        exact (h₀ φ).1 hφ ▸ hlift
    · exact isLiftUpToUnit_of_isSecondMove hω h hkk hκ hκ' hφ
  suffices h : IsLiftOfValueOne κ κ' φ σ.entry by
    refine ⟨?_, h⟩
    obtain ⟨-, -, u, φ₁, -, -, e, hu, -⟩ := h
    exact ⟨φ₁, e, u, hu⟩
  rcases hστ with h | h | h | h | ⟨_, h | h⟩ <;> cases h
  · refine isLiftOfValueOne_of_hasCommonReading (hasCommonReading_r1Inv _ _ _ _ _ _ _ _)
      ?_ hr hr' hκ ht hκ' ht' φ hφ
    refine act_entry_eq_zero_of_stateHeight_ne _ _ ?_ _ _ _ _ _ _ _
    trivial
  · refine isLiftOfValueOne_of_hasCommonReading (hasCommonReading_r1 _ _ _ _ _ _ _ _)
      ?_ hr hr' hκ ht hκ' ht' φ hφ
    refine act_entry_eq_zero_of_stateHeight_ne _ _ ?_ _ _ _ _ _ _ _
    trivial
  · refine isLiftOfValueOne_of_hasCommonReading (hasCommonReading_r2Inv _ _ _ _ _ _ _ _)
      ?_ hr hr' hκ ht hκ' ht' φ hφ
    refine act_entry_eq_zero_of_stateHeight_ne _ _ ?_ _ _ _ _ _ _ _
    trivial
  · refine isLiftOfValueOne_of_hasCommonReading (hasCommonReading_r2 _ _ _ _ _ _ _ _)
      ?_ hr hr' hκ ht hκ' ht' φ hφ
    refine act_entry_eq_zero_of_stateHeight_ne _ _ ?_ _ _ _ _ _ _ _
    trivial
  · refine isLiftOfValueOne_of_hasCommonReading (hasCommonReading_r3 _ _ _ _ _ _ _ _)
      ?_ hr hr' hκ ht hκ' ht' φ hφ
    refine act_entry_eq_zero_of_stateHeight_ne _ _ ?_ _ _ _ _ _ _ _
    trivial
  · refine isLiftOfValueOne_of_hasCommonReading (hasCommonReading_r3Inv _ _ _ _ _ _ _ _)
      ?_ hr hr' hκ ht hκ' ht' φ hφ
    refine act_entry_eq_zero_of_stateHeight_ne _ _ ?_ _ _ _ _ _ _ _
    trivial
  · refine isLiftOfValueOne_of_hasCommonReading (hasCommonReading_r3Inv _ _ _ _ _ _ _ _)
      ?_ hr hr' hκ ht hκ' ht' φ hφ
    refine act_entry_eq_zero_of_stateHeight_ne _ _ ?_ _ _ _ _ _ _ _
    trivial
  · refine isLiftOfValueOne_of_hasCommonReading (hasCommonReading_r3 _ _ _ _ _ _ _ _)
      ?_ hr hr' hκ ht hκ' ht' φ hφ
    refine act_entry_eq_zero_of_stateHeight_ne _ _ ?_ _ _ _ _ _ _ _
    trivial

end Export
