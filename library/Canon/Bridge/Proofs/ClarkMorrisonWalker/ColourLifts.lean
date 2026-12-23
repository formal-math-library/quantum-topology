/-
Maps of steps are lifts of normalised classes at any canonical colours that the steps keep.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Lawful
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MoveLifts

/-!
# Steps as lifts at any colours

Disoriented maps do not depend on colours.  Whatever canonical colours at the oriented
resolutions a step keeps, between comparisons coloured by them its disoriented map is the lift of
the normalised class of its formal map.

## Main results

* `Canon.ClarkMorrisonWalker.quotient_map_eq_liftClass_of_keepsColours`.
-/

noncomputable section

open CategoryTheory

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology
open VirtualTangleDiagram (ofLinkDiagram normalised changeRingHom normalised_comp normalised_congr)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero GaussianInt gaussianUnitI D} {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
  {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD'}
  {k : PointColouring D} {k' : PointColouring D'}

/-- The comparison is coloured by the colour at every state and twisted by it at the oriented
resolution. -/
structure IsComparisonAt (hk : IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 k)
    (κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD) : Prop where
  isColouredAt : ∀ B, κ.IsColouredAt k B
  isTwistedAt : κ.IsTwistedAt (ofLinkDiagram D).orientedLayer.1 (hk.colourCycle hD).colour

/-- Every canonical colour has such a comparison. -/
theorem exists_isComparisonAt (hD : (ofLinkDiagram D).IsPlanar)
    (hk : IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 k) :
    ∃ κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD, IsComparisonAt hk κ :=
  let ⟨κ, h₁, h₂⟩ := exists_formalComparison_isTwistedAt (hD := hD) hk
  ⟨κ, h₁, h₂⟩

/-- The normalised class of an identity is the identity. -/
theorem normalised_id_of_cycle
    (a : ColourCycle ((ofLinkDiagram D).bracket ℤ hD) Fin.elim0) :
    normalised a a (𝟙 ((ofLinkDiagram D).bracket ℤ hD)) =
      𝟙 ((ofLinkDiagram D).gaussianBracket hD) := by
  rw [normalised, colourPairing_id, Ring.inverse_one, one_smul, VirtualTangleDiagram.gaussianClass,
    VirtualTangleDiagram.changeRingHom_id]
  exact (HomotopyCategory.quotient _ _).map_id _

variable {hk : IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 k}
  {hk' : IsCanonicalColour D' (ofLinkDiagram D').orientedLayer.1 k'}
  (hκ : IsComparisonAt hk κ) (hκ' : IsComparisonAt hk' κ')

include hκ hκ'

/-- A lift up to a unit with value one is the lift of the normalised class. -/
theorem quotient_map_eq_liftClass_of_hasValueOne {s : MovieStep D D'} {φ₀ : _}
    (hφ₀ : s.IsFormalStepMap GaussianInt hD hD' φ₀) {φ : disorientedComplex D h ⟶
      disorientedComplex D' h'} (hl : κ.IsLiftUpToUnit κ' φ₀ φ) (hone : HasValueOne φ)
    {ψ : _} (hψ : s.IsFormalStepMap ℤ hD hD' ψ) :
    (HomotopyCategory.quotient _ _).map φ =
      κ.liftClass κ' (normalised (hk.colourCycle hD) (hk'.colourCycle hD') ψ) := by
  have : IsEmpty (disorientedSmoothing D (hk.colourCycle hD).index.1).Mark :=
    isEmpty_mark_orientedLayer
  have : IsEmpty (disorientedSmoothing D' (hk'.colourCycle hD').index.1).Mark :=
    isEmpty_mark_orientedLayer
  obtain ⟨H⟩ := MovieStep.IsFormalStepMap.nonempty_homotopy hφ₀
    (hψ.changeRing (Int.castRingHom GaussianInt))
  exact FormalComparison.quotient_map_eq_liftClass_normalised_of_value (a := hk.colourCycle hD)
    (a' := hk'.colourCycle hD') hκ.isTwistedAt hκ'.isTwistedAt (hl.congr H) hone

/-- Having value one is invariant under homotopy. -/
theorem hasValueOne_of_homotopic {φ φ' : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (H : Homotopy φ φ') (hone : HasValueOne φ') : HasValueOne φ :=
  have : IsEmpty (disorientedSmoothing D (hk.colourCycle hD).index.1).Mark :=
    isEmpty_mark_orientedLayer
  have : IsEmpty (disorientedSmoothing D' (hk'.colourCycle hD').index.1).Mark :=
    isEmpty_mark_orientedLayer
  (FormalComparison.homColour_eq_of_homotopy (a := hk.colourCycle hD)
    (a' := hk'.colourCycle hD') hκ.isTwistedAt hκ'.isTwistedAt H).trans hone

/-- **Maps of moves that keep colours are lifts up to units with value one.** -/
theorem exists_isLiftUpToUnit_move {m : ReidemeisterMove D D'} (hkeep : m.KeepsColours k k')
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'} (hφ : m.IsDisorientedMoveMap φ) :
    (∃ φ₀, m.IsFormalMoveMap GaussianInt hD hD' φ₀ ∧ κ.IsLiftUpToUnit κ' φ₀ φ) ∧
      HasValueOne φ := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have hc₀ := hκ.isColouredAt
  have hc₀' := hκ'.isColouredAt
  cases m with
  | one M =>
    exact ⟨exists_isLiftUpToUnit_one M hω hc₀ hc₀' hk hk' hkeep hφ, hasValueOne_one hφ⟩
  | two M =>
    exact ⟨exists_isLiftUpToUnit_two M (fun c hc => by simpa using hc) hω hc₀ hc₀' hk hk' hkeep hφ,
      hasValueOne_two hφ⟩
  | three M =>
    refine ⟨exists_isLiftUpToUnit_three hω hc₀ hc₀' hk hk' M hkeep hφ, ?_⟩
    obtain ⟨-, φ', ⟨H⟩, hφ⟩ := hφ
    refine hasValueOne_of_homotopic hκ hκ' H ?_
    cases hc : D.isPositive M.crossingC
    · exact homColour_eq_one_of_three hc hφ (isOrientedState_orientedState _)
        (isOrientedState_orientedState _)
    · cases hA : D.isPositive M.crossingA
      · exact homColour_eq_one_of_three_of_straight hc hA hk hφ (isOrientedState_orientedState _)
          (isOrientedState_orientedState _)
      · exact homColour_eq_one_of_three_of_cyclic hc hA hφ (isOrientedState_orientedState _)
          (isOrientedState_orientedState _)
  | mirrorThree M =>
    refine ⟨exists_isLiftUpToUnit_mirrorThree hω hc₀ hc₀' hk hk' M hkeep hφ, ?_⟩
    obtain ⟨-, φ', ⟨H⟩, hφ⟩ := hφ
    refine hasValueOne_of_homotopic hκ hκ' H ?_
    cases hc : D.isPositive M.crossingC
    · refine hasValueOne_mirrorThree_of_projections hc₀ hc₀' hk hk' hκ.isTwistedAt
        hκ'.isTwistedAt hkeep hφ ?_
      cases hA : D.isPositive M.crossingA
      · exact hasValueOne_of_projections_of_cyclic (M := M) hc hA
      · exact hasValueOne_of_projections_of_straight (M := M) hc hA hk
    · exact homColour_eq_one_of_mirrorThree hc hφ (isOrientedState_orientedState _)
        (isOrientedState_orientedState _)

omit hκ hκ' in
/-- The map of the inverse of a move that keeps colours is the lift of the normalised class. -/
theorem quotient_map_eq_liftClass_unmove (hκ : IsComparisonAt hk κ) (hκ' : IsComparisonAt hk' κ')
    {m : ReidemeisterMove D' D} (hkeep : m.KeepsColours k' k)
    {ψ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hψ : m.IsDisorientedInverseMoveMap ψ) {χ' : _}
    (hχ' : (MovieStep.unmove m).IsFormalStepMap ℤ hD hD' χ') :
    (HomotopyCategory.quotient _ _).map ψ =
      κ.liftClass κ' (normalised (hk.colourCycle hD) (hk'.colourCycle hD') χ') := by
  obtain ⟨φ, hφ, ⟨H₁⟩, ⟨H₂⟩⟩ := hψ
  obtain ⟨⟨φ₀, hφ₀, hl⟩, hone⟩ := exists_isLiftUpToUnit_move hκ' hκ hkeep hφ
  obtain ⟨χ, hχ⟩ := (MovieStep.move m).exists_isFormalStepMap ℤ hD' hD
  have e := quotient_map_eq_liftClass_of_hasValueOne (s := MovieStep.move m) hκ' hκ hφ₀ hl hone hχ
  obtain ⟨K⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp (m := m) hχ hχ'
  have hn : normalised (hk'.colourCycle hD') (hk.colourCycle hD) χ ≫
      normalised (hk.colourCycle hD) (hk'.colourCycle hD') χ' = 𝟙 _ :=
    (normalised_comp χ χ' (ReidemeisterMove.colourPairing_comp_inverse hk' hk hkeep hχ χ')
      ).symm.trans ((normalised_congr (.inl ⟨K⟩)).trans (normalised_id_of_cycle _))
  calc (HomotopyCategory.quotient _ _).map ψ
      = (HomotopyCategory.quotient _ _).map ψ ≫ κ'.liftClass κ'
          (normalised (hk'.colourCycle hD') (hk.colourCycle hD) χ ≫
            normalised (hk.colourCycle hD) (hk'.colourCycle hD') χ') := by
        rw [hn, FormalComparison.liftClass_id, Category.comp_id]
    _ = (HomotopyCategory.quotient _ _).map (ψ ≫ φ) ≫ κ.liftClass κ'
          (normalised (hk.colourCycle hD) (hk'.colourCycle hD') χ') := by
        rw [← FormalComparison.liftClass_comp κ' κ κ', ← e, Functor.map_comp, Category.assoc]
    _ = _ := by
        rw [HomotopyCategory.eq_of_homotopy _ _ H₂, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The map of a step that keeps canonical colours is the lift of the normalised class.** -/
theorem quotient_map_eq_liftClass_of_keepsColours {s : MovieStep D D'}
    (hkeep : s.KeepsColours k k') {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : s.IsDisorientedStepMap φ) {ψ : _} (hψ : s.IsFormalStepMap ℤ hD hD' ψ) :
    (HomotopyCategory.quotient _ _).map φ =
      κ.liftClass κ' (normalised (hk.colourCycle hD) (hk'.colourCycle hD') ψ) := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have h2 : ∀ c : GaussianInt, 2 * c = 0 → c = 0 := fun c hc => by simpa using hc
  have hc₀ := hκ.isColouredAt
  have hc₀' := hκ'.isColouredAt
  cases s with
  | relabel M =>
    obtain ⟨φ₀, hφ₀, hl⟩ :=
      FormalComparison.exists_isLiftUpToUnit_relabel hω h2 M hk hk' hkeep hc₀ hc₀' hφ
    exact quotient_map_eq_liftClass_of_hasValueOne hκ hκ' hφ₀ hl (homColour_eq_one_of_relabel hφ
      (isOrientedState_orientedState D) (isOrientedState_orientedState D')) hψ
  | move m =>
    obtain ⟨⟨φ₀, hφ₀, hl⟩, hone⟩ := exists_isLiftUpToUnit_move hκ hκ' (m := m) hkeep hφ
    exact quotient_map_eq_liftClass_of_hasValueOne (s := MovieStep.move m) hκ hκ' hφ₀ hl hone hψ
  | unmove m => exact quotient_map_eq_liftClass_unmove hκ hκ' (m := m) hkeep hφ hψ
  | birth =>
    obtain ⟨φ₀, hφ₀, hl⟩ :=
      FormalComparison.exists_isLiftUpToUnit_birth hω h2 hk hk' hkeep hc₀ hc₀' hφ
    exact quotient_map_eq_liftClass_of_hasValueOne hκ hκ' hφ₀ hl
      (homColour_eq_one_of_sameState (D := D) (D' := D.addCircle) (join := MovieStep.birthJoin D)
        rfl hφ (fun _ => rfl) (a := (ofLinkDiagram D).orientedLayer)
        (a' := (ofLinkDiagram D.addCircle).orientedLayer)
        (isOrientedState_orientedState D) (isOrientedState_orientedState D.addCircle)) hψ
  | death =>
    obtain ⟨φ₀, hφ₀, hl⟩ :=
      FormalComparison.exists_isLiftUpToUnit_death hω h2 hk' hk hkeep hc₀' hc₀ hφ
    exact quotient_map_eq_liftClass_of_hasValueOne hκ hκ' hφ₀ hl
      (homColour_eq_one_of_sameState (D := D'.addCircle) (D' := D') (join := MovieStep.deathJoin D')
        rfl hφ (fun _ => rfl) (a := (ofLinkDiagram D'.addCircle).orientedLayer)
        (a' := (ofLinkDiagram D').orientedLayer)
        (isOrientedState_orientedState D'.addCircle) (isOrientedState_orientedState D')) hψ
  | saddle _ band =>
    obtain ⟨φ₀, hφ₀, hl⟩ := FormalComparison.exists_isLiftUpToUnit_saddle hω h2 band hk hk'
      (fun p => hkeep p _ (.inl rfl)) (fun p q hp hq => hkeep p q (.inr ⟨hp, hq⟩)) hc₀ hc₀' hφ
    exact quotient_map_eq_liftClass_of_hasValueOne hκ hκ' hφ₀ hl
      (homColour_eq_one_of_sameState (D := D) (D' := D.saddle band)
        (join := MovieStep.saddleJoin band) rfl hφ (fun _ => rfl)
        (a := (ofLinkDiagram D).orientedLayer) (a' := (ofLinkDiagram (D.saddle band)).orientedLayer)
        (isOrientedState_orientedState D) (isOrientedState_orientedState (D.saddle band))) hψ

end Canon.ClarkMorrisonWalker

end
