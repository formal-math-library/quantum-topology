/-
Disoriented movie maps as phases times the lifts of Bar-Natan's maps: the proof.
-/
import Canon.Bridge.Proofs.Export.LinkHom.MovieScalarLift
import Canon.Bridge.Proofs.Export.LinkHom.TwistedToOlder
import Canon.Export.LinkHom.DrawnComparison.Proofs
import Canon.Export.LinkHom.MovieLift.Statements
import Canon.Lemmas.Export.LinkHom.ConjEntry

/-!
# Movie maps through comparisons

The comparisons of the two end diagrams are comparisons of their codes, coloured and twisted by
the winding colours of the frames, and between these a disoriented movie map is a phase times the
lift of the map of the movie, entry by entry.

## Main result

* `Export.exists_movieMap_isScalarLift_proved`.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory BarNatan

attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

namespace Export

/-- Proof of `Export.exists_movieMap_isScalarLift`.

Route: `exists_quotient_map_eq_of_leftColour` gives the phase and the class of the movie map for
comparisons of the codes, which are uniquely those of `FormalComparison.exists_isComparisonAt`;
the comparison of each step's disoriented map with Khovanov's, and the functoriality that makes
it independent of the steps, enter there through `exists_readClass_liftClass_movieMap`.  The
entries of the map of the movie come from `exists_eq_bracketMap`, and
`exists_chainEntry_eq_smul_conj` gives the lifted map.  Departure: the phase is computed with the
weights of the colour cycles, which `colourWeight_eq_weight` identifies with those of the
colourings.  The comparisons exist by `exists_drawnComparison_proved`, the winding colour being
the one colour of the frame, and a map of the movie exists step by step. -/
theorem exists_movieMap_isScalarLift_proved :
    (∀ (Z : OrientedTangleDiagram []) (H : Knot.Frame Z.toCode)
      (c : (Fin Z.toCode.1.numCrossings × ZMod 4) ⊕ Fin Z.toCode.1.loops → Bool),
      IsWindingColour H c →
      ∃ κ : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI Z,
        κ.IsColouredBy c ∧ κ.IsTwistedBy c) ∧
    ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
      {X Y : OrientedTangleDiagram []} (m : Movie X Y) (F : Knot.Frame X.toCode)
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) (G : Knot.Frame Y.toCode)
      (S : Knot.LinkCobordism F.link G.link), m.toKnot.Represents F J G S →
    ∀ (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
    IsRegionColour X k → IsWindingColour F k →
    IsRegionColour Y k' → IsWindingColour G k' →
    (∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
          ClarkMorrisonWalker.gaussianI).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).1,
      ClarkMorrisonWalker.IsMovieMap m φ) ∧
    ∀ (κ : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI X)
      (κ' : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI Y),
    κ.IsColouredBy k → κ.IsTwistedBy k →
    κ'.IsColouredBy k' → κ'.IsTwistedBy k' →
    ∀ φ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
          ClarkMorrisonWalker.gaussianI).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).1,
      ClarkMorrisonWalker.IsMovieMap m φ →
      ∃ c : GaussianInt, IsUnit c ∧
        (∃ n : ℤ, c = n * (ClarkMorrisonWalker.gaussianI : GaussianInt) ^
          (colourWeight X k + colourWeight Y k')) ∧
        ∃ Φ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
              ClarkMorrisonWalker.gaussianI).1 ⟶
            (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt
              ClarkMorrisonWalker.gaussianI).1,
          Nonempty (Homotopy φ Φ) ∧ IsScalarLift κ κ' c Φ (m.map so) := by
  refine ⟨fun Z H c hc => ?_, ?_⟩
  · obtain ⟨κ, hκ⟩ := exists_drawnComparison_proved
    obtain ⟨c₀, h₀, hcol, htw⟩ := hκ Z H
    obtain rfl : c₀ = c := funext fun q => by
      obtain ⟨p, rfl⟩ := (ClarkMorrisonWalker.codePoint Z).surjective q
      exact congrFun (h₀.eq_frameColour.trans hc.eq_frameColour.symm) p
    exact ⟨κ Z H, hcol, htw⟩
  intro so X Y m F J G S hm k k' hr hw hr' hw'
  refine ⟨((ClarkMorrisonWalker.stepValues_of_hasStepReading
    (ClarkMorrisonWalker.hasStepReading_of_thirdMove
      ClarkMorrisonWalker.hasMoveStepReading_r3)).movie m F J G S hm).1,
    fun κ κ' hcol htw hcol' htw' φ hφ => ?_⟩
  have hF : X.leftColour = F.leftColour := hr.eq_leftColour.trans hw.eq_frameColour
  have hG : Y.leftColour = G.leftColour := hr'.eq_leftColour.trans hw'.eq_frameColour
  obtain ⟨κ₀, hκ₀, e⟩ := κ.exists_isComparisonAt F.toDrawing.isPlanar_ofLinkDiagram k hcol htw
    hw.eq_frameColour (Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram)
  obtain ⟨κ₀', hκ₀', e'⟩ := κ'.exists_isComparisonAt G.toDrawing.isPlanar_ofLinkDiagram k' hcol'
    htw' hw'.eq_frameColour (Canon.LinkHomology.isCanonicalColour_windingColour G.drawnDiagram)
  obtain ⟨f, hf, hψ, hent, hsupp⟩ := exists_eq_bracketMap (m.map so)
  obtain ⟨c, hc, hcw, hclass⟩ :=
    exists_quotient_map_eq_of_leftColour so hF hG hm hφ hκ₀ hκ₀' f hent
  have hx : ∀ (r : ℤ) (s : X.State) (t : Y.State) hs ht,
      (OrientedTangleDiagram.codeMap F.toDrawing.isPlanar_ofLinkDiagram
          G.toDrawing.isPlanar_ofLinkDiagram (so X) (so Y) (m.map so)).f r
        (⟨X.stateSet s, hs⟩ : X.linkTangle.Layer r) (⟨Y.stateSet t, ht⟩ : Y.linkTangle.Layer r) =
        OrientedTangleDiagram.codeEntry F.toDrawing.isPlanar_ofLinkDiagram
          G.toDrawing.isPlanar_ofLinkDiagram (f s t) := by
    intro r s t hs ht
    obtain ⟨a, ha⟩ := (X.columnEquiv (so X) r).surjective ⟨X.stateSet s, hs⟩
    obtain ⟨b, hb⟩ := (Y.columnEquiv (so Y) r).surjective ⟨Y.stateSet t, ht⟩
    obtain rfl : cubeVertex (so X) X.numNegative r a = s :=
      X.toCode.1.stateFinset.injective (congrArg Subtype.val ha)
    obtain rfl : cubeVertex (so Y) Y.numNegative r b = t :=
      Y.toCode.1.stateFinset.injective (congrArg Subtype.val hb)
    rw [← hent r a b]
    exact OrientedTangleDiagram.codeMap_f _ _ (m.map so) r a b
  obtain ⟨Φ, hΦ⟩ := exists_chainEntry_eq_smul_conj κ₀ κ₀' c _ f hx
  refine ⟨c, hc, ?_, Φ, ⟨HomotopyCategory.homotopyOfEq _ _ (hclass Φ hΦ)⟩, f, hf, hψ,
    fun a a' => ?_⟩
  · obtain ⟨n, hn⟩ := Canon.BarNatan.mem_phaseSpan_iff.1 hcw
    refine ⟨n, hn.symm.trans ?_⟩
    rw [colourWeight_eq_weight hw.eq_frameColour
        (Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram),
      colourWeight_eq_weight hw'.eq_frameColour
        (Canon.LinkHomology.isCanonicalColour_windingColour G.drawnDiagram)]
    rfl
  · by_cases h : Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a
    · rw [hΦ a a' h, e, e']
      rfl
    · refine (ClarkMorrisonWalker.chainEntry_eq_zero Φ h).trans ?_
      rw [hsupp a a' fun e => h (by rw [stateHeight_toCode, stateHeight_toCode, e])]
      exact ((congrArg (c • ·) (conjEntry κ κ' a a').map_zero).trans (smul_zero c)).symm

end Export
