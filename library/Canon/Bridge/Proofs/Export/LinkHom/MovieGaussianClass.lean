import Canon.Bridge.Proofs.ClarkMorrisonWalker.Agreement
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AllReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StepReadings
import Canon.ClarkMorrisonWalker.Functoriality.Proofs

/-!
# The class of a disoriented movie map through the comparisons

A disoriented chain map of a movie that presents a cobordism is, up to homotopy, a unit times the
lift, along comparisons coloured by the winding colouring, of the Gaussian extension of Bar-Natan's
chain map of the same movie read on the drawn codes; the unit lies in the span of the phases of
the two ends.

## Main result

* `Export.exists_readClass_liftClass_movieMap`.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Movie komToUndotted)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI)
open ClarkMorrisonWalker

attribute [local instance] Mat_.linear

namespace Export

/-- The chain map of a movie read between the brackets of the drawn codes of its ends. -/
def drawnMovieMap (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (F : Knot.Frame X.toCode)
    (G : Knot.Frame Y.toCode) : drawnBracket X F ⟶ drawnBracket Y G :=
  (frameIso X F so).inv ≫ komToUndotted.map (m.map so) ≫ (frameIso Y G so).hom

/-- **A disoriented movie map is a phase times the lift of Bar-Natan's.** For a movie presenting
a cobordism between drawn diagrams, with comparisons coloured and twisted by the winding colours,
the class of each disoriented map of the movie is `c` times the lifted Gaussian class of the
movie's chain map, for a unit `c` in the span of the phases of the two ends. -/
theorem exists_readClass_liftClass_movieMap
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {κ : ∀ D : Canon.DrawnDiagram,
      FormalComparison (plainFunctor GaussianInt gaussianUnitI) D.drawing.isPlanar_ofLinkDiagram}
    (hκ : ∀ D : Canon.DrawnDiagram,
      (∀ B, (κ D).IsColouredAt (Canon.LinkHomology.windingColour D) B) ∧
        (κ D).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram D.diagram).orientedLayer.1
          (Canon.LinkHomology.windingCycle D).colour)
    {X Y : OrientedTangleDiagram []} {m : Movie X Y} {F : Knot.Frame X.toCode}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} {G : Knot.Frame Y.toCode}
    {S : Knot.LinkCobordism F.link G.link} (hm : m.toKnot.Represents F J G S)
    {φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y}
    (hφ : IsMovieMap m φ) :
    ∃ c : GaussianInt, IsUnit c ∧
      c ∈ Canon.BarNatan.phaseSpan ((Canon.LinkHomology.windingCycle F.drawnDiagram).weight +
        (Canon.LinkHomology.windingCycle G.drawnDiagram).weight) ∧
      (HomotopyCategory.quotient _ _).map φ =
        Diagram.PD.readClass (R := GaussianInt) (ω := gaussianI)
          (o := X.toCode.2) (o' := Y.toCode.2)
          ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram)
            (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
            (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
            (c • Canon.VirtualTangleDiagram.gaussianClass (drawnMovieMap so m F G))) := by
  have hread : ∀ {X Y : OrientedTangleDiagram []} (σ : BarNatan.MovieStep X Y), HasStepReading σ :=
    hasStepReading_of_thirdMove hasMoveStepReading_r3
  obtain ⟨Φ', hΦ', e'⟩ := ((stepValues_of_hasStepReading hread).movie m F J G S hm).2 φ hφ
  obtain ⟨g, ⟨T, M, ψ, hT, hψ, rfl⟩, he⟩ :=
    (BarNatan.stepValues_of_readings (so := so) BarNatan.hasReadings).movie m F J G S hm
  obtain ⟨φ', hφ'⟩ := Canon.ClarkMorrisonWalker.disorientedKhovanov_functorial_proved.1
    F.drawnDiagram G.drawnDiagram T M
  obtain ⟨ψ', c, hψ', hc, hcw, hlift⟩ := M.exists_gaussianClass_liftClass
    Canon.LinkHomology.windingCycle κ
    (Canon.ClarkMorrisonWalker.exists_isNormalisedStep_of_isMovieStep hκ
      (Canon.ClarkMorrisonWalker.exists_isLiftUpToUnit_and_hasValueOne hκ))
    (fun _ _ _ ⟨_, _, _, _, _, hab, hsub, hX, hY, hswept⟩ _ hψ =>
      hswept.isUnit_colourPairing hab hsub hX hY hψ) subset_rfl hφ'
  obtain ⟨H⟩ := hψ'.nonempty_homotopy hψ
  rw [hΦ'.eq ⟨T, M, φ', hT, hφ', rfl⟩, hlift,
    Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy H] at e'
  replace he : (Canon.BarNatan.toKobUpToSign ℤ).map (komToUndotted.map (m.map so)) =
      (BarNatan.twistedIso so X F).hom ≫ (Canon.BarNatan.toKobUpToSign ℤ).map ψ ≫
        (BarNatan.twistedIso so Y G).inv := he
  rw [← toKobUpToSign_frameIso_hom, ← toKobUpToSign_frameIso_inv, ← Functor.map_comp,
    ← Functor.map_comp] at he
  rcases (BarNatan.toKobUpToSign_map_eq_iff _ _).1 he with ⟨⟨Hσ⟩⟩ | ⟨⟨Hσ⟩⟩
  · have Hψ : Homotopy (drawnMovieMap so m F G) ψ :=
      (Homotopy.ofEq (show _ = _ from (Category.assoc _ _ _).symm)).trans
        (((Hσ.compLeft (frameIso X F so).inv).compRight (frameIso Y G so).hom).trans
          (Homotopy.ofEq (show _ = ψ by simp)))
    refine ⟨c, hc, hcw, ?_⟩
    rw [Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy Hψ]
    exact e'
  · have Hψ : Homotopy (drawnMovieMap so m F G) (-ψ) :=
      (Homotopy.ofEq (show _ = _ from (Category.assoc _ _ _).symm)).trans
        (((Hσ.compLeft (frameIso X F so).inv).compRight (frameIso Y G so).hom).trans
          (Homotopy.ofEq (show _ = -ψ by simp)))
    refine ⟨-c, hc.neg, neg_mem hcw, ?_⟩
    rw [Canon.VirtualTangleDiagram.gaussianClass_eq_of_homotopy Hψ,
      Canon.VirtualTangleDiagram.gaussianClass_neg, neg_smul, smul_neg, neg_neg]
    exact e'

end Export

end
