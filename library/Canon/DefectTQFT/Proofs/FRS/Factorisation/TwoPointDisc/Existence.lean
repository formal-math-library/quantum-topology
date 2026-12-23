/-
A two-point disc whose double bounds a ball with an arc and a vector that is not zero.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBallVector
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Flat

/-!
# The ball over a two-point disc

Every pair of boundary fields with dual simple colours sits at the top and the bottom of the flat
disc, and the sphere over this disc, turned so that its marks are over them, bounds the ball with
an arc, whose vector is not zero.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.exists_arcBall_ne_zero`: the disc, the double and the ball.
-/

open CategoryTheory MonoidalCategory MonObj DGGPR Set
open DefectTQFT.FlatDisc DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.FRS.TwoPointDisc

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}

/-- **A two-point disc whose double bounds a ball with an arc, with a vector that is not zero.** -/
theorem exists_arcBall_ne_zero {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
    (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ) [Simple U]
    (e : U ≅ U'ᘁ) (χ : boundaryFields k M N U) (χ' : boundaryFields k N M U') :
    ∃ (T : TwoPointDisc A M N U U' χ χ') (D : Double T.sheet)
      (coord : D.surface.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ))
      (B : DecoratedCobordism DecoratedSurface.empty D.surface),
      IsDiscDoubleCoord T D coord ∧
        IsArcBalls coord (fun _ b => bif b then U else U') (fun _ => e.hom) B ∧
          fillingVector Z.map Z.unit B ≠ 0 := by
  obtain ⟨P, hP⟩ := ArcBall.exists_fillingVector_arcInBall_ne_zero hθ hd Z
  let c : Bool → C := fun b => bif b then U else U'
  refine ⟨flat χ χ', flatTurned χ χ', fun s => (0, spacePoint (turn s)),
    ⟨P.W, ArcBall.arcInBall P ![c true, c false] e.hom, 0⟩, isDiscDoubleCoord_turned, ?_,
    @hP c (inferInstanceAs (Simple U)) e⟩
  have hc : (fun s => ((0 : Fin 1), spacePoint (turn s))) =
      fun s => ((0 : Fin 1), ArcBall.ballPoint P (P.W.outEnd s)) := funext fun s =>
    Prod.ext rfl ((spacePoint_turn s).trans (congrArg ArcBall.rotation (P.ι_outEnd s)).symm)
  exact hc ▸ ArcBall.isArcBalls_ball P c e.hom

end DefectTQFT.FRS.TwoPointDisc

end
