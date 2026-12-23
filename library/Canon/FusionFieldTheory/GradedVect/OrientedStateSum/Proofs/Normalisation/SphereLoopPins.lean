/-
Pins of loops of surfaces of lines which forget below.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ColourlessLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereLoops

/-!
# Pins of loops of surfaces

Surfaces of the lines of a theory, natural in the length, send a loop of lines to a loop of
surfaces.  When the theory lies below over one which forgets a structure and the loop is constant
without it, as is a line coloured along a loop of colours, the line of the moving vertex in the
base is null homotopic, and so the moving vertex of the loop of surfaces has pins.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.nonempty_vertexPins_of_forget`: **pins of loops
  which are constant below.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace FusionFieldTheory.Stabilise
open FusionFieldTheory.Codiagonal (pairIndex)
open FusionFieldTheory.CosliceTwo.SquareValues (secondVertex)
open CobordismLow.Local (IsTarget)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  (hB : ∀ n, IsTarget ((baseFamily (firstTwo.obj Z)).obj n))
  {P M Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {P₃ A₃ : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}
  {r : doubleBase (firstTwo.obj Z) ⟶ M} {μ : A₃ ⋙ truncation 2 1 ⟶ M} {q : P ⟶ Q}
  {s : Q ⟶ P₃ ⋙ truncation 2 1} {T₃ : P ⟶ P₃ ⋙ truncation 2 1}
  (hq : q ≫ s = T₃) (T : (symmMonoidalFun P (familyObj (levels Z))).Obj)
  (S₃ : (symmMonoidalFun P₃ A₃).Obj)
  (hT : SSet.π₀.mk (X := (symmMonoidalFun P M).core)
      (symmMonoidalFun.postcompObj (forget Z ≫ r) T) =
    SSet.π₀.mk (symmMonoidalFun.postcompObj μ ((truncationPrecomp T₃ A₃).app (op ⦋0⦌) S₃)))
  (hr : ∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K))
  (g : lineDiagram (gammaUnit P) ⟶ surfaces Z 1 (totalUnitPoint z₀))
  (hg₁ : ∀ x : circle ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋0⦌)),
    HomotopyClass.mk (((x ≫ g.app (op ⦋0⦌)) ≫ lineOfSurface z₀ ⦋0⦌) ≫
        (relHomMap (u := familyObjUnit (levels Z))
          (u' := gammaUnit (symmMonoidalFun.resolution (n := 0 + 2) (familyObj (levels Z))))
          ((symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z))).app ((0 : ℕ) : SegalGamma))
          ((symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z))).app ((1 : ℕ) : SegalGamma))
          ((symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z))).naturality _)).app
            (op (lineLevel ⦋0⦌))) =
      HomotopyClass.mk (x ≫ gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel ⦋0⦌))))
  {Y K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀))) Y)
  (hK : Canon.IsInjectivelyFibrant K) (ψ : Y ⟶ K)
  {b : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ K}
  (hb : SameClass ((atChain 0 _ ≫ V.value) ≫ ψ) (endsBase z₀ ≫ b))

include hB hq hT hr hg₁ hK hb in
/-- **Pins of loops which are constant below**: the surfaces of a loop of lines, constant without
the forgotten structure, have pins at the moving vertex. -/
theorem nonempty_vertexPins_of_forget
    [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (hψ : HigherCat.IsWeakEquivalence (ψ.app (op (pairIndex ⦋0⦌ ⦋0⦌))))
    (x : circle ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
    {v : ((relHom (gammaUnit Q)).obj (op (lineLevel ⦋1⦌))) _⦋0⦌}
    (hx : x ≫ gammaLinesMap q (op (lineLevel ⦋1⦌)) = SSet.const v) :
    Nonempty (V.VertexPins
      (loopPath (SSet.yonedaEquiv (circleProj ≫ x ≫ g.app (op ⦋1⦌))))
      (surfaceData ((x ≫ g.app (op ⦋1⦌)).app (op ⦋0⦌) circleBase))) := by
  let c := (lineLevelFunctor.map secondVertex).op
  let x₀ := x ≫ (relHom (gammaUnit P)).map c
  have hx₀ : x₀ ≫ gammaLinesMap q (op (lineLevel ⦋0⦌)) =
      SSet.const (((relHom (gammaUnit Q)).map c).app (op ⦋0⦌) v) :=
    (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) ((relHomMap (u := gammaUnit P)
      (u' := gammaUnit Q) _ _ (q.naturality _)).naturality c)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans (SSet.const_comp _ _))))
  obtain ⟨u, hu⟩ := exists_mk_lines_eq_const hq T S₃ hT
    (fun _ _ ↦ Codiagonal.kanComplex_obj (hB _) _) hr
    ((x₀ ≫ g.app (op ⦋0⦌)) ≫ lineOfSurface z₀ ⦋0⦌) x₀ (hg₁ x₀) hx₀
  refine V.nonempty_vertexPins_of_base hK ψ hb hψ (x ≫ g.app (op ⦋1⦌))
    (Equiv.symm_apply_apply _ _).symm rfl (u := u) ((congrArg (fun t ↦ HomotopyClass.mk
      ((t ≫ lineOfSurface z₀ ⦋0⦌) ≫ _)) ?_).trans hu)
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (g.naturality secondVertex.op).symm).trans
    (Category.assoc _ _ _).symm)

end FusionFieldTheory.CosliceTwo.SquareValues
