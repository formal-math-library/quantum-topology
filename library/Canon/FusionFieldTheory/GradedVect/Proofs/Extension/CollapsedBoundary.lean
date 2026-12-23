/-
The boundaries of a family of lifts on the curves with the empty ones collapsed.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ConstantPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.EmptyCollapse
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FamilyBoundary
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PositiveRegular

/-!
# Collapsed boundaries of families

For a theory of curves which is a point on empty curves, the boundaries of a family of lifts read
along a map of parameters in a power of the target are joined, keeping first columns and outer
faces, to boundaries read on the curves with the empty ones collapsed, and these are strict too
and have at the collapsed point a value constant in the parameter.

## Main results

* `FusionFieldTheory.Extension.exists_collapsedBoundary`: **the boundaries on collapsed curves.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.CircleValue (curves joinCurves collapsedCurves collapse headRestrict
  tailRestrict pointFrom unitVertices rowTrack cylinderStart cylinderStop cylinderProj forgetPoint
  pointLines emptyLines_strictHom exists_collapsedLift exists_constantPoint)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex)
open FusionFieldTheory.TwoDim (emptyCurves pointDiagram orientedEmpty)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {π : pointDiagram ⟶ Local.model C}

variable {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {S K : SSet.{0}}
  {u : (HigherCat.coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ Local.model C}

/-- **The boundaries on collapsed curves.** Along every map of parameters, the boundaries of a
family with first column at the unit and outer faces the rows of a theory which is a point on
empty curves are joined, keeping both, to strict boundaries read on the collapsed curves, whose
outer faces are a theory `φ₀` on the collapsed curves, constant in the parameters at the
collapsed point. -/
theorem exists_collapsedBoundary (hC : Local.IsTarget C)
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    (hh : W ≫ headRestrict (Local.model C) = pointFrom _ ≫ unitVertices C p)
    (ht : W ≫ tailRestrict (Local.model C) =
      Canon.mapSpace.proj joinCurves S ≫ rowTrack (strictHom u))
    (l : K ⟶ S) :
    ∃ (φ₀ : forgetLast ⋙ collapsedCurves ⟶ Local.model C ⋙ ihom K)
      (W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (Local.model C ⋙ ihom K))
      (H : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        onLevels shiftLevels ⋙ (Local.model C ⋙ ihom K)),
      (Functor.whiskerLeft forgetLast collapse ≫ φ₀ =
          strictHom u ≫ constPower (Local.model C) K ∧
        W₀ ≫ headRestrict (Local.model C ⋙ ihom K) =
          pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) K ∧
        W₀ ≫ tailRestrict (Local.model C ⋙ ihom K) =
          Functor.whiskerRight Codiagonal.joinRight collapsedCurves ≫ φ₀) ∧
      (∀ m, IsStrictBoundary (strictHom u ≫ constPower (Local.model C) K)
        (Functor.whiskerLeft joinIndex collapse ≫ W₀) m
        ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) K).app
            (Local.Index.mk m (cellIndex 0 0)) ≫
          (Local.model C ⋙ ihom K).map (CircleValue.headCell m 0 0))) ∧
      cylinderStart joinCurves ≫ H = familyHom W l ∧
      cylinderStop joinCurves ≫ H = Functor.whiskerLeft joinIndex collapse ≫ W₀ ∧
      H ≫ headRestrict (Local.model C ⋙ ihom K) =
        pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) K ∧
      H ≫ tailRestrict (Local.model C ⋙ ihom K) =
        cylinderProj joinCurves ≫ familyHom W l ≫ tailRestrict (Local.model C ⋙ ihom K) ∧
      ∃ e : joinIndex ⋙ pointLines ⟶ onLevels shiftLevels ⋙ Local.model C,
        Functor.whiskerLeft joinIndex (pushout.inr _ _) ≫ W₀ =
          e ≫ constPower (onLevels shiftLevels ⋙ Local.model C) K := by
  have hF := DimensionOne.isInjectivelyFibrant_power K (Local.isInjectivelyFibrant_model hC)
  let z := unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) K
  let φ := strictHom u ≫ constPower (Local.model C) K
  have hWh : familyHom W l ≫ headRestrict (Local.model C ⋙ ihom K) = pointFrom _ ≫ z := by
    refine (familyHom_comp W (headRestrict (Local.model C)) l).symm.trans ?_
    rw [hh, show pointFrom (joinCurves ⋙ tensorRight S) ≫ unitVertices C p =
      Canon.mapSpace.proj joinCurves S ≫ pointFrom joinCurves ≫ unitVertices C p from
      (congrArg (· ≫ _) (CircleValue.pointFrom_unique _).symm).trans (Category.assoc _ _ _)]
    exact (familyHom_proj _ l).trans (Category.assoc _ _ _)
  have hWt : familyHom W l ≫ tailRestrict (Local.model C ⋙ ihom K) =
      Functor.whiskerRight Codiagonal.joinRight curves ≫ φ := by
    refine (familyHom_comp W (tailRestrict (Local.model C)) l).symm.trans ?_
    rw [ht]
    exact (familyHom_proj _ l).trans (Category.assoc _ _ _)
  obtain ⟨φ₀, W₁, H₁, hφ₀, hφπ, hW₁, hW₁t, hH₁₀, hH₁₁, hH₁h, hH₁t⟩ := exists_collapsedLift hF z
    (π := forgetPoint ≫ π ≫ constPower (Local.model C) K) (φ := φ)
    (by rw [← Category.assoc, emptyLines_strictHom hu, Category.assoc, Category.assoc])
    (familyHom W l) hWh hWt
  let c := Functor.whiskerLeft joinIndex collapse
  let i : joinIndex ⋙ pointLines ⟶ joinIndex ⋙ collapsedCurves :=
    Functor.whiskerLeft joinIndex (pushout.inr _ _)
  have : Mono i := by
    have : ∀ d, Mono (i.app d) := fun d ↦ SSet.stdSimplex.isTerminalObj₀.mono_from _
    exact NatTrans.mono_of_mono_app _
  obtain ⟨G, e, hG₀, hGh, hGt, hG₁⟩ := exists_constantPoint hC i (unitVertices C p)
    (Functor.whiskerRight Codiagonal.joinRight pointLines ≫ forgetPoint ≫ π) W₁ hW₁ (by
      rw [hW₁t, ← Category.assoc, show i ≫ Functor.whiskerRight Codiagonal.joinRight
          collapsedCurves = Functor.whiskerRight Codiagonal.joinRight pointLines ≫
            Functor.whiskerLeft forgetLast (pushout.inr _ _) from
        NatTrans.ext (funext fun d ↦
          ((pushout.inr _ _ : pointLines ⟶ collapsedCurves).naturality
            (Codiagonal.joinRight.app d)).symm), Category.assoc, hφπ, Category.assoc,
        Category.assoc])
  let W₀ := cylinderStop _ ≫ G
  let H₂ := Functor.whiskerRight c (tensorRight (Δ[1] : SSet.{0})) ≫ G
  have hct : c ≫ W₁ ≫ tailRestrict (Local.model C ⋙ ihom K) =
      familyHom W l ≫ tailRestrict (Local.model C ⋙ ihom K) := by
    rw [← Category.assoc, ← hH₁₁, Category.assoc, hH₁t, ← Category.assoc,
      CircleValue.cylinderStop_proj, Category.id_comp]
  obtain ⟨H, hH₀', hH₁', hHh', hHt'⟩ := Codiagonal.exists_headed_tail_trans hF H₁ H₂
    (fun d ↦ NatTrans.congr_app hH₁h d)
    (fun d ↦ (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app hGh d)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z.app d) (toUnit_unique _ _)))))
    (fun d ↦ (NatTrans.congr_app hH₁₁ d).trans
      ((congrArg (fun f ↦ NatTrans.app (c ≫ f) d) hG₀).symm.trans
        (SSet.hom_ext fun _ ↦ rfl)))
    (familyHom W l ≫ tailRestrict (Local.model C ⋙ ihom K))
    (fun d ↦ NatTrans.congr_app hH₁t d)
    (fun d ↦ (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app hGt d)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerRight_fst _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (NatTrans.congr_app hct d)))))))
  have hH₀ : cylinderStart joinCurves ≫ H = familyHom W l :=
    (NatTrans.ext (funext hH₀')).trans hH₁₀
  have hH₁ : cylinderStop joinCurves ≫ H = c ≫ W₀ :=
    NatTrans.ext (funext fun d ↦ (hH₁' d).trans (SSet.hom_ext fun _ ↦ rfl))
  have hHh : H ≫ headRestrict (Local.model C ⋙ ihom K) = pointFrom _ ≫ z :=
    NatTrans.ext (funext hHh')
  have hHt : H ≫ tailRestrict (Local.model C ⋙ ihom K) =
      cylinderProj joinCurves ≫ familyHom W l ≫ tailRestrict (Local.model C ⋙ ihom K) :=
    NatTrans.ext (funext hHt')
  have hW₀ : W₀ ≫ headRestrict (Local.model C ⋙ ihom K) = pointFrom _ ≫ z := by
    rw [Category.assoc, hGh, ← Category.assoc, CircleValue.pointFrom_unique (cylinderStop _ ≫ _)]
  have hW₀t : W₀ ≫ tailRestrict (Local.model C ⋙ ihom K) =
      Functor.whiskerRight Codiagonal.joinRight collapsedCurves ≫ φ₀ := by
    rw [Category.assoc, hGt, ← Category.assoc, CircleValue.cylinderStop_proj, Category.id_comp,
      hW₁t]
  refine ⟨φ₀, W₀, H, ⟨hφ₀, hW₀, hW₀t⟩, fun m ↦ ?_, hH₀, hH₁, hHh, hHt, e, hG₁⟩
  refine isStrictBoundary_of_eq φ _ z ?_ ?_ m
  · rw [← hH₁, Category.assoc, hHh, ← Category.assoc, CircleValue.pointFrom_unique
      (cylinderStop _ ≫ _)]
  · rw [← hH₁, Category.assoc, hHt, ← Category.assoc, CircleValue.cylinderStop_proj,
      Category.id_comp, hWt]

end FusionFieldTheory.Extension
