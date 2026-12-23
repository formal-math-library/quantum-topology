/-
Non-degenerate circle values are centres of the endomorphisms of boundary values.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.ActionUnit
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.BoundaryAction
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.DoubleLoops
import Canon.HigherFusion.GappedBoundary.Proofs.EndFusionValue
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitTransfer
import Canon.HigherFusion.GappedBoundary.TheoremA.Proofs.Centre
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# The circle value as a centre

A non-degenerate fusion value at the bounding circle is the Drinfeld centre of the endomorphisms of
every 1-morphism of the fully dualizable part from a unit to an object over `F(+)`. The composite
of that 1-morphism with its adjoint splits into identities of the unit, so no Morita theory of
module categories is used.

* `HigherFusion.isCentreOf_of_unitSplitting`: the comparison in a fold space.
* `HigherFusion.FusEmbedding.isCentreOf_endCategory`: the comparison for circle values.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading TensorCat HigherBord
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}
  {f : (X.homSpace a b).Obj} {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
  [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] {Φ : FinTensorCat.{0, 0, 1} ℂ}
  (EC : EndComparisons (X.homSpace a b) f Φ.carrier) (LC : GridComparisons X b B)
  (h : (ArrowOver a b).Obj) (hh : objMap (arrowOverFst a b) h = f)

/-- **The centre of the endomorphisms of an arrow out of a split source.** A non-degenerate
category of loops at `b` is the centre of the fusion category of endomorphisms of `f : a ⟶ b`
when the endomorphisms of `a` split into its identity and the 1- and 2-morphisms have adjoints. -/
theorem isCentreOf_of_unitSplitting (hΦ : IsFusionCat Φ) (hB : HasTrivialMugerCenter B)
    (hN : ∀ z : ℂ,
      (loopAction EC LC h hh hX).map (Prod.mkHom (𝟙 (𝟙_ Φ.carrier)) (z • 𝟙 (𝟙_ B))) =
      z • 𝟙 ((loopAction EC LC h hh hX).obj (𝟙_ Φ.carrier, 𝟙_ B)))
    (hf : AdmitsAdjointCells (X.cells 1))
    (hadj : ∀ x y : X.Obj, AdmitsAdjointCells ((X.homSpace x y).cells 1))
    (hS : ∀ w : (X.homSpace a a).Obj, Nonempty (UnitSplitting
      (markedObj (isCompleteNFoldSegal_homSpace hX a a) (X.idHom a))
      (markedObj (isCompleteNFoldSegal_homSpace hX a a) w))) : IsCentreOf B Φ := by
  obtain ⟨D⟩ := nonempty_boundaryTriple hX hf f
  have := hΦ.1
  have : HasFiniteBiproducts Φ.carrier := IsLocallyFinite.hasFiniteBiproducts ℂ Φ.carrier
  obtain ⟨rig⟩ := IsMultitensor.rigid (k := ℂ) (C := Φ.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Φ.carrier)
  have : MonoidalLinear ℂ Φ.carrier := IsMultitensor.monoidalLinear
  obtain ⟨io⟩ := nonempty_targetArrow_iso_id hX h
  obtain ⟨S⟩ := hS D.q
  obtain ⟨L, e, he, _, _, t, t', _, ht, Te, _, _, hTe, act⟩ :=
    D.exists_boundaryAction (witnessTargetPoint hX h hh) io EC (hadj a b) (hadj a a) S
  exact isCentreOf_of_transposes hX EC LC h hh D hΦ hB hN (hadj b b) L e he t t' ht Te hTe act

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **Circle values as centres.** A non-degenerate fusion value at the bounding circle is the
centre of the fusion category of endomorphisms of a 1-morphism of the part from a unit to an
object over `F(+)`. -/
theorem isCentreOf_endCategory {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [IsFusion ℂ B] (hcv : E.IsCircleValue F B) (hB : HasTrivialMugerCenter B)
    {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (ha : IsUnitObj E.part a)
    (hb : E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (hΦ : IsFusionCat Φ) (hEnd : E.IsEndCategory Φ.carrier f) : IsCentreOf B Φ := by
  have hD := E.isPart.2.1.2
  have hX := E.part_complete.2 (1 : ℕ)
  obtain ⟨c, hc⟩ := IsCircleValue.isLoopCategory (h := hcv) (hx := hb)
  let LC := Supplements.toGridComparisons c
  obtain ⟨EC, hEC⟩ := (FurtherNotions.EndAlgebra.isEndCategory_iff E).1 hEnd
  obtain ⟨h, hh⟩ := exists_arrowOver (n := 0 + 1) a b hX f
  exact isCentreOf_of_unitSplitting (n := 0) hX EC LC h hh hΦ hB
    (E.loopAction_map_smul_unit EC LC hEC hc h hh)
    (admitsAdjointCells_one_of_isFullyDualizable hD) (admitsAdjointCells_homSpace hD)
    (E.nonempty_unitSplitting ha)

end FusEmbedding

end HigherFusion

end
