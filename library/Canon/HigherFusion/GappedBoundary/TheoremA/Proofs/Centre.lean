/-
The loops at the target of a boundary value as the centre of its endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.TargetLoops
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.TargetTranspose
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromActionInduction

/-!
# The centre from transposes and a splitting

Let `f : a ⟶ b` lie in a space whose 2-morphisms between endomorphisms of `b` have adjoints. If
transposition along a composable triple around `f` is an equivalence onto the endomorphisms `Φ`
of `f`, carries some `ε` to the identity, and endomorphisms of the source of `ε` act on the
transposes as families indexed by a split semisimple family of `Φ`, then a non-degenerate category
of loops at `b` whose action keeps the scalars is the centre of `Φ`.

* `HigherFusion.isCentreOf_of_transposes`: the comparison.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading TensorCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}
  {f : (X.homSpace a b).Obj} {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
  [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] {Φ : FinTensorCat.{0, 0, 1} ℂ}
  [HasFiniteBiproducts Φ.carrier] [RigidCategory Φ.carrier]
  (EC : EndComparisons (X.homSpace a b) f Φ.carrier) (LC : GridComparisons X b B)
  (h : (ArrowOver a b).Obj) (hh : objMap (arrowOverFst a b) h = f) (D : BoundaryTriple hX f)

/-- **The centre from transposes and a splitting.** -/
theorem isCentreOf_of_transposes (hΦ : IsFusionCat Φ) (hB : HasTrivialMugerCenter B)
    (hN : ∀ z : ℂ, (loopAction EC LC h hh hX).map (Prod.mkHom (𝟙 (𝟙_ Φ.carrier)) (z • 𝟙 (𝟙_ B))) =
      z • 𝟙 ((loopAction EC LC h hh hX).obj (𝟙_ Φ.carrier, 𝟙_ B)))
    (hb : AdmitsAdjointCells ((X.homSpace b b).cells 1))
    (L : hoCat ((X.homSpace a b).homSpace f D.r))
    (e : hoCat ((X.homSpace b b).homSpace D.p (targetArrow h)))
    (he : Nonempty ((D.transpose (witnessTargetPoint hX h hh) L).obj e ≅
      hoCat.mk ((X.homSpace a b).idHom f)))
    [(D.transpose (witnessTargetPoint hX h hh) L).IsEquivalence]
    {ι : Type} [Fintype ι] (t t' : ι → Φ.carrier) [∀ i, ExactPairing (t' i) (t i)]
    (ht : CenterInduction.IsSplitSemisimple ℂ t')
    (Te : (markedObj (isCompleteNFoldSegal_homSpace hX b b) D.p ⟶
      markedObj (isCompleteNFoldSegal_homSpace hX b b) D.p) ⥤ (ι → Φ.carrier))
    [Te.Full] [Te.Faithful]
    (hTe : ∀ (i : ι) (x : Φ.carrier), ∃ a, Nonempty ((Te.obj a) i ≅ x) ∧
      ∀ j, j ≠ i → IsZero ((Te.obj a) j))
    (act : ∀ k, Nonempty ((Bicategory.postcomposing _ _ _).obj k ⋙
        D.transposeReading (witnessTargetPoint hX h hh) L EC.realize ≅
      Te ⋙ (actionSum t).obj
        ((D.transposeReading (witnessTargetPoint hX h hh) L EC.realize).obj k))) :
    IsCentreOf B Φ := by
  have hY := isCompleteNFoldSegal_homSpace hX b b
  obtain ⟨A⟩ := exists_actionAssociator_loopAction EC LC h hh hX
  let _ := loopActionMonoidal EC LC h hh hX
  obtain ⟨R, hR, ⟨u⟩⟩ := exists_targetLoops EC LC h hh hX
  obtain ⟨J⟩ := D.nonempty_precomp_transposeReading (witnessTargetPoint hX h hh) L EC.realize e he
  obtain ⟨-, r, ⟨adj⟩⟩ := adjoints_of_admitsAdjointCells hY hb
    ((markedHom hY D.p (targetArrow h)).obj e)
  have := EC.isEquivalence
  refine isCentreOf_of_induction t t' hΦ hB (loopAction EC LC h hh hX) A hN ht adj
    (D.transposeReading (witnessTargetPoint hX h hh) L EC.realize) Te hTe
    (EC.realize.mapIso ((D.transpose (witnessTargetPoint hX h hh) L).mapIso
      ((markedHom hY D.p (targetArrow h)).asEquivalence.unitIso.app e).symm ≪≫ he.some) ≪≫
      realizeIdIso EC)
    (fun k => (act k).some) ((markedHom hY (targetArrow h) (targetArrow h)).inv ⋙ R) ?_
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ u ≪≫ J.symm

end HigherFusion

end
