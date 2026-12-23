import Canon.ChainFactorization.ModuleEnvelope
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.FurtherNotions.LittleCubes.InertSmash

/-!
# Inert edges and smash products

## Main definitions and results

* `FieldTheoryResults.DefectTriple.isInertEdge_smashProj`: the smash product of inert edges is inert.
* `FieldTheoryResults.DefectTriple.isInertEdgeOver_σ`: degenerate edges are inert.
* `ChainFactorization.pointOne`: the point over `⟨1⟩`.
* `ChainFactorization.smashProj_pointOne`, `ChainFactorization.smashProj_const_one`: the smash
  product
  with it changes nothing.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {M O : SSet.{u}}

/-- The smash product of two inert edges is inert. -/
theorem isInertEdge_smashProj (r : M ⟶ NFin.{u}) (o : O ⟶ NFin.{u})
    (e : M _⦋1⦌) (e' : O _⦋1⦌) (he : NFin.IsInertEdge (r.app _ e))
    (he' : NFin.IsInertEdge (o.app _ e')) :
    NFin.IsInertEdge ((smashProj r o).app _ (e, e')) := by
  let a : ComposableArrows FinPtd.{u} 1 := r.app _ e
  let b : ComposableArrows FinPtd.{u} 1 := o.app _ e'
  let f : ((a.left, b.left) : FinPtd.{u} × FinPtd.{u}) ⟶ (a.right, b.right) := (a.hom, b.hom)
  exact FurtherNotions.SingleCube.isInert_smash f he he'

/-- Degenerate edges of pointed finite sets are inert. -/
theorem isInertEdge_σ (x : NFin.{u} _⦋0⦌) : NFin.IsInertEdge (NFin.{u}.σ 0 x) := by
  have h : ComposableArrows.hom (NFin.{u}.σ 0 x) = 𝟙 _ := x.map_id _
  rw [NFin.IsInertEdge, h]
  exact fun j => ⟨j, rfl, fun i hi => Option.some.inj hi⟩

/-- Degenerate edges are inert. -/
theorem isInertEdgeOver_σ {r : M ⟶ NFin.{u}} (hr : InnerFibration r) (x : M _⦋0⦌) :
    IsInertEdgeOver r (M.σ 0 x) :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  ⟨(congrArg NFin.IsInertEdge (σ_naturality_apply r 0 x)).mpr (isInertEdge_σ _),
    isCoCartesianEdge_σ hr x⟩

end FieldTheoryResults.DefectTriple

namespace ChainFactorization

/-- The point over the pointed set `⟨1⟩`. -/
abbrev pointOne : Δ[0] ⟶ NFin.{u} :=
  SSet.const (NFin.pt 1)

/-- The smash product with `⟨1⟩` changes nothing. -/
theorem smashProj_pointOne {D : SSet.{u}} (p : D ⟶ NFin.{u}) :
    smashProj pointOne p = snd _ _ ≫ p := by
  ext Δ ⟨c, x⟩
  change Functor.prod' ((Functor.const _).obj (FinPtd.of.{u} 1))
    (p.app Δ x : ComposableArrows FinPtd.{u} Δ.unop.len) ⋙ FinPtd.smash = p.app Δ x
  let α : ComposableArrows FinPtd.{u} Δ.unop.len := p.app Δ x
  refine CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (one_mul (α.obj i).card))
    fun i j h => ?_
  exact FinPtd.smash_map_one (α.map h)

/-- The edge of the point is inert. -/
theorem isInertEdgeOver_pointOne (e : (Δ[0] : SSet.{u}) _⦋1⦌) : IsInertEdgeOver pointOne e := by
  have : Subsingleton ((Δ[0] : SSet.{u}) _⦋1⦌) := stdSimplex.objEquiv.injective.subsingleton
  have := HomInitial.quasicategory_point.{u}
  rw [← Subsingleton.elim ((Δ[0] : SSet.{u}).σ 0 ((Δ[0] : SSet.{u}).δ 0 e)) e]
  exact FieldTheoryResults.DefectTriple.isInertEdgeOver_σ (innerFibration_of_quasicategory_nerve pointOne) _

/-- An object over `⟨1⟩` is a map of ∞-operads out of the point. -/
theorem isOperadMap_const {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InnerFibration q) {a : V _⦋0⦌}
    (ha : q.app _ a = NFin.pt 1) : IsOperadMap pointOne q (SSet.const a) := by
  refine ⟨by rw [const_comp, ha], fun e _ => ?_⟩
  rw [const_app_one]
  exact FieldTheoryResults.DefectTriple.isInertEdgeOver_σ hq a

/-- Smashing with `⟨1⟩` on the right changes no pointed map. -/
theorem smash_map_one_right {a b : FinPtd.{u}} (f : a ⟶ b) :
    FinPtd.smash.map ((f, 𝟙 (FinPtd.of.{u} 1)) : (a, FinPtd.of.{u} 1) ⟶ (b, FinPtd.of.{u} 1)) =
      eqToHom (show FinPtd.smash.obj (a, FinPtd.of.{u} 1) = a from ULift.ext _ _ (mul_one a.card)) ≫
        f ≫ eqToHom (show b = FinPtd.smash.obj (b, FinPtd.of.{u} 1) from
          (ULift.ext _ _ (mul_one b.card)).symm) := by
  funext i
  have hi : (finProdFinEquiv.symm i).1 = Fin.cast (mul_one a.card) i :=
    Fin.ext (Nat.div_one _)
  refine Eq.trans ?_ ((congrArg (Option.bind · _) (FinPtd.eqToHom_apply _ i)).trans
    (Option.bind_some _ _)).symm
  change (f (finProdFinEquiv.symm i).1).bind (fun x =>
      (some (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)) =
    (f (Fin.cast (mul_one a.card) i)).bind _
  rw [hi]
  cases f (Fin.cast (mul_one a.card) i) with
  | none => rfl
  | some y =>
    refine Eq.trans ?_ (Eq.trans (Option.bind_some _ _) (FinPtd.eqToHom_apply _ _)).symm
    refine congrArg some (Fin.ext ?_)
    have := (finProdFinEquiv.symm i).2
    simp [finProdFinEquiv, Fin.eq_zero]
    exact one_mul _

/-- The smash product with `⟨1⟩` on the right changes nothing. -/
theorem smashProj_const_one {C D : SSet.{u}} (r : C ⟶ NFin.{u}) :
    smashProj r (SSet.const (NFin.pt 1) : D ⟶ _) = fst _ _ ≫ r := by
  ext Δ ⟨x, c⟩
  change Functor.prod' (r.app Δ x : ComposableArrows FinPtd.{u} Δ.unop.len)
    ((Functor.const _).obj (FinPtd.of.{u} 1)) ⋙ FinPtd.smash = r.app Δ x
  let α : ComposableArrows FinPtd.{u} Δ.unop.len := r.app Δ x
  refine CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (mul_one (α.obj i).card))
    fun i j h => ?_
  exact smash_map_one_right (α.map h)

end ChainFactorization
