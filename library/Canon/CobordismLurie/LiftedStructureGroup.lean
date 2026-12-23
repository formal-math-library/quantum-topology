import Canon.CobordismLurie.LiftedTangential
import Canon.Lemmas.CobordismGeneral.Semilinear
import Canon.Topology.ClassifyingReduction

/-!
# Homotopy fixed points of a structure group for targets in any universe

A continuous homomorphism `χ : G → O(n)` lets `G` act on the lifted fibrewise bounded framed
theories. For a classifying pair the functors out of a completion of the structured bordisms map
to the homotopy fixed points of `G`.

## Main definitions

* `CobordismLurie.liftedFibCompHom C χ`: the action of `G` on the framed theories.
* `CobordismLurie.liftedTheoriesToFixedPointsAlong`: restriction along the frames and pullback
  along the bundle, whose weakly contractible total space is `EG`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord

namespace CobordismLurie

variable {n : ℕ}

/-- The action of a topological group `G` on the space of lifted fibrewise bounded framed
theories through `χ : G → O(n)` and the action of `O(n)` on the framings.

See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: G acts by its lifted singular simplicial group, a simplex g as the simplex χ ∘ g of orthogonal matrices does; C∼ is replaced by the space of framed theories on the uncompleted bordisms; C is any Γ-object, as the action needs no duals. -/
noncomputable abbrev liftedFibCompHom (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core :=
  letI := liftedFibFramedAction n C
  Mod.scalarRestriction
    (liftSSet.map.{w} (extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ)))) _

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The map `Z ↦ Z (pt₊)` on the bordism category `B`, into the homotopy fixed points
`Map_G(EG, F)` of `G` on the space `F` of framed theories: the map `k` from the lifted fibrewise
bounded `(X, E)`-bordisms exhibits `B` as a completion of them, or, before completion, as these
up to levelwise weak equivalence, and `(X, E, P)` is a classifying pair of `χ`, so that the
weakly contractible total space `P` is `EG`. A functor out of `B` is restricted along `k` and
the frames (`liftedEvalFramesAlong`) and pulled back along `φ` to `P`.

See more: lurie-classification-tft-cobordism-hypothesis p.47
See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the map of Remark 2.4.19 and the proof of 2.4.26 alone (restrict to frames, pull back to P), no equivalence asserted, so C is any Γ-object; EG := P, weakly contractible (not asked CW), lifted singular complexes; C∼ is the space of framed theories, G via χ; B any completion or uncompleted; on objects -/
noncomputable def liftedTheoriesToFixedPointsAlong {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {P : Type} [TopologicalSpace P]
    [MulAction G P] [ContinuousSMul G P]
    {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedFibCompHom C χ
    (symmMonoidalFun B C).core ⟶
      (equivariantHom (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))
        (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core).toSSet :=
  letI := liftedFibCompHom C χ
  liftedEvalFramesAlong n E k hk C ≫
    CobordismGeneral.restrictAlong
      (φ := liftSSet.map.{w} (extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ))))
      (liftSSet.map.{w} (extSing.map ⟨φ, hφ.2.2.1⟩))
      (fun _ g p => congrArg ULift.up
        (ContinuousMap.ext fun s => hφ.2.2.2.2
          ((ULift.down g : C(_, G)) s) ((ULift.down p : C(_, P)) s)))
      (fun _ _ _ => rfl)

end CobordismLurie
