import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.LinearFunctorsBaseChange
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.ReplacementSquares
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.StatementsAssembly

/-!
# Integral kernels and the centre from pushforward and base change

Over a commutative ring, suppose that on fibre products of perfect stacks pushforward preserves
small colimits and exterior products detect zero sheaves, and that path replacements satisfy base
change along maps of perfect stacks.  Then, as a map has the sheaves and base change of its path
replacement, integral kernels are the linear functors, naturally, and the centre of sheaves on a
perfect stack is sheaves on its loop stack (Ben-Zvi, Francis and Nadler, Theorem 4.14 and
Corollary 5.2).

## Main results

* `DerivedGeometry.Prestack.qc_fibreProduct_linearFunctors_of_pushforward`
* `DerivedGeometry.Prestack.qc_centre_eq_loops_of_pushforward`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open CartesianMonoidalCategory (fst)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  (hpd : ∀ {X Y Z : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack Z.obj ∧ IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y),
    ∃ G : underlyingQCat (qcMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
        (fibreProduct.fst (pathReplacement.proj g) f))) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom ∧
      ∀ {ι κ : Type u}
        (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
        (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X))),
        (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) →
        (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
        (∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W) →
        (∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W) →
        ∀ W, (∀ i j, Subsingleton
          ((colourMap (C := qcMonoidal hq (pathReplacement g))
              (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.fst (pathReplacement.proj g) f))).obj (m i) ⊗
            (colourMap (C := qcMonoidal hq X)
              (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.snd (pathReplacement.proj g) f))).obj (n j) ⟶ W)) →
            Limits.IsZero W)
  (hbc : ∀ {X Y Z : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack Z.obj ∧ IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y)
      {Gp : underlyingQCat (qcMonoidal hq (pathReplacement g)) ⟶
        underlyingQCat (qcMonoidal hq Y)}
      (adjp : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))) Gp)
      {Gb : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
        underlyingQCat (qcMonoidal hq X)}
      (adjb : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))) Gb),
      IsExchangeEquivalence adjp adjb
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f))
        (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)))
        (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f) ≫
          underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).hom))

include hpd hbc

/-- **Integral kernels are linear functors, naturally.** -/
theorem qc_fibreProduct_linearFunctors_of_pushforward {X Y X' : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hY : IsDerivedStack Y.obj ∧ IsPerfectQC Y)
    (hX' : IsDerivedStack X'.obj ∧ IsPerfectQC X') (f : X ⟶ Y) (g : X' ⟶ Y) :
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
        InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) ∧
      (∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
          (associativeMonoidal (qcProj X))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (qcMonoidalPullback_proj _) Φ) ∧
      ∀ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj Y)) (associativeMonoidal (qcProj X))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (qcMonoidalPullback_proj _) Φ →
        InfinityCat.IsEquivalence Φ ∧
          ∀ (X'' : Prestack k) (g' : X'' ⟶ Y) (v : X'' ⟶ X') (h : v ≫ g = g'),
            IsDerivedStack X''.obj ∧ IsPerfectQC X'' →
            ∀ Φ', IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
                (associativeMonoidal (qcProj X))
              (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g'))
              (qcMonoidalPullback (fibreProduct.fst f g'))
              (qcMonoidalPullback (fibreProduct.toPathReplacement f g'))
              (qcMonoidalPullback_proj _) Φ' →
              ∃ (S : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
                    (qcMonoidalPullback (pathReplacement.proj g)) ⟶
                  leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g')))
                    (qcMonoidalPullback (pathReplacement.proj g')))
                (κ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) :
                    SSet.{u + 1}) ⟶
                  (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g'))) :
                    SSet.{u + 1})),
                IsInducedModuleMap _ _ _ _
                    (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) S ∧
                  κ ≫ Subcomplex.ι _ =
                    Subcomplex.ι _ ≫ qcMonoidalPullback (fibreProduct.mapRight f v h) ∧
                  CommutesWithPostcomposition S κ Φ Φ' := by
  let hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  exact qc_fibreProduct_linearFunctors_of_baseChange hq hmod
    (fun hA hB hC a b => let ⟨G, ⟨adj⟩, hG, _⟩ := hpd hA hB hC a b; ⟨G, adj, hG⟩)
    (fun hA hB hC a b => let ⟨_, _, _, hdet⟩ := hpd hA hB hC a b; hdet)
    (fun {A B C} hA hB hC a b {_} adjf {_} adjc =>
      have hU : IsDerivedStack (pathReplacement b).obj ∧ IsPerfectQC (pathReplacement b) :=
        ⟨isDerivedStack_fibreProduct (𝟙 B) b hB.1 hC.1 hB.1,
          isPerfectQC_pathReplacement hq (preservesColimitsInEachVariable_qc hq hmod) b hC.2 hB.2.1⟩
      isExchangeEquivalence_qc_fibreProduct hq hmod a b hA.2 hB.2 hC.2
        (isPerfectQC_fibreProduct_of_pushforward hq hpd hU hB hA _ a)
        (hbc hU hB hA (pathReplacement.proj b) a) adjf adjc)
    hX hY hX' f g

/-- **The centre of sheaves on a perfect stack is sheaves on its loop stack.** -/
theorem qc_centre_eq_loops_of_pushforward {X : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    InfinityCat.IsEnvelopingAlgebra.{u} (associativeMonoidal (qcProj (point k)))
        (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (qcMonoidalPullback (toPoint X))
        (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)))
        (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X)))
        (qcMonoidalPullback (diagonalOverGround X)) ∧
      InfinityCat.IsEquivalence
        (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) ∧
      ∃ (e : (deltaUnderlying 1 (associativeMonoidal (qcProj (loopStack X))) : SSet.{u + 1}) ⟶
          (relativeCentre.{u} (associativeMonoidal (qcProj X))
              (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (qcMonoidalPullback (diagonalOverGround X)) : SSet.{u + 1}))
        (Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (loopStack X))) : SSet.{u + 1}) ⟶
          (cocontinuousLinearFunctors.{u}
              (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
              (qcMonoidalPullback (diagonalOverGround X)))
            (leftModuleOfFunctor.toAlgebra
                (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
              (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))) : SSet.{u + 1}))
        (S : leftModuleOfFunctor
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X))) ⟶
          leftModuleOfFunctor (associativeMonoidal (qcProj X))
            (qcMonoidalPullback (diagonalOverGround X))),
        InfinityCat.IsEquivalence e ∧
          IsIntegralTransform (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (associativeMonoidal (qcProj X)) (qcMonoidalPullback (diagonalOverGround X))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))
            (qcMonoidalPullback (fibreProduct.fst (diagonalOverGround X) (diagonalOverGround X)))
            (qcMonoidalPullback
              (fibreProduct.toPathReplacement (diagonalOverGround X) (diagonalOverGround X)))
            (qcMonoidalPullback_proj _) Φ ∧
          IsInducedModuleMap _ _ _ _
            (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) S ∧
          e ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S :=
  qc_centre_eq_loops_of_perfect_square
    (fun hA hB hC f g => (qc_fibreProduct_relativeTensor_of_pushforward hq hpd hbc
      hA hB hC f g).2)
    (point.isPerfectQC k
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj)
    (fun hA => isPerfectQC_fibreProduct_of_pushforward hq hpd hA
      ⟨point.isDerivedStack k, point.isPerfectQC k
        isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj⟩ hA _ _)
    (fun hA hB hC f g =>
      let h := qc_fibreProduct_linearFunctors_of_pushforward hq hpd hbc hA hB hC f g
      ⟨h.2.1, fun Φ hΦ => (h.2.2 Φ hΦ).1⟩)
    hX

end DerivedGeometry.Prestack
