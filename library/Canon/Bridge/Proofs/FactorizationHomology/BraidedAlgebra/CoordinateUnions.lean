/-
The values inside unions of planes are carried by coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CoordinateProducts
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProjections
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ComparisonCancel
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.OrbitComparisons
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionModelMap

/-!
# Coordinates carry the values inside unions of planes

For the products read from a disk algebra, a cocone of the half plane with the identity at the
whole disc compares with the values inside one plane. Hence the values inside any number of planes,
at families and at unions, compare with the coordinates.

## Main results

* `FactorizationHomology.Bridge.exists_comparison_wholeCocone`: the comparison inside one plane.
* `FactorizationHomology.Bridge.nonempty_coordComparison_unions`: the comparison inside unions.
-/

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve Simplicial
open PrTensor PrTensor.PrOp.Fam FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open DiskFunctor HalfPlane

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k}
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  (hA : IsDiskAlgebra false false (PrOp.proj k) 𝔸)
  [MonoidalCategory A.carrier] {K : PlaneCoordinates (readFunctor (diskData 𝔸)) A.carrier}
  {B : Pr.{w, w, w+1} k} (eB : readObj (diskData 𝔸) ⟨planes 1, K.mem 1⟩ = single B)
  (hone' : (K.one ⋙ oneEval eB).IsEquivalence)

/-- At one plane the objects of given coordinates are those of one coordinate. -/
def multOneIso : K.mult 1 ≅ Pi.eval (fun _ : Fin 1 => A.carrier) 0 ⋙ K.one :=
  (K.mult 1).rightUnitor.symm ≪≫ Functor.isoWhiskerLeft _
    (((readFunctor (diskData 𝔸)).mapId ⟨planes 1, K.mem 1⟩).symm ≪≫
      eqToIso (congrArg (fun f => ((readFunctor (diskData 𝔸)).map ⟨planes 1, K.mem 1⟩
        ⟨planes 1, K.mem 1⟩).obj ⟨f⟩) planeProj_zero.symm)) ≪≫ K.projIso 0

omit [MonoidalCategory A.carrier] in
include hone' in
/-- The objects of one coordinate at one plane are an equivalence. -/
theorem isEquivalence_mult_one : (K.mult 1).IsEquivalence := by
  have : K.one.IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ K.one (oneEval eB)
      (isEquivalence_oneEval eB) hone'
  have : (Pi.eval (fun _ : Fin 1 => A.carrier) 0).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (Pi.eval (fun _ : Fin 1 => A.carrier) 0)
      (Functor.pi' fun _ => 𝟭 _)
      (NatIso.ofComponents (fun x => Pi.isoMk fun i => eqToIso (congrArg x (Subsingleton.elim i 0)))
        fun {x y} f => funext fun i => by
          obtain rfl := Subsingleton.elim i 0
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
      (Iso.refl _)).isEquivalence_functor
  exact Functor.isEquivalence_of_iso multOneIso.symm

variable [BraidedCategory A.carrier] [BalancedBraided A.carrier] (O : PlaneMultiplication K)

variable (σ : DiscCocone k A.carrier A.carrier orientation)
  (ζ : (DiscSystem.wholeFunctor k A.carrier A.carrier).obj (wholeCocone σ) ≅ 𝟭 _)

include hA eB hone' ζ in
/-- **A cocone of the half plane with the identity at the whole disc compares with the values of
the products inside one plane.** -/
theorem exists_comparison_wholeCocone (hone : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB))
    (hl : O.products.Laws) :
    Nonempty (DiscSystem.Comparison (wholeCocone σ).ops (O.products.selfOps 1)
      (DiscSystem.Map.id _) K.one) := by
  let J := unionModelMap hA K.mem
  let Q := unionProducts hA O
  have hQ := isUniversal_unionProducts hA O eB hone' hone
  have hQl := laws_unionProducts hA O hl
  have hJ : (J.functor 1).IsEquivalence := by
    have := isEquivalence_mult_one eB hone'
    have : (K.mult 1 ⋙ J.functor 1).IsEquivalence :=
      IsUniversal.isEquivalence_of_unique 0 (fun i => Subsingleton.elim i 0) (hQ 1)
    exact Functor.isEquivalence_of_comp_left (K.mult 1) (J.functor 1)
  let := (diskReadingLinear hA).preadditive (unionModel.obj 1)
  let := (diskReadingLinear hA).linear (unionModel.obj 1)
  let τ := PlaneProducts.selfCocone hQ hQl 1
  let Φ := (DiscSystem.wholeFunctor k A.carrier ((diskReading hA).obj (unionModel.obj 1))).obj τ
  have : Φ.Additive := DiscSystem.additive_wholeFunctor τ
  have : Φ.Linear k := DiscSystem.linear_wholeFunctor τ
  have : Limits.PreservesColimitsOfSize.{w, w} Φ :=
    DiscSystem.preservesColimits_wholeFunctor τ
  obtain ⟨f, -⟩ := DiscSystem.existsUnique_iso_postcomp (wholeCocone σ) ζ Φ (σ := τ) (Iso.refl _)
  let η : K.one ⋙ J.functor 1 ≅ Φ :=
    (K.one ⋙ J.functor 1).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight
        ((eqToIso (single_comp_eval_self (C := fun _ : Fin 1 => A.carrier)
            (fun _ => 𝟙_ A.carrier) 0).symm :
          𝟭 A.carrier ≅ PrTensor.single (fun _ : Fin 1 => 𝟙_ A.carrier) 0 ⋙ Pi.eval _ 0) ≪≫
          Functor.isoWhiskerRight (updateSingleIso (fun _ : Fin 1 => 𝟙_ A.carrier) 0).symm _)
        (K.one ⋙ J.functor 1) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight multOneIso.symm (J.functor 1) ≪≫
          (Q.mult 1).rightUnitor.symm ≪≫
            Functor.isoWhiskerLeft (Q.mult 1)
              (PlaneProducts.wholeMapIso (diskReading hA) unionModel 1).symm)
  let κ : DiscSystem.Comparison (wholeCocone σ).ops (Q.selfOps 1) (DiscSystem.Map.id _) Φ :=
    ((wholeCocone σ).ops.postcompComparison Φ).comp f.inv.comparison
  exact ⟨(κ.changeFunctor η).lift (O.products.transferComparison J 1)
    (Functor.FullyFaithful.ofFullyFaithful (J.functor 1))⟩

include eB hone' ζ in
/-- **The values inside unions of planes are carried by the coordinates.** -/
theorem nonempty_coordComparison_unions (hone : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB))
    (hl : O.products.Laws) (n : ℕ) :
    Nonempty (DiscSystem.Comparison (coordOps σ n) ((unionProducts hA O).selfOps n)
      (DiscSystem.Map.id _) (K.mult n ⋙ (unionModelMap hA K.mem).functor n)) := by
  obtain ⟨κ⟩ := exists_comparison_wholeCocone hA eB hone' O σ ζ hone hl
  exact ⟨(PlaneMultiplication.coordComparison κ n).comp
    (O.products.transferComparison (unionModelMap hA K.mem) n)⟩

end FactorizationHomology.Bridge

end
