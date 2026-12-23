import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomotopyTest
import Canon.Lemmas.DerivedGeometry.SingularSupport.DerivationPairing

/-!
# Classes of degree two as maps to square-zero extensions

Let `R` be semifree and `ev : H₀(R) → K` a point.  A cycle `f` of degree `-1` in the maps from the
differentials to `R`, with a vector `v` of a `K`-module `V`, gives the map of dg algebras from `R`
to `K ⊕ V[1]` over `ev` whose part in `V` is the value of `f` at the point times `v`.

## Main definitions and results

* `DerivedGeometry.FreeGenerators.pointValue`: the value of a cycle of maps at the point;
* `DerivedGeometry.FreeGenerators.shiftMap`: the map of a combination of cycles;
* `DerivedGeometry.FreeGenerators.shiftMap_apply`: its values.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt CommDGAlgCat DerivedGeometry.DG DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  {K : Type u} [CommRing K] [Algebra k K] (ev : R.zeroHomology →ₐ[k] K)

/-- Evaluation of the part of degree zero at the point. -/
abbrev pointEval : R.obj.carrier →ₐ[k] K :=
  ev.comp G.classZero

/-- The value at the point of a cycle of maps out of the differentials. -/
def pointValue (f : homCycles (differentials R) (DGModule.self R.obj) (-1)) :
    R.obj.carrier →ₗ[k] K :=
  (G.pointEval ev).toLinearMap ∘ₗ (derivationOfCycle f).1

omit [Algebra ℚ k] in
theorem pointValue_apply (f : homCycles (differentials R) (DGModule.self R.obj) (-1))
    (x : R.obj.carrier) :
    G.pointValue ev f x = ev (G.classZero ((derivationOfCycle f).1 x)) :=
  rfl

variable {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V] [IsScalarTower k K V] {ι : Type*} [Fintype ι]
  (f : ι → homCycles (differentials R) (DGModule.self R.obj) (-1)) (v : ι → V)

/-- The combination of the values of cycles with vectors. -/
def combinedValue : R.obj.carrier →ₗ[k] V :=
  ∑ i, ((LinearMap.toSpanSingleton K V (v i)).restrictScalars k).comp (G.pointValue ev (f i))

omit [Algebra ℚ k] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
theorem combinedValue_apply (x : R.obj.carrier) :
    G.combinedValue ev f v x = ∑ i, G.pointValue ev (f i) x • v i := by
  simp [combinedValue]

omit [Algebra ℚ k] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
/-- It is a derivation of degree one over the point. -/
theorem isDerivationInto_combinedValue :
    IsDerivationInto (fromGround R) (G.pointEval ev) (G.combinedValue ev f v) 1 := by
  have hL : ∀ i a b, G.pointValue ev (f i) (a * b) =
      G.pointEval ev a * G.pointValue ev (f i) b + G.pointEval ev b * G.pointValue ev (f i) a :=
    fun i a b => by
      simp only [pointValue_apply, (derivationOfCycle (f i)).2.2.1, map_add, map_mul,
        G.classZero_twist, pointEval, AlgHom.comp_apply]
      ring
  refine ⟨fun m hm x hx => ?_, fun r => ?_, fun a b => ?_⟩
  · rw [combinedValue_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pointValue_apply, G.classZero_of_ne (sub_ne_zero.2 hm) ((derivationOfCycle (f i)).2.1 hx),
      map_zero, zero_smul]
  · obtain ⟨c, rfl⟩ : ∃ c : k, algebraMap k (groundAlgebra k).obj.carrier c = r := ⟨r, rfl⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, combinedValue_apply]
    refine (congrArg (c • ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (smul_zero c)
    rw [pointValue_apply, oddDerivations_one, map_zero, map_zero, zero_smul]
  · simp only [combinedValue_apply, hL, add_smul, mul_smul, Finset.sum_add_distrib,
      Finset.smul_sum]

omit [Algebra ℚ k] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
/-- It kills the boundaries. -/
theorem combinedValue_d (x : R.obj.carrier) : G.combinedValue ev f v (R.obj.d x) = 0 := by
  rw [combinedValue_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pointValue_apply, (derivationOfCycle (f i)).2.2.2, map_neg, G.classZero_d, neg_zero,
    map_zero, zero_smul]

/-- The map to `K ⊕ V[1]` of a combination of cycles. -/
def shiftMap : R ⟶ squareZeroShift k K V 1 :=
  testHom (φ := fromGround R) (ε := G.pointEval ev)
    (fun _ hn _ hx => (congrArg ev (G.classZero_of_ne hn hx)).trans (map_zero ev))
    (fun x => (congrArg ev (G.classZero_d x)).trans (map_zero ev))
    (G.isDerivationInto_combinedValue ev f v) (G.combinedValue_d ev f v)

omit [Algebra ℚ k] in
/-- The values of the map. -/
theorem shiftMap_apply (x : R.obj.carrier) :
    (G.shiftMap ev f v).hom.toAlgHom x =
      (inl (G.pointEval ev x) + inr (∑ i, G.pointValue ev (f i) x • v i) : TrivSqZeroExt K V) :=
  (testHom_apply _ _ _ _ x).trans (congrArg (fun y => inl (G.pointEval ev x) + inr y)
    (G.combinedValue_apply ev f v x))

end DerivedGeometry.FreeGenerators

end
