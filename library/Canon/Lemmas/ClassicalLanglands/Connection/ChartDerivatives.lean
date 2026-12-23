import Canon.Lemmas.ClassicalLanglands.Connection.Curvature
import Canon.Lemmas.ClassicalLanglands.Connection.FrameConnection
import Canon.Lemmas.ClassicalLanglands.Connection.PoincareTranslation
import Canon.Lemmas.ClassicalLanglands.Connection.ProductFunctions
import Canon.Lemmas.ClassicalLanglands.Connection.TranslationDerivative

/-!
# Commuting derivatives of a family in `Pic⁰` near a point of the base

Let `N` be a rigidified family of line bundles on an abelian variety `A` with fibres in `Pic⁰`
over a reduced base `B` locally of finite type over an algebraically closed field in which two is
invertible. Near each point of `B` the family has derivatives along the lifts of an invariant
frame of `A`, and they commute: this is the existence of a connection on the universal bundle,
locally on the base.

## Main results

* `ClassicalLanglands.exists_commuting_derivatives_chart`: the derivatives.
* `ClassicalLanglands.exists_connectionAlong_chart`: the connection they give.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A]

/-- A rigidified family with fibres in `Pic⁰` has, near each point of the base, commuting
derivatives along the lifts of an invariant frame. -/
theorem exists_commuting_derivatives_chart [IsCommMonObj A] (F : InvariantFrame A)
    (h2 : IsUnit (2 : k)) [IsReduced B.left] [LocallyOfFiniteType B.hom]
    {N : (A ⊗ B).left.Modules} (hN : Scheme.Modules.IsInvertible N)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A B).left).obj N ≅
      SheafOfModules.unit B.left.ringCatSheaf))
    (hpic : HasPicZeroFibres N) (b : B.left) :
    ∃ W : B.left.Opens, IsAffineOpen W ∧ b ∈ W ∧
      ∀ {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ B), (∀ u, j.left u ∈ W) →
        ∃ a : Fin F.rank → ∀ V : (A ⊗ U).left.Opens,
            Γ((Scheme.Modules.pullback (A ◁ j).left).obj N, V) →+
              Γ((Scheme.Modules.pullback (A ◁ j).left).obj N, V),
          (∀ i, Scheme.Modules.IsDerivativeAlong (globalDerivation (F.lift U i))
              ((Scheme.Modules.pullback (A ◁ j).left).obj N) (a i)) ∧
            ∀ i l V s, a i V (a l V s) = a l V (a i V s) := by
  have hP := isPicZero_of_hasPicZeroFibres hN hzero hpic
  obtain ⟨W, hW, hbW, htr⟩ := exists_translationInvariant_chart hN hP b
  refine ⟨W, hW, hbW, fun {U} j hj => ?_⟩
  have hNU := hN.pullback (A ◁ j).left
  have hd : ∀ i, ∃ a, Scheme.Modules.IsDerivativeAlong (globalDerivation (F.lift U i))
      ((Scheme.Modules.pullback (A ◁ j).left).obj N) a := fun i => by
    obtain ⟨φ⟩ := htr j hj (F.tangent i)
    obtain ⟨a, ha, -⟩ := exists_isDerivativeAlong_of_iso_pullback_tangentTranslate (F.tangent i)
      (F.field_apply i) (F.isLiftedField_lift U i) hNU φ
    exact ⟨a, ha⟩
  choose a ha using hd
  exact ⟨a, ha, fun i l => (F.isLiftedField_lift U i).derivative_comm h2
    (IsAbelianVariety.bijective_app_snd (A := A) U ⊤).2 (F.field_apply i) (F.field_apply l)
    (F.isLiftedField_lift U l) hNU (nonempty_tensorObj_pullback_inv hN hzero hP j) (ha i) (ha l)⟩

/-- A rigidified family with fibres in `Pic⁰` has a connection along the abelian variety near each
point of the base. -/
theorem exists_connectionAlong_chart [IsCommMonObj A] (F : InvariantFrame A)
    (h2 : IsUnit (2 : k)) [IsReduced B.left] [LocallyOfFiniteType B.hom]
    {N : (A ⊗ B).left.Modules} (hN : Scheme.Modules.IsInvertible N)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A B).left).obj N ≅
      SheafOfModules.unit B.left.ringCatSheaf))
    (hpic : HasPicZeroFibres N) (b : B.left) :
    ∃ W : B.left.Opens, IsAffineOpen W ∧ b ∈ W ∧
      ∀ {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ B), (∀ u, j.left u ∈ W) →
        Nonempty (ConnectionAlong (fst A U) (snd A U)
          ((Scheme.Modules.pullback (A ◁ j).left).obj N)) := by
  obtain ⟨W, hW, hbW, hd⟩ := exists_commuting_derivatives_chart F h2 hN hzero hpic b
  refine ⟨W, hW, hbW, fun {U} j hj => ?_⟩
  obtain ⟨a, ha, hcomm⟩ := hd j hj
  exact ⟨(F.existsUnique_connection a ha hcomm).choose⟩

end ClassicalLanglands

end
