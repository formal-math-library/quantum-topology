/-
Weights without a block have only zero modules.
-/
import Canon.Bridge.Proofs.KacMoody.GradedAction
import Canon.Bridge.Proofs.Stendhal.GeneralWeights
import Mathlib.CategoryTheory.PUnit

/-!
# Weights without a block

The category of graded modules of a weight whose modules are all zero is equivalent to the
category with one morphism, and a module of a weight that no block has is zero.

## Main statements

* `PresentedBicategory.FunctorModel.GradedLift.nonempty_equivalence_discretePUnit`
* `Canon.Stendhal.Components.subsingleton_of_forall_ne`
* `Canon.Stendhal.Components.nonempty_equivalence_discretePUnit_of_forall_ne`
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace PresentedBicategory.FunctorModel.GradedLift

universe u₁ u₂ u₃ u₄ v

variable {k : Type u₄} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {X : Type u₁}
  {L : Type u₂} {G : Type u₃} {dom cod : G → List L}
  {E : FunctorModel k dom cod (ModuleCat.{v} B)} {act : L → X → X} {reg : G → X} {gdeg : G → ℤ}
  (S : E.GradedLift act reg gdeg) {x : X}

/-- A category of zero modules with an object is equivalent to the category with one morphism. -/
theorem nonempty_equivalence_discretePUnit (hz : ∀ M : S.Modules x, Subsingleton M.module)
    (M₀ : S.Modules x) : Nonempty (S.Modules x ≌ Discrete PUnit.{1}) := by
  have hHom : ∀ M N : S.Modules x, Subsingleton (M ⟶ N) := fun M N =>
    ⟨fun f g => Modules.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun m =>
      (hz N).elim _ _))⟩
  let iso : ∀ M : S.Modules x, M ≅ M₀ := fun M =>
    { hom := (0 : M ⟶ M₀)
      inv := (0 : M₀ ⟶ M)
      hom_inv_id := (hHom M M).elim _ _
      inv_hom_id := (hHom M₀ M₀).elim _ _ }
  exact ⟨CategoryTheory.Equivalence.mk (Functor.star (S.Modules x)) (Functor.fromPUnit M₀)
    (NatIso.ofComponents iso fun _ => (hHom _ _).elim _ _)
    (Functor.punitExt _ _)⟩

end PresentedBicategory.FunctorModel.GradedLift

namespace Canon.Stendhal.Components

universe u v w

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X] {α : I → X} {Λ : X}

/-- The weight of the block of a content written as a multiset. -/
theorem generalWeight_contentBlock_toFinsupp [DecidableEq I] (ν : Multiset I) :
    generalWeight α Λ (contentBlock (Multiset.toFinsupp ν)) = Λ - (ν.map α).sum := by
  rw [generalWeight_contentBlock]
  refine congrArg (Λ - ·) ?_
  conv_rhs => rw [← Multiset.toFinsupp_toMultiset ν, Finsupp.toMultiset_apply]
  rw [← Multiset.coe_mapAddMonoidHom, ← Multiset.coe_sumAddMonoidHom, map_finsuppSum,
    map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [map_nsmul, map_nsmul, Multiset.coe_mapAddMonoidHom, Multiset.map_singleton,
    Multiset.coe_sumAddMonoidHom, Multiset.sum_singleton, natCast_zsmul]

/-- A module of a weight that no block has is zero. -/
theorem subsingleton_of_forall_ne {M : ModuleCat.{max u v} (Components P lam)} {μ : X}
    (hμ : ∀ ν : I →₀ ℕ, generalWeight α Λ (contentBlock ν) ≠ μ)
    {y : I →₀ ℤ} (hy : generalWeight α Λ y = μ) (hM : ∀ m : M, blockIdem P lam y • m = m) :
    Subsingleton M := by
  refine ⟨fun m m' => ?_⟩
  rw [← hM m, ← hM m', blockIdem_eq_zero (P := P) (lam := lam)
    (fun ν h => hμ ν (h.symm ▸ hy)), zero_smul, zero_smul]

variable {L : Type*} {G : Type*} {dom cod : G → List L}
  {E : PresentedBicategory.FunctorModel k dom cod (ModuleCat.{max u v} (Components P lam))}
  {act : L → X → X} {reg : G → X} {gdeg : G → ℤ} {S : E.GradedLift act reg gdeg}

/-- When the graded modules are those of the weights, the category of a weight without a block
has one morphism up to equivalence. -/
theorem nonempty_equivalence_discretePUnit_of_forall_ne
    (hS : ∀ x M Pc, S.IsGraded x M Pc ↔ IsWeightGraded P lam α Λ x M Pc) {μ : X}
    (hμ : ∀ ν : Multiset I, Λ - (ν.map α).sum ≠ μ) :
    Nonempty (S.Modules μ ≌ Discrete PUnit.{1}) := by
  classical
  have hne : ∀ ν : I →₀ ℕ, generalWeight α Λ (contentBlock ν) ≠ μ := fun ν h => by
    rw [← Finsupp.toMultiset_toFinsupp ν, generalWeight_contentBlock_toFinsupp] at h
    exact hμ _ h
  have hz : Subsingleton (ModuleCat.of (Components P lam) PUnit.{max u v + 1}) :=
    inferInstanceAs (Subsingleton PUnit)
  refine S.nonempty_equivalence_discretePUnit (fun M => ?_)
    ⟨ModuleCat.of (Components P lam) PUnit.{max u v + 1}, fun _ => ⊤, (hS _ _ _).2
      { inWeight := Or.inl hz
        finite := Module.Finite.of_finite
        iSup_eq_top := iSup_const
        indep := fun _ => disjoint_iff.2 (Subsingleton.elim _ _)
        smul_mem := fun _ _ => Submodule.mem_top }⟩
  rcases ((hS _ _ _).1 M.isGraded).inWeight with h | ⟨y, hy, hM⟩
  · exact h
  · exact subsingleton_of_forall_ne hne hy hM

end Canon.Stendhal.Components

end
