/-
The homology of a torus with coefficients in the field with two elements.
-/
import Canon.Lemmas.SingularHomology.CircleProductRank
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.DFinsupp

/-!
# The homology of a torus with two-element coefficients

The homology in degree `m` of the torus of dimension `n` with coefficients in the field with two
elements has dimension `n.choose m`, by induction on `n` with the count for a product with a
circle; so the sum over all degrees has a basis indexed by the subsets of `Fin n`.  This is the
second factor in the invariance of the hat Heegaard Floer homology for several basepoints.

## Main results

* `FloerAnalysis.INV.finite_torusHomology_and_finrank_eq`: the Betti numbers of the torus.
* `FloerAnalysis.INV.nonempty_linearEquiv_torusHomology`: the sum over all degrees is the space
  of functions on `Fin n → Bool`.
-/

open CategoryTheory AlgebraicTopology Module
open scoped DirectSum

noncomputable section

namespace FloerAnalysis.INV

/-- The torus of dimension `n + 1` is the product of that of dimension `n` with `ℝ / ℤ`. -/
private def torusSplit (n : ℕ) : (Fin n → Circle) × UnitAddCircle ≃ₜ (Fin (n + 1) → Circle) where
  toFun p := Fin.snoc (α := fun _ : Fin (n + 1) => Circle) p.1
    (AddCircle.homeomorphCircle one_ne_zero p.2)
  invFun q :=
    (fun i => q i.castSucc, (AddCircle.homeomorphCircle one_ne_zero).symm (q (Fin.last n)))
  left_inv p := by simp
  right_inv q := by
    simp only [Homeomorph.apply_symm_apply]
    exact Fin.snoc_init_self (α := fun _ => Circle) q
  continuous_toFun := Continuous.finSnoc (A := fun _ : Fin (n + 1) => Circle) continuous_fst
    ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp continuous_snd)
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    ((AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp (continuous_apply (Fin.last n)))

/-- The homology in degree `m` of the torus of dimension `n` with coefficients in the field with
two elements has dimension `n.choose m`. -/
theorem finite_torusHomology_and_finrank_eq (n m : ℕ) :
    Module.Finite (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin n → Circle))) ∧
      finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin n → Circle))) = n.choose m :=
  match n, m with
  | n, 0 => by
    have : PathConnectedSpace Circle :=
      Function.Surjective.pathConnectedSpace Circle.exp_surjective Circle.exp.continuous
    let e := singularHomologyZeroLinearEquivOfPathConnected
      (ModuleCat.of (ZMod 2) (ZMod 2)) (Fin n → Circle)
    refine ⟨Module.Finite.equiv e.symm, ?_⟩
    exact e.finrank_eq.trans ((finrank_self (ZMod 2)).trans (Nat.choose_zero_right n).symm)
  | 0, m + 1 => by
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (m + 1)).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin 0 → Circle))) :=
      subsingleton_singularHomology_of_totallyDisconnectedSpace
        (ModuleCat.of (ZMod 2) (ZMod 2)) (Nat.succ_ne_zero m) (Fin 0 → Circle)
    exact ⟨inferInstance, by simp [finrank_zero_of_subsingleton]⟩
  | n + 1, m + 1 => by
    obtain ⟨i₁, h₁⟩ := finite_torusHomology_and_finrank_eq n (m + 1)
    obtain ⟨i₂, h₂⟩ := finite_torusHomology_and_finrank_eq n m
    have hfin := (SingularHomology.finite_homology_prod_circle_and_finrank_le
      (ModuleCat.of (ZMod 2) (ZMod 2)) (Fin n → Circle) m).1
    let e := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of (ZMod 2) (ZMod 2)) (m + 1)
      (torusSplit n)
    refine ⟨Module.Finite.equiv e, ?_⟩
    rw [← e.finrank_eq, SingularHomology.finrank_homology_prod_circle, h₁, h₂,
      Nat.choose_succ_succ, add_comm]

/-- The sum over all degrees of the homology of the torus of dimension `n` with coefficients in
the field with two elements is the space of functions on `Fin n → Bool`. -/
theorem nonempty_linearEquiv_torusHomology (n : ℕ) :
    Nonempty ((⨁ m : ℕ, ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin n → Circle))) ≃ₗ[ZMod 2]
        ((Fin n → Bool) → ZMod 2)) := by
  let b (m : ℕ) : Basis {s : Finset (Fin n) // s.card = m} (ZMod 2)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin n → Circle))) :=
    haveI := (finite_torusHomology_and_finrank_eq n m).1
    (Module.finBasisOfFinrankEq (ZMod 2) _ (finite_torusHomology_and_finrank_eq n m).2).reindex
      (Fintype.equivFinOfCardEq (by simp)).symm
  let f : (Σ m : ℕ, {s : Finset (Fin n) // s.card = m}) ≃ (Fin n → Bool) :=
    (Equiv.sigmaFiberEquiv Finset.card).trans (Fintype.equivOfCardEq (by simp))
  exact ⟨((DFinsupp.basis b).reindex f).equivFun⟩

end FloerAnalysis.INV
