/-
A subquotient with compatible projections is a direct sum.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Graded subquotients

Let `B ≤ Z` be submodules of a module `W`, and let `W` have maps `u i` from and `π i` to modules
`V i` with submodules `Bs i ≤ Zs i`, such that the elements of `Z` are the finite sums of their
parts `u i (π i w)`.  Then `Z ⧸ B` is the direct sum of the modules `Zs i ⧸ Bs i`.

## Main results

* `Checks.Hochschild.bijective_toModule_subquotientMap`.
-/

noncomputable section

namespace Checks.Hochschild

variable {k ι W : Type*} [CommRing k] [DecidableEq ι] [AddCommGroup W] [Module k W]

/-- The map of subquotients that a linear map gives. -/
def subquotientMap {V : Type*} [AddCommGroup V] [Module k V] {Z B : Submodule k W}
    {Z' B' : Submodule k V} (u : V →ₗ[k] W) (hZ : ∀ v ∈ Z', u v ∈ Z) (hB : ∀ v ∈ B', u v ∈ B) :
    (Z' ⧸ B'.submoduleOf Z') →ₗ[k] (Z ⧸ B.submoduleOf Z) :=
  Submodule.mapQ _ _ (u.restrict hZ) fun v hv => hB v hv

variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- A subquotient with compatible projections is the direct sum of the subquotients of the parts. -/
theorem bijective_toModule_subquotientMap {Z B : Submodule k W} {Zs Bs : ∀ i, Submodule k (V i)}
    (u : ∀ i, V i →ₗ[k] W) (hZ : ∀ i, ∀ v ∈ Zs i, u i v ∈ Z) (hB : ∀ i, ∀ v ∈ Bs i, u i v ∈ B)
    (π : ∀ i, W →ₗ[k] V i) (hπZ : ∀ i, ∀ w ∈ Z, π i w ∈ Zs i) (hπB : ∀ i, ∀ w ∈ B, π i w ∈ Bs i)
    (hsum : ∀ w ∈ Z, ∃ s : Finset ι, ∑ i ∈ s, u i (π i w) = w)
    (hself : ∀ i, ∀ v ∈ Zs i, π i (u i v) = v)
    (hne : ∀ i j, i ≠ j → ∀ v ∈ Zs j, π i (u j v) = 0) :
    Function.Bijective
      (DirectSum.toModule k ι _ fun i => subquotientMap (u i) (hZ i) (hB i)) := by
  let q (i : ι) : (Z ⧸ B.submoduleOf Z) →ₗ[k] (Zs i ⧸ (Bs i).submoduleOf (Zs i)) :=
    subquotientMap (π i) (hπZ i) (hπB i)
  have hq (i : ι) : q i ∘ₗ (DirectSum.toModule k ι _ fun i => subquotientMap (u i) (hZ i) (hB i)) =
      DirectSum.component k ι _ i := by
    refine DirectSum.linearMap_ext k fun j => Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
    by_cases h : i = j
    · subst h
      rw [DirectSum.component.lof_self]
      exact congrArg (Submodule.mkQ _) (Subtype.ext (hself i w w.2))
    · rw [DirectSum.component.of, dif_neg (Ne.symm h)]
      exact (congrArg (Submodule.mkQ _) (Subtype.ext (hne i j h w w.2))).trans (map_zero _)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => DFinsupp.ext fun i => ?_
    exact (LinearMap.congr_fun (hq i) y).symm.trans ((congrArg (q i) hy).trans (map_zero _))
  · intro z
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨s, hs⟩ := hsum w w.2
    refine ⟨∑ i ∈ s, DirectSum.lof k ι _ i (q i (Submodule.mkQ _ w)), ?_⟩
    simp only [map_sum, DirectSum.toModule_lof]
    refine (map_sum (B.submoduleOf Z).mkQ
      (fun i => (⟨u i (π i w), hZ i _ (hπZ i w w.2)⟩ : Z)) s).symm.trans
        (congrArg (B.submoduleOf Z).mkQ (Subtype.ext ?_))
    exact (AddSubmonoidClass.coe_finsetSum _ _).trans hs

end Checks.Hochschild
