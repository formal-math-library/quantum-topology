/-
The bilinear form of a weight lattice can be taken to be symmetric.
-/
import Canon.QuantumGroup.IntegrableModule
import Canon.Lemmas.Crystal.WeightLattice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Module

/-!
# Weight lattices with an inner product

Kashiwara and Saito give a weight lattice an inner product, which is symmetric; the bilinear form of
`QuantumGroup.WeightLattice` need not be.  Only the numbers `(α_i, λ)` matter, and they always come
from a symmetric form.

## Main results

* `Checks.WeightLattice.exists_symm`: a symmetric form with the same numbers `(α_i, λ)`.
* `Checks.WeightLattice.exists_weightLattice_symm`: every weight lattice has the roots, coroots and
  fundamental weights, hence the modules `V(λ)`, of one whose form is symmetric.
-/

open QuantumGroup

namespace Checks.WeightLattice

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- Rational coordinates on the weight lattice in which the `i`-th simple root is the `i`-th unit
vector. -/
theorem exists_coordinates :
    ∃ ρ : P →+ (I →₀ ℚ), ∀ i, ρ (W.root i) = Finsupp.single i 1 := by
  have := W.free
  let b := Module.Free.chooseBasis ℤ P
  let ι : P →ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ P →₀ ℚ) :=
    (Finsupp.mapRange.linearMap (Int.castAddHom ℚ).toIntLinearMap) ∘ₗ b.repr.toLinearMap
  have hι : Function.Injective ι :=
    (Finsupp.mapRange_injective _ (map_zero _) Int.cast_injective).comp b.repr.injective
  have h : LinearIndependent ℚ (ι ∘ W.root) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1
      (W.linearIndependent_root.map' ι (LinearMap.ker_eq_bot.2 hι))
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination ℚ (ι ∘ W.root)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 h)
  refine ⟨g.toAddMonoidHom.comp ι.toAddMonoidHom, fun i => ?_⟩
  have := LinearMap.congr_fun hg (Finsupp.single i 1)
  simpa using this

/-- Some symmetric form has the same value as the given one on each pair of a simple root and a
weight. -/
theorem exists_symm : ∃ f : P →+ P →+ ℚ,
    (∀ x y, f x y = f y x) ∧ ∀ i x, f (W.root i) x = W.form (W.root i) x := by
  obtain ⟨ρ, hρ⟩ := exists_coordinates W
  let F : P → P → ℚ := fun x y => (ρ x).sum fun i a => a * W.form (W.root i) y
  let S : P → P → ℚ := fun x y =>
    (ρ x).sum fun i a => (ρ y).sum fun j b => a * (b * W.form (W.root i) (W.root j))
  have hF : ∀ x x' y, F (x + x') y = F x y + F x' y := fun x x' y => by
    simp only [F, map_add]
    exact Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _
  have hF' : ∀ x y y', F x (y + y') = F x y + F x y' := fun x y y' => by
    simp only [F, map_add, mul_add, Finsupp.sum_add]
  have hSc : ∀ x y, S x y = S y x := fun x y => by
    simp only [S]
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun i _ => Finsupp.sum_congr fun j _ => ?_
    rw [W.form_root, W.form_root, W.coroot_root, W.coroot_root]
    have : (C.d j : ℚ) * (C.cartan j i : ℤ) = C.d i * (C.cartan i j : ℤ) := by
      exact_mod_cast C.symm j i
    rw [this]
    ring
  have hS : ∀ x x' y, S (x + x') y = S x y + S x' y := fun x x' y => by
    simp only [S, map_add]
    refine Finsupp.sum_add_index' (by simp) fun i a a' => ?_
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun j _ => add_mul _ _ _
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => F x y + F y x - S x y)
    fun y y' => ?_) fun x x' => AddMonoidHom.ext fun y => ?_, fun x y => ?_, fun i x => ?_⟩
  · rw [hF, hF', hSc, hS, hSc y, hSc y']
    ring
  · simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, hF, hF', hS]
    ring
  · simp only [AddMonoidHom.mk'_apply, hSc x y]
    ring
  · have h1 : F (W.root i) x = W.form (W.root i) x := by simp [F, hρ]
    have h2 : S (W.root i) x = F x (W.root i) := by
      rw [hSc]
      simp [S, F, hρ]
    simp [h1, h2]

/-- **Weight lattices with an inner product.**  For every weight lattice there is one with a
symmetric form and the same simple roots, fundamental weights and simple coroots, so that it has the
same dominant weights and the same modules `V(λ)`. -/
theorem exists_weightLattice_symm : ∃ W' : WeightLattice C P,
    (∀ x y, W'.form x y = W'.form y x) ∧ W'.root = W.root ∧ W'.fundamental = W.fundamental ∧
      W'.coroot = W.coroot ∧ ∀ (lam : P) (h : W.IsDominant lam) (h' : W'.IsDominant lam),
        IntegrableModule W' lam h' = IntegrableModule W lam h := by
  obtain ⟨f, hf, hW⟩ := exists_symm W
  exact ⟨{ W with
    form := f
    form_root_self := fun i => by rw [hW, W.form_root_self]
    coroot_eq := fun i lam => by rw [hW, hW, W.coroot_eq] }, hf, rfl, rfl, rfl, fun _ _ _ => rfl⟩

end Checks.WeightLattice
