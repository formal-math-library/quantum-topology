import Canon.Lemmas.QuantumAffine.CategoryO.Weights
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-!
# Weights and category `O` of the Borel algebra

Frenkel and Hernandez define the weight of an element of the weight lattice by a morphism of groups
given on the fundamental weights, order the weights by products of inverse simple roots, and ask of
an object of category `O` that it be the direct sum of its weight spaces, that these have finite
dimension, and that its weights lie in finitely many sets `D(λ)`, the weights below `λ`.

## Main definitions

* `Checks.QuantumAffine.Borel.below`: the set `D(λ)`.

## Main results

* `Checks.QuantumAffine.Borel.forall_single_iff_eq_weightCharacter`: the morphism of groups.
* `Checks.QuantumAffine.Borel.x_smul_mem_weightSpace`,
  `Checks.QuantumAffine.Borel.phi_smul_mem_weightSpace`: the generators shift the weights by
  the simple roots.
* `Checks.QuantumAffine.Borel.eq_of_mem_below`: the relation on the weights is antisymmetric.
* `Checks.QuantumAffine.Borel.isCategoryO_iff`: category `O` in the form of the source.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Checks.QuantumAffine.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The map of the weight lattice to the weights is the morphism of groups that takes the
fundamental weight `ω_i` to the weight with value `q_i` at `i` and `1` at the other nodes. -/
theorem forall_single_iff_eq_weightCharacter (f : Multiplicative (I → ℤ) →* (I → ℂˣ)) :
    (∀ i j, f (.ofAdd (Pi.single i 1)) j = if i = j then q ^ C.d i else 1) ↔
      ∀ y, f (.ofAdd y) = Borel.weightCharacter C q y := by
  refine ⟨fun h y => funext fun j => ?_, fun h i j => ?_⟩
  · have hy : y = ∑ i, y i • Pi.single i (1 : ℤ) := by
      funext k
      simp [Pi.single_apply]
    conv_lhs => rw [hy, ofAdd_sum, map_prod]
    simp only [ofAdd_zsmul, map_zpow, Finset.prod_apply, Pi.pow_apply, h]
    rw [Finset.prod_eq_single j (fun i _ hi => by rw [if_neg hi, one_zpow]) (by simp), if_pos rfl]
    rfl
  · rw [h, Borel.weightCharacter]
    split_ifs with hij
    · rw [hij, Pi.single_eq_same, zpow_one, qPow]
    · rw [Pi.single_eq_of_ne' hij, zpow_zero]

variable (C q) in
/-- The simple root `α_i` as a weight. -/
noncomputable def simpleRoot (i : I) : I → ℂˣ :=
  Borel.weightCharacter C q fun j => C.cartan j i

variable (C q) in
/-- The set `D(λ)` of the weights `ω ≤ λ`, those for which `ω λ⁻¹` is a product of inverse simple
roots. -/
def below (lam : I → ℂˣ) : Set (I → ℂˣ) :=
  {ω | ω * lam⁻¹ ∈ Submonoid.closure (Set.range fun i => (simpleRoot C q i)⁻¹)}

omit [DecidableEq I] in
/-- The weights below `λ`, with exponents. -/
theorem mem_below {ω lam : I → ℂˣ} :
    ω ∈ below C q lam ↔ ∃ n : I → ℕ, ω = lam * ∏ i, (simpleRoot C q i ^ n i)⁻¹ := by
  rw [below, Set.mem_ofPred_eq, Submonoid.mem_closure_range_iff_of_fintype]
  simp only [inv_pow, mul_inv_eq_iff_eq_mul, mul_comm lam]

omit [DecidableEq I] in
/-- For `C` of finite type and `q` not a root of unity the relation `ω ≤ λ` is antisymmetric. -/
theorem eq_of_mem_below (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {ω lam : I → ℂˣ}
    (h : ω ∈ below C q lam) (h' : lam ∈ below C q ω) : ω = lam := by
  obtain ⟨n, hn⟩ := mem_below.1 h
  obtain ⟨m, hm⟩ := mem_below.1 h'
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i hi => hq (hi.of_pow (C.d_pos i).ne')
  have h0 : CategoryO.lowerWeight C q lam (n + m) = CategoryO.lowerWeight C q lam 0 := by
    rw [CategoryO.lowerWeight_zero, CategoryO.lowerWeight_eq_prod]
    conv_rhs => rw [hm, hn]
    simp only [simpleRoot, Pi.add_apply, pow_add, mul_inv, Finset.prod_mul_distrib, mul_assoc]
  have hnm : n = 0 := funext fun i =>
    (Nat.add_eq_zero_iff.1 (congrFun (CategoryO.lowerWeight_injective hC hqi lam h0) i)).1
  simp [hn, hnm]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The elements `x^±_{i,r}` of the Borel algebra shift the weights by `α_i^{±1}`. -/
theorem x_smul_mem_weightSpace {s : ℤˣ} {i : I} {r : ℤ} (h : toLoop C q (x C q s i r) ∈ borel C q)
    {ω : I → ℂˣ} {v : V} (hv : v ∈ Borel.weightSpace C q V ω) :
    (⟨_, h⟩ : borel C q) • v ∈
      Borel.weightSpace C q V (ω * simpleRoot C q i ^ (s : ℤ)) := by
  have hs : CategoryO.rootShift C q ((s : ℤ) • Pi.single i 1) = simpleRoot C q i ^ (s : ℤ) :=
    funext fun j => by
      rw [CategoryO.rootShift, C.toWeight_smul, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_comm,
        zpow_mul, _root_.QuantumAffine.ChevalleyTriples.toWeight_single_apply]
      rfl
  exact hs ▸ CategoryO.smul_mem_weightSpace (b := ⟨_, h⟩)
    (map_x_mem_adWeight (toLoop C q) s i r) hv

/-- The elements `φ^±_{i,r}` of the Borel algebra keep the weight spaces. -/
theorem phi_smul_mem_weightSpace {s : ℤˣ} {i : I} {r : ℤ}
    (h : toLoop C q (phi C q s i r) ∈ borel C q) {ω : I → ℂˣ} {v : V}
    (hv : v ∈ Borel.weightSpace C q V ω) :
    (⟨_, h⟩ : borel C q) • v ∈ Borel.weightSpace C q V ω := by
  rw [CategoryO.mem_weightSpace] at hv ⊢
  intro j
  have hc : Borel.k C q 1 j * ⟨_, h⟩ = ⟨_, h⟩ * Borel.k C q 1 j := Subtype.ext (by
    have := (map_phi_comm (CategoryO.toLoop_cHalf_one C q) 1 s j i 0 r).eq
    rwa [phi_zero] at this)
  rw [← mul_smul, hc, mul_smul, hv j, smul_comm]

/-- **Category `O`** in the form of the source. -/
theorem isCategoryO_iff [DecidableEq (I → ℂˣ)] :
    Borel.IsCategoryO C q V ↔ DirectSum.IsInternal (Borel.weightSpace C q V) ∧
      (∀ ω, Module.Finite ℂ (Borel.weightSpace C q V ω)) ∧
      ∃ S : Finset (I → ℂˣ), {ω | Borel.weightSpace C q V ω ≠ ⊥} ⊆ ⋃ lam ∈ S, below C q lam := by
  simp only [Borel.IsCategoryO, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top,
    CategoryO.iSupIndep_weightSpace, true_and, Set.subset_def, Set.mem_ofPred_eq, Set.mem_iUnion,
    exists_prop, mem_below, simpleRoot]

end Checks.QuantumAffine.Borel
