import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The action of a root subgroup on a weight vector

Let `G` be an affine group scheme with a torus `T` and let `u : 𝔾_a → G` be a root homomorphism for
the character `α`. For a vector `v` of a representation of `G`, the vector `u(z) v` is a polynomial
`∑ zⁿ vₙ` in `z`.

## Main definitions and results

* `rootCoeff`: the coefficient `vₙ`, so that `v₁` is the value at `v` of the root vector of the Lie
  algebra.
* `rootPoint_fixes_iff`: the root subgroup fixes `v` exactly if `vₙ = 0` for all `n > 0`.
* `rootCoeff_mem_weightSpace`: if `v` has the weight `ν`, then `vₙ` has the weight `ν + nα`.
* `act_rootPoint_eps`: over the dual numbers, `u(ε) v = v + ε v₁`.
* `succ_smul_rootCoeff_succ`: `(n + 1) vₙ₊₁ = (v₁)ₙ`.
* `rootPoint_fixes_of_dualNumber`: in characteristic zero, the root subgroup fixes `v` if `v₁ = 0`.
-/

universe u

open CategoryTheory TensorProduct HopfAlgebra AlgebraicGeometry.AffineGroupScheme Polynomial

noncomputable section

namespace ComplementaryLemmas.RootSubgroup

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {V : Type u}
  [AddCommGroup V] [Module k V] (ρ : Representation (convPointsFunctor k H) V)

/-- The action on `R ⊗ V` of the points with values in `R`. -/
def act (R : Type u) [CommRing R] [Algebra k R] : Points k H R →* Module.End R (R ⊗[k] V) :=
  (Units.coeHom (Module.End R (R ⊗[k] V))).comp (ρ.app (CommAlgCat.of k R)).hom

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The action commutes with changes of the ring of values. -/
lemma act_pointsMap (φ : R →ₐ[k] S) (g : Points k H R) (v : V) :
    act ρ S (pointsMap k H φ g) (1 ⊗ₜ v) = φ.toLinearMap.rTensor V (act ρ R g (1 ⊗ₜ v)) := by
  have h := congrArg (fun f => Units.val (α := Module.End S (S ⊗[k] V)) (f.hom g) (1 ⊗ₜ[k] v))
    (ρ.naturality (CommAlgCat.ofHom φ))
  refine h.trans ?_
  change (Module.End.baseChangeAlgHom φ (act ρ R g)) (1 ⊗ₜ v) = _
  simp [Module.End.baseChangeAlgHom]

variable (u : H →ₐ[k] k[X])

/-- The coefficient at `zⁿ` of `u(z) v`. -/
def rootCoeff (n : ℕ) : V →ₗ[k] V :=
  TensorProduct.lid k V ∘ₗ (lcoeff k n).rTensor V ∘ₗ
    (act ρ k[X] (rootPoint u X)).restrictScalars k ∘ₗ TensorProduct.mk k k[X] V 1

/-- The vector `u(z) v` is the sum of its terms. -/
lemma exists_expansion (v : V) : ∃ c : ℕ →₀ V,
    act ρ k[X] (rootPoint u X) (1 ⊗ₜ v) = c.sum (fun n w => (X ^ n : k[X]) ⊗ₜ w) ∧
      ∀ n, rootCoeff ρ u n v = c n := by
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left (Polynomial.basisMonomials k)
    (act ρ k[X] (rootPoint u X) (1 ⊗ₜ v))
  have hc' : act ρ k[X] (rootPoint u X) (1 ⊗ₜ v) = c.sum (fun n w => (X ^ n : k[X]) ⊗ₜ w) := by
    rw [← hc]
    simp [X_pow_eq_monomial]
  refine ⟨c, hc', fun n => ?_⟩
  simp only [rootCoeff, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.restrictScalars_apply, hc', Finsupp.sum, map_sum, LinearMap.rTensor_tmul,
    lcoeff_apply, coeff_X_pow, LinearEquiv.coe_coe, TensorProduct.lid_tmul, ite_smul, one_smul,
    zero_smul]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- The value of the action of `u(x)` at any `x`. -/
lemma act_rootPoint (x : R) (v : V) {c : ℕ →₀ V}
    (hc : act ρ k[X] (rootPoint u X) (1 ⊗ₜ v) = c.sum (fun n w => (X ^ n : k[X]) ⊗ₜ w)) :
    act ρ R (rootPoint u x) (1 ⊗ₜ v) = c.sum fun n w => (x ^ n) ⊗ₜ w := by
  have h : rootPoint u x = pointsMap k H (aeval x) (rootPoint u (X : k[X])) := by
    rw [pointsMap_rootPoint, aeval_X]
  rw [h, act_pointsMap, hc, Finsupp.sum, map_sum]
  simp [Finsupp.sum]

variable {u} {M : Type u} [AddCommGroup M] {torus : H →ₐc[k] AddMonoidAlgebra k M} {α : M}

/-- The term of degree zero is the vector itself. -/
lemma rootCoeff_zero (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k M) α u) (v : V) :
    rootCoeff ρ u 0 v = v := by
  obtain ⟨c, hc, hn⟩ := exists_expansion ρ u v
  have h := act_rootPoint ρ u (0 : k) v hc
  rw [hu.rootPoint_zero, map_one, Module.End.one_apply, Finsupp.sum] at h
  have h' := congrArg (TensorProduct.lid k V) h
  simp only [TensorProduct.lid_tmul, one_smul, map_sum, zero_pow_eq, ite_smul, zero_smul,
    Finset.sum_ite_eq'] at h'
  rw [hn, h']
  split_ifs with h0
  · rfl
  · exact Finsupp.notMem_support_iff.mp h0

/-- The root subgroup fixes a vector exactly if the terms of positive degree are zero. -/
theorem rootPoint_fixes_iff (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k M) α u) (v : V) :
    (∀ (R : Type u) [CommRing R] [Algebra k R] (x : R),
      act ρ R (rootPoint u x) (1 ⊗ₜ v) = 1 ⊗ₜ v) ↔ ∀ n, 0 < n → rootCoeff ρ u n v = 0 := by
  obtain ⟨c, hc, hn⟩ := exists_expansion ρ u v
  constructor
  · intro h n hpos
    simp [rootCoeff, h, coeff_one, hpos.ne']
  · intro h R _ _ x
    have hs : c = Finsupp.single 0 v := by
      ext n
      rcases n.eq_zero_or_pos with rfl | hpos
      · rw [← hn, rootCoeff_zero ρ hu, Finsupp.single_eq_same]
      · rw [← hn, h n hpos, Finsupp.single_eq_of_ne hpos.ne']
    rw [act_rootPoint ρ u x v hc, hs, Finsupp.sum_single_index (by simp), pow_zero]

/-- The coefficient at `zⁿ` of a multiple of `z ^ m`. -/
lemma rTensor_lcoeff_smul (A : Type u) [CommRing A] [Algebra k A] (n m : ℕ) (y : A ⊗[k] V) :
    ((lcoeff A n).restrictScalars k).rTensor V ((X ^ m : A[X]) •
      (IsScalarTower.toAlgHom k A A[X]).toLinearMap.rTensor V y) = if n = m then y else 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
      smul_tmul', smul_eq_mul, LinearMap.restrictScalars_apply, lcoeff_apply]
    rw [algebraMap_eq, coeff_mul_C, coeff_X_pow]
    split_ifs <;> simp
  | add x y hx hy =>
    rw [map_add, smul_add, map_add, hx, hy]
    split_ifs <;> simp

/-- A term of degree `m` of a polynomial in `bz` as a multiple of `z ^ m`. -/
lemma C_smul_pow_tmul {A : Type u} [CommRing A] [Algebra k A] (a b : A) (m : ℕ) (w : V) :
    (C a : A[X]) • (((C b * X) ^ m : A[X]) ⊗ₜ[k] w) =
      (X ^ m : A[X]) • (IsScalarTower.toAlgHom k A A[X]).toLinearMap.rTensor V
        ((a * b ^ m) ⊗ₜ[k] w) := by
  rw [LinearMap.rTensor_tmul, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_pow, ← C_pow,
    ← mul_assoc, ← C_mul, mul_comm]
  rfl

/-- The torus acts on the term of degree `n` of a vector of weight `ν` by `ν + nα`. -/
theorem act_torusPoint_rootCoeff (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k M) α u)
    {ν : M} {v : V} (hv : act ρ (AddMonoidAlgebra k M)
      (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k M) (AddMonoidAlgebra.of k M)) (1 ⊗ₜ v) =
        AddMonoidAlgebra.single ν 1 ⊗ₜ v) (n : ℕ) :
    act ρ (AddMonoidAlgebra k M)
      (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k M) (AddMonoidAlgebra.of k M))
        (1 ⊗ₜ rootCoeff ρ u n v) =
        AddMonoidAlgebra.single (ν + n • α) 1 ⊗ₜ rootCoeff ρ u n v := by
  obtain ⟨c, hc, hn⟩ := exists_expansion ρ u v
  let A := AddMonoidAlgebra k M
  let tA : Points k H A := torusPoint (torus : H →ₐ[k] A) (AddMonoidAlgebra.of k M)
  let j : A →ₐ[k] A[X] := IsScalarTower.toAlgHom k A A[X]
  let t : Multiplicative M →* A[X] := (j : A →* A[X]).comp (AddMonoidAlgebra.of k M)
  have ht : torusPoint (torus : H →ₐ[k] A) t = pointsMap k H j tA :=
    (pointsMap_torusPoint j _ _).symm
  have hconj := hu.conj_rootPoint t (X : A[X])
  rw [mul_inv_eq_iff_eq_mul, ht] at hconj
  have key := congrArg (fun g => act ρ A[X] g (1 ⊗ₜ v)) hconj
  simp only [map_mul, Module.End.mul_apply] at key
  rw [act_rootPoint ρ u X v hc, act_pointsMap, hv, Finsupp.sum, map_sum] at key
  have h1 (m : ℕ) : act ρ A[X] (pointsMap k H j tA) ((X ^ m : A[X]) ⊗ₜ c m) =
      (X ^ m : A[X]) • j.toLinearMap.rTensor V (act ρ A tA (1 ⊗ₜ c m)) := by
    rw [← act_pointsMap, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
  have h2 : j.toLinearMap.rTensor V ((AddMonoidAlgebra.single ν 1 : A) ⊗ₜ[k] v) =
      (C (AddMonoidAlgebra.single ν 1) : A[X]) • (1 ⊗ₜ v) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [h2, map_smul, act_rootPoint ρ u _ v hc] at key
  change _ = _ • c.sum fun n w => ((C (AddMonoidAlgebra.single α 1) * X) ^ n) ⊗ₜ[k] w at key
  have h3 (m : ℕ) : (C (AddMonoidAlgebra.single ν 1) : A[X]) •
      (((C (AddMonoidAlgebra.single α 1) * X) ^ m : A[X]) ⊗ₜ[k] c m) =
        (X ^ m : A[X]) • j.toLinearMap.rTensor V
          ((AddMonoidAlgebra.single (ν + m • α) 1 : A) ⊗ₜ[k] c m) := by
    rw [C_smul_pow_tmul, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow,
      one_mul]
  have key' := congrArg (((lcoeff A n).restrictScalars k).rTensor V) key
  simp only [h1, Finsupp.sum, Finset.smul_sum, h3, map_sum] at key'
  rw [Finset.sum_congr rfl fun m _ => rTensor_lcoeff_smul A n m _,
    Finset.sum_congr rfl fun m _ => rTensor_lcoeff_smul A n m _, Finset.sum_ite_eq,
    Finset.sum_ite_eq] at key'
  rw [hn]
  by_cases h0 : n ∈ c.support
  · rwa [if_pos h0, if_pos h0] at key'
  · rw [Finsupp.notMem_support_iff.mp h0, tmul_zero, tmul_zero, map_zero]

section Weight

variable {ι Y : Type u} [Finite ι] [AddCommGroup Y] [Module.Finite ℤ M] [Module.Finite ℤ Y]
  (G : SplitReductiveGroup k H ι M Y)

/-- The vectors of weight `μ` are those on which the universal point of the torus acts by `μ`. -/
lemma mem_weightSpace_iff {μ : M} {v : V} : v ∈ G.weightSpace ρ μ ↔
    act ρ (AddMonoidAlgebra k M) (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k M)
      (AddMonoidAlgebra.of k M)) (1 ⊗ₜ v) = AddMonoidAlgebra.single μ 1 ⊗ₜ v := by
  rw [SplitReductiveGroup.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The term of degree `n` of a vector of weight `ν` has the weight `ν + nα`. -/
theorem rootCoeff_mem_weightSpace
    (hu : IsRootHom (G.torus : H →ₐ[k] AddMonoidAlgebra k M) α u) {ν : M} {v : V}
    (hv : v ∈ G.weightSpace ρ ν) (n : ℕ) : rootCoeff ρ u n v ∈ G.weightSpace ρ (ν + n • α) :=
  (mem_weightSpace_iff ρ G).mpr
    (act_torusPoint_rootCoeff ρ hu ((mem_weightSpace_iff ρ G).mp hv) n)

/-- If no `ν + nα` with `n > 0` is a weight, the root subgroup of `α` fixes the vectors of weight
`ν`. -/
theorem rootPoint_fixes_of_weightSpace_eq_bot
    (hu : IsRootHom (G.torus : H →ₐ[k] AddMonoidAlgebra k M) α u) {ν : M} {v : V}
    (hv : v ∈ G.weightSpace ρ ν) (h : ∀ n : ℕ, 0 < n → G.weightSpace ρ (ν + n • α) = ⊥)
    (R : Type u) [CommRing R] [Algebra k R] (x : R) :
    act ρ R (rootPoint u x) (1 ⊗ₜ v) = 1 ⊗ₜ v :=
  (rootPoint_fixes_iff ρ hu v).mpr (fun n hn => by
    have hm := rootCoeff_mem_weightSpace ρ G hu hv n
    rwa [h n hn, Submodule.mem_bot] at hm) R x

end Weight

/-- Over the dual numbers, `u(ε) v = v + ε v₁`: the term of degree one is the value at `v` of the
root vector of the Lie algebra. -/
theorem act_rootPoint_eps (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k M) α u) (v : V) :
    act ρ (DualNumber R) (rootPoint u DualNumber.eps) (1 ⊗ₜ v) =
      1 ⊗ₜ v + DualNumber.eps ⊗ₜ rootCoeff ρ u 1 v := by
  obtain ⟨c, hc, hn⟩ := exists_expansion ρ u v
  obtain ⟨N, hN⟩ := c.support.exists_nat_subset_range
  have h0 : ∑ m ∈ Finset.range N, (DualNumber.eps ^ (2 + m) : DualNumber R) ⊗ₜ[k] c (2 + m) = 0 :=
    Finset.sum_eq_zero fun m _ => by
      rw [pow_add, pow_two, DualNumber.eps_mul_eps, zero_mul, zero_tmul]
  rw [act_rootPoint ρ u _ v hc, Finsupp.sum_of_support_subset (s := Finset.range (2 + N)) c
    (hN.trans (Finset.range_mono (Nat.le_add_left N 2))) _ fun _ _ => tmul_zero _ _,
    Finset.sum_range_add, h0, add_zero, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
    pow_one, ← hn, ← hn, rootCoeff_zero ρ hu]

/-- The terms of positive degree are divided powers of the root vector. -/
theorem succ_smul_rootCoeff_succ (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k M) α u)
    (n : ℕ) (v : V) : (n + 1) • rootCoeff ρ u (n + 1) v = rootCoeff ρ u n (rootCoeff ρ u 1 v) := by
  obtain ⟨c, hc, hcn⟩ := exists_expansion ρ u v
  obtain ⟨d, hd, hdn⟩ := exists_expansion ρ u (rootCoeff ρ u 1 v)
  let x : DualNumber k[X] := TrivSqZeroExt.inl X
  let f : DualNumber k[X] →ₗ[k] k :=
    lcoeff k n ∘ₗ (TrivSqZeroExt.sndHom k[X] k[X]).restrictScalars k
  have hx (m : ℕ) : f (x ^ m) = 0 := by
    simp [f, x]
  have hxe (m : ℕ) : f (DualNumber.eps * x ^ m) = if n = m then 1 else 0 := by
    simp [f, x, coeff_X_pow]
  have hxa (m : ℕ) : f ((x + DualNumber.eps) ^ m) = if n + 1 = m then (m : k) else 0 := by
    have h : f ((x + DualNumber.eps) ^ m) = if n = m - 1 then (m : k) else 0 := by
      simp [f, x, TrivSqZeroExt.snd_pow]
    rw [h]
    cases m <;> simp
  have h := congrArg (fun g => TensorProduct.lid k V (f.rTensor V (act ρ (DualNumber k[X]) g
    (1 ⊗ₜ v)))) (hu.rootPoint_add x DualNumber.eps)
  simp only [map_mul, Module.End.mul_apply, act_rootPoint_eps ρ hu, map_add] at h
  have he : act ρ (DualNumber k[X]) (rootPoint u x) (DualNumber.eps ⊗ₜ rootCoeff ρ u 1 v) =
      (DualNumber.eps : DualNumber k[X]) •
        act ρ (DualNumber k[X]) (rootPoint u x) (1 ⊗ₜ rootCoeff ρ u 1 v) := by
    rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
  rw [he, act_rootPoint ρ u x _ hd, act_rootPoint ρ u x _ hc, act_rootPoint ρ u _ _ hc] at h
  simp only [Finsupp.sum, map_sum, Finset.smul_sum, smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
    hx, hxe, hxa, TensorProduct.lid_tmul, zero_smul, ite_smul, one_smul, Finset.sum_const_zero,
    zero_add, Finset.sum_ite_eq] at h
  have hc' : (n + 1) • c (n + 1) =
      if n + 1 ∈ c.support then ((n + 1 : ℕ) : k) • c (n + 1) else 0 := by
    split_ifs with h0
    · rw [Nat.cast_smul_eq_nsmul]
    · rw [Finsupp.notMem_support_iff.mp h0, smul_zero]
  have hd' : d n = if n ∈ d.support then d n else 0 := by
    split_ifs with h0
    · rfl
    · exact Finsupp.notMem_support_iff.mp h0
  rw [hcn, hdn, hc', h, ← hd']

/-- In characteristic zero the root subgroup fixes a vector as soon as its point `u(ε)` over the
dual numbers does, that is, as soon as the root vector of the Lie algebra sends it to zero. -/
theorem rootPoint_fixes_of_dualNumber {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : Representation (convPointsFunctor k H) V) {u : H →ₐ[k] k[X]} {M : Type u} [AddCommGroup M]
    {torus : H →ₐc[k] AddMonoidAlgebra k M} {α : M}
    (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k M) α u) {v : V}
    (h : act ρ (DualNumber k) (rootPoint u DualNumber.eps) (1 ⊗ₜ v) = 1 ⊗ₜ v)
    (R : Type u) [CommRing R] [Algebra k R] (x : R) :
    act ρ R (rootPoint u x) (1 ⊗ₜ v) = 1 ⊗ₜ v := by
  rw [act_rootPoint_eps ρ hu, add_eq_left] at h
  have h1 : rootCoeff ρ u 1 v = 0 := by
    simpa using congrArg (fun y => TensorProduct.lid k V
      (((TrivSqZeroExt.sndHom k k : DualNumber k →ₗ[k] k)).rTensor V y)) h
  refine (rootPoint_fixes_iff ρ hu v).mpr (fun n hn => ?_) R x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hm := succ_smul_rootCoeff_succ ρ hu m v
  rw [h1, map_zero, ← Nat.cast_smul_eq_nsmul k, smul_eq_zero] at hm
  exact hm.resolve_left (Nat.cast_ne_zero.mpr m.succ_ne_zero)

end ComplementaryLemmas.RootSubgroup
