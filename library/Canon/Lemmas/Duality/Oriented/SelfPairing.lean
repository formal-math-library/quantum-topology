/-
The intersection form of a compact oriented topological manifold and open decompositions of it.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Duality.Oriented.PairingCohomology
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Basis
import Canon.Lemmas.Duality.Oriented.SelfPairing.Basic

/-!
# The intersection form of a compact manifold

Let `M` be a compact Hausdorff manifold of dimension `n = k + k`, `k` positive, with an
orientation `O` on chains.  The cup pairing makes the rational cohomology of degree `k` a space
of finite dimension with a nondegenerate form, symmetric when `k` is even.

For an open `U` the classes of the cocycles with compact support in `U` form the subspace
`classesIn U`.  A class orthogonal to it is zero on `U`.  If `U` and `U'` are open and every
class which is zero on both is zero near the rest of `M`, then the orthogonal of
`classesIn U ⊔ classesIn U'` is contained in that subspace, and for disjoint `U`, `U'` the two
parts are orthogonal: this is the linear algebra behind the additivity of the signature.

## Main results

* `AlgebraicTopology.Oriented.selfPairing`: the form on `H^k(M; ℚ)`.
* `AlgebraicTopology.Oriented.selfPairing_nondegenerate`, `finiteDimensional_middle`.
* `AlgebraicTopology.Oriented.mem_coboundariesOn_of_orthogonal`.
* `AlgebraicTopology.Oriented.orthogonal_classesIn_le`.
-/

open Set Submodule

noncomputable section

namespace AlgebraicTopology

section Classes

variable {M : Type} [TopologicalSpace M]

/-- The classes of the cocycles with compact support in the set `U`. -/
def classesIn (U : Set M) (k : ℕ) : Submodule ℚ (singularCohomologyB ℚ M ℚ k) :=
  ((compactSupportCocycles U k).submoduleOf (singularCocyclesB ℚ M ℚ k)).map
    ((singularCoboundariesB ℚ M ℚ k).submoduleOf (singularCocyclesB ℚ M ℚ k)).mkQ

/-- The class of a cocycle with compact support in `U` lies in `classesIn U`. -/
theorem mk_mem_classesIn {U : Set M} {k : ℕ} {φ : singularCochain M ℚ k}
    (hφ : φ ∈ compactSupportCocycles U k) :
    cocycleClass (show φ ∈ singularCocyclesB ℚ M ℚ k from hφ.2) ∈ classesIn U k :=
  ⟨⟨φ, hφ.2⟩, hφ, rfl⟩

/-- A member of `classesIn U` is the class of a cocycle with compact support in `U`. -/
theorem exists_mk_eq_of_mem_classesIn {U : Set M} {k : ℕ} {x : singularCohomologyB ℚ M ℚ k}
    (hx : x ∈ classesIn U k) :
    ∃ (φ : singularCochain M ℚ k) (hφ : φ ∈ compactSupportCocycles U k),
      x = cocycleClass (show φ ∈ singularCocyclesB ℚ M ℚ k from hφ.2) := by
  obtain ⟨φ, hφ, rfl⟩ := hx
  exact ⟨φ.1, hφ, rfl⟩

/-- A larger set has more classes. -/
theorem classesIn_mono {U U' : Set M} (h : U ⊆ U') (k : ℕ) : classesIn U k ≤ classesIn U' k :=
  Submodule.map_mono fun _ hφ => compactSupportCocycles_mono h k hφ

/-- A cocycle which is a coboundary on two open sets and near their complement is, up to a
coboundary, the sum of cocycles with compact support in the two sets. -/
theorem mk_mem_classesIn_sup [T2Space M] [CompactSpace M] {m : ℕ} {U U' N : Set M}
    (hU : IsOpen U) (hU' : IsOpen U') (hN : IsOpen N) (hcov : U ∪ U' ∪ N = univ)
    (hdisj : Disjoint U U') {b : singularCochain M ℚ (m + 1)}
    (hb : b ∈ singularCocyclesB ℚ M ℚ (m + 1)) (hbN : b ∈ coboundariesOn N (m + 1)) :
    cocycleClass hb ∈
      classesIn U (m + 1) ⊔ classesIn U' (m + 1) := by
  obtain ⟨η, hη⟩ := mem_coboundariesOn_succ.1 hbN
  set φ := b - singularCoboundary ℚ M ℚ m η with hφ
  have hφc : φ ∈ compactSupportCocycles (U ∪ U') (m + 1) := by
    refine ⟨⟨Nᶜ, hN.isClosed_compl.isCompact, fun x hx => ?_, by rwa [compl_compl]⟩, ?_⟩
    · rcases (hcov.symm ▸ mem_univ x : x ∈ U ∪ U' ∪ N) with h | h
      exacts [h, absurd h hx]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, map_sub, singularCoboundary_sq_apply, sub_zero]
      exact hb
  obtain ⟨φU, hφU, φV, hφV, hsum, hδ⟩ :=
    exists_add_coboundary_mem_compactSupportCochains_inter hU hU' hφc
  have h0 : singularCoboundary ℚ M ℚ (m + 1) φU = 0 := by
    obtain ⟨K, -, hK, hv⟩ := hδ
    rw [hdisj.inter_eq, subset_empty_iff] at hK
    rw [hK, compl_empty] at hv
    exact isVanishingOn_univ_iff.1 hv
  have h0' : singularCoboundary ℚ M ℚ (m + 1) φV = 0 := by
    have h := (mem_compactSupportCocycles.1 hφc).2
    rwa [← hsum, map_add, h0, zero_add] at h
  refine Submodule.mem_sup.2 ⟨_, mk_mem_classesIn ⟨hφU, h0⟩, _, mk_mem_classesIn ⟨hφV, h0'⟩, ?_⟩
  unfold cocycleClass
  refine (Submodule.Quotient.mk_add _).symm.trans ((Submodule.Quotient.eq _).2 ?_)
  change φU + φV - b ∈ singularCoboundariesB ℚ M ℚ (m + 1)
  rw [hsum, hφ, sub_right_comm, sub_self, zero_sub]
  exact Submodule.neg_mem _ ⟨η, rfl⟩

end Classes

namespace Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
  {O : singularChain M n → M → Prop} {k : ℕ}

/-- In an even degree the form is symmetric. -/
theorem selfPairing_isSymm (hO : IsOrientation O) (hk : k + k = n) (he : Even k) :
    (selfPairing hO hk).IsSymm := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO isCompact_univ
  have hv : ∀ χ : singularCochain M ℚ k, IsVanishingOn χ (univ : Set M)ᶜ := fun χ => by
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  rw [selfPairing_mk_eq hO hk hφ hψ isCompact_univ (hv ψ) hz,
    selfPairing_mk_eq hO hk hψ hφ isCompact_univ (hv φ) hz]
  subst hk
  have hdz : singularChainBoundary M (k + k) z = 0 := by
    have h : singularChainBoundary M (k + k) z ∈ singularChainsIn M (univ : Set M)ᶜ (k + k - 1) :=
      hz.1
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) h h
  have hflip : (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ :=
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a
  have hc := cochainCup_sub_mem_singularCoboundaries (R := ℚ) (LinearMap.mul ℚ ℚ) hφ hψ
  rw [hflip, (he.mul_right k).neg_one_pow, one_smul] at hc
  rw [← coboundariesOn_univ] at hc
  exact sub_eq_zero.1 ((linearCombination_sub_cochain _ _ _).symm.trans
    (linearCombination_eq_zero_of_mem_coboundariesOn hc
      ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hdz))

/-- The form is nondegenerate. -/
theorem selfPairing_nondegenerate (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) : (selfPairing hO hk).Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (selfPairing_isSymm hO hk he).isRefl).2
    fun _ hx => eq_zero_of_selfPairing hO hn hk hx

/-- A cocycle orthogonal to the classes with compact support in the open set `U` is a coboundary
on `U`. -/
theorem mem_coboundariesOn_of_orthogonal (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    {U : Set M} (hU : IsOpen U) {b : singularCochain M ℚ k}
    (hb : b ∈ singularCocyclesB ℚ M ℚ k)
    (h : ∀ y ∈ classesIn U k, selfPairing hO hk (cocycleClass hb) y = 0) :
    b ∈ coboundariesOn U k := by
  have hb' : b ∈ cocyclesOn (univ : Set M) k := by rw [cocyclesOn_univ]; exact hb
  refine (isPoincareDualityOn_of_isOpen hO hn hU).mem_coboundariesOn
    (cocyclesOn_anti (subset_univ U) k hb') fun q hq φ hφ => ?_
  obtain rfl : q = k := by omega
  rw [cupPairing_eq_of_subset hO hk hU isOpen_univ (subset_univ U) hb' hφ]
  exact h _ (mk_mem_classesIn hφ)

/-- Classes supported in disjoint open sets are orthogonal. -/
theorem selfPairing_eq_zero_of_disjoint (hO : IsOrientation O) (hk : k + k = n) {U U' : Set M}
    (hU' : IsOpen U') (hdisj : Disjoint U U') {x y : singularCohomologyB ℚ M ℚ k}
    (hx : x ∈ classesIn U k) (hy : y ∈ classesIn U' k) : selfPairing hO hk x y = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk_eq_of_mem_classesIn hy
  rw [selfPairing_mk, ← cupPairing_eq_of_subset hO hk hU' isOpen_univ (subset_univ U')
    (by rw [cocyclesOn_univ]; exact hφ.2) hψ]
  refine cupPairing_eq_zero_of_mem_coboundariesOn hO hU' hk
    (mem_coboundariesOn_of_isVanishingOn ?_) hψ
  obtain ⟨K, -, hKU, hφK⟩ := hφ.1
  exact hφK.mono fun x hx hxK => hdisj.ne_of_mem (hKU hxK) hx rfl

/-- **The orthogonal of the classes supported in two open sets.**  If `U`, `U'` are disjoint,
open, cover `M` together with the open set `N`, and every cocycle which is a coboundary on `U`
and on `U'` is one on `N`, then the orthogonal of `classesIn U ⊔ classesIn U'` lies in it. -/
theorem orthogonal_classesIn_le (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) {U U' N : Set M} (hU : IsOpen U) (hU' : IsOpen U') (hN : IsOpen N)
    (hcov : U ∪ U' ∪ N = univ) (hdisj : Disjoint U U')
    (hext : ∀ b ∈ singularCocyclesB ℚ M ℚ k,
      b ∈ coboundariesOn U k → b ∈ coboundariesOn U' k → b ∈ coboundariesOn N k) :
    (selfPairing hO hk).orthogonal (classesIn U k ⊔ classesIn U' k) ≤
      classesIn U k ⊔ classesIn U' k := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := exists_cocycleClass_eq x
  have h : ∀ y ∈ classesIn U k ⊔ classesIn U' k,
      selfPairing hO hk (cocycleClass hb) y = 0 := fun y hy => by
    rw [(selfPairing_isSymm hO hk he).eq]
    exact hx y hy
  have hbU := mem_coboundariesOn_of_orthogonal hO hn hk hU hb fun y hy =>
    h y (Submodule.mem_sup_left hy)
  have hbU' := mem_coboundariesOn_of_orthogonal hO hn hk hU' hb fun y hy =>
    h y (Submodule.mem_sup_right hy)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact mk_mem_classesIn_sup hU hU' hN hcov hdisj hb (hext b hb hbU hbU')

end Oriented

end AlgebraicTopology
