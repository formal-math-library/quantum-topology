/-
Cap products of cochains with cycles, as cycles of the singular chain complex.
-/
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.Torsion.Bridge
import Mathlib.Topology.Instances.AddCircle.Defs
import Canon.Lemmas.AlgebraicTopology.CapCycle.Basic
import Canon.Lemmas.Torsion.Bridge.Basic

/-!
# Cap products and the cycles of the singular chain complex

The cap product `AlgebraicTopology.capChain` lives on finitely supported chains.  This file
carries it to the cycles of Mathlib's singular chain complex and to the Kronecker pairing.

## Main results

* `AlgebraicTopology.exists_cycles_eq_of_singularChainBoundary_eq_zero`: a finitely supported
  chain with vanishing boundary is a cycle of Mathlib's complex.
* `AlgebraicTopology.singularChainLinearEquivFinsupp_eq_capChain`,
  `AlgebraicTopology.singularChainEval_eq_linearCombination_cochainCup`: a chain on which every
  integral cochain `φ` takes the value of `φ ⌣ α` on `μ` is the cap product `α ∩ μ`, and a
  cochain `ψ` with any coefficients takes on it the value of `ψ ⌣ α` on `μ`.
* `AlgebraicTopology.exists_singularCoboundary_eq_of_kronecker_eq_zero`,
  `AlgebraicTopology.homologyπ_eq_zero_of_kronecker_eq_zero`: on a path-connected space, if the
  class of the reduction modulo `ℤ` of a rational `1`-cochain `γ` pairs to zero with the first
  homology, then `δγ` is an integral coboundary, and its cap product with a cycle is a boundary.
* `AlgebraicTopology.linearCombination_cochainCup_symm`: for rational `k`-cochains `γ` and `γ'`
  with integral coboundaries `α` and `α'`, the values on a cycle of degree `2k + 1` of the cup
  products of `γ'` with `α` and of `γ` with `α'`, modulo `ℤ`, differ by the sign
  `(-1) ^ (k + 1)`.
* `AlgebraicTopology.nsmul_homologyπ_eq_zero_of_singularCoboundary_eq_nsmul`: if `n • α` is the
  coboundary of an integral cochain, then `n` kills the class of the cap product of `α` with a
  cycle.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- A finitely supported singular chain of positive degree with vanishing boundary is a cycle
of Mathlib's singular chain complex. -/
theorem exists_cycles_eq_of_singularChainBoundary_eq_zero {n : ℕ} (c : singularChain X (n + 1))
    (hc : singularChainBoundary X (n + 1) c = 0) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles (n + 1),
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles (n + 1)).hom z =
          (singularChainLinearEquivFinsupp ℤ X (n + 1)).symm c := by
  refine exists_iCycles_eq_of_d_eq_zero ℤ _ ?_
  apply (singularChainLinearEquivFinsupp ℤ X n).injective
  have h1 := congrArg (fun k => k ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm c))
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  rw [← h1, hc, map_zero]

/-- A chain of Mathlib's singular chain complex on which every integral cochain `φ` takes the
value of the cup product `φ ⌣ α` on `μ` is the cap product `α ∩ μ`. -/
theorem singularChainLinearEquivFinsupp_eq_capChain {p q : ℕ} (α : singularCochain X ℤ q)
    (μ : singularChain X (p + q))
    (x : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X p)
    (h : ∀ φ : singularCochain X ℤ p, singularChainEval ℤ p φ x =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q φ α) μ) :
    singularChainLinearEquivFinsupp ℤ X p x = capChain p q (p + q) α μ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_linearCombination_eq_zero _ fun φ => ?_
  rw [map_sub, linearCombination_capChain_eq_cochainCupAux, ← singularChainEval_symm_apply,
    LinearEquiv.symm_apply_apply, h φ]
  exact sub_self _

/-- On a chain of Mathlib's singular chain complex that is the cap product `α ∩ μ`, a cochain
`ψ` with values in any abelian group takes the value of the cup product `ψ ⌣ α` on `μ`, formed
with the action of the integers. -/
theorem singularChainEval_eq_linearCombination_cochainCup {A : Type v} [AddCommGroup A]
    {p q : ℕ} (α : singularCochain X ℤ q) (μ : singularChain X (p + q))
    (x : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X p)
    (h : ∀ φ : singularCochain X ℤ p, singularChainEval ℤ p φ x =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q φ α) μ)
    (ψ : singularCochain X A p) :
    singularChainEval ℤ p ψ x =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.lsmul ℤ A).flip p q ψ α) μ := by
  have h1 := singularChainLinearEquivFinsupp_eq_capChain α μ x h
  have h2 : singularChainEval ℤ p ψ x =
      Finsupp.linearCombination ℤ ψ (singularChainLinearEquivFinsupp ℤ X p x) := by
    rw [← singularChainEval_symm_apply, LinearEquiv.symm_apply_apply]
  rw [h2, h1, linearCombination_capChain]
  rfl

/-- On a path-connected space, let the reduction modulo `ℤ` of a rational `1`-cochain `γ` with
integral coboundary `α` be a cocycle whose class pairs to zero with every class of the first
homology group.  Then `α` is the coboundary of an integral `1`-cochain. -/
theorem exists_singularCoboundary_eq_of_kronecker_eq_zero [PathConnectedSpace X]
    (α : singularCochain X ℤ (1 + 1)) (γ : singularCochain X ℚ 1)
    (b : singularCocyclesB ℤ X (AddCircle (1 : ℚ)) 1)
    (hγ : ∀ σ, singularCoboundary ℤ X ℚ 1 γ σ = (α σ : ℚ))
    (hb : ∀ σ, (b : singularCochain X (AddCircle (1 : ℚ)) 1) σ =
      ((γ σ : ℚ) : AddCircle (1 : ℚ)))
    (hk : ∀ z, singularCohomologyB.kronecker ℤ X (AddCircle (1 : ℚ)) 1
      (Submodule.Quotient.mk b) z = 0) :
    ∃ m : singularCochain X ℤ 1, singularCoboundary ℤ X ℤ 1 m = α := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hb1 : b.1 ∈ SingularCochain.oneCocycles X (AddCircle (1 : ℚ)) := by
    have h : b.1 ∈ SingularCochain.oneCocyclesSubmodule ℤ X (AddCircle (1 : ℚ)) := by
      rw [← singularCocycles_one_eq]
      exact b.2
    exact h
  have hloop : SingularCochain.loopHom x ⟨b.1, hb1⟩ = 0 := by
    refine AddMonoidHom.ext fun p => ?_
    obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p.toMul)
    have hp : p = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) := by
      rw [hγ']
      rfl
    rw [hp, SingularCochain.loopHom_apply]
    obtain ⟨z, -, hz⟩ := singularCohomologyB.kronecker_mk_ofPath ℤ b γ'
    exact hz.symm.trans (hk _)
  obtain ⟨ψ, hψ⟩ := SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero x ⟨b.1, hb1⟩ hloop
  choose β hβ using fun v => QuotientAddGroup.mk_surjective (ψ v)
  have hint : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, ∃ n : ℤ, (n : ℚ) =
      γ e - (β ((TopCat.toSSet.obj (TopCat.of X)).δ 0 e) -
        β ((TopCat.toSSet.obj (TopCat.of X)).δ 1 e)) := by
    intro e
    have h0 : ((γ e - (β ((TopCat.toSSet.obj (TopCat.of X)).δ 0 e) -
        β ((TopCat.toSSet.obj (TopCat.of X)).δ 1 e)) : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      have h1 := hψ e
      change b.1 e = _ at h1
      rw [AddCircle.coe_sub, AddCircle.coe_sub, ← hb, h1, ← hβ, ← hβ]
      exact sub_self _
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h0
    exact ⟨n, by rw [← hn]; simp⟩
  choose m hm using hint
  refine ⟨m, ?_⟩
  have hγeq : γ = (fun e => (m e : ℚ)) + singularCoboundary ℤ X ℚ 0 β := by
    funext e
    rw [Pi.add_apply, hm e, singularCoboundary_zero_apply]
    ring
  funext σ
  apply Int.cast_injective (α := ℚ)
  rw [← hγ σ, hγeq, map_add, singularCoboundary_singularCoboundary, add_zero]
  simp [singularCoboundary_apply_eq_sum]

/-- On a path-connected space, let `c` be a `1`-cycle that is the cap product of an integral
`2`-cochain `α` with a `3`-cycle `μ`, where `α` is the coboundary of a rational cochain `γ`.
If the class of the reduction of `γ` modulo `ℤ` pairs to zero with every class of the first
homology group, then the class of `c` vanishes. -/
theorem homologyπ_eq_zero_of_kronecker_eq_zero [PathConnectedSpace X]
    (μ : singularChain X (1 + (1 + 1))) (hμ : singularChainBoundary X (1 + (1 + 1)) μ = 0)
    (α : singularCochain X ℤ (1 + 1)) (γ : singularCochain X ℚ 1)
    (b : singularCocyclesB ℤ X (AddCircle (1 : ℚ)) 1)
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hγ : ∀ σ, singularCoboundary ℤ X ℚ 1 γ σ = (α σ : ℚ))
    (hb : ∀ σ, (b : singularCochain X (AddCircle (1 : ℚ)) 1) σ =
      ((γ σ : ℚ) : AddCircle (1 : ℚ)))
    (hc : ∀ φ : singularCochain X ℤ 1,
      singularChainEval ℤ 1 φ
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 (1 + 1) φ α) μ)
    (hk : ∀ z, singularCohomologyB.kronecker ℤ X (AddCircle (1 : ℚ)) 1
      (Submodule.Quotient.mk b) z = 0) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom c = 0 := by
  obtain ⟨m, rfl⟩ := exists_singularCoboundary_eq_of_kronecker_eq_zero α γ b hγ hb hk
  set d : singularChain X (1 + 1) := capChain (1 + 1) 1 (1 + 1 + 1) m μ with hd
  have hbd : singularChainBoundary X (1 + 1) d =
      capChain 1 (1 + 1) (1 + 1 + 1) (singularCoboundary ℤ X ℤ 1 m) μ :=
    singularChainBoundary_capChain_two 1 m μ hμ
  have hcd : singularChainLinearEquivFinsupp ℤ X 1
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom c) =
      singularChainBoundary X (1 + 1) d := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_linearCombination_eq_zero _ fun φ => ?_
    rw [map_sub, hbd, linearCombination_capChain_eq_cochainCupAux, ← singularChainEval_symm_apply,
      LinearEquiv.symm_apply_apply, hc φ]
    exact sub_self _
  rw [Torsion.homologyπ_eq_zero_iff]
  refine ⟨(singularChainLinearEquivFinsupp ℤ X (1 + 1)).symm d, ?_⟩
  apply (singularChainLinearEquivFinsupp ℤ X 1).injective
  have h1 := congrArg (fun k => k ((singularChainLinearEquivFinsupp ℤ X (1 + 1)).symm d))
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  rw [hcd, ← h1]

/-- A singular coboundary takes the value zero on a chain with vanishing boundary. -/
theorem linearCombination_eq_zero_of_mem_singularCoboundaries {A : Type v} [AddCommGroup A]
    {n : ℕ} {φ : singularCochain X A (n + 1)} (hφ : φ ∈ singularCoboundariesB ℤ X A (n + 1))
    (μ : singularChain X (n + 1)) (hμ : singularChainBoundary X (n + 1) μ = 0) :
    Finsupp.linearCombination ℤ φ μ = 0 := by
  obtain ⟨ψ, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hφ
  rw [linearCombination_singularCoboundary_eq, hμ, map_zero]

/-- **Symmetry of the linking pairing of cochains.**  Let `μ` be a singular cycle of degree
`2k + 1`, and let `γ` and `γ'` be rational `k`-cochains whose coboundaries are the integral
cochains `α` and `α'`, with reductions `b` and `b'` modulo `ℤ`.  Then the values on `μ` of the
cup products `b' ⌣ α` and `b ⌣ α'` with values in `ℚ/ℤ` differ by the sign `(-1) ^ (k + 1)`. -/
theorem linearCombination_cochainCup_symm {k : ℕ} (μ : singularChain X (k + (k + 1)))
    (hμ : singularChainBoundary X (k + (k + 1)) μ = 0)
    (α α' : singularCochain X ℤ (k + 1)) (γ γ' : singularCochain X ℚ k)
    (b b' : singularCocyclesB ℤ X (AddCircle (1 : ℚ)) k)
    (hγ : ∀ σ, singularCoboundary ℤ X ℚ k γ σ = (α σ : ℚ))
    (hγ' : ∀ σ, singularCoboundary ℤ X ℚ k γ' σ = (α' σ : ℚ))
    (hb : ∀ σ, (b : singularCochain X (AddCircle (1 : ℚ)) k) σ =
      ((γ σ : ℚ) : AddCircle (1 : ℚ)))
    (hb' : ∀ σ, (b' : singularCochain X (AddCircle (1 : ℚ)) k) σ =
      ((γ' σ : ℚ) : AddCircle (1 : ℚ))) :
    Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b' : singularCochain X (AddCircle (1 : ℚ)) k) α) μ =
      (-1 : ℤ) ^ (k + 1) • Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b : singularCochain X (AddCircle (1 : ℚ)) k) α') μ := by
  set m : ℤ →ₗ[ℤ] AddCircle (1 : ℚ) →ₗ[ℤ] AddCircle (1 : ℚ) :=
    LinearMap.lsmul ℤ (AddCircle (1 : ℚ)) with hm
  -- `α` is a cocycle
  have hα : α ∈ singularCocyclesB ℤ X ℤ (k + 1) := by
    rw [mem_singularCocycles]
    funext τ
    have h1 : singularCoboundary ℤ X ℚ (k + 1) (singularCoboundary ℤ X ℚ k γ) τ = 0 := by
      rw [singularCoboundary_singularCoboundary]
      rfl
    rw [singularCoboundary_apply] at h1 ⊢
    simp only [hγ] at h1
    have h2 : ((∑ i : Fin (k + 1 + 2), (-1 : ℤ) ^ (i : ℕ) • α
        ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) : ℤ) : ℚ) = 0 := by
      rw [← h1]
      simp only [zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
    exact_mod_cast h2
  -- commutativity up to a coboundary
  have key : ∀ (N : ℕ) (hN : N = k + 1 + k),
      cochainCupAux m (k + 1) k N α (b' : singularCochain X (AddCircle (1 : ℚ)) k) -
        (-1 : ℤ) ^ ((k + 1) * k) • cochainCupAux m.flip k (k + 1) N
          (b' : singularCochain X (AddCircle (1 : ℚ)) k) α ∈
        singularCoboundariesB ℤ X (AddCircle (1 : ℚ)) N := by
    intro N hN
    subst hN
    exact cochainCupAux_sub_mem_singularCoboundaries m hα b'.2
  have hsign : (-1 : ℤ) ^ ((k + 1) * k) = 1 :=
    Even.neg_one_pow (by rw [mul_comm]; exact Nat.even_mul_succ_self k)
  have hcomm : Finsupp.linearCombination ℤ (cochainCupAux m.flip k (k + 1) (k + (k + 1))
        (b' : singularCochain X (AddCircle (1 : ℚ)) k) α) μ =
      Finsupp.linearCombination ℤ (cochainCupAux m (k + 1) k (k + (k + 1)) α
        (b' : singularCochain X (AddCircle (1 : ℚ)) k)) μ := by
    have h1 := linearCombination_eq_zero_of_mem_singularCoboundaries (n := k + k)
      (key (k + (k + 1)) (Nat.add_comm _ _)) μ hμ
    rw [hsign, one_smul, linearCombination_sub_fun, sub_eq_zero] at h1
    exact h1.symm
  -- the Leibniz rule for the rational cochains
  have hleib := singularCoboundary_cochainCupAux (R := ℤ) (LinearMap.mul ℤ ℚ) k k γ γ'
  have h0 : Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℤ ℚ) (k + 1) k (k + k + 1)
          (singularCoboundary ℤ X ℚ k γ) γ') μ +
      (-1 : ℤ) ^ k • Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℤ ℚ) k (k + 1) (k + k + 1) γ
          (singularCoboundary ℤ X ℚ k γ')) μ = 0 := by
    rw [← linearCombination_zsmul_fun, ← linearCombination_add_fun, ← hleib,
      linearCombination_singularCoboundary_eq]
    exact (congrArg _ hμ).trans (map_zero _)
  -- reduction modulo the integers
  set π : ℚ →ₗ[ℤ] AddCircle (1 : ℚ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap with hπ
  have hπc : ∀ x : ℚ, π x = (x : AddCircle (1 : ℚ)) := fun _ => rfl
  have h1 : π ∘ cochainCupAux (LinearMap.mul ℤ ℚ) (k + 1) k (k + k + 1)
      (singularCoboundary ℤ X ℚ k γ) γ' =
      cochainCupAux m (k + 1) k (k + (k + 1)) α
        (b' : singularCochain X (AddCircle (1 : ℚ)) k) := by
    funext s
    simp only [Function.comp_apply, cochainCupAux_apply, LinearMap.mul_apply', hγ, hb', hπc, hm,
      LinearMap.lsmul_apply]
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
    rfl
  have h2 : π ∘ cochainCupAux (LinearMap.mul ℤ ℚ) k (k + 1) (k + k + 1) γ
      (singularCoboundary ℤ X ℚ k γ') =
      cochainCupAux m.flip k (k + 1) (k + (k + 1))
        (b : singularCochain X (AddCircle (1 : ℚ)) k) α' := by
    funext s
    simp only [Function.comp_apply, cochainCupAux_apply, LinearMap.mul_apply', hγ', hb, hπc, hm,
      LinearMap.flip_apply, LinearMap.lsmul_apply]
    rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul]
    rfl
  have h3 := congrArg π h0
  rw [map_add, map_zsmul, Finsupp.apply_linearCombination, Finsupp.apply_linearCombination, h1,
    h2, map_zero] at h3
  rw [cochainCup_eq_cochainCupAux, hcomm, eq_neg_of_add_eq_zero_left h3, pow_succ, mul_neg,
    mul_one, neg_smul]

/-- **The cap product of a torsion class with a cycle is a torsion class.**  Let `c` be a
`k`-cycle that is the cap product of an integral `(k + 1)`-cochain `α` with a cycle `μ` of degree
`2k + 1`.  If `n • α` is the coboundary of an integral cochain `β`, then `n • c` is the boundary
of `(-1) ^ (k + 1) • β ∩ μ`, so `n` kills the class of `c`. -/
theorem nsmul_homologyπ_eq_zero_of_singularCoboundary_eq_nsmul {k : ℕ}
    (μ : singularChain X (k + (k + 1))) (hμ : singularChainBoundary X (k + (k + 1)) μ = 0)
    (α : singularCochain X ℤ (k + 1)) (β : singularCochain X ℤ k) (n : ℕ)
    (hβ : singularCoboundary ℤ X ℤ k β = n • α)
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles k)
    (hc : ∀ φ : singularCochain X ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles k).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ) :
    n • ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ k).hom c = 0 := by
  set e : singularChain X (k + 1) := capChain (k + 1) k (k + (k + 1)) β μ with he
  have hcd : singularChainLinearEquivFinsupp ℤ X k
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles k).hom (n • c)) =
      singularChainBoundary X (k + 1) ((-1 : ℤ) ^ (k + 1) • e) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_linearCombination_eq_zero _ fun φ => ?_
    have h1 := singularCoboundary_cochainCupAux (R := ℤ) (LinearMap.mul ℤ ℤ) k k φ β
    have h2 : cochainCupAux (LinearMap.mul ℤ ℤ) (k + 1) k (k + (k + 1))
          (singularCoboundary ℤ X ℤ k φ) β =
        singularCoboundary ℤ X ℤ (k + k) (cochainCupAux (LinearMap.mul ℤ ℤ) k k (k + k) φ β) -
          (-1 : ℤ) ^ k • cochainCupAux (LinearMap.mul ℤ ℤ) k (k + 1) (k + (k + 1)) φ
            (singularCoboundary ℤ X ℤ k β) := by
      rw [h1]
      exact (add_sub_cancel_right _ _).symm
    have hμ' : singularChainBoundary X (k + k + 1) μ = 0 := hμ
    have hβ' : singularCoboundary ℤ X ℤ k β = (n : ℤ) • α := by rw [hβ, natCast_zsmul]
    have h3 : Finsupp.linearCombination ℤ φ (singularChainBoundary X (k + 1) e) =
        -((-1 : ℤ) ^ k • (n • Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ)) := by
      rw [← linearCombination_singularCoboundary_eq (R := ℤ), he,
        linearCombination_capChain_eq_cochainCupAux, h2, linearCombination_sub_fun,
        linearCombination_singularCoboundary_eq, hμ', map_zero, zero_sub,
        linearCombination_zsmul_fun, hβ', map_zsmul, linearCombination_zsmul_fun,
        natCast_zsmul]
      rfl
    have h4 : ∀ x : ℤ, (-1 : ℤ) ^ (k + 1) • -((-1 : ℤ) ^ k • (n • x)) = n • x := by
      intro x
      have h5 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      rw [smul_eq_mul, smul_eq_mul, pow_succ]
      linear_combination (n • x) * h5
    rw [map_sub, map_zsmul, map_zsmul, h3, h4, ← singularChainEval_symm_apply,
      LinearEquiv.symm_apply_apply, map_nsmul, map_nsmul, hc φ]
    exact sub_self _
  have h6 : n • ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ k).hom c =
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ k).hom (n • c) :=
    (map_nsmul _ _ _).symm
  rw [h6, Torsion.homologyπ_eq_zero_iff]
  refine ⟨(singularChainLinearEquivFinsupp ℤ X (k + 1)).symm ((-1 : ℤ) ^ (k + 1) • e), ?_⟩
  apply (singularChainLinearEquivFinsupp ℤ X k).injective
  have h1 := congrArg
    (fun f => f ((singularChainLinearEquivFinsupp ℤ X (k + 1)).symm ((-1 : ℤ) ^ (k + 1) • e)))
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) k)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  rw [hcd, ← h1]

end AlgebraicTopology
