/-
The trace form of a faithful representation of a reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.FaithfulComodule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The trace form of a faithful representation

Let `M` be a faithful representation of `G = Spec H` in characteristic zero.  On the Lie algebra
of a torus the trace form is `∑ dim M_μ · l(μ) m(μ)`, so it is non-degenerate there: pair `l`
with its composites with the rational linear forms on `k`.  If `G` is connected and reductive and
the centraliser of the torus in the Lie algebra is the Lie algebra of the torus, the form is
non-degenerate on all of it, as its kernel is a solvable ideal by Cartan's criterion, hence
central.

## Main results

* `LieModule.isSolvable_of_traceForm_eq_zero`: Cartan's criterion for a faithful module.
* `HopfAlgebra.eq_zero_of_forall_traceForm_torusLie`: non-degeneracy on a torus.
* `HopfAlgebra.IsReductive.eq_zero_of_forall_traceForm`: non-degeneracy on the Lie algebra.
-/

noncomputable section

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie algebra with a faithful representation whose trace form vanishes is solvable. -/
theorem LieModule.isSolvable_of_traceForm_eq_zero {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K L]
    (hM : Function.Injective (toEnd K L M)) (h : traceForm K L M = 0) :
    LieAlgebra.IsSolvable L := by
  have hnilp := isNilpotent_derivedSeries_of_traceForm_eq_zero h
  rw [LieModule.isNilpotent_iff_forall' (R := K)] at hnilp
  set D := LieAlgebra.derivedSeries K L 1
  have hD : LieRing.IsNilpotent D := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    intro A
    obtain ⟨n, hn⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K)
      (show _root_.IsNilpotent (toEnd K L M (A : L)) from hnilp A)
    have hpow : ∀ (j : ℕ) (B : D), toEnd K L M ((LieAlgebra.ad K D A ^ j) B : D) =
        (LieAlgebra.ad K (Module.End K M) (toEnd K L M A) ^ j) (toEnd K L M B) := by
      intro j
      induction j with
      | zero => intro B; rfl
      | succ j ih =>
        intro B
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        exact LieHom.map_lie (toEnd K L M) _ _
    refine ⟨n, LinearMap.ext fun B => Subtype.ext (hM ?_)⟩
    rw [hpow, hn]
    exact (map_zero (toEnd K L M)).symm
  obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable K D
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  refine LieAlgebra.IsSolvable.mk (R := K) (k := n + 1) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]
  exact hn

namespace HopfAlgebra

attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

open LieModule

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {M : FDComod k H}

omit [CharZero k] in
/-- The trace form on two vectors of a torus. -/
theorem traceForm_torusLie_eq_sum (l m : X →+ k) :
    traceForm k (PointDerivation k H) M (torusLie φ l) (torusLie φ m) =
      ∑ μ ∈ (FDComod.finite_setOf_weightSpace_ne_bot φ M).toFinset,
        l μ * m μ * (Module.finrank k (FDComod.weightSpace φ M μ) : k) := by
  rw [traceForm_apply_apply]
  refine FDComod.trace_eq_sum_of_forall_weightSpace φ M _ (fun μ => l μ * m μ) fun μ v hv => ?_
  change FDComod.lieAction M (torusLie φ l) (FDComod.lieAction M (torusLie φ m) v) = _
  rw [FDComod.lieAction_torusLie_of_mem M hv, map_smul, FDComod.lieAction_torusLie_of_mem M hv,
    smul_smul, mul_comm]

/-- A vector of a closed torus that is orthogonal to all its composites with rational linear
forms on `k` in a faithful representation is zero. -/
theorem eq_zero_of_forall_traceForm_torusLie (hφ : Function.Surjective φ)
    (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤) {l : X →+ k}
    (h : ∀ f : Module.Dual ℚ k, traceForm k (PointDerivation k H) M (torusLie φ l)
      (torusLie φ ((algebraMap ℚ k).toAddMonoidHom.comp (f.toAddMonoidHom.comp l))) = 0) :
    l = 0 := by
  set S := (FDComod.finite_setOf_weightSpace_ne_bot φ M).toFinset with hS
  have hl : ∀ μ ∈ S, l μ = 0 := fun μ hμ => by
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (l μ)).1 fun f => ?_
    have h0 := h f
    rw [traceForm_torusLie_eq_sum, ← hS] at h0
    have h1 := congrArg f h0
    rw [map_sum, map_zero] at h1
    have h2 : ∀ ν ∈ S, f (l ν * algebraMap ℚ k (f (l ν)) *
        (Module.finrank k (FDComod.weightSpace φ M ν) : k)) =
        f (l ν) * f (l ν) * (Module.finrank k (FDComod.weightSpace φ M ν) : ℚ) := fun ν _ => by
      rw [show l ν * algebraMap ℚ k (f (l ν)) *
          (Module.finrank k (FDComod.weightSpace φ M ν) : k) =
          (f (l ν) * (Module.finrank k (FDComod.weightSpace φ M ν) : ℚ)) • l ν by
        rw [Algebra.smul_def, map_mul, map_natCast]; ring, map_smul, smul_eq_mul]
      ring
    have h3 : ∑ ν ∈ S, f (l ν) * f (l ν) *
        (Module.finrank k (FDComod.weightSpace φ M ν) : ℚ) = 0 := by
      rw [← Finset.sum_congr rfl h2]
      exact h1
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ =>
      mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)).1 h3 μ hμ
    have hd : Module.finrank k (FDComod.weightSpace φ M μ) ≠ 0 := fun hd =>
      (Set.Finite.mem_toFinset _).1 hμ (Submodule.finrank_eq_zero.1 hd)
    simpa [hd] using h4
  refine torusLieHom_injective φ hφ ?_
  rw [map_zero]
  refine eq_zero_of_action_eq_zero hM ?_
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← FDComod.iSup_weightSpace φ M]
  refine iSup_le fun μ v hv => ?_
  rw [LinearMap.mem_ker, action_eq_lieAction, torusLieHom_apply,
    FDComod.lieAction_torusLie_of_mem M hv]
  by_cases hμ : μ ∈ S
  · rw [hl μ hμ, zero_smul]
  · rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_ne_iff] at hμ
    rw [hμ, Submodule.mem_bot] at hv
    rw [hv, smul_zero]

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The trace form of a faithful representation is non-degenerate. -/
theorem IsReductive.eq_zero_of_forall_traceForm (hH : IsReductive k H)
    (hφ : Function.Surjective φ) (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤)
    (hcent : ∀ ξ : PointDerivation k H, (∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = 0) →
      ξ ∈ LinearMap.range (torusLieHom φ))
    {ξ : PointDerivation k H} (hξ : ∀ η, traceForm k (PointDerivation k H) M ξ η = 0) :
    ξ = 0 := by
  let N : LieIdeal k (PointDerivation k H) :=
    { LinearMap.ker (traceForm k (PointDerivation k H) M) with
      lie_mem := fun {x m} hm => by
        change traceForm k (PointDerivation k H) M ⁅x, m⁆ = 0
        refine LinearMap.ext fun η => ?_
        have hm' : traceForm k (PointDerivation k H) M m = 0 := hm
        rw [← lie_skew, map_neg, LinearMap.neg_apply, traceForm_apply_lie_apply, hm']
        simp }
  have hmem : ∀ x, x ∈ N ↔ traceForm k (PointDerivation k H) M x = 0 := fun x => Iff.rfl
  have hinj : Function.Injective (toEnd k N M) := fun a b hab => by
    refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_action_eq_zero hM ?_))
    rw [action_eq_lieAction, map_sub, sub_eq_zero]
    exact hab
  have hzero : traceForm k N M = 0 := LinearMap.ext fun a => LinearMap.ext fun b => by
    exact LinearMap.congr_fun ((hmem a.1).1 a.2) b.1
  have hsolv : LieAlgebra.IsSolvable N := LieModule.isSolvable_of_traceForm_eq_zero hinj hzero
  have hc : ξ ∈ LieAlgebra.center k (PointDerivation k H) :=
    hH.radical_eq_center ▸ (LieAlgebra.LieIdeal.solvable_iff_le_radical k _ N).1 hsolv
      ((hmem ξ).2 (LinearMap.ext hξ))
  obtain ⟨l, rfl⟩ := hcent ξ fun l =>
    (LieModule.mem_maxTrivSubmodule k _ _ ξ).1 hc (torusLie φ l)
  rw [eq_zero_of_forall_traceForm_torusLie hφ hM fun f => hξ _, map_zero]

end HopfAlgebra
