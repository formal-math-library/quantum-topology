/-
Surfaces dual to loops, carried to a copy, as cap products.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerCopy
import Canon.Bridge.Proofs.Kuperberg.UniverseTransport
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Manifold.PointDual
import Canon.Lemmas.Manifold.RealCapClass
import Canon.Lemmas.Manifold.UnitCap
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Manifold.CanonicalHomologyOrientation
import Canon.Other.Proofs.Manifold.Torsion.CanonicalOrientation

/-!
# Cap products on a copy

The cap product of the other part of the library, first edge against opposite face, of an integral cocycle
with a cycle is carried to a homeomorphic space as a cap product of this library, front face
against back face: the two differ by the commutation of the cup product.

## Main results

* `AlgebraicTopology.copyCochain`: an integral cochain read on the target, with real values.
* `AlgebraicTopology.isCapClass_homologyCopy_capOne`: the comparison of the cap products.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {M : Type u} [TopologicalSpace M] {N : Type} [TopologicalSpace N] (e : N ≃ₜ M) {n : ℕ}

/-- An integral cochain on a space read on a homeomorphic one, with real values. -/
def copyCochain (f : Canon.SingularSimplex N n → ℤ) : singularCochain M ℝ n :=
  fun s => (f ((⟨e.symm, e.symm.continuous⟩ : C(M, N)).comp (SingularSimplex.toMap s)) : ℝ)

/-- On a carried simplex the cochain takes its value on the simplex. -/
theorem copyCochain_ofMap (f : Canon.SingularSimplex N n → ℤ) (σ : Canon.SingularSimplex N n) :
    copyCochain e f (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ)) = (f σ : ℝ) := by
  rw [copyCochain, SingularSimplex.toMap_ofMap]
  exact congrArg (fun τ => (f τ : ℝ)) (ContinuousMap.ext fun t => e.symm_apply_apply (σ t))

/-- The value of a cochain on a carried integral chain. -/
theorem singularChainEval_intPush (h : C(N, M)) (φ : singularCochain M ℝ n)
    (z : Canon.singularChains N n) :
    singularChainEval ℝ n φ (intPush ℝ h n z) =
      Canon.evalChain (fun σ => φ (SingularSimplex.ofMap (h.comp σ))) z :=
  DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (singularChainEval ℝ n φ).toAddMonoidHom.comp (intPush ℝ h n))
    (g := Canon.evalChain fun σ => φ (SingularSimplex.ofMap (h.comp σ))) fun σ => by
      rw [AddMonoidHom.comp_apply, intPush_toChain,
        singularChainComplexB.ofSimplex_eq_singularSimplexChain, Canon.evalChain_toChain]
      exact singularChainEval_singularSimplexChain ℝ φ _) z

/-- The value of a cochain on the finitely supported chain carried along a homeomorphism. -/
theorem linearCombination_mapHomeomorph (χ : singularCochain M ℝ n)
    (c : Canon.singularChains N n) :
    Finsupp.linearCombination ℤ χ
        (singularChainMapHomeomorph e n ((otherChainEquiv N n).symm c)) =
      Canon.evalChain
        (fun σ => χ (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ))) c :=
  DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := ((Finsupp.linearCombination ℤ χ).comp
      (singularChainMapHomeomorph e n)).toAddMonoidHom.comp (otherChainEquiv N n).symm.toAddMonoidHom)
    (g := Canon.evalChain
      fun σ => χ (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ))) fun σ => by
      rw [Canon.evalChain_toChain]
      show Finsupp.linearCombination ℤ χ
        (singularChainMapHomeomorph e n (chainOfOther N n σ.toChain)) = _
      rw [chainOfOther_toChain, singularChainMapHomeomorph_single, Finsupp.linearCombination_single,
        one_smul]
      refine congrArg χ ?_
      simp only [singularSimplexCongr, SingularSimplex.ofMap]
      apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌)).injective
      simp [Equiv.apply_symm_apply]) c

/-- An integral cocycle read on a homeomorphic space is a cocycle. -/
theorem copyCochain_mem_singularCocycles {f : Canon.SingularSimplex N n → ℤ}
    (hf : ∀ w, Canon.evalChain f (Canon.singularBoundary N n w) = 0) :
    copyCochain e f ∈ singularCocyclesB ℝ M ℝ n := by
  rw [mem_singularCocycles_iff]
  funext s
  have h := hf (Canon.SingularSimplex.toChain
    ((⟨e.symm, e.symm.continuous⟩ : C(M, N)).comp (SingularSimplex.toMap s)))
  rw [Canon.singularBoundary_toChain, map_sum] at h
  simp only [map_zsmul, Canon.evalChain_toChain, smul_eq_mul] at h
  rw [singularCoboundary_apply_eq_sum, Pi.zero_apply]
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  rw [copyCochain]
  have hi : ((⟨e.symm, e.symm.continuous⟩ : C(M, N)).comp
      (SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of M)).δ i s))) =
      Canon.SingularSimplex.face
        ((⟨e.symm, e.symm.continuous⟩ : C(M, N)).comp (SingularSimplex.toMap s)) i := by
    ext t
    exact congrArg e.symm (SingularSimplex.toMap_δ_apply _ _ _)
  rw [hi]
  simp

/-- The carried chain of a real cycle that comes from an integral chain is a cycle. -/
theorem isCycle_intPush (h : C(N, M)) {z : (Canon.singularChainsOver ℝ N).cycles n}
    {w : Canon.singularChains N n}
    (hz : ((Canon.singularChainsOver ℝ N).iCycles n).hom z = Canon.coeffChain ℝ n w) :
    IsCycle ℝ (singularChainComplexB ℝ M) n (intPush ℝ h n w) := by
  show ((singularChainComplexB ℝ M).d n ((ComplexShape.down ℕ).next n)).hom _ = 0
  cases n with
  | zero =>
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  | succ m =>
    rw [ChainComplex.next_nat_succ, intPush, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      ← hz, ← eulerChainPush_d]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    exact congrArg (fun g => g.hom z)
      ((Canon.singularChainsOver ℝ N).iCycles_d (m + 1) m)

/-- The class on the copy of a real cycle that comes from an integral chain. -/
theorem homologyCopy_homologyπ_coeffChain {z : (Canon.singularChainsOver ℝ N).cycles n}
    {w : Canon.singularChains N n}
    (hz : ((Canon.singularChainsOver ℝ N).iCycles n).hom z = Canon.coeffChain ℝ n w) :
    homologyCopy ℝ e n (((Canon.singularChainsOver ℝ N).homologyπ n).hom z) =
      cycleClass ℝ (singularChainComplexB ℝ M) n (intPush ℝ ⟨e, e.continuous⟩ n w) := by
  rw [homologyCopy_homologyπ, hz]
  rfl

/-- The value of a cocycle on the class on the copy of a real cycle from an integral chain. -/
theorem kronecker_homologyCopy {z : (Canon.singularChainsOver ℝ N).cycles n}
    {w : Canon.singularChains N n}
    (hz : ((Canon.singularChainsOver ℝ N).iCycles n).hom z = Canon.coeffChain ℝ n w)
    (φ : singularCocyclesB ℝ M ℝ n) :
    singularCohomologyB.kronecker ℝ M ℝ n (Submodule.Quotient.mk φ)
        (homologyCopy ℝ e n (((Canon.singularChainsOver ℝ N).homologyπ n).hom z)) =
      Canon.evalChain (fun σ => (φ : singularCochain M ℝ n)
        (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ))) w := by
  rw [homologyCopy_homologyπ_coeffChain e hz,
    cycleClass_of_isCycle ℝ n _ (isCycle_intPush ⟨e, e.continuous⟩ hz)]
  refine (singularCohomologyB.kronecker_mk_homologyπ ℝ φ _).trans ?_
  rw [iCycles_moduleCatCyclesIso_inv, singularChainEval_intPush]

/-- A one-cochain before a two-cochain, evaluated on a carried simplex: first edge, opposite
face. -/
theorem cochainCupAux_copy_apply (f : Canon.SingularSimplex N 1 → ℤ) (φ : singularCochain M ℝ 2)
    (σ : Canon.SingularSimplex N 3) :
    cochainCupAux (LinearMap.mul ℝ ℝ) 1 2 3 (copyCochain e f) φ
        (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ)) =
      Canon.evalChain
        (fun τ => φ (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp τ)))
        (Canon.capOne f 2 σ.toChain) := by
  rw [cochainCupAux_apply, Canon.capOne, Canon.evalChain_toChain, map_zsmul,
    Canon.evalChain_toChain, zsmul_eq_mul, LinearMap.mul_apply']
  congr 1
  · rw [copyCochain]
    refine congrArg (fun τ => (f τ : ℝ)) (ContinuousMap.ext fun t => ?_)
    show e.symm (SingularSimplex.toMap _ t) = _
    rw [SingularSimplex.toMap_map_op_apply, SingularSimplex.toMap_ofMap]
    show e.symm (e (σ _)) = σ _
    rw [e.symm_apply_apply]
    refine congrArg σ (congrArg (fun g => stdSimplex.map g t) ?_)
    funext i
    fin_cases i <;> rfl
  · refine congrArg φ (SingularSimplex.ext_toMap fun t => ?_)
    rw [SingularSimplex.toMap_map_op_apply, SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
    refine congrArg (fun g => e (σ (stdSimplex.map g t))) ?_
    funext i
    fin_cases i <;> rfl

/-- **The cap products agree.**  The class of the cap product of the other part of the library of a cocycle
with a cycle is carried to the cap product of the carried cocycle with the carried cycle. -/
theorem isCapClass_homologyCopy_capOne {f : Canon.SingularSimplex N 1 → ℤ}
    (hf : copyCochain e f ∈ singularCocyclesB ℝ M ℝ 1) {c : Canon.singularChains N 3}
    (hμ : singularChainBoundary M 3
      (singularChainMapHomeomorph e 3 ((otherChainEquiv N 3).symm c)) = 0)
    {z : (Canon.singularChainsOver ℝ N).cycles 2}
    (hz : ((Canon.singularChainsOver ℝ N).iCycles 2).hom z =
      Canon.coeffChain ℝ 2 (Canon.capOne f 2 c)) :
    Manifold.IsCanonicalHomologyOrientation.IsCapClass (p := 2) (q := 1)
      (singularChainMapHomeomorph e 3 ((otherChainEquiv N 3).symm c))
      (⟨copyCochain e f, hf⟩ : singularCocyclesB ℝ M ℝ 1)
      (homologyCopy ℝ e 2 (((Canon.singularChainsOver ℝ N).homologyπ 2).hom z)) := by
  classical
  set μ := singularChainMapHomeomorph e 3 ((otherChainEquiv N 3).symm c) with hμdef
  let x : (singularChainComplexB ℝ M).X 2 := μ.sum fun s a =>
    ((a : ℝ) * copyCochain e f ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 1 3).op s)) •
      singularSimplexChain ℝ ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 2 3).op s)
  have hx : ∀ φ : singularCochain M ℝ 2, singularChainEval ℝ 2 φ x =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 1 φ (copyCochain e f)) μ := by
    intro φ
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun s _ => ?_
    rw [map_smul, singularChainEval_singularSimplexChain, cochainCup_eq_cochainCupAux,
      cochainCupAux_apply, LinearMap.mul_apply', zsmul_eq_mul, smul_eq_mul]
    ring
  have hxc : IsCycle ℝ (singularChainComplexB ℝ M) 2 x := by
    show ((singularChainComplexB ℝ M).d 2 ((ComplexShape.down ℕ).next 2)).hom x = 0
    rw [ChainComplex.next_nat_succ]
    refine eq_of_forall_singularChainEval_eq fun ψ => ?_
    rw [singularChainEval_d, hx, map_zero]
    have hd := singularCoboundary_cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 ψ (copyCochain e f)
    rw [mem_singularCocycles_iff.1 hf, map_zero, smul_zero, add_zero] at hd
    exact (congrArg (fun χ => Finsupp.linearCombination ℤ χ μ) hd.symm).trans
      ((linearCombination_singularCoboundary_eq (R := ℝ) 2 _ μ).trans (by rw [hμ, map_zero]))
  refine ⟨((singularChainComplexB ℝ M).sc 2).moduleCatCyclesIso.inv.hom ⟨x, hxc⟩, ?_, fun φ => ?_⟩
  · refine eq_of_forall_kronecker_eq fun φ => ?_
    refine (singularCohomologyB.kronecker_mk_homologyπ ℝ φ _).trans ?_
    rw [iCycles_moduleCatCyclesIso_inv, hx, kronecker_homologyCopy e hz φ]
    have hcomm := cochainCupAux_sub_mem_singularCoboundaries (LinearMap.mul ℝ ℝ) φ.2 hf
    rw [show ((-1 : ℤ) ^ (2 * 1)) = 1 by norm_num, one_smul] at hcomm
    obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.1 hcomm
    have h0 : Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 2 1 3 (φ : singularCochain M ℝ 2) (copyCochain e f)) μ =
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ).flip 1 2 3 (copyCochain e f)
          (φ : singularCochain M ℝ 2)) μ := by
      rw [← sub_eq_zero, ← linearCombination_sub_fun, ← hχ,
        linearCombination_singularCoboundary_eq (R := ℝ), hμ, map_zero]
    rw [cochainCup_eq_cochainCupAux]
    refine h0.trans ?_
    rw [show (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ from
      LinearMap.ext₂ fun a b => mul_comm b a, hμdef, linearCombination_mapHomeomorph]
    exact DFunLike.congr_fun (Canon.singularChains_addHom_ext
      (f := Canon.evalChain fun σ => cochainCupAux (LinearMap.mul ℝ ℝ) 1 2 3 (copyCochain e f)
        (φ : singularCochain M ℝ 2) (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp σ)))
      (g := (Canon.evalChain fun τ => (φ : singularCochain M ℝ 2)
        (SingularSimplex.ofMap ((⟨e, e.continuous⟩ : C(N, M)).comp τ))).comp (Canon.capOne f 2))
      fun σ => by
        rw [Canon.evalChain_toChain]
        exact cochainCupAux_copy_apply e f _ σ) c
  · rw [iCycles_moduleCatCyclesIso_inv]
    exact hx φ

end AlgebraicTopology
