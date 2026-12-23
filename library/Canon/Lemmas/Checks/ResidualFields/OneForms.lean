/-
Closed one-forms on a manifold whose boundary has two parts.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One-forms that are not exact relative to the boundary

A function which is zero near one part of the boundary of a connected manifold and one near
another part has a derivative that vanishes at the boundary without being the derivative of a
function that does.

## Main results

* `Checks.exists_wedgeIntegral_one`: its product with some closed form has integral one.
-/

open Module Set Filter Manifold BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks

variable {n : ℕ} (P : PolarisedManifold n)

/-- A function as a form of degree zero. -/
private abbrev ofFun (f : P.M → ℝ) : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin 0]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (n + 1)) x) (Fin 0) (f x)

/-- **A closed one-form that is zero on a boundary with two parts and not exact there.** -/
theorem exists_wedgeIntegral_one [PreconnectedSpace P.M] (hP : P.aPart = univ) {s : Set P.N}
    (hs : IsClopen s) (h0 : s.Nonempty) (h1 : sᶜ.Nonempty) :
    ∃ (α : P.closedA 1) (β : P.closedB n), P.wedgeIntegral β.1.1 α.1.1 = 1 := by
  have hcl : ∀ {t : Set P.N}, IsClosed t → IsClosed (P.incl '' t) := fun ht =>
    (ht.isCompact.image P.smooth_incl.continuous).isClosed
  have hd : Disjoint (P.incl '' s) (P.incl '' sᶜ) :=
    (disjoint_image_iff P.incl_spec.1.injective).2 disjoint_compl_right
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡∂ (n + 1))
    (hcl hs.isClosed) (hcl hs.compl.isClosed) hd
  have hfs : IsSmoothForm (𝓡∂ (n + 1)) (ofFun P f) :=
    (isSmoothForm_constOfIsEmpty_iff _).2 f.contMDiff
  have hb : ∀ y, Manifold.extDeriv (𝓡∂ (n + 1)) (ofFun P f) (P.incl y) = 0 := fun y => by
    obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ x in 𝓝 (P.incl y), f x = c := by
      by_cases hy : y ∈ s
      · exact ⟨0, eventually_nhdsSet_iff_forall.1 hf0 _ ⟨y, hy, rfl⟩⟩
      · exact ⟨1, eventually_nhdsSet_iff_forall.1 hf1 _ ⟨y, hy, rfl⟩⟩
    rw [extDeriv_congr_of_eventuallyEq (η' := ofFun P fun _ => c)
      (hc.mono fun x hx => by rw [ofFun, hx]), extDeriv_constOfIsEmpty_const]
    rfl
  let α : P.closedA 1 := ⟨⟨_, hfs.extDeriv, fun y _ => by ext v; rw [pullback_apply, hb]; rfl⟩,
    LinearMap.mem_ker.2 (extDeriv_extDeriv hfs)⟩
  have hα : P.classA 1 α ≠ 0 := fun h => by
    obtain ⟨η, hη⟩ := (Submodule.Quotient.mk_eq_zero _ (x := α)).1 h
    have hη0 : ∀ y, η.1 (P.incl y) ![] = 0 := fun y => by
      have h := congrArg (fun a : TangentSpace (𝓡 n) y [⋀^Fin 0]→L[ℝ] ℝ => a ![])
        (η.2.2 y (hP.ge (mem_univ y)))
      rw [pullback_apply] at h
      exact (congrArg _ (Subsingleton.elim _ _)).trans h
    have hc := eq_of_extDeriv_eq_zero (hfs.sub η.2.1)
      ((map_sub (extDerivLinear (𝓡∂ (n + 1)) P.M 0) ⟨_, hfs⟩ ⟨η.1, η.2.1⟩).trans
        (sub_eq_zero.2 hη.symm)) (P.incl h0.some) (P.incl h1.some)
    have e0 : f (P.incl h0.some) = 0 :=
      (eventually_nhdsSet_iff_forall.1 hf0 _ ⟨_, h0.some_mem, rfl⟩).self_of_nhds
    have e1 : f (P.incl h1.some) = 1 :=
      (eventually_nhdsSet_iff_forall.1 hf1 _ ⟨_, h1.some_mem, rfl⟩).self_of_nhds
    have hc' : f (P.incl h0.some) - η.1 (P.incl h0.some) ![] =
      f (P.incl h1.some) - η.1 (P.incl h1.some) ![] := hc
    rw [hη0, hη0, e0, e1] at hc'
    norm_num at hc'
  obtain ⟨β, hβ⟩ : ∃ β : P.closedB n, P.wedgeIntegral β.1.1 α.1.1 ≠ 0 := by
    by_contra! h
    exact hα (P.eq_zero_of_wedgeIntegral_left rfl α h)
  refine ⟨α, (P.wedgeIntegral β.1.1 α.1.1)⁻¹ • β, ?_⟩
  rw [← classPairing_apply, map_smul, map_smul, LinearMap.smul_apply, classPairing_apply]
  exact inv_mul_cancel₀ hβ

end Checks
