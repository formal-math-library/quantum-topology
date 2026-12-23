import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold

/-!
# Submanifolds given by local equations are straightened

A submanifold given by local equations is straightened near each of its points by a local
diffeomorphism.

## Main results

* `HigherBord.isFibrewiseSubmanifold_of_isSubmanifold`
-/

open Set Filter Topology
open scoped ContDiff

namespace HigherBord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {S : Set E}

/-- A submanifold given by local equations is straightened near each of its points. -/
theorem isFibrewiseSubmanifold_of_isSubmanifold (hS : IsSubmanifold n S) :
    Canon.Bordism.IsFibrewiseSubmanifold n (S ×ˢ (univ : Set PUnit.{1})) := by
  rintro ⟨x, u⟩ ⟨hx, -⟩
  obtain ⟨c, F, hc, hsm, hsurj, U, hU, hxU, hz⟩ := hS x hx
  set A := fderiv ℝ F x with hA
  obtain ⟨R₀, hR₀⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  let R : (Fin c → ℝ) →L[ℝ] E := R₀.toContinuousLinearMap
  have hR : ∀ w, A (R w) = w := fun w ↦ DFunLike.congr_fun hR₀ w
  let φ : E → E := fun v ↦ (v - R (A v)) + R (F v)
  have hAφ : ∀ v, A (φ v) = F v := fun v ↦ by simp [φ, map_add, map_sub, hR]
  let W : Submodule ℝ E := LinearMap.ker A.toLinearMap
  have hW : Module.finrank ℝ W = n := by
    have h := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h
    show Module.finrank ℝ (LinearMap.ker A.toLinearMap) = n
    omega
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_id.sub (R.contDiff.comp A.contDiff)).add (R.contDiff.comp hsm)
  have hd : HasFDerivAt φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x := by
    have h₁ : HasFDerivAt (fun v ↦ R (A v)) (R.comp A) x := (R.comp A).hasFDerivAt
    have h₂ : HasFDerivAt (fun v ↦ R (F v)) (R.comp A) x :=
      R.hasFDerivAt.comp x (hsm.differentiable (by simp) x).hasFDerivAt
    have := ((hasFDerivAt_id x).sub h₁).add h₂
    rwa [sub_add_cancel] at this
  set e₀ := hφ.contDiffAt.toOpenPartialHomeomorph φ hd (by simp) with he₀
  have hcoe : ⇑e₀ = φ := hφ.contDiffAt.toOpenPartialHomeomorph_coe hd (by simp)
  let V := U ∩ fderiv ℝ φ ⁻¹' range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have hV : IsOpen V :=
    hU.inter (ContinuousLinearEquiv.isOpen.preimage (hφ.continuous_fderiv (by simp)))
  let e := e₀.restrOpen V hV
  have hxe : x ∈ e.source := ⟨hφ.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
    hxU, _, hd.fderiv.symm⟩
  refine ⟨e.prod (OpenPartialHomeomorph.refl PUnit.{1}), W, ⟨hxe, mem_univ _⟩, hW,
    fun _ _ ↦ rfl, ?_, ?_, fun q hq ↦ ?_⟩
  · have hs : ContDiffOn ℝ ∞ e e.source := by
      show ContDiffOn ℝ ∞ e₀ _
      rw [hcoe]
      exact hφ.contDiffOn
    exact Canon.Bordism.isSmoothAlongFibres_iff_forall.2 fun k ↦
      (Canon.Bordism.IsContDiffAlongFibres.of_contDiffOn e.open_source
        (hs.of_le (mod_cast le_top))).mono fun x hx ↦ hx
  · have hs : ContDiffOn ℝ ∞ e.symm e.target := fun y hy ↦ by
      have hv : e₀.symm y ∈ V := hy.2
      obtain ⟨B, hB⟩ := hv.2
      have hdB : HasFDerivAt e₀ (B : E →L[ℝ] E) (e₀.symm y) := by
        rw [hcoe, hB]
        exact (hφ.differentiable (by simp) _).hasFDerivAt
      exact (e₀.contDiffAt_symm hy.1 hdB (hcoe ▸ hφ.contDiffAt)).contDiffWithinAt
    exact Canon.Bordism.isSmoothAlongFibres_iff_forall.2 fun k ↦
      (Canon.Bordism.IsContDiffAlongFibres.of_contDiffOn e.open_target
        (hs.of_le (mod_cast le_top))).mono fun x hx ↦ hx
  · have hmem : q.1 ∈ S ↔ F q.1 = 0 := by
      have h := Set.ext_iff.1 hz q.1
      simpa [hq.1.2.1] using h
    have hval : ((e.prod (OpenPartialHomeomorph.refl PUnit.{1})) q).1 = φ q.1 :=
      congrFun hcoe q.1
    rw [hval]
    show q.1 ∈ S ∧ q.2 ∈ univ ↔ A (φ q.1) = 0
    rw [hAφ, hmem]
    exact and_iff_left (mem_univ _)

end HigherBord
