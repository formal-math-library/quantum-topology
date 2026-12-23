/-
Links in a manifold as systems of curves, and isotopies as families of such systems.
-/
import Canon.Lemmas.Checks.StableReidemeister.Draws

/-!
# Links and core systems

A parametrised link in the interior of a manifold is a core system of period `2π`, and conversely;
an isotopy of links is a smooth family of core systems.  In a thickened surface the intermediate
links of an isotopy may be pushed off the boundary.
-/

open Set Function Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The differential of a curve run through at the speed `2π`. -/
theorem mfderiv_two_pi_mul {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (s v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (2 * Real.pi * s)) s v =
      mfderiv 𝓘(ℝ, ℝ) I γ (2 * Real.pi * s) (2 * Real.pi * v) := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun s => 2 * Real.pi * s) s =
      (mfderiv 𝓘(ℝ, ℝ) I γ (2 * Real.pi * s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) s) :=
    mfderiv_comp s ((hγ _).mdifferentiableAt (by simp)) h1.differentiableAt.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) s v = 2 * Real.pi * v := by
    rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv]
    exact (ContinuousLinearMap.toSpanSingleton_apply ℝ (2 * Real.pi) v).trans (mul_comm _ _)
  exact (congrArg (fun A => A v) h2).trans (congrArg (mfderiv 𝓘(ℝ, ℝ) I γ (2 * Real.pi * s)) h3)

/-- A link in the interior of a manifold is a core system. -/
theorem isCoreSystem_link (L : Knot.Link I M n) (h : ∀ i t, I.IsInteriorPoint (L i t)) :
    IsCoreSystem I fun i s => L i (2 * Real.pi * s) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (L.contMDiff i).comp (contDiff_const.mul contDiff_id).contMDiff, fun i s => ?_,
    fun i s => ?_, fun i j s s' hs => ?_, fun i s => h i _⟩
  · show L i (2 * Real.pi * (s + 1)) = _
    rw [mul_add, mul_one]
    exact L.periodic i _
  · refine (injective_iff_map_eq_zero _).2 fun (v : ℝ) hv => ?_
    have h1 := (mfderiv_two_pi_mul (L.contMDiff i) s v).symm.trans hv
    by_contra hv0
    refine L.mfderiv_ne_zero i (2 * Real.pi * s) (ContinuousLinearMap.ext_ring ?_)
    have h2 : mfderiv 𝓘(ℝ, ℝ) I (L i) (2 * Real.pi * s) ((2 * Real.pi * v) • (1 : ℝ)) = 0 := by
      rw [smul_eq_mul, mul_one]
      exact h1
    exact (smul_eq_zero.1 ((map_smul (mfderiv 𝓘(ℝ, ℝ) I (L i) (2 * Real.pi * s))
      (2 * Real.pi * v) (1 : ℝ)).symm.trans h2)).resolve_left (mul_ne_zero hpi hv0)
  · obtain ⟨hij, k, hk⟩ := L.injective' i j _ _ hs
    refine ⟨hij, -k, ?_⟩
    have h1 : (s - s' - k) * (2 * Real.pi) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_right hpi
    push_cast
    linarith

/-- The link given by a core system. -/
def linkOf [IsManifold I ∞ M] [T2Space M] {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) : Knot.Link I M n where
  toFun := c
  contMDiff' := hc.contMDiff_of_two_pi
  periodic' := hc.periodic_of_two_pi
  mfderiv_ne_zero' i t h := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 := mfderiv_two_pi_mul (hc.contMDiff_of_two_pi i) (t / (2 * Real.pi)) 1
    rw [mul_div_cancel₀ t hpi, h] at h1
    exact one_ne_zero (α := ℝ)
      ((injective_iff_map_eq_zero _).1 (hc.2.2.1 i (t / (2 * Real.pi))) (1 : ℝ) h1)
  injective' i j s t h := by
    obtain ⟨hij, k, hk⟩ := hc.sameParam_of_eq h
    exact ⟨hij, k, by linarith⟩

/-- Joined systems of curves are isotopic links. -/
theorem Joined.isotopicB [IsManifold I ∞ M] [T2Space M] {L L' : Knot.Link I M n}
    (h : Joined I L L') : L.IsotopicB L' := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨C, hC, h₀, h₁⟩ := h
  refine ⟨fun u => linkOf (hC.2 (step u) (step_mem_Icc u)), fun i => ?_,
    Knot.Link.ext fun i t => ?_, Knot.Link.ext fun i t => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × ℝ => (step p.1, p.2 / (2 * Real.pi)) :=
      (contDiff_step.contMDiff.comp contMDiff_fst).prodMk_space
        ((contDiff_id.div_const _).contMDiff.comp contMDiff_snd)
    have h2 := (hC.1 i).comp h1
    have h3 : ((fun q : ℝ × ℝ => C q.1 i (2 * Real.pi * q.2)) ∘
        fun p : ℝ × ℝ => (step p.1, p.2 / (2 * Real.pi))) = fun p : ℝ × ℝ => C (step p.1) i p.2 :=
      funext fun p => congrArg (C (step p.1) i) (mul_div_cancel₀ p.2 hpi)
    rw [h3] at h2
    exact h2
  · show C (step 0) i t = _
    rw [step_eq_zero (by norm_num), h₀]
  · show C (step 1) i t = _
    rw [step_eq_one (by norm_num), h₁]

/-- Isotopic links in the interior of a thickened surface without boundary are joined. -/
theorem joined_of_isotopicB [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    {L L' : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n}
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (hL' : ∀ i t, 0 < ((L' i t).2 : ℝ) ∧ ((L' i t).2 : ℝ) < 1) (h : L.IsotopicB L') :
    Joined (I.prod (𝓡∂ 1)) L L' := by
  obtain ⟨F, hF, rfl, rfl, hint⟩ := Virtual.Witnesses.exists_interior_family hL hL' h
  refine ⟨fun u => F u, ⟨fun i => ?_, fun u _ => isCoreSystem_link (F u) fun i t =>
    isInteriorPoint_thick_iff.2 ⟨BoundarylessManifold.isInteriorPoint, hint u i t⟩⟩, rfl, rfl⟩
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ => (q.1, 2 * Real.pi * q.2) :=
    contDiff_fst.contMDiff.prodMk (contDiff_const.mul contDiff_snd).contMDiff
  exact (hF i).comp h1

end Checks.StableReidemeister
