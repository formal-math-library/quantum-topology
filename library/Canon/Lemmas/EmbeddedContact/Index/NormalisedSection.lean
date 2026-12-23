/-
Sections of the contact planes of area one along closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Index.FramedFlow
import Canon.Lemmas.EmbeddedContact.Index.GenericZeros
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Normalised sections

A section `ψ` of the contact planes can be multiplied by a positive function so that the frame
`(ψ, J ψ)` has area one on a compact set without zeros of `ψ`.  The new section turns as the old one
along every closed orbit there.

## Main results

* `EmbeddedContact.exists_normalised_section`
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {K : Set M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth function that is positive on a compact set has a smooth positive inverse square root
there. -/
theorem exists_pos_sq_mul_eq_one {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hK : IsCompact K)
    (h0 : ∀ y ∈ K, 0 < h y) :
    ∃ c : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧ ∀ y ∈ K, c y ^ 2 * h y = 1 := by
  obtain ⟨ε, hε, hεh⟩ : ∃ ε > 0, ∀ y ∈ K, ε ≤ h y := by
    rcases K.eq_empty_or_nonempty with rfl | hK0
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hK0 hh.continuous.continuousOn
      exact ⟨h y, h0 y hy, fun z hz => hmin hz⟩
  let θ (t : ℝ) : ℝ := Real.smoothTransition (2 * t / ε - 1)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  let q (t : ℝ) : ℝ := θ t * t + (1 - θ t)
  have hq : ContDiff ℝ ∞ q := (hθ.mul contDiff_id).add (contDiff_const.sub hθ)
  have hq0 (t : ℝ) : 0 < q t := by
    have h1 : 0 ≤ θ t := Real.smoothTransition.nonneg _
    have h2 : θ t ≤ 1 := Real.smoothTransition.le_one _
    rcases le_or_gt t 0 with ht | ht
    · have h3 : θ t = 0 := Real.smoothTransition.zero_of_nonpos (by
        have := div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * t ≤ 0) hε.le
        linarith)
      simp [q, h3]
    · rcases h1.eq_or_lt with h3 | h3
      · simp [q, ← h3]
      · have := mul_pos h3 ht
        simp only [q]
        linarith
  refine ⟨fun x => (√(q (h x)))⁻¹, ?_, fun x => inv_pos.2 (Real.sqrt_pos.2 (hq0 _)), fun y hy => ?_⟩
  · exact (((hq.sqrt fun t => (hq0 t).ne').inv fun t => (Real.sqrt_pos.2 (hq0 t)).ne').contMDiff).comp
      hh
  · have h1 : θ (h y) = 1 := Real.smoothTransition.one_of_one_le (by
      have := (one_le_div hε).2 (hεh y hy)
      rw [mul_div_assoc]
      linarith)
    have h2 : q (h y) = h y := by simp [q, h1]
    change (√(q (h y)))⁻¹ ^ 2 * h y = 1
    rw [h2, inv_pow, Real.sq_sqrt (h0 y hy).le, inv_mul_cancel₀ (h0 y hy).ne']

/-- A section of the contact planes can be multiplied by a positive function so that the frame has
area one on a given compact set. -/
theorem exists_normalised_section (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hK : IsCompact K) (h0 : ∀ y ∈ K, ψ y ≠ 0) :
    ∃ ψ' : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => ψ' x) = 0) ∧ (∀ x, ψ' x = 0 ↔ ψ x = 0) ∧
      (∀ y ∈ K, Manifold.extDeriv (𝓡 3) α y ![ψ' y, J y (ψ' y)] = 1) ∧
      ∀ C ∈ reebOrbits α, IsFrameOn α ψ C → HasTurns α J ψ ψ' C 0 := by
  have hJψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, J x (ψ x)⟩ : TangentBundle (𝓡 3) M) :=
    fun x => IsSmoothEndomorphism.contMDiffAt_along hJ.1 (f := id) (hψ x)
  obtain ⟨c, hc, hc0, hcK⟩ := exists_pos_sq_mul_eq_one
    (hα.1.extDeriv.contMDiff_apply_vectorFields hψ hJψ) hK
    fun y hy => (hJ.2.2.2 y _ (hψα y)).2 (h0 y hy)
  have h1 (x : M) (v : TangentSpace (𝓡 3) x) : α x (fun _ => c x • v) = c x * α x (fun _ => v) :=
    (map_smul ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm
      (α x)) (c x) v)
  refine ⟨fun x => c x • ψ x, hc.smul_section hψ, fun x => by rw [h1, hψα, mul_zero], fun x => ?_,
    fun y hy => ?_, ?_⟩
  · exact smul_eq_zero_iff_right (M := EuclideanSpace ℝ (Fin 3)) (hc0 x).ne'
  · have h2 : ![c y • ψ y, J y (c y • ψ y)] = fun i => (fun _ => c y) i • ![ψ y, J y (ψ y)] i :=
      funext fun i => by fin_cases i <;> simp
    rw [h2, ContinuousAlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact hcK y hy
  · rintro C ⟨γ, T, hγ, rfl⟩ hψC
    have h2 (t : ℝ) : frameCoord α J ψ (γ t) (c (γ t) • ψ (γ t)) = c (γ t) := by
      have h3 : frameVector J ψ (γ t) (c (γ t)) = c (γ t) • ψ (γ t) :=
        (congrArg₂ (· + ·) rfl (zero_smul ℝ _)).trans (add_zero _)
      exact h3 ▸ frameCoord_frameVector hα hJ hψC (mem_range_self t) (c (γ t))
    refine ⟨γ, T, fun _ => 0, hγ, rfl, continuous_const, fun t => ?_, by simp⟩
    rw [h2]
    simp [abs_of_pos (hc0 (γ t))]

end EmbeddedContact
