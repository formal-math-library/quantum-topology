/-
Reeb flows in normal form near their short closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Step
import Canon.Lemmas.Manifold3.ReebFlow

/-!
# Flat structures

If the Reeb flow near the short closed orbits is linear and in normal form, then the tubes about
them are linear tubes.

## Main results

* `EmbeddedContact.Flat.exists_isFlatBelow`: the linear tubes.
-/

open Complex Set Manifold3
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

/-- The rotation and the shear of a field in normal form. -/
private theorem IsNormalForm.exists_flow {T : ℝ} (hT : 0 < T) {B : ℝ → ℂ →L[ℝ] ℂ}
    (hB : IsNormalForm T B) : ∃ (ν : ℝ → ℝ) (μ : ℝ → ℂ), ContDiff ℝ ∞ ν ∧ ContDiff ℝ ∞ μ ∧
      (∀ t, ν (t + T) = ν t ∧ μ (t + T) = μ t) ∧ (∀ t z, I * B t z = flow (ν t) (μ t) z) ∧
      ((∃ c : ℝ, ∀ t, ν t = c ∧ μ t = 0) ∨ ∃ k c : ℝ, 0 < c ∧ exp (2 * I * k * T) = 1 ∧
        ∀ t, ν t = k ∧ μ t = c * exp (2 * I * k * t)) := by
  rcases hB with ⟨c, hc⟩ | ⟨k, l, hl, hk⟩
  · refine ⟨fun _ => c, fun _ => 0, contDiff_const, contDiff_const, fun _ => ⟨rfl, rfl⟩,
      fun t z => ?_, .inl ⟨c, fun _ => ⟨rfl, rfl⟩⟩⟩
    rw [hc, flow, zero_mul, add_zero, mul_assoc]
  · have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    have h1 : exp (2 * I * (Real.pi * k / T : ℝ) * T) = 1 :=
      exp_eq_one_iff.2 ⟨k, by push_cast; field_simp⟩
    have hof : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := ofRealCLM.contDiff
    refine ⟨fun _ => Real.pi * k / T, fun t => l * exp (2 * I * (Real.pi * k / T : ℝ) * t),
      contDiff_const, by fun_prop, fun t => ⟨rfl, ?_⟩, fun t z => ?_,
      .inr ⟨Real.pi * k / T, l, hl, h1, fun t => ⟨rfl, rfl⟩⟩⟩
    · simp only [ofReal_add, mul_add, exp_add, h1, mul_one]
    · rw [hk, flow]
      congr 4
      push_cast
      ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ι : Type*} {T : ι → ℝ}
  {Ψ : ι → ℝ × ℂ → M}

/-- **Framed tubes in normal form are linear tubes.** -/
theorem exists_isFlatBelow [T2Space M] [CompactSpace M]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
    (hR : IsReebFrame o he α v) {ρ : ι → ℝ} (hT : ∀ i, 0 < T i) {B : ι → ℝ → ℂ →L[ℝ] ℂ}
    (h : ∀ i, IsFramedTube e α (T i) (ρ i) (Ψ i) (quadratic (B i)))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hB : ∀ i, IsNondegenerateLoop (T i) (B i)) (hB' : ∀ i, IsNormalForm (T i) (B i)) {L : ℝ}
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0)) :
    ∃ S : ι → LinearTube e, IsFlatBelow v L S ∧
      ∀ i, (S i).toFun = Ψ i ∧ (S i).period = T i ∧ (S i).radius = ρ i ∧
        ∀ t z, B i t z = (S i).rotation t * z - I * (S i).shear t * star z := by
  have hc (i : ι) (p : ℝ × ℂ) :
      1 - quadratic (B i) p + ⟪p.2, gradient (fun w => quadratic (B i) (p.1, w)) p.2⟫ / 2 = 1 := by
    rw [gradient_quadratic (hB i).inner_right]
    exact sub_add_cancel _ _
  choose ν μ hν hμ hp hf hn using fun i => (hB' i).exists_flow (hT i)
  let S (i : ι) : LinearTube e :=
    { period := T i
      radius := ρ i
      rotation := ν i
      shear := μ i
      toFun := Ψ i
      period_pos := hT i
      radius_pos := (h i).radius_pos
      contDiff_rotation := hν i
      contDiff_shear := hμ i
      rotation_add := fun t => (hp i t).1
      shear_add := fun t => (hp i t).2
      contMDiffOn := (h i).contMDiffOn
      eq_iff := (h i).eq_iff
      mfderiv_line := fun p hp => by
        rw [(h i).frame_zero p hp, reebField, hc, gradient_quadratic (hB i).inner_right, hf,
          inv_one, one_smul]
      mfderiv_one := fun p hp => ((h i).frame_one p hp).symm
      mfderiv_I := fun p hp => ((h i).frame_two p hp).symm }
  refine ⟨S, ⟨fun i p hp => (h i).field_eq hR hp (by rw [hc]; exact one_ne_zero), hd,
    fun i k hk w hw hp => (hB i).eq_zero k hk w (fun t => ?_) hp, hn, fun γ hγ τ hτ hγτ => ?_⟩,
    fun i => ⟨rfl, rfl, rfl, fun t z => ?_⟩⟩
  · rw [hf]
    exact hw t
  · have h1 (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) = ∑ k, v (γ t) k • e k (γ t) :=
      (DFunLike.congr_fun (hγ t).mfderiv (1 : ℝ)).trans (one_smul ℝ _)
    obtain ⟨T', hT', hγ'⟩ := Reeb.exists_isReebOrbit hR.isContactForm (γ := γ)
      ⟨fun t => (hγ t).mdifferentiableAt, fun t => by rw [h1]; exact hR.isReebVector _⟩ hτ.1 hγτ
    obtain ⟨i, hi⟩ := hL γ T' hγ' (hT'.2.trans_lt hτ.2)
    obtain ⟨t, ht⟩ : γ 0 ∈ range fun t => Ψ i (t, 0) := hi ▸ mem_range_self 0
    exact ⟨i, t, ht.symm⟩
  · refine mul_left_cancel₀ I_ne_zero ((hf i t z).trans ?_)
    change I * ν i t * z + μ i t * star z = I * (ν i t * z - I * μ i t * star z)
    linear_combination μ i t * star z * I_mul_I

end EmbeddedContact.Flat
