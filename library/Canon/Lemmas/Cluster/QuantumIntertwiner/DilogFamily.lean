import Canon.Lemmas.Cluster.QuantumIntertwiner.TorusSystem
import Canon.Lemmas.Published5.SchwartzAction.FlipStep

/-!
# The ratio of quantum dilogarithms of a mutation and Laurent polynomials

## Main results

* `Cluster.IsQuantumDouble.exists_family_dilogFactor`
-/

open Complex QuantumTeichmuller Published5.SchwartzAction
open scoped BoundedContinuousFunction Real

noncomputable section

namespace Cluster.IsQuantumDouble

open Feed.QuantumTorus Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The ratio of quantum dilogarithms of a mutation.** It is a value of an analytic family of
operators that for small scales carry Laurent polynomials to each other if monomial by monomial they
differ by the ratios of quantum dilogarithms of the quantum mutation. -/
theorem exists_family_dilogFactor (f : Feed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I) :
    ∃ Z : ℂ → Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I, DifferentiableOn ℂ Z {s | 0 < s.re} ∧
      Z 1 = f.toRationalFeed.dilogFactor ħ k ∧
      ∀ {A : Skein.QuantumTorus _ Feed.laurentRoot (doubleFeed f).torusForm} {κ : Type*}
        {S : Finset κ} {c : κ → LaurentPolynomial ℚ} {y : κ → I ⊕ I → ℤ},
        toFractionField Feed.laurentRoot (doubleFeed f).torusForm A = ∑ i ∈ S, c i •
          (dilogRatio (qk f k) (gen f (tildeVec f k)) (expT k (y i)) *
            ((dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1)) (expX f k (y i)))⁻¹ *
              gen f (y i))) →
          Carries (ħ / lcmD f) (torusSystem f ħ) (torusSystem f ħ) (fun s => Z s) A
            (∑ i ∈ S, c i • e Feed.laurentRoot (doubleFeed f).torusForm (y i)) := by
  have hd : (0 : ℝ) < f.d k := by exact_mod_cast f.d_pos k
  have hD : 0 < lcmD f / f.d k := Nat.pos_of_ne_zero fun h =>
    FurtherTheorems.QuantumDouble.scale_ne_zero f k (by rw [h, Nat.cast_zero])
  have hN : (0 : ℝ) < lcmD f := by
    have := Nat.pos_of_div_pos hD
    exact_mod_cast this
  obtain ⟨φ, hφ, hφ'⟩ := exists_parameter_family (div_pos hħ hd)
  set hW := f.toRationalFeed.weylSystem_doubleSystem ħ
  have hparam : ∀ s : ℝ, ((lcmD f / f.d k : ℕ) : ℝ) * (s ^ 2 * (ħ / lcmD f)) =
      s ^ 2 * (ħ / f.d k) := fun s => by
    rw [Nat.cast_div (d_dvd_lcmD f k) hd.ne']
    field_simp
  have hφs : ∀ s : ℝ, 0 < s → φ s = (fockGoncharovPhiLine (((lcmD f / f.d k : ℕ) : ℝ) *
      (s ^ 2 * (ħ / lcmD f)))).compContinuous ⟨fun y => s * y, by fun_prop⟩ := fun s hs => by
    rw [hparam]
    ext y
    exact hφ' s hs y
  set k₁ : I ⊕ I → ℝ := fun a => tildeVec f k a with hk₁
  set k₂ : I ⊕ I → ℝ := fun a => (Pi.single (Sum.inr k) 1 : I ⊕ I → ℤ) a with hk₂
  have e₁ : coordPair I k₁ = doubleXTilde f.ε k := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
      simp [coordPair, doubleXTilde, xFrame, hk₁, tildeVec, Pi.single_apply]
  have e₂ : coordPair I k₂ = doubleX k := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
      simp [coordPair, doubleX, xFrame, hk₂, Pi.single_apply]
  refine ⟨fun s => calculusCLM (hW.group (coordPair I k₂)) (φ s) *
    calculusCLM (hW.group (coordPair I k₁)) (star (φ ((starRingEnd ℂ) s))), ?_, ?_,
    fun {A κ S c y} h => ?_⟩
  · have h1 : DifferentiableOn ℂ (fun s => star (φ ((starRingEnd ℂ) s))) {s | 0 < s.re} :=
      fun s hs => by
        have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
        have h2 := (hφ.differentiableAt (hU.mem_nhds (show 0 < ((starRingEnd ℂ) s).re by
          simpa using hs))).star_conj
        rw [Complex.conj_conj] at h2
        exact h2.differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun s => calculusCLM (hW.group (coordPair I k₂)) (φ s))
        {s | 0 < s.re} :=
      (calculusCLM (hW.group (coordPair I k₂))).differentiable.comp_differentiableOn hφ
    have h3 : DifferentiableOn ℂ (fun s => calculusCLM (hW.group (coordPair I k₁))
        (star (φ ((starRingEnd ℂ) s)))) {s | 0 < s.re} :=
      (calculusCLM (hW.group (coordPair I k₁))).differentiable.comp_differentiableOn h1
    exact h2.clm_comp h3
  · have h1 : φ 1 = fockGoncharovPhiLine (ħ / f.d k) := by
      ext y
      have := hφ' 1 one_pos y
      simpa using this
    rw [RationalFeed.dilogFactor_eq]
    simp only [map_one, h1, e₁, e₂]
    rfl
  · have key := carries_ratio (t := Feed.laurentRoot) (ω := (doubleFeed f).torusForm)
      (W := torusSystem f ħ) (σ := scaledSkew (doubleFeed f)) (b₁ := tildeVec f k)
      (b₂ := Pi.single (Sum.inr k) 1) (k₁ := k₁) (k₂ := k₂) (ħ := ħ / lcmD f)
      (D := lcmD f / f.d k) (w := fun m => (expT k m, expX f k m))
      (fun a b => scaledSkew_antisymm _ a b) (torusForm_apply f) (div_pos hħ hN)
      (torusSystem_mul f ħ) (fun _ => rfl) (fun _ => rfl) (unitaryGroup_torusSystem f ħ k₁)
      (unitaryGroup_torusSystem f ħ k₂) hD (tildeVec_ne_zero f k) (single_ne_zero _)
      (by rw [form_single_inr, expX_apply]; simp [tildeVec, ε_self, Pi.single_apply])
      (form_tildeVec f k) (form_single_inr f k) h
    refine key.congr fun s hs => ?_
    rw [calculus_unitaryGroup_torusSystem, calculus_unitaryGroup_torusSystem, ← hφs s hs]
    have h1 : (star (fockGoncharovPhiLine (((lcmD f / f.d k : ℕ) : ℝ) *
        (s ^ 2 * (ħ / lcmD f))))).compContinuous ⟨fun y => s * y, by fun_prop⟩ = star (φ s) := by
      rw [hφs s hs]
      rfl
    rw [h1]
    simp only [conj_ofReal]
    rfl

end Cluster.IsQuantumDouble
