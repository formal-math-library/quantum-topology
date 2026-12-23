/-
Framings of Cauchy-Riemann operators on the strip with one equation and no unknown.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.InstantonFloer.RelSignCocycle

/-!
# Framings by one equation

The sections that decay form subspaces, on which the operator of a representative is linear.  Two
framings with no unknown and one equation that are both positive on an element of the kernel have
relative sign one.

## Main results

* `FloerAnalysis.Orientation.isLinearOn_operator`: the operator is linear on the sections.
* `FloerAnalysis.Orientation.relSign_eq_one_of_pos`: the sign comparison.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The strip has unique derivatives at its points. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ HeegaardFloer.strip :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- A bound by a decaying exponential is a bound by a slower one, with non-negative constant. -/
theorem exp_bound_mono {δ δ' C a : ℝ} (hδ : δ ≤ δ') (t : ℝ)
    (h : a ≤ C * Real.exp (-δ' * |t|)) : a ≤ |C| * Real.exp (-δ * |t|) := by
  refine h.trans ?_
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (abs_nonneg _)
  have := abs_nonneg t
  nlinarith

/-- The sections that decay, as a subspace. -/
def targetSubmodule (d : ℕ) : Submodule ℝ (ℝ × ℝ → Fin d → ℂ) where
  carrier := stripTargets d
  zero_mem' := by
    refine ⟨fun _ _ => rfl, contDiffOn_const, fun n => ⟨1, one_pos, 0, fun p _ => ?_⟩⟩
    rw [Pi.zero_def, iteratedFDerivWithin_fun_zero]
    simp
  add_mem' := by
    rintro f g ⟨hf0, hf, hfd⟩ ⟨hg0, hg, hgd⟩
    refine ⟨fun p hp => by simp [hf0 p hp, hg0 p hp], hf.add hg, fun n => ?_⟩
    obtain ⟨δ, hδ, C, hC⟩ := hfd n
    obtain ⟨δ', hδ', C', hC'⟩ := hgd n
    refine ⟨min δ δ', lt_min hδ hδ', |C| + |C'|, fun p hp => ?_⟩
    rw [iteratedFDerivWithin_add_apply ((hf p hp).of_le (by exact_mod_cast le_top))
      ((hg p hp).of_le (by exact_mod_cast le_top)) uniqueDiffOn_strip hp, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (exp_bound_mono (min_le_left _ _) _ (hC p hp))
      (exp_bound_mono (min_le_right _ _) _ (hC' p hp)))
  smul_mem' := by
    rintro c f ⟨hf0, hf, hfd⟩
    refine ⟨fun p hp => by simp [hf0 p hp], hf.const_smul c, fun n => ?_⟩
    obtain ⟨δ, hδ, C, hC⟩ := hfd n
    refine ⟨δ, hδ, |c| * C, fun p hp => ?_⟩
    rw [iteratedFDerivWithin_const_smul_apply ((hf p hp).of_le (by exact_mod_cast le_top))
      uniqueDiffOn_strip hp, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC p hp) (abs_nonneg c)

/-- The sections that decay and are real on the edges, as a subspace. -/
def sectionSubmodule (d : ℕ) : Submodule ℝ (ℝ × ℝ → Fin d → ℂ) where
  carrier := stripSections d
  zero_mem' := ⟨(targetSubmodule d).zero_mem, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨(targetSubmodule d).add_mem hf hg, fun t =>
      ⟨fun k => by simp [(hf' t).1 k, (hg' t).1 k], fun k => by simp [(hf' t).2 k, (hg' t).2 k]⟩⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨(targetSubmodule d).smul_mem c hf, fun t =>
      ⟨fun k => by simp [(hf' t).1 k], fun k => by simp [(hf' t).2 k]⟩⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operator of a representative is linear on the sections. -/
theorem isLinearMap_operator (r : StripRep d X)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    IsLinearMap ℝ fun u : sectionSubmodule d => r.operator J u := by
  have hd : ∀ (u : sectionSubmodule d), ∀ p ∈ HeegaardFloer.strip,
      DifferentiableWithinAt ℝ (u : ℝ × ℝ → Fin d → ℂ) HeegaardFloer.strip p := fun u p hp =>
    (u.2.1.2.1 p hp).differentiableWithinAt (by simp)
  constructor
  · intro u v
    funext p
    by_cases hp : p ∈ HeegaardFloer.strip
    · simp only [StripRep.operator, if_pos hp, Pi.add_apply, Submodule.coe_add,
        fderivWithin_add (uniqueDiffOn_strip p hp) (hd u p hp) (hd v p hp),
        add_apply, map_add]
      erw [map_add, map_add]
      abel
    · simp [StripRep.operator, hp]
  · intro c u
    funext p
    by_cases hp : p ∈ HeegaardFloer.strip
    · simp only [StripRep.operator, if_pos hp, Pi.smul_apply, Submodule.coe_smul,
        fderivWithin_const_smul (uniqueDiffOn_strip p hp) (hd u p hp),
        smul_apply, map_smul]
      erw [map_smul, map_smul]
      simp [smul_add]
    · simp [StripRep.operator, hp]

/-- The operator of a representative is linear on the sections, with decaying right-hand sides. -/
theorem isLinearOn_operator (r : StripRep d X)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    IsLinearOn (r.operator J) (stripSections d) (stripTargets d) :=
  ⟨⟨sectionSubmodule d, rfl, isLinearMap_operator r J⟩, targetSubmodule d, rfl⟩

/-- Two framings with no unknown and one equation, both positive on a vector of the kernel, give
one orientation: that of the vector. -/
theorem relSign_eq_one_of_pos {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0)
    (hfm : f.m = 0) (hfn : f.n = 1) (hgm : g.m = 0) (hgn : g.n = 1)
    {v : U} (hv : v ∈ U0) (hDv : D v = 0) (hfv : ∀ i, 0 < f.Q v i) (hgv : ∀ i, 0 < g.Q v i) :
    relSign D (U0 : Set U) T0 Q0 f g = 1 := by
  obtain ⟨m, n, ψ, Q, A⟩ := f
  obtain ⟨m', n', ψ', Q', A'⟩ := g
  obtain rfl : m = 0 := hfm
  obtain rfl : m' = 0 := hgm
  obtain rfl : n = 1 := hfn
  obtain rfl : n' = 1 := hgn
  rw [relSign_eq hD hf hg (μ := 0) (ν := 1) (a := 0) (b := 0) rfl rfl rfl rfl]
  set f : Border U T := ⟨0, 1, ψ, Q, A⟩
  set g : Border U T := ⟨0, 1, ψ', Q', A'⟩
  have H := hg.isUniquelySolvable_pad 0 (μ := 0) (ν := 1) rfl rfl
  have hQf : ∀ u i, f.padQ 1 u i = Q u i := fun u i => dif_pos i.isLt
  have hQg : ∀ u i, g.padQ 1 u i = Q' u i := fun u i => dif_pos i.isLt
  have hb : 0 < Q' v 0 := hgv 0
  have hcQ : ∀ i, Q' ((Q' v 0)⁻¹ • v) i = 1 := fun i => by
    have := congrFun (hg.2.2.2.1 (Q' v 0)⁻¹ v hv) i
    rw [Subsingleton.elim i 0] at this ⊢
    exact this.trans (inv_mul_cancel₀ hb.ne')
  have hDcv : D ((Q' v 0)⁻¹ • v) = 0 := by
    have := hD.map_smul (Q' v 0)⁻¹ ⟨v, hv⟩
    simpa [hDv] using this
  have hsolve : Border.solve D (U0 : Set U) (g.padψ 0) (g.padQ 1) (g.padM 0 1)
      (0, Pi.single 0 1) = ((Q' v 0)⁻¹ • v, 0) := by
    refine Border.solve_eq (H.existsUnique 0 T0.zero_mem _) ⟨U0.smul_mem _ hv, ?_⟩
    refine Prod.ext (by simp [Border.extend, hDcv]) (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa [Border.extend, hQg] using hcQ 0
  have hdet : (Border.compMatrix D (U0 : Set U) (f.padψ 0) (g.padψ 0) (f.padQ 1) (g.padQ 1)
      (f.padM 0 1) (g.padM 0 1)).det = (Q' v 0)⁻¹ * Q v 0 := by
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) (Sum.inr 0 : Fin 0 ⊕ Fin 1)]
    have hQc : Q ((Q' v 0)⁻¹ • v) 0 = (Q' v 0)⁻¹ * Q v 0 :=
      congrFun (hf.2.2.2.1 (Q' v 0)⁻¹ v hv) 0
    simp [Border.compMatrix, hsolve, hQf, hQg, hcQ 0, hQc]
  have hpos : 0 < Q v 0 := hfv 0
  rw [hdet, sign_pos (mul_pos (inv_pos.2 hb) hpos)]
  rfl

end FloerAnalysis.Orientation
