/-
Cauchy-Riemann operators of complex dimension one with the complex structure `i` and a term
`i a(t)` of order zero.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Model.StripSolution

/-!
# Scalar operators of representatives

A representative in dimension one whose complex structure reads `i` in its frame and whose
potential is `i a(t)` has the operator `ξ ↦ i (-i ∂ξ/∂s + ∂ξ/∂t + a ξ)`.

## Main results

* `FloerAnalysis.Orientation.IsScalarRep.surjOn`: it is onto.
* `FloerAnalysis.Orientation.IsScalarRep.exists_kernel`: its kernel is that of the constant mode.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]

/-- The complex structure reads `i` in the frame and the potential is `i a(t)`. -/
structure IsScalarRep (r : StripRep 1 X)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    (a : ℝ → ℝ) : Prop where
  structure_eq : ∀ p ∈ HeegaardFloer.strip, ∀ w : Fin 1 → ℂ,
    r.coframe p (J p.1 (r.map p) (r.frame p w)) = Complex.I • w
  potential_eq : ∀ p ∈ HeegaardFloer.strip, ∀ w : Fin 1 → ℂ,
    r.potential p w = (Complex.I * a p.2) • w

/-- The one coordinate. -/
def coord : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj 0

/-- A complex number as a vector. -/
def single : ℂ →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ

@[simp]
theorem coord_apply (w : Fin 1 → ℂ) : coord w = w 0 := rfl

@[simp]
theorem single_apply (z : ℂ) (k : Fin 1) : single z k = z := rfl

theorem IsDecaying.coord {m : ℕ} {f : ℝ × ℝ → Fin 1 → ℂ} (hf : IsDecaying m f) :
    IsDecaying m fun p => f p 0 :=
  hf.clm_comp Orientation.coord

theorem isRapid_coord {f : ℝ × ℝ → Fin 1 → ℂ} (hf : f ∈ stripTargets 1) :
    IsRapid fun p => f p 0 :=
  fun m => ((mem_stripTargets_iff.1 hf).2 m).coord

open Classical in
/-- A scalar function as a section. -/
def toSection (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Fin 1 → ℂ :=
  if p ∈ HeegaardFloer.strip then single (f p) else 0

theorem toSection_apply {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (k : Fin 1) :
    toSection f p k = f p := by
  simp [toSection, hp]

theorem toSection_mem_stripTargets {f : ℝ × ℝ → ℂ} (hf : IsRapid f) :
    toSection f ∈ stripTargets 1 := by
  refine mem_stripTargets_iff.2 ⟨fun p hp => by simp [toSection, hp], fun m => ?_⟩
  exact ((hf m).clm_comp single).congr fun p hp => by simp [toSection, hp]

theorem toSection_mem_stripSections {f : ℝ × ℝ → ℂ} (hf : IsRapid f)
    (h0 : ∀ t, (f (0, t)).im = 0 ∧ (f (1, t)).im = 0) : toSection f ∈ stripSections 1 := by
  refine ⟨toSection_mem_stripTargets hf, fun t => ⟨fun k => ?_, fun k => ?_⟩⟩
  · rw [toSection_apply (mem_strip ⟨le_rfl, zero_le_one⟩)]
    exact (h0 t).1
  · rw [toSection_apply (mem_strip ⟨zero_le_one, le_rfl⟩)]
    exact (h0 t).2

variable {r : StripRep 1 X}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}

theorem IsScalarRep.operator_apply {a : ℝ → ℝ} (h : IsScalarRep r J a)
    {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : DifferentiableOn ℝ ξ HeegaardFloer.strip) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) :
    r.operator J ξ p 0 = Complex.I * modeOperator a (fun q => ξ q 0) p := by
  have hd : fderivWithin ℝ (fun q => ξ q 0) HeegaardFloer.strip p =
      coord.comp (fderivWithin ℝ ξ HeegaardFloer.strip p) :=
    (coord.hasFDerivAt.comp_hasFDerivWithinAt p (hξ p hp).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_strip p hp)
  simp only [StripRep.operator, if_pos hp, modeOperator, dsWithin, dtWithin, hd,
    h.structure_eq p hp, h.potential_eq p hp, ContinuousLinearMap.comp_apply, coord_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (fderivWithin ℝ ξ HeegaardFloer.strip p (1, 0) 0) * Complex.I_sq

/-- The operator is onto. -/
theorem IsScalarRep.surjOn (A : Coefficient) (h : IsScalarRep r J A.toFun) :
    SurjOn (r.operator J) (stripSections 1) (stripTargets 1) := by
  intro g hg
  obtain ⟨ξ, hξ, hξ0, heq⟩ := A.exists_solution ((isRapid_coord hg).const_mul (-Complex.I))
  have hs := toSection_mem_stripSections hξ hξ0
  refine ⟨_, hs, funext fun p => ?_⟩
  by_cases hp : p ∈ HeegaardFloer.strip
  · funext k
    rw [Subsingleton.elim k 0, h.operator_apply (hs.1.2.1.differentiableOn (by simp)) hp]
    have e : modeOperator A.toFun (fun q => toSection ξ q 0) p = modeOperator A.toFun ξ p := by
      have he : EqOn (fun q => toSection ξ q 0) ξ HeegaardFloer.strip := fun q hq =>
        toSection_apply hq 0
      simp only [modeOperator, dsWithin, dtWithin, fderivWithin_congr he (he hp)]
      rw [toSection_apply hp]
    rw [e, heq hp]
    linear_combination (-(g p 0)) * Complex.I_sq
  · rw [hg.1 p hp]
    simp [StripRep.operator, hp]

/-- The kernel is that of the constant mode. -/
theorem IsScalarRep.exists_kernel (A : Coefficient) (h : IsScalarRep r J A.toFun)
    {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ stripSections 1) (h0 : r.operator J ξ = 0) :
    ∃ c : ℝ → ℝ, (∀ t, HasDerivAt c (-(A.toFun t * c t)) t) ∧ (∃ C, ∀ t, |c t| ≤ C) ∧
      ξ = toSection fun p => (c p.2 : ℂ) := by
  obtain ⟨c, hc, hb, heq⟩ := A.exists_eq_zeroMode (isRapid_coord hξ.1)
    (fun t => ⟨(hξ.2 t).1 0, (hξ.2 t).2 0⟩) (fun p hp => by
      have := congrFun (congrFun h0 p) 0
      rw [h.operator_apply (hξ.1.2.1.differentiableOn (by simp)) hp] at this
      simpa [Complex.I_ne_zero] using this)
  refine ⟨c, hc, hb, funext fun p => ?_⟩
  by_cases hp : p ∈ HeegaardFloer.strip
  · funext k
    rw [toSection_apply hp, Subsingleton.elim k 0]
    exact heq hp
  · rw [hξ.1.1 p hp]
    simp [toSection, hp]

end FloerAnalysis.Orientation
