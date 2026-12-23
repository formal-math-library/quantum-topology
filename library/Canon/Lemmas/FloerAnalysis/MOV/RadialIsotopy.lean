/-
The radial isotopy of a circle at the only puncture of a disc to the rim of the disc.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MOV.PlaneExchange
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.CircleImmersion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial isotopies

In a plane model of a surface cut along disjoint circles let one circle be at the puncture `0`
and let a closed disc about `0` hold no other puncture.  The circle is isotopic to the image of
the rim of the disc, through circles off the others and off every set that misses the disc.

## Main results

* `FloerAnalysis.isSmoothEmbedding_roundCircle`: round circles embed.
* `FloerAnalysis.isSmoothCircleIsotopy_radial`: the isotopy.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X]

/-- An immersion of a neighbourhood of a round circle which is injective on it embeds it. -/
theorem isSmoothEmbedding_roundCircle {f : ℂ → X} {U : Set ℂ} (hU : IsOpen U) {r : ℝ}
    (hr : 0 < r) (hsub : sphere (0 : ℂ) r ⊆ U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    (hf' : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) (hi : InjOn f (sphere 0 r)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => f ((r : ℂ) * u) := by
  have hmem : ∀ u : Circle, (r : ℂ) * u ∈ sphere (0 : ℂ) r := fun u => by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hr.le]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hsc : ContDiff ℝ ∞ fun z : ℂ => (r : ℂ) * z := contDiff_const.mul contDiff_id
  have hat : ∀ u : Circle, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ((r : ℂ) * u) := fun u =>
    hf.contMDiffAt (hU.mem_nhds (hsub (hmem u)))
  have hsd : ∀ z : ℂ, Injective (fderiv ℝ (fun z : ℂ => (r : ℂ) * z) z) := fun z => by
    have hd : HasFDerivAt (fun z : ℂ => (r : ℂ) * z) ((r : ℂ) • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_mul (r : ℂ)
    rw [hd.fderiv]
    intro a b hab
    exact mul_left_cancel₀ hrC (by simpa using hab)
  have hcomp : ∀ u : Circle, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => f ((r : ℂ) * z)) u :=
    fun u => (hat u).comp (f := fun z : ℂ => (r : ℂ) * z) _ hsc.contDiffAt.contMDiffAt
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (fun u => (hcomp u).comp (f := fun u : Circle => (u : ℂ)) u
      (Manifold.contMDiff_circle_coe u))
    (fun u v h => Subtype.ext (mul_left_cancel₀ hrC (hi (hmem u) (hmem v) h))) fun u => ?_
  rw [show (fun u : Circle => f ((r : ℂ) * u)) =
    (fun z => f ((r : ℂ) * z)) ∘ fun u : Circle => (u : ℂ) from rfl,
    mfderiv_comp u ((hcomp u).mdifferentiableAt (by simp))
      ((Manifold.contMDiff_circle_coe (n := ∞) u).mdifferentiableAt (by simp))]
  exact (injective_mfderiv_comp_plane (ψ := fun z : ℂ => (r : ℂ) * z) hsc.contDiffAt (hsd _)
    (hat u) (hf' _ (hsub (hmem u)))).comp (Surface.CircleImmersion.injective_mfderiv_coe u)

/-- Without further punctures in the disc of radius `R` the circle at the origin is moved
radially to the rim, off the other circles and every set which misses the disc. -/
theorem isSmoothCircleIsotopy_radial {n : ℕ} {avoid : Set X} {γ γ' : Fin n → Circle → X}
    {j : Fin n}
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i) ∧ Disjoint (range (γ i)) avoid)
    (hγd : Pairwise fun i l => Disjoint (range (γ i)) (range (γ l)))
    {f : ℂ → X} {P : Set ℂ} (hP : IsClosed P) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ)
    (hf' : ∀ z ∈ Pᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) (hfi : InjOn f Pᶜ)
    (hγf : ∀ l, Disjoint (range (γ l)) (f '' Pᶜ)) {A : ℂ → X} {e : ℝ}
    (hend : IsSmoothEnd 𝓘(ℝ, ℂ) f 0 0 A e) (hA : A '' sphere 0 1 = range (γ j))
    {R : ℝ} (hR : 0 < R) (hin : ∀ z ∈ P, ‖z‖ ≤ R → z = 0)
    (hb : ∀ z ∉ P, ‖z‖ ≤ R → f z ∉ avoid)
    (hl : ∀ l, l ≠ j → range (γ' l) = range (γ l)) (hJ : range (γ' j) = f '' sphere 0 R) :
    IsSmoothCircleIsotopy avoid γ γ' := by
  classical
  set ρ : ℝ → ℝ := fun t => R * Real.smoothTransition t with hρdef
  have hρd : ContDiff ℝ ∞ ρ := contDiff_const.mul Real.smoothTransition.contDiff
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => mul_nonneg hR.le (Real.smoothTransition.nonneg t)
  have hρR : ∀ t, ρ t ≤ R := fun t => mul_le_of_le_one_right hR.le (Real.smoothTransition.le_one t)
  have hsph : ∀ s, 0 < s → s ≤ R → sphere (0 : ℂ) s ⊆ Pᶜ := fun s hs hsR z hz hzP => by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hin z hzP (hz.trans_le hsR), norm_zero] at hz
    linarith
  have hnorm : ∀ (s : ℝ) (u : Circle), 0 ≤ s → ‖(s : ℂ) * u‖ = s := fun s u hs => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs]
  have hagree : ∀ (s : ℝ) (u : Circle), 0 < s → s < e →
      A (((1 + s : ℝ) : ℂ) * u) = f ((s : ℂ) * u) := fun s u hs hse => by
    have hn := hnorm (1 + s) u (by linarith)
    rw [hend.eq _ (show |‖_‖ - 1| < e by rw [hn, add_sub_cancel_left, abs_of_pos hs]; exact hse)
      (by rw [hn]; linarith), zero_add, radialMap, hn, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul]
    congr 3
    have : (1 + s : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  set G : ℝ × Circle → X := fun p => if ρ p.1 < e / 2 then A (((1 + ρ p.1 : ℝ) : ℂ) * p.2)
    else f ((ρ p.1 : ℂ) * p.2) with hG
  have hrun : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle => (a p.1 : ℂ) * p.2 := by
    intro a ha
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle => a p.1 • (p.2 : ℂ) :=
      (ha.contMDiff.comp contMDiff_fst).smul (Manifold.contMDiff_circle_coe.comp contMDiff_snd)
    simpa only [Complex.real_smul] using h1
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ G := fun p => by
    rcases lt_or_ge (ρ p.1) e with hp | hp
    · have hmem : |‖((1 + ρ p.1 : ℝ) : ℂ) * p.2‖ - 1| < e := by
        rw [hnorm _ _ (by linarith [hρ0 p.1]), add_sub_cancel_left, abs_of_nonneg (hρ0 _)]
        exact hp
      refine (((hend.contMDiffOn.contMDiffAt ((isOpen_unitAnnulus _).mem_nhds hmem)).comp p
        (hrun (fun t => 1 + ρ t) (contDiff_const.add hρd) p))).congr_of_eventuallyEq ?_
      filter_upwards [((hρd.continuous.comp continuous_fst).tendsto p).eventually
        (gt_mem_nhds hp)] with q hq
      have hq' : ρ q.1 < e := hq
      simp only [hG, Function.comp_apply]
      split_ifs with h
      · rfl
      · exact (hagree _ _ (by linarith [hend.pos, not_lt.1 h]) hq').symm
    · have hpos : 0 < ρ p.1 := hend.pos.trans_le hp
      have hmem : (ρ p.1 : ℂ) * p.2 ∈ Pᶜ :=
        hsph _ hpos (hρR _) (mem_sphere_zero_iff_norm.2 (hnorm _ _ hpos.le))
      refine (((hf.contMDiffAt (hP.isOpen_compl.mem_nhds hmem)).comp p
        (hrun ρ hρd p))).congr_of_eventuallyEq ?_
      filter_upwards [((hρd.continuous.comp continuous_fst).tendsto p).eventually
        (lt_mem_nhds (show e / 2 < ρ p.1 by linarith [hend.pos]))] with q hq
      have hq' : e / 2 < ρ q.1 := hq
      simp only [hG, if_neg hq'.not_gt, Function.comp_apply]
  have hstage : ∀ t, (ρ t = 0 ∧ (fun u => G (t, u)) = fun u : Circle => A ((1 : ℝ) * u)) ∨
      (0 < ρ t ∧ (fun u => G (t, u)) = fun u : Circle => f ((ρ t : ℂ) * u)) := fun t => by
    rcases (hρ0 t).eq_or_lt with h | h
    · refine Or.inl ⟨h.symm, funext fun u => ?_⟩
      simp [hG, ← h, hend.pos]
    · refine Or.inr ⟨h, funext fun u => ?_⟩
      simp only [hG]
      split_ifs with h'
      · exact hagree _ u h (by linarith [hend.pos])
      · rfl
  have hcirc : ∀ t, range (fun u => G (t, u)) ⊆ range (γ j) ∨
      0 < ρ t ∧ range (fun u => G (t, u)) = f '' sphere 0 (ρ t) := fun t => by
    rcases hstage t with ⟨-, h⟩ | ⟨h0, h⟩ <;> rw [h]
    · exact Or.inl (by rw [range_comp_mul_circle _ one_pos, hA])
    · exact Or.inr ⟨h0, range_comp_mul_circle _ h0⟩
  have hGd : ∀ t l, l ≠ j → Disjoint (range fun u => G (t, u)) (range (γ l)) := fun t l hlj => by
    rcases hcirc t with h | ⟨h0, h⟩
    · exact (hγd hlj.symm).mono_left h
    · rw [h]
      exact ((hγf l).mono_right (image_mono (hsph _ h0 (hρR t)))).symm
  refine ⟨fun i p => if i = j then G p else γ i p.2, fun i => ?_, ?_, ?_, fun t _ =>
    ⟨fun i => ?_, fun i l hil => ?_⟩⟩
  · simp only
    split_ifs
    · exact hGs
    · exact (hγ i).1.contMDiff.comp contMDiff_snd
  · refine congrArg range (funext fun i => ?_)
    rcases eq_or_ne i j with rfl | hi
    · simp only [if_pos, Function.comp_apply]
      rcases hstage 0 with ⟨-, h⟩ | ⟨h0, -⟩
      · rw [h, range_comp_mul_circle _ one_pos, hA]
      · simp [hρdef] at h0
    · simp [hi]
  · refine congrArg range (funext fun i => ?_)
    rcases eq_or_ne i j with rfl | hi
    · simp only [if_pos, Function.comp_apply]
      have h1 : ρ 1 = R := by simp [hρdef]
      rcases hstage 1 with ⟨h0, -⟩ | ⟨h0, h⟩
      · linarith
      · rw [h, range_comp_mul_circle _ h0, h1, hJ]
    · simp [hi, hl i hi]
  · rcases eq_or_ne i j with rfl | hi
    · simp only [if_pos]
      refine ⟨?_, ?_⟩
      · rcases hstage t with ⟨-, h⟩ | ⟨h0, h⟩ <;> rw [h]
        · exact isSmoothEmbedding_roundCircle (isOpen_unitAnnulus _) one_pos
            (fun z hz => show |‖z‖ - 1| < e by
              simpa [mem_sphere_zero_iff_norm.1 hz] using hend.pos)
            hend.contMDiffOn hend.injective_mfderiv hend.injOn
        · exact isSmoothEmbedding_roundCircle hP.isOpen_compl h0 (hsph _ h0 (hρR t)) hf hf'
            (hfi.mono (hsph _ h0 (hρR t)))
      · rcases hcirc t with h | ⟨h0, h⟩
        · exact (hγ i).2.mono_left h
        · rw [h, Set.disjoint_left]
          rintro _ ⟨z, hz, rfl⟩
          exact hb z (hsph _ h0 (hρR t) hz) (by
            rw [mem_sphere_zero_iff_norm.1 hz]; exact hρR t)
    · simp only [hi, if_false]
      exact hγ i
  · simp only
    rcases eq_or_ne i j with rfl | hi
    · simp only [if_pos, hil.symm, if_false]
      exact hGd t l hil.symm
    · rcases eq_or_ne l j with rfl | hl'
      · simp only [if_pos, hi, if_false]
        exact (hGd t i hi).symm
      · simp only [hi, hl', if_false]
        exact hγd hil

end FloerAnalysis
