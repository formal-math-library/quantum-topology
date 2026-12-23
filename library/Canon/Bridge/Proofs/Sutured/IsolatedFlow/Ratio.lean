/-
Regular equations with the same signs differ by a positive smooth factor.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.ExtendFrom

/-!
# The ratio of two regular equations

On a manifold without boundary two smooth functions with the same signs and without critical
zeros differ by a positive smooth factor, and at a zero their differentials differ by that factor.

## Main results

* `Canon.Sutured.exists_pos_ratio`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The zeros of a function without critical zeros are in the closure of the others. -/
theorem dense_setOf_ne_zero {f : M → ℝ} (hf : ∀ x, f x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Dense {x | f x ≠ 0} := fun x => by
  refine mem_closure_iff_nhds.2 fun t ht => ?_
  by_contra hne
  have h0 : ∀ y ∈ t, f y = 0 := fun y hy => by
    by_contra hy0
    exact hne ⟨y, hy, hy0⟩
  refine hf x (h0 x (mem_of_mem_nhds ht)) ?_
  rw [(show f =ᶠ[𝓝 x] fun _ => (0 : ℝ) from eventually_of_mem ht h0).mfderiv_eq]
  exact mfderiv_const

/-- Two smooth functions with the same signs and without critical zeros differ by a positive
smooth factor, and so do their differentials at a zero. -/
theorem exists_pos_ratio {f g : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g)
    (hdf : ∀ x, f x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hdg : ∀ x, g x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hneg : ∀ x, f x < 0 ↔ g x < 0) (hzero : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ q : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ q ∧ (∀ x, 0 < q x) ∧ (∀ x, g x = q x * f x) ∧
      ∀ x, f x = 0 → ∀ v : TangentSpace 𝓘(ℝ, E) x,
        mvfderiv 𝓘(ℝ, E) g x v = q x * mvfderiv 𝓘(ℝ, E) f x v := by
  have hloc : ∀ p : M, ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ ∃ q : M → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ q O ∧ ∀ x ∈ O, 0 < q x ∧ g x = q x * f x := by
    intro p
    set c := extChartAt 𝓘(ℝ, E) p
    have hsymm := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p
    have hd : ∀ {u : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u →
        (∀ x, u x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x ≠ 0) → ∀ z ∈ c.target,
        (u ∘ c.symm) z = 0 → fderiv ℝ (u ∘ c.symm) z ≠ 0 := fun {u} hu hdu z hz hz0 h => by
      refine hdu _ hz0 ?_
      have hcs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z :=
        (hsymm.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp z ((hu _).mdifferentiableAt (by simp)) hcs
      rw [mfderiv_eq_fderiv, h] at hcomp
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := (isInvertible_mfderivWithin_extChartAt_symm hz).surjective v
      rw [show mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (range 𝓘(ℝ, E)) z =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z by simp [mfderivWithin_univ]]
      exact (DFunLike.congr_fun hcomp w).symm
    obtain ⟨q, hq, hqpos, hqeq⟩ := DefiningQuotient.exists_contDiffOn_pos_mul
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p)
      (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hsymm))
      (contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn hsymm)) (hd hf hdf) (hd hg hdg)
      (fun z _ => hneg _) (fun z _ => hzero _)
    refine ⟨c.source, isOpen_extChartAt_source p, mem_extChartAt_source p, q ∘ c, ?_, fun x hx =>
      ⟨hqpos _ (c.map_source hx), by
        have h := hqeq _ (c.map_source hx)
        rwa [Function.comp_apply, Function.comp_apply, c.left_inv hx] at h⟩⟩
    exact hq.contMDiffOn.comp ((contMDiffOn_extChartAt (x := p)).mono fun x hx => by
      simpa [c] using hx) fun x hx => c.map_source hx
  choose O hO hpO q hq hqy using hloc
  set r : M → ℝ := extendFrom {x | f x ≠ 0} fun x => g x / f x
  have hrq : ∀ p, ∀ x ∈ O p, r x = q p x := fun p x hx => by
    refine extendFrom_eq (dense_setOf_ne_zero hdf x) (Tendsto.congr' ?_
      (((hq p).continuousOn.continuousAt ((hO p).mem_nhds hx)).tendsto.mono_left
        nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hO p).mem_nhds hx)]
      with z hz hzO
    rw [(hqy p z hzO).2, mul_div_cancel_right₀ _ hz]
  have hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r := fun x =>
    ((hq x).contMDiffAt ((hO x).mem_nhds (hpO x))).congr_of_eventuallyEq
      (eventually_of_mem ((hO x).mem_nhds (hpO x)) (hrq x))
  have heq : ∀ x, g x = r x * f x := fun x => by
    rw [hrq x x (hpO x)]
    exact (hqy x x (hpO x)).2
  refine ⟨r, hr, fun x => hrq x x (hpO x) ▸ (hqy x x (hpO x)).1, heq, fun x hx v => ?_⟩
  have hd := (((hr x).mdifferentiableAt (by simp)).hasMFDerivAt.mul
    ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [show r * f = g from funext fun y => (heq y).symm] at hd
  have hv : mvfderiv 𝓘(ℝ, E) g x v =
      r x * mvfderiv 𝓘(ℝ, E) f x v + f x * mvfderiv 𝓘(ℝ, E) r x v :=
    congrArg (fun L : E →L[ℝ] ℝ => L v) hd
  rw [hv, hx]
  ring

end Canon.Sutured
