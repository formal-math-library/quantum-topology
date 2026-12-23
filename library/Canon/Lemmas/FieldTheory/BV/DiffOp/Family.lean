/-
Differential operators applied to smooth families.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Chart
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Differential operators in families

A differential operator applied fibrewise to a smooth family of maps gives a smooth family, with
parameters in any manifold.

## Main results

* `BVTheory.contMDiff_multiPartial_family`: partial derivatives of smooth families are smooth.
* `BVTheory.IsDiffOpOfOrder.contMDiff_apply_family`: the operator applied to a smooth family.
* `BVTheory.boundaryless_powModel`: powers of a manifold without boundary have none.
-/

open scoped Manifold ContDiff Topology
open Set Filter EllipticTorus DifferentialOperator

noncomputable section

namespace BVTheory

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P]
  [ChartedSpace HP P] [IsManifold IP ∞ P] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A directional derivative in the second variable of a smooth family is a smooth family. -/
theorem contMDiff_fderiv_family {Ψ : P → (ι → ℝ) → V}
    (hΨ : ContMDiff (IP.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, V) ∞ fun q : P × (ι → ℝ) => Ψ q.1 q.2)
    (v : ι → ℝ) :
    ContMDiff (IP.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, V) ∞
      fun q : P × (ι → ℝ) => fderiv ℝ (Ψ q.1) q.2 v := by
  intro q
  have hf : ContMDiffAt ((IP.prod 𝓘(ℝ, ι → ℝ)).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, V) ∞
      (Function.uncurry fun (q : P × (ι → ℝ)) z => Ψ q.1 z) (q, q.2) :=
    (hΨ.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
  have h := ContMDiffAt.mfderiv_apply (I := 𝓘(ℝ, ι → ℝ)) (I' := 𝓘(ℝ, V)) (m := ∞)
    (fun (q : P × (ι → ℝ)) z => Ψ q.1 z) Prod.snd id (fun _ => v) (x₀ := q) hf
    contMDiffAt_snd contMDiffAt_id contMDiffAt_const (by simp)
  simpa [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using h

/-- Partial derivatives in the second variable of a smooth family form a smooth family. -/
theorem contMDiff_multiPartial_family (α : ι → ℕ) {Ψ : P → (ι → ℝ) → V}
    (hΨ : ContMDiff (IP.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, V) ∞ fun q : P × (ι → ℝ) => Ψ q.1 q.2) :
    ContMDiff (IP.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, V) ∞
      fun q : P × (ι → ℝ) => multiPartial α (Ψ q.1) q.2 := by
  induction α using multiIndex_induction generalizing Ψ with
  | zero => simpa using hΨ
  | add_single α i ih =>
    refine (ih (Ψ := fun p z => fderiv ℝ (Ψ p) z (coordVector i))
      (contMDiff_fderiv_family hΨ (coordVector i))).congr fun q => ?_
    exact multiPartial_add_single isOpen_univ α i
      (contMDiff_iff_contDiff.1 (hΨ.comp (contMDiff_const.prodMk contMDiff_id))).contDiffOn
      (mem_univ _)

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] [FiniteDimensional ℝ EX] [T2Space X] [IsManifold IX ∞ X] [IX.Boundaryless]
  [FiniteDimensional ℝ V] {r : ℕ} {A : (X → V) → X → W}

/-- **A differential operator applied to a smooth family of maps gives a smooth family.** -/
theorem IsDiffOpOfOrder.contMDiff_apply_family (h : IsDiffOpOfOrder IX r A) {Φ : P → X → V}
    (hΦ : ContMDiff (IP.prod IX) 𝓘(ℝ, V) ∞ fun q : P × X => Φ q.1 q.2) :
    ContMDiff (IP.prod IX) 𝓘(ℝ, W) ∞ fun q : P × X => A (Φ q.1) q.2 := by
  intro q₀
  obtain ⟨d, κ, ρ, a, O, hO, hx₀, hρ, hκ, ha, hform⟩ := h.exists_local_form q₀.2
  have hfib : ∀ p, ContMDiff IX 𝓘(ℝ, V) ∞ (Φ p) :=
    fun p => hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hΨ : ContMDiff (IP.prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, V) ∞
      fun q : P × (Fin d → ℝ) => Φ q.1 (ρ q.2) :=
    hΦ.comp (contMDiff_fst.prodMk (hρ.comp contMDiff_snd))
  have hκ' : ContMDiffAt (IP.prod IX) 𝓘(ℝ, Fin d → ℝ) ∞ (fun q : P × X => κ q.2) q₀ :=
    (hκ.contMDiffAt (hO.mem_nhds hx₀)).comp q₀ contMDiffAt_snd
  refine ContMDiffAt.congr_of_eventuallyEq
    (f := fun q : P × X => ∑ α ∈ multiIndices (Fin d) r,
      a α (κ q.2) (multiPartial α (Φ q.1 ∘ ρ) (κ q.2))) ?_
    ((continuous_snd.continuousAt.eventually (hO.eventually_mem hx₀)).mono fun q hq =>
      hform _ (hfib q.1) _ hq)
  refine ContMDiffAt.sum fun α hα => ?_
  have h1 : ContMDiffAt (IP.prod IX) 𝓘(ℝ, V →L[ℝ] W) ∞ (fun q : P × X => a α (κ q.2)) q₀ :=
    (ha α hα _ hx₀).comp q₀ contMDiffAt_snd
  have h2 : ContMDiffAt (IP.prod IX) 𝓘(ℝ, V) ∞
      (fun q : P × X => multiPartial α (Φ q.1 ∘ ρ) (κ q.2)) q₀ :=
    (contMDiff_multiPartial_family α (Ψ := fun p => Φ p ∘ ρ) hΨ).contMDiffAt.comp q₀
      (contMDiffAt_fst.prodMk hκ')
  exact h1.clm_apply h2

omit [FiniteDimensional ℝ V] in
/-- The power of a boundaryless model is boundaryless. -/
theorem boundaryless_powModel (n k : ℕ) : (powModel n k).Boundaryless :=
  ⟨eq_univ_of_forall fun v => ⟨v, rfl⟩⟩

end BVTheory
