import Canon.CobordismLow.Structured.Proofs.Generic.Thin
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent
import Mathlib.Analysis.Calculus.TangentCone.ProperSpace

/-!
# A curve crosses the wall in isolated points

In a family of bordisms of dimension one the members are curves.  Where each point of the wall has
a tangent vector leaving the wall, a compact part of a member meets the wall in finitely many
points: at an accumulation point the curve would have a tangent vector along the wall.

## Main results

* `CobordismProgram.Excision.finite_setOf_wall`: finitely many points of the wall.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Generic (memberOver)
open scoped Topology

noncomputable section

namespace CobordismProgram.Excision

variable {m : ℕ} {k : Fin 1 → ℕ} {b : SimplexCategory}

/-- A compact part of a curve crossing the wall meets it in finitely many points. -/
theorem finite_setOf_wall (σ : BordismFamily 1 m k b.len) (s : TopologicalSimplex b.len)
    {lo hi : Fin 1 → ℝ} (hK : IsCompact (memberOver σ s lo hi))
    (hne : ∀ p ∈ σ.total, p.1.1 0 = 0 → ∃ v ∈ verticalTangent σ.total p, v.1 0 ≠ 0) :
    {e | e ∈ memberOver σ s lo hi ∧ e.1 0 = 0}.Finite := by
  obtain ⟨N, hN, -⟩ := σ.isBordismFamily_total.exists_chart
  let B := {e | e ∈ memberOver σ s lo hi ∧ e.1 0 = 0}
  let f : (Fin N → ℝ) × (Fin 1 → ℝ) → ℝ := fun z ↦ (inclLinear 1 N z).1 0
  have hf : Continuous f := (continuous_apply 0).comp (inclLinear 1 N).continuous.fst
  have hincl : ∀ e ∈ B, inclLinear 1 N (projLinear 1 N e) = e := fun e he ↦ by
    have h := congrArg Prod.fst (inclPoint_projLinear (p := (e, s)) (hN _ he.1.1))
    rwa [inclPoint_eq] at h
  refine Finite.of_finite_image (f := projLinear 1 N) (by_contra fun hinf ↦ ?_)
    fun e he e' he' h ↦ by rw [← hincl e he, ← hincl e' he', h]
  have hB : IsCompact (projLinear 1 N '' B) :=
    (hK.inter_right (isClosed_eq ((continuous_apply 0).comp continuous_fst)
      continuous_const)).image (projLinear 1 N).continuous
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hB Subset.rfl
  obtain ⟨y, hy, hy0⟩ := tangentConeAt_nonempty_of_properSpace (𝕜 := ℝ) hacc
  obtain ⟨e, he, rfl⟩ := hx
  have hzero : ∀ z ∈ projLinear 1 N '' B, f z = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    change (inclLinear 1 N (projLinear 1 N z)).1 0 = 0
    rw [hincl z hz]
    exact hz.2
  have hfy : f y = 0 := by
    obtain ⟨α, l, hl, c, d, -, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hy
    refine tendsto_nhds_unique ((hf.tendsto y).comp hlim) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hmem] with a ha
    have h₁ : f (projLinear 1 N e + d a) = f (projLinear 1 N e) + f (d a) := by simp [f]
    have h₂ : f (c a • d a) = c a * f (d a) := by simp [f]
    rw [hzero _ ha, hzero _ ⟨e, he, rfl⟩, zero_add] at h₁
    simp [h₂, ← h₁]
  have hpt : inclPoint N (projLinear 1 N e, s) = (e, s) := by
    rw [inclPoint_eq, hincl e he]
  have hyT : inclLinear 1 N y ∈ verticalTangent σ.total (e, s) := by
    rw [← hpt, verticalTangent_inclPoint hN]
    refine ⟨y, Submodule.subset_span (tangentConeAt_mono ?_ hy), rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    change inclPoint N (projLinear 1 N z, s) ∈ σ.total
    rw [inclPoint_eq, hincl z hz]
    exact hz.1.1
  obtain ⟨v, hv, hv0⟩ := hne (e, s) he.1.1 he.2
  obtain ⟨hrank, hfin⟩ := σ.finrank_verticalTangent_total he.1.1
  have hW : Submodule.span ℝ {v} = verticalTangent σ.total (e, s) := by
    refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hv) ?_
    rw [finrank_span_singleton fun h ↦ hv0 (by rw [h]; rfl), hrank]
  rw [← hW, Submodule.mem_span_singleton] at hyT
  obtain ⟨r, hr⟩ := hyT
  have hr0 : r = 0 := by
    have h : r * v.1 0 = 0 := (congrArg (fun w : Ambient 1 ↦ w.1 0) hr).trans hfy
    exact (mul_eq_zero.1 h).resolve_right hv0
  refine hy0 ?_
  have h := congrArg (projLinear 1 N) hr.symm
  rw [projLinear_inclLinear, hr0, zero_smul, map_zero] at h
  exact h

end CobordismProgram.Excision
