import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.IsolatedCritical
import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Framed functions have finitely many critical points on each member

At an allowed critical point every vector in the kernel of the Hessian is a multiple of one on
which the cubic term does not vanish.  So the allowed critical points of a member are isolated,
and as they form a compact set they are finitely many.

## Main results

* `CobordismGeneral.Generation.finite_criticalPoints`: the finiteness.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionTwo (criticalPoints)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}

/-- Allowed data leave no kernel vector without cubic term. -/
theorem exists_smul_cubic_ne_zero {z : CriticalJet (n + 1)} {k : ℕ} (h : (ofJet z).IsAllowed k)
    {w : Coord (n + 1)} (hw : w ≠ 0) (hker : z.1 w = 0) :
    ∃ (u : Coord (n + 1)) (r : ℝ), w = r • u ∧ z.2.1 u u u ≠ 0 := by
  have hP : ∀ {i : ℕ} {P : Coord (n + 1) →ₗ[ℝ] Coord (n + 1)}, (ofJet z).IsSplitting i P →
      P w = 0 := fun {i P} hs ↦ by
    by_contra hPw
    have h₀ : z.1 (w - P w) (P w) = 0 := (hs.orth w w).2
    rw [map_sub, sub_apply, hker, zero_apply, zero_sub, neg_eq_zero] at h₀
    exact (show z.1 (P w) (P w) < 0 from hs.neg w hPw).ne h₀
  rcases h with ⟨i, -, -, P, hs, hpos, -⟩ | ⟨i, -, -, P, v, u, hs, hPv, hv, hkv, hpos, -, -, -, -,
    hcub⟩
  · exact absurd (hpos w (hP hs) hw) (by simp [ofJet, hker])
  · refine ⟨v, w ⬝ᵥ v / (v ⬝ᵥ v), ?_, right_ne_zero_of_mul hcub.ne'⟩
    by_contra hne
    have hperp : (w - (w ⬝ᵥ v / (v ⬝ᵥ v)) • v) ⬝ᵥ v = 0 := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul,
        div_mul_cancel₀ _ (by rwa [Ne, dotProduct_self_eq_zero]), sub_self]
    refine absurd (hpos _ (by simp [hP hs, hPv]) hperp (sub_ne_zero.2 hne)) ?_
    have hkv' : ∀ y, z.1 v y = 0 := hkv
    simp [ofJet, hker, hkv']

/-- **Finitely many critical points.** A member with allowed data has finitely many critical
points. -/
theorem finite_criticalPoints {l : ℕ} (hσ : HasCriticalPointsIn (fun J ↦ J.IsAllowed l) σ)
    (s : TopologicalSimplex b.len) :
    (criticalPoints σ.family (Fin.last n) ∩ Prod.snd ⁻¹' {s}).Finite := by
  obtain ⟨N, hN⟩ := CobordismLow.Generic.exists_isChartBound σ.family
  have h := FramedFunctions.finite_criticalSlice (E := Coord (n + 1)) hN
    (fun i ↦ Fin.le_last i) (by simp) s fun x hx ↦ ?_
  · refine (h.image fun e ↦ ((e, s) : Point (n + 1) b.len)).subset ?_
    rintro ⟨e, t⟩ ⟨he, rfl : t = s⟩
    exact ⟨e, he, rfl⟩
  · let p : σ.family.total := ⟨inclPoint N (x, s), hx.1⟩
    obtain ⟨c, hc⟩ := exists_isFrameChart σ p
    have hs : p.1.2 = s := by simp [p, inclPoint_eq]
    have hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 :=
      (fderiv_time_eq_zero_iff hc _).2 ((mem_criticalPoints_iff p).1 hx)
    have hinj : Function.Injective
        (frameMap fun i ↦ projLinear (n + 1) N ((value σ p).1 i)) := by
      have hadm := (σ.str : TangentField (labelType (n + 1)) σ.family.total).isAdmissible p
      have hv : ∀ i, inclLinear (n + 1) N (projLinear (n + 1) N ((value σ p).1 i)) =
          (value σ p).1 i := fun i ↦ by
        have h := hadm.2 i
        rw [show p.1 = inclPoint N (x, s) from rfl, verticalTangent_inclPoint hN.zero] at h
        obtain ⟨y, -, he⟩ := h
        rw [← he]
        exact congrArg _ (projLinear_inclLinear y)
      refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
      have h := congrArg (inclLinear (n + 1) N) hξ
      simp only [frameMap_apply, map_sum, map_smul, hv, map_zero] at h
      exact funext (Fintype.linearIndependent_iff.1 hadm.1 ξ h)
    refine ⟨fun ξ ↦ projLinear (n + 1) N (c ξ),
      { apply_zero := ?_, eventually_mem := ?_, contDiffAt := hc.contDiffAt_projLinear N,
        injective := by rwa [(hc.hasFDerivAt_projLinear N).fderiv] }, fun w hw hker ↦ ?_⟩
    · rw [hc.apply_zero]
      change projLinear (n + 1) N (inclPoint N (x, s)).1 = x
      rw [inclPoint_eq]
      exact projLinear_inclLinear x
    · filter_upwards [hc.eventually_mem] with ξ hξ
      have hξ' : (c ξ, p.1.2) ∈ σ.family.total := hξ
      rw [hs] at hξ'
      rwa [inclPoint_projLinear (p := ((c ξ, s) : Point (n + 1) b.len)) (hN.zero _ hξ')]
    · have hdata := hσ p c hc hcrit
      rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hdata
      obtain ⟨u, r, hwu, hu⟩ := exists_smul_cubic_ne_zero hdata hw hker
      refine ⟨u, r, hwu, ?_⟩
      have e := congrArg (fun J : CriticalData (n + 1) ↦ J.cubic u)
        (criticalData_eq_ofJet hc.contDiffAt_snd (value σ p).2)
      exact e.trans_ne hu

end CobordismGeneral.Generation
