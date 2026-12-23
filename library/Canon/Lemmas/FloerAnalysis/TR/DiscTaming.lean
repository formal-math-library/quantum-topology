/-
The scaled paths read in a frame of a chart family form a tamed family.
-/
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Bridge
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Taming in a frame along a chart family

A nearly symmetric path, scaled by `τ` towards the complex structure and read in a frame `Q` that
carries `i` to the complex structure of a chart family and keeps real vectors on the edges, gives
a tamed family: off `V` the form induced by `η` tames it, with the tori isotropic, and in `V` it
is `i`.  Where the frame has logarithmic derivative `i φ` the turned family at the end is tamed
by the form at the generator.

## Main definitions and results

* `FloerAnalysis.NearlySymmetricData.exists_tamingForm`: the form at a point off `V`.
* `FloerAnalysis.TR.framedStructure`: the scaled structures in the frame.
* `FloerAnalysis.TR.isTamedFamily_framedStructure`, `FloerAnalysis.TR.isTurnedTame_framedStructure`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis

namespace NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- **The form at a point off `V`.**  It is skew, tames multiplication by `i` and every path of
the data, and is the sum of the forms of the metric over the factors of the point. -/
theorem exists_tamingForm {z : SymmetricProductSpace D.Surface D.d} (hz : z ∉ A.nearDiagonal) :
    ∃ β : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ, (∀ a b, β a b = -β b a) ∧
      (∀ a, a ≠ 0 → 0 < β a (Complex.I • a)) ∧
      (∀ J, A.IsPath J → ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, a ≠ 0 →
        0 < β a (Scaling.modelMap (J s z) a)) ∧
      ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.mk p = z → ∀ v w : Fin D.d → ℂ,
        β (quotientDeriv SymmetricProductSpace.mk p v) (quotientDeriv SymmetricProductSpace.mk p w)
          = ∑ k, A.metric.inner (p k) (Complex.I * v k) (w k) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective z
  have hinj : Function.Injective p := by
    by_contra h
    exact hz (A.diagonal_subset ⟨p, h, rfl⟩)
  set L : (Fin D.d → ℂ) →L[ℂ] (Fin D.d → ℂ) := quotientDeriv SymmetricProductSpace.mk p with hL
  let e : (Fin D.d → ℂ) ≃ₗ[ℂ] (Fin D.d → ℂ) :=
    LinearEquiv.ofBijective (L : _ →ₗ[ℂ] _) (SymmetricProductSpace.bijective_mfderiv_mk hinj)
  let R : (Fin D.d → ℂ) →L[ℂ] (Fin D.d → ℂ) := e.symm.toLinearMap.toContinuousLinearMap
  have hLR : ∀ a, L (R a) = a := e.apply_symm_apply
  have hRL : ∀ a, R (L a) = a := e.symm_apply_apply
  let P : Fin D.d → ((Fin D.d → ℂ) →L[ℝ] ℂ) := fun k =>
    ((ContinuousLinearMap.proj k).comp R).restrictScalars ℝ
  let G : Fin D.d → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun k => A.metric.inner (p k)
  let B : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ :=
    ∑ k, (G k).bilinearComp ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (P k)) (P k)
  have hB : ∀ a b, B a b = ∑ k, A.metric.inner (p k) (Complex.I * R a k) (R b k) := fun a b => by
    simp [B, G, P]
    rfl
  have hskew : ∀ (x : D.Surface) (v w : ℂ), A.metric.inner x (Complex.I * v) w =
      -A.metric.inner x (Complex.I * w) v := fun x v w => by
    let Gx : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := A.metric.inner x
    have hs : ∀ a b, Gx a b = Gx b a := fun a b => A.metric.symm x a b
    have hi : ∀ a b, Gx (Complex.I * a) (Complex.I * b) = Gx a b := fun a b => A.metric_mul_I x a b
    show Gx (Complex.I * v) w = -Gx (Complex.I * w) v
    have h := hi (Complex.I * v) w
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_apply] at h
    rw [← h, hs (Complex.I * w) v]
  refine ⟨B, fun a b => ?_, fun a ha => ?_, fun J hJ s hs a ha => ?_, fun p' hp' v w => ?_⟩
  · rw [hB, hB, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => hskew _ _ _
  · obtain ⟨k₀, hk₀⟩ : ∃ k, R a k ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (by rw [← hLR a, show R a = 0 from funext h, map_zero])
    rw [hB]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have hn : ∀ c : ℂ, c ≠ 0 → Complex.I * c ≠ 0 := fun c hc => mul_ne_zero Complex.I_ne_zero hc
    refine Finset.sum_pos' (fun k _ => ?_)
      ⟨k₀, Finset.mem_univ _, A.metric.pos (p k₀) _ (hn _ hk₀)⟩
    by_cases hc : R a k = 0
    · rw [hc, mul_zero]
      exact le_of_eq (map_zero _).symm
    · exact (A.metric.pos (p k) _ (hn _ hc)).le
  · set b := Scaling.modelMap (J s (SymmetricProductSpace.mk p)) a with hb
    rw [hB]
    refine hJ.2.2 s hs p hz (R a) (R b) (fun h => ha (by rw [← hLR a, h, map_zero])) ?_
    rw [ComplexStructurePath.mfderiv_mk_real, ComplexStructurePath.mfderiv_mk_real]
    exact (hLR b).trans (congrArg (Scaling.modelMap (J s (SymmetricProductSpace.mk p)))
        (hLR a).symm)
  · obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 hp'.symm
    have key : ∀ u : Fin D.d → ℂ,
        R (quotientDeriv SymmetricProductSpace.mk p' u) = u ∘ π.symm := fun u => by
      have h := quotientDeriv_comp_perm (fun q => SymmetricProductSpace.mdifferentiable_mk q)
        SymmetricProductSpace.mk_eq_mk_iff p π (u ∘ π.symm)
      rw [show (u ∘ π.symm) ∘ π = u from funext fun k => by simp, ← hπ] at h
      rw [h, ← hL]
      exact hRL _
    rw [hB, key, key, hπ, ← Equiv.sum_comp π]
    simp

/-- The images of real combinations of the velocities of the curves are isotropic. -/
theorem tamingForm_torusVector {β : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ}
    {c : Fin D.d → Circle → D.Surface} {σ : Fin D.d → Circle}
    (hβ : ∀ v w : Fin D.d → ℂ,
      β (quotientDeriv SymmetricProductSpace.mk (fun j => c j (σ j)) v)
        (quotientDeriv SymmetricProductSpace.mk (fun j => c j (σ j)) w) =
        ∑ k, A.metric.inner (c k (σ k)) (Complex.I * v k) (w k))
    (a b : Fin D.d → ℝ) :
    β (IndexBridge.torusVector SymmetricProductSpace.mk c σ fun k => (a k : ℂ))
      (IndexBridge.torusVector SymmetricProductSpace.mk c σ fun k => (b k : ℂ)) = 0 := by
  rw [IndexBridge.torusVector, IndexBridge.torusVector, hβ]
  refine Finset.sum_eq_zero fun k _ => ?_
  let Gx : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := A.metric.inner (c k (σ k))
  set e : ℂ := velocity (c k) (σ k)
  show Gx (Complex.I * ((a k : ℂ) * e)) ((b k : ℂ) * e) = 0
  have hs : ∀ u v, Gx u v = Gx v u := fun u v => A.metric.symm _ u v
  have h : Gx (Complex.I * e) e = 0 := by
    have h1 : Gx (Complex.I * (Complex.I * e)) (Complex.I * e) = Gx (Complex.I * e) e :=
      A.metric_mul_I _ (Complex.I * e) e
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_apply, hs] at h1
    linarith
  rw [show Complex.I * ((a k : ℂ) * e) = a k • (Complex.I * e) by rw [Complex.real_smul]; ring,
    show (b k : ℂ) * e = b k • e from (Complex.real_smul).symm]
  simp only [map_smul, smul_apply, h, smul_zero]

end NearlySymmetricData

namespace TR

open Gauge GLUB IndexBridge

variable {D : PointedDiagram} {A : AnalyticData D} {x y : D.Generator}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R r : ℝ}

/-- The structures of the path scaled by `τ` at the point `z` of the chart family, in the frame
`Q`. -/
def framedStructure (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (Q : (ℝ × ℝ) × (Fin D.d → ℂ) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) (J : A.PathsOf) (τ : ℝ)
    (z : (ℝ × ℝ) × (Fin D.d → ℂ)) : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) :=
  Ring.inverse (Q z) * chartA Φ (Scaling.scaledPath (fun _ _ => τ) J.1) z * Q z

variable {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)} {J : A.PathsOf}
  (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (hr : r < ρ)
  (hQ : ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r,
    IsUnit (Q z) ∧ Q z * mulI D.d = chartI Φ z * Q z)

include h hr hQ

/-- The frame followed by the fibre derivative is complex linear and carries the framed structure
to the scaled structure of the point. -/
theorem fibreFrame_props {z : (ℝ × ℝ) × (Fin D.d → ℂ)}
    (hz : z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r) :
    IsUnit (fibreDeriv Φ z * Q z) ∧
      (∀ v, (fibreDeriv Φ z * Q z) (Complex.I • v) = Complex.I • (fibreDeriv Φ z * Q z) v) ∧
      ∀ τ v, (fibreDeriv Φ z * Q z) (framedStructure Φ Q J τ z v) =
        Scaling.scaleToI τ (Scaling.modelMap (J.1 z.1.1 (Φ z))) ((fibreDeriv Φ z * Q z) v) := by
  have hinv := h.isInvertible z (mem_source h hr hz)
  obtain ⟨hu, hi⟩ := hQ z hz
  refine ⟨(isUnit_of_isInvertible hinv).mul hu, fun v => ?_, fun τ v => ?_⟩
  · have e : fibreDeriv Φ z * Q z * mulI D.d = mulI D.d * (fibreDeriv Φ z * Q z) := by
      rw [mul_assoc, hi, ← mul_assoc, (fibreDeriv_mul_chartI hinv).1, mul_assoc]
    exact DFunLike.congr_fun e v
  · have e : fibreDeriv Φ z * Q z * framedStructure Φ Q J τ z =
        Scaling.scaleToI τ (Scaling.modelMap (J.1 z.1.1 (Φ z))) * (fibreDeriv Φ z * Q z) := by
      have hc : fibreDeriv Φ z * chartA Φ (Scaling.scaledPath (fun _ _ => τ) J.1) z =
          Scaling.scaleToI τ (Scaling.modelMap (J.1 z.1.1 (Φ z))) * fibreDeriv Φ z :=
        ContinuousLinearMap.ext fun w => hinv.self_apply_inverse _
      rw [framedStructure, mul_assoc (Ring.inverse (Q z)), mul_assoc (fibreDeriv Φ z),
        ← mul_assoc (Q z), Ring.mul_inverse_cancel _ hu, one_mul, ← mul_assoc, hc, mul_assoc]
    exact DFunLike.congr_fun e v

omit hQ in
/-- At an edge the frame followed by the fibre derivative carries real vectors into the tangent
space of the torus. -/
theorem exists_fibreFrame_torusVector {j : ℝ} (hj : j = 0 ∨ j = 1) {t : ℝ} {v : Fin D.d → ℂ}
    (hv : v ∈ closedBall (0 : Fin D.d → ℂ) r) (hvr : ∀ k, (v k).im = 0)
    (hQe : ∀ u, (∀ k, (u k).im = 0) → ∀ k, (Q ((j, t), v) u k).im = 0) :
    Φ ((j, t), v) ∉ A.nearDiagonal ∧
      ∃ (c : Fin D.d → Circle → D.Surface) (σ : Fin D.d → Circle),
        SymmetricProductSpace.mk (fun i => c i (σ i)) = Φ ((j, t), v) ∧
        ∀ u, (∀ k, (u k).im = 0) → ∃ a : Fin D.d → ℝ,
          torusVector SymmetricProductSpace.mk c σ (fun k => (a k : ℂ)) =
            (fibreDeriv Φ ((j, t), v) * Q ((j, t), v)) u := by
  have : IsManifold 𝓘(ℂ, Fin D.d → ℂ) 1 (SymmetricProductSpace D.Surface D.d) :=
    IsManifold.of_le (n := ω) le_top
  have hjs : j ∈ Icc (0 : ℝ) 1 := by rcases hj with rfl | rfl <;> simp
  have hzV := mem_source h hr (q := ((j, t), v)) ⟨⟨hjs, trivial⟩, hv⟩
  have hΦ := mdifferentiableAt_chart h hzV
  have hvρ : v ∈ ball (0 : Fin D.d → ℂ) ρ := closedBall_subset_ball hr hv
  have main : ∀ {c : Fin D.d → Circle → D.Surface}, IsCurveFamily c →
      (∀ u ∈ ball (0 : Fin D.d → ℂ) ρ, u ∈ realVectors D.d →
        Φ ((j, t), u) ∈ torus.model SymmetricProductSpace.mk fun k => range (c k)) →
      ∃ σ : Fin D.d → Circle, SymmetricProductSpace.mk (fun i => c i (σ i)) = Φ ((j, t), v) ∧
        ∀ u, (∀ k, (u k).im = 0) → ∃ a : Fin D.d → ℝ,
          torusVector SymmetricProductSpace.mk c σ (fun k => (a k : ℂ)) =
            (fibreDeriv Φ ((j, t), v) * Q ((j, t), v)) u := by
    intro c hc hT
    obtain ⟨-, σ, hσ, hiff⟩ := edge_facts SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      hc hΦ (h.isInvertible _ hzV) hvρ hvr hT
    exact ⟨σ, hσ, fun u hu => (hiff _).1 ⟨Q ((j, t), v) u, hQe u hu, rfl⟩⟩
  rcases hj with rfl | rfl
  · have hmem : Φ ((0, t), v) ∈ upperTorus D := (h.edge_zero t v hvρ).2 hvr
    exact ⟨TorusChart.notMem_nearDiagonal A.toNearlySymmetricData (Or.inr hmem), D.upper,
      main D.isCurveFamily_upper fun u hu hur => (h.edge_zero t u hu).2 hur⟩
  · have hmem : Φ ((1, t), v) ∈ lowerTorus D := (h.edge_one t v hvρ).2 hvr
    exact ⟨TorusChart.notMem_nearDiagonal A.toNearlySymmetricData (Or.inl hmem), D.lower,
      main D.isCurveFamily_lower fun u hu hur => (h.edge_one t u hu).2 hur⟩

/-- **The framed scaled structures form a tamed family**, along any map of the strip into the
chart family that keeps the space coordinate and is real on the edges. -/
theorem isTamedFamily_framedStructure
    (hQe : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
      (∀ k, (v k).im = 0) → ∀ u, (∀ k, (Q ((j, t), v) u k).im = 0) ↔ ∀ k, (u k).im = 0)
    {g : ℝ × ℝ → (ℝ × ℝ) × (Fin D.d → ℂ)}
    (hg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (g p).1.1 = p.1 ∧
      (g p).2 ∈ closedBall (0 : Fin D.d → ℂ) r ∧
      (p.1 = 0 ∨ p.1 = 1 → ∀ k, ((g p).2 k).im = 0)) :
    IsTamedFamily fun q : ℝ × ℝ × ℝ => framedStructure Φ Q J q.1 (g q.2) := by
  have hz : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ,
      g (s, t) ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r :=
          fun hs t => by
    obtain ⟨h1, h2, -⟩ := hg (_, t) ⟨hs, trivial⟩
    exact ⟨⟨by rw [h1]; exact hs, trivial⟩, h2⟩
  refine ⟨fun τ hτ s hs t v => ?_, fun s hs t v => ?_, fun τ hτ s hs t => ?_⟩
  all_goals
    obtain ⟨h1, h2, h3⟩ := hg (s, t) ⟨hs, trivial⟩
    set z := g (s, t) with hzdef
    replace h1 : z.1.1 = s := h1
    obtain ⟨hMu, hMi, hMJ⟩ := fibreFrame_props (J := J) h hr hQ (z := z) (hz hs t)
    set M := fibreDeriv Φ z * Q z with hM
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.1 hMu).1
  · refine hinj ?_
    rw [hMJ, hMJ, map_neg]
    have hu := A.toNearlySymmetricData.isUnit_scaling J.2 hs (Φ z) hτ
    rw [h1]
    exact DFunLike.congr_fun (Scaling.scaleToI_mul_self hu.2) _
  · refine hinj ?_
    rw [hMJ, hMi, Scaling.scaleToI_zero]
    rfl
  · by_cases hV : Φ z ∈ A.nearDiagonal
    · refine ⟨∑ k, (innerSL ℝ (E := ℂ)).bilinearComp
        ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.proj k))
        (ContinuousLinearMap.proj k), fun v hv => ?_, fun he => ?_⟩
      · have hJi : framedStructure Φ Q J τ z v = Complex.I • v := hinj (by
          rw [hMJ, hMi, h1, show Scaling.modelMap (J.1 s (Φ z)) = Scaling.mulI (Fin D.d → ℂ) from
            ContinuousLinearMap.ext (J.2.2.1 s hs _ hV), Scaling.scaleToI_mulI]
          rfl)
        show 0 < _ ∧ 0 < (∑ k, _ : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ) v
          (framedStructure Φ Q J τ z v)
        rw [hJi]
        suffices hpos : 0 < (∑ k, (innerSL ℝ (E := ℂ)).bilinearComp
            ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.proj k))
            (ContinuousLinearMap.proj k) : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ)
            v (Complex.I • v) from ⟨hpos, hpos⟩
        obtain ⟨k₀, hk₀⟩ : ∃ k, v k ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hv (funext hcon)
        simp only [FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_apply', Pi.smul_apply,
          smul_eq_mul, innerSL_apply_apply]
        exact Finset.sum_pos' (fun k _ => real_inner_self_nonneg)
          ⟨k₀, Finset.mem_univ _, real_inner_self_pos.2 (mul_ne_zero Complex.I_ne_zero hk₀)⟩
      · refine absurd hV ?_
        have hzeq : z = ((s, z.1.2), z.2) := by rw [← h1]
        rw [hzeq]
        exact (exists_fibreFrame_torusVector (A := A) h hr he h2 (h3 he)
          (fun u => (hQe s he z.1.2 z.2 h2 (h3 he) u).2)).1
    · obtain ⟨β, hβs, hβi, hβJ, hβf⟩ := A.toNearlySymmetricData.exists_tamingForm hV
      refine ⟨β.bilinearComp M M, fun v hv => ?_, fun he u u' hu hu' => ?_⟩
      · have hMv : M v ≠ 0 := fun e => hv (hinj (e.trans (map_zero M).symm))
        simp only [ContinuousLinearMap.bilinearComp_apply]
        rw [hMi, show M (framedStructure Φ Q J τ (g (τ, s, t).2) v) = _ from hMJ τ v, h1]
        exact ⟨hβi _ hMv, hβJ _ (A.toNearlySymmetricData.isPath_scaledPath J.2 hτ) s hs _ hMv⟩
      · have hzeq : z = ((s, z.1.2), z.2) := by rw [← h1]
        obtain ⟨-, c, σ, hσ, hvec⟩ := exists_fibreFrame_torusVector (A := A) h hr he h2 (h3 he)
          (fun u => (hQe s he z.1.2 z.2 h2 (h3 he) u).2)
        rw [← hzeq] at hσ hvec
        obtain ⟨a, ha⟩ := hvec u hu
        obtain ⟨a', ha'⟩ := hvec u' hu'
        rw [ContinuousLinearMap.bilinearComp_apply, hM, ← ha, ← ha']
        exact A.toNearlySymmetricData.tamingForm_torusVector (hβf _ hσ) a a'

/-- **The turned family at an end is tamed** by the form at the generator. -/
theorem isTurnedTame_framedStructure
    (hQe : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
      (∀ k, (v k).im = 0) → ∀ u, (∀ k, (Q ((j, t), v) u k).im = 0) ↔ ∀ k, (u k).im = 0)
    {t : ℝ} (ht : R < t ∨ t < -R) (hr0 : 0 ≤ r) {φ : Fin D.d → ℝ}
    (hend : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Q' B : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ),
      HasDerivWithinAt (fun s' => Q ((s', t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun v => chartB Φ J.1 ((s, t), v)) B 0 ∧
      ∀ v, Q' v + B (Q ((s, t), 0) v) = Q ((s, t), 0) fun k => (φ k * Complex.I) * v k)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsTurnedTame φ (fun a => framedStructure Φ Q J a.1 ((a.2, t), 0)) τ := by
  obtain ⟨w, hw⟩ : ∃ w : SymmetricProductSpace D.Surface D.d,
      R < t ∧ w = y.1 ∨ t < -R ∧ w = x.1 :=
    ht.elim (fun ht => ⟨_, Or.inl ⟨ht, rfl⟩⟩) fun ht => ⟨_, Or.inr ⟨ht, rfl⟩⟩
  have h0 : (0 : Fin D.d → ℂ) ∈ closedBall (0 : Fin D.d → ℂ) r := mem_closedBall_self hr0
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (((s, t), 0) : (ℝ × ℝ) × (Fin D.d → ℂ)) ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r :=
    fun hs => ⟨⟨hs, trivial⟩, h0⟩
  have hΦw : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → Φ ((s, t), 0) = w := fun hs => by
    rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    exacts [h.zero_pos _ (mem_source h hr (hmem hs)) h1, h.zero_neg _ (mem_source h hr (hmem hs))
        h1]
  set M : ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun s =>
    fibreDeriv Φ ((s, t), 0) * Q ((s, t), 0) with hM
  -- the frame at the end is a constant map after the rotations
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt M
      ((M s).comp (CR.diagTerm (fun k _ => φ k) (0, 0))) (Icc 0 1) s := by
    intro s hs
    obtain ⟨D', hD', hB'⟩ := hasFDerivAt_chartB_end h hs hw
    obtain ⟨Q', B, hQ', hB, hend'⟩ := hend s hs
    have hBeq : B = Ring.inverse (fibreDeriv Φ ((s, t), 0)) * D' := hB.unique (hB' J.1)
    refine (hD'.hasDerivWithinAt.clm_comp hQ').congr_deriv (ContinuousLinearMap.ext fun v => ?_)
    have hu := isUnit_of_isInvertible (h.isInvertible _ (mem_source h hr (hmem hs)))
    have e : fibreDeriv Φ ((s, t), 0) (B (Q ((s, t), 0) v)) = D' (Q ((s, t), 0) v) := by
      rw [hBeq]
      exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) (D' (Q ((s, t), 0) v))
    have e' := congrArg (fibreDeriv Φ ((s, t), 0)) (hend' v)
    rw [map_add, e] at e'
    simpa [M, add_comm] using e'
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, M s = (M 0).comp (endRotation φ s) := by
    set N : ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun s => (M s).comp (endRotation φ (-s))
      with hN
    have hNd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt N 0 (Icc 0 1) s := fun s hs => by
      have h2 := ((hasDerivAt_endRotation φ (-s)).scomp s (hasDerivAt_neg s)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
      refine ((hder s hs).clm_comp h2).congr_deriv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, ContinuousLinearMap.comp_apply, neg_smul, one_smul, neg_apply,
        Function.comp_apply, zero_apply, map_neg]
      rw [← sub_eq_add_neg, sub_eq_zero]
      congr 1
      funext k
      simp [mul_left_comm]
    intro s hs
    have hN0 : N s = N 0 := constant_of_has_deriv_right_zero
      (fun a ha => (hNd a ha).continuousWithinAt)
      (fun a ha => (hNd a ⟨ha.1, ha.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ha.1, ha.2⟩)) s hs
    simp only [N, neg_zero, endRotation_zero] at hN0
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 := DFunLike.congr_fun hN0 (endRotation φ s v)
    simp only [ContinuousLinearMap.comp_apply, endRotation_neg_apply,
      one_apply_eq_self] at h3
    exact h3
  have hV : w ∉ A.nearDiagonal := by
    refine TorusChart.notMem_nearDiagonal A.toNearlySymmetricData (Or.inl ?_)
    rcases hw with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [y.2.1, x.2.1]
  obtain ⟨β, hβs, hβi, hβJ, hβf⟩ := A.toNearlySymmetricData.exists_tamingForm hV
  have hedge : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ u u' : Fin D.d → ℂ, (∀ k, (u k).im = 0) →
      (∀ k, (u' k).im = 0) → β (M j u) (M j u') = 0 := by
    intro j hj u u' hu hu'
    have hz : ∀ k, ((0 : Fin D.d → ℂ) k).im = 0 := fun _ => Complex.zero_im
    have hjs : j ∈ Icc (0 : ℝ) 1 := by rcases hj with rfl | rfl <;> simp
    obtain ⟨-, c, σ, hσ, hvec⟩ := exists_fibreFrame_torusVector (A := A) h hr (t := t) hj h0
      hz (fun u => (hQe j hj t 0 h0 hz u).2)
    rw [hΦw hjs] at hσ
    obtain ⟨a, ha⟩ := hvec u hu
    obtain ⟨a', ha'⟩ := hvec u' hu'
    simp only [M]
    rw [← ha, ← ha']
    exact A.toNearlySymmetricData.tamingForm_torusVector (hβf _ hσ) a a'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨β.bilinearComp (M 0) (M 0), fun v w => hβs _ _, fun v w hv hw' => ?_, fun s hs v hv => ?_⟩
  · simp only [ContinuousLinearMap.bilinearComp_apply]
    refine ⟨hedge 0 (Or.inl rfl) v w hv hw', ?_⟩
    rw [← ContinuousLinearMap.comp_apply (M 0), ← ContinuousLinearMap.comp_apply (M 0),
      ← hconst 1 h1]
    exact hedge 1 (Or.inr rfl) v w hv hw'
  · obtain ⟨hMu, -, hMJ⟩ := fibreFrame_props (J := J) h hr hQ (hmem hs)
    have hv' : M 0 v = M s (endRotation φ (-s) v) := by
      rw [hconst s hs, ContinuousLinearMap.comp_apply]
      congr 1
      simpa using (endRotation_neg_apply φ (-s) v).symm
    simp only [ContinuousLinearMap.bilinearComp_apply]
    rw [← ContinuousLinearMap.comp_apply (M 0) (endRotation φ s), ← hconst s hs, hv',
      show M s (framedStructure Φ Q J τ ((s, t), 0) (endRotation φ (-s) v)) = _ from hMJ τ _,
      hΦw hs]
    refine hβJ _ (A.toNearlySymmetricData.isPath_scaledPath J.2 hτ) s hs _ fun e => hv ?_
    have h2 : endRotation φ (-s) v = 0 :=
      (ContinuousLinearMap.isUnit_iff_bijective.1 hMu).1 (e.trans (map_zero (M s)).symm)
    rw [← endRotation_neg_apply φ (-s) v, h2, map_zero]

end TR

end FloerAnalysis
