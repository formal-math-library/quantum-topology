/-
Smooth loops whose points are ambient isotopic have the same class.
-/
import Canon.Bridge.Proofs.MarkedSkein.Charts
import Canon.Lemmas.MarkedSurface.CircleReparam
import Canon.Lemmas.MarkedSurface.LoopPath
import Canon.Lemmas.MarkedSurface.PlaneSubspace
import Canon.Lemmas.Topology.CircleFamily
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Endgame
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible

/-!
# Ambient isotopic simple loops

An ambient isotopy keeps the interior of the surface and the marked points, so it moves a simple
loop through free points onto a parametrisation of the other one. Hence two simple loops with
ambient isotopic points deform into one another and have the same class.

## Main results

* `Canon.MarkedSurface.isInteriorPoint_homeomorph`: homeomorphisms keep the interior;
* `Canon.MarkedSurface.CurveDiagram.mk_single_eq_of_ambientIsotopic`: the classes agree.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.MarkedSurface

variable {T : MarkedSurface}

/-- A homeomorphism of a surface keeps its interior. -/
lemma isInteriorPoint_homeomorph (f : T.carrier ≃ₜ T.carrier) {x : T.carrier}
    (hx : (𝓡∂ 2).IsInteriorPoint x) : (𝓡∂ 2).IsInteriorPoint (f x) := by
  by_contra hfx
  obtain ⟨e, hxe, -, -, -⟩ := exists_planeChart hx
  obtain ⟨e', hfe, h0, -, -⟩ := exists_halfChart hfx
  set E := (e'.symm.trans f.symm.toOpenPartialHomeomorph).trans e
  have hE : e' (f x) ∈ E.source :=
    ⟨⟨e'.map_source hfe, trivial⟩, by
      show f.symm (e'.symm (e' (f x))) ∈ e.source
      rwa [e'.left_inv hfe, f.symm_apply_apply]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (_root_.MarkedSurface.isOpen_image_val_source E) 0
    ⟨_, hE, h0⟩
  obtain ⟨z, -, hz⟩ := hball (show (-(r / 2 : ℝ) * Complex.I : ℂ) ∈ Metric.ball 0 r by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith)
  have : 0 ≤ (z : ℂ).im := z.2
  rw [hz] at this
  simp at this
  linarith

namespace CurveDiagram

variable {D D' : CurveDiagram T}

/-- Two simple loops with ambient isotopic points have the same class. -/
theorem mk_single_eq_of_ambientIsotopic {i : Fin D.numCurves} {j : Fin D'.numCurves}
    (hD : (D.single i).IsCrossingless) (hD' : (D'.single j).IsCrossingless)
    (hi : D.isArc i = false) (hj : D'.isArc j = false)
    (h : _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier) (D.component i)
      (D'.component j)) :
    ClassicalSkeinAlgebra.mk (D.single i) = ClassicalSkeinAlgebra.mk (D'.single j) := by
  obtain ⟨h, hh, h0, hfix, h1⟩ := h
  have hin : ∀ (G : CurveDiagram T) (k : Fin G.numCurves), G.isArc k = false →
      ∀ t, t ∈ innerDomain (G.isArc k) := fun G k hk t => by rw [hk]; trivial
  have hcont : ∀ (G : CurveDiagram T) (k : Fin G.numCurves), G.isArc k = false →
      Continuous (G.curve k) := fun G k hk => by
    have := G.isTransverse.continuousOn k
    rw [hk] at this
    exact continuousOn_univ.1 this
  let H : ℝ → ℝ → T.carrier := fun u t => h (projIcc 0 1 zero_le_one u) (D.curve i t)
  have hH : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
    hh.comp (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk
      ((hcont D i hi).comp continuous_snd))
  have hfree : ∀ u t, H u t ∈ T.freePoints := fun u t => by
    obtain ⟨hint, hm⟩ := D.isTransverse.mem_freePoints (hin D i hi t)
    refine ⟨isInteriorPoint_homeomorph _ hint, fun hmem => hm ?_⟩
    have e : H u t = D.curve i t := (h _).injective (hfix _ _ hmem)
    rwa [e] at hmem
  have hper : ∀ u, Periodic (H u) 1 := fun u t => by
    simp only [H, D.isTransverse.periodic hi t]
  have e0 : H 0 = D.curve i := funext fun t => by simp [H, h0]
  have hinj : ∀ (G : CurveDiagram T) (k : Fin G.numCurves), G.isArc k = false →
      (G.single k).IsCrossingless → ∀ s t, G.curve k s = G.curve k t → ∃ m : ℤ, t = s + m :=
    fun G k hk hG s t e => (hG (0 : Fin 1) (0 : Fin 1) s (hin G k hk s) t (hin G k hk t) e).2
  obtain ⟨φ, d, hφ, hd, hstep, hval⟩ := exists_reparam_of_periodic (hcont D' j hj)
    (D'.isTransverse.periodic hj) (hinj D' j hj hD') (g := H 1)
    (hH.comp (continuous_const.prodMk continuous_id)) (hper 1)
    (fun s t e => hinj D i hi hD s t ((h _).injective e)) (by
      rintro _ ⟨t, rfl⟩
      have hmem : H 1 t ∈ h 1 '' D.component i :=
        ⟨D.curve i t, ⟨t, innerDomain_subset _ (hin D i hi t), rfl⟩, by simp [H]⟩
      rw [h1] at hmem
      obtain ⟨s, -, hs⟩ := hmem
      exact ⟨s, hs⟩)
  have hsame : HasSameLoopValue T.freePoints (D.curve i) (D'.curve j) := by
    rw [← e0]
    exact (HasSameLoopValue.of_homotopy hH.continuousOn (fun u _ t => hfree u t)
      fun u _ => hper u).trans (HasSameLoopValue.of_reparam hφ hd hstep (hcont D' j hj)
        (fun t => D'.isTransverse.mem_freePoints (hin D' j hj t)) (D'.isTransverse.periodic hj)
        hval)
  set x₀ : T.freePoints := ⟨D.curve i 0, D.isTransverse.mem_freePoints (hin D i hi 0)⟩
  have hrD : RunsIn x₀ (D.curve i) univ :=
    D.runsIn_curve isPreconnected_univ (fun t _ => hin D i hi t) (mem_univ 0) (Joined.refl _)
  have hrD' := (hsame x₀).1.1 hrD
  -- the other loop, run in the same direction
  obtain ⟨R, r, hRc, hRa, hRmk, hRrun, hRv⟩ : ∃ (R : CurveDiagram T) (r : Fin R.numCurves),
      (R.single r).IsCrossingless ∧ R.isArc r = false ∧
      ClassicalSkeinAlgebra.mk (R.single r) = ClassicalSkeinAlgebra.mk (D'.single j) ∧
      RunsIn x₀ (R.curve r) univ ∧
      IsConj (segmentValue x₀ (D.curve i) 0 1) (segmentValue x₀ (R.curve r) 0 1) := by
    rcases (hsame x₀).2 hrD with e | e
    · exact ⟨D', j, hD', hj, rfl, hrD', e⟩
    · obtain ⟨R, r, hRc, hRa, hRmk, hRrun, hRv⟩ := exists_oriented_copy j hj hD' hrD' (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, pow_one, zpow_neg_one] at hRv
      exact ⟨R, r, hRc, hRa, hRmk, hRrun, e.trans hRv.symm⟩
  have hdef : (D.single i).Deforms (R.single r) := Deforms.of_segmentValue (Equiv.refl _)
    (fun _ => hRa.trans hi.symm) (fun _ _ => ⟨x₀, hrD, hRrun, hRv⟩)
    fun _ hk => absurd (hi.symm.trans hk) (by simp)
  have hsigned : ∀ {G : CurveDiagram T}, G.IsCrossingless →
      G.signedClass = ClassicalSkeinAlgebra.mk G := fun {G} hG => G.signedClass_eq_mk
    (subset_empty_iff.1 (G.nullCrossings_subset.trans (crossingPoints_eq_empty_iff.2 hG).le))
  rw [← hRmk, ← hsigned hD, ← hsigned hRc, hdef.signedClass_eq]

end CurveDiagram

end Canon.MarkedSurface

end
