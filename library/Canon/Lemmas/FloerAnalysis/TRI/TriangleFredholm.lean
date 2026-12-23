/-
The linearised equation at a triangle of a multi-diagram has the index of its class.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrameOperator
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFramedSection
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndexBridge

/-!
# The index of the linearised equation at a triangle

In every chart family the equation linearised at a smooth triangle of a multi-diagram is, in the
frame of the index bridge, the operator of a framed strip.  So it is Fredholm and its index is
`∑ ⌊φv / π⌋ - ∑ ⌊φx / π⌋ - ∑ ⌊φy / π⌋ - d`, which is the index of the class of the triangle.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasTriangleFredholm`: the linearisation is Fredholm.
* `FloerAnalysis.MultiAnalyticData.hasTriangleFredholmIndex`: it has the index of the class.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)

include Δ hij hjl hil hab hbc hac hp hp' in
/-- At the section of a smooth triangle the linearised equation is Fredholm, and its index is that
of the class of the triangle. -/
theorem isFredholm_index_triangle {T : ℝ}
    (J : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hs : IsSmoothTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) J.1 x y v u)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V W₀ ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    let L := (fderiv ℝ (Punctured.puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (Punctured.PuncturedSections D.d isSpaced_zero p))
    IsFredholm L ∧ ∀ (hu : IsWhitneyTriangle (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v u) (μ : ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v) μ →
      L.toLinearMap.index = μ := by
  obtain ⟨r', hr', hle⟩ := exists_norm_rep_le_of_isTriangleSection h hξ
  obtain ⟨r, hr'r, hrρ⟩ := exists_between (max_lt hr' h.radius_pos)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr'r
  obtain ⟨Q, T₁, φv, φx, φy, hT₁, hQs, hQf, hQT, hQr, hφ, hend, hcor, hμ⟩ :=
    exists_triangle_bridge (Nat.one_le_iff_ne_zero.2 D.d_pos.ne') (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) h hr0.le hrρ
  obtain ⟨hfs, K, k, hk, hdec⟩ :=
    Δ.exists_hasPuncturedDecay_rep hij hjl hil hab hbc hac J.2 h hs hξ
  set f := Punctured.rep ξ with hf
  have hQ : IsStripFrame triangleStrip Φ Q f ρ r r' :=
    { radius_pos := hr0
      radius_lt := hrρ
      value_lt := (le_max_left _ _).trans_lt hr'r
      norm_le := hle
      smooth := hfs
      real := fun q _ hq m => Punctured.rep_mem_edge ξ hq m
      frame_smooth := hQs
      frame := hQf
      frame_real := hQr }
  obtain ⟨hstrip, hG, hG'⟩ :=
    Δ.isFramedStrip_triangle hab hbc hac J.2 h hT₁ hQ hQT hend hcor hs.1 hk hdec
  obtain ⟨R', hco⟩ := (Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T).exists_const h J 0
  have hmem : ∀ q ∈ openStrip, q ∈ triangleStrip := fun q hq =>
    puncturedStrip_zero ▸ Punctured.openStrip_subset_puncturedStrip hq
  have hnhds : ∀ q ∈ openStrip, triangleStrip ∈ 𝓝 q := fun q hq =>
    mem_of_superset (isOpen_openStrip.mem_nhds hq) hmem
  have hGu : ∀ q ∈ openStrip, IsUnit (Q (q, f q)) := fun q hq =>
    (hQf (q, f q) ⟨hmem q hq, (hQ.mem_ball q).1⟩).1
  have key := hstrip.isFredholm_index_of_frame hp hp' (fun k n => (hφ k n).1)
    (fun k n => (hφ k n).2.1) (fun _ k n => (hφ k n).2.2) hco
    (z := ((0 : EuclideanSpace ℝ (Fin 0)), ξ))
    (mem_puncturedDomain_of_isTriangleSection h.radius_pos (mem_univ _) hξ)
    ((hfs.of_le (by simp)).mono fun q hq => hmem q hq) hG hG' hGu
    (fun q hq => ?_) fun q hq => ?_
  · refine ⟨key.1, fun hu μ hiu => ?_⟩
    rw [key.2, (hμ ⟨u, hu⟩ f hξ μ).1 hiu]
    simp
  · rw [stripStructure_of_mem (hmem q hq),
      Δ.scaledFrame_one (J.2.2.1 _ (trianglePoint_mem (hmem q hq))).1.2, ← mul_assoc, ← mul_assoc,
      Ring.mul_inverse_cancel _ (hGu q hq), one_mul]
    rfl
  · rw [stripTerm, frameTerm, ← mul_assoc, Ring.mul_inverse_cancel _ (hGu q hq), one_mul,
      sectionTerm, fderivWithin_of_mem_nhds (hnhds q hq), fderivWithin_of_mem_nhds (hnhds q hq)]
    rfl

variable (T : ℝ)

include Δ hij hjl hil hab hbc hac hp hp' in
/-- **The linearised equation at the triangles of a multi-diagram is Fredholm.** -/
theorem hasTriangleFredholm :
    HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T p :=
  fun J _ _ _ _ hs _ _ _ _ _ _ h _ hξ =>
    (Δ.isFredholm_index_triangle hij hjl hil hab hbc hac hp hp' J hs h hξ).1

include Δ hij hjl hil hab hbc hac hp hp' in
/-- **The linearised equation at a triangle has the index of its class.** -/
theorem hasTriangleFredholmIndex :
    HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T p :=
  fun J _ _ _ _ hs hu μ hμ _ _ _ _ _ _ h _ hξ =>
    (Δ.isFredholm_index_triangle hij hjl hil hab hbc hac hp hp' J hs h hξ).2 hu μ hμ

end FloerAnalysis.MultiAnalyticData
