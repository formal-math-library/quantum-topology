/-
The part of the disc with holes below the real axis.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

/-!
# Paths below the holes

Below the real axis the model disc with holes is contractible: its points move down to the outer
circle.  So paths there with the same ends are homotopic.

## Main results

* `AdditionalLemmas.Lego.homotopic_of_im_nonpos`
-/

open Metric Set BordismPresentation.GenusZero Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ}

/-- The part of the model disc on and below the real axis. -/
def lowerHalf (k : ℕ) : Set ℂ :=
  {z | z ∈ modelDisc k ∧ z.im ≤ 0}

/-- Below a point of the lower half the disc has no holes. -/
theorem mk_mem_lowerHalf {z : ℂ} (hz : z ∈ lowerHalf k) {y : ℝ} (hy : y ≤ z.im)
    (h : z.re ^ 2 + y ^ 2 ≤ nodeRadius k ^ 2) (hR : 0 ≤ nodeRadius k) :
    (⟨z.re, y⟩ : ℂ) ∈ lowerHalf k := by
  obtain ⟨hz, h0⟩ := hz
  obtain ⟨-, h2⟩ := mem_modelDisc.1 hz
  refine ⟨mem_modelDisc.2 ⟨?_, fun i hi => (h2 i hi).trans ?_⟩, hy.trans h0⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) hR, Complex.sq_norm, Complex.normSq_mk]
    linarith
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, show (holeCentre k i).im = 0 from Complex.ofReal_im _,
      sub_zero]
    nlinarith

/-- The lower half of the outer circle lies in the disc. -/
theorem outerPoint_mem_lowerHalf (hk : 2 ≤ k) {x : ℝ} (hx : x ^ 2 ≤ nodeRadius k ^ 2) :
    (⟨x, -√(nodeRadius k ^ 2 - x ^ 2)⟩ : ℂ) ∈ lowerHalf k := by
  have hR : 0 ≤ nodeRadius k := (nodeRadius_pos (by omega)).le
  have hn : ‖(⟨x, -√(nodeRadius k ^ 2 - x ^ 2)⟩ : ℂ)‖ = nodeRadius k := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hR, Complex.sq_norm, Complex.normSq_mk, neg_mul_neg,
      Real.mul_self_sqrt (sub_nonneg.2 hx)]
    ring
  refine ⟨mem_modelDisc.2 ⟨hn.le, fun i hi => ?_⟩, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  have h1 := norm_sub_norm_le (⟨x, -√(nodeRadius k ^ 2 - x ^ 2)⟩ : ℂ) (holeCentre k i)
  have h2 := norm_holeCentre_add_lt hk hi
  linarith

/-- The lowest point of the outer circle. -/
theorem outer_mem_lowerHalf (hk : 2 ≤ k) : (-nodeRadius k * Complex.I : ℂ) ∈ lowerHalf k := by
  have h := outerPoint_mem_lowerHalf hk (x := 0) (by simpa using sq_nonneg _)
  convert h using 1
  apply Complex.ext <;> simp [Real.sqrt_sq (nodeRadius_pos (by omega : 1 ≤ k)).le]

/-- The lowest point of a hole. -/
theorem hole_mem_lowerHalf (hk : 2 ≤ k) {i : ℕ} (hi : i < k) :
    (holeCentre k i - 1 / 2 * Complex.I : ℂ) ∈ lowerHalf k := by
  have him (j : ℕ) : (holeCentre k j).im = 0 := Complex.ofReal_im _
  refine ⟨mem_modelDisc.2 ⟨?_, fun j hj => ?_⟩, by simp [him]⟩
  · refine (norm_sub_le _ _).trans ((norm_holeCentre_add_lt hk hi).le.trans' ?_)
    rw [norm_mul, Complex.norm_I]
    norm_num
  · refine (Complex.abs_im_le_norm _).trans' ?_
    simp [him]

/-- The lower half of the disc with holes is contractible. -/
theorem contractibleSpace_lowerHalf (hk : 2 ≤ k) : ContractibleSpace (lowerHalf k) := by
  have hR : 0 < nodeRadius k := nodeRadius_pos (by omega)
  have hre {z : ℂ} (hz : z ∈ lowerHalf k) : z.re ^ 2 + z.im ^ 2 ≤ nodeRadius k ^ 2 := by
    have h := (mem_modelDisc.1 hz.1).1
    rw [← sq_le_sq₀ (norm_nonneg _) hR.le, Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  have hre' {z : ℂ} (hz : z ∈ lowerHalf k) : z.re ^ 2 ≤ nodeRadius k ^ 2 := by
    nlinarith [hre hz]
  let b (x : ℝ) : ℂ := ⟨x, -√(nodeRadius k ^ 2 - x ^ 2)⟩
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hb : Continuous b := hmk.comp (f := fun x : ℝ => (x, _)) (by fun_prop)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨b 0, outerPoint_mem_lowerHalf hk (by simpa using sq_nonneg _)⟩, ?_⟩
  let f : C(lowerHalf k, lowerHalf k) :=
    ⟨fun z => ⟨b (z : ℂ).re, outerPoint_mem_lowerHalf hk (hre' z.2)⟩, by fun_prop⟩
  refine (show (ContinuousMap.id (lowerHalf k)).Homotopic f from ⟨⟨⟨fun p => ⟨⟨(p.2 : ℂ).re,
    (1 - p.1) * (p.2 : ℂ).im + p.1 * -√(nodeRadius k ^ 2 - (p.2 : ℂ).re ^ 2)⟩, ?_⟩, ?_⟩, fun z => ?_,
      fun z => ?_⟩⟩).trans ⟨⟨⟨fun p => ⟨b ((1 - p.1) * (p.2 : ℂ).re), ?_⟩, ?_⟩, fun z => ?_,
      fun z => ?_⟩⟩
  · have h1 := hre p.2.2
    have h2 : √(nodeRadius k ^ 2 - (p.2 : ℂ).re ^ 2) ^ 2 = nodeRadius k ^ 2 - (p.2 : ℂ).re ^ 2 :=
      Real.sq_sqrt (sub_nonneg.2 (hre' p.2.2))
    have h3 : -√(nodeRadius k ^ 2 - (p.2 : ℂ).re ^ 2) ≤ (p.2 : ℂ).im := by
      refine neg_le.1 (Real.le_sqrt_of_sq_le ?_)
      linarith [neg_sq (p.2 : ℂ).im]
    have h4 := p.2.2.2
    have h5 := p.1.2.1
    have h6 := p.1.2.2
    set d := √(nodeRadius k ^ 2 - (p.2 : ℂ).re ^ 2)
    have h7 : (1 - p.1) * (p.2 : ℂ).im + p.1 * -d ≤ (p.2 : ℂ).im := by nlinarith
    have h8 : -d ≤ (1 - p.1) * (p.2 : ℂ).im + p.1 * -d := by nlinarith
    refine mk_mem_lowerHalf p.2.2 h7 ?_ hR.le
    nlinarith
  · exact Continuous.subtype_mk (hmk.comp (f := fun p : unitInterval × lowerHalf k => (_, _))
      (by fun_prop)) _
  · simp
  · simp [f, b]
  · refine outerPoint_mem_lowerHalf hk ?_
    have h1 := hre' p.2.2
    have h5 := p.1.2.1
    have h6 := p.1.2.2
    rw [mul_pow]
    nlinarith [sq_nonneg (p.2 : ℂ).re, mul_nonneg h5 (sub_nonneg.2 h6)]
  · exact Continuous.subtype_mk (hb.comp (by fun_prop)) _
  · simp [f]
  · simp

/-- Paths below the real axis with the same ends are homotopic in the disc with holes. -/
theorem homotopic_of_im_nonpos (hk : 2 ≤ k) {a b : modelDisc k} {p q : Path a b}
    (hp : ∀ t, (p t : ℂ).im ≤ 0) (hq : ∀ t, (q t : ℂ).im ≤ 0) : p.Homotopic q := by
  have := contractibleSpace_lowerHalf hk
  let ι : C(lowerHalf k, modelDisc k) := ⟨fun z => ⟨z, z.2.1⟩, by fun_prop⟩
  let lift (r : Path a b) (hr : ∀ t, (r t : ℂ).im ≤ 0) :
      Path (⟨a, a.2, by simpa using hr 0⟩ : lowerHalf k) ⟨b, b.2, by simpa using hr 1⟩ :=
    ⟨⟨fun t => ⟨r t, (r t).2, hr t⟩, by fun_prop⟩, by simp, by simp⟩
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map ι

end AdditionalLemmas.Lego
