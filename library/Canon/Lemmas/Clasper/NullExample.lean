/-
A flat Y-clasper of the 3-sphere beside a distant circle and around a circle through one leaf.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking

/-!
# The flat Y-clasper for two knots of the 3-sphere

Two knots of the 3-sphere in the complement of the flat Y-clasper: a circle far above it, which
has linking number zero with every curve in the plane of the clasper, and a circle of radius `10`
through the hole of the leaf at slot `0`, which links the core of this leaf.

## Main results

* `Clasper.sphereLinkingNumber_eq_zero_of_farKnot`: a curve of height zero does not link the far
  circle.
* `Clasper.sphereLinkingNumber_threadLink_ne_zero`: the circle through the hole links the core.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Clasper

/-- The linear coordinates of `ℝ × ℂ` are the height and the two coordinates of the plane. -/
theorem modelToEuclidean_eq (p : ℝ × ℂ) : modelToEuclidean p = !₂[p.1, p.2.re, p.2.im] := by
  obtain ⟨h, ζ⟩ := p
  have hp : ((h, ζ) : ℝ × ℂ) = h • Manifold3.realComplexBasis 0 +
      ζ.re • Manifold3.realComplexBasis 1 + ζ.im • Manifold3.realComplexBasis 2 := by
    simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two]
  rw [hp, map_add, map_add, map_smul, map_smul, map_smul, modelToEuclidean_basis,
    modelToEuclidean_basis, modelToEuclidean_basis]
  ext i
  fin_cases i <;> simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two]

/-- The linking number in the sphere of two curves of `ℝ³`. -/
theorem sphereLinkingNumber_eq_round
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (h0 : ∀ t, L 0 t = Knot.stereoInv (a t))
    (h1 : ∀ t, L 1 t = Knot.stereoInv (b t)) :
    L.sphereLinkingNumber 0 1 = round (Knot.linkingIntegral a b / (4 * Real.pi)) := by
  have hmiss : ∀ i t, L i t ≠ Knot.spherePole := by
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · rw [h0]; exact Knot.stereoInv_ne_spherePole _
    · rw [h1]; exact Knot.stereoInv_ne_spherePole _
  rw [L.sphereLinkingNumber_of_forall_ne_spherePole hmiss (by decide)]
  simp only [h0, h1, Knot.stereoProj_stereoInv]

/-- The circle of radius `1` in the plane `z = 0` of `ℝ³` with centre `(10, 0, 0)`. -/
def farKnot : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => Knot.xyCircle 10) (fun _ => Knot.contDiff_xyCircle 10)
    (fun _ => Knot.periodic_xyCircle 10) (fun _ => Knot.deriv_xyCircle_ne_zero 10)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, Knot.xyCircle_injective h⟩)

/-- The circle of radius `10` in the plane `Im ζ = 0` through the centre of the hole of the leaf
at slot `0`. -/
def threadCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[10 * Real.sin t, 76 / 5 + 10 * Real.cos t, 0]

/-- The core of the leaf at slot `0` of the flat Y-clasper. -/
def leafCoreZero (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 26 / 5 - 3 / 4 * Real.cos t, -(3 / 4 * Real.sin t)]

/-- The velocity of the circle through the hole. -/
theorem hasDerivAt_threadCircle (t : ℝ) : HasDerivAt threadCircle
    (!₂[10 * Real.cos t, -(10 * Real.sin t), 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin t).const_mul 10
  · simpa [threadCircle] using ((Real.hasDerivAt_cos t).const_mul 10).const_add (76 / 5 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of the core. -/
theorem hasDerivAt_leafCoreZero (t : ℝ) : HasDerivAt leafCoreZero
    (!₂[0, 3 / 4 * Real.sin t, -(3 / 4 * Real.cos t)] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_const t (0 : ℝ)
  · simpa [leafCoreZero] using ((Real.hasDerivAt_cos t).const_mul (3 / 4)).const_sub (26 / 5 : ℝ)
  · exact ((Real.hasDerivAt_sin t).const_mul (3 / 4)).neg

/-- The two curves are smooth. -/
theorem contDiff_threadCurves : ContDiff ℝ ∞ threadCircle ∧ ContDiff ℝ ∞ leafCoreZero := by
  constructor <;> (rw [contDiff_euclidean]; intro i; fin_cases i)
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)
  · exact (contDiff_const.mul Real.contDiff_sin).neg

/-- The circle through the hole, as a knot. -/
def threadKnot : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => threadCircle) (fun _ => contDiff_threadCurves.1)
    (fun _ t => by simp [threadCircle])
    (fun _ t h => by
      rw [(hasDerivAt_threadCircle t).deriv] at h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      simp at h0 h1
      nlinarith [Real.sin_sq_add_cos_sq t])
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      simp [threadCircle] at h0 h1
      exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h1 h0⟩)

/-- The circle through the hole does not meet the core. -/
theorem threadCircle_ne_leafCoreZero (s t : ℝ) : threadCircle s ≠ leafCoreZero t := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [threadCircle, leafCoreZero] at h0 h1 h2
  rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with hs | hs <;>
    rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with ht | ht <;>
      rw [hs, ht] at h1 <;> norm_num at h1

/-- The circle through the hole and the core, as a link. -/
def threadLink : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff ![threadCircle, leafCoreZero]
    (Fin.forall_fin_two.2 ⟨contDiff_threadCurves.1, contDiff_threadCurves.2⟩)
    (Fin.forall_fin_two.2 ⟨fun t => by simp [threadCircle], fun t => by simp [leafCoreZero]⟩)
    (Fin.forall_fin_two.2 ⟨fun t => threadKnot.deriv_ne_zero 0 t, fun t h => by
      rw [show ![threadCircle, leafCoreZero] 1 = leafCoreZero from rfl,
        (hasDerivAt_leafCoreZero t).deriv] at h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      simp at h1 h2
      nlinarith [Real.sin_sq_add_cos_sq t]⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun s t h => ⟨rfl, (threadKnot.injective
        (i := 0) (j := 0) h).2⟩, fun s t h => (threadCircle_ne_leafCoreZero s t h).elim⟩,
      Fin.forall_fin_two.2 ⟨fun s t h => (threadCircle_ne_leafCoreZero t s h.symm).elim,
        fun s t h => ⟨rfl, by
          have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
          have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
          simp [leafCoreZero] at h1 h2
          exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h1 h2⟩⟩⟩)

/-- The linking integral of the core and the circle through the hole is not zero. -/
theorem linkingIntegral_leafCoreZero_ne_zero :
    Knot.linkingIntegral leafCoreZero threadCircle ≠ 0 := by
  set H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s =>
    !₂[0, 26 / 5 + (u + 2) / 8 - (1 - u) / 4 * Real.cos s, -((1 - u) / 4 * Real.sin s)] with hH
  have hHa : H (-2) = leafCoreZero := by
    funext s; simp [hH, leafCoreZero]; norm_num
  have hHb : H 1 = fun _ => H 1 0 := by
    funext s; simp [hH]
  have hsm : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2 := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const
    · show ContDiff ℝ 2 fun p : ℝ × ℝ =>
        26 / 5 + (p.1 + 2) / 8 - (1 - p.1) / 4 * Real.cos p.2
      fun_prop
    · show ContDiff ℝ 2 fun p : ℝ × ℝ => -((1 - p.1) / 4 * Real.sin p.2)
      fun_prop
  have hds : deriv (H 0) 0 = !₂[0, 0, -(1 / 4)] := by
    refine HasDerivAt.deriv ?_
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact hasDerivAt_const 0 (0 : ℝ)
    · simpa [hH] using ((Real.hasDerivAt_cos 0).const_mul (1 / 4 : ℝ)).const_sub (26 / 5 + 2 / 8)
    · simpa [hH, Pi.neg_def] using ((Real.hasDerivAt_sin 0).const_mul (1 / 4 : ℝ)).fun_neg
  have hdu : deriv (fun v => H v 0) 0 = !₂[0, 3 / 8, 0] := by
    refine HasDerivAt.deriv ?_
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact hasDerivAt_const 0 (0 : ℝ)
    · have e : (fun v : ℝ => H v 0 1) = fun v => 26 / 5 + 3 / 8 * v := by
        funext v; simp [hH]; ring
      rw [show (fun v => H v 0 (⟨1, by omega⟩ : Fin 3)) = fun v => 26 / 5 + 3 / 8 * v from e]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 8)).const_add (26 / 5 : ℝ)
    · simpa [hH] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hD : Knot.tripleProduct (deriv (H 0) 0) (deriv threadCircle Real.pi)
      (deriv (fun v => H v 0) 0 - deriv (fun _ : ℝ => threadCircle Real.pi) 0) ≠ 0 := by
    rw [hds, hdu, (hasDerivAt_threadCircle Real.pi).deriv, deriv_const, sub_zero,
      Knot.tripleProduct, Matrix.det_fin_three]
    simp
  have key := Knot.linkingIntegral_sub_eq_of_crossing (g₁ := H) (g₂ := fun _ => threadCircle)
    (a := -2) (b := 1) (s₀ := 0) (t₀ := Real.pi) (by norm_num) (by norm_num) hsm
    ((contDiff_threadCurves.1.of_le ENat.LEInfty.out).comp contDiff_snd)
    (fun u s => by simp [hH]) (fun _ t => by simp [threadCircle])
    (by ext i; fin_cases i <;> simp [hH, threadCircle] <;> norm_num) ?_ hD
  · rw [hHa, hHb] at key
    have h0 : Knot.linkingIntegral (fun _ => H 1 0) threadCircle = 0 :=
      GaussLinking.gaussLinking_const_left _ _ _
    rw [h0, zero_sub] at key
    intro hz
    rw [hz, neg_zero] at key
    rcases mul_eq_zero.1 key.symm with h | h
    · exact absurd h (by positivity)
    · exact hD (Real.sign_eq_zero_iff.1 h)
  · intro u hu s t h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [hH, threadCircle] at h0 h1 h2
    obtain ⟨hu1, hu2⟩ := hu
    rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with ht | ht
    · exfalso
      rw [ht] at h1
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - u) / 4)
        (by linarith [Real.neg_one_le_cos s] : (0 : ℝ) ≤ 1 + Real.cos s)]
    · rw [ht] at h1
      rcases h2 with hu0 | hs
      · exfalso
        obtain rfl : u = 1 := by linarith
        norm_num at h1
      · rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc
        · rw [hc] at h1
          refine ⟨by linarith, ?_, ?_⟩
          · obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff s).1 hc
            exact ⟨m, by linarith⟩
          · obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.1 ht
            exact ⟨m, hm.symm⟩
        · exfalso
          rw [hc] at h1
          nlinarith

/-- In the sphere the circle through the hole has non-zero linking number with the core. -/
theorem sphereLinkingNumber_threadLink_ne_zero :
    threadLink.toSphere.sphereLinkingNumber 0 1 ≠ 0 := by
  rw [sphereLinkingNumber_eq_round (a := threadCircle) (b := leafCoreZero) (fun _ => rfl)
    (fun _ => rfl)]
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  obtain ⟨m, hm⟩ := threadLink.exists_int_linkingIntegral (i := 0) (j := 1) (by decide)
  have hs := threadLink.linkingIntegral_symm (i := 0) (j := 1) (by decide)
  change Knot.linkingIntegral threadCircle leafCoreZero = 4 * Real.pi * m at hm
  change Knot.linkingIntegral threadCircle leafCoreZero =
    Knot.linkingIntegral leafCoreZero threadCircle at hs
  rw [hm, mul_div_cancel_left₀ _ hpi, round_intCast]
  intro h
  apply linkingIntegral_leafCoreZero_ne_zero
  rw [← hs, hm, h, Int.cast_zero, mul_zero]

/-- A curve of height zero has linking number zero with the far circle. -/
theorem sphereLinkingNumber_eq_zero_of_farKnot
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : ∀ t, L 0 t = farKnot.toSphere 0 t)
    (h1 : ∀ t, ∃ p : ℝ × ℂ, p.1 = 0 ∧ L 1 t = modelToSphere p) :
    L.sphereLinkingNumber 0 1 = 0 := by
  have hmiss : ∀ i t, L i t ≠ Knot.spherePole := by
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · rw [h0]; exact Knot.stereoInv_ne_spherePole _
    · obtain ⟨p, -, hp⟩ := h1 t
      rw [hp]; exact Knot.stereoInv_ne_spherePole _
  obtain ⟨k, hk, hproj⟩ := L.exists_toSphere_eq hmiss
  have hk0 : ∀ t, k 0 t = Knot.xyCircle 10 t := fun t => by
    rw [hproj, h0]; exact Knot.stereoProj_stereoInv _
  have hk1 : ∀ t, k 1 t 0 = 0 := fun t => by
    obtain ⟨p, hp0, hp⟩ := h1 t
    rw [hproj, hp, modelToSphere, Knot.stereoProj_stereoInv, modelToEuclidean_eq]
    simpa using hp0
  rw [sphereLinkingNumber_eq_round (a := k 0) (b := k 1) (fun t => by rw [← hk]; rfl)
    (fun t => by rw [← hk]; rfl)]
  set H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s => (1 - u) • k 1 s + u • k 1 0 with hH
  have hsm : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).smul
      (((k.contDiff 1).of_le ENat.LEInfty.out).comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const)
  have key := Knot.linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := H) (g₂ := fun _ => k 0) hsm
    (((k.contDiff 0).of_le ENat.LEInfty.out).comp contDiff_snd)
    (fun u s => by simp only [hH, k.periodic 1 s]) (fun _ t => k.periodic 0 t) (u := 0) (u' := 1)
    (fun v _ s t h => by
      have e := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simp [hH, hk1, hk0, Knot.xyCircle_apply_zero] at e
      linarith [Real.neg_one_le_cos t])
  have e0 : H 0 = k 1 := by funext s; simp [hH]
  have e1 : H 1 = fun _ => k 1 0 := by funext s; simp [hH]
  rw [e0, e1, show Knot.linkingIntegral (fun _ => k 1 0) (k 0) = 0 from
    GaussLinking.gaussLinking_const_left _ _ _] at key
  rw [k.linkingIntegral_symm (by decide), key]
  simp

/-- The chart domains of the flat Y-clasper miss the far circle and the circle through the
hole. -/
theorem flatY_avoid {p : ℝ × ℂ} (hh : |p.1| < 1) :
    modelToSphere p ∉ farKnot.toSphere.carrier ∧
      (modelToSphere p ∈ threadKnot.toSphere.carrier →
        p.2.im = 0 ∧ (26 / 5 ≤ p.2.re ∧ p.2.re ≤ 53 / 10 ∨ 25 ≤ p.2.re)) := by
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 h
    have e := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) (Knot.stereoInv_injective ht)
    simp [farKnot, modelToEuclidean_eq, Knot.xyCircle_apply_zero] at e
    linarith [Real.neg_one_le_cos t, (abs_lt.1 hh).2]
  · intro h
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 h
    have e : threadCircle t = modelToEuclidean p := Knot.stereoInv_injective ht
    rw [modelToEuclidean_eq] at e
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) e
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e
    simp [threadCircle] at e0 e1 e2
    refine ⟨e2.symm, ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 hh
    have hc : 99 / 100 < Real.cos t ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    rcases le_total 0 (Real.cos t) with hp | hp
    · right; nlinarith [Real.cos_le_one t]
    · left; constructor <;> nlinarith [Real.neg_one_le_cos t]

/-- Chart domains lie at heights less than `1`. -/
theorem abs_fst_lt_one_of_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) : |p.1| < 1 := by
  rcases hp.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h

/-- The chart domain of a node lies at heights less than `1`. -/
theorem abs_fst_lt_one_of_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) : |p.1| < 1 := by
  rcases hp with ⟨h, -⟩ | h
  · exact h
  · obtain ⟨k, q, ⟨h', -⟩, rfl⟩ := Set.mem_iUnion.1 h
    exact h'

/-- A point that the rotation to slot `k` carries to the real point `r` is `r` times the inverse
direction of the slot. -/
theorem re_eq_of_slotDir_mul_im_eq_zero {k : Fin 3} {z : ℂ} (h : (slotDir k * z).im = 0) :
    z.re = (slotDir k * z).re * (slotDir k).re ∧ (k = 0 → z.im = 0) := by
  refine ⟨?_, fun hk => by simpa [hk, slotDir_zero] using h⟩
  have hn : (slotDir k).re * (slotDir k).re + (slotDir k).im * (slotDir k).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, norm_slotDir, one_pow]
  simp only [Complex.mul_re, Complex.mul_im] at h ⊢
  linear_combination -z.re * hn + (slotDir k).im * h

/-- A flat Y-clasper of the sphere for a knot that misses its charts. -/
def nullY (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, modelToSphere (slotRot k (stdFlip false p)) ∉ K.carrier)
    (hn : ∀ p ∈ nodeDomain, modelToSphere p ∉ K.carrier) :
    GraphClasper (Manifold.sphereOrientation 3) K.carrier :=
  (flatY (modelToSphere ⁻¹' K.carrier) hl hn).map (Manifold.sphereOrientation 3) K.carrier
    modelToSphere contMDiff_modelToSphere injective_modelToSphere preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact Set.mem_univ _)
    (fun _ => Iff.rfl)

/-- The flat Y-clasper beside the far circle. -/
def farY : GraphClasper (Manifold.sphereOrientation 3) farKnot.toSphere.carrier :=
  nullY farKnot.toSphere
    (fun k p hp => (flatY_avoid (p := slotRot k (stdFlip false p))
      (by simpa [slotRot, stdFlip] using abs_fst_lt_one_of_mem_leafDomain hp)).1)
    (fun p hp => (flatY_avoid (abs_fst_lt_one_of_mem_nodeDomain hp)).1)

/-- The flat Y-clasper with the circle through one of its leaves. -/
def threadY : GraphClasper (Manifold.sphereOrientation 3) threadKnot.toSphere.carrier :=
  nullY threadKnot.toSphere
    (fun k p hp hmem => by
      obtain ⟨him, hre⟩ := (flatY_avoid (p := slotRot k (stdFlip false p))
        (by simpa [slotRot, stdFlip] using abs_fst_lt_one_of_mem_leafDomain hp)).2 hmem
      rw [show (slotRot k (stdFlip false p)).2 = slotDir k * (26 / 5 - p.2) by
        simp [slotRot, stdFlip]] at him hre
      obtain ⟨hz, hz0⟩ := re_eq_of_slotDir_mul_im_eq_zero him
      generalize hρ : (slotDir k * (26 / 5 - p.2)).re = ρ at hre hz
      have e : (26 / 5 - p.2 : ℂ).re = 26 / 5 - p.2.re := by simp
      have hn : ‖p.2‖ * ‖p.2‖ = p.2.re * p.2.re + p.2.im * p.2.im := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, sq]
      obtain ⟨hd, hr⟩ := hp
      have hre' : p.2.re ≤ ‖p.2‖ := Complex.re_le_norm _
      rw [e] at hz
      by_cases hk : k = 0
      · have hi : p.2.im = 0 := by simpa using hz0 hk
        rw [hk, slotDir_zero, Complex.one_re, mul_one] at hz
        rw [hi] at hn
        rcases hd with ⟨-, h⟩ | ⟨-, h1, h2, -⟩ <;> rcases hre with ⟨a, b⟩ | a <;>
          nlinarith [norm_nonneg p.2]
      · rw [slotDir_re_of_ne_zero hk] at hz
        rcases hd with ⟨-, h⟩ | ⟨-, h1, h2, -⟩ <;> rcases hre with ⟨a, b⟩ | a <;> linarith)
    (fun p hp hmem => by
      obtain ⟨him, hre⟩ := (flatY_avoid (abs_fst_lt_one_of_mem_nodeDomain hp)).2 hmem
      rcases hp with ⟨-, h⟩ | h
      · have := Complex.re_le_norm p.2
        rcases hre with ⟨a, -⟩ | a <;> linarith
      · obtain ⟨k, q, ⟨-, h1, h2, -⟩, rfl⟩ := Set.mem_iUnion.1 h
        change (slotDir k * q.2).im = 0 at him
        change 26 / 5 ≤ (slotDir k * q.2).re ∧ _ ∨ 25 ≤ (slotDir k * q.2).re at hre
        obtain ⟨hz, -⟩ := re_eq_of_slotDir_mul_im_eq_zero him
        by_cases hk : k = 0
        · rw [hk, slotDir_zero, Complex.one_re, mul_one] at hz
          rw [hk, slotDir_zero] at hre
          rcases hre with ⟨a, -⟩ | a <;> linarith
        · rw [slotDir_re_of_ne_zero hk] at hz
          rcases hre with ⟨a, -⟩ | a <;> linarith)

/-- The star charts of `nullY`. -/
theorem isAtlas_nullY {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, modelToSphere (slotRot k (stdFlip false p)) ∉ K.carrier)
    (hn : ∀ p ∈ nodeDomain, modelToSphere p ∉ K.carrier) :
    IsAtlas (Manifold.sphereOrientation 3) K.carrier (nullY K hl hn).leaf (nullY K hl hn).diskLeaf
      (nullY K hl hn).node (nullY K hl hn).edge flatYEnds (fun _ => false)
      (fun c => modelToSphere ∘ flatYChart c) :=
  (isAtlas_flatY _ hl hn).map contMDiff_modelToSphere injective_modelToSphere
    preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact Set.mem_univ _) (fun _ => Iff.rfl)

end Clasper
