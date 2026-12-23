/-
Moving disc coordinates that blend two germs of plane diffeomorphisms along a framed path.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Blended disc coordinates along a framed path

Let a framed point move in the plane from `(a, v)` to `(a', v')`, and let `h` be a germ of an
orientation preserving diffeomorphism of the plane that carries `(a', v')` to `(a, v)`.  Then
there are coordinates in the discs around the moving point which carry it to `(a, v)`, are the
identity at early times and are `h` at late times.

## Main results

* `CGP.GluingExists.exists_blend`: the coordinates.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace CGP.GluingExists

/-- The signed area of the parallelogram on two vectors of the plane. -/
def area (u w : ℝ × ℝ) : ℝ :=
  u.1 * w.2 - u.2 * w.1

/-- The complex multiplication that takes the vector `ν` to the vector `v`. -/
def turnTo (ν v w : ℝ × ℝ) : ℝ × ℝ :=
  ((v.1 * ν.1 + v.2 * ν.2) / (ν.1 ^ 2 + ν.2 ^ 2) * w.1 -
      (v.2 * ν.1 - v.1 * ν.2) / (ν.1 ^ 2 + ν.2 ^ 2) * w.2,
    (v.2 * ν.1 - v.1 * ν.2) / (ν.1 ^ 2 + ν.2 ^ 2) * w.1 +
      (v.1 * ν.1 + v.2 * ν.2) / (ν.1 ^ 2 + ν.2 ^ 2) * w.2)

theorem sq_add_sq_pos {ν : ℝ × ℝ} (hν : ν ≠ 0) : 0 < ν.1 ^ 2 + ν.2 ^ 2 := by
  rcases eq_or_ne ν.1 0 with h | h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero fun h' => hν (Prod.ext h h'))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem turnTo_self {ν : ℝ × ℝ} (hν : ν ≠ 0) (v : ℝ × ℝ) : turnTo ν v ν = v := by
  have h := (sq_add_sq_pos hν).ne'
  ext <;> simp only [turnTo] <;> field_simp <;> ring

theorem turnTo_eq_id {v : ℝ × ℝ} (hv : v ≠ 0) (w : ℝ × ℝ) : turnTo v v w = w := by
  have h := (sq_add_sq_pos hv).ne'
  ext <;> simp only [turnTo] <;> field_simp <;> ring

theorem area_turnTo {ν v : ℝ × ℝ} (hν : ν ≠ 0) (w : ℝ × ℝ) :
    area v (turnTo ν v w) * (ν.1 ^ 2 + ν.2 ^ 2) = (v.1 ^ 2 + v.2 ^ 2) * area ν w := by
  have h := (sq_add_sq_pos hν).ne'
  simp only [turnTo, area]
  field_simp
  ring

/-- A linear map scales signed areas by that of the images of the standard basis. -/
theorem area_map (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u w : ℝ × ℝ) :
    area (L u) (L w) = area (L (1, 0)) (L (0, 1)) * area u w := by
  have e : ∀ u : ℝ × ℝ, L u = u.1 • L (1, 0) + u.2 • L (0, 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [e u, e w]
  simp only [area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **Blended disc coordinates.** -/
theorem exists_blend {γ ν : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    (hν0 : ∀ z, ν z ≠ 0) {a v a' v' : ℝ × ℝ} {h : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (ha' : a' ∈ O) (hh : ContDiffOn ℝ ∞ h O) (hha : h a' = a)
    (hhv : fderiv ℝ h a' v' = v)
    (hdet : 0 < area (fderiv ℝ h a' (1, 0)) (fderiv ℝ h a' (0, 1))) {b c : ℝ} (hbc : b < c)
    (hlow : ∀ z ≤ b, γ z = a ∧ ν z = v) (hhigh : ∀ z, c ≤ z → γ z = a' ∧ ν z = v') :
    ∃ (A : ℝ × ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ × ℝ)), IsOpen D ∧
      (∀ z, ((γ z).1, (γ z).2, z) ∈ D) ∧ ContDiffOn ℝ ∞ A D ∧
      (∀ z, A ((γ z).1, (γ z).2, z) = a) ∧
      (∀ z, fderiv ℝ A ((γ z).1, (γ z).2, z) ((ν z).1, (ν z).2, 0) = v) ∧
      (∀ z, 0 < area (fderiv ℝ A ((γ z).1, (γ z).2, z) (1, 0, 0))
        (fderiv ℝ A ((γ z).1, (γ z).2, z) (0, 1, 0))) ∧
      (∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ b → A p = (p.1, p.2.1)) ∧
      ∀ p : ℝ × ℝ × ℝ, c ≤ p.2.2 → A p = h (p.1, p.2.1) := by
  have hv : v ≠ 0 := (hlow b le_rfl).2 ▸ hν0 b
  have hv' : v' ≠ 0 := (hhigh c le_rfl).2 ▸ hν0 c
  set χ : ℝ → ℝ := fun z => Real.smoothTransition ((z - b) / (c - b)) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχb : ∀ z ≤ b, χ z = 0 := fun z hz => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχc : ∀ z, c ≤ z → χ z = 1 := fun z hz => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  set Y : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ := fun u p =>
    turnTo (ν p.2.2) u ((p.1, p.2.1) - γ p.2.2) with hY
  have hYs : ∀ u, ContDiff ℝ ∞ (Y u) := fun u => by
    have h1 : ∀ p : ℝ × ℝ × ℝ, (ν p.2.2).1 ^ 2 + (ν p.2.2).2 ^ 2 ≠ 0 := fun p =>
      (sq_add_sq_pos (hν0 _)).ne'
    simp only [hY, turnTo]
    fun_prop (disch := exact h1)
  set D : Set (ℝ × ℝ × ℝ) := {p | a' + Y v' p ∈ O}
  have hD : IsOpen D := hO.preimage (continuous_const.add (hYs v').continuous)
  have hcore : ∀ u z, Y u ((γ z).1, (γ z).2, z) = 0 := fun u z => by
    simp [hY, turnTo]
  have hcoreD : ∀ z, ((γ z).1, (γ z).2, z) ∈ D := fun z => by
    show a' + _ ∈ O
    rw [hcore, add_zero]
    exact ha'
  set A : ℝ × ℝ × ℝ → ℝ × ℝ := fun p =>
    (1 - χ p.2.2) • (a + Y v p) + χ p.2.2 • h (a' + Y v' p) with hA
  have hχp : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => χ p.2.2 := hχs.comp (by fun_prop)
  have hAs : ContDiffOn ℝ ∞ A D :=
    ((contDiff_const.sub hχp).smul (contDiff_const.add (hYs v))).contDiffOn.add
      (hχp.contDiffOn.smul (hh.comp (contDiff_const.add (hYs v')).contDiffOn fun _ hp => hp))
  -- the differential along horizontal vectors at the core
  have hdiff : ∀ z (w : ℝ × ℝ), fderiv ℝ A ((γ z).1, (γ z).2, z) (w.1, w.2, 0) =
      (1 - χ z) • turnTo (ν z) v w + χ z • fderiv ℝ h a' (turnTo (ν z) v' w) := by
    intro z w
    set g : ℝ → ℝ × ℝ × ℝ := fun t => ((γ z).1 + t * w.1, (γ z).2 + t * w.2, z)
    have hg : HasDerivAt g (w.1, w.2, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add (γ z).1
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add (γ z).2
    have hg0 : g 0 = ((γ z).1, (γ z).2, z) := by simp [g]
    have hYg : ∀ u t, Y u (g t) = t • turnTo (ν z) u w := fun u t => by
      ext <;> simp [hY, g, turnTo] <;> ring
    have h1 : HasDerivAt (A ∘ g) (fderiv ℝ A ((γ z).1, (γ z).2, z) (w.1, w.2, 0)) 0 := by
      have := ((hAs.contDiffAt (hD.mem_nhds (hg0 ▸ hcoreD z))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg
      rwa [hg0] at this
    have h2 : A ∘ g = fun t : ℝ => (1 - χ z) • (a + t • turnTo (ν z) v w) +
        χ z • h (a' + t • turnTo (ν z) v' w) := funext fun t => by
      simp only [Function.comp_apply, hA]
      rw [hYg, hYg]
    rw [h2] at h1
    refine h1.unique (HasDerivAt.add ?_ ?_)
    · have h3 : HasDerivAt (fun t : ℝ => a + t • turnTo (ν z) v w) (turnTo (ν z) v w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (turnTo (ν z) v w)).const_add a
      exact h3.const_smul (1 - χ z)
    · have h3 : HasFDerivAt h (fderiv ℝ h a') ((fun t : ℝ => a' + t • turnTo (ν z) v' w) 0) := by
        simpa using ((hh.contDiffAt (hO.mem_nhds ha')).differentiableAt (by simp)).hasFDerivAt
      have h4 : HasDerivAt (fun t : ℝ => a' + t • turnTo (ν z) v' w) (turnTo (ν z) v' w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (turnTo (ν z) v' w)).const_add a'
      exact (h3.comp_hasDerivAt 0 h4).const_smul (χ z)
  have hvec : ∀ z, (1 - χ z) • v + χ z • v = v := fun z => by rw [← add_smul]; simp
  refine ⟨A, D, hD, hcoreD, hAs, fun z => ?_, fun z => ?_, fun z => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · simp only [hA, hcore, add_zero, hha, ← add_smul, sub_add_cancel, one_smul]
  · rw [hdiff, turnTo_self (hν0 z), turnTo_self (hν0 z), hhv, hvec]
  · set w : ℝ × ℝ := (-(ν z).2, (ν z).1)
    have hw : area (ν z) w = (ν z).1 ^ 2 + (ν z).2 ^ 2 := by simp [area, w]; ring
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (fderiv ℝ A ((γ z).1, (γ z).2, z)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) with hLdef
    have hL : ∀ u : ℝ × ℝ, L u = fderiv ℝ A ((γ z).1, (γ z).2, z) (u.1, u.2, 0) :=
      fun u => by simp [hLdef]
    have key := area_map L (ν z) w
    rw [hL, hL, hL, hL, hdiff, hdiff, turnTo_self (hν0 z), turnTo_self (hν0 z), hhv, hvec,
      hw] at key
    have h5 : area (fderiv ℝ h a' v') (fderiv ℝ h a' (turnTo (ν z) v' w)) =
        area (fderiv ℝ h a' (1, 0)) (fderiv ℝ h a' (0, 1)) *
          area v' (turnTo (ν z) v' w) := area_map _ _ _
    rw [hhv] at h5
    have h6 := area_turnTo (v := v) (hν0 z) w
    have h7 := area_turnTo (v := v') (hν0 z) w
    have hp := sq_add_sq_pos (hν0 z)
    rw [hw] at h6 h7
    have h6' : area v (turnTo (ν z) v w) = v.1 ^ 2 + v.2 ^ 2 := mul_right_cancel₀ hp.ne' h6
    have h7' : area v' (turnTo (ν z) v' w) = v'.1 ^ 2 + v'.2 ^ 2 := mul_right_cancel₀ hp.ne' h7
    rw [h7'] at h5
    refine pos_of_mul_pos_left (lt_of_lt_of_eq ?_ key) hp.le
    have h8 : ∀ (s t : ℝ) (P Q : ℝ × ℝ), area v (s • P + t • Q) = s * area v P + t * area v Q :=
      fun s t P Q => by
        simp only [area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    rw [h8, h6', h5]
    have hq := mul_pos hdet (sq_add_sq_pos hv')
    rcases (Real.smoothTransition.le_one ((z - b) / (c - b))).lt_or_eq with hlt | heq
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) (sq_add_sq_pos hv))
        (mul_nonneg (Real.smoothTransition.nonneg _) hq.le)
    · simp [hχ, heq, hq]
  · obtain ⟨h1, h2⟩ := hlow _ hp
    simp [hA, hχb _ hp, hY, h1, h2, turnTo_eq_id hv]
  · obtain ⟨h1, h2⟩ := hhigh _ hp
    simp [hA, hχc _ hp, hY, h1, h2, turnTo_eq_id hv']

end CGP.GluingExists
