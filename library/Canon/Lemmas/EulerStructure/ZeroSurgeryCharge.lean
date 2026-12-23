/-
The Euler structures presented by the charges one and minus one on the unknot.
-/
import Canon.Lemmas.DehnSurgery.BorromeanSurgery
import Canon.Lemmas.EulerStructure.TubePushForward
import Canon.Lemmas.EulerStructure.UnknotCharge
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.SolidTorusExchange
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# The charges one and minus one on the unknot

Surgery on the great circle `z₂ = 0` of the 3-sphere framed by the integer `m` gives `S¹ × S²` for
`m = 0` and a lens space for `m ≠ 0`.  The rotation `T₂` of `z₂` turns the meridians of every tube
of the circle, whatever the framing, so it goes on over the new solid torus as the velocity of its
core.  Thus `-T₂` is carried to a field `v` without zeros, and this field is the gluing of the field
of the exterior with the Chern class `t⁻¹` and of the distinguished field of the new solid torus:
the charge `-1` presents its class, with the Chern vector `2 + m`.  With the other sign `T₂`
gives the field of the exterior with the Chern class `t`, and the charge `1` presents a class too.

The same fields are glued for every rational coefficient with a denominator `q ≠ 0`.

## Main results

* `Manifold3.UnknotCharge.isChargeField_zeroExterior`: the field of the exterior.
* `Manifold3.UnknotCharge.exists_isGluedField_filling`: the gluing, for a rational surgery.
* `Manifold3.UnknotCharge.exists_isChargeStructure_zero_neg_one`: the structure presented.
* `Manifold3.UnknotCharge.exists_isChargeStructure_zero_one`: the charge `1` presents one too.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Manifold3.UnknotCharge

open Knot.SphereTube IsChargeStructure Knot.Tube

variable {m : ℤ}

/-- The profile along the second rotation of the opposite with the sign `σ`: `∂/∂x` of a collar
of the tube framed by `m` runs `m` times around the circle `z₁ = 0` while it runs once along the
great circle. -/
def framedFarCut (m : ℤ) (σ q : ℝ) : ℝ := σ * farCut q + m * Real.sin (Real.pi * outerCollar q)

theorem continuous_framedFarCut (m : ℤ) (σ : ℝ) : Continuous (framedFarCut m σ) :=
  (continuous_const.mul continuous_farCut).add (continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul (continuous_unitClamp.comp
      ((continuous_const.mul continuous_innerRadius).sub continuous_const)))))

/-- The opposite of the field of the exterior in normal form on the collar of the tube. -/
theorem isOppositeOn_zeroExterior (σ : ℝ) :
    IsOppositeOn {collar (tube m) 0 1} (tube m).exterior
      (torusField (outerAxial σ) (outerRadial (1 / 2)) fun q => -outerAxial σ q)
      (torusField (outerOppositeAxial σ) outerOppositeRadial (framedFarCut m σ)) := by
  refine ⟨fun c hc p hp => ?_, fun x hx hnot => ?_⟩
  · rw [mem_singleton_iff] at hc
    subst hc
    have hr : innerRadius ((1 + 1 * p.2.2 / 2) ^ 2 / (1 + (1 + 1 * p.2.2 / 2) ^ 2)) =
        1 + p.2.2 / 2 := by
      rw [innerRadius_sq (by linarith [hp.1]) (by linarith [hp.2])]
      ring
    have hfar := farCut_of_le (hr.trans_le (by linarith [hp.2] : 1 + p.2.2 / 2 ≤ 3 / 2))
    have hs : unitClamp (2 * (1 + p.2.2 / 2) - 2) = p.2.2 := by
      rw [show 2 * (1 + p.2.2 / 2) - 2 = p.2.2 by ring, unitClamp_of_mem hp]
    refine torusField_collar m one_ne_zero rfl ?_ ?_ ?_ ?_ ?_ ?_
    · rw [outerAxial, hfar, mul_zero]
    · rw [outerAxial, hfar, mul_zero, neg_zero]
    · rw [outerRadial, hr, max_eq_left (by linarith [hp.1]),
        show 1 + 1 * p.2.2 / 2 = 1 + p.2.2 / 2 by ring,
        mul_div_cancel₀ _ (by linarith [hp.1])]
      norm_num
    · rw [outerOppositeAxial, outerCollar, hr, hs, hfar, mul_zero, sub_zero]
    · rw [framedFarCut, outerOppositeAxial, outerCollar, hr, hs, hfar]
      ring
    · rw [outerOppositeRadial, outerCollar, hr, hs]
  · have hq := (mem_exterior_tube_iff m x).1 hx
    have hge : 1 ≤ innerRadius (sndSq x) :=
      le_innerRadius zero_le_one one_le_two (by norm_num; linarith)
    have hgt : 3 / 2 < innerRadius (sndSq x) := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨⟨t, w⟩, hpx, hn⟩ := exists_tube_eq_innerRadius m x (by linarith)
      dsimp only at hn
      refine hnot _ (mem_singleton _) (t, Complex.arg w, 2 * ‖w‖ - 2)
        ⟨by linarith, by linarith⟩ ?_
      rw [← hpx, collar_eq_polar]
      dsimp only [Knot.Tube.polarMap]
      rw [show 1 + 1 / 2 * (2 * ‖w‖ - 2) = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    have hs : outerCollar (sndSq x) = 1 := unitClamp_of_one_le (by linarith)
    rw [← torusField_neg]
    refine torusField_congr ?_ ?_ ?_ <;>
      simp [outerOppositeAxial, outerOppositeRadial, outerAxial, framedFarCut, hs]

/-- The profile along the second rotation of the field of the exterior. -/
def zeroAngular (q : ℝ) : ℝ := -turnCut (innerRadius q)

/-- The radial profile of the field of the exterior. -/
def zeroRadial (q : ℝ) : ℝ := (1 - turnCut (innerRadius q)) * outerRadial 1 q

/-- The field of the exterior: inwards on the boundary torus, minus the rotation of the second
coordinate far from it. -/
def zeroExteriorField (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : TangentSpace (𝓡 3) x :=
  torusField (fun _ => 0) zeroRadial zeroAngular x

theorem continuous_zeroAngular : Continuous zeroAngular :=
  (continuous_turnCut.comp continuous_innerRadius).neg

theorem continuous_zeroRadial : Continuous zeroRadial :=
  (continuous_const.sub (continuous_turnCut.comp continuous_innerRadius)).mul
    (continuous_outerRadial 1)

/-- The homotopies behind the Chern class of the field of the exterior with the sign `σ`. -/
theorem zeroExterior_homotopies {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsOppositeClassOn {collar (tube m) 0 1} (tube m).exterior
        (torusField (fun _ => 0) zeroRadial fun q => σ * zeroAngular q)
        (torusField (outerOppositeAxial σ) outerOppositeRadial (framedFarCut m σ)) ∧
      HomologousOn {collar (tube m) 0 1} (tube m).exterior
        (torusField (outerOppositeAxial σ) outerOppositeRadial (framedFarCut m σ))
        (torusField (fun _ => -σ) outerStraightRadial fun _ => σ) ∧
      HomologousOn {collar (tube m) 0 1} (tube m).exterior
        (torusField (outerTwistAxial σ) outerTwistRadial fun q => -outerTwistAxial σ q)
        (torusField (fun _ => 0) zeroRadial fun q => σ * zeroAngular q) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hneg : ∀ c : ℝ, 0 < c → ∀ q, outerRadial c q < 0 := fun c hc q =>
    div_neg_of_neg_of_pos (neg_lt_zero.2 hc) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hcoeff : ∀ (a b c : ℝ → ℝ), c 1 ≠ 0 →
      (∀ q ∈ Icc (1 / 2 : ℝ) 1, a q ≠ 0 ∨ b q ≠ 0 ∨ c q ≠ 0) →
      ∀ x ∈ (tube m).exterior, torusCoeff a b c x ≠ 0 := fun a b c hc h x hx => by
    have hq := (mem_exterior_tube_iff m x).1 hx
    refine torusCoeff_ne_zero x (h _ ⟨hq, (sndSq_mem_Icc x).2⟩) (fun e => ?_) fun e => by rwa [e]
    rw [e] at hq
    norm_num at hq
  have hz1 : zeroAngular 1 = -1 := by
    have h2 := le_innerRadius (a := 2) (q := 1) (by norm_num) le_rfl (by norm_num)
    rw [zeroAngular, turnCut_of_ge (by linarith)]
  have hzh : zeroRadial (1 / 2) = -1 := by
    rw [zeroRadial, innerRadius_half, turnCut_of_le (by norm_num), outerRadial, innerRadius_half]
    norm_num
  have h₁ : HomologousOn {collar (tube m) 0 1} (tube m).exterior
      (torusField (fun _ => 0) zeroRadial fun q => σ * zeroAngular q)
      (torusField (outerAxial σ) (outerRadial (1 / 2)) fun q => -outerAxial σ q) := by
    refine homologousOn_torusField m one_ne_zero continuous_const continuous_zeroRadial
      (continuous_const.mul continuous_zeroAngular) (continuous_outerAxial σ)
      (continuous_outerRadial _)
      (continuous_outerAxial σ).neg (fun t ht => hcoeff _ _ _ ?_ fun q _ => ?_)
      (by rw [hzh]; norm_num) (by linarith [hneg _ one_half_pos (1 / 2)])
    · show (1 - t) * (σ * zeroAngular 1) + t * -outerAxial σ 1 ≠ 0
      rw [hz1, outerAxial, farCut_one]
      intro h
      exact hσ0 (by linarith)
    · have hturn := unitClamp_mem (4 * innerRadius q - 6)
      by_cases h : (1 - t) * zeroRadial q + t * outerRadial (1 / 2) q = 0
      · refine Or.inr (Or.inr ?_)
        have htc' : turnCut (innerRadius q) ≤ 1 := hturn.2
        have hzr : zeroRadial q ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (hneg 1 one_pos q).le
        have hle : (1 - t) * zeroRadial q ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hzr
        have ht0 : t = 0 := by
          by_contra hne
          have h' := mul_neg_of_pos_of_neg (lt_of_le_of_ne ht.1 (Ne.symm hne))
            (hneg _ one_half_pos q)
          linarith
        subst ht0
        have htc : turnCut (innerRadius q) = 1 := by
          simp [zeroRadial, (hneg 1 one_pos q).ne] at h
          linarith
        simp [zeroAngular, htc, hσ0]
      · exact Or.inr (Or.inl h)
  have ho1 : outerOppositeAxial σ 1 = -σ := by
    have h2 := le_innerRadius (a := 2) (q := 1) (by norm_num) le_rfl (by norm_num)
    rw [outerOppositeAxial, outerCollar, unitClamp_of_one_le (by linarith), farCut_one, mul_one,
      Real.sin_pi]
    norm_num
  have hff : framedFarCut m σ 1 = σ := by
    have h2 := le_innerRadius (a := 2) (q := 1) (by norm_num) le_rfl (by norm_num)
    rw [framedFarCut, outerCollar, unitClamp_of_one_le (by linarith), farCut_one, mul_one,
      mul_one, Real.sin_pi, mul_zero, add_zero]
  have hbo : outerOppositeRadial (1 / 2) < 0 := by
    rw [outerOppositeRadial, outerCollar, innerRadius_half, unitClamp_of_nonpos (by norm_num),
      mul_zero, Real.cos_zero, one_mul]
    exact hneg _ one_half_pos _
  have h₂ : HomologousOn {collar (tube m) 0 1} (tube m).exterior
      (torusField (outerOppositeAxial σ) outerOppositeRadial (framedFarCut m σ))
      (torusField (outerOppositeAxial σ) outerOppositeRadial
        fun q => -outerOppositeAxial σ q) := by
    refine homologousOn_torusField m one_ne_zero (continuous_outerOppositeAxial σ)
      continuous_outerOppositeRadial (continuous_framedFarCut m σ) (continuous_outerOppositeAxial σ)
      continuous_outerOppositeRadial (continuous_outerOppositeAxial σ).neg
      (fun t _ => hcoeff _ _ _ ?_ fun q _ => ?_) (by linarith) (by linarith)
    · show (1 - t) * framedFarCut m σ 1 + t * -outerOppositeAxial σ 1 ≠ 0
      rw [ho1, hff]
      intro h
      exact hσ0 (by linarith)
    · by_cases h : Real.cos (Real.pi * outerCollar q) = 0
      · refine Or.inl ?_
        have e : outerCollar q = 1 / 2 := eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) h
        have e' := eq_half_of_unitClamp e
        have ha : outerOppositeAxial σ q = 1 := by
          rw [outerOppositeAxial, e, farCut_of_le (by linarith), mul_one_div,
            Real.sin_pi_div_two]
          norm_num
        show (1 - t) * outerOppositeAxial σ q + t * outerOppositeAxial σ q ≠ 0
        rw [ha]
        norm_num
      · refine Or.inr (Or.inl ?_)
        show (1 - t) * outerOppositeRadial q + t * outerOppositeRadial q ≠ 0
        rw [← add_mul, sub_add_cancel, one_mul]
        exact mul_ne_zero h (hneg _ one_half_pos q).ne
  obtain ⟨hw, hv⟩ := exterior_homologous (σ := σ) m hσ
  have h₃ : HomologousOn {collar (tube m) 0 1} (tube m).exterior
      (torusField (outerAxial σ) (outerRadial 1) fun q => -outerAxial σ q)
      (torusField (outerAxial σ) (outerRadial (1 / 2)) fun q => -outerAxial σ q) := by
    have hco : Continuous fun q => -outerAxial σ q := (continuous_outerAxial σ).neg
    have h := homologousOn_exterior m (-1) (continuous_outerRadial 1) hco
      (continuous_outerRadial (1 / 2)) hco (fun q _ => Or.inr (hneg 1 one_pos q).ne)
      (fun q _ => Or.inr (hneg _ one_half_pos q).ne)
      (by rcases hσ with rfl | rfl <;> norm_num [outerAxial, farCut_one])
      (hneg 1 one_pos _) (hneg _ one_half_pos _)
    simp only [neg_one_mul, neg_neg] at h
    exact h
  exact ⟨⟨_, h₁, isOppositeOn_zeroExterior σ⟩, h₂.trans hw, hv.trans (h₃.trans h₁.symm)⟩

/-- **The fields of the exterior for the charges `1` and `-1`.**  On the exterior of a
tube of the great circle the field turning from the normal to `k` times the rotation of `z₂` has
the Chern class of the meridian taken `k` times. -/
theorem isChargeField_zeroExterior_sign (k : ℤ) (hk : k = 1 ∨ k = -1) :
    IsChargeField (tube m) (fun _ => k)
      (torusField (fun _ => 0) zeroRadial fun q => -(k : ℝ) * zeroAngular q) := by
  have hext : (tube (-1)).exterior = (tube m).exterior := by
    ext x
    rw [mem_exterior_tube_iff, mem_exterior_tube_iff]
  have h0 : ∀ t, Kirby.complexHopf 0 t = greatCircle 0 t := fun t => Subtype.ext <| by
    rw [Kirby.coe_complexHopf_zero, coe_greatCircle]
  have h1 : ∀ t, Kirby.complexHopf 1 t =
      greatCircle.mapDiffeo Kirby.swapDiffeomorph 0 t := fun t => Subtype.ext <| by
    rw [Kirby.coe_complexHopf_one]
    change _ = Manifold.swapPairs (greatCircle 0 t : EuclideanSpace ℝ (Fin 4))
    rw [coe_greatCircle, Manifold.swapPairs_apply]
    simp
  rcases hk with rfl | rfl
  · obtain ⟨ho, hw, hv⟩ := zeroExterior_homotopies (σ := -((1 : ℤ) : ℝ)) (Or.inr (by simp))
    simp only [Int.cast_one] at ho hw hv ⊢
    refine ⟨_, dualTube, ?_, fun j => ?_⟩
    · rw [range_collar_tube]
      exact ⟨_, ho, _, _, hw, hext ▸ isTwistOn_dualTube, hv⟩
    · obtain rfl := Subsingleton.elim j 0
      refine ⟨Kirby.complexHopf.reindex (Equiv.swap 0 1), h1, h0, ?_⟩
      rw [Knot.Link.sphereLinkingNumber_reindex, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Kirby.sphereLinkingNumber_complexHopf']
  · obtain ⟨ho, hw, hv⟩ := zeroExterior_homotopies (σ := -((-1 : ℤ) : ℝ)) (Or.inl (by simp))
    simp only [Int.cast_neg, Int.cast_one, neg_neg] at ho hw hv ⊢
    refine ⟨_, dualTube.rev, ?_, fun j => ?_⟩
    · rw [range_collar_tube]
      exact ⟨_, ho, _, _, hw, hext ▸ isTwistOn_dualTube_rev, hv⟩
    · obtain rfl := Subsingleton.elim j 0
      refine ⟨(Kirby.complexHopf.reindex (Equiv.swap 0 1)).reorient fun i => decide (i = 0),
        fun t => h1 (-t), fun t => h0 t, ?_⟩
      rw [Knot.Link.sphereLinkingNumber_reorient, Knot.Link.sphereLinkingNumber_reindex,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Kirby.sphereLinkingNumber_complexHopf']
      simp

/-- **The field of the exterior for the charge `-1`.**  On the exterior of a tube of
the great circle the field turning from the normal to minus the rotation of `z₂` has the Chern
class of the meridian run backwards. -/
theorem isChargeField_zeroExterior : IsChargeField (tube m) (fun _ => -1) zeroExteriorField := by
  have h := isChargeField_zeroExterior_sign (m := m) (-1) (Or.inr rfl)
  simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul] at h
  exact h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a curve carried by a map of `ℝ × ℂ`. -/
theorem mfderiv_comp_curve {f : ℝ × ℂ → M} {γ : ℝ → ℝ × ℂ} {γ' : ℝ × ℂ} {b : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (γ b)) (hγ : HasDerivAt γ γ' b) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ γ) b 1 : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (γ b) γ' := by
  have h := congrArg (fun D => D (1 : ℝ))
    (mfderiv_comp b hf hγ.differentiableAt.mdifferentiableAt)
  refine h.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (γ b)) ?_)
  simp [mfderiv_eq_fderiv, hγ.hasFDerivAt.fderiv]
  exact one_smul ℝ γ'

/-! ### Fields carried over the new solid torus

The tube `V` parametrizes the new solid torus of a surgery, with discs bounded by `p` meridians and
`q` parallels of the old tube `U`. -/

section Filling

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Knot.Tube K}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C}
  {p q x y : ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Every point of the new solid torus off the core comes from a point at the same radius. -/
theorem exists_apply_filling
    (hV : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      φ (U 0 (y * t - q * θ, Complex.exp (a + (x * t - p * θ) * Complex.I)))) (w : ℝ × ℂ)
    (hw : w.2 ≠ 0) : ∃ z : ℝ × ℂ, ‖z.2‖ = ‖w.2‖ ∧ φ (U 0 z) = V 0 w := by
  have h := hV w.1 (Real.log ‖w.2‖) (Complex.arg w.2)
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
    Complex.norm_mul_exp_arg_mul_I] at h
  refine ⟨_, ?_, h.symm⟩
  simp [Complex.norm_exp, Real.exp_log (norm_pos_iff.2 hw)]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point of the old tube off the core goes to a point of the new solid torus at the same radius,
the radial vector to the radial one, and the angular vector to the one with the coordinates
`(q, y i)`. -/
theorem mfderiv_filling (hd : q * x - p * y = 1)
    (hV : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      φ (U 0 (y * t - q * θ, Complex.exp (a + (x * t - p * θ) * Complex.I))))
    (hφ : ∀ z ∈ K.complement, MDifferentiableAt (𝓡 3) (𝓡 3) φ z) (z : ℝ × ℂ) (hz : z.2 ≠ 0) :
    ∃ w : ℝ × ℂ, ‖w.2‖ = ‖z.2‖ ∧ φ (U 0 z) = V 0 w ∧ ∀ b c : ℝ,
      (mfderiv (𝓡 3) (𝓡 3) φ (U 0 z) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U 0) z
        (0, (b + c * Complex.I) * z.2)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) w (q * c, (b + y * c * Complex.I) * w.2) := by
  obtain ⟨τ, w⟩ := z
  dsimp only at hz ⊢
  set a := Real.log ‖w‖
  set θ := Complex.arg w
  have hd1 : (q : ℝ) * x - p * y = 1 := by exact_mod_cast hd
  have hd2 : (q : ℂ) * x - p * y = 1 := by exact_mod_cast hd
  have hw : Complex.exp (a + θ * Complex.I) = w := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz),
      Complex.norm_mul_exp_arg_mul_I]
  have hcurve : ∀ b α : ℝ, φ (U 0 (τ, Complex.exp (b + α * Complex.I))) =
      V 0 (q * α - p * τ, Complex.exp (b + (y * α - x * τ : ℝ) * Complex.I)) := fun b α => by
    rw [hV]
    refine congrArg (fun z => φ (U 0 z)) (Prod.ext ?_ (congrArg Complex.exp ?_))
    · linear_combination -τ * hd1
    · push_cast
      linear_combination -α * Complex.I * hd2
  refine ⟨(q * θ - p * τ, Complex.exp (a + (y * θ - x * τ : ℝ) * Complex.I)), ?_, ?_,
    fun b c => ?_⟩
  · show ‖Complex.exp _‖ = ‖w‖
    rw [Complex.norm_exp]
    simp [a, Real.exp_log (norm_pos_iff.2 hz)]
  · rw [← hcurve, hw]
  set γ : ℝ → ℝ × ℂ := fun s => (τ, Complex.exp ((a + b * s : ℝ) + (θ + c * s : ℝ) * Complex.I))
    with hγdef
  set δ : ℝ → ℝ × ℂ := fun s => (q * (θ + c * s) - p * τ,
    Complex.exp ((a + b * s : ℝ) + (y * (θ + c * s) - x * τ : ℝ) * Complex.I)) with hδdef
  have hlin : ∀ u v : ℝ, HasDerivAt (fun s : ℝ => u + v * s) v 0 := fun u v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add u
  have hγ0 : γ 0 = (τ, w) := Prod.ext rfl (by simp [hγdef, hw])
  have hδ0 : δ 0 = (q * θ - p * τ, Complex.exp (a + (y * θ - x * τ : ℝ) * Complex.I)) := by
    simp [hδdef]
  have hγ : HasDerivAt γ ((0 : ℝ), (b + c * Complex.I) * w) 0 := by
    refine ((hasDerivAt_const 0 τ).prodMk (((hlin a b).ofReal_comp.add
      ((hlin θ c).ofReal_comp.mul_const Complex.I)).cexp)).congr_deriv (Prod.ext rfl ?_)
    simp [hw]
    ring
  have hδ : HasDerivAt δ ((q * c : ℝ), (b + y * c * Complex.I) *
      Complex.exp (a + (y * θ - x * τ : ℝ) * Complex.I)) 0 := by
    refine ((((hlin θ c).const_mul (q : ℝ)).sub_const (p * τ)).prodMk (((hlin a b).ofReal_comp.add
      ((((hlin θ c).const_mul (y : ℝ)).sub_const (x * τ)).ofReal_comp.mul_const
        Complex.I)).cexp)).congr_deriv (Prod.ext rfl ?_)
    simp
    ring
  have hUd := (U.contMDiff_self 0).mdifferentiableAt (x := γ 0) (by simp)
  have hVd := (V.contMDiff_self 0).mdifferentiableAt (x := δ 0) (by simp)
  have hmem : U 0 (γ 0) ∈ K.complement := by
    rw [hγ0]
    exact U.mem_complement 0 τ hz
  have h1 := mfderiv_comp_curve (f := φ ∘ U 0) ((hφ _ hmem).comp _ hUd) hγ
  have h2 := mfderiv_comp_curve (f := V 0) hVd hδ
  have h3 : (φ ∘ U 0) ∘ γ = V 0 ∘ δ := funext fun s => hcurve _ _
  rw [h3] at h1
  have h4 := congrArg (fun D => D ((0, (b + c * Complex.I) * w) : ℝ × ℂ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ × ℂ)) (γ 0) (hφ _ hmem) hUd)
  have key := h4.symm.trans (h1.symm.trans h2)
  rw [hγ0, hδ0] at key
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact key

end Filling

/-- The new solid torus of a surgery along the great circle framed by `m`, directed by the
meridian and with its parallel along the old circle. -/
theorem exists_directedTube_zero [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube m) 0 1 o φ) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (T' : Knot.Tube K),
      (∀ t a θ : ℝ, T' 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
        φ (tube m 0 (-θ, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))) ∧
      range (fun y : greatCircle.complement => φ y) = (K.complement : Set M) := by
  obtain ⟨hM, -, h, r, s, he, hes, ⟨oU, hU, heo⟩, hhs, hho, hcov, hdet, hglue, -, -⟩ := hφ
  have := hM
  set e : greatCircle.complement → M := fun y => φ y
  -- new solid tori with the matrix `(0, 1; -1, 0)`
  obtain ⟨h', hhs', hho', hcov', hglue'⟩ :=
    SurgeryData.exists_add_mul (e := e) (p := 0) (q := 1) (fun i => -s i) hhs hho hcov hglue
  have hdet' : ∀ i, (s i + -s i * (1 : Fin 1 → ℤ) i) * (0 : Fin 1 → ℤ) i -
      (1 : Fin 1 → ℤ) i * (r i + -s i * (0 : Fin 1 → ℤ) i) = 1 := fun i => by
    have := hdet i
    simp at this ⊢
    linarith
  have hr0 : r 0 = -1 := by
    have := hdet 0
    simp at this
    linarith
  obtain ⟨K, T, -, hT, -⟩ := SurgeryData.exists_dual (e := e) (h := h')
    (r := fun i => r i + -s i * (0 : Fin 1 → ℤ) i) (s := fun i => s i + -s i * (1 : Fin 1 → ℤ) i)
    he hes ⟨oU, hU, heo⟩ hhs'
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho' i x)) hcov' hdet' hglue'
  refine ⟨K.reverse, T.rev, fun t a θ => ?_, ?_⟩
  · rw [Knot.Tube.rev_apply, ← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul, ← Complex.ofReal_neg, hT,
      SurgeryData.apply_exp hglue']
    show φ (tube m 0 _) = _
    congr 2
    simp [hr0]
  · rw [SurgeryData.range_eq_complement he.isInducing (fun i => (hhs' i).continuous) hcov'
      hglue' (K := K) fun i t => by rw [← T.core, hT]]
    ext x
    simp only [SetLike.mem_coe, Knot.Link.mem_complement]
    exact ⟨fun h i t => h i (-t), fun h i t => by simpa using h i (-t)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A field which on the image of an open set is the image of a continuous field is continuous
there. -/
theorem continuousAt_of_eq_mfderiv {U : TopologicalSpace.Opens
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} [IsManifold (𝓡 3) ∞ M]
    (he : IsOpenMap fun y : U => φ y) (hφ : ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ y)
    {w : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
    (hw : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨z, w z⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hv : ∀ y ∈ U, (v (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (w y))
    (y : U) : ContinuousAt (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) (φ y) := by
  have hopen : IsOpen (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := U.isOpen
  have htm : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) φ)
      (Bundle.TotalSpace.proj ⁻¹' (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
    refine (ContMDiffOn.continuousOn_tangentMapWithin
      (fun z hz => (hφ z hz).contMDiffWithinAt) (by simp) hopen.uniqueMDiffOn).congr fun z hz => ?_
    exact (tangentMapWithin_eq_tangentMap
      (hopen.uniqueMDiffOn _ hz) ((hφ _ hz).mdifferentiableAt (by simp))).symm
  have hG : ContinuousAt (fun z : U => (⟨φ z, v (φ z)⟩ : TangentBundle (𝓡 3) M)) y :=
    ((htm.comp_continuous (hw.comp (continuous_subtype_val : Continuous (fun z : U =>
      (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) fun z => z.2).continuousAt
      (x := y)).congr (Eventually.of_forall fun z =>
        Bundle.TotalSpace.ext rfl (heq_of_eq (hv z z.2).symm))
  intro S hS
  exact mem_map.2 (mem_of_superset (he.image_mem_nhds (hG hS))
    (fun x ⟨z, hz, hzx⟩ => hzx ▸ hz))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The new core misses the image of the complement. -/
theorem core_notMem_image [T2Space M] {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}
    (hr : range (fun y : greatCircle.complement => φ y) = (K.complement : Set M)) (i : Fin 1)
    (t : ℝ) :
    T' i (t, 0) ∉
      φ '' (greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rintro ⟨y, hy, hyt⟩
  have h1 : φ y ∈ (K.complement : Set M) :=
    hr ▸ (⟨⟨y, hy⟩, rfl⟩ : φ y ∈ range fun y : greatCircle.complement => φ y)
  rw [hyt, T'.core] at h1
  exact (Knot.Link.mem_complement K _).1 h1 i t rfl

/-- A multiple of the rotation of the second coordinate, carried to the result of a surgery along
the great circle, goes on over the new solid torus as a field without zeros with constant
coordinates. -/
theorem exists_field_filling [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {p q x y : ℤ}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube m) (fun _ => p) (fun _ => q) o φ)
    {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C} (hd : q * x - p * y = 1) (hq : q ≠ 0)
    (hV : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      φ (tube m 0 (y * t - q * θ, Complex.exp (a + (x * t - p * θ) * Complex.I))))
    (hr : range (fun y : greatCircle.complement => φ y) = (C.complement : Set M)) {c : ℝ}
    (hc : c ≠ 0) :
    ∃ (v : ∀ x : M, TangentSpace (𝓡 3) x)
      (_ : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      (∀ y ∈ greatCircle.complement,
        v (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (torusField (fun _ => 0) (fun _ => 0) (fun _ => c) y)) ∧
      ∀ i (z : ℝ × ℂ), ‖z.2‖ < 2 → v (V i z) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V i) z
          (q * c, ((y * c : ℝ) : ℂ) * Complex.I * z.2) := by
  obtain ⟨hM, -, h, r, s, he, hes, ⟨oU, hU, heo⟩, -⟩ := id hφ
  have := hM
  set e : greatCircle.complement → M := fun y => φ y
  have hcontAt : ∀ y ∈ greatCircle.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ y := fun y hy =>
    Manifold.contMDiffAt_of_eq_on_opens hes (fun _ => rfl) ⟨y, hy⟩
  have hφd : ∀ y ∈ greatCircle.complement, MDifferentiableAt (𝓡 3) (𝓡 3) φ y := fun y hy =>
    (hcontAt y hy).mdifferentiableAt (by simp)
  have hcore : ∀ i t, V i (t, 0) ∉
      φ '' (greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    core_notMem_image hr
  -- the rotation, carried to the manifold
  set w₀ := torusField (fun _ => (0 : ℝ)) (fun _ => 0) (fun _ => c)
  have hw₀ : ∀ y ∈ greatCircle.complement, w₀ y ≠ 0 := fun y hy hz => by
    refine torusCoeff_ne_zero y (Or.inr (Or.inr hc)) (fun hq => ?_)
      (fun _ => hc) ((Manifold.quatFrame y).map_eq_zero_iff.1 hz)
    exfalso
    refine (UnknotSurgery.mem_complement_greatCircle y).1 hy (Complex.ext ?_ ?_)
    all_goals
      simp [wCoord, sndSq] at hq ⊢
      nlinarith
  set F : Fin 1 → ℝ → ℝ × ℂ := fun _ _ => (q * c, ((y * c : ℝ) : ℂ) * Complex.I) with hF
  classical
  let push : ∀ x : M, TangentSpace (𝓡 3) x := fun x =>
    if hx : x ∈ range e then
      (mfderiv (𝓡 3) (𝓡 3) φ hx.choose (w₀ hx.choose) : EuclideanSpace ℝ (Fin 3))
    else 0
  have hpush : ∀ y ∈ greatCircle.complement,
      (push (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (w₀ y) := fun y hy => by
    have hx : φ y ∈ range e := ⟨⟨y, hy⟩, rfl⟩
    refine (dif_pos hx).trans ?_
    have h1 : hx.choose = ⟨y, hy⟩ := he.injective hx.choose_spec
    generalize hx.choose = c at h1 ⊢
    subst h1
    rfl
  set v := V.profileField 2 F push with hv
  have hvT : ∀ i (z : ℝ × ℂ), ‖z.2‖ < 2 → v (V i z) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V i) z
        (q * c, ((y * c : ℝ) : ℂ) * Complex.I * z.2) := fun i z hz => by
    rw [hv, V.profileField_apply i z hz]
    rfl
  have hvφ : ∀ y ∈ greatCircle.complement,
      (v (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (w₀ y) := fun z hz => by
    by_cases hx : ∃ i, ∃ w : ℝ × ℂ, ‖w.2‖ < 2 ∧ V i w = φ z
    · obtain ⟨i, w, hw, hwz⟩ := hx
      obtain rfl := Subsingleton.elim i 0
      have hw0 : w.2 ≠ 0 := fun h0 => hcore 0 w.1 ⟨z, hz, by
        rw [← hwz, show w = (w.1, 0) from Prod.ext rfl h0]⟩
      obtain ⟨z', hz', hzw⟩ := exists_apply_filling hV w hw0
      have hz0 : z'.2 ≠ 0 := norm_pos_iff.1 (hz'.symm ▸ norm_pos_iff.2 hw0)
      obtain rfl : tube m 0 z' = z :=
        hφ.injOn ((tube m).mem_complement 0 z'.1 hz0) hz (hzw.trans hwz)
      obtain ⟨w', hw', hzw', hval⟩ := mfderiv_filling hd hV hφd z' hz0
      rw [hzw', hvT 0 w' (by rw [hw', hz']; exact hw)]
      have h1 := hval 0 c
      have h2 : w₀ (tube m 0 z') = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube m 0) z'
          (0, ((0 : ℝ) + c * Complex.I) * z'.2) := by
        refine (torusField_tube ..).trans ?_
        congr 1
        simp
        rfl
      rw [h2]
      refine Eq.trans ?_ h1.symm
      congr 1
      simp
      rfl
    · simp only [not_exists, not_and] at hx
      rw [hv, V.profileField_of_forall_ne hx, hpush z hz]
  have hnot : ∀ x, (∀ i (q : ℝ × ℂ), ‖q.2‖ < 2 → V i q ≠ x) → x ∈ range e := fun x hx => by
    rw [hr, SetLike.mem_coe, Knot.Link.mem_complement]
    intro i t ht
    refine hx i (t, 0) (by simp) ?_
    rw [V.core, ht]
  have hbij : ∀ y : greatCircle.complement, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ y) := by
    intro y
    have h1 := SurgeryData.bijective_mfderiv_of_preservesAt (heo y)
    have hc := mfderiv_comp y (hφd _ y.2)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero :
        MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → _) y)
    rw [Manifold.mfderiv_opens_subtype_val] at hc
    rw [show e = φ ∘ Subtype.val from rfl, hc] at h1
    exact h1
  have hqc : (q : ℝ) * c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hq) hc
  have hvne : ∀ x, v x ≠ 0 := fun x => by
    by_cases hx : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ V i q = x
    · obtain ⟨i, z, hz, rfl⟩ := hx
      exact V.profileField_apply_ne_zero i z hz (Or.inl hqc)
    · simp only [not_exists, not_and] at hx
      obtain ⟨⟨y, hy⟩, rfl⟩ := hnot x hx
      intro h0
      exact hw₀ y hy ((hbij ⟨y, hy⟩).1
        ((hvφ y hy).symm.trans (h0.trans (map_zero _).symm)))
  have hvc : Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ V i q = x
    · obtain ⟨i, q, hq, rfl⟩ := hx
      exact (V.continuousAt_profileField (Z := Unit) (F := fun _ => F) (v := push)
        (fun _ => continuous_const) () i q hq).comp
        ((continuous_const.prodMk continuous_id).continuousAt (x := V i q))
    · simp only [not_exists, not_and] at hx
      obtain ⟨y, rfl⟩ := hnot x hx
      exact continuousAt_of_eq_mfderiv he.isOpenMap hcontAt
        (Manifold.continuous_quatFrame.comp (continuous_id.prodMk
          ((continuous_torusCoeff continuous_const continuous_const continuous_const).comp
            continuous_subtype_val))) hvφ y
  have hvr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v := by
    refine ⟨hvc, hvne, fun x hx => ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  exact ⟨v, hvr, hvφ, hvT⟩

/-- **The fields of the gluing.**  On the result of a surgery along the great circle the image of
the field of the exterior for the charge `k = ±1` and the distinguished field of the new solid torus
are glued to a field without zeros.  When `k` times the rotation of the second coordinate runs
against the new core, it is carried to a field of the same class. -/
theorem exists_isGluedField_filling [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {p q x y : ℤ}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube m) (fun _ => p) (fun _ => q) o φ)
    {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C} (hd : q * x - p * y = 1) (hq : q ≠ 0)
    (hV : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      φ (tube m 0 (y * t - q * θ, Complex.exp (a + (x * t - p * θ) * Complex.I))))
    (hr : range (fun y : greatCircle.complement => φ y) = (C.complement : Set M)) {k : ℤ}
    (hk : k ≠ 0) :
    ∃ (v : ∀ x : M, TangentSpace (𝓡 3) x) (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
      (u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x)
      (hG : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) G),
      (∀ y ∈ greatCircle.complement, v (φ y) =
        mfderiv (𝓡 3) (𝓡 3) φ y (torusField (fun _ => 0) (fun _ => 0) (fun _ => (k : ℝ)) y)) ∧
      (∀ y ∈ (tube m).exterior, u₀ (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y
        (torusField (fun _ => 0) zeroRadial (fun q => -(k : ℝ) * zeroAngular q) y)) ∧
      (∀ j, IsDistinguishedField V j u₁) ∧ IsGluedField V u₀ u₁ G ∧
      (q * k < 0 → SmoothEulerStructure.mk G hG = SmoothEulerStructure.mk v hv) := by
  have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  obtain ⟨v, hvr, hvφ, hvT⟩ := exists_field_filling hφ hd hq hV hr hk0
  have hφd : ∀ y ∈ greatCircle.complement, MDifferentiableAt (𝓡 3) (𝓡 3) φ y := by
    obtain ⟨-, -, h, r, s, -, hes, -⟩ := hφ
    exact fun y hy => (Manifold.contMDiffAt_of_eq_on_opens hes (fun _ => rfl)
      ⟨y, hy⟩).mdifferentiableAt (by simp)
  have hvT' : ∀ i (z : ℝ × ℂ), ‖z.2‖ < 2 → v (V i z) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V i) z
        (-(-(q * k) : ℝ), ((y * k : ℝ) : ℂ) * Complex.I * z.2) := by
    simpa only [neg_neg] using hvT
  obtain ⟨u₁, G, hG, hdist, hglued, hGv⟩ :=
    V.exists_isGluedField_of_ne (A := fun _ => (-(q * k) : ℝ)) (B := fun _ => (y * k : ℝ)) hvr
      (fun _ => neg_ne_zero.2 (mul_ne_zero (Int.cast_ne_zero.2 hq) hk0)) hvT'
  refine ⟨v, hvr, _, u₁, G, hG, hvφ, fun z hz => ?_, hdist, hglued, fun h => hGv fun _ => ?_⟩
  · refine Knot.Tube.outerField_eq_mfderiv_of_radial (T := tube m) (T' := V) hφ.injOn
      (fun i p hp => ?_) (fun i w hw => ?_) (core_notMem_image hr) hvT' (fun y hy hfar => ?_)
      (fun i p hp1 hp2 => ?_) hz
    · obtain rfl := Subsingleton.elim i 0
      obtain ⟨w, hw, hpw, hval⟩ := mfderiv_filling hd hV hφd p hp
      refine ⟨w, hw, hpw, fun b => ?_⟩
      have h := hval b 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero] at h
      exact h
    · obtain rfl := Subsingleton.elim i 0
      exact exists_apply_filling hV w hw
    · have hyc := (tube m).exterior_subset_coe_complement hy
      have hge : 2 ≤ innerRadius (sndSq y) := by
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨p, hp, hn⟩ := exists_tube_eq_innerRadius m y hlt
        exact hfar 0 p (hn ▸ hlt) hp
      refine (congrArg (mfderiv (𝓡 3) (𝓡 3) φ y) ?_).trans (hvφ y hyc).symm
      have ht : turnCut (innerRadius (sndSq y)) = 1 := turnCut_of_ge (by linarith)
      exact torusField_congr rfl (by simp [zeroRadial, ht]) (by simp [zeroAngular, ht])
    · obtain rfl := Subsingleton.elim i 0
      have hmem := (tube m).mem_complement 0 p.1
        (norm_pos_iff.1 (lt_of_lt_of_le one_pos hp1) : p.2 ≠ 0)
      have hrad : innerRadius (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) = ‖p.2‖ :=
        innerRadius_sq (norm_nonneg _) hp2.le
      rw [hvφ (tube m 0 p) hmem]
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) φ (tube m 0 p)
      let P : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube m 0) p
      let Z : EuclideanSpace ℝ (Fin 3) :=
        torusField (fun _ => 0) zeroRadial (fun q => -(k : ℝ) * zeroAngular q) (tube m 0 p)
      let W : EuclideanSpace ℝ (Fin 3) :=
        torusField (fun _ => 0) (fun _ => 0) (fun _ => (k : ℝ)) (tube m 0 p)
      show D Z = turnCut ‖p.2‖ • D W +
        (1 - turnCut ‖p.2‖) • D (P (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2))
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      dsimp only [Z, W]
      rw [torusField_tube, torusField_tube]
      show P _ = turnCut ‖p.2‖ • P _ + (1 - turnCut ‖p.2‖) • P _
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      refine Prod.ext (by simp) ?_
      simp [zeroRadial, zeroAngular, outerRadial, hrad, max_eq_left hp1, Complex.real_smul]
      ring
  · have h' : (q : ℝ) * k < 0 := by exact_mod_cast h
    linarith

/-- The charges `1` and `-1` on the unknot with framing `m` present structures; for `-1` it is the
class of the field to which minus the rotation of the second coordinate is carried. -/
theorem exists_isChargeStructure_zero {o : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube m) 0 1 o φ) {k : ℤ}
    (hk : k = 1 ∨ k = -1) :
    ∃ (v : ∀ x : M, TangentSpace (𝓡 3) x) (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
      (σ : SmoothEulerStructure (𝓡 3) M),
      (∀ y ∈ greatCircle.complement, v (φ y) =
        mfderiv (𝓡 3) (𝓡 3) φ y (torusField (fun _ => 0) (fun _ => 0) (fun _ => (k : ℝ)) y)) ∧
      IsChargeStructure o (tube m) φ (fun _ => k) σ ∧
      (k < 0 → σ = SmoothEulerStructure.mk v hv) := by
  have := hφ.1
  obtain ⟨C, V, hV, hr⟩ := exists_directedTube_zero hφ
  obtain ⟨v, hv, u₀, u₁, G, hG, hvφ, hu₀, hdist, hglued, hGv⟩ :=
    exists_isGluedField_filling (p := 0) (q := 1) (x := 1) (y := 0) hφ (by norm_num) one_ne_zero
      (by simpa using hV) hr (k := k) (by rcases hk with rfl | rfl <;> norm_num)
  refine ⟨v, hv, _, hvφ, ⟨hφ, fun j => ?_, _, _, V, u₀, u₁, G, hG,
    isChargeField_zeroExterior_sign k hk, ⟨fun _ => 0, fun j t a θ => ?_⟩, hu₀, hdist, hglued, rfl⟩,
    fun h => hGv (by rwa [one_mul])⟩
  · obtain rfl := Subsingleton.elim j 0
    rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      Knot.Link.sphereLinkingNumber_self, sub_zero]
    rcases hk with rfl | rfl <;> norm_num
  · obtain rfl := Subsingleton.elim j 0
    simpa using hV t a θ

/-- **The charge `-1` on the unknot with framing `m`.**  For every surgery along the great circle
framed by `m` there is a field without zeros which is, off the new core, the image of minus the
rotation of the second coordinate, and the charge `-1` presents its class. -/
theorem exists_isChargeStructure_zero_neg_one {o : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube m) 0 1 o φ) :
    ∃ (v : ∀ x : M, TangentSpace (𝓡 3) x)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      (∀ y ∈ greatCircle.complement,
        v (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (torusField (fun _ => 0) (fun _ => 0) (fun _ => -1) y)) ∧
      IsChargeStructure o (tube m) φ (fun _ => -1) (SmoothEulerStructure.mk v hv) := by
  obtain ⟨v, hv, σ, hvφ, hσ, he⟩ := exists_isChargeStructure_zero hφ (k := -1) (Or.inr rfl)
  exact ⟨v, hv, by simpa using hvφ, he (by norm_num) ▸ hσ⟩

/-- **The charge `1` on the unknot with framing `m`.**  For every surgery along the great circle
framed by `m` the charge `1` presents a structure. -/
theorem exists_isChargeStructure_zero_one {o : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube m) 0 1 o φ) :
    ∃ σ : SmoothEulerStructure (𝓡 3) M, IsChargeStructure o (tube m) φ (fun _ => 1) σ :=
  let ⟨_, _, σ, _, hσ, _⟩ := exists_isChargeStructure_zero hφ (k := 1) (Or.inl rfl)
  ⟨σ, hσ⟩

end Manifold3.UnknotCharge
