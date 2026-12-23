/-
The monodromy of an end round the core of a solid torus.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.Basic
import Canon.Lemmas.CassonGordon.Gadget.End.Tube
import Canon.Lemmas.Knot.PretzelCover.Loops

/-!
# The monodromy round a centre

When a leg of an end covers a solid torus of a pretzel cover by the coordinates of its invariants,
the loop of radius one half round the centre of the disc lifts inside the leg, and the monodromy
along it is the value of the character of the leg at `c` times the second sign.

## Main results

* `CassonGordon.tubeChart_half_eq_centreLoop`.
* `CassonGordon.EndMaps.monodromy_centreLoop`.
-/

open Set Function Topology Manifold
open Knot.CassonGordon.SquareSurface Knot.PretzelCover
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ}
include hσ hσ1

/-- The loop round a centre as a circle in the solid torus. -/
theorem tubeChart_half_eq_centreLoop (i : Fin 3) (u : Circle) (x : tubeSet)
    (hx : x.1 = ((1 / 2 : ℂ), u)) : tubeChart σ p i x = centreLoop hσ hσ1 p i u := by
  have h0 : x.1.1 ≠ 0 := by simp [hx]
  refine Subtype.ext ?_
  rw [coe_centreLoop]
  show tubeEmb σ p i x.1 = _
  rw [← outerEmb_gluePoint hσ hσ1 x.2 h0]
  refine congrArg (outerEmb σ p) (Prod.ext (Subtype.ext ?_) (Circle.ext ?_))
  · show disc σ i (Knot.PretzelCover.glueCoord (p i) x.1.1 x.1.2) = disc σ i ((u : ℂ) / 2)
    congr 1
    simp [Knot.PretzelCover.glueCoord, hx]
    ring
  · show x.1.1 / (‖x.1.1‖ : ℂ) = 1
    simp [hx]

namespace EndMaps

variable {G : Type} [CommGroup G] [Finite G] {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]
  {K : Centre L C} (D : EndMaps K (space σ p)) [Nonempty (space σ p)]
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction G W] [ContinuousConstSMul G W] [Nonempty W]
  (Γ : Gadget K W) [CompactSpace (D.Section Γ)]

/-- **The monodromy along the loop round a centre.** -/
theorem monodromy_centreLoop (i : Fin 3) {c : ℤ} {εa εb : ℤˣ} {R : ℝ} (hR : 0 ≤ R)
    (hc : ((c * (L i).weight : ℤ) : ZMod (L i).order) = 1)
    (hset : D.legSet i = Leg.endSet R)
    (hproj : ∀ v ∈ Leg.endSet R, D.legProj i v = (L i).tubeProj σ p i c εa εb v)
    (hheight : ∀ v ∈ Leg.endSet R, D.legHeight i v = Leg.endHeight R v)
    (lift : C(unitInterval, D.Section Γ))
    (hlift : ∀ r : unitInterval,
      D.sectionProj Γ (lift r) = centreLoop hσ hσ1 p i (Circle.exp (2 * Real.pi * r))) :
    lift 1 =
      (L i).char (Multiplicative.ofAdd ((c * (εb : ℤ) : ℤ) : ZMod (L i).order)) • lift 0 := by
  set N := (L i).order
  set h : Multiplicative (ZMod N) := Multiplicative.ofAdd ((c * (εb : ℤ) : ℤ) : ZMod N) with hh
  let u₂ : ℝ → Circle := fun r => Circle.exp (2 * Real.pi * ((εb : ℤ) : ℝ) * r / N)
  let ρ : ℝ := (√3)⁻¹
  let v : ℝ → EuclideanSpace ℝ (Fin 4) := fun r =>
    pairEquiv ((ρ : ℂ) * ((u₂ r ^ c : Circle) : ℂ), ((R + 1 : ℝ) : ℂ) * (u₂ r : ℂ))
  have hR1 : (0 : ℝ) < R + 1 := by linarith
  have hsnd : ∀ r, Leg.snd (v r) = ((R + 1 : ℝ) : ℂ) * (u₂ r : ℂ) := fun r => Leg.snd_pairEquiv _
  have hfst : ∀ r, Leg.fst (v r) = (ρ : ℂ) * ((u₂ r ^ c : Circle) : ℂ) := fun r =>
    Leg.fst_pairEquiv _
  have hmem : ∀ r, v r ∈ Leg.endSet R := fun r => by
    show R < _
    rw [hsnd, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hR1.le]
    linarith
  have hax : ∀ r, axisUnit (Leg.snd (v r)) = u₂ r := fun r => by
    rw [hsnd, axisUnit_real_mul hR1]
    refine Circle.ext ?_
    rw [coe_axisUnit (Circle.coe_ne_zero _), Circle.norm_coe, Complex.ofReal_one, div_one]
  have hpts : ∀ r, v r ∈ (L i).points := fun r => D.legSet_subset i (hset ▸ hmem r)
  have hcont : Continuous v := by
    refine pairEquiv.continuous.comp ((continuous_const.mul (continuous_subtype_val.comp
      (Continuous.zpow (Circle.exp.continuous.comp (by fun_prop)) c))).prodMk
        (continuous_const.mul
          (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))))
  let P : C(unitInterval, W) := ⟨fun r => Γ.leg i (inducedClass (L i).char 1 ⟨v r, hpts r⟩),
    (Γ.isLocalDiffeomorph_leg i 1).isLocalHomeomorph.continuous.comp
      ((hcont.comp continuous_subtype_val).subtype_mk _)⟩
  refine D.sectionProj_monodromy Γ (t₀ := 0) (P := P)
    (γ := ⟨fun r => centreLoop hσ hσ1 p i (Circle.exp (2 * Real.pi * r)),
      (centreLoop hσ hσ1 p i).continuous.comp (Circle.exp.continuous.comp (by fun_prop))⟩)
    (fun r => ?_) ?_ lift hlift
  · refine ⟨(D.legValue Γ i 1 (hset ▸ hmem r)).2.2, Or.inr ⟨i, 1, ⟨v r, hpts r⟩, hset ▸ hmem r, rfl,
      Prod.ext ?_ (Prod.ext ?_ rfl)⟩⟩
    · show D.legHeight i (v r) = 0
      rw [hheight _ (hmem r), Leg.endHeight, hsnd, norm_mul, Complex.norm_real, Circle.norm_coe,
        mul_one, Real.norm_of_nonneg hR1.le, add_sub_cancel_left, Real.log_one]
    · show D.legProj i (v r) = centreLoop hσ hσ1 p i (Circle.exp (2 * Real.pi * r))
      rw [hproj _ (hmem r)]
      refine tubeChart_half_eq_centreLoop hσ hσ1 i _ _ (Prod.ext ?_ ?_)
      · show (((√(1 + ‖Leg.fst (v r)‖ ^ 2))⁻¹ : ℝ) : ℂ) *
          signedConj εa (Leg.meridian c (v r)) = 1 / 2
        have hm : Leg.meridian c (v r) = (ρ : ℂ) * ((1 : Circle) : ℂ) := by
          rw [Leg.meridian, hax, hfst, mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel,
            zpow_zero]
        rw [hm, signedConj_real_mul, one_zpow, Circle.coe_one, mul_one, hfst, norm_mul,
          Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity),
          ← Complex.ofReal_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
        congr 1
        rw [show ρ ^ 2 = 1 / 3 by simp [ρ, inv_pow], show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num,
          Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3), show √(4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
        simp only [ρ]
        field_simp
      · show (axisUnit (Leg.snd (v r)) ^ N) ^ (εb : ℤ) = Circle.exp (2 * Real.pi * r)
        rw [hax, ← Circle.exp_nsmul, ← Circle.exp_zsmul]
        congr 1
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
        have hε : ((εb : ℤ) : ℝ) * ((εb : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or εb with rfl | rfl <;> simp
        simp only [nsmul_eq_mul, zsmul_eq_mul]
        field_simp
        linear_combination (r : ℝ) * hε
  · show Γ.leg i (inducedClass (L i).char 1 ⟨v (1 : unitInterval), hpts _⟩) =
      (L i).char h • Γ.leg i (inducedClass (L i).char 1 ⟨v (0 : unitInterval), hpts _⟩)
    rw [← Γ.leg_smul, smul_inducedClass, mul_one]
    refine congrArg (Γ.leg i) (inducedClass_eq_iff.2 ⟨h, mul_inv_cancel _, Subtype.ext ?_⟩)
    show (L i).rot h (v (0 : unitInterval)) = v (1 : unitInterval)
    have hu0 : u₂ ((0 : unitInterval) : ℝ) = 1 := by simp [u₂]
    have hu1 : u₂ ((1 : unitInterval) : ℝ) = ZMod.toCircle ((εb : ℤ) : ZMod N) := by
      refine Circle.ext ?_
      rw [Circle.coe_exp, ZMod.toCircle_intCast]
      congr 1
      simp
      ring
    have hch : ZMod.toCircle h.toAdd = u₂ ((1 : unitInterval) : ℝ) ^ c := by
      rw [hu1, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul]
      simp [hh]
    have hcb : u₂ ((1 : unitInterval) : ℝ) ^ (c * (L i).weight) = u₂ ((1 : unitInterval) : ℝ) := by
      rw [hu1]
      exact (L i).toCircle_zpow_mul hc _
    simp only [v]
    rw [Leg.rot_pairEquiv, hu0, one_zpow, Circle.coe_one, mul_one, mul_one, hch]
    congr 1
    refine Prod.ext (mul_comm _ _) ?_
    show ((u₂ ((1 : unitInterval) : ℝ) ^ c : Circle) : ℂ) ^ (L i).weight * ((R + 1 : ℝ) : ℂ) = _
    rw [← Circle.coe_zpow, ← zpow_mul, hcb, mul_comm]

end EndMaps

end CassonGordon

end
