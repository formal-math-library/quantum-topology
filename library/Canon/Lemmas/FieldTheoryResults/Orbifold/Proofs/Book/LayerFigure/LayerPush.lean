/-
The change of height that lifts the layers of a cylinder above a surface of separation.
-/
import Canon.Lemmas.Manifold.IccCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.VertexWeight

/-!
# The push of the layers

The odds of a height in the unit interval may be scaled by a positive smooth function of the foot.
This is a diffeomorphism of the cylinder over the surface that keeps feet and both ends.  With the
inverse odds of a function `θ` of the foot as scale, what is above `θ` goes above one half and what
is below goes below one half.

## Main definitions

* `FieldTheoryResults.Orbifold.oddsScale`: a height with its odds scaled.

## Main results

* `FieldTheoryResults.Orbifold.exists_oddsMove`: the diffeomorphism of the cylinder.
* `FieldTheoryResults.Orbifold.exists_separatingMove`: the one of a separation.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **A height with its odds scaled.** -/
def oddsScale (r h : ℝ) : ℝ :=
  h * r / (1 - h + h * r)

variable {r r' h h' : ℝ}

/-- The denominator is positive on the unit interval. -/
theorem oddsDenom_pos (hr : 0 < r) (hh : h ∈ Icc (0 : ℝ) 1) : 0 < 1 - h + h * r := by
  rcases eq_or_lt_of_le hh.1 with rfl | hpos
  · simp
  · linarith [mul_pos hpos hr, hh.2]

/-- A scaled height is a height. -/
theorem oddsScale_mem (hr : 0 < r) (hh : h ∈ Icc (0 : ℝ) 1) : oddsScale r h ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg hh.1 hr.le) (oddsDenom_pos hr hh).le,
    (div_le_one (oddsDenom_pos hr hh)).2 (by linarith [hh.2])⟩

/-- The scaling of odds by one is none. -/
theorem oddsScale_one (h : ℝ) : oddsScale 1 h = h := by
  simp [oddsScale]

/-- The lower end is fixed. -/
theorem oddsScale_zero_right (r : ℝ) : oddsScale r 0 = 0 := by
  simp [oddsScale]

/-- The upper end is fixed. -/
theorem oddsScale_one_right (hr : r ≠ 0) : oddsScale r 1 = 1 := by
  simp [oddsScale, hr]

/-- Two scalings compose to one. -/
theorem oddsScale_oddsScale (hr : 0 < r) (hh : h ∈ Icc (0 : ℝ) 1) :
    oddsScale r' (oddsScale r h) = oddsScale (r' * r) h := by
  have hd := (oddsDenom_pos hr hh).ne'
  have e₁ : 1 - oddsScale r h + oddsScale r h * r' =
      (1 - h + h * (r' * r)) / (1 - h + h * r) := by
    rw [oddsScale, eq_div_iff hd, add_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hd]
    ring
  conv_lhs => rw [oddsScale, e₁, oddsScale, div_mul_eq_mul_div, div_div_div_cancel_right₀ hd]
  rw [oddsScale]
  ring

/-- Where a scaled height is compared with one half. -/
theorem oddsScale_lt_half_iff (hr : 0 < r) (hh : h ∈ Icc (0 : ℝ) 1) :
    (oddsScale r h < 1 / 2 ↔ h * r < 1 - h) ∧ (1 / 2 < oddsScale r h ↔ 1 - h < h * r) := by
  rw [oddsScale, div_lt_iff₀ (oddsDenom_pos hr hh), lt_div_iff₀ (oddsDenom_pos hr hh)]
  constructor <;> constructor <;> intro <;> linarith

/-- Scaled heights keep their order. -/
theorem oddsScale_strictMonoOn (hr : 0 < r) : StrictMonoOn (oddsScale r) (Icc 0 1) :=
  fun a ha b hb hab => by
    rw [oddsScale, oddsScale, div_lt_div_iff₀ (oddsDenom_pos hr ha) (oddsDenom_pos hr hb)]
    nlinarith [mul_pos hr (sub_pos.2 hab)]

/-- The scaling is smooth at the heights of the interval. -/
theorem contDiffAt_oddsScale (hr : 0 < r) (hh : h ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (uncurry oddsScale) (r, h) :=
  (contDiffAt_snd.mul contDiffAt_fst).div
    ((contDiffAt_const.sub contDiffAt_snd).add (contDiffAt_snd.mul contDiffAt_fst))
    (oddsDenom_pos hr hh).ne'

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The scaled height as a point of the interval. -/
private def oddsPoint (r : S.carrier → ℝ) (z : I × S.carrier) : I × S.carrier :=
  (projIcc 0 1 zero_le_one (oddsScale (r z.2) z.1), z.2)

/-- The scaled height is smooth on the cylinder. -/
private theorem contMDiff_oddsPoint {r : S.carrier → ℝ} (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ r)
    (hpos : ∀ p, 0 < r p) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (oddsPoint r) := by
  refine ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff (fun z => ?_)
    fun (z : I × S.carrier) => oddsScale_mem (hpos z.2) z.1.2).prodMk contMDiff_snd
  exact (contDiffAt_oddsScale (hpos z.2) z.1.2).contMDiffAt.comp z
    (((hr.comp contMDiff_snd).prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_fst)) z)

/-- Scalings by reciprocal functions undo each other. -/
private theorem oddsPoint_oddsPoint {r r' : S.carrier → ℝ} (hpos : ∀ p, 0 < r p)
    (h : ∀ p, r' p * r p = 1) (z : I × S.carrier) : oddsPoint r' (oddsPoint r z) = z := by
  refine Prod.ext ?_ rfl
  simp only [oddsPoint, projIcc_of_mem zero_le_one (oddsScale_mem (hpos z.2) z.1.2),
    oddsScale_oddsScale (hpos z.2) z.1.2, h, oddsScale_one]
  exact projIcc_val zero_le_one z.1

/-- **A scaling of the odds of the height by a function of the foot** is a diffeomorphism of the
cylinder that keeps feet and fixes both ends. -/
theorem exists_oddsMove {r : S.carrier → ℝ} (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ r)
    (hpos : ∀ p, 0 < r p) :
    ∃ Φ : (BordismB.cylinder S).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (BordismB.cylinder S).carrier,
      (∀ (h : I) p, Φ (cylinderLevel S (h, p)) =
        cylinderLevel S (⟨oddsScale (r p) h, oddsScale_mem (hpos p) h.2⟩, p)) ∧
      ∀ z ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier, Φ z = z := by
  have hinv : ∀ p, 0 < (r p)⁻¹ := fun p => inv_pos.2 (hpos p)
  have hr' : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun p => (r p)⁻¹ :=
    hr.inv₀ fun p => (hpos p).ne'
  let Ψ : (I × S.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯ (I × S.carrier) :=
    ⟨⟨oddsPoint r, oddsPoint fun p => (r p)⁻¹,
      oddsPoint_oddsPoint hpos fun p => inv_mul_cancel₀ (hpos p).ne',
      oddsPoint_oddsPoint hinv fun p => mul_inv_cancel₀ (hpos p).ne'⟩,
      contMDiff_oddsPoint hr hpos, contMDiff_oddsPoint hr' hinv⟩
  set e := BordismB.cylinderDiffeomorph S
  refine ⟨(e.trans Ψ).trans e.symm, fun h p => ?_, fun z hz => ?_⟩
  · show e.symm (oddsPoint r (e (cylinderLevel S (h, p)))) = _
    rw [SurfacePattern.cylinderDiffeomorph_level]
    show cylinderLevel S (oddsPoint r (h, p)) = _
    rw [oddsPoint, projIcc_of_mem zero_le_one (oddsScale_mem (hpos p) h.2)]
  · obtain ⟨⟨h, p⟩, rfl⟩ := bijective_cylinderLevel.surjective z
    show e.symm (oddsPoint r (e (cylinderLevel S (h, p)))) = _
    rw [SurfacePattern.cylinderDiffeomorph_level]
    show cylinderLevel S (oddsPoint r (h, p)) = _
    refine congrArg (cylinderLevel S) (Prod.ext ?_ rfl)
    show projIcc 0 1 zero_le_one (oddsScale (r p) h) = h
    rcases (cylinderLevel_mem_boundary_iff h p).1 hz with e' | e'
    all_goals refine Eq.trans (congrArg (projIcc 0 1 zero_le_one) ?_) (projIcc_val zero_le_one h)
    · rw [e', oddsScale_zero_right]
    · rw [e', oddsScale_one_right (hpos p).ne']

/-- **The move of a separation**: the heights over a threshold go over one half and those under it
go under. -/
theorem exists_separatingMove {θ : S.carrier → ℝ} (hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ)
    (hmem : ∀ p, θ p ∈ Ioo (0 : ℝ) 1) :
    ∃ Φ : (BordismB.cylinder S).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (BordismB.cylinder S).carrier,
      (∀ z ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier, Φ z = z) ∧
      ∀ z, (BordismB.cylinderDiffeomorph S (Φ z)).2 = (BordismB.cylinderDiffeomorph S z).2 ∧
        ((BordismB.cylinderDiffeomorph S (Φ z)).1 : ℝ) =
          oddsScale ((1 - θ (BordismB.cylinderDiffeomorph S z).2) /
            θ (BordismB.cylinderDiffeomorph S z).2) (BordismB.cylinderDiffeomorph S z).1 ∧
        (((BordismB.cylinderDiffeomorph S (Φ z)).1 : ℝ) < 1 / 2 ↔
          ((BordismB.cylinderDiffeomorph S z).1 : ℝ) < θ (BordismB.cylinderDiffeomorph S z).2) ∧
        (1 / 2 < ((BordismB.cylinderDiffeomorph S (Φ z)).1 : ℝ) ↔
          θ (BordismB.cylinderDiffeomorph S z).2 < ((BordismB.cylinderDiffeomorph S z).1 : ℝ)) := by
  have hpos : ∀ p, 0 < (1 - θ p) / θ p := fun p => div_pos (sub_pos.2 (hmem p).2) (hmem p).1
  obtain ⟨Φ, hΦ, hfix⟩ := exists_oddsMove
    (r := fun p => (1 - θ p) / θ p) ((contMDiff_const.sub hθ).div₀ hθ fun p => (hmem p).1.ne') hpos
  refine ⟨Φ, hfix, fun z => ?_⟩
  obtain ⟨⟨h, p⟩, rfl⟩ := bijective_cylinderLevel.surjective z
  simp only [hΦ, SurfacePattern.cylinderDiffeomorph_level]
  obtain ⟨hlt, hgt⟩ := oddsScale_lt_half_iff (hpos p) h.2
  refine ⟨trivial, trivial, hlt.trans ?_, hgt.trans ?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ (hmem p).1]
    constructor <;> intro <;> linarith
  · rw [← mul_div_assoc, lt_div_iff₀ (hmem p).1]
    constructor <;> intro <;> linarith

end FieldTheoryResults.Orbifold

end
