/-
The coordinates of the ball centre with three arms.
-/
import Canon.Lemmas.CassonGordon.Gadget.BallCentre.Centre
import Canon.Lemmas.CassonGordon.Gadget.BallCentre.Size
import Canon.Lemmas.CassonGordon.StarFilling.BallCoords

/-!
# The ball centre as a centre with ball coordinates

Position and angle of the ball centre with the regions of its arms are ball coordinates: at `l = 1`
a circle round the second entry beyond the level of the cutoff is the circle of half the radius
round the centre of a disc, and the distance beyond the level is the length of the second entry.

## Main definitions

* `CassonGordon.BallCentre.ballCoords`.
-/

open Set Function Topology
open Knot.PretzelCover (disc sphereTwo disc_mem_sphereTwo)

noncomputable section

namespace CassonGordon

namespace BallCentre

variable {n : ℕ} [NeZero n] {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
  (L : Fin 3 → Leg (rootsOfUnity n ℂ)) (m : Fin 3 → ℕ) (hord : ∀ i, m i * n = (L i).order)
  (hchar : ∀ i h, (((L i).char h : ℂˣ) : ℂ) = (ZMod.toCircle h.toAdd : ℂ) ^ m i)

include hσ hσ1

omit [NeZero n] in
/-- A ball is compact up to the bounded parts of the arms. -/
theorem exists_isCompact_cover (hord : ∀ i, m i * n = (L i).order) (R : ℝ) :
    ∃ Kc : Set BallCentre, IsCompact Kc ∧
      {x | ballRadius ((coords x).1 : ℂ × ℝ) ≤ R} ⊆
        Kc ∪ ⋃ i, armMap σ (L i) (m i) i '' (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ 2}) := by
  obtain ⟨V, hV, hray, hsub⟩ := exists_isOpen_centreRay_subset hσ hσ1
  set K₀ : Set (ℂ × ℝ) := {X | ballRadius X ≤ R} \ V
  have hK₀ : IsCompact K₀ := by
    refine ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_Icc (a := -R) (b := R))
      |>.of_isClosed_subset ?_ fun X hX => ?_).diff hV
    · exact isClosed_le continuous_ballRadius continuous_const
    · have h : √(‖X.1‖ ^ 2 + X.2 ^ 2) ≤ R := hX
      obtain ⟨hR0, h⟩ := Real.sqrt_le_iff.1 h
      exact ⟨mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg X.2]) hR0).2,
        abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖X.1‖]) hR0⟩
  have hdom : K₀ ⊆ ballDomain := fun X hX => by_contra fun h => hX.2 (hray X h)
  refine ⟨coords ⁻¹' ((Subtype.val ⁻¹' K₀) ×ˢ univ), coords.isCompact_preimage.2
    ((IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])])).prod isCompact_univ),
    fun x hx => ?_⟩
  by_cases hxV : ((coords x).1 : ℂ × ℝ) ∈ V
  · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 (hsub ⟨hxV, (coords x).1.2⟩)
    have hm : 0 < m i := Nat.pos_of_ne_zero fun h =>
      NeZero.ne (L i).order (by rw [← hord i, h, zero_mul])
    have hq0 : 0 < q.1 := zero_lt_one.trans hq
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x.angle : ℂ) hm
    have hu1 : ‖u‖ = 1 := by
      have h := congrArg norm hu
      rw [norm_pow, Circle.norm_coe] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) hm.ne').1 h
    set v := Knot.CassonGordon.SquareSurface.pairEquiv
      (((1 + q.1⁻¹ : ℝ) : ℂ) * u, q.2 * u ^ (L i).weight) with hvdef
    have hf : ‖Leg.fst v‖ = 1 + q.1⁻¹ := by
      rw [hvdef, Leg.fst_pairEquiv, norm_mul, Complex.norm_real, hu1, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hv : v ∈ Leg.region := by rw [Leg.mem_region, hf]; linarith [inv_pos.2 hq0]
    have hunit : Leg.unit v = u := by
      rw [Leg.unit, hf, hvdef, Leg.fst_pairEquiv]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by positivity))
    refine Or.inr (mem_iUnion.2 ⟨i, v, ⟨hv, ?_⟩, coords.injective (Prod.ext (Subtype.ext ?_)
      (Circle.ext ?_))⟩)
    · show ‖Leg.fst v‖ ≤ 2
      rw [hf]
      linarith [inv_le_one_of_one_le₀ (show 1 ≤ q.1 from le_of_lt hq)]
    · show ((armMap σ (L i) (m i) i v).pos : ℂ × ℝ) = ((coords x).1 : ℂ × ℝ)
      rw [pos_armMap hσ hσ1 _ _ i hv, ← e]
      refine congrArg (ballArmPos σ i) (Prod.ext ?_ ?_)
      · show ‖((L i).coord v).1‖ = q.1
        rw [(L i).norm_coord_fst hv, hf, add_sub_cancel_left, inv_inv]
      · show Leg.snd v * Leg.unit v ^ (-(L i).weight) = q.2
        rw [hunit, hvdef, Leg.snd_pairEquiv, mul_assoc, ← zpow_add₀
          (norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero)), add_neg_cancel, zpow_zero, mul_one]
    · show ((armMap σ (L i) (m i) i v).angle : ℂ) = x.angle
      rw [angle_armMap hσ hσ1 _ _ i hv, hunit, hu]
  · exact Or.inl ⟨⟨hx, hxV⟩, mem_univ _⟩

/-- **The coordinates of the ball centre.** -/
def ballCoords : BallCoords (centre hσ hσ1 L m hord hchar) σ m where
  domain := ballDomain
  zero_mem := zero_mem_ballDomain
  starConvex := starConvex_ballDomain
  coords := coords
  twist := twist
  coords_smul := coords_smul
  regionPos i := ⟨_, (isOpenEmbedding_ballArmPos hσ hσ1 i).continuous⟩
  isEmbedding_regionPos i := (isOpenEmbedding_ballArmPos hσ hσ1 i).isEmbedding
  pos_arm i _ hv _ := Subtype.ext (pos_armMap hσ hσ1 _ _ i hv)
  angle_arm i _ hv := angle_armMap hσ hσ1 _ _ i hv
  radius := 1 / 2
  radius_pos := by norm_num
  radius_lt_one := by norm_num
  level := ballLevel
  one_le_level := one_le_ballLevel
  smul_mem R hR q hq hne i h := hne i ((smul_mem_centreRay_iff σ (lt_of_lt_of_le one_pos
    (one_le_ballLevel.trans hR)) hq).1 h).1
  regionPos_circle i R hR z h := by
    have hR0 : 0 < R := ballLevel_pos.trans_le hR
    have hw : ‖(R : ℂ) * z‖ = R := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hR0.le]
    have hsize : ballArmSize ((1 : ℝ), (R : ℂ) * z) = R := by
      rw [ballArmSize_eq (hR.trans_eq hw.symm), hw]
    show ballArmPos σ i ((1 : ℝ), (R : ℂ) * z) = _
    rw [ballArmPos_eq, ballArmCoord, hsize]
    refine congrArg (fun w => R • disc σ i w) ?_
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR0.ne'
    push_cast
    field_simp
    norm_num
  lt_ballRadius_regionPos i R hR p := by
    show R < ballRadius (ballArmPos σ i (p : ℝ × ℂ)) ↔ R < ‖(p : ℝ × ℂ).2‖
    have hp : 0 < (p : ℝ × ℂ).1 := p.2.1
    rw [← lt_ballArmSize_iff hp hR, ballArmPos_eq, ballRadius_smul (ballArmSize_pos hp).le
      (disc_mem_sphereTwo hσ hσ1 i (norm_ballArmCoord_lt_one hp).le)]
  exists_isCompact_cover := exists_isCompact_cover hσ hσ1 L m hord

end BallCentre

end CassonGordon

end
