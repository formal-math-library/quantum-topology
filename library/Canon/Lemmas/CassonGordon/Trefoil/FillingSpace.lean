/-
The height on the glued space, the part where it is positive, and its quotient.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CapGluing

/-!
# The filling space

The height is `‖s‖² / (1 + ‖s‖²)` in the slope `s`, extended over the caps; it is invariant.  The
group acts freely where it is positive, and the quotient of this part carries the circle map
`(s / ‖s‖)³`, extended over the caps.

## Main definitions

* `Knot.CassonGordon.Hex.height`, `Knot.CassonGordon.Hex.Filling`,
  `Knot.CassonGordon.Hex.FillingQuotient`, `Knot.CassonGordon.Hex.toFillingQuotient`.
* `Knot.CassonGordon.Hex.heightQuotient`, `Knot.CassonGordon.Hex.circlePhase`.

## Main results

* `Knot.CassonGordon.Hex.contMDiff_height`, `Knot.CassonGordon.Hex.height_smul`.
* `Knot.CassonGordon.Hex.isCompact_height_ge`: compactness above a positive level.
* `Knot.CassonGordon.Hex.exists_orientation_filling`: the orientation of the quotient.
-/

open Set Filter Topology Complex Function Metric
open scoped Real Manifold ContDiff
open Manifold (FlatTorus polar)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The height at a slope. -/
def slopeHeight (s : ℂ) : ℝ := ‖s‖ ^ 2 / (1 + ‖s‖ ^ 2)

/-- The height at a position in a disc. -/
def discHeight (w : ℂ) : ℝ := 1 / (1 + (8 * capRadius * ‖w‖) ^ 2)

theorem contDiff_slopeHeight : ContDiff ℝ ∞ slopeHeight :=
  (contDiff_norm_sq ℝ).div (contDiff_const.add (contDiff_norm_sq ℝ)) fun s => by positivity

theorem contDiff_discHeight : ContDiff ℝ ∞ discHeight := by
  have h : discHeight = fun w => 1 / (1 + (8 * capRadius) ^ 2 * ‖w‖ ^ 2) :=
    funext fun w => by rw [discHeight, mul_pow]
  rw [h]
  exact contDiff_const.div (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ)))
    fun w => by positivity

theorem slopeHeight_pos_iff {s : ℂ} : 0 < slopeHeight s ↔ s ≠ 0 := by
  refine ⟨fun h hs => by simp [slopeHeight, hs] at h, fun h => ?_⟩
  have := norm_pos_iff.2 h
  unfold slopeHeight
  positivity

theorem discHeight_pos (w : ℂ) : 0 < discHeight w := by unfold discHeight; positivity

/-- **The height.** -/
def height : Closed → ℝ :=
  capGluing.desc (fun a => slopeHeight (slope (base (a : FlatTorus 4))))
    fun q => discHeight (capOffset q)

theorem slopeHeight_eq_discHeight {a : SlopeDomain} (ha : a ∈ capGluing.U) :
    slopeHeight (slope (base (a : FlatTorus 4))) = discHeight (capOffset (capGluing.σ a)) := by
  have h := norm_capOffset_σ ha
  rw [capGluing_U] at ha
  have hs : 0 < ‖slope (base (a : FlatTorus 4))‖ := (inv_pos.2 capRadius_pos).trans ha
  rw [discHeight, h, slopeHeight]
  field_simp
  ring

@[simp] theorem height_inl (a : SlopeDomain) :
    height (capGluing.inl a) = slopeHeight (slope (base (a : FlatTorus 4))) := rfl

@[simp] theorem height_inr (q : Cap) : height (capGluing.inr q) = discHeight (capOffset q) :=
  capGluing.desc_inr (g := fun q => discHeight (capOffset q))
    (fun _ ha => slopeHeight_eq_discHeight ha) q

theorem contMDiff_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height :=
  Manifold.OpenGluing.contMDiff_desc isSmooth_capGluing
    (g := fun q => discHeight (capOffset q)) (fun _ ha => slopeHeight_eq_discHeight ha)
    (contDiff_slopeHeight.contMDiff.comp contMDiff_slope_base)
    (contDiff_discHeight.contMDiff.comp contMDiff_capOffset)

@[simp] theorem height_smul (g : Multiplicative Deck) (p : Closed) : height (g • p) = height p := by
  obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
  · show height (g • capGluing.inl a) = height (capGluing.inl a)
    rw [smul_inl, height_inl, height_inl, coe_smul_slopeDomain, slope_base_deck₄, slopeHeight,
      norm_mul, norm_pow, norm_omega, one_pow, one_mul, slopeHeight]
  · show height (g • capGluing.inr q) = height (capGluing.inr q)
    rw [smul_inr, height_inr, height_inr, capOffset_smul]

/-- **The part of positive height.** -/
def Filling : TopologicalSpace.Opens Closed :=
  ⟨{p | 0 < height p}, isOpen_lt continuous_const contMDiff_height.continuous⟩

theorem inl_mem_filling {a : SlopeDomain} :
    capGluing.inl a ∈ Filling ↔ slope (base (a : FlatTorus 4)) ≠ 0 := slopeHeight_pos_iff

theorem inr_mem_filling (q : Cap) : capGluing.inr q ∈ Filling := by
  show 0 < height (capGluing.inr q)
  rw [height_inr]
  exact discHeight_pos _

theorem smul_mem_filling (g : Multiplicative Deck) {p : Closed} (hp : p ∈ Filling) :
    g • p ∈ Filling := show 0 < height (g • p) by rw [height_smul]; exact hp

instance : MulAction (Multiplicative Deck) Filling where
  smul g p := ⟨g • (p : Closed), smul_mem_filling g p.2⟩
  one_smul p := Subtype.ext (one_smul _ (p : Closed))
  mul_smul g h p := Subtype.ext (mul_smul g h (p : Closed))

theorem coe_smul_filling (g : Multiplicative Deck) (p : Filling) :
    ((g • p : Filling) : Closed) = g • (p : Closed) := rfl

theorem contMDiff_smul_filling (g : Multiplicative Deck) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : Filling → Filling) :=
  (ContMDiff.subtypeVal_comp_iff Filling _).1
    ((contMDiff_smul_closed g).comp contMDiff_subtype_val)

instance : ContinuousConstSMul (Multiplicative Deck) Filling :=
  ⟨fun g => (contMDiff_smul_filling g).continuous⟩

/-- **The action is free where the height is positive.** -/
theorem eq_one_of_smul_filling {g : Multiplicative Deck} {p : Filling} (h : g • p = p) : g = 1 := by
  obtain ⟨p, hp⟩ := p
  replace h : g • p = p := congrArg Subtype.val h
  obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
  · change g • capGluing.inl a = capGluing.inl a at h
    rw [smul_inl] at h
    exact Multiplicative.toAdd.injective
      (deck₄_eq_self (inl_mem_filling.1 hp) (congrArg Subtype.val (capGluing.inl_injective h)))
  · change g • capGluing.inr q = capGluing.inr q at h
    rw [smul_inr] at h
    exact Multiplicative.toAdd.injective
      (capAct_eq_self (congrArg Subtype.val (capGluing.inr_injective h)))

instance : IsCancelSMul (Multiplicative Deck) Filling :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ h => eq_one_of_smul_filling h

instance : LocallyCompactSpace Filling := Filling.isOpen.locallyCompactSpace

/-- **The quotient.** -/
abbrev FillingQuotient : Type := MulAction.orbitRel.Quotient (Multiplicative Deck) Filling

instance : IsManifold (𝓡 4) ∞ FillingQuotient :=
  MulAction.isManifold_orbitRelQuotient contMDiff_smul_filling

/-- The projection. -/
def toFillingQuotient : Filling → FillingQuotient := Quotient.mk _

theorem isLocalDiffeomorph_toFillingQuotient :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ toFillingQuotient :=
  MulAction.isLocalDiffeomorph_quotientMk contMDiff_smul_filling

theorem surjective_toFillingQuotient : Surjective toFillingQuotient := Quotient.mk_surjective

theorem toFillingQuotient_eq_iff {p p' : Filling} :
    toFillingQuotient p = toFillingQuotient p' ↔ ∃ g : Multiplicative Deck, g • p' = p :=
  Quotient.eq''

/-- The height on the quotient. -/
def heightQuotient : FillingQuotient → ℝ :=
  Quotient.lift (fun p : Filling => height p) fun p p' ⟨g, hg⟩ => by
    show height p = height p'
    rw [← hg]
    exact height_smul g (p' : Closed)

@[simp] theorem heightQuotient_mk (p : Filling) :
    heightQuotient (toFillingQuotient p) = height p := rfl

theorem contMDiff_heightQuotient : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ heightQuotient := fun v => by
  obtain ⟨p, rfl⟩ := surjective_toFillingQuotient v
  exact (isLocalDiffeomorph_toFillingQuotient p).contMDiffAt_comp_iff.1
    (((contMDiff_height.comp contMDiff_subtype_val) p))

/-- **Compactness above a positive level.** -/
theorem isCompact_height_ge {c : ℝ} (hc : 0 < c) : IsCompact {v | c ≤ heightQuotient v} := by
  have h : IsCompact {p : Filling | c ≤ height p} := by
    rw [Subtype.isCompact_iff]
    have hK : IsCompact {p : Closed | c ≤ height p} :=
      (isClosed_le continuous_const contMDiff_height.continuous).isCompact
    convert hK using 1
    ext p
    exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hp => ⟨⟨p, hc.trans_le hp⟩, hp, rfl⟩⟩
  convert h.image isLocalDiffeomorph_toFillingQuotient.contMDiff.continuous using 1
  ext v
  obtain ⟨p, rfl⟩ := surjective_toFillingQuotient v
  exact ⟨fun h => ⟨p, h, rfl⟩, by rintro ⟨q, hq, e⟩; rw [← e]; exact hq⟩

/-- **The orientation of the quotient**: descended from the glued space. -/
theorem exists_orientation_filling {oX : Manifold.Orientation (𝓡 4) Closed}
    (h : ∀ g : Multiplicative Deck, oX.Preserves oX (g • · : Closed → Closed)) :
    ∃ oV : Manifold.Orientation (𝓡 4) FillingQuotient,
      (oX.restrictOpens Filling).Preserves oV toFillingQuotient := by
  refine (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
    isLocalDiffeomorph_toFillingQuotient surjective_toFillingQuotient ?_).exists
  intro p p' e
  obtain ⟨g, hg⟩ := toFillingQuotient_eq_iff.1 e.symm
  refine ⟨(g • ·), hg, Eventually.of_forall fun z =>
    toFillingQuotient_eq_iff.2 ⟨g, rfl⟩, (contMDiff_smul_filling g).mdifferentiableAt (by simp), ?_⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (oX.restrictOpens_preserves Filling _)
    ((h g (p : Closed)).comp (oX.restrictOpens_preserves Filling p)
      ((contMDiff_smul_closed g).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_smul_filling g).mdifferentiableAt (by simp))

/-! ### The circle map -/

/-- The direction of a complex number, with value `1` at zero. -/
def direction (s : ℂ) : Circle := Circle.exp (arg s)

theorem coe_direction {s : ℂ} (h : s ≠ 0) : (direction s : ℂ) = s / (‖s‖ : ℂ) := by
  rw [direction, Circle.coe_exp, eq_div_iff (by simpa using h), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

theorem direction_mul {a s : ℂ} (ha : ‖a‖ = 1) (hs : s ≠ 0) :
    (direction (a * s) : ℂ) = a * direction s := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  rw [coe_direction (mul_ne_zero ha0 hs), coe_direction hs, norm_mul, ha, one_mul, mul_div_assoc]

/-- The cube of the direction of the slope. -/
def slopePhase (a : SlopeDomain) : Circle := direction (slope (base (a : FlatTorus 4))) ^ 3

/-- Three times the last coordinate of a cap. -/
def capPhase (q : Cap) : Circle := AddCircle.toCircle (3 • (q : FlatTorus 4) 3)

/-- The circle map on the glued space. -/
def phaseMap : Closed → Circle := capGluing.desc slopePhase capPhase

theorem slopePhase_eq_capPhase {a : SlopeDomain} (ha : a ∈ capGluing.U) :
    slopePhase a = capPhase (capGluing.σ a) := by
  rw [capGluing_U] at ha
  obtain ⟨j, y, rfl⟩ := exists_endMap ha
  rw [capGluing_σ, capSigma_endMap]
  refine Circle.ext ?_
  have hR : (0 : ℝ) < 8 * capRadius * (y : EuclideanSpace ℝ (Fin 4)) 0 :=
    mul_pos (mul_pos (by norm_num) capRadius_pos) y.2.1
  have hl : ((capMap j y : Cap) : FlatTorus 4) 3 =
      (((y : EuclideanSpace ℝ (Fin 4)) 3 : ℝ) : AddCircle (1 : ℝ)) := rfl
  have hd : direction (slopeParam (y : EuclideanSpace ℝ (Fin 4)))⁻¹ =
      Circle.exp (2 * π * (y : EuclideanSpace ℝ (Fin 4)) 3) := by
    refine Circle.ext ?_
    have h0 : ((8 * capRadius * (y : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 hR.ne'
    rw [coe_direction (inv_ne_zero (slopeParam_ne_zero y.2)), norm_inv, norm_slopeParam y.2,
      slopeParam, polar, Circle.coe_exp, mul_inv, ← Complex.exp_neg, ofReal_inv,
      mul_div_cancel_left₀ _ (inv_ne_zero h0)]
    congr 1
    push_cast
    ring
  rw [slopePhase, capPhase, hl, endMap, slope_base_endPoint j y.2, hd, ← AddCircle.coe_nsmul,
    AddCircle.toCircle_apply_mk]
  refine congrArg Subtype.val (Eq.trans ?_ (congrArg Circle.exp (show
    (3 : ℕ) • (2 * π * (y : EuclideanSpace ℝ (Fin 4)) 3) =
      2 * π / 1 * (3 • (y : EuclideanSpace ℝ (Fin 4)) 3) by simp; ring)))
  exact (map_nsmul Circle.expHom 3 _).symm

theorem phaseMap_inl (a : SlopeDomain) : phaseMap (capGluing.inl a) = slopePhase a := rfl

theorem phaseMap_inr (q : Cap) : phaseMap (capGluing.inr q) = capPhase q :=
  capGluing.desc_inr (g := capPhase) (fun _ ha => slopePhase_eq_capPhase ha) q

theorem phaseMap_smul (g : Multiplicative Deck) (p : Closed) (hp : p ∈ Filling) :
    phaseMap (g • p) = phaseMap p := by
  obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
  · show phaseMap (g • capGluing.inl a) = phaseMap (capGluing.inl a)
    have hs : slope (base (a : FlatTorus 4)) ≠ 0 := inl_mem_filling.1 hp
    rw [smul_inl, phaseMap_inl, phaseMap_inl, slopePhase, slopePhase, coe_smul_slopeDomain,
      slope_base_deck₄]
    refine Circle.ext ?_
    rw [Circle.coe_pow, Circle.coe_pow, direction_mul (by simp) hs, mul_pow, ← pow_mul,
      mul_comm _ 3,
      pow_mul, omega_pow_three, one_pow, one_mul]
  · show phaseMap (g • capGluing.inr q) = phaseMap (capGluing.inr q)
    have hq : ((g • q : Cap) : FlatTorus 4) 3 =
        proj (capVector g.toAdd) 3 + (q : FlatTorus 4) 3 := rfl
    rw [smul_inr, phaseMap_inr, phaseMap_inr, capPhase, capPhase, hq, nsmul_add]
    congr 1
    rw [add_eq_right]
    show 3 • (((g.toAdd.2.val : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨g.toAdd.2.val, by simp [-ZMod.natCast_val]; ring⟩

theorem continuousAt_phaseMap {p : Closed} (hp : p ∈ Filling) : ContinuousAt phaseMap p := by
  obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
  · refine (capGluing.isOpenEmbedding_inl.continuousAt_iff (x := a)).1 ?_
    have hs : slope (base (a : FlatTorus 4)) ≠ 0 := inl_mem_filling.1 hp
    have hc : Continuous fun a : SlopeDomain => slope (base (a : FlatTorus 4)) :=
      contMDiff_slope_base.continuous
    refine (show IsInducing ((↑) : Circle → ℂ) from
      Topology.IsInducing.subtypeVal).continuousAt_iff.2 ?_
    have h : ContinuousAt (fun a : SlopeDomain =>
        (slope (base (a : FlatTorus 4)) / (‖slope (base (a : FlatTorus 4))‖ : ℂ)) ^ 3) a :=
      (hc.continuousAt.div (continuous_ofReal.continuousAt.comp hc.norm.continuousAt)
        (by simpa using hs)).pow 3
    refine h.congr ?_
    filter_upwards [hc.continuousAt.eventually_ne hs] with b hb
    show (slope (base (b : FlatTorus 4)) / (‖slope (base (b : FlatTorus 4))‖ : ℂ)) ^ 3 =
      ((slopePhase b : Circle) : ℂ)
    simp [slopePhase, coe_direction hb]
  · refine (capGluing.isOpenEmbedding_inr.continuousAt_iff (x := q)).1 ?_
    have h : phaseMap ∘ capGluing.inr = capPhase := funext phaseMap_inr
    rw [h]
    have h3 : Continuous fun q : Cap => (q : FlatTorus 4) 3 :=
      Continuous.comp (g := fun x : FlatTorus 4 => x 3) (continuous_apply 3) continuous_subtype_val
    exact (AddCircle.continuous_toCircle.comp (h3.nsmul 3)).continuousAt

/-- **The circle map of the quotient.** -/
def circlePhase : C(FillingQuotient, Circle) where
  toFun := Quotient.lift (fun p : Filling => phaseMap p) fun p p' ⟨g, hg⟩ => by
    show phaseMap p = phaseMap p'
    rw [← hg]
    exact phaseMap_smul g (p' : Closed) p'.2
  continuous_toFun := Continuous.quotient_lift (continuous_iff_continuousAt.2 fun p =>
    (continuousAt_phaseMap p.2).comp continuous_subtype_val.continuousAt) _

@[simp] theorem circlePhase_mk (p : Filling) :
    circlePhase (toFillingQuotient p) = phaseMap p := rfl

end Knot.CassonGordon.Hex

end
