/-
The arms of the pants centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.Leg
import Canon.Lemmas.CassonGordon.Gadget.PantsEnds

/-!
# The arms of the pants centre

An arm at an end with exponent `m` has an order `N`, a weight `t` and an exponent `k` with
`k n = N m`; its leg is induced along `ζ ↦ ζᵏ`.  With `u = z₁ / |z₁|` it carries the region to
the disc round the end by `v = (1 - 1 / |z₁|) uᴺ / 4`, `w = z₂ u⁻ᵗ`,
`y = uᵏ |v| ^ (m / n) r(v)`.

## Main definitions and results

* `CassonGordon.PantsArm`, `PantsArm.leg`, `PantsArm.map`.
* `CassonGordon.PantsArm.map_rot`: equivariance along the character.
* `CassonGordon.PantsArm.exists_rot_of_smul_map_eq`: the translates meet only so.
* `CassonGordon.PantsArm.iUnion_smul_map_image`, `isClosed_map_image`.
* `CassonGordon.PantsArm.contMDiffAt_map`.
-/

open Set Function Topology Manifold Complex Filter
open Knot.CassonGordon.SquareSurface (pairEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

namespace PantsCentre

variable {n : ℕ} [NeZero n] {a b : ℤ}

/-- The centre has a point over `2`. -/
instance : Nonempty (PantsCentre n a b) :=
  let ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (pantsFunction a b 2)
    (Nat.pos_of_ne_zero (NeZero.ne n))
  ⟨mk 2 0 y (by norm_num) (by norm_num) hy⟩

end PantsCentre

/-- An arm at an end: an order, a weight prime to it and the exponent of the monodromy. -/
structure PantsArm (n : ℕ) (a b : ℤ) (e : PantsEnd) where
  /-- The order. -/
  order : ℕ
  /-- The order is positive. -/
  [neZero : NeZero order]
  /-- The weight on the second coordinate. -/
  weight : ℤ
  /-- It is prime to the order. -/
  isUnit_weight : IsUnit (weight : ZMod order)
  /-- The exponent of the character. -/
  exponent : ℤ
  /-- The character is that of the monodromy at the end. -/
  exponent_mul : exponent * n = order * e.order a b

/-- The order of an arm is not zero. -/
instance PantsArm.instNeZeroOrder {n : ℕ} {a b : ℤ} {e : PantsEnd} (A : PantsArm n a b e) :
    NeZero A.order :=
  A.neZero

namespace PantsArm

variable {n : ℕ} {a b : ℤ} {e : PantsEnd} (A : PantsArm n a b e)

/-- The character `ζ ↦ ζᵏ`. -/
def char : Multiplicative (ZMod A.order) →* rootsOfUnity n ℂ :=
  MonoidHom.mk' (fun h => ⟨Circle.toUnits (ZMod.toCircle h.toAdd) ^ A.exponent, by
      rw [_root_.mem_rootsOfUnity, ← zpow_natCast, ← zpow_mul, A.exponent_mul, zpow_mul,
        zpow_natCast, ← map_pow, ← AddChar.map_nsmul_eq_pow]
      simp⟩)
    fun h h' => Subtype.ext (by
      show Circle.toUnits (ZMod.toCircle (h.toAdd + h'.toAdd)) ^ A.exponent = _
      rw [AddChar.map_add_eq_mul, map_mul, mul_zpow]; rfl)

/-- The leg of the arm. -/
def leg : Leg (rootsOfUnity n ℂ) where
  order := A.order
  weight := A.weight
  isUnit_weight := A.isUnit_weight
  char := A.char

/-- The value of the character. -/
theorem coe_char (h : Multiplicative (ZMod A.leg.order)) :
    ((A.leg.char h : ℂˣ) : ℂ) = (ZMod.toCircle h.toAdd : ℂ) ^ A.exponent :=
  Units.val_zpow_eq_zpow_val _ A.exponent

/-- The radius in the disc. -/
def discRadius (v : EuclideanSpace ℝ (Fin 4)) : ℝ := (1 - ‖Leg.fst v‖⁻¹) / 4

/-- The coordinate in the disc. -/
def discCoord (v : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (discRadius v : ℂ) * Leg.unit v ^ A.order

/-- The coordinate in the line. -/
def lineCoord (v : EuclideanSpace ℝ (Fin 4)) : ℂ := Leg.snd v * Leg.unit v ^ (-A.weight)

/-- The root over the point. -/
def root (v : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  Leg.unit v ^ A.exponent * exp ((e.order a b : ℂ) * (Real.log (discRadius v) : ℂ) / n) *
    e.rest n a b (A.discCoord v)

section Region

variable {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region)

include hv

theorem discRadius_mem : discRadius v ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h1 : ‖Leg.fst v‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hv
  have h2 : (0 : ℝ) < ‖Leg.fst v‖⁻¹ := inv_pos.2 (zero_lt_one.trans hv)
  constructor <;> · rw [discRadius]; linarith

theorem norm_discCoord : ‖A.discCoord v‖ = discRadius v := by
  rw [discCoord, norm_mul, norm_pow, Leg.norm_unit hv, one_pow, mul_one, norm_real,
    Real.norm_of_nonneg (discRadius_mem hv).1.le]

theorem discCoord_ne_zero : A.discCoord v ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (discRadius_mem hv).1.ne')
    (pow_ne_zero _ (Leg.unit_ne_zero hv))

theorem norm_discCoord_lt : ‖A.discCoord v‖ < 1 / 4 :=
  (A.norm_discCoord hv).trans_lt (discRadius_mem hv).2

omit hv in
/-- The length of the first coordinate from the radius. -/
theorem norm_fst_eq (v : EuclideanSpace ℝ (Fin 4)) : ‖Leg.fst v‖ = (1 - 4 * discRadius v)⁻¹ := by
  rw [discRadius, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), sub_sub_cancel, inv_inv]

theorem contDiffAt_discCoord : ContDiffAt ℝ ∞ A.discCoord v := by
  refine (ofRealCLM.contDiff.contDiffAt.comp v ?_).mul ((Leg.contDiffAt_unit hv).pow A.order)
  exact (contDiffAt_const.sub ((Leg.contDiff_fst.contDiffAt.norm ℝ (Leg.fst_ne_zero hv)).inv
    (norm_ne_zero_iff.2 (Leg.fst_ne_zero hv)))).div_const _

theorem contDiffAt_lineCoord : ContDiffAt ℝ ∞ A.lineCoord v := by
  refine Leg.contDiff_snd.contDiffAt.mul ?_
  cases h : -A.weight with
  | ofNat j => simpa using (Leg.contDiffAt_unit hv).pow j
  | negSucc j =>
    have h' := ((Leg.contDiffAt_unit hv).pow (j + 1)).inv
      (pow_ne_zero _ (Leg.unit_ne_zero hv))
    simp only [zpow_negSucc]
    exact h'

theorem root_ne_zero : A.root v ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Leg.unit_ne_zero hv)) (exp_ne_zero _))
    (e.rest_ne_zero _)

theorem root_pow [NeZero n] : A.root v ^ n = pantsFunction a b (e.point (A.discCoord v)) := by
  have hlog : exp ((Real.log (discRadius v) : ℝ) : ℂ) = discRadius v := by
    rw [← ofReal_exp, Real.exp_log (discRadius_mem hv).1]
  have h1 : (Leg.unit v ^ A.exponent) ^ n = (Leg.unit v ^ A.order) ^ e.order a b := by
    rw [← zpow_natCast (Leg.unit v ^ A.exponent), ← zpow_natCast (Leg.unit v), ← zpow_mul,
      ← zpow_mul, A.exponent_mul]
  rw [← e.rest_pow (n := n) (A.discCoord_ne_zero hv)
      ((A.norm_discCoord_lt hv).trans (by norm_num)),
    root, mul_pow, mul_pow, h1, ← exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), exp_int_mul, hlog, discCoord, mul_zpow,
    mul_comm ((Leg.unit v ^ A.order) ^ e.order a b) ((discRadius v : ℂ) ^ e.order a b)]

end Region

variable [NeZero n]

open Classical in
/-- **The arm**, used on the region only. -/
def map (v : EuclideanSpace ℝ (Fin 4)) : PantsCentre n a b :=
  if hv : v ∈ Leg.region then
    PantsCentre.mk (e.point (A.discCoord v)) (A.lineCoord v) (A.root v)
      (e.point_ne (A.discCoord_ne_zero hv) (A.norm_discCoord_lt hv)).1
      (e.point_ne (A.discCoord_ne_zero hv) (A.norm_discCoord_lt hv)).2 (A.root_pow hv)
  else Classical.arbitrary _

variable {v v' : EuclideanSpace ℝ (Fin 4)}

theorem x_map (hv : v ∈ Leg.region) : (A.map v).x = e.point (A.discCoord v) := by
  simp [map, hv]

theorem fibre_map (hv : v ∈ Leg.region) : (A.map v).fibre = A.lineCoord v := by simp [map, hv]

theorem root_map (hv : v ∈ Leg.region) : (A.map v).root = A.root v := by simp [map, hv]

/-- **Equivariance along the character.** -/
theorem map_rot (h : Multiplicative (ZMod A.leg.order)) (hv : v ∈ Leg.region) :
    A.map (A.leg.rot h v) = A.leg.char h • A.map v := by
  have hv' := (A.leg.rot_mem_region_iff h).2 hv
  set ζ : ℂ := (ZMod.toCircle h.toAdd : ℂ) with hζdef
  have hζ : ζ ^ A.order = 1 := by
    show (ZMod.toCircle h.toAdd : ℂ) ^ A.leg.order = 1
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, Circle.coe_one]
  have hn : ‖Leg.fst (A.leg.rot h v)‖ = ‖Leg.fst v‖ := by
    rw [Leg.fst_rot, norm_mul, Circle.norm_coe, one_mul]
  have hu : Leg.unit (A.leg.rot h v) = ζ * Leg.unit v := by
    rw [Leg.unit, Leg.unit, hn, Leg.fst_rot, mul_div_assoc]
  have hr : discRadius (A.leg.rot h v) = discRadius v := by rw [discRadius, discRadius, hn]
  have hc : A.discCoord (A.leg.rot h v) = A.discCoord v := by
    rw [discCoord, discCoord, hu, hr, mul_pow, hζ, one_mul]
  refine PantsCentre.ext ?_ ?_ ?_
  · rw [PantsCentre.x_smul, A.x_map hv', A.x_map hv, hc]
  · have hζ0 : ζ ≠ 0 := Circle.coe_ne_zero _
    rw [PantsCentre.fibre_smul, A.fibre_map hv', A.fibre_map hv, lineCoord, lineCoord, hu,
      Leg.snd_rot, mul_zpow, zpow_neg, zpow_neg]
    show ζ ^ A.weight * _ * _ = _
    field_simp
  · rw [PantsCentre.root_smul, A.root_map hv', A.root_map hv, coe_char, ← hζdef, root, root, hc,
      hr, hu, mul_zpow]
    ring

/-- **Translates meet only where equivariance makes them.** -/
theorem exists_rot_of_smul_map_eq {g : rootsOfUnity n ℂ} (hv : v ∈ Leg.region)
    (hv' : v' ∈ Leg.region) (e' : g • A.map v = A.map v') :
    ∃ h, A.leg.char h = g ∧ A.leg.rot h v = v' := by
  have hx : A.discCoord v = A.discCoord v' := by
    simpa [A.x_map hv, A.x_map hv'] using congrArg (fun p => e.coord (PantsCentre.x p)) e'
  have hw : A.lineCoord v = A.lineCoord v' := by
    simpa [A.fibre_map hv, A.fibre_map hv'] using congrArg PantsCentre.fibre e'
  have hr : discRadius v = discRadius v' := by
    rw [← A.norm_discCoord hv, ← A.norm_discCoord hv', hx]
  have hc : A.leg.coord v = A.leg.coord v' := by
    refine Prod.ext ?_ hw
    have h1 : Leg.unit v ^ A.order = Leg.unit v' ^ A.order := by
      rw [discCoord, discCoord, hr] at hx
      exact mul_left_cancel₀ (ofReal_ne_zero.2 (discRadius_mem hv').1.ne') hx
    show Leg.unit v ^ A.order / _ = Leg.unit v' ^ A.order / _
    rw [h1, norm_fst_eq v, norm_fst_eq v', hr]
  obtain ⟨h, hh⟩ := (A.leg.coord_eq_iff hv hv').1 hc
  refine ⟨h, Subtype.ext (Units.ext ?_), hh⟩
  have hy := congrArg PantsCentre.root e'
  rw [← hh, A.map_rot h hv, PantsCentre.root_smul, PantsCentre.root_smul, A.root_map hv] at hy
  exact (mul_right_cancel₀ (A.root_ne_zero hv) hy).symm

/-- The arms at different ends do not meet. -/
theorem eq_of_smul_map_eq {e₂ : PantsEnd} (B : PantsArm n a b e₂) {g : rootsOfUnity n ℂ}
    (hv : v ∈ Leg.region) (hv' : v' ∈ Leg.region) (e' : g • A.map v = B.map v') : e = e₂ := by
  refine PantsEnd.eq_of_point_eq (A.discCoord_ne_zero hv) (A.norm_discCoord_lt hv)
    (B.discCoord_ne_zero hv') (B.norm_discCoord_lt hv') ?_
  simpa [A.x_map hv, B.x_map hv'] using congrArg PantsCentre.x e'

/-- **The translates of the parts where `|z₁| ≤ c` and `|z₂| ≤ d`.** -/
theorem iUnion_smul_map_image (c d : ℝ) :
    ⋃ g : rootsOfUnity n ℂ, (fun v => g • A.map v) ''
        (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ c ∧ ‖Leg.snd v‖ ≤ d}) =
      {p | 1 < c ∧ ‖e.coord p.x‖ ≤ (1 - c⁻¹) / 4 ∧ ‖p.fibre‖ ≤ d} := by
  ext p
  constructor
  · intro hp
    obtain ⟨g, v, ⟨hv, hc, hd⟩, rfl⟩ := mem_iUnion.1 hp
    refine ⟨lt_of_lt_of_le hv hc, ?_, ?_⟩
    · rw [PantsCentre.x_smul, A.x_map hv, PantsEnd.coord_point, A.norm_discCoord hv, discRadius]
      gcongr
      exact zero_lt_one.trans hv
    · rw [PantsCentre.fibre_smul, A.fibre_map hv, lineCoord, norm_mul, norm_zpow,
        Leg.norm_unit hv, one_zpow, mul_one]
      exact hd
  · rintro ⟨hc1, hx, hw⟩
    have hd := PantsEnd.coord_ne_zero (e := e) p.x_ne_zero p.x_ne_one
    set r := ‖e.coord p.x‖ with hrdef
    have hr0 : 0 < r := norm_pos_iff.2 hd
    have hr4 : r < 1 / 4 := by linarith [inv_pos.2 (zero_lt_one.trans hc1)]
    have hr : (0 : ℝ) < 1 - 4 * r := by linarith
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e.coord p.x / (r : ℂ))
      (NeZero.pos A.order)
    have hu1 : ‖u‖ = 1 := by
      have h := congrArg norm hu
      rw [norm_pow, norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne'] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (NeZero.ne _)).1 h
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero)
    set v := pairEquiv ((((1 - 4 * r)⁻¹ : ℝ) : ℂ) * u, p.fibre * u ^ A.weight) with hvdef
    have hn : ‖Leg.fst v‖ = (1 - 4 * r)⁻¹ := by
      rw [hvdef, Leg.fst_pairEquiv, norm_mul, hu1, mul_one, norm_real,
        Real.norm_of_nonneg (inv_pos.2 hr).le]
    have hv : v ∈ Leg.region := by
      rw [Leg.mem_region, hn, one_lt_inv₀ hr]
      linarith
    have hunit : Leg.unit v = u := by
      rw [Leg.unit, hn, hvdef, Leg.fst_pairEquiv]
      exact mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (inv_ne_zero hr.ne'))
    have hrad : discRadius v = r := by rw [discRadius, hn, inv_inv]; ring
    have hcd : A.discCoord v = e.coord p.x := by
      rw [discCoord, hunit, hrad, hu, mul_div_cancel₀ _ (ofReal_ne_zero.2 hr0.ne')]
    have hline : A.lineCoord v = p.fibre := by
      rw [lineCoord, hunit, hvdef, Leg.snd_pairEquiv, mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
        zpow_zero, mul_one]
    have hy : A.root v ^ n = p.root ^ n := by
      rw [A.root_pow hv, hcd, PantsEnd.point_coord, p.root_pow]
    refine mem_iUnion.2 ⟨rootsOfUnity.mkOfPowEq (p.root / A.root v) ?_, v,
      ⟨hv, ?_, ?_⟩, PantsCentre.ext ?_ ?_ ?_⟩
    · rw [div_pow, ← hy, div_self (pow_ne_zero _ (A.root_ne_zero hv))]
    · show ‖Leg.fst v‖ ≤ c
      rw [hn]
      exact (inv_le_comm₀ hr (zero_lt_one.trans hc1)).2 (by linarith)
    · show ‖Leg.snd v‖ ≤ d
      rw [hvdef, Leg.snd_pairEquiv, norm_mul, norm_zpow, hu1, one_zpow, mul_one]
      exact hw
    · rw [PantsCentre.x_smul, A.x_map hv, hcd, PantsEnd.point_coord]
    · rw [PantsCentre.fibre_smul, A.fibre_map hv, hline]
    · rw [PantsCentre.root_smul, A.root_map hv, rootsOfUnity.coe_mkOfPowEq,
        div_mul_cancel₀ _ (A.root_ne_zero hv)]

/-- **The translates of a bounded part are closed.** -/
theorem isClosed_map_image (c : ℝ) :
    IsClosed (⋃ g : rootsOfUnity n ℂ, (fun v => g • A.map v) ''
      (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ c ∧ ‖Leg.snd v‖ ≤ c})) := by
  rw [A.iUnion_smul_map_image c c]
  by_cases hc : 1 < c
  · have h1 : Continuous fun p : PantsCentre n a b => e.coord p.x :=
      continuous_iff_continuousAt.2 fun p =>
        ContinuousAt.comp' (e.continuousAt_coord p.x_ne_zero) PantsCentre.continuous_x.continuousAt
    simpa only [hc, true_and, Set.ofPred_and] using
      (isClosed_le h1.norm continuous_const).inter
        (isClosed_le PantsCentre.continuous_fibre.norm continuous_const)
  · simp [hc]

/-- The arm is continuous on the region. -/
theorem continuousOn_map : ContinuousOn A.map Leg.region := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.2 ?_
  have e₁ : (Subtype.val ∘ Leg.region.domRestrict A.map) = fun z : Leg.region =>
      (pairEquiv (e.point (A.discCoord z), A.lineCoord z), A.root z) := funext fun z => by
    show (A.map z).1 = _
    simp only [map, dif_pos z.2]
    rfl
  rw [e₁]
  refine Continuous.prodMk (pairEquiv.continuous.comp (Continuous.prodMk ?_ ?_)) ?_ <;>
    refine continuous_iff_continuousAt.2 fun z => ?_
  · exact ContinuousAt.comp' (e.contDiffAt_point (A.discCoord_ne_zero z.2)).continuousAt
      ((A.contDiffAt_discCoord z.2).continuousAt.comp continuousAt_subtype_val)
  · exact (A.contDiffAt_lineCoord z.2).continuousAt.comp continuousAt_subtype_val
  · have hd : ContinuousAt (fun z : Leg.region => Leg.unit (z : EuclideanSpace ℝ (Fin 4))) z :=
      (Leg.contDiffAt_unit z.2).continuousAt.comp continuousAt_subtype_val
    have hr : ContinuousAt
        (fun z : Leg.region => discRadius (z : EuclideanSpace ℝ (Fin 4))) z :=
      (continuousAt_const.sub (((Leg.contDiff_fst.continuous.comp
        continuous_subtype_val).norm).continuousAt.inv₀
        (norm_ne_zero_iff.2 (Leg.fst_ne_zero z.2)))).div_const _
    refine ((hd.zpow₀ A.exponent (.inl (Leg.unit_ne_zero z.2))).mul
      (((continuousAt_const.mul (continuous_ofReal.continuousAt.comp
        (hr.log (discRadius_mem z.2).1.ne'))).div_const _).cexp)).mul ?_
    exact ContinuousAt.comp' (e.continuousAt_rest ((A.norm_discCoord_lt z.2).trans (by norm_num)))
      ((A.contDiffAt_discCoord z.2).continuousAt.comp continuousAt_subtype_val)

/-- The projection of the arm. -/
theorem proj_map_eventuallyEq (hv : v ∈ Leg.region) :
    PantsCentre.proj ∘ A.map =ᶠ[𝓝 v]
      fun z => pairEquiv (e.point (A.discCoord z), A.lineCoord z) := by
  filter_upwards [Leg.isOpen_region.mem_nhds hv] with z hz
  simp [map, hz]

/-- The arm is smooth on the region. -/
theorem contMDiffAt_map (hv : v ∈ Leg.region) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ A.map v := by
  refine PantsCentre.contMDiffAt_of_comp_proj
    (A.continuousOn_map.continuousAt (Leg.isOpen_region.mem_nhds hv)) ?_
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (A.proj_map_eventuallyEq hv)
  exact (pairEquiv.contDiff.contDiffAt.comp v (ContDiffAt.prodMk
    ((e.contDiffAt_point (A.discCoord_ne_zero hv)).comp v (A.contDiffAt_discCoord hv))
    (A.contDiffAt_lineCoord hv))).contMDiffAt

end PantsArm

end CassonGordon
