/-
Sectors pulled back along a collapse of the padding.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.ActionLaws
import Canon.Lemmas.ConformalNet.ActionCoe
import Canon.Lemmas.ConformalNet.Dual.Padded
import Canon.Lemmas.ConformalNet.Gluing
import Canon.Lemmas.ConformalNet.OrientedTensor

/-!
# Sectors pulled back along a collapse

A collapse of the padding is an increasing diffeomorphism of the line that is the identity at the
colour change and removes the two segments put in beyond distance `1`. Through it a sector from
`D` to `E` becomes one from `D` padded to `E`: the intervals around the upper point are read by the
collapse, those of one colour by its translates, and near the lower point it is the identity.

## Main definitions

* `ConformalNet.IsPadCollapse`: collapses of the padding.
* `ConformalNet.IsPadCollapse.below`: a collapse in the coordinate of the lower point.
* `ConformalNet.Sector.collapsed`: the pulled back sector.

## Main results

* `ConformalNet.Sector.collapsed_upper`: the action around the upper point, in a bigger interval.
* `ConformalNet.Sector.collapsed_lower_standard`: the lower half acts as before.
-/

open VonNeumannAlgebra Set
open scoped ContDiff Topology NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar actionCoe

/-- A collapse of the segment put in by padding with `a` and `b`. -/
structure IsPadCollapse (a b : ℝ≥0) (c : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ c
  /-- Its derivative is positive. -/
  deriv_pos : ∀ x, 0 < deriv c x
  /-- It is the identity at the colour change. -/
  eq_self_near : ∃ ε > (0 : ℝ), ∀ x : ℝ, |x| < ε → c x = x
  /-- Beyond `-1` it removes the white segment. -/
  apply_of_le : ∀ x : ℝ, x ≤ -1 - (a : ℝ) → c x = x + a
  /-- Beyond `1` it removes the black segment. -/
  apply_of_ge : ∀ x : ℝ, 1 + (b : ℝ) ≤ x → c x = x - b

namespace IsPadCollapse

open BiInterval

variable {a b : ℝ≥0} {c : ℝ → ℝ} (hc : IsPadCollapse a b c) {I : BiInterval} {J : Interval}

include hc in
/-- A collapse is increasing. -/
theorem strictMono : StrictMono c :=
  strictMono_of_deriv_pos hc.deriv_pos

include hc in
/-- A collapse fixes the colour change. -/
theorem apply_zero : c 0 = 0 := by
  obtain ⟨ε, hε, h⟩ := hc.eq_self_near
  exact h 0 (by simpa using hε)

include hc in
/-- Points of the white half go to the white half. -/
theorem mem_white {t : ℝ} (h₁ : -2 < t) (h₂ : t < 0) : -2 < c (t - a) ∧ c (t - a) < 0 := by
  have e := hc.apply_of_le (-2 - a) (by linarith)
  refine ⟨?_, ?_⟩
  · linarith [hc.strictMono (show -2 - (a : ℝ) < t - a by linarith)]
  · linarith [hc.strictMono (show t - (a : ℝ) < 0 by linarith [a.coe_nonneg]), hc.apply_zero]

include hc in
/-- Points of the black half go to the black half. -/
theorem mem_black {t : ℝ} (h₁ : 0 < t) (h₂ : t < 2) : 0 < c (t + b) ∧ c (t + b) < 2 := by
  have e := hc.apply_of_ge (2 + b) (by linarith)
  refine ⟨?_, ?_⟩
  · linarith [hc.strictMono (show 0 < t + (b : ℝ) by linarith [b.coe_nonneg]), hc.apply_zero]
  · linarith [hc.strictMono (show t + (b : ℝ) < 2 + b by linarith)]

variable (a b c) in
/-- A collapse in the coordinate of the lower defect point. -/
def below (s : ℝ) : ℝ := if s ≤ 0 then -2 - c (-2 - s - a) else 2 - c (2 - s + b)

/-- The lower reading on the white side. -/
theorem below_of_nonpos {s : ℝ} (h : s ≤ 0) : below a b c s = -2 - c (-2 - s - a) :=
  if_pos h

include hc in
/-- The lower reading on the black side. -/
theorem below_of_nonneg {s : ℝ} (h : 0 ≤ s) : below a b c s = 2 - c (2 - s + b) := by
  rcases h.lt_or_eq with h | rfl
  · exact if_neg (not_le.2 h)
  · rw [below, if_pos le_rfl, hc.apply_of_le _ (by linarith), hc.apply_of_ge _ (by linarith)]
    ring

include hc in
/-- The lower reading is the identity on the half circle around the lower point. -/
theorem below_eq_self {s : ℝ} (h : |s| ≤ 1) : below a b c s = s := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rcases le_or_gt s 0 with h0 | h0
  · rw [IsPadCollapse.below_of_nonpos h0, hc.apply_of_le _ (by linarith)]
    ring
  · rw [hc.below_of_nonneg h0.le, hc.apply_of_ge _ (by linarith)]
    ring

include hc in
/-- The lower reading is smooth with positive derivative. -/
theorem contDiffAt_below (s : ℝ) :
    ContDiffAt ℝ ∞ (below a b c) s ∧ 0 < deriv (below a b c) s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · have he : below a b c =ᶠ[𝓝 s] fun s => -2 - c (-2 - a - s) := by
      filter_upwards [eventually_lt_nhds h] with t ht
      rw [IsPadCollapse.below_of_nonpos ht.le, sub_right_comm]
    refine ⟨((contDiff_const.sub (hc.contDiff.comp
      (contDiff_const.sub contDiff_id))).contDiffAt).congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq, deriv_const_sub, deriv_comp_const_sub]
    linarith [hc.deriv_pos (-2 - a - s)]
  · have he : below a b c =ᶠ[𝓝 (0 : ℝ)] fun s => s := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      exact hc.below_eq_self (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ht))
    refine ⟨contDiffAt_id.congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq, deriv_id'']
    exact one_pos
  · have he : below a b c =ᶠ[𝓝 s] fun s => 2 - c (2 + b - s) := by
      filter_upwards [eventually_gt_nhds h] with t ht
      rw [hc.below_of_nonneg ht.le, add_sub_right_comm]
    refine ⟨((contDiff_const.sub (hc.contDiff.comp
      (contDiff_const.sub contDiff_id))).contDiffAt).congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq, deriv_const_sub, deriv_comp_const_sub]
    linarith [hc.deriv_pos (2 + b - s)]

include hc in
/-- The lower reading is increasing. -/
theorem strictMono_below : StrictMono (below a b c) :=
  strictMono_of_deriv_pos fun s => (hc.contDiffAt_below s).2

/-- The collapsed interval around the upper defect point. -/
def upperTo (I : BiInterval) : BiInterval where
  lo := c (I.lo - a)
  hi := c (I.hi + b)
  lt := hc.strictMono (by linarith [I.lt, a.coe_nonneg, b.coe_nonneg])
  white_part := lt_of_lt_of_eq
    (hc.strictMono (show I.lo - a < 0 by linarith [I.lo_neg, a.coe_nonneg])) hc.apply_zero
  black_part := lt_of_eq_of_lt hc.apply_zero.symm
    (hc.strictMono (show 0 < I.hi + b by linarith [I.hi_pos, b.coe_nonneg]))
  positive := I.positive

/-- The collapse around the upper defect point. -/
def upperEmb (I : BiInterval) : Emb (I.pad a b) (hc.upperTo I) where
  toFun x := ⟨c x, hc.strictMono.monotone x.2.1, hc.strictMono.monotone x.2.2⟩
  exists_extension := ⟨c, hc.contDiff, fun x => ⟨rfl, (hc.deriv_pos x).ne'⟩⟩
  colours := by
    obtain ⟨ε, hε, h⟩ := hc.eq_self_near
    exact ⟨ε, hε, fun x hx => h x hx⟩

/-- The collapsed interval around the lower defect point. -/
def lowerTo (I : BiInterval) : BiInterval where
  lo := below a b c I.lo
  hi := below a b c I.hi
  lt := hc.strictMono_below I.lt
  white_part := lt_of_lt_of_eq (hc.strictMono_below I.lo_neg) (hc.below_eq_self (by norm_num))
  black_part := lt_of_eq_of_lt (hc.below_eq_self (by norm_num)).symm (hc.strictMono_below I.hi_pos)
  positive := I.positive

/-- The collapse around the lower defect point. -/
def lowerEmb (I : BiInterval) : Emb I (hc.lowerTo I) where
  toFun x := ⟨below a b c x, hc.strictMono_below.monotone x.2.1,
    hc.strictMono_below.monotone x.2.2⟩
  exists_extension := ⟨below a b c,
    contDiff_iff_contDiffAt.2 fun s => (hc.contDiffAt_below s).1,
    fun x => ⟨rfl, (hc.contDiffAt_below x).2.ne'⟩⟩
  colours := ⟨1, one_pos, fun _ hx => hc.below_eq_self hx.le⟩

/-- The collapsed white interval. -/
def whiteTo (J : Interval) : Interval :=
  ⟨c (J.lo - a), c (J.hi - a), hc.strictMono (sub_lt_sub_right J.lt _)⟩

/-- The collapse of a white interval. -/
def whiteEmb (J : Interval) : Interval.Emb J (hc.whiteTo J) :=
  Interval.Emb.ofFun (fun t => c (t - a)) (hc.contDiff.comp (contDiff_id.sub contDiff_const))
    (fun t _ => by rw [deriv_comp_sub_const]; exact (hc.deriv_pos _).ne')
    fun _ ht => ⟨hc.strictMono.monotone (sub_le_sub_right ht.1 _),
      hc.strictMono.monotone (sub_le_sub_right ht.2 _)⟩

/-- The collapse of a white interval is increasing. -/
theorem isPreserving_whiteEmb (J : Interval) : (hc.whiteEmb J).IsPreserving :=
  fun s t h => show c ((s : ℝ) - a) < c ((t : ℝ) - a) from
    hc.strictMono (sub_lt_sub_right (show (s : ℝ) < t from h) _)

/-- The collapsed black interval. -/
def blackTo (J : Interval) : Interval :=
  ⟨c (J.lo + b), c (J.hi + b), hc.strictMono ((add_lt_add_iff_right _).2 J.lt)⟩

/-- The collapse of a black interval. -/
def blackEmb (J : Interval) : Interval.Emb J (hc.blackTo J) :=
  Interval.Emb.ofFun (fun t => c (t + b)) (hc.contDiff.comp (contDiff_id.add contDiff_const))
    (fun t _ => by rw [deriv_comp_add_const]; exact (hc.deriv_pos _).ne')
    fun _ ht => ⟨hc.strictMono.monotone ((add_le_add_iff_right _).2 ht.1),
      hc.strictMono.monotone ((add_le_add_iff_right _).2 ht.2)⟩

/-- The collapse of a black interval is increasing. -/
theorem isPreserving_blackEmb (J : Interval) : (hc.blackEmb J).IsPreserving :=
  fun s t h => show c ((s : ℝ) + b) < c ((t : ℝ) + b) from
    hc.strictMono ((add_lt_add_iff_right _).2 (show (s : ℝ) < t from h))

/-- A collapse carries the padded standard interval onto the standard one. -/
def standardEmb : Emb (standard.pad a b) standard where
  toFun x := ⟨c x,
    show -1 ≤ c x by
      linarith [hc.apply_of_le (-1 - a) le_rfl,
        hc.strictMono.monotone (show -1 - (a : ℝ) ≤ x from x.2.1)],
    show c x ≤ 1 by
      linarith [hc.apply_of_ge (1 + b) le_rfl,
        hc.strictMono.monotone (show (x : ℝ) ≤ 1 + b from x.2.2)]⟩
  exists_extension := ⟨c, hc.contDiff, fun x => ⟨rfl, (hc.deriv_pos x).ne'⟩⟩
  colours := (hc.upperEmb standard).eq_self_near

/-- The collapsed interval of an upper one is upper. -/
theorem isUpper_upperTo (h : I.IsUpper) : (hc.upperTo I).IsUpper :=
  ⟨h.1, (hc.mem_white h.2.1 I.lo_neg).1, (hc.mem_black I.hi_pos h.2.2).2⟩

/-- The collapsed interval of a lower one is lower. -/
theorem isLower_lowerTo (h : I.IsLower) : (hc.lowerTo I).IsLower := by
  refine ⟨h.1, ?_, ?_⟩
  · show -2 < below a b c I.lo
    rw [IsPadCollapse.below_of_nonpos I.lo_neg.le]
    linarith [(hc.mem_white (t := -2 - I.lo) (by linarith [I.lo_neg]) (by linarith [h.2.1])).2]
  · show below a b c I.hi < 2
    rw [hc.below_of_nonneg I.hi_pos.le]
    linarith [(hc.mem_black (t := 2 - I.hi) (by linarith [h.2.2]) (by linarith [I.hi_pos])).1]

/-- The collapsed interval of a white one is white. -/
theorem isWhite_whiteTo (h : J.IsWhite) : (hc.whiteTo J).IsWhite :=
  ⟨(hc.mem_white h.1 (J.lt.trans h.2)).1, (hc.mem_white (h.1.trans J.lt) h.2).2⟩

/-- The collapsed interval of a black one is black. -/
theorem isBlack_blackTo (h : J.IsBlack) : (hc.blackTo J).IsBlack :=
  ⟨(hc.mem_black h.1 (J.lt.trans h.2)).1, (hc.mem_black (h.1.trans J.lt) h.2).2⟩

end IsPadCollapse

namespace Sector

variable {A B : Net} {D E : BicolouredNet A B} (H : Sector D E)

open BiInterval

/-- An upper action depends only on the values of an embedding. -/
theorem upper_map_congr {M I K : BiInterval} (hI : I.IsUpper) (hK : K.IsUpper)
    (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi) (f : Emb M I) (g : Emb M K)
    (h : ∀ x, (g.toFun x : ℝ) = f.toFun x) (x : (D.alg M).Elements) :
    H.upper K hK (D.map g x) = H.upper I hI (D.map f x) :=
  (congrArg (H.upper K hK) ((D.map_comp (Emb.incl h₁ h₂) f x).symm.trans
    (congrArg (fun e => D.map e x) (Emb.ext (funext fun t => Subtype.ext (h t).symm))))).symm.trans
    (H.upper_incl hI hK h₁ h₂ (D.map f x))

/-- A lower action depends only on the values of an embedding. -/
theorem lower_map_congr {M I K : BiInterval} (hI : I.IsLower) (hK : K.IsLower)
    (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi) (f : Emb M I) (g : Emb M K)
    (h : ∀ x, (g.toFun x : ℝ) = f.toFun x) (x : (E.alg M).Elements) :
    H.lower K hK (E.map g x) = H.lower I hI (E.map f x) :=
  (congrArg (H.lower K hK) ((E.map_comp (Emb.incl h₁ h₂) f x).symm.trans
    (congrArg (fun e => E.map e x) (Emb.ext (funext fun t => Subtype.ext (h t).symm))))).symm.trans
    (H.lower_incl hI hK h₁ h₂ (E.map f x))

variable {a b : ℝ≥0} {c : ℝ → ℝ} (hc : IsPadCollapse a b c)

/-- **A sector read through a collapse.** -/
def collapsed : Sector (D.padded a b) E where
  space := H.space
  white J h := compHom (H.white _ (hc.isWhite_whiteTo h)) (A.map (hc.whiteEmb J))
    (A.isOrientedHom _) (hc.isPreserving_whiteEmb J)
  black J h := compHom (H.black _ (hc.isBlack_blackTo h)) (B.map (hc.blackEmb J))
    (B.isOrientedHom _) (hc.isPreserving_blackEmb J)
  upper I h := compHom (H.upper _ (hc.isUpper_upperTo h)) (D.map (hc.upperEmb I))
    (D.map_oriented _) rfl
  lower I h := compHom (H.lower _ (hc.isLower_lowerTo h)) (E.map (hc.lowerEmb I))
    (E.map_oriented _) rfl
  white_normal _ _ := IsNormalAction.compHom (H.white_normal _ _) _ _
  black_normal _ _ := IsNormalAction.compHom (H.black_normal _ _) _ _
  upper_normal _ _ := IsNormalAction.compHom (H.upper_normal _ _) _ _
  lower_normal _ _ := IsNormalAction.compHom (H.lower_normal _ _) _ _
  white_incl {J K} hJ hK h₁ h₂ := by
    refine RestrictsTo.compHom (H.white_incl (hc.isWhite_whiteTo hJ) (hc.isWhite_whiteTo hK)
      (hc.strictMono.monotone (sub_le_sub_right h₁ _))
      (hc.strictMono.monotone (sub_le_sub_right h₂ _))) _ _ _ _ fun x => ?_
    rw [← A.map_comp, ← A.map_comp]
    rfl
  black_incl {J K} hJ hK h₁ h₂ := by
    refine RestrictsTo.compHom (H.black_incl (hc.isBlack_blackTo hJ) (hc.isBlack_blackTo hK)
      (hc.strictMono.monotone ((add_le_add_iff_right _).2 h₁))
      (hc.strictMono.monotone ((add_le_add_iff_right _).2 h₂))) _ _ _ _ fun x => ?_
    rw [← B.map_comp, ← B.map_comp]
    rfl
  upper_incl {I K} hI hK h₁ h₂ := by
    refine RestrictsTo.compHom (H.upper_incl (hc.isUpper_upperTo hI) (hc.isUpper_upperTo hK)
      (hc.strictMono.monotone (sub_le_sub_right h₁ _))
      (hc.strictMono.monotone ((add_le_add_iff_right _).2 h₂))) _ _ _ _ fun x => ?_
    refine (D.map_comp (hc.upperEmb K) ((Emb.incl h₁ h₂).pad a b) x).symm.trans
      (Eq.trans ?_ (D.map_comp _ (hc.upperEmb I) x))
    refine congrArg (fun g => D.map g x) (Emb.ext (funext fun t => Subtype.ext ?_))
    refine congrArg c ?_
    show ite _ _ _ = (t : ℝ)
    change (if (t : ℝ) ≤ -(a : ℝ) then unpad a b t - a
      else if (t : ℝ) ≤ b then (t : ℝ) else unpad a b t + b) = t
    unfold unpad
    split_ifs <;> ring
  lower_incl {I K} hI hK h₁ h₂ := by
    refine RestrictsTo.compHom (H.lower_incl (hc.isLower_lowerTo hI) (hc.isLower_lowerTo hK)
      (hc.strictMono_below.monotone h₁) (hc.strictMono_below.monotone h₂)) _ _ _ _ fun x => ?_
    rw [← E.map_comp, ← E.map_comp]
    rfl
  upper_white {J I} hJ hI h := by
    refine RestrictsTo.compHom (H.upper_white (hc.isWhite_whiteTo hJ) (hc.isUpper_upperTo hI)
      (show c (I.lo - a) ≤ c (J.lo - a) from hc.strictMono.monotone (sub_le_sub_right h _)))
      _ _ _ _ fun x => ?_
    rw [← D.white_comp]
    exact (D.map_white _ _ x).symm
  upper_black {J I} hJ hI h := by
    refine RestrictsTo.compHom (H.upper_black (hc.isBlack_blackTo hJ) (hc.isUpper_upperTo hI)
      (show c (J.hi + b) ≤ c (I.hi + b) from
        hc.strictMono.monotone ((add_le_add_iff_right _).2 h))) _ _ _ _ fun x => ?_
    rw [← D.black_comp]
    exact (D.map_black _ _ x).symm
  lower_white {J I} hJ hI h := by
    have e : ∀ t : ℝ, t ∈ J.carrier → IsPadCollapse.below a b c (-2 - t) = -2 - c (t - a) :=
      fun t ht => by rw [IsPadCollapse.below_of_nonpos (by linarith [ht.1, hJ.1]), sub_sub_cancel]
    refine RestrictsTo.compHom (H.lower_white (hc.isWhite_whiteTo hJ) (hc.isLower_lowerTo hI)
      (show IsPadCollapse.below a b c I.lo ≤ -2 - c (J.hi - a) from
        e J.hi J.hi_mem ▸ hc.strictMono_below.monotone h)) _ _ _ _ fun x => ?_
    rw [← E.map_white, ← E.white_comp]
    exact congrArg (fun g => E.white g x) (WhiteEmb.ext (funext fun t => Subtype.ext (e t t.2)))
  lower_black {J I} hJ hI h := by
    have e : ∀ t : ℝ, t ∈ J.carrier → IsPadCollapse.below a b c (2 - t) = 2 - c (t + b) :=
      fun t ht => by rw [hc.below_of_nonneg (by linarith [ht.2, hJ.2]), sub_sub_cancel]
    refine RestrictsTo.compHom (H.lower_black (hc.isBlack_blackTo hJ) (hc.isLower_lowerTo hI)
      (show 2 - c (J.lo + b) ≤ IsPadCollapse.below a b c I.hi from
        e J.lo J.lo_mem ▸ hc.strictMono_below.monotone h)) _ _ _ _ fun x => ?_
    rw [← E.map_black, ← E.black_comp]
    exact congrArg (fun g => E.black g x) (BlackEmb.ext (funext fun t => Subtype.ext (e t t.2)))
  white_white_comm hJ hK h :=
    ActionsCommute.compHom (H.white_white_comm (hc.isWhite_whiteTo hJ) (hc.isWhite_whiteTo hK)
      (hc.strictMono.monotone (sub_le_sub_right h _))) _ _ _ _
  black_black_comm hJ hK h :=
    ActionsCommute.compHom (H.black_black_comm (hc.isBlack_blackTo hJ) (hc.isBlack_blackTo hK)
      (hc.strictMono.monotone ((add_le_add_iff_right _).2 h))) _ _ _ _
  white_black_comm hJ hK :=
    ActionsCommute.compHom (H.white_black_comm (hc.isWhite_whiteTo hJ) (hc.isBlack_blackTo hK))
      _ _ _ _
  white_upper_comm hJ hI h :=
    ActionsCommute.compHom (H.white_upper_comm (hc.isWhite_whiteTo hJ) (hc.isUpper_upperTo hI)
      (hc.strictMono.monotone (sub_le_sub_right h _))) _ _ _ _
  black_upper_comm hJ hI h :=
    ActionsCommute.compHom (H.black_upper_comm (hc.isBlack_blackTo hJ) (hc.isUpper_upperTo hI)
      (hc.strictMono.monotone ((add_le_add_iff_right _).2 h))) _ _ _ _
  white_lower_comm {J I} hJ hI h := by
    refine ActionsCommute.compHom (H.white_lower_comm (hc.isWhite_whiteTo hJ)
      (hc.isLower_lowerTo hI) ?_) _ _ _ _
    have h' := hc.strictMono_below.monotone h
    rw [IsPadCollapse.below_of_nonpos (by linarith [hJ.1]), sub_sub_cancel] at h'
    exact h'
  black_lower_comm {J I} hJ hI h := by
    refine ActionsCommute.compHom (H.black_lower_comm (hc.isBlack_blackTo hJ)
      (hc.isLower_lowerTo hI) ?_) _ _ _ _
    have h' := hc.strictMono_below.monotone h
    rw [hc.below_of_nonneg (s := 2 - J.hi) (by linarith [hJ.2]), sub_sub_cancel] at h'
    exact h'
  upper_lower_comm {I K} hI hK h₁ h₂ := by
    have h₁' := hc.strictMono_below.monotone (show K.hi ≤ 2 - I.hi by linarith)
    rw [hc.below_of_nonneg (s := 2 - I.hi) (by linarith [hI.2.2]), sub_sub_cancel] at h₁'
    have h₂' := hc.strictMono_below.monotone (show -2 - I.lo ≤ K.lo by linarith)
    rw [IsPadCollapse.below_of_nonpos (by linarith [hI.2.1]), sub_sub_cancel] at h₂'
    refine ActionsCommute.compHom (H.upper_lower_comm (hc.isUpper_upperTo hI)
      (hc.isLower_lowerTo hK) ?_ ?_) _ _ _ _
    · show c (I.hi + b) + IsPadCollapse.below a b c K.hi ≤ 2
      linarith
    · show -2 ≤ c (I.lo - a) + IsPadCollapse.below a b c K.lo
      linarith

/-- The action around the upper point, read in an interval that holds the collapsed one. -/
theorem collapsed_upper {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsUpper)
    (f : Emb (I.pad a b) K) (hf : ∀ x, (f.toFun x : ℝ) = c x)
    (x : (D.alg (I.pad a b)).Elements) :
    (H.collapsed hc).upper I hI x = H.upper K hK (D.map f x) := by
  have hlo := (f.toFun ⟨I.lo - a, (I.pad a b).toInterval.lo_mem⟩).2.1
  have hhi := (f.toFun ⟨I.hi + b, (I.pad a b).toInterval.hi_mem⟩).2.2
  rw [hf] at hlo hhi
  exact (H.upper_map_congr (hc.isUpper_upperTo hI) hK hlo hhi (hc.upperEmb I) f hf x).symm

/-- The lower half acts as before. -/
theorem collapsed_lower_standard (x : (E.alg standard.reverse).Elements) :
    (H.collapsed hc).lower _ isLower_standard_reverse x =
      H.lower _ isLower_standard_reverse x := by
  have e : ∀ t : ℝ, |t| ≤ 1 → IsPadCollapse.below a b c t = t := fun t => hc.below_eq_self
  conv_rhs => rw [← E.map_id standard.reverse x]
  refine (H.lower_map_congr (hc.isLower_lowerTo isLower_standard_reverse) isLower_standard_reverse
    (e (-1) (by norm_num)).ge (e 1 (by norm_num)).le
    (hc.lowerEmb standard.reverse) (Emb.id _) (fun t => (e t ?_).symm) x).symm
  exact abs_le.2 ⟨t.2.1, t.2.2⟩

end Sector

end ConformalNet
