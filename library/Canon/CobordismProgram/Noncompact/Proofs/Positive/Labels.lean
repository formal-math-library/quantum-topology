import Canon.CobordismProgram.Noncompact.Proofs.Positive.Frames
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Labels adapted by changing labels alone

At a minimum, saddle or birth of indices zero and one, a covector is an adapting label when it is
adapted and the data stay of one of these kinds as the label moves straight to it.  Such covectors
form a nonempty convex set which is open in the point, so a partition of unity gives labels adapted
over a closed set of parameters and joined to the given ones through the three kinds of data.

## Main definitions

* `CobordismProgram.Noncompact.IsAdapting`: adapting labels.

## Main results

* `CobordismProgram.Noncompact.exists_isAdapting`, `convex_isAdapting`,
  `isOpenCondition_isAdapting`.
* `CobordismProgram.Noncompact.exists_adaptedLabels`: the deformation of labels.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (value)
open scoped Topology unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Noncompact

/-- The label is adapted and is joined to the given one through minima, saddles and births of
indices zero and one. -/
def IsAdapting (l : ℝ × ℝ) (J : CriticalData) : Prop :=
  IsLabelled { J with label := l } ∧
    ∀ r ∈ Icc (0 : ℝ) 1, IsBirthData { J with label := (1 - r) • J.label + r • l }

/-- The jet with another label. -/
def setLabel (z : CriticalJet) (l : ℝ × ℝ) : CriticalJet :=
  (z.1, z.2.1, z.2.2.1, l)

section Algebra

variable {z : CriticalJet}

/-- A vector without cross product with a nonzero one is a multiple of it. -/
theorem exists_eq_smul_of_cross_eq_zero {E w : ℝ × ℝ} (hE : E ≠ 0)
    (h : E.1 * w.2 - E.2 * w.1 = 0) : ∃ t : ℝ, w = t • E := by
  by_cases h₁ : E.1 = 0
  · have h₂ : E.2 ≠ 0 := fun h₂ ↦ hE (Prod.ext h₁ h₂)
    refine ⟨w.2 / E.2, Prod.ext ?_ ?_⟩
    · rw [h₁, zero_mul, zero_sub, neg_eq_zero] at h
      simp [h₁, (mul_eq_zero.1 h).resolve_left h₂]
    · simp [h₂]
  · refine ⟨w.1 / E.1, Prod.ext ?_ ?_⟩
    · simp [h₁]
    · show w.2 = w.1 / E.1 * E.2
      field_simp
      linarith

/-- A positive definite Hessian makes a minimum with every label. -/
theorem isBirthData_of_posDef (hz : ∀ v w, z.1 v w = z.1 w v) (hp : ∀ w ≠ 0, 0 < z.1 w w)
    (l : ℝ × ℝ) : IsBirthData (ofJet (setLabel z l)) := by
  have ha : 0 < (ofJet (setLabel z l)).hessVV := hp (0, 1) (by simp)
  refine .inl ⟨ha, ?_⟩
  set J := ofJet (setLabel z l)
  have h := hp J.normalVector fun h0 ↦ ha.ne' (congrArg Prod.fst h0)
  have e : z.1 J.normalVector J.normalVector = J.hessVV * J.det :=
    (ofJet_hessian_eq (z := setLabel z l) hz _ _).trans (by
      simp only [CriticalData.normalVector, CriticalData.det, J]
      ring)
  exact (mul_pos_iff_of_pos_left ha).1 (e ▸ h)

/-- **The test vector of the three kinds.** Unless the Hessian is positive definite, a nonzero
vector on which it is not positive decides by the sign of a label there whether the data are of
the three kinds. -/
theorem exists_birthTest (hz : ∀ v w, z.1 v w = z.1 w v) (h : IsBirthData (ofJet z)) :
    (∀ w ≠ 0, 0 < z.1 w w) ∨ ∃ n ≠ (0 : ℝ × ℝ), z.1 n n ≤ 0 ∧ ∀ l,
      (IsBirthData (ofJet (setLabel z l)) → labelValue l n ≠ 0) ∧
        (0 < labelValue (ofJet z).label n * labelValue l n →
          IsBirthData (ofJet (setLabel z l))) := by
  set a := (ofJet z).hessVV
  set q := (ofJet z).hessXV
  set c := (ofJet z).hessXX
  have hH := ofJet_hessian_eq hz
  have hN : ∀ l, labelValue l (ofJet z).normalVector = (ofJet (setLabel z l)).normalLabel :=
    fun l ↦ by
      show l.1 * a + l.2 * -q = a * l.1 - q * l.2
      ring
  have hv : ∀ l : ℝ × ℝ, labelValue l (0, 1) = l.2 := fun l ↦ by simp [labelValue]
  have hu : z.1 (ofJet z).normalVector (ofJet z).normalVector = a * (ofJet z).det :=
    (hH _ _).trans (by
      simp only [CriticalData.normalVector, CriticalData.det]
      ring)
  rcases lt_trichotomy (ofJet z).det 0 with hd | hd | hd
  · rcases le_or_gt a 0 with ha | ha
    · refine .inr ⟨(0, 1), by simp, ha, fun l ↦ ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩⟩
      · rw [hv]
        rcases hl with ⟨-, h'⟩ | ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ | ⟨h', -⟩
        exacts [absurd hd h'.not_gt, h', absurd h' ha.not_gt, absurd h' hd.ne]
      · rw [hv, hv] at hl
        exact .inr (.inl ⟨hd, .inl ⟨ha, (right_ne_zero_of_mul hl.ne' :)⟩⟩)
    · refine .inr ⟨(ofJet z).normalVector, fun h0 ↦ ha.ne' (congrArg Prod.fst h0),
        hu ▸ (mul_neg_of_pos_of_neg ha hd).le, fun l ↦ ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩⟩
      · rw [hN]
        rcases hl with ⟨-, h'⟩ | ⟨-, ⟨h', -⟩ | ⟨-, h'⟩⟩ | ⟨h', -⟩
        exacts [absurd hd h'.not_gt, absurd ha h'.not_gt, h', absurd h' hd.ne]
      · rw [hN, hN] at hl
        exact .inr (.inl ⟨hd, .inr ⟨ha, (right_ne_zero_of_mul hl.ne' :)⟩⟩)
  · rcases h with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, ⟨ha, hb⟩ | ⟨ha, hc, hb⟩⟩
    · exact absurd hd h'.ne'
    · exact absurd hd h'.ne
    · refine .inr ⟨(ofJet z).normalVector, fun h0 ↦ ha.ne' (congrArg Prod.fst h0),
        (hu.trans (by rw [hd, mul_zero])).le, fun l ↦ ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩⟩
      · rw [hN]
        rcases hl with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩
        exacts [absurd hd h'.ne', absurd hd h'.ne, left_ne_zero_of_mul h'.ne', absurd h' ha.ne']
      · rw [hN, hN] at hl
        refine .inr (.inr ⟨hd, .inl ⟨ha, ?_⟩⟩)
        rcases mul_pos_iff.1 hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact mul_pos (pos_of_mul_pos_right hl h₁.le) h₂
        · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right hl h₁.le) h₂
    · refine .inr ⟨(0, 1), by simp, ha.le, fun l ↦ ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩⟩
      · rw [hv]
        rcases hl with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, -, h'⟩⟩
        exacts [absurd hd h'.ne', absurd hd h'.ne, absurd ha h'.ne', left_ne_zero_of_mul h'.ne']
      · rw [hv, hv] at hl
        refine .inr (.inr ⟨hd, .inr ⟨ha, hc, ?_⟩⟩)
        rcases mul_pos_iff.1 hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact mul_pos (pos_of_mul_pos_right hl h₁.le) h₂
        · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right hl h₁.le) h₂
  · refine .inl fun w hw ↦ ?_
    have ha : 0 < a := by
      rcases h with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      exacts [h', absurd hd h'.not_gt, absurd h' hd.ne']
    have hd' : 0 < a * c - q ^ 2 := hd
    show 0 < (ofJet z).hessian w w
    rw [hH]
    rcases eq_or_ne w.1 0 with hp | hp
    · have hq : w.2 ≠ 0 := fun hq ↦ hw (Prod.ext hp hq)
      rw [hp]
      have := mul_pos (mul_self_pos.2 hq) ha
      nlinarith
    · nlinarith [sq_nonneg (a * w.2 + q * w.1), mul_pos hd' (mul_self_pos.2 hp)]

/-- Data of the three kinds with a label positive on its kernel are adapted. -/
theorem isLabelled_of_isBirthData (hz : ∀ v w, z.1 v w = z.1 w v) (h : IsBirthData (ofJet z))
    (hp : ∀ w ≠ 0, labelValue (ofJet z).label w = 0 → 0 < z.1 w w) : IsLabelled (ofJet z) := by
  refine ⟨hp, fun w hw hk ↦ ?_⟩
  set a := (ofJet z).hessVV
  set q := (ofJet z).hessXV
  set c := (ofJet z).hessXX
  have hH := ofJet_hessian_eq hz
  have e₁ := hk (0, 1)
  have e₂ := hk (1, 0)
  rw [hH] at e₁ e₂
  simp only [mul_zero, mul_one, zero_add, add_zero, zero_mul] at e₁ e₂
  replace e₁ : w.1 * q + w.2 * a = 0 := e₁
  replace e₂ : w.1 * c + w.2 * q = 0 := e₂
  have hd : (ofJet z).det = 0 := by
    show a * c - q ^ 2 = 0
    by_contra hne
    refine hw (Prod.ext ((mul_eq_zero.1 (show w.1 * (a * c - q ^ 2) = 0 by
      linear_combination a * e₂ - q * e₁)).resolve_right hne) ?_)
    exact (mul_eq_zero.1 (show w.2 * (a * c - q ^ 2) = 0 by
      linear_combination c * e₁ - q * e₂)).resolve_right hne
  rcases h with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, ⟨ha, hb⟩ | ⟨ha, hc, hb⟩⟩
  · exact absurd hd h'.ne'
  · exact absurd hd h'.ne
  · have hw₁ : w.1 ≠ 0 := fun h₁ ↦ hw (Prod.ext h₁ (by
      rw [h₁, zero_mul, zero_add] at e₁
      exact (mul_eq_zero.1 e₁).resolve_right ha.ne'))
    have hwu : w = (w.1 / a) • (ofJet z).normalVector := by
      simp only [CriticalData.normalVector, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext (div_mul_cancel₀ _ ha.ne').symm ?_
      change w.2 = w.1 / a * -q
      rw [div_mul_eq_mul_div, eq_div_iff (ha.ne' : a ≠ 0)]
      linear_combination e₁
    have e : labelValue (ofJet z).label w * (ofJet z).cubic w =
        (w.1 / a) ^ 4 * ((ofJet z).normalLabel * (ofJet z).cubic (ofJet z).normalVector) := by
      conv_lhs => rw [hwu, (ofJet_smul z _ _).2]
      simp only [labelValue, CriticalData.normalVector, CriticalData.normalLabel, Prod.smul_mk,
        smul_eq_mul]
      ring
    rw [e]
    exact mul_pos (by positivity) hb
  · have hq : q = 0 := by
      have hd' : a * c - q ^ 2 = 0 := hd
      rw [show a = 0 from ha, zero_mul, zero_sub, neg_eq_zero] at hd'
      exact pow_eq_zero_iff two_ne_zero |>.1 hd'
    rw [hq, mul_zero, add_zero] at e₂
    have hw₁ : w.1 = 0 := (mul_eq_zero.1 e₂).resolve_right hc.ne'
    have hw₂ : w.2 ≠ 0 := fun h₂ ↦ hw (Prod.ext hw₁ h₂)
    have e : labelValue (ofJet z).label w * (ofJet z).cubic w =
        w.2 ^ 4 * ((ofJet z).label.2 * (ofJet z).cubic (0, 1)) := by
      rw [show w = w.2 • ((0 : ℝ), (1 : ℝ)) from Prod.ext (by simp [hw₁]) (by simp),
        (ofJet_smul z _ _).2]
      simp only [labelValue, Prod.smul_mk, smul_eq_mul]
      ring
    rw [e]
    exact mul_pos (by positivity) hb

/-- **There is an adapting label.** -/
theorem exists_isAdapting (hz : ∀ v w, z.1 v w = z.1 w v) (h : IsBirthData (ofJet z)) :
    ∃ l, IsAdapting l (ofJet z) := by
  rcases exists_birthTest hz h with hp | ⟨n, hn, hnn, htest⟩
  · exact ⟨0, isLabelled_of_isBirthData (z := setLabel z 0) hz (isBirthData_of_posDef hz hp 0)
      fun w hw _ ↦ hp w hw,
      fun r _ ↦ isBirthData_of_posDef hz hp ((1 - r) • (ofJet z).label + r • _)⟩
  · obtain ⟨E, hE : 0 < z.1 E E⟩ := hasPositiveDirection_of_isBirthData hz h
    have hE₀ : E ≠ 0 := fun h0 ↦ by simp [h0] at hE
    set X := E.1 * n.2 - E.2 * n.1 with hX
    have hX₀ : X ≠ 0 := fun h0 ↦ by
      obtain ⟨t, rfl⟩ := exists_eq_smul_of_cross_eq_zero hE₀ h0
      have ht : t ≠ 0 := fun ht ↦ hn (by simp [ht])
      simp only [map_smul, smul_apply, smul_eq_mul] at hnn
      nlinarith [mul_pos (mul_self_pos.2 ht) hE]
    set sg := labelValue (ofJet z).label n with hsgdef
    have hsg : sg ≠ 0 := (htest (ofJet z).label).1 h
    let l : ℝ × ℝ := (-(sg * X) * E.2, sg * X * E.1)
    have hl : ∀ w, labelValue l w = sg * X * (E.1 * w.2 - E.2 * w.1) := fun w ↦ by
      simp only [labelValue, l]
      ring
    have hseg : ∀ r ∈ Icc (0 : ℝ) 1,
        IsBirthData (ofJet (setLabel z ((1 - r) • (ofJet z).label + r • l))) := fun r hr ↦ by
      refine (htest _).2 ?_
      have e : labelValue ((1 - r) • (ofJet z).label + r • l) n =
          sg * ((1 - r) + r * X ^ 2) := by
        rw [show labelValue ((1 - r) • (ofJet z).label + r • l) n =
          (1 - r) * sg + r * labelValue l n by
            simp only [hsgdef, labelValue, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
              Prod.smul_snd, smul_eq_mul]
            ring, hl]
        ring
      rw [e, ← mul_assoc]
      refine mul_pos (mul_self_pos.2 hsg) ?_
      rcases hr.2.lt_or_eq with h1 | h1
      · nlinarith [mul_nonneg hr.1 (sq_nonneg X)]
      · rw [h1]
        simpa using (sq_pos_of_ne_zero hX₀)
    refine ⟨l, isLabelled_of_isBirthData (z := setLabel z l) hz ?_ fun w hw h0 ↦ ?_, hseg⟩
    · have := hseg 1 (right_mem_Icc.2 zero_le_one)
      simpa using this
    · change labelValue l w = 0 at h0
      rw [hl] at h0
      obtain ⟨t, rfl⟩ := exists_eq_smul_of_cross_eq_zero hE₀
        ((mul_eq_zero.1 h0).resolve_left (mul_ne_zero hsg hX₀))
      have ht : t ≠ 0 := fun ht ↦ hw (by simp [ht])
      show 0 < z.1 (t • E) (t • E)
      simp only [map_smul, smul_apply, smul_eq_mul]
      nlinarith [mul_pos (mul_self_pos.2 ht) hE]

/-- **Adapting labels form a convex set.** -/
theorem convex_isAdapting (hz : ∀ v w, z.1 v w = z.1 w v) :
    Convex ℝ {l | IsAdapting l (ofJet z)} := by
  rintro l₁ h₁ l₂ h₂ a b ha hb hab
  have h : IsBirthData (ofJet z) := by
    have e := h₁.2 0 (left_mem_Icc.2 zero_le_one)
    rwa [show (1 - 0 : ℝ) • (ofJet z).label + (0 : ℝ) • l₁ = (ofJet z).label by simp] at e
  have hlin : ∀ (s t : ℝ) (u v w : ℝ × ℝ),
      labelValue (s • u + t • v) w = s * labelValue u w + t * labelValue v w := fun s t u v w ↦ by
    simp only [labelValue, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hker : ∀ w ≠ 0, (∀ v, z.1 w v = 0) →
      0 < labelValue (a • l₁ + b • l₂) w * (ofJet z).cubic w := fun w hw hk ↦ by
    rw [hlin, add_mul, mul_assoc, mul_assoc]
    exact convex_Ioi (0 : ℝ) (h₁.1.kernel w hw hk) (h₂.1.kernel w hw hk) ha hb hab
  rcases exists_birthTest hz h with hp | ⟨n, hn, hnn, htest⟩
  · exact ⟨⟨fun w hw _ ↦ hp w hw, hker⟩,
      fun r _ ↦ isBirthData_of_posDef hz hp ((1 - r) • (ofJet z).label + r • _)⟩
  set sg := labelValue (ofJet z).label n with hsgdef
  have hsg : sg ≠ 0 := (htest (ofJet z).label).1 h
  have hsign : ∀ {l}, IsAdapting l (ofJet z) → 0 < sg * labelValue l n := fun {l} hl ↦ by
    by_contra hle
    rw [not_lt] at hle
    have hne : sg - labelValue l n ≠ 0 := fun h0 ↦ by
      rw [← sub_eq_zero.1 h0] at hle
      exact hsg (mul_self_eq_zero.1 (le_antisymm hle (mul_self_nonneg sg)))
    have hr : sg / (sg - labelValue l n) ∈ Icc (0 : ℝ) 1 := by
      have hsq := sq_pos_of_ne_zero hne
      rw [show sg / (sg - labelValue l n) =
        (sg * sg - sg * labelValue l n) / (sg - labelValue l n) ^ 2 by field_simp]
      exact ⟨div_nonneg (by nlinarith [mul_self_nonneg sg]) hsq.le,
        (div_le_one hsq).2 (by nlinarith [mul_self_nonneg (labelValue l n)])⟩
    refine (htest ((1 - sg / (sg - labelValue l n)) • (ofJet z).label +
      (sg / (sg - labelValue l n)) • l)).1 (hl.2 _ hr) ?_
    show labelValue _ n = 0
    rw [hlin, ← hsgdef]
    field_simp
    ring
  have hc : 0 < sg * labelValue (a • l₁ + b • l₂) n := by
    rw [hlin, show sg * (a * labelValue l₁ n + b * labelValue l₂ n) =
      a * (sg * labelValue l₁ n) + b * (sg * labelValue l₂ n) by ring]
    exact convex_Ioi (0 : ℝ) (hsign h₁) (hsign h₂) ha hb hab
  refine ⟨⟨fun w hw h0 ↦ ?_, hker⟩, fun r hr ↦
    (htest ((1 - r) • (ofJet z).label + r • (a • l₁ + b • l₂))).2 ?_⟩
  · change labelValue (a • l₁ + b • l₂) w = 0 at h0
    show 0 < z.1 w w
    by_contra hww
    rw [not_lt] at hww
    -- each of the two labels kills a vector on the way from `w` to `n`
    have key : ∀ {l}, IsAdapting l (ofJet z) → sg * labelValue l w * z.1 w n < 0 := fun {l} hl ↦ by
      set u := sg * labelValue l n
      set L := sg * labelValue l w
      have hu : 0 < u := hsign hl
      have hx : u • w - L • n ≠ 0 := fun h' ↦ by
        have hwn : w = (L / u) • n := by
          rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 h', inv_smul_smul₀ hu.ne']
        have : L / u = 0 := by
          rw [hwn, show labelValue (a • l₁ + b • l₂) ((L / u) • n) =
            L / u * labelValue (a • l₁ + b • l₂) n by
              simp only [labelValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring] at h0
          exact (mul_eq_zero.1 h0).resolve_right (right_ne_zero_of_mul hc.ne')
        exact hw (by rw [hwn, this, zero_smul])
      have hpos : 0 < z.1 (u • w - L • n) (u • w - L • n) := hl.1.positive _ hx (by
        show labelValue l _ = 0
        simp only [labelValue, u, L, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        ring)
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hz n w] at hpos
      have h₁' : u * u * z.1 w w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg u) hww
      have h₂' : L * L * z.1 n n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg L) hnn
      by_contra hge
      rw [not_lt] at hge
      nlinarith [mul_nonneg hu.le hge]
    have hsum :
        a * (sg * labelValue l₁ w * z.1 w n) + b * (sg * labelValue l₂ w * z.1 w n) = 0 := by
      rw [hlin] at h0
      linear_combination sg * z.1 w n * h0
    have := convex_Iio (0 : ℝ) (key h₁) (key h₂) ha hb hab
    exact this.ne hsum
  · show 0 < sg * labelValue _ n
    rw [hlin, show sg * ((1 - r) * labelValue (ofJet z).label n +
      r * labelValue (a • l₁ + b • l₂) n) =
        (1 - r) * (sg * sg) + r * (sg * labelValue (a • l₁ + b • l₂) n) by rw [← hsgdef]; ring]
    exact convex_Ioi (0 : ℝ) (mul_self_pos.2 hsg) hc (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)

/-- **Adapting is an open condition** for a fixed label. -/
theorem isOpenCondition_isAdapting (l : ℝ × ℝ) : IsOpenCondition (IsAdapting l) := by
  refine ⟨?_, fun z z' hz h₁ h₂ h₃ h ↦ ⟨?_, fun r hr ↦ ?_⟩⟩
  · refine isOpen_iff_mem_nhds.2 fun z (hz : IsAdapting l (ofJet z)) ↦ ?_
    have hlab : Continuous fun z : CriticalJet ↦ setLabel z l := by
      simp only [setLabel]
      fun_prop
    have hseg : Continuous fun p : CriticalJet × ℝ ↦
        setLabel p.1 ((1 - p.2) • p.1.2.2.2 + p.2 • l) := by
      simp only [setLabel]
      fun_prop
    filter_upwards [(isOpenCondition_isLabelled.isOpen.preimage hlab).mem_nhds hz.1,
      isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun z r ↦ IsBirthData (ofJet (setLabel z ((1 - r) • z.2.2.2 + r • l))))
        fun r hr ↦ (isOpenCondition_birthZeroOne.isOpen.preimage hseg).eventually_mem
          (show (z, r) ∈ _ from hz.2 r hr)] with z' hl' hs'
    exact ⟨hl', hs'⟩
  · exact isKernelDetermined_isLabelled (setLabel z l) (setLabel z' l) hz h₁
      (congrArg (fun p : (ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ) ↦ (p.1, l)) h₂) h₃ h.1
  · exact isOpenCondition_birthZeroOne.isKernelDetermined
      (setLabel z ((1 - r) • z.2.2.2 + r • l)) (setLabel z' ((1 - r) • z'.2.2.2 + r • l)) hz h₁
      (congrArg (fun p : (ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ) ↦ (p.1, (1 - r) • p.2 + r • l)) h₂) h₃
      (h.2 r hr)

end Algebra

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- The jets of frame charts have symmetric Hessians. -/
theorem chartJet_fst_symm {c : ℝ × ℝ → Ambient 2}
    (hc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ ↦ (c ξ).2) 0) (a v w : ℝ × ℝ) :
    (chartJet c a).1 v w = (chartJet c a).1 w v :=
  ((contDiffAt_lastTime hc).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) v w

/-- **Adapted labels over closed sets of parameters.** Over parameters with minima, saddles and
births of indices zero and one, a deformation of labels alone keeps these data and ends with
adapted labels. -/
theorem exists_adaptedLabels (x : StructuredFamily (fieldStructure labelType) m k b)
    {S : Set (TopologicalSimplex b.len)} (hS : IsClosed S)
    (hbd : ∀ s ∈ S, HasCriticalPointsIn IsBirthData (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y)
      (hy : y.family = x.family),
      (∀ p (hp : p ∈ y.family.total), (value y ⟨p, hp⟩).1 = (value x ⟨p, hy ▸ hp⟩).1) ∧
      (∀ s r, (G.member s r).family = (atParam x s).family) ∧
      G.KeepsOver (HasCriticalPointsIn IsBirthData) S ∧
      ∀ s ∈ S, HasCriticalPointsIn IsLabelled (atParam y s) := by
  let t : x.family.total → Set (ℝ × ℝ) := fun p ↦
    {l | p.1.2 ∈ S → IsCriticalIn (IsAdapting l) x p}
  have ht : ∀ p, Convex ℝ (t p) := fun p l₁ h₁ l₂ h₂ u v hu hv huv hp c hc hcrit ↦ by
    have e₁ := h₁ hp c hc hcrit
    have e₂ := h₂ hp c hc hcrit
    rw [criticalData_eq_ofJet hc.contDiffAt_snd] at e₁ e₂ ⊢
    exact convex_isAdapting (chartJet_fst_symm hc.contDiffAt_snd _) e₁ e₂ hu hv huv
  have hloc : ∀ p : x.family.total, ∃ l, ∀ᶠ q in 𝓝 p, l ∈ t q := fun p ↦ by
    by_cases hp : p.1.2 ∈ S
    · obtain ⟨l, hl⟩ : ∃ l, IsCriticalIn (IsAdapting l) x p := by
        obtain ⟨X, c, -, hpX, hchart, -, -, hind⟩ := exists_frameCharts x p
        have hc := hchart ⟨p, hpX⟩
        by_cases h₀ : fderiv ℝ (fun ξ ↦ (c ⟨p, hpX⟩ ξ).2 1) 0 = 0
        · have hb := isCriticalIn_of_atParam (hbd _ hp) _ hc h₀
          rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hb
          obtain ⟨l, hl⟩ := exists_isAdapting (chartJet_fst_symm hc.contDiffAt_snd _) hb
          refine ⟨l, fun c' hc' hcrit ↦ (hind ⟨p, hpX⟩ c' hc' hcrit
            (isOpenCondition_isAdapting l).isKernelDetermined).2 ?_⟩
          rw [criticalData_eq_ofJet hc.contDiffAt_snd]
          exact hl
        · exact ⟨0, fun c' hc' hcrit ↦ absurd (hind ⟨p, hpX⟩ c' hc' hcrit
            (isOpenCondition_isAdapting 0).isKernelDetermined).1 h₀⟩
      exact ⟨l, (((isPointProperty_isCriticalIn (isOpenCondition_isAdapting l)).isOpen
        x).eventually_mem hl).mono fun q hq _ ↦ hq⟩
    · have hcont : Continuous fun q : x.family.total ↦ q.1.2 :=
        continuous_snd.comp continuous_subtype_val
      exact ⟨0, ((hS.isOpen_compl.preimage hcont).eventually_mem hp).mono
        fun q hq hqS ↦ absurd hqS hq⟩
  let := TopologicalSpace.metrizableSpaceMetric x.family.total
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht hloc
  let lab : C(x.family.total × I, ℝ × ℝ) :=
    ⟨fun q ↦ (1 - (q.2 : ℝ)) • (value x q.1).2 + (q.2 : ℝ) • g q.1, by
      have h : Continuous fun p ↦ ((value x p) : (Fin 2 → Ambient 2) × (ℝ × ℝ)) :=
        (x.str : TangentField labelType x.family.total).continuous_value
      have hr : Continuous fun q : x.family.total × I ↦ (q.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub hr).smul (h.snd.comp continuous_fst)).add
        (hr.smul (g.continuous.comp continuous_fst))⟩
  obtain ⟨y, G, hy, hval, hfam, hcrit⟩ := exists_frameDeformation x (.const _ ((1, 0), (0, 1))) lab
    (fun _ ↦ by simp [turnDet]) (fun _ ↦ rfl) fun p ↦ by simp [lab]
  have hid : ∀ c : ℝ × ℝ → Ambient 2, (fun ξ ↦ c (turnMap ((1, 0), (0, 1)) ξ)) = c := fun c ↦
    funext fun ξ ↦ congrArg c (by rw [turnMap_apply]; ext <;> simp)
  refine ⟨y, G, hy, fun p hp ↦ ?_, hfam, fun s hs r ↦ hcrit _ s r fun p hp c hc hc0 ↦ ?_,
    fun s hs ↦ ?_⟩
  · rw [hval]
    exact turnFrame_id _
  · rw [ContinuousMap.const_apply, hid]
    exact (hg p (hp ▸ hs) c hc hc0).2 r r.2
  · rw [← G.member_one]
    refine hcrit _ s 1 fun p hp c hc hc0 ↦ ?_
    rw [ContinuousMap.const_apply, hid, show lab (p, 1) = g p by simp [lab]]
    exact (hg p (hp ▸ hs) c hc hc0).1

end CobordismProgram.Noncompact
