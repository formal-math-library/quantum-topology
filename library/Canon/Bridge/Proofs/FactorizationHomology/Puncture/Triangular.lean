/-
Triangular maps of the plane and the family from the attached disc to the marked one.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ComplexMaps
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Triangular maps of the plane beside the origin

A triangular map of the plane has a first coordinate increasing along each row and a second
coordinate increasing in the height for each value of the first.  Such maps form a convex family
containing the identity, so they preserve the orientation.  The plane attached along the collar of
a puncture and the disc of centre `-1/4` and radius `1/8` are both triangular in the coordinates of
the plane, and are joined by triangular maps into the disc of radius `3/8`, west of the origin.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.triangular`: a triangular map.
* `FactorizationHomology.Bridge.Puncture.attachedCoord`, `markedCoord`: the two maps.
* `FactorizationHomology.Bridge.Puncture.discFamily`: the family between them.

## Main results

* `FactorizationHomology.Bridge.Puncture.isPlaneOrientationPreservingAt_triangular`.
* `FactorizationHomology.Bridge.Puncture.norm_discFamily_lt`: the family stays near the origin.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

/-- The map with first coordinate `U` and second coordinate `V` of that and the height. -/
def triangular (U : ℂ → ℝ) (V : ℝ → ℝ → ℝ) (w : ℂ) : ℂ :=
  ⟨U w, V (U w) w.im⟩

theorem continuous_triangular {X : Type*} [TopologicalSpace X] {U : X → ℂ → ℝ}
    {V : X → ℝ → ℝ → ℝ} (hU : Continuous fun q : X × ℂ => U q.1 q.2)
    (hV : Continuous fun q : X × ℝ × ℝ => V q.1 q.2.1 q.2.2) :
    Continuous fun q : X × ℂ => triangular (U q.1) (V q.1) q.2 :=
  Complex.equivRealProdCLM.symm.continuous.comp (hU.prodMk (hV.comp
    (continuous_fst.prodMk (hU.prodMk (Complex.continuous_im.comp continuous_snd)))))

theorem injective_triangular {U : ℂ → ℝ} {V : ℝ → ℝ → ℝ}
    (hU : ∀ y, StrictMono fun x => U ⟨x, y⟩) (hV : ∀ w, StrictMono (V (U w))) :
    Function.Injective (triangular U V) := fun w v h => by
  obtain ⟨h₁, h₂⟩ := Complex.ext_iff.1 h
  simp only [triangular] at h₁ h₂
  rw [← h₁] at h₂
  have hy : w.im = v.im := (hV w).injective h₂
  exact Complex.ext
    ((hU w.im).injective (h₁.trans (congrArg U (Complex.ext rfl hy.symm)))) hy

/-- Triangular maps preserve the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_triangular {U : ℂ → ℝ} {V : ℝ → ℝ → ℝ}
    (hUc : Continuous U) (hVc : Continuous fun q : ℝ × ℝ => V q.1 q.2)
    (hU : ∀ y, StrictMono fun x => U ⟨x, y⟩) (hV : ∀ w, StrictMono (V (U w)))
    (hV' : ∀ a, Monotone (V a)) (p : ℂ) :
    Canon.IsPlaneOrientationPreservingAt (triangular U V) p := by
  refine Canon.isPlaneOrientationPreservingAt_of_isotopy
    (fun t => triangular (fun w => (1 - t) * w.re + t * U w) fun a y => (1 - t) * y + t * V a y)
    ?_ (fun t ht => ?_) ?_ ?_ p
  · refine continuous_triangular (U := fun (t : ℝ) w => (1 - t) * w.re + t * U w)
      (V := fun (t : ℝ) a y => (1 - t) * y + t * V a y)
      (((continuous_const.sub continuous_fst).mul (Complex.continuous_re.comp continuous_snd)).add
        (continuous_fst.mul (hUc.comp continuous_snd))) ?_
    exact ((continuous_const.sub continuous_fst).mul (continuous_snd.comp continuous_snd)).add
      (continuous_fst.mul (hVc.comp continuous_snd))
  · obtain ⟨h₀, h₁⟩ := ht
    rcases h₁.eq_or_lt with rfl | h₁
    · simpa [triangular] using injective_triangular hU hV
    refine injective_triangular (fun y a b hab => ?_) fun w a b hab => ?_
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab (sub_pos.2 h₁))
        (mul_le_mul_of_nonneg_left ((hU y).monotone hab.le) h₀)
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab (sub_pos.2 h₁))
        (mul_le_mul_of_nonneg_left (hV' _ hab.le) h₀)
  · funext w
    simp [triangular]
  · funext w
    simp [triangular]

/-- `x / √(k + c x²)` increases. -/
theorem strictMono_div_sqrt {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    StrictMono fun x : ℝ => x / √(k + c * x ^ 2) := by
  refine strictMono_of_odd_strictMonoOn_nonneg (fun x => by simp [neg_div]) fun a ha b hb hab => ?_
  have hpos : ∀ x : ℝ, 0 < k + c * x ^ 2 := fun x =>
    add_pos_of_pos_of_nonneg hk (mul_nonneg hc (sq_nonneg x))
  refine lt_of_pow_lt_pow_left₀ 2 (div_nonneg hb (Real.sqrt_nonneg _)) ?_
  rw [div_pow, div_pow, Real.sq_sqrt (hpos a).le, Real.sq_sqrt (hpos b).le,
    div_lt_div_iff₀ (hpos a) (hpos b)]
  nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha two_ne_zero) hk]

/-! ### The two maps -/

/-- The sector of the collar in the plane. -/
def collarSector (w : ℂ) : ℂ :=
  ⟨-Real.exp (-(w.re + w.im ^ 2)), Real.exp (-(w.re + w.im ^ 2)) * Real.arctan w.im⟩

/-- The collar, in the coordinates at the puncture. -/
def collarCoord (w : ℂ) : ℂ :=
  squeeze 1 (collarSector w)

/-- The plane attached along the collar, in the coordinates at the puncture. -/
def attachedCoord (w : ℂ) : ℂ :=
  collarCoord ⟨Real.exp w.re + 2, w.im⟩

/-- The marked disc, in the coordinates of the plane. -/
def markedCoord (w : ℂ) : ℂ :=
  -(1 / 4) + 1 / 8 * squeeze 1 w

theorem squeeze_one_re (w : ℂ) : (squeeze 1 w).re = w.re / √(1 + ‖w‖ ^ 2) := by
  rw [squeeze, one_smul, Complex.smul_re, smul_eq_mul, div_eq_inv_mul]

theorem squeeze_one_im (w : ℂ) : (squeeze 1 w).im = w.im / √(1 + ‖w‖ ^ 2) := by
  rw [squeeze, one_smul, Complex.smul_im, smul_eq_mul, div_eq_inv_mul]

theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem strictMono_collarCoord_re (y : ℝ) :
    StrictMono fun x => (collarCoord ⟨x, y⟩).re := fun a b hab => by
  have key : ∀ e : ℝ, (squeeze 1 ⟨-e, e * Real.arctan y⟩).re =
      -(e / √(1 + (1 + Real.arctan y ^ 2) * e ^ 2)) := fun e => by
    rw [squeeze_one_re, norm_sq_eq, neg_div]
    ring_nf
  simp only [collarCoord, collarSector, key]
  exact neg_lt_neg (strictMono_div_sqrt one_pos (by positivity)
    (Real.exp_lt_exp.2 (neg_lt_neg (add_lt_add_left hab _))))

theorem collarCoord_re_neg (w : ℂ) : (collarCoord w).re < 0 := by
  rw [collarCoord, squeeze_one_re]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (by positivity)

theorem strictMono_attachedCoord_re (y : ℝ) :
    StrictMono fun x => (attachedCoord ⟨x, y⟩).re := fun _ _ hab =>
  strictMono_collarCoord_re y (add_lt_add_left (Real.exp_lt_exp.2 hab) 2)

theorem attachedCoord_re_neg (w : ℂ) : (attachedCoord w).re < 0 :=
  collarCoord_re_neg _

theorem attachedCoord_im (w : ℂ) :
    (attachedCoord w).im = |(attachedCoord w).re| * Real.arctan w.im := by
  rw [abs_of_neg (attachedCoord_re_neg w), attachedCoord, collarCoord, squeeze_one_re,
    squeeze_one_im]
  simp only [collarSector]
  ring

/-- A point of the segment between the origin and a point of the collar is further in the collar. -/
theorem exists_collarCoord_eq_mul (w : ℂ) {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    ∃ x, w.re ≤ x ∧ collarCoord ⟨x, w.im⟩ = (μ : ℂ) * collarCoord w := by
  set n := ‖collarSector w‖ with hn
  have h1 : (1 : ℝ) ≤ 1 + n ^ 2 * (1 - μ ^ 2) :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg n) (by nlinarith [hμ.1, hμ.2]))
  set t := μ / √(1 + n ^ 2 * (1 - μ ^ 2)) with ht
  have htp : 0 < t := div_pos hμ.1 (Real.sqrt_pos.2 (zero_lt_one.trans_le h1))
  have ht1 : t ≤ 1 := (div_le_self hμ.1.le (Real.one_le_sqrt.2 h1)).trans hμ.2
  refine ⟨w.re - Real.log t, by linarith [Real.log_nonpos htp.le ht1], ?_⟩
  have e : collarSector ⟨w.re - Real.log t, w.im⟩ = t • collarSector w := by
    have hexp : Real.exp (-(w.re - Real.log t + w.im ^ 2)) =
        t * Real.exp (-(w.re + w.im ^ 2)) := by
      rw [show -(w.re - Real.log t + w.im ^ 2) = Real.log t + -(w.re + w.im ^ 2) by ring,
        Real.exp_add, Real.exp_log htp]
    refine Complex.ext ?_ ?_
    · simp only [collarSector, hexp, Complex.smul_re, smul_eq_mul, mul_neg]
    · simp only [collarSector, hexp, Complex.smul_im, smul_eq_mul, mul_assoc]
  rw [collarCoord, e, collarCoord, squeeze, squeeze, one_smul, one_smul, ← Complex.real_smul,
    smul_smul, smul_smul, norm_smul, Real.norm_of_nonneg htp.le, ← hn]
  congr 1
  have hd : 0 < 1 + n ^ 2 * (1 - μ ^ 2) := zero_lt_one.trans_le h1
  have he : 1 + (t * n) ^ 2 = (1 + n ^ 2) / (1 + n ^ 2 * (1 - μ ^ 2)) := by
    rw [ht, mul_pow, div_pow, Real.sq_sqrt hd.le]
    field_simp
    ring
  rw [he, Real.sqrt_div (by positivity), ht]
  field_simp

theorem strictMono_markedCoord_re (y : ℝ) : StrictMono fun x => (markedCoord ⟨x, y⟩).re := by
  have key : ∀ x : ℝ, (markedCoord ⟨x, y⟩).re =
      -(1 / 4) + 1 / 8 * (x / √(1 + y ^ 2 + 1 * x ^ 2)) := fun x => by
    rw [markedCoord]
    simp [squeeze_one_re, norm_sq_eq]
    ring_nf
  intro a b hab
  simp only [key]
  linarith [strictMono_div_sqrt (k := 1 + y ^ 2) (by positivity) zero_le_one hab]

theorem markedCoord_re_mem (w : ℂ) : (markedCoord w).re ∈ Ioo (-(3 / 8) : ℝ) (-(1 / 8)) := by
  have := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (norm_squeeze_one_lt w))
  simp only [markedCoord, mem_Ioo]
  simp
  constructor <;> linarith

theorem markedCoord_im (w : ℂ) :
    (markedCoord w).im =
      √(1 - (8 * (markedCoord w).re + 2) ^ 2) * (w.im / √(1 + w.im ^ 2)) / 8 := by
  have hN : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h : 1 - (8 * (markedCoord w).re + 2) ^ 2 = (1 + w.im ^ 2) / (1 + ‖w‖ ^ 2) := by
    have h8 : 8 * (markedCoord w).re + 2 = w.re / √(1 + ‖w‖ ^ 2) := by
      simp [markedCoord, squeeze_one_re]
      ring
    rw [h8, div_pow, Real.sq_sqrt hN.le]
    field_simp
    linarith [norm_sq_eq w]
  have h' : (markedCoord w).im = (squeeze 1 w).im / 8 := by
    simp [markedCoord]
    ring
  rw [h, h', squeeze_one_im, Real.sqrt_div (by positivity)]
  field_simp

/-! ### The family between them -/

/-- The first coordinate at a scale and a time of the family. -/
def familyRe (l : ℝ) (s : I) (w : ℂ) : ℝ :=
  l * ((1 - (s : ℝ)) * (attachedCoord w).re + (s : ℝ) * (markedCoord w).re)

/-- The second coordinate at a scale and a time of the family. -/
def familyIm (l : ℝ) (s : I) (a y : ℝ) : ℝ :=
  l * ((1 - (s : ℝ)) * (|a / l| * Real.arctan y) +
    (s : ℝ) * (√(1 - (8 * (a / l) + 2) ^ 2) * (y / √(1 + y ^ 2)) / 8))

/-- The triangular maps from the attached plane to the marked disc, scaled. -/
def discFamily (l : ℝ) (s : I) : ℂ → ℂ :=
  triangular (familyRe l s) (familyIm l s)

theorem continuous_attachedCoord : Continuous attachedCoord := by
  refine continuous_squeeze continuous_const (Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk ?_ ?_))
  · fun_prop
  · fun_prop

theorem continuous_markedCoord : Continuous markedCoord :=
  continuous_const.add (continuous_const.mul (continuous_squeeze continuous_const continuous_id))

theorem continuous_discFamily {X : Type*} [TopologicalSpace X] {l : X → ℝ} {s : X → I}
    (hl : Continuous l) (hl₀ : ∀ x, l x ≠ 0) (hs : Continuous s) :
    Continuous fun q : X × ℂ => discFamily (l q.1) (s q.1) q.2 := by
  have hs' : Continuous fun x => (s x : ℝ) := continuous_subtype_val.comp hs
  refine continuous_triangular (U := fun x => familyRe (l x) (s x))
    (V := fun x => familyIm (l x) (s x)) ?_ ?_
  · exact (hl.comp continuous_fst).mul
      (((continuous_const.sub (hs'.comp continuous_fst)).mul
        (Complex.continuous_re.comp (continuous_attachedCoord.comp continuous_snd))).add
        ((hs'.comp continuous_fst).mul
          (Complex.continuous_re.comp (continuous_markedCoord.comp continuous_snd))))
  · have hd : Continuous fun q : X × ℝ × ℝ => q.2.1 / l q.1 :=
      (continuous_fst.comp continuous_snd).div (hl.comp continuous_fst) fun q => hl₀ q.1
    have hy : Continuous fun q : X × ℝ × ℝ => q.2.2 / √(1 + q.2.2 ^ 2) :=
      (continuous_snd.comp continuous_snd).div (by fun_prop) fun q => by positivity
    exact (hl.comp continuous_fst).mul
      (((continuous_const.sub (hs'.comp continuous_fst)).mul
        (hd.abs.mul (Real.continuous_arctan.comp (continuous_snd.comp continuous_snd)))).add
        ((hs'.comp continuous_fst).mul (((Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_const.mul hd).add continuous_const |>.pow 2))).mul
            hy).div_const 8)))

variable {l : ℝ} (hl : 0 < l) (s : I)

include hl

theorem strictMono_familyRe (y : ℝ) : StrictMono fun x => familyRe l s ⟨x, y⟩ := fun a b hab => by
  refine mul_lt_mul_of_pos_left ?_ hl
  rcases s.2.2.eq_or_lt with h | h
  · simp only [h, sub_self, zero_mul, one_mul, zero_add]
    exact strictMono_markedCoord_re y hab
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (strictMono_attachedCoord_re y hab) (sub_pos.2 h))
      (mul_le_mul_of_nonneg_left ((strictMono_markedCoord_re y).monotone hab.le) s.2.1)

theorem familyRe_neg (w : ℂ) : familyRe l s w < 0 := by
  refine mul_neg_of_pos_of_neg hl ?_
  have h₀ := attachedCoord_re_neg w
  have h₁ := (markedCoord_re_mem w).2
  rcases s.2.2.eq_or_lt with h | h
  · rw [h]
    linarith
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.2 h) h₀)
      (mul_nonpos_of_nonneg_of_nonpos s.2.1 (by linarith))

theorem monotone_familyIm (a : ℝ) : Monotone (familyIm l s a) := fun y y' h => by
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.arctan_strictMono.monotone h) (abs_nonneg _)) (sub_nonneg.2 s.2.2))
    (mul_le_mul_of_nonneg_left ?_ s.2.1)) hl.le
  have := (strictMono_div_sqrt (k := 1) one_pos zero_le_one).monotone h
  simp only [one_mul] at this
  gcongr

theorem strictMono_familyIm (w : ℂ) :
    StrictMono (familyIm l s (familyRe l s w)) := fun y y' h => by
  refine mul_lt_mul_of_pos_left ?_ hl
  have ha : 0 < |familyRe l s w / l| :=
    abs_pos.2 (div_ne_zero (familyRe_neg hl s w).ne hl.ne')
  have hy : y / √(1 + y ^ 2) < y' / √(1 + y' ^ 2) := by
    simpa only [one_mul] using strictMono_div_sqrt (k := 1) one_pos zero_le_one h
  rcases s.2.2.eq_or_lt with hs | hs
  · have ha' : familyRe l s w / l = (markedCoord w).re := by
      rw [familyRe, hs, mul_div_cancel_left₀ _ hl.ne']
      ring
    obtain ⟨h₁, h₂⟩ := markedCoord_re_mem w
    have hr : 0 < √(1 - (8 * (markedCoord w).re + 2) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    simp only [hs, sub_self, zero_mul, one_mul, zero_add, ha']
    linarith [mul_lt_mul_of_pos_left hy hr]
  · refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (Real.arctan_strictMono h) ha) (sub_pos.2 hs))
      (mul_le_mul_of_nonneg_left ?_ s.2.1)
    gcongr

theorem injective_discFamily : Function.Injective (discFamily l s) :=
  injective_triangular (strictMono_familyRe hl s) (strictMono_familyIm hl s)

theorem isPlaneOrientationPreservingAt_discFamily (p : ℂ) :
    Canon.IsPlaneOrientationPreservingAt (discFamily l s) p := by
  have h := continuous_discFamily (l := fun _ : Unit => l) (s := fun _ => s) continuous_const
    (fun _ => hl.ne') continuous_const
  have hp : Continuous fun w : ℂ => (((), w) : Unit × ℂ) := by fun_prop
  refine isPlaneOrientationPreservingAt_triangular
    (Complex.continuous_re.comp (h.comp hp)) ?_ (strictMono_familyRe hl s)
    (strictMono_familyIm hl s) (monotone_familyIm hl s) p
  unfold familyIm
  have hd : ∀ q : ℝ × ℝ, √(1 + q.2 ^ 2) ≠ 0 := fun q => by positivity
  fun_prop (disch := assumption)

omit hl in
theorem discFamily_one_zero : discFamily 1 0 = attachedCoord :=
  funext fun w => by
    refine Complex.ext ?_ ?_
    · simp [discFamily, triangular, familyRe]
    · simp [discFamily, triangular, familyRe, familyIm, attachedCoord_im w]

omit hl in
theorem discFamily_one_one : discFamily 1 1 = markedCoord :=
  funext fun w => by
    refine Complex.ext ?_ ?_
    · simp [discFamily, triangular, familyRe]
    · simp [discFamily, triangular, familyRe, familyIm, markedCoord_im w]

/-- On the axis the family is on the axis. -/
theorem discFamily_axis {w : ℂ} (hw : w.im = 0) :
    (discFamily l s w).im = 0 ∧ (discFamily l s w).re < 0 := by
  exact ⟨by simp [discFamily, triangular, familyIm, hw], familyRe_neg hl s w⟩

/-- The family stays within distance `3/8` of the origin when its scale is at most `1` at the ends
and at most `1/4` in between. -/
theorem norm_discFamily_lt (hl' : l ≤ 1) (h : s = 0 ∨ s = 1 ∨ l ≤ 1 / 4) (w : ℂ) :
    ‖discFamily l s w‖ < 3 / 8 := by
  have hπ : |Real.arctan w.im| < 8 / 5 := by
    have := Real.pi_lt_d2
    exact abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan w.im],
      by linarith [Real.arctan_lt_pi_div_two w.im]⟩
  have he : |(attachedCoord w).re| < 1 / 7 := by
    rw [abs_of_neg (attachedCoord_re_neg w), attachedCoord, collarCoord, squeeze_one_re,
      collarSector, neg_div, neg_neg]
    refine (div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.2 (by simp))).trans_lt ?_
    refine (Real.exp_le_exp.2 (neg_le_neg (show (2 : ℝ) ≤ _ by
      have := Real.exp_pos w.re
      nlinarith [sq_nonneg w.im]))).trans_lt ?_
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  rcases h with rfl | rfl | hl''
  · have e : discFamily l 0 w = (l : ℂ) * attachedCoord w := Complex.ext
      (by simp [discFamily, triangular, familyRe])
      (by simp [discFamily, triangular, familyRe, familyIm, attachedCoord_im w,
        mul_div_cancel_left₀ _ hl.ne'])
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hl').trans_lt
      ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    rw [attachedCoord_im, abs_mul, abs_abs]
    nlinarith [abs_nonneg (attachedCoord w).re, abs_nonneg (Real.arctan w.im)]
  · have e : discFamily l 1 w = (l : ℂ) * markedCoord w := Complex.ext
      (by simp [discFamily, triangular, familyRe])
      (by simp [discFamily, triangular, familyRe, familyIm, markedCoord_im w,
        mul_div_cancel_left₀ _ hl.ne'])
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hl').trans_lt ?_
    have := norm_add_le (-(1 / 4) : ℂ) (1 / 8 * squeeze 1 w)
    have := norm_squeeze_one_lt w
    norm_num [markedCoord] at *
    linarith
  · obtain ⟨h₁, h₂⟩ := markedCoord_re_mem w
    obtain ⟨h₀, h₀'⟩ := abs_lt.1 he
    have hs := s.2
    have ha : |familyRe l s w / l| < 3 / 8 := by
      rw [familyRe, mul_div_cancel_left₀ _ hl.ne', abs_lt]
      constructor <;>
        nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h₁.le), mul_nonneg hs.1 (sub_nonneg.2 h₂.le),
          attachedCoord_re_neg w, hs.2]
    have hq : |w.im / √(1 + w.im ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (by positivity)]
      exact Real.abs_le_sqrt (le_add_of_nonneg_left zero_le_one)
    have hr : √(1 - (8 * (familyRe l s w / l) + 2) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have hre : |(discFamily l s w).re| = l * |familyRe l s w / l| := by
      rw [abs_div, abs_of_pos hl, mul_div_cancel₀ _ hl.ne']
      rfl
    have him : |(discFamily l s w).im| ≤ l * (3 / 5 + 1 / 8) := by
      change |familyIm l s (familyRe l s w) w.im| ≤ _
      rw [familyIm, abs_mul, abs_of_pos hl]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hl.le
      · rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (sub_nonneg.2 hs.2)]
        exact (mul_le_of_le_one_left (by positivity) (by linarith [hs.1])).trans
          ((mul_le_mul ha.le hπ.le (abs_nonneg _) (by norm_num)).trans (by norm_num))
      · rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (mul_le_of_le_one_left (by positivity) hs.2).trans ?_
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact div_le_div_of_nonneg_right (mul_le_one₀ hr (abs_nonneg _) hq) (by norm_num)
    rw [hre]
    nlinarith

end FactorizationHomology.Bridge.Puncture

end
