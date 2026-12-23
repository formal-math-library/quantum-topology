/-
Two copies of the cylinder `[0, 1] × X` stacked into one cylinder.
-/
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Stacking two cylinders

Two copies of the segment `[0, 1]`, placed one after the other, make a segment.  For the
cylinder `[0, 1] × X` with its collars `t ↦ t / (1 + 2 t)` and `t ↦ 1 - t / (1 + 2 t)` of the
two ends, the identification is written with two real functions `k₁` and `k₂`
(`BordismB.IsStacking`): both are smooth with positive derivative, `k₁` is the identity near
`0`, `k₂` is the identity near `1`, and near the end `1` of the first segment and the end `0` of
the second one they are translations by `-1/2` and `1/2` in the coordinate of a cylinder
reparametrisation `β`, in which the two collars are `t ↦ t` and `t ↦ 1 - t`.

The maps `(u, x) ↦ (k₁ u, x)` and `(u, x) ↦ (k₂ u, x)` (`BordismB.stackMap`) then present the
cylinder `[0, 1] × X` as two copies of itself glued along `X`: they are injective, cover the
cylinder, meet exactly along the end `{1} × X` of the first copy and the end `{0} × X` of the
second one, are orientation-preserving local diffeomorphisms off these ends, and the two
collars of these ends make a two-sided collar.
-/

open scoped ContDiff Topology Manifold
open Set Manifold Function

noncomputable section

namespace BordismB

/-- A *stacking* in the coordinate `β`: two smooth real functions `k₁` and `k₂` with positive
derivative, such that `k₁` is the identity on `(-∞, 1/16]`, `k₂` is the identity on
`[15/16, ∞)`, and, read through `β`, the function `k₁` is the translation by `-1/2` on
`[15/16, ∞)` and `k₂` is the translation by `1/2` on `(-∞, 1/16]`. -/
structure IsStacking (β k₁ k₂ : ℝ → ℝ) : Prop where
  /-- The first function is smooth. -/
  contDiff_left : ContDiff ℝ ∞ k₁
  /-- The derivative of the first function is positive everywhere. -/
  deriv_pos_left : ∀ t, 0 < deriv k₁ t
  /-- The first function is the identity near `0`. -/
  left_eq_self : ∀ u, u ≤ 1 / 16 → k₁ u = u
  /-- Near `1`, the first function is the translation by `-1/2` in the coordinate `β`. -/
  left_seam : ∀ u, 15 / 16 ≤ u → β (k₁ u) = β u - 1 / 2
  /-- The second function is smooth. -/
  contDiff_right : ContDiff ℝ ∞ k₂
  /-- The derivative of the second function is positive everywhere. -/
  deriv_pos_right : ∀ t, 0 < deriv k₂ t
  /-- Near `0`, the second function is the translation by `1/2` in the coordinate `β`. -/
  right_seam : ∀ u, u ≤ 1 / 16 → β (k₂ u) = β u + 1 / 2
  /-- The second function is the identity near `1`. -/
  right_eq_self : ∀ u, 15 / 16 ≤ u → k₂ u = u

namespace IsCylinderReparam

variable {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
include hβ

/-- The range of a cylinder reparametrisation contains every number between one of its values
and `0` or `1`. -/
theorem mem_range_of_mem_Icc {t w : ℝ} (h1 : min (β t) 0 ≤ w) (h2 : w ≤ max (β t) 1) :
    w ∈ range β := by
  have hoc := MonotoneInterpolation.ordConnected_range hβ.contDiff
  have hmin : min (β t) 0 ∈ range β := by
    rcases min_choice (β t) 0 with h | h
    · rw [h]
      exact mem_range_self t
    · rw [h]
      exact ⟨0, hβ.apply_zero⟩
  have hmax : max (β t) 1 ∈ range β := by
    rcases max_choice (β t) 1 with h | h
    · rw [h]
      exact mem_range_self t
    · rw [h]
      exact ⟨1, hβ.apply_one⟩
  exact hoc.out hmin hmax ⟨h1, h2⟩

/-- A smooth function `ρ` with positive derivative, read in the coordinate of a cylinder
reparametrisation `β`, is smooth with positive derivative, provided `ρ` maps the range of `β`
into itself. -/
theorem conj {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hd : ∀ t, 0 < deriv ρ t)
    (hmem : ∀ t, ρ (β t) ∈ range β) :
    ContDiff ℝ ∞ (fun t => invFun β (ρ (β t))) ∧
      (∀ t, 0 < deriv (fun t => invFun β (ρ (β t))) t) ∧
      ∀ t, β (invFun β (ρ (β t))) = ρ (β t) := by
  have happ : ∀ t, β (invFun β (ρ (β t))) = ρ (β t) := fun t =>
    MonotoneInterpolation.apply_invFun (hmem t)
  refine ⟨?_, fun t => ?_, happ⟩
  · exact (MonotoneInterpolation.contDiffOn_invFun hβ.contDiff hβ.deriv_pos).comp_contDiff
      (hρ.comp hβ.contDiff) hmem
  · have h1 := MonotoneInterpolation.hasDerivAt_invFun hβ.contDiff hβ.deriv_pos
      (invFun β (ρ (β t)))
    rw [happ t] at h1
    have h2 : HasDerivAt (fun t => ρ (β t)) (deriv ρ (β t) * deriv β t) t :=
      (MonotoneInterpolation.hasDerivAt_of_contDiff hρ (β t)).comp t
        (MonotoneInterpolation.hasDerivAt_of_contDiff hβ.contDiff t)
    have h3 := h1.comp t h2
    rw [show (fun t => invFun β (ρ (β t))) = invFun β ∘ fun t => ρ (β t) from rfl, h3.deriv]
    exact mul_pos (inv_pos.2 (hβ.deriv_pos _)) (mul_pos (hd _) (hβ.deriv_pos t))

/-- A cylinder reparametrisation is at most `1/8` on `(-∞, 1/16]`. -/
theorem le_of_le {u : ℝ} (hu : u ≤ 1 / 16) : β u ≤ 1 / 8 := by
  have h1 : β (1 / 16) = 1 / 14 := by
    rw [hβ.eq_left _ (by norm_num)]
    norm_num [collarProfileInv]
  have h2 := hβ.strictMono.monotone hu
  linarith

/-- A cylinder reparametrisation is at least `7/8` on `[15/16, ∞)`. -/
theorem le_of_ge {u : ℝ} (hu : 15 / 16 ≤ u) : 7 / 8 ≤ β u := by
  have h1 : β (15 / 16) = 13 / 14 := by
    rw [hβ.eq_right _ (by norm_num)]
    norm_num [collarProfileInv]
  have h2 := hβ.strictMono.monotone hu
  linarith

/-- Stackings exist in the coordinate of every cylinder reparametrisation. -/
theorem exists_isStacking : ∃ k₁ k₂ : ℝ → ℝ, IsStacking β k₁ k₂ := by
  obtain ⟨ρ₁, hρ₁, hd₁, hl₁, hr₁⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 1 / 8) (b := 7 / 8) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -(1 / 2)) (by norm_num)
    one_pos one_pos (by norm_num)
  obtain ⟨ρ₂, hρ₂, hd₂, hl₂, hr₂⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 1 / 8) (b := 7 / 8) (α₀ := 1) (β₀ := 1 / 2) (α₁ := 1) (β₁ := 0) (by norm_num)
    one_pos one_pos (by norm_num)
  have hm₁ := (strictMono_of_deriv_pos hd₁).monotone
  have hm₂ := (strictMono_of_deriv_pos hd₂).monotone
  have hb₁ : ∀ w, min w 0 ≤ ρ₁ w ∧ ρ₁ w ≤ max w 1 := by
    intro w
    rcases le_total w (1 / 8) with hw | hw
    · rw [hl₁ w hw]
      exact ⟨by simp, by simp⟩
    · rcases le_total (7 / 8) w with hw' | hw'
      · rw [hr₁ w hw']
        exact ⟨(min_le_right w 0).trans (by linarith), le_trans (by linarith) (le_max_left w 1)⟩
      · have h1 := hm₁ hw
        have h2 := hm₁ hw'
        rw [hl₁ _ le_rfl] at h1
        rw [hr₁ _ le_rfl] at h2
        exact ⟨(min_le_right w 0).trans (by linarith), le_trans (by linarith) (le_max_right w 1)⟩
  have hb₂ : ∀ w, min w 0 ≤ ρ₂ w ∧ ρ₂ w ≤ max w 1 := by
    intro w
    rcases le_total w (1 / 8) with hw | hw
    · rw [hl₂ w hw]
      exact ⟨(min_le_left w 0).trans (by linarith), le_trans (by linarith) (le_max_right w 1)⟩
    · rcases le_total (7 / 8) w with hw' | hw'
      · rw [hr₂ w hw']
        exact ⟨by simp, by simp⟩
      · have h1 := hm₂ hw
        have h2 := hm₂ hw'
        rw [hl₂ _ le_rfl] at h1
        rw [hr₂ _ le_rfl] at h2
        exact ⟨(min_le_right w 0).trans (by linarith), le_trans (by linarith) (le_max_right w 1)⟩
  obtain ⟨hc₁, hp₁, ha₁⟩ := hβ.conj hρ₁ hd₁
    fun t => hβ.mem_range_of_mem_Icc (hb₁ (β t)).1 (hb₁ (β t)).2
  obtain ⟨hc₂, hp₂, ha₂⟩ := hβ.conj hρ₂ hd₂
    fun t => hβ.mem_range_of_mem_Icc (hb₂ (β t)).1 (hb₂ (β t)).2
  refine ⟨fun t => invFun β (ρ₁ (β t)), fun t => invFun β (ρ₂ (β t)),
    ⟨hc₁, hp₁, fun u hu => ?_, fun u hu => ?_, hc₂, hp₂, fun u hu => ?_, fun u hu => ?_⟩⟩
  · show invFun β (ρ₁ (β u)) = u
    rw [hl₁ _ (hβ.le_of_le hu), one_mul, add_zero, hβ.invFun_apply]
  · rw [ha₁ u, hr₁ _ (hβ.le_of_ge hu)]
    ring
  · rw [ha₂ u, hl₂ _ (hβ.le_of_le hu)]
    ring
  · show invFun β (ρ₂ (β u)) = u
    rw [hr₂ _ (hβ.le_of_ge hu), one_mul, add_zero, hβ.invFun_apply]

end IsCylinderReparam

/-- The map of `[0, 1] × X` induced by a real function `k`: the point `(u, x)` goes to
`(k u, x)`, where `k u` is pushed into `[0, 1]`. -/
def stackMap (k : ℝ → ℝ) (X : Type) (q : Icc (0 : ℝ) 1 × X) : Icc (0 : ℝ) 1 × X :=
  (projIcc 0 1 zero_le_one (k q.1), q.2)

/-- The first coordinate of `stackMap k X (u, x)` is `k u` when this lies in `[0, 1]`. -/
theorem stackMap_fst {k : ℝ → ℝ} {X : Type} (q : Icc (0 : ℝ) 1 × X)
    (hk : k q.1 ∈ Icc (0 : ℝ) 1) : ((stackMap k X q).1 : ℝ) = k q.1 := by
  simp only [stackMap]
  rw [projIcc_of_mem zero_le_one hk]

/-- The map induced by a continuous function is continuous. -/
theorem continuous_stackMap {k : ℝ → ℝ} (hk : Continuous k) (X : Type) [TopologicalSpace X] :
    Continuous (stackMap k X) :=
  (continuous_projIcc.comp (hk.comp (continuous_subtype_val.comp continuous_fst))).prodMk
    continuous_snd

/-- A point of the cylinder `[0, 1] × X` off the end `{1} × X` has first coordinate less than
`1`. -/
theorem fst_lt_one_of_notMem_image_cylinderOutCollar {X : Type} {q : Icc (0 : ℝ) 1 × X}
    (hq : q ∉ cylinderOutCollar X '' {p | p.1.1 0 = 0}) : (q.1 : ℝ) < 1 := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  rcases q.1.2.2.lt_or_eq with h | h
  · exact h
  · refine absurd ⟨(halfLineMk 0, q.2), hzero, Prod.ext (Subtype.ext ?_) rfl⟩ hq
    rw [h]
    exact (cylinderOutCollar_fst_eq_one_iff (X := X) (halfLineMk 0, q.2)).2 hzero

/-- A point of the cylinder `[0, 1] × X` off the end `{0} × X` has positive first coordinate. -/
theorem fst_pos_of_notMem_image_cylinderInCollar {X : Type} {q : Icc (0 : ℝ) 1 × X}
    (hq : q ∉ cylinderInCollar X '' {p | p.1.1 0 = 0}) : 0 < (q.1 : ℝ) := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  rcases q.1.2.1.lt_or_eq with h | h
  · exact h
  · refine absurd ⟨(halfLineMk 0, q.2), hzero, Prod.ext (Subtype.ext ?_) rfl⟩ hq
    rw [← h]
    exact (cylinderInCollar_fst_eq_zero_iff (X := X) (halfLineMk 0, q.2)).2 hzero

namespace IsStacking

variable {β k₁ k₂ : ℝ → ℝ} (hβ : IsCylinderReparam β) (h : IsStacking β k₁ k₂)
include h

/-- The first function of a stacking is strictly increasing. -/
theorem strictMono_left : StrictMono k₁ := strictMono_of_deriv_pos h.deriv_pos_left

/-- The second function of a stacking is strictly increasing. -/
theorem strictMono_right : StrictMono k₂ := strictMono_of_deriv_pos h.deriv_pos_right

/-- The first function of a stacking fixes `0`. -/
theorem left_zero : k₁ 0 = 0 := h.left_eq_self 0 (by norm_num)

/-- The second function of a stacking fixes `1`. -/
theorem right_one : k₂ 1 = 1 := h.right_eq_self 1 (by norm_num)

include hβ

/-- In the coordinate `β`, the first function of a stacking sends `1` to `1/2`. -/
theorem apply_left_one : β (k₁ 1) = 1 / 2 := by
  rw [h.left_seam 1 (by norm_num), hβ.apply_one]
  norm_num

/-- In the coordinate `β`, the second function of a stacking sends `0` to `1/2`. -/
theorem apply_right_zero : β (k₂ 0) = 1 / 2 := by
  rw [h.right_seam 0 (by norm_num), hβ.apply_zero]
  norm_num

/-- The first function of a stacking ends where the second one begins. -/
theorem left_one_eq_right_zero : k₁ 1 = k₂ 0 :=
  hβ.strictMono.injective ((h.apply_left_one hβ).trans (h.apply_right_zero hβ).symm)

/-- The common value of the two functions of a stacking is positive. -/
theorem left_one_pos : 0 < k₁ 1 := by
  have h1 : β 0 < β (k₁ 1) := by
    rw [h.apply_left_one hβ, hβ.apply_zero]
    norm_num
  exact hβ.strictMono.lt_iff_lt.1 h1

/-- The common value of the two functions of a stacking is less than `1`. -/
theorem left_one_lt_one : k₁ 1 < 1 := by
  have h1 : β (k₁ 1) < β 1 := by
    rw [h.apply_left_one hβ, hβ.apply_one]
    norm_num
  exact hβ.strictMono.lt_iff_lt.1 h1

/-- The first function of a stacking maps `[0, 1]` into itself. -/
theorem left_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : k₁ u ∈ Icc (0 : ℝ) 1 := by
  have h1 := h.strictMono_left.monotone hu.1
  have h2 := h.strictMono_left.monotone hu.2
  rw [h.left_zero] at h1
  exact ⟨h1, h2.trans (h.left_one_lt_one hβ).le⟩

/-- The second function of a stacking maps `[0, 1]` into itself. -/
theorem right_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : k₂ u ∈ Icc (0 : ℝ) 1 := by
  have h1 := h.strictMono_right.monotone hu.1
  have h2 := h.strictMono_right.monotone hu.2
  rw [h.right_one] at h2
  rw [← h.left_one_eq_right_zero hβ] at h1
  exact ⟨(h.left_one_pos hβ).le.trans h1, h2⟩

/-- Near the end `1`, the first function of a stacking, after the collar of that end, is the
inverse of `β` after `t ↦ 1/2 - t`. -/
theorem left_one_sub_collarProfile {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 14) :
    k₁ (1 - collarProfile t) = invFun β (1 / 2 - t) := by
  have h1 : collarProfile t ≤ 1 / 16 := by
    unfold collarProfile
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h2 : β (k₁ (1 - collarProfile t)) = 1 / 2 - t := by
    rw [h.left_seam _ (by linarith), hβ.apply_one_sub_collarProfile ht ht']
    ring
  rw [← h2, hβ.invFun_apply]

/-- Near the end `0`, the second function of a stacking, after the collar of that end, is the
inverse of `β` after `t ↦ 1/2 + t`. -/
theorem right_collarProfile {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 14) :
    k₂ (collarProfile t) = invFun β (1 / 2 + t) := by
  have h1 : collarProfile t ≤ 1 / 16 := by
    unfold collarProfile
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h2 : β (k₂ (collarProfile t)) = 1 / 2 + t := by
    rw [h.right_seam _ h1, hβ.apply_collarProfile ht ht']
    ring
  rw [← h2, hβ.invFun_apply]

variable {X : Type}

/-- The first map of a stacking is injective. -/
theorem injective_stackMap_left : Injective (stackMap k₁ X) := by
  intro q q' hq
  have h1 : ((stackMap k₁ X q).1 : ℝ) = ((stackMap k₁ X q').1 : ℝ) := by rw [hq]
  rw [stackMap_fst q (h.left_mem_Icc hβ q.1.2), stackMap_fst q' (h.left_mem_Icc hβ q'.1.2)] at h1
  have h2 : (stackMap k₁ X q).2 = (stackMap k₁ X q').2 := by rw [hq]
  exact Prod.ext (Subtype.ext (h.strictMono_left.injective h1)) h2

/-- The second map of a stacking is injective. -/
theorem injective_stackMap_right : Injective (stackMap k₂ X) := by
  intro q q' hq
  have h1 : ((stackMap k₂ X q).1 : ℝ) = ((stackMap k₂ X q').1 : ℝ) := by rw [hq]
  rw [stackMap_fst q (h.right_mem_Icc hβ q.1.2), stackMap_fst q' (h.right_mem_Icc hβ q'.1.2)]
    at h1
  have h2 : (stackMap k₂ X q).2 = (stackMap k₂ X q').2 := by rw [hq]
  exact Prod.ext (Subtype.ext (h.strictMono_right.injective h1)) h2

/-- The images of the two maps of a stacking cover the cylinder. -/
theorem range_stackMap_union : range (stackMap k₁ X) ∪ range (stackMap k₂ X) = univ := by
  refine eq_univ_of_forall fun q => ?_
  rcases le_total (q.1 : ℝ) (k₁ 1) with hq | hq
  · have hivt := intermediate_value_Icc (zero_le_one' ℝ) h.contDiff_left.continuous.continuousOn
    have hmem : (q.1 : ℝ) ∈ Icc (k₁ 0) (k₁ 1) := ⟨by rw [h.left_zero]; exact q.1.2.1, hq⟩
    obtain ⟨u, hu, huq⟩ := hivt hmem
    refine Or.inl ⟨(⟨u, hu⟩, q.2), Prod.ext (Subtype.ext ?_) rfl⟩
    rw [stackMap_fst _ (h.left_mem_Icc hβ hu)]
    exact huq
  · have hivt := intermediate_value_Icc (zero_le_one' ℝ) h.contDiff_right.continuous.continuousOn
    have hmem : (q.1 : ℝ) ∈ Icc (k₂ 0) (k₂ 1) :=
      ⟨by rw [← h.left_one_eq_right_zero hβ]; exact hq, by rw [h.right_one]; exact q.1.2.2⟩
    obtain ⟨u, hu, huq⟩ := hivt hmem
    refine Or.inr ⟨(⟨u, hu⟩, q.2), Prod.ext (Subtype.ext ?_) rfl⟩
    rw [stackMap_fst _ (h.right_mem_Icc hβ hu)]
    exact huq

/-- The images of the two maps of a stacking meet exactly along the end `{1} × X` of the first
copy and the end `{0} × X` of the second one. -/
theorem stackMap_eq_stackMap_iff (q q' : Icc (0 : ℝ) 1 × X) :
    stackMap k₁ X q = stackMap k₂ X q' ↔ ∃ y : X,
      q = cylinderOutCollar X (halfLineMk 0, y) ∧ q' = cylinderInCollar X (halfLineMk 0, y) := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  constructor
  · intro hq
    have h1 : ((stackMap k₁ X q).1 : ℝ) = ((stackMap k₂ X q').1 : ℝ) := by rw [hq]
    rw [stackMap_fst q (h.left_mem_Icc hβ q.1.2), stackMap_fst q' (h.right_mem_Icc hβ q'.1.2)]
      at h1
    have h2 : k₁ q.1 ≤ k₁ 1 := h.strictMono_left.monotone q.1.2.2
    have h3 : k₂ 0 ≤ k₂ q'.1 := h.strictMono_right.monotone q'.1.2.1
    have h4 := h.left_one_eq_right_zero hβ
    have h5 : (q.1 : ℝ) = 1 := h.strictMono_left.injective (le_antisymm h2 (by linarith))
    have h6 : (q'.1 : ℝ) = 0 := h.strictMono_right.injective (le_antisymm (by linarith) h3)
    have h7 : (stackMap k₁ X q).2 = (stackMap k₂ X q').2 := by rw [hq]
    refine ⟨q.2, Prod.ext (Subtype.ext ?_) rfl, Prod.ext (Subtype.ext ?_) h7.symm⟩
    · rw [h5]
      exact ((cylinderOutCollar_fst_eq_one_iff (X := X) (halfLineMk 0, q.2)).2 hzero).symm
    · rw [h6]
      exact ((cylinderInCollar_fst_eq_zero_iff (X := X) (halfLineMk 0, q.2)).2 hzero).symm
  · rintro ⟨y, rfl, rfl⟩
    have h5 := (cylinderOutCollar_fst_eq_one_iff (X := X) (halfLineMk 0, y)).2 hzero
    have h6 := (cylinderInCollar_fst_eq_zero_iff (X := X) (halfLineMk 0, y)).2 hzero
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [stackMap_fst _ (h.left_mem_Icc hβ (Subtype.mem _)),
      stackMap_fst _ (h.right_mem_Icc hβ (Subtype.mem _)), h5, h6]
    exact h.left_one_eq_right_zero hβ

/-- Near the end `{0} × X`, the first map of a stacking does not move the collar of that end. -/
theorem stackMap_left_cylinderInCollar (p : EuclideanHalfSpace 1 × X)
    (hp : halfLineCoord p.1 < 1 / 14) :
    stackMap k₁ X (cylinderInCollar X p) = cylinderInCollar X p := by
  have h1 : collarProfile (halfLineCoord p.1) ≤ 1 / 16 := by
    have h0 := halfLineCoord_nonneg p.1
    unfold collarProfile
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [stackMap_fst _ (h.left_mem_Icc hβ (Subtype.mem _)), cylinderInCollar_fst,
    h.left_eq_self _ h1]

/-- Near the end `{1} × X`, the second map of a stacking does not move the collar of that
end. -/
theorem stackMap_right_cylinderOutCollar (p : EuclideanHalfSpace 1 × X)
    (hp : halfLineCoord p.1 < 1 / 14) :
    stackMap k₂ X (cylinderOutCollar X p) = cylinderOutCollar X p := by
  have h1 : collarProfile (halfLineCoord p.1) ≤ 1 / 16 := by
    have h0 := halfLineCoord_nonneg p.1
    unfold collarProfile
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [stackMap_fst _ (h.right_mem_Icc hβ (Subtype.mem _)), cylinderOutCollar_fst,
    h.right_eq_self _ (by linarith)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- Off the end `{1} × X`, the first map of a stacking is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_stackMap_left {q : Icc (0 : ℝ) 1 × X} (hq : (q.1 : ℝ) < 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (stackMap k₁ X) q := by
  have hinv : ContDiffOn ℝ ∞ (invFun k₁) (Iio (k₁ 1) ∩ range k₁) :=
    (MonotoneInterpolation.contDiffOn_invFun h.contDiff_left h.deriv_pos_left).mono
      inter_subset_right
  have hopen : IsOpen (Iio (k₁ 1) ∩ range k₁) :=
    isOpen_Iio.inter
      (MonotoneInterpolation.isOpen_range_of_deriv_pos h.contDiff_left h.deriv_pos_left)
  exact (isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := I) (N := X)
    (isRealCoord_Icc (a := 0) (b := 1)) (U := Iio 1) (V := Iio (k₁ 1) ∩ range k₁) isOpen_Iio
    hopen (φ := k₁) (ψ := invFun k₁) h.contDiff_left.contDiffOn hinv
    (fun t ht htJ => ⟨⟨h.strictMono_left ht, mem_range_self t⟩, h.left_mem_Icc hβ htJ⟩)
    (fun s hs hsJ => by
      obtain ⟨t, rfl⟩ := hs.2
      rw [MonotoneInterpolation.invFun_apply h.deriv_pos_left]
      have h1 : t < 1 := h.strictMono_left.lt_iff_lt.1 hs.1
      have h2 : k₁ 0 ≤ k₁ t := by rw [h.left_zero]; exact hsJ.1
      exact ⟨h1, h.strictMono_left.le_iff_le.1 h2, h1.le⟩)
    (fun t _ _ => MonotoneInterpolation.invFun_apply h.deriv_pos_left t)
    (fun s hs _ => MonotoneInterpolation.apply_invFun hs.2) hq

/-- Off the end `{0} × X`, the second map of a stacking is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_stackMap_right {q : Icc (0 : ℝ) 1 × X} (hq : 0 < (q.1 : ℝ)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (stackMap k₂ X) q := by
  have hinv : ContDiffOn ℝ ∞ (invFun k₂) (Ioi (k₂ 0) ∩ range k₂) :=
    (MonotoneInterpolation.contDiffOn_invFun h.contDiff_right h.deriv_pos_right).mono
      inter_subset_right
  have hopen : IsOpen (Ioi (k₂ 0) ∩ range k₂) :=
    isOpen_Ioi.inter
      (MonotoneInterpolation.isOpen_range_of_deriv_pos h.contDiff_right h.deriv_pos_right)
  exact (isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := I) (N := X)
    (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioi 0) (V := Ioi (k₂ 0) ∩ range k₂) isOpen_Ioi
    hopen (φ := k₂) (ψ := invFun k₂) h.contDiff_right.contDiffOn hinv
    (fun t ht htJ => ⟨⟨h.strictMono_right ht, mem_range_self t⟩, h.right_mem_Icc hβ htJ⟩)
    (fun s hs hsJ => by
      obtain ⟨t, rfl⟩ := hs.2
      rw [MonotoneInterpolation.invFun_apply h.deriv_pos_right]
      have h1 : 0 < t := h.strictMono_right.lt_iff_lt.1 hs.1
      have h2 : k₂ t ≤ k₂ 1 := by rw [h.right_one]; exact hsJ.2
      exact ⟨h1, h1.le, h.strictMono_right.le_iff_le.1 h2⟩)
    (fun t _ _ => MonotoneInterpolation.invFun_apply h.deriv_pos_right t)
    (fun s hs _ => MonotoneInterpolation.apply_invFun hs.2) hq

/-- The collar of the end `{1} × X` of the first copy and the collar of the end `{0} × X` of the
second copy make a two-sided collar in the stacked cylinder: the map which sends `(s, x)` to the
image of the first collar at `(-s, x)` when `s ≤ 0` and to the image of the second collar at
`(s, x)` when `0 < s` is a local diffeomorphism at the points `(0, x)`. -/
theorem isLocalDiffeomorphAt_stackMap_bicollar (y : X) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞
      (fun p : ℝ × X =>
        if p.1 ≤ 0 then stackMap k₁ X (cylinderOutCollar X (halfLineMk (-p.1), p.2))
        else stackMap k₂ X (cylinderInCollar X (halfLineMk p.1, p.2))) (0, y) := by
  have hrange : ∀ s : ℝ, s ∈ Ioo (-(1 / 14 : ℝ)) (1 / 14) →
      ∃ u ∈ Icc (0 : ℝ) 1, β u = 1 / 2 + s := fun s hs =>
    hβ.exists_eq ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hφ : ContDiffOn ℝ ∞ (fun s : ℝ => invFun β (1 / 2 + s)) (Ioo (-(1 / 14 : ℝ)) (1 / 14)) := by
    have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => 1 / 2 + s) (Ioo (-(1 / 14 : ℝ)) (1 / 14)) := by
      fun_prop
    exact (MonotoneInterpolation.contDiffOn_invFun hβ.contDiff hβ.deriv_pos).comp h1
      fun s hs => by
        obtain ⟨u, -, hu⟩ := hrange s hs
        exact ⟨u, hu⟩
  have hψ : ContDiffOn ℝ ∞ (fun v : ℝ => β v - 1 / 2)
      ((fun v : ℝ => β v - 1 / 2) ⁻¹' Ioo (-(1 / 14 : ℝ)) (1 / 14)) :=
    (hβ.contDiff.sub contDiff_const).contDiffOn
  have hVopen : IsOpen ((fun v : ℝ => β v - 1 / 2) ⁻¹' Ioo (-(1 / 14 : ℝ)) (1 / 14)) :=
    isOpen_Ioo.preimage (hβ.contDiff.continuous.sub continuous_const)
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞
      (fun p : ℝ × X => (projIcc (0 : ℝ) 1 zero_le_one (invFun β (1 / 2 + p.1)), p.2)) (0, y) :=
    isRealCoord_real.isLocalDiffeomorphAt_prod (I := I) (N := X)
      (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioo (-(1 / 14 : ℝ)) (1 / 14))
      (V := (fun v : ℝ => β v - 1 / 2) ⁻¹' Ioo (-(1 / 14 : ℝ)) (1 / 14)) isOpen_Ioo hVopen
      (φ := fun s => invFun β (1 / 2 + s)) (ψ := fun v => β v - 1 / 2) hφ hψ
      (fun t ht _ => by
        obtain ⟨u, hu, hut⟩ := hrange t ht
        have e : invFun β (1 / 2 + t) = u := by rw [← hut, hβ.invFun_apply]
        refine ⟨?_, ?_⟩
        · show β (invFun β (1 / 2 + t)) - 1 / 2 ∈ Ioo (-(1 / 14 : ℝ)) (1 / 14)
          rw [e, hut]
          simpa using ht
        · show invFun β (1 / 2 + t) ∈ Icc (0 : ℝ) 1
          rw [e]
          exact hu)
      (fun s hs _ => ⟨hs, mem_univ _⟩)
      (fun t ht _ => by
        obtain ⟨u, -, hut⟩ := hrange t ht
        show β (invFun β (1 / 2 + t)) - 1 / 2 = t
        rw [← hut, hβ.invFun_apply, hut]
        ring)
      (fun s _ _ => by
        show invFun β (1 / 2 + (β s - 1 / 2)) = s
        rw [show (1 : ℝ) / 2 + (β s - 1 / 2) = β s by ring, hβ.invFun_apply])
      (show (0 : ℝ) ∈ Ioo (-(1 / 14 : ℝ)) (1 / 14) by norm_num)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
  have hopen : IsOpen {p : ℝ × X | -(1 / 14) < p.1 ∧ p.1 < 1 / 14} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hmem : ((0, y) : ℝ × X) ∈ {p : ℝ × X | -(1 / 14) < p.1 ∧ p.1 < 1 / 14} :=
    ⟨by norm_num, by norm_num⟩
  filter_upwards [hopen.mem_nhds hmem] with p hp
  by_cases hp0 : p.1 ≤ 0
  · rw [if_pos hp0]
    have e1 : k₁ ((cylinderOutCollar X (halfLineMk (-p.1), p.2)).1 : ℝ) =
        invFun β (1 / 2 + p.1) := by
      rw [cylinderOutCollar_fst, halfLineCoord_mk_of_nonneg (by linarith),
        h.left_one_sub_collarProfile hβ (by linarith) (by linarith [hp.1])]
      congr 1
      ring
    refine Prod.ext ?_ rfl
    show projIcc (0 : ℝ) 1 zero_le_one (invFun β (1 / 2 + p.1)) = projIcc (0 : ℝ) 1 zero_le_one
      (k₁ ((cylinderOutCollar X (halfLineMk (-p.1), p.2)).1 : ℝ))
    rw [e1]
  · rw [if_neg hp0]
    have hp0' : 0 < p.1 := not_le.1 hp0
    have e1 : k₂ ((cylinderInCollar X (halfLineMk p.1, p.2)).1 : ℝ) =
        invFun β (1 / 2 + p.1) := by
      rw [cylinderInCollar_fst, halfLineCoord_mk_of_nonneg hp0'.le,
        h.right_collarProfile hβ hp0'.le hp.2.le]
    refine Prod.ext ?_ rfl
    show projIcc (0 : ℝ) 1 zero_le_one (invFun β (1 / 2 + p.1)) = projIcc (0 : ℝ) 1 zero_le_one
      (k₂ ((cylinderInCollar X (halfLineMk p.1, p.2)).1 : ℝ))
    rw [e1]

variable [FiniteDimensional ℝ E] [IsManifold I 1 X] (o : Manifold.Orientation I X)

/-- Off the end `{1} × X`, the first map of a stacking preserves the product orientation. -/
theorem preservesAt_stackMap_left {q : Icc (0 : ℝ) 1 × X} (hq : (q.1 : ℝ) < 1) :
    ((Manifold.Orientation.icc 0 1).prod o).PreservesAt ((Manifold.Orientation.icc 0 1).prod o)
      (stackMap k₁ X) q := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hc : (halfLine.prod o).PreservesAt ((Manifold.Orientation.icc 0 1).prod o)
      (cylinderInCollar X) (halfLineMk 0, q.2) :=
    preserves_cylinderInCollar o (halfLineMk 0, q.2)
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × X | halfLineCoord p.1 < 1 / 14} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hev : cylinderInCollar X =ᶠ[𝓝 ((halfLineMk 0, q.2) : EuclideanHalfSpace 1 × X)]
      stackMap k₁ X ∘ cylinderInCollar X := by
    have hmem : ((halfLineMk 0, q.2) : EuclideanHalfSpace 1 × X) ∈
        {p : EuclideanHalfSpace 1 × X | halfLineCoord p.1 < 1 / 14} := by
      show halfLineCoord (halfLineMk 0) < 1 / 14
      rw [hzero]
      norm_num
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact (h.stackMap_left_cylinderInCollar hβ p hp).symm
  have hw1 : ((cylinderInCollar X (halfLineMk 0, q.2)).1 : ℝ) = 0 :=
    (cylinderInCollar_fst_eq_zero_iff (X := X) (halfLineMk 0, q.2)).2 hzero
  have hloc : ∀ x : Icc (0 : ℝ) 1 × X, (x.1 : ℝ) < 1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (stackMap k₁ X) x :=
    fun x hx => h.isLocalDiffeomorphAt_stackMap_left hβ hx
  have h2 : ((Manifold.Orientation.icc 0 1).prod o).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod o) (stackMap k₁ X)
      (cylinderInCollar X (halfLineMk 0, q.2)) :=
    Manifold.Orientation.PreservesAt.of_comp_right hc (hc.congr_of_eventuallyEq hev)
      ((hloc _ (by rw [hw1]; norm_num)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_cylinderInCollar (I := I) (X := X) _).mdifferentiableAt (by simp))
  have hU : IsPreconnected ((fun t : ℝ =>
      ((projIcc (0 : ℝ) 1 zero_le_one t, q.2) : Icc (0 : ℝ) 1 × X)) '' Ico 0 1) :=
    isPreconnected_Ico.image _ (continuous_projIcc.prodMk continuous_const).continuousOn
  refine h2.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU ?_ ?_ ?_
  · rintro x ⟨t, ht, rfl⟩
    refine hloc _ ?_
    show ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) < 1
    rw [projIcc_of_mem zero_le_one ⟨ht.1, ht.2.le⟩]
    exact ht.2
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, Prod.ext (Subtype.ext ?_) rfl⟩
    rw [hw1]
    simp
  · exact ⟨(q.1 : ℝ), ⟨q.1.2.1, hq⟩, Prod.ext (projIcc_val zero_le_one q.1) rfl⟩

/-- Off the end `{0} × X`, the second map of a stacking preserves the product orientation. -/
theorem preservesAt_stackMap_right {q : Icc (0 : ℝ) 1 × X} (hq : 0 < (q.1 : ℝ)) :
    ((Manifold.Orientation.icc 0 1).prod o).PreservesAt ((Manifold.Orientation.icc 0 1).prod o)
      (stackMap k₂ X) q := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hc : (halfLine.prod o).PreservesAt (-(Manifold.Orientation.icc 0 1).prod o)
      (cylinderOutCollar X) (halfLineMk 0, q.2) :=
    reverses_cylinderOutCollar o (halfLineMk 0, q.2)
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × X | halfLineCoord p.1 < 1 / 14} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hev : cylinderOutCollar X =ᶠ[𝓝 ((halfLineMk 0, q.2) : EuclideanHalfSpace 1 × X)]
      stackMap k₂ X ∘ cylinderOutCollar X := by
    have hmem : ((halfLineMk 0, q.2) : EuclideanHalfSpace 1 × X) ∈
        {p : EuclideanHalfSpace 1 × X | halfLineCoord p.1 < 1 / 14} := by
      show halfLineCoord (halfLineMk 0) < 1 / 14
      rw [hzero]
      norm_num
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact (h.stackMap_right_cylinderOutCollar hβ p hp).symm
  have hw1 : ((cylinderOutCollar X (halfLineMk 0, q.2)).1 : ℝ) = 1 :=
    (cylinderOutCollar_fst_eq_one_iff (X := X) (halfLineMk 0, q.2)).2 hzero
  have hloc : ∀ x : Icc (0 : ℝ) 1 × X, 0 < (x.1 : ℝ) →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (stackMap k₂ X) x :=
    fun x hx => h.isLocalDiffeomorphAt_stackMap_right hβ hx
  have h2 : ((Manifold.Orientation.icc 0 1).prod o).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod o) (stackMap k₂ X)
      (cylinderOutCollar X (halfLineMk 0, q.2)) :=
    Manifold.Orientation.preservesAt_neg_neg_iff.1
      (Manifold.Orientation.PreservesAt.of_comp_right hc (hc.congr_of_eventuallyEq hev)
        ((hloc _ (by rw [hw1]; norm_num)).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_cylinderOutCollar (I := I) (X := X) _).mdifferentiableAt (by simp)))
  have hU : IsPreconnected ((fun t : ℝ =>
      ((projIcc (0 : ℝ) 1 zero_le_one t, q.2) : Icc (0 : ℝ) 1 × X)) '' Ioc 0 1) :=
    isPreconnected_Ioc.image _ (continuous_projIcc.prodMk continuous_const).continuousOn
  refine h2.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU ?_ ?_ ?_
  · rintro x ⟨t, ht, rfl⟩
    refine hloc _ ?_
    show 0 < ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ)
    rw [projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2⟩]
    exact ht.1
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, Prod.ext (Subtype.ext ?_) rfl⟩
    rw [hw1]
    simp
  · exact ⟨(q.1 : ℝ), ⟨hq, q.1.2.2⟩, Prod.ext (projIcc_val zero_le_one q.1) rfl⟩

end IsStacking

end BordismB
