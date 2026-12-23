/-
Curves in general position to two given systems of curves.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.GeneralPosition
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Interpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curves in general position to given ones

In a cube of dimension at least four, two systems of curves with corresponding ends have a common
system in general position to both.

## Main results

* `FieldTheoryResults.FramedCurves.exists_isSkew`
-/

open Set Filter Topology Function
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {α β : Type*}
  {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}

/-- The height is halved about the middle of the cube. -/
def squeeze (x : EuclideanSpace ℝ (Fin (k + 2))) : EuclideanSpace ℝ (Fin (k + 2)) :=
  x - ((x height - 1 / 2) / 2) • up k

theorem squeeze_apply_height (x : EuclideanSpace ℝ (Fin (k + 2))) :
    squeeze x height = x height / 2 + 1 / 4 := by
  simp only [squeeze, up, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num
  ring

theorem squeeze_apply_of_ne (x : EuclideanSpace ℝ (Fin (k + 2))) {l : Fin (k + 2)}
    (hl : l ≠ height) : squeeze x l = x l := by
  simp [squeeze, up, hl]

theorem contDiff_squeeze : ContDiff ℝ ∞ (squeeze (k := k)) := by
  unfold squeeze
  exact contDiff_id.sub (((((EuclideanSpace.proj height :
    EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).contDiff).sub contDiff_const).div_const 2).smul
      contDiff_const)

namespace HasEnds

variable {P : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
  {A : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}

/-- Squeezed curves have squeezed ends. -/
theorem squeeze (h : HasEnds e P A) :
    HasEnds e (fun z => FramedCurves.squeeze (P z)) fun i t => FramedCurves.squeeze (A i t) := by
  have hrow : (row : Fin (k + 2)) ≠ height := (Fin.castSucc_lt_last _).ne
  refine
    { bottom := fun r => ?_
      top := fun r => ?_
      depth_eq := fun z j => ?_
      strictMono_bottom := ?_
      strictMono_top := ?_
      beyond_eq := fun i ε => ?_
      arc_inside := fun i t ht => ?_
      circle_inside := fun j t => ?_
      mem_Ioo := fun i t l => ?_ }
  · have := h.bottom r
    rw [squeeze_apply_height]
    constructor <;> linarith [this.1, this.2]
  · have := h.top r
    rw [squeeze_apply_height]
    constructor <;> linarith [this.1, this.2]
  · rw [squeeze_apply_of_ne _ (Fin.castSucc_lt_last _).ne]
    exact h.depth_eq z j
  · simpa only [squeeze_apply_of_ne _ hrow] using h.strictMono_bottom
  · simpa only [squeeze_apply_of_ne _ hrow] using h.strictMono_top
  · obtain ⟨c, hc, h1⟩ := h.beyond_eq i ε
    refine ⟨c / 2, half_pos hc, fun u hu => ?_⟩
    rw [h1 u hu]
    ext l
    rcases eq_or_ne l height with rfl | hl
    · simp only [squeeze_apply_height, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [squeeze_apply_of_ne _ hl, PiLp.add_apply, PiLp.smul_apply,
        outward_apply_of_ne _ hl, smul_zero]
  · have := h.arc_inside i t ht
    rw [squeeze_apply_height]
    constructor <;> linarith [this.1, this.2]
  · have := h.circle_inside j t
    rw [squeeze_apply_height]
    constructor <;> linarith [this.1, this.2]
  · rw [squeeze_apply_of_ne _ (Fin.castSucc_lt_last _).ne]
    exact h.mem_Ioo i t l

/-- The curves keep a distance from the sides of the cube. -/
theorem exists_margin [Finite α] [Finite β] (h : HasEnds e P A) (hA : ∀ i, Continuous (A i))
    (hp : ∀ j, Periodic (A (.inr j)) 1) : ∃ δ > 0, ∀ i t (l : Fin (k + 1)) (y : ℝ),
      |y - A i t l.castSucc| < δ → y ∈ Ioo (0 : ℝ) 1 := by
  let K : Set ℝ := ⋃ i, ⋃ l : Fin (k + 1), (fun t => A i t l.castSucc) '' Icc 0 1
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_iUnion fun l =>
    isCompact_Icc.image ((EuclideanSpace.proj l.castSucc :
      EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).continuous.comp (hA i))
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open isOpen_Ioo
    (show K ⊆ Ioo 0 1 from iUnion_subset fun i => iUnion_subset fun l =>
      image_subset_iff.2 fun t _ => h.mem_Ioo i t l)
  refine ⟨δ, hδ, fun i t l y hy => hδK (Metric.mem_thickening_iff.2 ⟨_, ?_, hy⟩)⟩
  refine mem_iUnion₂.2 ⟨i, l, ?_⟩
  rcases i with i | j
  · by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    · obtain ⟨ε, u, hu, rfl⟩ := exists_beyond_eq ht
      obtain ⟨c, -, h1⟩ := h.beyond_eq i ε
      refine ⟨beyond ε 0, by cases ε <;> simp [beyond], ?_⟩
      simp only [h1 u hu, h1 0 le_rfl, PiLp.add_apply, PiLp.smul_apply,
        outward_apply_of_ne _ (Fin.castSucc_lt_last l).ne, smul_zero]
  · obtain ⟨t', ht', h1⟩ := (hp j).exists_mem_Ico₀ one_pos t
    exact ⟨t', Ico_subset_Icc_self ht', by simp only [h1]⟩

end HasEnds

/-- The weight that pushes an arc inside the cube. -/
def bump (t : ℝ) : ℝ := Real.smoothTransition t * Real.smoothTransition (1 - t)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_ne_zero {t : ℝ} : bump t ≠ 0 ↔ t ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ x, Real.smoothTransition x ≠ 0 ↔ 0 < x := fun x => by
    rw [ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le]
  rw [bump, mul_ne_zero_iff, h, h, sub_pos]
  rfl

theorem abs_bump_le_one (t : ℝ) : |bump t| ≤ 1 := by
  rw [bump, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _))]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- Two weights that tell the points of a curve apart. -/
def weight (i : α ⊕ β) (c : Bool) : ℝ → ℝ :=
  i.elim (fun _ => bif c then fun t => t * bump t else bump)
    fun _ => bif c then fun t => Real.sin (2 * Real.pi * t) else fun t => Real.cos (2 * Real.pi * t)

theorem contDiff_weight (i : α ⊕ β) (c : Bool) : ContDiff ℝ ∞ (weight i c) := by
  rcases i with i | j <;> cases c
  · exact contDiff_bump
  · exact contDiff_id.mul contDiff_bump
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

theorem abs_weight_le_one (i : α ⊕ β) (c : Bool) (t : ℝ) : |weight i c t| ≤ 1 := by
  rcases i with i | j <;> cases c
  · exact abs_bump_le_one t
  · show |t * bump t| ≤ 1
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [abs_mul, abs_of_pos ht.1]
      exact mul_le_one₀ ht.2.le (abs_nonneg _) (abs_bump_le_one t)
    · rw [not_not.1 fun h => ht (bump_ne_zero.1 h), mul_zero, abs_zero]
      exact zero_le_one
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- Outside the cube the arcs are not pushed. -/
theorem weight_eq_zero (i : α) (c : Bool) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    weight (.inl i : α ⊕ β) c t = 0 := by
  have h : bump t = 0 := not_not.1 fun h => ht (bump_ne_zero.1 h)
  cases c
  · exact h
  · show t * bump t = 0
    rw [h, mul_zero]

/-- Inside the cube the weights of a curve do not vanish at once. -/
theorem exists_weight_ne_zero (i : α ⊕ β) {t : ℝ} (ht : i.isLeft → t ∈ Ioo (0 : ℝ) 1) :
    ∃ c, weight i c t ≠ 0 := by
  rcases i with i | j
  · exact ⟨false, bump_ne_zero.2 (ht rfl)⟩
  · by_contra! h0
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [show Real.sin (2 * Real.pi * t) = 0 from h0 true,
      show Real.cos (2 * Real.pi * t) = 0 from h0 false] at h1
    norm_num at h1

/-- Inside the cube the weights of an arc tell its points apart. -/
theorem exists_weight_ne_arc (i : α) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : t ≠ t') :
    ∃ c, weight (.inl i : α ⊕ β) c t ≠ weight (.inl i : α ⊕ β) c t' := by
  by_contra! hb
  have h1 : bump t = bump t' := hb false
  have h2 : t * bump t = t' * bump t' := hb true
  rw [← h1, ← sub_eq_zero, ← sub_mul] at h2
  exact bump_ne_zero.2 ht ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h))

/-- The weights of a circle tell its points apart. -/
theorem exists_weight_ne_circle (j : β) {t t' : ℝ} (h : ∀ n : ℤ, t' ≠ t + n) :
    ∃ c, weight (.inr j : α ⊕ β) c t ≠ weight (.inr j : α ⊕ β) c t' := by
  by_contra! hb
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (hb false) (hb true))
  rw [← mul_sub] at hn
  have h1 : t - t' = n := mul_left_cancel₀ Real.two_pi_pos.ne' hn
  exact h (-n) (by push_cast; linarith)

/-- Inside the cube the weights change. -/
theorem exists_deriv_weight_ne_zero (i : α ⊕ β) {t : ℝ} (ht : i.isLeft → t ∈ Ioo (0 : ℝ) 1) :
    ∃ c, deriv (weight i c) t ≠ 0 := by
  rcases i with i | j
  · by_contra! hb
    have hd : HasDerivAt bump (deriv bump t) t :=
      (contDiff_bump.differentiable (by simp) t).hasDerivAt
    have h1 : deriv bump t = 0 := hb false
    have h2 : deriv (fun t => t * bump t) t = 0 := hb true
    refine bump_ne_zero.2 (ht rfl) ?_
    have h4 := h2.symm.trans ((hasDerivAt_id' t).fun_mul hd).deriv
    simpa [h1] using h4.symm
  · have h2π : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h1 : deriv (weight (.inr j : α ⊕ β) true) t = Real.cos (2 * Real.pi * t) * (2 * Real.pi) :=
      h2π.sin.deriv
    have h2 : deriv (weight (.inr j : α ⊕ β) false) t =
        -Real.sin (2 * Real.pi * t) * (2 * Real.pi) := h2π.cos.deriv
    obtain ⟨_ | _, hb⟩ := exists_weight_ne_zero (.inr j : α ⊕ β) ht
    · exact ⟨true, h1 ▸ mul_ne_zero hb Real.two_pi_pos.ne'⟩
    · exact ⟨false, h2 ▸ mul_ne_zero (neg_ne_zero.2 hb) Real.two_pi_pos.ne'⟩

/-- **A common system in general position.**  In a cube of dimension at least four there is one for
any two systems of curves with corresponding ends. -/
theorem exists_isSkew [Finite α] [Finite β] (hk : 2 ≤ k)
    {A : Bool → α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    {P : Bool → Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
    (hA : ∀ m i, ContDiff ℝ ∞ (A m i)) (hAp : ∀ m i, Periodic (A m i) (period i))
    (hE : ∀ m, HasEnds e (P m) (A m)) :
    ∃ (Q : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2)))
      (G : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))), (∀ i, ContDiff ℝ ∞ (G i)) ∧
        (∀ i, Periodic (G i) (period i)) ∧ HasEnds e Q G ∧ ∀ m, IsSkew (A m) G := by
  -- the squeezed middle of the two systems
  let C : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun i t =>
    squeeze (A false i t + (1 / 2 : ℝ) • (A true i t - A false i t))
  have hC : ∀ i, ContDiff ℝ ∞ (C i) := fun i =>
    contDiff_squeeze.comp ((hA false i).add ((contDiff_const (c := (1 / 2 : ℝ))).smul
      ((hA true i).sub (hA false i))))
  have hCp : ∀ i, Periodic (C i) (period i) := fun i t => by
    simp only [C, hAp false i t, hAp true i t]
  have hE' := (hE false).interpolate (hE true) (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  let Q : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2)) := fun z =>
    squeeze (P false z + (1 / 2 : ℝ) • (P true z - P false z))
  have hEC : HasEnds e Q C := hE'.squeeze
  obtain ⟨δ, hδ, hmargin⟩ := hEC.exists_margin (fun i => (hC i).continuous) fun j => hCp (.inr j)
  obtain ⟨v, hv, hgen⟩ := exists_generic_target (by simpa using hk) hA hC contDiff_weight
    (show 0 < min (δ / 2) (1 / 8) by positivity)
  let G : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun i t => C i t + ∑ c, weight i c t • v i c
  have hsmall : ∀ i t (l : Fin (k + 2)), |G i t l - C i t l| < min δ (1 / 4) := fun i t l => by
    have h1 : ∀ c, ‖weight i c t • v i c‖ ≤ ‖v i c‖ := fun c => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one i c t)
    have h2 : G i t l - C i t l = (∑ c, weight i c t • v i c) l := by
      simp only [G, PiLp.add_apply]
      ring
    rw [h2, ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le (∑ c, weight i c t • v i c) l).trans_lt ?_
    rw [Fintype.sum_bool]
    have h3 := norm_add_le (weight i true t • v i true) (weight i false t • v i false)
    have h4 := hv i true
    have h5 := hv i false
    have h6 : min (δ / 2) (1 / 8) = min δ (1 / 4) / 2 := by
      rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith [h1 true, h1 false]
  have hheight : ∀ i t, (A false i t + (1 / 2 : ℝ) • (A true i t - A false i t)) height ∈
      Ioo (0 : ℝ) 1 → G i t height ∈ Ioo (0 : ℝ) 1 := fun i t h => by
    have h1 := (abs_lt.1 ((hsmall i t height).trans_le (min_le_right _ _)))
    rw [show C i t height = _ from squeeze_apply_height _] at h1
    constructor <;> linarith [h.1, h.2, h1.1, h1.2]
  obtain ⟨h₁, h₂, h₃⟩ : (∀ m (i j : α ⊕ β), i ≠ j → ∀ t, (∃ c, weight i c t ≠ 0) → ∀ t' (r : ℝ),
      G i t - G j t' ≠ r • (A m i t - A m j t')) ∧
    (∀ m i t t', (∃ c, weight i c t ≠ weight i c t') →
        ∀ r : ℝ, G i t - G i t' ≠ r • (A m i t - A m i t')) ∧ ∀ m i t,
          (∃ c, deriv (weight i c) t ≠ 0) → ∀ r : ℝ, deriv (G i) t ≠ r • deriv (A m i) t := by
    have h := hgen G fun _ _ => rfl
    exact ⟨fun m i j hij t ht t' r => (h m r).1 i j t t' hij ht,
      fun m i t t' ht r => (h m r).2.1 i t t' ht, fun m i t ht r => (h m r).2.2 i t ht⟩
  have hcirc : ∀ (j : β) (c : Bool), Periodic (weight (.inr j : α ⊕ β) c) 1 := fun j c t => by
    cases c <;> simp [weight, mul_add]
  refine ⟨Q, G, fun i => (hC i).add (ContDiff.sum fun c _ => (contDiff_weight i c).smul
    contDiff_const), fun i t => ?_, ?_, fun m => {
      ne := fun {i j} hij {t} ht t' r => h₁ m i j hij t (exists_weight_ne_zero _ ht) t' r
      arc_ne := fun i {t t'} ht h r => h₂ m _ t t' (exists_weight_ne_arc i ht h) r
      circle_ne := fun j {t t'} h r => h₂ m _ t t' (exists_weight_ne_circle j h) r
      deriv_ne := fun i {t} ht r => h₃ m i t (exists_deriv_weight_ne_zero i ht) r }⟩
  · rcases i with i | j
    · simp
    · simp only [G, hCp (.inr j) t]
      exact congrArg _ (Finset.sum_congr rfl fun c _ => by
        rw [show weight (.inr j : α ⊕ β) c (t + period (.inr j : α ⊕ β)) = _ from hcirc j c t])
  · refine { hEC with
      beyond_eq := fun i ε => ?_
      arc_inside := fun i t ht => hheight _ t (hE'.arc_inside i t ht)
      circle_inside := fun j t => hheight _ t (hE'.circle_inside j t)
      mem_Ioo := fun i t l => hmargin i t l _ ((hsmall i t _).trans_le (min_le_left _ _)) }
    obtain ⟨c, hc, h⟩ := hEC.beyond_eq i ε
    refine ⟨c, hc, fun u hu => ?_⟩
    rw [← h u hu]
    simp [G, weight_eq_zero i _ (beyond_notMem ε hu)]

end FieldTheoryResults.FramedCurves
