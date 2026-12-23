/-
The halves of the pair of pants above and below the real axis.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.PantsPaths
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Halves of the pair of pants

The real axis cuts the closed standard pair of pants into two hexagons.  Each of them can be
contracted: its points move away from the axis to the outer circle.  So paths in one half with the
same ends are homotopic.

## Main definition

* `AdditionalLemmas.Lego.PantsPaths.half`

## Main results

* `AdditionalLemmas.Lego.PantsPaths.homotopic_of_mem_half`
* `AdditionalLemmas.Lego.PantsPaths.exists_path_half`: paths in a half.
* `AdditionalLemmas.Lego.PantsPaths.exists_path_outer`: paths on the outer circle in a half.
-/

open Metric Set Surface
open Complex hiding mk
open scoped Manifold

noncomputable section

namespace AdditionalLemmas.Lego.PantsPaths

variable {s : ℤˣ} {z : ℂ}

/-- The half of the closed pair of pants on the side `s` of the real axis. -/
def half (s : ℤˣ) : Set ℂ :=
  {z | z ∈ closedPants ∧ 0 ≤ ((s : ℤ) : ℝ) * z.im}

/-- A sign has the square one. -/
theorem sign_mul_self (s : ℤˣ) : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- Each point lies in one of the halves. -/
theorem exists_mem_half (hz : z ∈ closedPants) : ∃ s, z ∈ half s := by
  rcases le_total 0 z.im with h | h
  · exact ⟨1, hz, by simpa⟩
  · exact ⟨-1, hz, by simpa⟩

/-- The points of the real axis lie in both halves. -/
theorem mem_half_of_im_eq_zero (hz : z ∈ closedPants) (h : z.im = 0) : z ∈ half s :=
  ⟨hz, by simp [h]⟩

/-- Points which lie in both halves are real. -/
theorem im_eq_zero {r : ℤˣ} (hrs : r ≠ s) (h1 : z ∈ half s) (h2 : z ∈ half r) : z.im = 0 := by
  have h1 := h1.2
  have h2 := h2.2
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or r with rfl | rfl <;>
    simp at hrs h1 h2 <;> linarith

/-- A half contains, with each point, those farther from the axis. -/
theorem mk_mem_half (hz : z ∈ half s) {y : ℝ} (h1 : s * z.im ≤ s * y) (h2 : z.re ^ 2 + y ^ 2 ≤ 4) :
    (⟨z.re, y⟩ : ℂ) ∈ half s := by
  obtain ⟨hz, h0⟩ := hz
  obtain ⟨-, h3, h4⟩ := mem_closedPants.1 hz
  have hs := sign_mul_self s
  have hy : z.im ^ 2 ≤ y ^ 2 := by
    have h := mul_self_le_mul_self h0 h1
    nlinarith
  have hn (w : ℂ) (hw : w.im = 0) : ‖z + w‖ ≤ ‖(⟨z.re, y⟩ : ℂ) + w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [add_re, add_im, hw, add_zero]
    linarith
  refine ⟨mem_closedPants.2 ⟨?_, h3.trans (hn 1 one_im), h4.trans ?_⟩, h0.trans h1⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm, normSq_mk]
    linarith
  · have := hn (-1) (by simp)
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at this

/-- The point of the outer circle in a half with the real part `x`. -/
def outerAt (s : ℤˣ) (x : ℝ) : ℂ :=
  ⟨x, s * √(4 - x ^ 2)⟩

/-- The points of the outer circle depend continuously on the real part. -/
theorem continuous_outerAt : Continuous (outerAt s) :=
  equivRealProdCLM.symm.continuous.comp (f := fun x : ℝ => (x, ((s : ℤ) : ℝ) * √(4 - x ^ 2)))
    (by fun_prop)

/-- The points lie on the outer circle. -/
theorem norm_outerAt {x : ℝ} (hx : x ^ 2 ≤ 4) : ‖outerAt s x‖ = 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm, outerAt, normSq_mk,
    mul_mul_mul_comm, sign_mul_self, Real.mul_self_sqrt (sub_nonneg.2 hx)]
  ring

/-- The points lie in the half. -/
theorem outerAt_mem_half {x : ℝ} (hx : x ^ 2 ≤ 4) : outerAt s x ∈ half s := by
  refine ⟨mem_of_far (by rw [norm_outerAt hx]; norm_num) (norm_outerAt hx).le, ?_⟩
  rw [outerAt, ← mul_assoc, sign_mul_self, one_mul]
  exact Real.sqrt_nonneg _

/-- Each point of the outer circle is given by its real part and its half. -/
theorem outerAt_re (hz : z ∈ half s) (h : ‖z‖ = 2) : outerAt s z.re = z := by
  have h1 : 4 - z.re ^ 2 = (s * z.im) ^ 2 := by
    have h2 := normSq_apply z
    rw [← Complex.sq_norm, h] at h2
    rw [mul_pow, sq ((s : ℤ) : ℝ), sign_mul_self]
    linarith
  refine Complex.ext rfl ?_
  rw [outerAt, h1, Real.sqrt_sq hz.2, ← mul_assoc, sign_mul_self, one_mul]

/-- The coordinates of the points of the disc. -/
theorem re_sq_le (h : ‖z‖ ≤ 2) : z.re ^ 2 + z.im ^ 2 ≤ 4 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm, normSq_apply] at h
  linarith

/-- A half can be contracted: first to the outer circle, then along it. -/
theorem contractibleSpace_half (s : ℤˣ) : ContractibleSpace (half s) := by
  have hre (z : half s) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 4 :=
    re_sq_le (mem_closedPants.1 z.2.1).1
  have hre' (z : half s) : (z : ℂ).re ^ 2 ≤ 4 := by nlinarith [hre z]
  let f : C(half s, half s) := ⟨fun z => ⟨outerAt s (z : ℂ).re, outerAt_mem_half (hre' z)⟩,
    (continuous_outerAt.comp (by fun_prop)).subtype_mk _⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨outerAt s 0, outerAt_mem_half (by norm_num)⟩, ContinuousMap.Homotopic.trans (g := f) ⟨{
    toFun := fun q =>
      ⟨⟨(q.2 : ℂ).re, (1 - q.1) * (q.2 : ℂ).im + q.1 * (outerAt s (q.2 : ℂ).re).im⟩, ?_⟩
    continuous_toFun := ?_
    map_zero_left := fun z => Subtype.ext (by simp)
    map_one_left := fun z => Subtype.ext (Complex.ext (by simp [f, outerAt]) (by simp [f])) }⟩ ⟨{
    toFun := fun q => ⟨outerAt s ((1 - q.1) * (q.2 : ℂ).re), outerAt_mem_half ?_⟩
    continuous_toFun := (continuous_outerAt.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by simp [f])
    map_one_left := fun z => Subtype.ext (by simp) }⟩⟩
  · -- the height of the outer circle
    have h1 := hre q.2
    have hs := sign_mul_self s
    have h4 := q.2.2.2
    have h5 := q.1.2.1
    have h6 := q.1.2.2
    set σ : ℝ := ((s : ℤ) : ℝ) with hσ
    set d := √(4 - (q.2 : ℂ).re ^ 2) with hd
    have h3 : σ * (q.2 : ℂ).im ≤ d := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, sq σ, hs]
      linarith
    have h2 : d ^ 2 = 4 - (q.2 : ℂ).re ^ 2 := Real.sq_sqrt (sub_nonneg.2 (hre' q.2))
    have h7 : σ * ((1 - q.1) * (q.2 : ℂ).im + q.1 * (σ * d)) =
        (1 - q.1) * (σ * (q.2 : ℂ).im) + q.1 * d := by
      linear_combination (q.1 : ℝ) * d * hs
    have h8 : (1 - q.1) * (σ * (q.2 : ℂ).im) + q.1 * d ≤ d := by nlinarith
    have h9 : σ * (q.2 : ℂ).im ≤ (1 - q.1) * (σ * (q.2 : ℂ).im) + q.1 * d := by
      nlinarith
    refine mk_mem_half q.2.2 (h9.trans h7.ge) ?_
    have h10 := mul_self_le_mul_self (h4.trans h9) h8
    rw [← h7, mul_mul_mul_comm, hs, one_mul] at h10
    change _ + ((1 - q.1) * (q.2 : ℂ).im + q.1 * (σ * d)) ^ 2 ≤ 4
    linarith
  · exact Continuous.subtype_mk (equivRealProdCLM.symm.continuous.comp
      (f := fun q : unitInterval × half s => ((q.2 : ℂ).re, _)) (by
        have : Continuous fun q : unitInterval × half s => (outerAt s (q.2 : ℂ).re).im :=
          continuous_im.comp (continuous_outerAt.comp (by fun_prop))
        fun_prop)) _
  · have h1 := hre' q.2
    have h5 := q.1.2.1
    have h6 := q.1.2.2
    rw [mul_pow]
    nlinarith [sq_nonneg (q.2 : ℂ).re, mul_nonneg h5 (sub_nonneg.2 h6)]

/-- Two paths in one half of the pair of pants are homotopic. -/
theorem homotopic_of_mem_half {p q : closedPants} {γ δ : Path p q} (hγ : ∀ t, (γ t : ℂ) ∈ half s)
    (hδ : ∀ t, (δ t : ℂ) ∈ half s) : γ.Homotopic δ :=
  have := contractibleSpace_half s
  homotopic_of_contractibleSpace (fun _ h => h.1) hγ hδ

/-- Two points of a half are joined in it. -/
theorem exists_path_half {p q : closedPants} (hp : (p : ℂ) ∈ half s) (hq : (q : ℂ) ∈ half s) :
    ∃ γ : Path p q, ∀ t, (γ t : ℂ) ∈ half s := by
  have := contractibleSpace_half s
  let γ := PathConnectedSpace.somePath (⟨p, hp⟩ : half s) ⟨q, hq⟩
  exact ⟨γ.map (f := fun z : half s => (⟨z, z.2.1⟩ : closedPants)) (by fun_prop), fun t => (γ t).2⟩

/-- Two points of the outer circle in a half are joined on the circle. -/
theorem exists_path_outer {p q : closedPants} (hp : (p : ℂ) ∈ half s) (hp2 : ‖(p : ℂ)‖ = 2)
    (hq : (q : ℂ) ∈ half s) (hq2 : ‖(q : ℂ)‖ = 2) :
    ∃ γ : Path p q, ∀ t, (γ t : ℂ) ∈ half s ∧ ‖(γ t : ℂ)‖ = 2 := by
  have h1 : (p : ℂ).re ^ 2 ≤ 4 := by nlinarith [re_sq_le hp2.le]
  have h2 : (q : ℂ).re ^ 2 ≤ 4 := by nlinarith [re_sq_le hq2.le]
  have h (t : unitInterval) : ((1 - t) * (p : ℂ).re + t * (q : ℂ).re) ^ 2 ≤ 4 := by
    have h3 := t.2.1
    have h4 := t.2.2
    nlinarith [mul_nonneg (mul_nonneg h3 (sub_nonneg.2 h4)) (sq_nonneg ((p : ℂ).re - (q : ℂ).re))]
  exact ⟨{ toFun := fun t => ⟨_, (outerAt_mem_half (s := s) (h t)).1⟩
           continuous_toFun := (continuous_outerAt.comp (by fun_prop)).subtype_mk _
           source' := Subtype.ext (by simp [outerAt_re hp hp2])
           target' := Subtype.ext (by simp [outerAt_re hq hq2]) },
    fun t => ⟨outerAt_mem_half (h t), norm_outerAt (h t)⟩⟩

/-- The points of the real axis in the pair of pants. -/
theorem ofReal_mem_closedPants {x : ℝ} :
    (x : ℂ) ∈ closedPants ↔ |x| ≤ 2 ∧ 1 / 2 ≤ |x + 1| ∧ 1 / 2 ≤ |x - 1| := by
  rw [mem_closedPants]
  norm_cast

/-- Two points of the real axis are joined on it if no hole lies between them. -/
theorem exists_path_axis {z w : closedPants} (hz : (z : ℂ).im = 0) (hw : (w : ℂ).im = 0)
    (h : ∀ x ∈ uIcc (z : ℂ).re (w : ℂ).re, (x : ℂ) ∈ closedPants) :
    ∃ γ : Path z w, ∀ t s, (γ t : ℂ) ∈ half s := by
  have hm (t : unitInterval) : (((1 - t) * (z : ℂ).re + t * (w : ℂ).re : ℝ) : ℂ) ∈ closedPants :=
    h _ (segment_eq_uIcc (z : ℂ).re (w : ℂ).re ▸
      ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, by ring, rfl⟩)
  exact ⟨{ toFun := fun t => ⟨_, hm t⟩
           continuous_toFun := by fun_prop
           source' := Subtype.ext (Complex.ext (by simp) (by simp [hz]))
           target' := Subtype.ext (Complex.ext (by simp) (by simp [hw])) },
    fun t s => mem_half_of_im_eq_zero (hm t) (ofReal_im _)⟩

/-- Two points of the real axis between the holes are joined on it. -/
theorem exists_path_middle {z w : closedPants} (hz : (z : ℂ).im = 0) (hz1 : |(z : ℂ).re| ≤ 1)
    (hw : (w : ℂ).im = 0) (hw1 : |(w : ℂ).re| ≤ 1) : ∃ γ : Path z w, ∀ t s, (γ t : ℂ) ∈ half s := by
  have h {z : closedPants} (hz : (z : ℂ).im = 0) (h1 : |(z : ℂ).re| ≤ 1) :
      (z : ℂ).re ∈ Icc (-1 / 2) (1 / 2) := by
    obtain ⟨-, h3, h4⟩ := ofReal_mem_closedPants.1
      ((Complex.ext rfl hz : (z : ℂ) = (z : ℂ).re) ▸ z.2)
    obtain ⟨h5, h6⟩ := abs_le.1 h1
    rw [abs_of_nonneg (by linarith)] at h3
    rw [abs_of_nonpos (by linarith)] at h4
    exact ⟨by linarith, by linarith⟩
  refine exists_path_axis hz hw fun x hx => ?_
  obtain ⟨h5, h6⟩ := uIcc_subset_Icc (h hz hz1) (h hw hw1) hx
  rw [ofReal_mem_closedPants, abs_of_nonneg (a := x + 1) (by linarith),
    abs_of_nonpos (a := x - 1) (by linarith), abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Two points of the circle of the right hole in a half are joined on the circle. -/
theorem exists_path_hole {z w : closedPants} (hz : (z : ℂ) ∈ half s) (hz1 : ‖(z : ℂ) - 1‖ = 1 / 2)
    (hw : (w : ℂ) ∈ half s) (hw1 : ‖(w : ℂ) - 1‖ = 1 / 2) :
    ∃ γ : Path z w, ∀ t, (γ t : ℂ) ∈ half s ∧ ‖(γ t : ℂ) - 1‖ = 1 / 2 := by
  have h {z : ℂ} (hz : z ∈ half s) (hz1 : ‖z - 1‖ = 1 / 2) :
      4 * (z - 1) ∈ half s ∧ ‖4 * (z - 1)‖ = 2 := by
    have h : ‖4 * (z - 1)‖ = 2 := by
      rw [norm_mul, hz1, norm_ofNat]
      norm_num
    refine ⟨⟨mem_of_far (by rw [h]; norm_num) h.le, ?_⟩, h⟩
    have := hz.2
    simp
    linarith
  obtain ⟨γ, hγ⟩ := exists_path_outer (p := ⟨_, (h hz hz1).1.1⟩) (q := ⟨_, (h hw hw1).1.1⟩)
    (h hz hz1).1 (h hz hz1).2 (h hw hw1).1 (h hw hw1).2
  have hn (t) : ‖1 + (γ t : ℂ) / 4 - 1‖ = 1 / 2 := by
    rw [add_sub_cancel_left, norm_div, (hγ t).2, norm_ofNat]
    norm_num
  have hm (t) : 1 + (γ t : ℂ) / 4 ∈ closedPants :=
    mem_of_near (.inl rfl) (hn t).ge (by rw [hn t]; norm_num)
  refine ⟨{ toFun := fun t => ⟨_, hm t⟩
            continuous_toFun := by fun_prop
            source' := Subtype.ext (by simp)
            target' := Subtype.ext (by simp) }, fun t => ⟨⟨hm t, ?_⟩, hn t⟩⟩
  have := (hγ t).1.2
  simp
  linarith

/-- The coordinates of the circle of the right hole. -/
theorem rightLoop_re_im (t : unitInterval) :
    (rightLoop t : ℂ).re = 1 + Real.sin (2 * Real.pi * t) / 2 ∧
      (rightLoop t : ℂ).im = -(Real.cos (2 * Real.pi * t) / 2) := by
  have h : (rightLoop t : ℂ) = 1 + (right - 1) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) :=
    rfl
  rw [h, coe_right, show (1 : ℂ) - Complex.I / 2 - 1 = ((-1 / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, mul_assoc, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_mul_re, Complex.I_mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  constructor <;> ring

/-- The seams to the outer circle lie in the lower half. -/
theorem outerSeams_mem_half (t : unitInterval) :
    (leftOuter t : ℂ) ∈ half (-1) ∧ (rightOuter t : ℂ) ∈ half (-1) := by
  have := t.2.1
  refine ⟨⟨(leftOuter t).2, ?_⟩, (rightOuter t).2, ?_⟩
  · rw [(leftOuter_re_im t).2]
    push_cast
    linarith
  · rw [(rightOuter_re_im t).2]
    push_cast
    linarith

/-- The pair of pants folded onto a half along the real axis. -/
def fold (s : ℤˣ) (z : ℂ) : ℂ :=
  ⟨z.re, s * |z.im|⟩

/-- The points of the half stay where they are. -/
theorem fold_eq (hz : z ∈ half s) : fold s z = z := by
  have h : |z.im| = s * z.im := by
    rw [← abs_of_nonneg hz.2, abs_mul]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  exact Complex.ext rfl (by rw [fold, h, ← mul_assoc, sign_mul_self, one_mul])

/-- All points come into the half. -/
theorem fold_mem_half (hz : z ∈ closedPants) : fold s z ∈ half s := by
  by_cases h : 0 ≤ ((s : ℤ) : ℝ) * z.im
  · rw [fold_eq ⟨hz, h⟩]
    exact ⟨hz, h⟩
  · have h' : (reflect ⟨z, hz⟩ : ℂ) ∈ half s := by
      refine ⟨(reflect ⟨z, hz⟩).2, ?_⟩
      change 0 ≤ ((s : ℤ) : ℝ) * -z.im
      linarith
    have e : fold s (reflect ⟨z, hz⟩) = fold s z := Complex.ext rfl (by
      change ((s : ℤ) : ℝ) * |-z.im| = s * |z.im|
      rw [abs_neg])
    rwa [← e, fold_eq h']

/-- The image of a half of the pair of pants is locally path-connected. -/
theorem locallyPathConnectedSpace_image_half {S : Type*} [TopologicalSpace S] [T2Space S]
    (F : C(closedPants, S)) (s : ℤˣ) :
    LocallyPathConnectedSpace (F '' {z | (z : ℂ) ∈ half s}) := by
  have : LocallyPathConnectedSpace closedPants := by
    rw [closedPants, ← PantsModel.carrier_eq]
    exact ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) PantsModel.Pants
  have : CompactSpace closedPants := by
    rw [closedPants, ← PantsModel.carrier_eq]
    exact PantsModel.pants.compactSpace rfl
  let g : closedPants → F '' {z | (z : ℂ) ∈ half s} := fun z =>
    ⟨F ⟨fold s z, (fold_mem_half z.2).1⟩, _, fold_mem_half z.2, rfl⟩
  have hf : Continuous (fold s) := equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (z.re, ((s : ℤ) : ℝ) * |z.im|)) (by fun_prop)
  have hg : Continuous g := Continuous.subtype_mk
    (F.continuous.comp ((hf.comp continuous_subtype_val).subtype_mk _)) _
  have hs : Function.Surjective g := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨z, Subtype.ext (congrArg F (Subtype.ext (fold_eq hz)))⟩
  exact (hg.isClosedMap.isQuotientMap hg hs).locallyPathConnectedSpace

end AdditionalLemmas.Lego.PantsPaths
