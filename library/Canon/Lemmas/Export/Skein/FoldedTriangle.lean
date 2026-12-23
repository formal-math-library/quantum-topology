/-
The half-plane without one interior point, as a folded ideal triangle, with closed bands in it.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Skein.MarkedLink
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The once punctured half-plane as a folded triangle

Two sides of one ideal triangle are glued to each other and give the closed unit disc without its
centre and the point `-1`; the map `z ↦ (1 - z) / (1 + z)` carries it to the half-plane without the
point `(1, 0)`. The third side becomes the edge line and the glued sides the ray from `(1, 0)`
away from this line.

## Main definitions

* `Export.FoldedTriangle.surface`, `Export.FoldedTriangle.triangulation`;
* `Export.FoldedTriangle.loopBand g`: for a profile `g` the annulus of circles of radius
  `1/2 + g s` round the puncture at height `s`; it is flat exactly where `g' ≠ 0`.
-/

open Set
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Export.FoldedTriangle

open Skein Skein.HalfPlaneBand

/-- The half-plane without the point `(1, 0)`. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{pt 1 0}ᶜ, haveI : T1Space (EuclideanHalfSpace 2) :=
    Topology.IsEmbedding.subtypeVal.t1Space
    isOpen_compl_singleton⟩

/-- The surface consists of the points other than `(1, 0)`. -/
theorem mem_surface_iff {u : EuclideanHalfSpace 2} :
    u ∈ surface ↔ ¬(u.val 0 = 1 ∧ u.val 1 = 0) := by
  show u ≠ pt 1 0 ↔ _
  rw [Ne, not_iff_not]
  constructor
  · rintro rfl
    simp [pt_val]
  · rintro ⟨h0, h1⟩
    apply EuclideanHalfSpace.ext
    rw [pt_val]
    ext i
    fin_cases i <;> simp [h0, h1]

/-- The angle of the image of a point of the triangle. -/
def angle (x : Fin 3 → ℝ) : ℝ := π * (2 * (x 1 / (x 0 + x 1)) - 1)

/-- The point of the disc under a point of the triangle. -/
def fold (x : Fin 3 → ℝ) : ℂ :=
  ((x 0 + x 1 : ℝ) : ℂ) * Complex.exp ((angle x : ℂ) * Complex.I)

/-- The barycentric coordinates are nonnegative with sum one. -/
theorem coords {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 :=
  ⟨hx.1 0, hx.1 1, hx.1 2, by simpa [Fin.sum_univ_three] using hx.2⟩

/-- The radius of the image is `x₀ + x₁`. -/
theorem norm_fold {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) : ‖fold x‖ = x 0 + x 1 := by
  obtain ⟨h0, h1, -⟩ := coords hx
  rw [fold, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- The angle lies in `[-π, π]`. -/
theorem angle_mem {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    -π ≤ angle x ∧ angle x ≤ π := by
  obtain ⟨h0, h1, -⟩ := coords hx
  have ha : 0 ≤ x 1 / (x 0 + x 1) := div_nonneg h1 (by linarith)
  have hb : x 1 / (x 0 + x 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  unfold angle
  constructor <;> nlinarith [Real.pi_pos]

/-- No point of the ideal triangle is over the centre. -/
theorem radius_pos (x : Surface.idealTriangle) : 0 < x.1 0 + x.1 1 := by
  obtain ⟨h0, h1, h2, hs⟩ := coords x.2.1
  have := lt_of_le_of_ne (by linarith : x.1 2 ≤ 1) (x.2.2 2)
  linarith

/-- Two points of the triangle have one image exactly when they are equal or glued. -/
theorem fold_eq_iff (x y : Surface.idealTriangle) :
    fold x.1 = fold y.1 ↔ x = y ∨
      (x.1 0 = 0 ∧ y.1 1 = 0 ∧ y.1 2 = x.1 2 ∧ y.1 0 = x.1 1) ∨
        (x.1 1 = 0 ∧ y.1 0 = 0 ∧ y.1 1 = x.1 0 ∧ y.1 2 = x.1 2) := by
  obtain ⟨hx0, hx1, hx2, hxs⟩ := coords x.2.1
  obtain ⟨hy0, hy1, hy2, hys⟩ := coords y.2.1
  have hrx := radius_pos x
  have hry := radius_pos y
  constructor
  · intro h
    have hr : x.1 0 + x.1 1 = y.1 0 + y.1 1 := by
      rw [← norm_fold x.2.1, ← norm_fold y.2.1, h]
    unfold fold at h
    rw [hr] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hry.ne') h)
    have hk' : angle x.1 = angle y.1 + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    have hab : x.1 1 / (x.1 0 + x.1 1) = y.1 1 / (y.1 0 + y.1 1) + k := by
      unfold angle at hk'
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
      linarith
    have he : x.1 1 = y.1 1 + k * (y.1 0 + y.1 1) := by
      rw [← hr] at hab ⊢
      field_simp at hab
      linarith
    have hk1 : (k : ℝ) ≤ 1 := by nlinarith
    have hk2 : (-1 : ℝ) ≤ k := by nlinarith
    have hk1' : k ≤ 1 := by exact_mod_cast hk1
    have hk2' : -1 ≤ k := by exact_mod_cast hk2
    interval_cases k
    · push_cast at he
      exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · push_cast at he
      refine Or.inl (Subtype.ext (funext fun i => ?_))
      fin_cases i
      · show x.1 0 = y.1 0
        linarith
      · show x.1 1 = y.1 1
        linarith
      · show x.1 2 = y.1 2
        linarith
    · push_cast at he
      exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · have key : ∀ u v : Surface.idealTriangle, u.1 0 = 0 → v.1 1 = 0 → v.1 0 = u.1 1 →
        fold u.1 = fold v.1 := by
      intro u v hu hv huv
      have hu' : u.1 1 ≠ 0 := by have := radius_pos u; rw [hu, zero_add] at this; exact this.ne'
      simp only [fold, angle, hu, hv, huv, zero_add, add_zero, zero_div, mul_zero, zero_sub,
        div_self hu']
      norm_num [Complex.exp_neg]
    rintro (rfl | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · rfl
    · exact key x y a b d
    · exact (key y x b a c.symm).symm

/-- The image is the centre or `-1` exactly at the vertices. -/
theorem fold_mark_iff {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    fold x = 0 ∨ fold x = -1 ↔ ∃ i, x i = 1 := by
  obtain ⟨h0, h1, h2, hs⟩ := coords hx
  constructor
  · rintro (h | h)
    · have := norm_fold hx
      rw [h, norm_zero] at this
      exact ⟨2, by linarith⟩
    · have hr := norm_fold hx
      rw [h, norm_neg, norm_one] at hr
      rw [fold, ← hr, Complex.ofReal_one, one_mul, ← Complex.exp_pi_mul_I] at h
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
      have hk' : angle x = π + k * (2 * π) := by simpa using congrArg Complex.im hk
      have he : x 1 = 1 + k := by
        unfold angle at hk'
        rw [← hr, div_one] at hk'
        refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
        linarith
      have hk1 : (k : ℝ) ≤ 0 := by linarith
      have hk2 : (-1 : ℝ) ≤ k := by linarith
      have hk1' : k ≤ 0 := by exact_mod_cast hk1
      have hk2' : -1 ≤ k := by exact_mod_cast hk2
      interval_cases k
      · exact ⟨0, by push_cast at he; linarith⟩
      · exact ⟨1, by push_cast at he; linarith⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · change x 0 = 1 at hi
      have e : x 1 = 0 := by linarith
      right
      simp [fold, angle, hi, e, Complex.exp_neg]
    · change x 1 = 1 at hi
      have e : x 0 = 0 := by linarith
      right
      norm_num [fold, angle, hi, e]
    · change x 2 = 1 at hi
      left
      simp [fold, show x 0 + x 1 = 0 by linarith]

/-- The folding reaches every point of the disc other than the centre. -/
theorem exists_fold {z : ℂ} (hz : ‖z‖ ≤ 1) (h0 : z ≠ 0) :
    ∃ x : stdSimplex ℝ (Fin 3), fold x.1 = z := by
  have ha := Complex.arg_mem_Ioc z
  obtain ⟨a, hdef⟩ : ∃ a : ℝ, (Complex.arg z / π + 1) / 2 = a := ⟨_, rfl⟩
  have haz : π * (2 * a - 1) = Complex.arg z := by
    rw [← hdef]
    field_simp
    ring
  have ha0 : 0 ≤ a := by
    rcases le_or_gt 0 a with h | h
    · exact h
    · nlinarith [Real.pi_pos, ha.1]
  have ha1 : a ≤ 1 := by
    rcases le_or_gt a 1 with h | h
    · exact h
    · nlinarith [Real.pi_pos, ha.2]
  refine ⟨⟨![(1 - a) * ‖z‖, a * ‖z‖, 1 - ‖z‖], ⟨fun i => ?_, ?_⟩⟩, ?_⟩
  · fin_cases i
    · exact mul_nonneg (by linarith) (norm_nonneg z)
    · exact mul_nonneg ha0 (norm_nonneg z)
    · show 0 ≤ 1 - ‖z‖
      linarith
  · simp [Fin.sum_univ_three]
    ring
  · have e : (1 - a) * ‖z‖ + a * ‖z‖ = ‖z‖ := by ring
    show fold ![(1 - a) * ‖z‖, a * ‖z‖, 1 - ‖z‖] = z
    simp only [fold, angle, Matrix.cons_val_zero, Matrix.cons_val_one, e,
      mul_div_assoc, div_self (norm_ne_zero_iff.2 h0), mul_one, haz]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- The folding is continuous on the closed triangle. -/
theorem continuous_fold : Continuous fun x : stdSimplex ℝ (Fin 3) => fold x.1 := by
  have hc : ∀ i : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hr : Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 0 + x.1 1 := (hc 0).add (hc 1)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : x.1 0 + x.1 1 = 0
  · have h0 : fold x.1 = 0 := norm_eq_zero.1 ((norm_fold x.2).trans h)
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun y => (norm_fold y.2).le) ?_
    have := hr.tendsto x
    rwa [h] at this
  · unfold fold angle
    exact (Complex.continuous_ofReal.continuousAt.comp hr.continuousAt).mul
      (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((continuousAt_const.mul
          ((hc 1).continuousAt.div hr.continuousAt h)).sub continuousAt_const))).mul
            continuousAt_const))

/-- The closed unit disc. -/
abbrev Disc : Type := Metric.closedBall (0 : ℂ) 1

/-- The two marked points of the disc. -/
def corners : Set Disc := {y | y.1 = 0 ∨ y.1 = -1}

/-- The labels of the sides: the sides `1` and `2` are glued. -/
def side : Unit → Fin 3 → Fin 2 := fun _ => ![0, 1, 1]

/-- The folding identifies exactly the glued points. -/
theorem disc_glue_iff (p q : (_ : Unit) × Surface.idealTriangle) :
    fold p.2.1 = fold q.2.1 ↔ p = q ∨ Surface.SideGlued side p q := by
  obtain ⟨⟨⟩, x⟩ := p
  obtain ⟨⟨⟩, y⟩ := q
  rw [fold_eq_iff]
  constructor
  · rintro (rfl | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨1, 2, fun h => absurd (Prod.mk.inj h).2 (by decide : (1 : Fin 3) ≠ 2), rfl,
        a, b, c, d⟩
    · exact Or.inr ⟨2, 1, fun h => absurd (Prod.mk.inj h).2 (by decide : (2 : Fin 3) ≠ 1), rfl,
        a, b, c, d⟩
  · rintro (h | ⟨k, l, hne, hs, h1, h2, h3, h4⟩)
    · cases h
      exact Or.inl rfl
    · have hkl : k ≠ l := fun e => hne (by rw [e])
      have aux : ∀ k l : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) k = ![0, 1, 1] l → k ≠ l →
          (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) := by decide
      rcases aux k l hs hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)

/-- The folded triangle in the disc. -/
def discTriangulation : Surface.IdealTriangulation (cornersᶜ : Set Disc) Unit (Fin 2) :=
  Surface.IdealTriangulation.ofClosed corners side
    (fun e => by fin_cases e; exacts [⟨(), 0, rfl⟩, ⟨(), 1, rfl⟩])
    (by intro p q r; revert p q r; decide)
    (fun _ x => ⟨fold x.1, by
      rw [mem_closedBall_zero_iff, norm_fold x.2]
      obtain ⟨-, -, h2, hs⟩ := coords x.2
      linarith⟩)
    (fun _ => continuous_fold.subtype_mk fun x => by
      rw [mem_closedBall_zero_iff, norm_fold x.2]
      obtain ⟨-, -, h2, hs⟩ := coords x.2
      linarith)
    (fun y hy => by
      obtain ⟨x, hx⟩ := exists_fold (mem_closedBall_zero_iff.1 y.2) fun h => hy (Or.inl h)
      exact ⟨(), x, Subtype.ext hx⟩)
    (fun _ x => fold_mark_iff x.2)
    (fun p q => by rw [Subtype.mk.injEq]; exact disc_glue_iff p q)

/-- The map `z ↦ (1 - z) / (1 + z)`, its own inverse. -/
def cayley (z : ℂ) : ℂ := (1 - z) / (1 + z)

/-- The real part of `cayley`. -/
theorem cayley_re (z : ℂ) :
    (cayley z).re = (1 - Complex.normSq z) / Complex.normSq (1 + z) := by
  simp only [cayley, Complex.div_re, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.one_im, ← add_div]
  congr 1
  rw [Complex.normSq_apply]
  ring

/-- The imaginary part of `cayley`. -/
theorem cayley_im (z : ℂ) : (cayley z).im = -(2 * z.im) / Complex.normSq (1 + z) := by
  simp only [cayley, Complex.div_im, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.one_im, ← sub_div]
  congr 1
  ring

/-- `cayley` is its own inverse away from `-1`. -/
theorem cayley_cayley {z : ℂ} (h : 1 + z ≠ 0) : cayley (cayley z) = z := by
  unfold cayley
  field_simp
  ring

/-- `cayley` carries the disc to the half-plane. -/
theorem cayley_re_nonneg {z : ℂ} (h : ‖z‖ ≤ 1) : 0 ≤ (cayley z).re := by
  rw [cayley_re, Complex.normSq_eq_norm_sq]
  exact div_nonneg (by nlinarith [norm_nonneg z]) (Complex.normSq_nonneg _)

/-- `cayley` carries the half-plane to the disc. -/
theorem norm_cayley_le {z : ℂ} (h : 0 ≤ z.re) : ‖cayley z‖ ≤ 1 := by
  rw [cayley, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.one_im]
  nlinarith

/-- The coordinates of a point of the half-plane, as a complex number. -/
def coord (u : EuclideanHalfSpace 2) : ℂ := ⟨u.val 0, u.val 1⟩

/-- `coord` is a left inverse of `pt` on the half-plane. -/
theorem coord_pt {w : ℂ} (h : 0 ≤ w.re) : coord (pt w.re w.im) = w := by
  apply Complex.ext
  · simp [coord, pt_val, max_eq_left h]
  · simp [coord, pt_val]

/-- The half-plane avoids `-1`. -/
theorem one_add_coord_ne (u : EuclideanHalfSpace 2) : (1 : ℂ) + coord u ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp [coord] at this
  linarith [u.2]

/-- The disc without its marked points avoids `-1`. -/
theorem one_add_ne {y : Disc} (hy : y ∈ cornersᶜ) : (1 : ℂ) + y.1 ≠ 0 := fun h =>
  hy (Or.inr (eq_neg_of_add_eq_zero_right h))

/-- The disc without the two marked points is the once punctured half-plane. -/
def discHomeomorph : (cornersᶜ : Set Disc) ≃ₜ surface where
  toFun y := ⟨pt (cayley y.1.1).re (cayley y.1.1).im, by
    rw [mem_surface_iff, pt_val_zero, pt_val_one,
      max_eq_left (cayley_re_nonneg (mem_closedBall_zero_iff.1 y.1.2))]
    rintro ⟨hr, hi⟩
    have h1 : cayley y.1.1 = 1 := Complex.ext hr hi
    have := cayley_cayley (one_add_ne y.2)
    rw [h1] at this
    exact y.2 (Or.inl (by rw [← this]; simp [cayley]))⟩
  invFun u := ⟨⟨cayley (coord u.1), mem_closedBall_zero_iff.2 (norm_cayley_le u.1.2)⟩, by
    rintro (h | h)
    · refine mem_surface_iff.1 u.2 ?_
      have h' : coord u.1 = 1 := by
        rw [← cayley_cayley (one_add_coord_ne u.1), show cayley (coord u.1) = 0 from h]
        simp [cayley]
      exact ⟨congrArg Complex.re h', congrArg Complex.im h'⟩
    · have h' : cayley (coord u.1) = -1 := h
      rw [cayley, div_eq_iff (one_add_coord_ne u.1)] at h'
      have := congrArg Complex.re h'
      norm_num at this
      linarith⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    show cayley (coord (pt (cayley y.1.1).re (cayley y.1.1).im)) = y.1.1
    rw [coord_pt (cayley_re_nonneg (mem_closedBall_zero_iff.1 y.1.2)),
      cayley_cayley (one_add_ne y.2)]
  right_inv u := by
    apply Subtype.ext
    show pt (cayley (cayley (coord u.1))).re (cayley (cayley (coord u.1))).im = u.1
    rw [cayley_cayley (one_add_coord_ne u.1)]
    apply EuclideanHalfSpace.ext
    rw [pt_val]
    ext i
    fin_cases i <;> simp [coord, u.1.2]
  continuous_toFun := by
    have hv : Continuous fun y : (cornersᶜ : Set Disc) => y.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have hw : Continuous fun y : (cornersᶜ : Set Disc) => cayley y.1.1 :=
      (continuous_const.sub hv).div (continuous_const.add hv) fun y => one_add_ne y.2
    refine Continuous.subtype_mk ?_ _
    refine (𝓡∂ 2).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact Complex.continuous_re.comp hw
    · exact Complex.continuous_im.comp hw
  continuous_invFun := by
    have hv : ∀ i : Fin 2, Continuous fun u : surface => u.1.val i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hc : Continuous fun u : surface => coord u.1 :=
      Complex.equivRealProdCLM.symm.continuous.comp ((hv 0).prodMk (hv 1))
    exact (((continuous_const.sub hc).div (continuous_const.add hc)
      fun u => one_add_coord_ne u.1).subtype_mk _).subtype_mk _

/-- The triangulation of the once punctured half-plane by one folded triangle. -/
def triangulation : Surface.IdealTriangulation surface Unit (Fin 2) :=
  discTriangulation.congr discHomeomorph

/-- The coordinates of the point under a point of the triangle. -/
theorem faceMap_val (f : Unit) (x : Surface.idealTriangle) :
    (triangulation.faceMap f x).1.val 0 = (cayley (fold x.1)).re ∧
      (triangulation.faceMap f x).1.val 1 = (cayley (fold x.1)).im := by
  have hn : ‖fold x.1‖ ≤ 1 := by
    rw [norm_fold x.2.1]
    obtain ⟨-, -, h2, hs⟩ := coords x.2.1
    linarith
  have he : (triangulation.faceMap f x).1 = pt (cayley (fold x.1)).re (cayley (fold x.1)).im := rfl
  rw [he]
  exact ⟨(pt_val_zero _ _).trans (max_eq_left (cayley_re_nonneg hn)), pt_val_one _ _⟩

/-- On the glued sides the image is the negative of the radius. -/
theorem fold_of_side {x : Surface.idealTriangle} (h : x.1 0 = 0 ∨ x.1 1 = 0) :
    fold x.1 = -((x.1 0 + x.1 1 : ℝ) : ℂ) := by
  have hr := radius_pos x
  rcases h with h | h
  · rw [h, zero_add] at hr
    simp only [fold, angle, h, zero_add, div_self hr.ne']
    norm_num
  · simp [fold, angle, h, Complex.exp_neg]

/-- The edges: the edge `0` is in the edge line, the edge `1` in the ray `x > 1`, `y = 0`. -/
theorem coord_of_mem_edgeSet {e : Fin 2} {u : surface} (h : u ∈ triangulation.edgeSet e) :
    (e = 0 ∧ u.1.val 0 = 0) ∨ (e = 1 ∧ 1 < u.1.val 0 ∧ u.1.val 1 = 0) := by
  obtain ⟨f, k, x, hk, hx, rfl⟩ := h
  obtain ⟨e0, e1⟩ := faceMap_val f x
  obtain ⟨h0, h1, h2, hs⟩ := coords x.2.1
  rw [e0, e1]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · left
    refine ⟨hk.symm.trans rfl, ?_⟩
    have hx' : x.1 2 = 0 := hx
    rw [cayley_re, Complex.normSq_eq_norm_sq, norm_fold x.2.1,
      show x.1 0 + x.1 1 = 1 by linarith]
    simp
  all_goals
    right
    refine ⟨hk.symm.trans rfl, ?_⟩
    have hx' : x.1 0 = 0 ∨ x.1 1 = 0 := by first | exact Or.inl hx | exact Or.inr hx
    have hr := radius_pos x
    have hr1 : x.1 0 + x.1 1 < 1 := by
      rcases hx' with h | h
      · linarith [lt_of_le_of_ne (by linarith : x.1 1 ≤ 1) (x.2.2 1)]
      · linarith [lt_of_le_of_ne (by linarith : x.1 0 ≤ 1) (x.2.2 0)]
    rw [fold_of_side hx', cayley_re, cayley_im]
    generalize x.1 0 + x.1 1 = r at hr hr1
    simp only [Complex.normSq_apply, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero,
      mul_zero, zero_div, neg_mul_neg, and_true]
    rw [one_lt_div (by nlinarith)]
    nlinarith

/-- Below the ray the angle is positive, above it negative. -/
theorem compare_coords (f : Unit) (x : Surface.idealTriangle) :
    ((triangulation.faceMap f x).1.val 1 < 0 → x.1 0 < x.1 1) ∧
      (0 < (triangulation.faceMap f x).1.val 1 → x.1 1 < x.1 0) := by
  rw [(faceMap_val f x).2, cayley_im]
  have hr := radius_pos x
  have him : (fold x.1).im = (x.1 0 + x.1 1) * Real.sin (angle x.1) := by
    simp [fold, Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  obtain ⟨hl, hu⟩ := angle_mem x.2.1
  constructor
  · intro h
    by_contra hle
    have ha : angle x.1 ≤ 0 := by
      unfold angle
      have : x.1 1 / (x.1 0 + x.1 1) ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
      nlinarith [Real.pi_pos]
    have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le ha hl
    have : 0 ≤ -(2 * (fold x.1).im) / Complex.normSq (1 + fold x.1) :=
      div_nonneg (by rw [him]; nlinarith) (Complex.normSq_nonneg _)
    linarith
  · intro h
    by_contra hle
    have ha : 0 ≤ angle x.1 := by
      unfold angle
      have : 1 / 2 ≤ x.1 1 / (x.1 0 + x.1 1) := by rw [le_div_iff₀ hr]; linarith
      nlinarith [Real.pi_pos]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ha hu
    have : -(2 * (fold x.1).im) / Complex.normSq (1 + fold x.1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by rw [him]; nlinarith) (Complex.normSq_nonneg _)
    linarith

/-- The point `(3/2, 0)` lies on the edge `1`. -/
theorem mem_edgeSet_one {u : surface} (h0 : u.1.val 0 = 3 / 2) (h1 : u.1.val 1 = 0) :
    u ∈ triangulation.edgeSet 1 := by
  let x : Surface.idealTriangle := ⟨![1 / 5, 0, 4 / 5], ⟨fun i => by fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_three, Matrix.cons_val_two]⟩, fun i => by fin_cases i <;> norm_num⟩
  refine ⟨(), 2, x, show side () 2 = 1 from rfl, rfl, ?_⟩
  obtain ⟨e0, e1⟩ := faceMap_val () x
  have hf : fold x.1 = -((1 / 5 : ℝ) : ℂ) := by
    rw [fold_of_side (x := x) (Or.inr rfl)]
    norm_num [x]
  refine Subtype.ext (EuclideanHalfSpace.ext _ _ ?_)
  ext i
  fin_cases i
  · show (triangulation.faceMap () x).1.val 0 = u.1.val 0
    rw [e0, h0, hf, cayley_re]
    norm_num [Complex.normSq_apply]
  · show (triangulation.faceMap () x).1.val 1 = u.1.val 1
    rw [e1, h1, hf, cayley_im]
    simp

/-- The radius of the circle at height `s` for the profile `g`. -/
def radius (g : ℝ → ℝ) (s : ℝ) : ℝ := 1 / 2 + g s

/-- The first coordinate of the annulus. -/
def loopX (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 1 + radius g p.2 * Real.cos (2 * π * p.1)

/-- The second coordinate of the annulus. -/
def loopY (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := radius g p.2 * Real.sin (2 * π * p.1)

variable {g : ℝ → ℝ}

/-- The radii lie in `[1/4, 3/4]`. -/
theorem radius_mem (hg : ∀ s, |g s| ≤ 1 / 4) (s : ℝ) :
    1 / 4 ≤ radius g s ∧ radius g s ≤ 3 / 4 := by
  obtain ⟨h, h'⟩ := abs_le.1 (hg s)
  unfold radius
  constructor <;> linarith

/-- The circles lie off the edge line. -/
theorem loopX_pos (hg : ∀ s, |g s| ≤ 1 / 4) (p : ℝ × ℝ) : 0 < loopX g p := by
  obtain ⟨h, h'⟩ := radius_mem hg p.2
  unfold loopX
  nlinarith [Real.neg_one_le_cos (2 * π * p.1)]

/-- The circles have the given radius round `(1, 0)`. -/
theorem sq_loop (g : ℝ → ℝ) (p : ℝ × ℝ) :
    (loopX g p - 1) ^ 2 + loopY g p ^ 2 = radius g p.2 ^ 2 := by
  unfold loopX loopY
  linear_combination radius g p.2 ^ 2 * Real.cos_sq_add_sin_sq (2 * π * p.1)

/-- The circles avoid the puncture. -/
theorem loop_mem (hg : ∀ s, |g s| ≤ 1 / 4) (p : ℝ × ℝ) :
    pt (loopX g p) (loopY g p) ∈ surface := by
  rw [mem_surface_iff, pt_val_zero, pt_val_one, max_eq_left (loopX_pos hg p).le]
  rintro ⟨h0, h1⟩
  have h := sq_loop g p
  rw [h0, h1] at h
  nlinarith [radius_mem hg p.2]

/-- The point of the surface under a parameter of the annulus. -/
def loopPoint (hg : ∀ s, |g s| ≤ 1 / 4) (p : ℝ × ℝ) : surface :=
  ⟨pt (loopX g p) (loopY g p), loop_mem hg p⟩

/-- The annulus with profile `g`. -/
def loopBand (hg : ∀ s, |g s| ≤ 1 / 4) (p : ℝ × ℝ) : surface × ℝ := (loopPoint hg p, p.2)

variable (hg : ∀ s, |g s| ≤ 1 / 4)

/-- The first coordinate of a point of a circle. -/
theorem loopPoint_val_zero (p : ℝ × ℝ) : (loopPoint hg p).1.val 0 = loopX g p :=
  (pt_val_zero _ _).trans (max_eq_left (loopX_pos hg p).le)

/-- The second coordinate of a point of a circle. -/
theorem loopPoint_val_one (p : ℝ × ℝ) : (loopPoint hg p).1.val 1 = loopY g p := pt_val_one _ _

/-- The circles close up. -/
theorem loopPoint_add_one (t s : ℝ) : loopPoint hg (t + 1, s) = loopPoint hg (t, s) := by
  apply Subtype.ext
  show pt _ _ = pt _ _
  simp [loopX, loopY, mul_add]

/-- Two parameters at one height give one point exactly when they differ by an integer. -/
theorem loopPoint_eq_iff {t t' s : ℝ} :
    loopPoint hg (t, s) = loopPoint hg (t', s) ↔ ∃ k : ℤ, t' = t + k := by
  constructor
  · intro h
    have h0 : loopX g (t, s) = loopX g (t', s) := by
      rw [← loopPoint_val_zero hg, h, loopPoint_val_zero]
    have h1 : loopY g (t, s) = loopY g (t', s) := by
      rw [← loopPoint_val_one hg, h, loopPoint_val_one]
    have hr : radius g s ≠ 0 := by have := radius_mem hg s; linarith
    simp only [loopX, loopY, add_right_inj, mul_right_inj' hr] at h0 h1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
    refine ⟨-k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    apply Subtype.ext
    show pt _ _ = pt _ _
    simp [loopX, loopY, mul_add, show 2 * π * (k : ℝ) = k * (2 * π) by ring]

/-- The circles are smooth in the plane. -/
theorem contDiff_loop (hsm : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (loopX g) ∧ ContDiff ℝ ∞ (loopY g) := by
  unfold loopX loopY radius
  constructor <;> fun_prop

/-- The circles are smooth in the surface. -/
theorem contMDiff_loopPoint (hsm : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (loopPoint hg) := by
  intro p
  rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff]
  exact contMDiffOn_pt (contDiff_loop hsm).1.contDiffOn (contDiff_loop hsm).2.contDiffOn
    (fun q _ => (loopX_pos hg q).le) p (mem_univ p)

/-- The annulus lies in the interior. -/
theorem isInteriorPoint_loopBand (p : ℝ × ℝ) :
    ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (loopBand hg p) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : loopBand hg p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (surface × ℝ) := h
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h'
  have h'' : pt (loopX g p) (loopY g p) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := h'.1
  rw [pt_mem_boundary_iff] at h''
  linarith [loopX_pos hg p]

/-- The derivative of the circles in the plane. -/
theorem hasFDerivAt_loop (hsm : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    HasFDerivAt (loopX g)
        ((-(radius g p.2) * (2 * π) * Real.sin (2 * π * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (deriv g p.2 * Real.cos (2 * π * p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
      HasFDerivAt (loopY g)
        ((radius g p.2 * (2 * π) * Real.cos (2 * π * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (deriv g p.2 * Real.sin (2 * π * p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hr : HasFDerivAt (fun q : ℝ × ℝ => radius g q.2)
      (deriv g p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := ((hsm.differentiable (by simp)).differentiableAt (x := p.2)).hasDerivAt
    exact ((h.comp_hasFDerivAt p hasFDerivAt_snd).const_add _)
  have ha : HasFDerivAt (fun q : ℝ × ℝ => 2 * π * q.1)
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul _
  constructor
  · refine ((hr.mul ha.cos).const_add 1).congr_fderiv ?_
    ext <;> simp <;> ring
  · refine (hr.mul ha.sin).congr_fderiv ?_
    ext <;> simp <;> ring

/-- The derivative seen in the plane. -/
theorem mfderiv_val_comp {f : ℝ × ℝ → surface} {z : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f z) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (f q).1) z =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (f z)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f z) :=
  mfderiv_comp z ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero) hf

/-- The circles are immersed where the profile has nonzero derivative. -/
theorem injective_mfderiv_loopPoint (hsm : ContDiff ℝ ∞ g) {p : ℝ × ℝ} (h : deriv g p.2 ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (loopPoint hg) p) := by
  have hc := mfderiv_val_comp ((contMDiff_loopPoint hg hsm).mdifferentiableAt (x := p) (by simp))
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
      (fun q => (loopPoint hg q).1) p) := by
    rw [← mfderivWithin_univ]
    refine injective_mfderivWithin_pt (mem_univ p) (uniqueMDiffWithinAt_univ _)
      (hasFDerivAt_loop hsm p).1.hasFDerivWithinAt (hasFDerivAt_loop hsm p).2.hasFDerivWithinAt
      (fun q _ => (loopX_pos hg q).le) fun v h1 h2 => ?_
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
    have hs := Real.cos_sq_add_sin_sq (2 * π * p.1)
    have e2 : deriv g p.2 * v.2 = 0 := by
      linear_combination Real.cos (2 * π * p.1) * h1 + Real.sin (2 * π * p.1) * h2 -
        deriv g p.2 * v.2 * hs
    have e1 : radius g p.2 * (2 * π) * v.1 = 0 := by
      linear_combination -Real.sin (2 * π * p.1) * h1 + Real.cos (2 * π * p.1) * h2 -
        radius g p.2 * (2 * π) * v.1 * hs
    have hne : radius g p.2 * (2 * π) ≠ 0 := by
      have := (radius_mem hg p.2).1
      positivity
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hne) ((mul_eq_zero.1 e2).resolve_left h)
  intro v w hvw
  refine hinj ?_
  rw [hc]
  exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2)
    (loopPoint hg p)) hvw

/-- The annulus is a band. -/
theorem isBandFamily_loopBand (hsm : ContDiff ℝ ∞ g) :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => loopBand hg) := by
  have hp := contMDiff_loopPoint hg hsm
  refine ⟨fun _ => hp.prodMk contDiff_snd.contMDiff, fun _ t s => ?_, fun _ t s _ => ?_,
    fun i j t s t' s' _ _ h => ?_, fun _ t s _ => isInteriorPoint_loopBand hg _⟩
  · exact Prod.ext (loopPoint_add_one hg t s) rfl
  · -- the height detects the second variable and the angle the first one
    have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (loopBand hg) (t, s) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (loopPoint hg) (t, s)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      ((hp.mdifferentiableAt (x := (t, s)) (by simp)).hasMFDerivAt.prodMk
        hasFDerivAt_snd.hasMFDerivAt).mfderiv
    rw [hd]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := congrArg Prod.fst hv
    have h2 : v.2 = 0 := congrArg Prod.snd hv
    have hd' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (loopPoint hg q).1) (t, s) v = 0 := by
      rw [mfderiv_val_comp (hp.mdifferentiableAt (x := (t, s)) (by simp))]
      exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2)
        (loopPoint hg (t, s))) h1).trans (map_zero _)
    rw [← mfderivWithin_univ,
      show (fun q => (loopPoint hg q).1) = fun q => pt (loopX g q) (loopY g q) from rfl,
      (hasMFDerivWithinAt_pt (mem_univ (t, s))
      (hasFDerivAt_loop hsm _).1.hasFDerivWithinAt (hasFDerivAt_loop hsm _).2.hasFDerivWithinAt
      fun q _ => (loopX_pos hg q).le).mfderivWithin (uniqueMDiffWithinAt_univ _)] at hd'
    have e0 : planeMap (E' := ℝ × ℝ) _ _ v 0 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hd'
    have e1 : planeMap (E' := ℝ × ℝ) _ _ v 1 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hd'
    replace e0 := (planeMap_apply_zero (E' := ℝ × ℝ) _ _ v).symm.trans e0
    replace e1 := (planeMap_apply_one (E' := ℝ × ℝ) _ _ v).symm.trans e1
    change -radius g s * (2 * π) * Real.sin (2 * π * t) * v.1 +
      deriv g s * Real.cos (2 * π * t) * v.2 = 0 at e0
    change radius g s * (2 * π) * Real.cos (2 * π * t) * v.1 +
      deriv g s * Real.sin (2 * π * t) * v.2 = 0 at e1
    rw [h2, mul_zero, add_zero] at e0 e1
    have hs := Real.cos_sq_add_sin_sq (2 * π * t)
    have e : radius g s * (2 * π) * v.1 = 0 := by
      linear_combination -Real.sin (2 * π * t) * e0 + Real.cos (2 * π * t) * e1 -
        radius g s * (2 * π) * v.1 * hs
    have hne : radius g s * (2 * π) ≠ 0 := by
      have := (radius_mem hg s).1
      positivity
    exact Prod.ext ((mul_eq_zero.1 e).resolve_left hne) h2
  · obtain rfl : s = s' := congrArg Prod.snd h
    obtain ⟨k, hk⟩ := (loopPoint_eq_iff hg).1 (congrArg Prod.fst h)
    exact ⟨Subsingleton.elim _ _, rfl, k, hk⟩

/-- The annulus parametrises a marked link without ends. -/
theorem isMarkedLinkParam_loopBand (hsm : ContDiff ℝ ∞ g) :
    IsMarkedLinkParam (𝓡∂ 2) (∅ : Set surface) (fun _ : Fin 1 => loopBand hg)
      (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ) :=
  ⟨isBandSystem_elim0_right (isBandFamily_loopBand hg hsm), fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩

/-- The link of the annulus with profile `g`. -/
def loopLink (hsm : ContDiff ℝ ∞ g) : MarkedLink (𝓡∂ 2) (∅ : Set surface) :=
  ⟨bandSystemSet (fun _ : Fin 1 => loopBand hg) (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ),
    1, 0, _, _, isMarkedLinkParam_loopBand hg hsm, rfl⟩

/-- The middle circle of the annulus, for a profile with `g 0 = 0`. -/
def circle (hg : ∀ s, |g s| ≤ 1 / 4) (t : ℝ) : surface := loopPoint hg (t, 0)

/-- The circle meets only the folded edge, at integer parameters. -/
theorem circle_mem_edgeSet_iff (h0 : g 0 = 0) (t : ℝ) (e : Fin 2) :
    circle hg t ∈ triangulation.edgeSet e ↔ e = 1 ∧ ∃ k : ℤ, t = k := by
  have hx : (circle hg t).1.val 0 = 1 + 1 / 2 * Real.cos (2 * π * t) := by
    rw [circle, loopPoint_val_zero, loopX, radius, h0, add_zero]
  have hy : (circle hg t).1.val 1 = 1 / 2 * Real.sin (2 * π * t) := by
    rw [circle, loopPoint_val_one, loopY, radius, h0, add_zero]
  constructor
  · intro h
    rcases coord_of_mem_edgeSet h with ⟨-, hX⟩ | ⟨he, hX, hY⟩
    · rw [hx] at hX
      linarith [Real.neg_one_le_cos (2 * π * t)]
    refine ⟨he, ?_⟩
    rw [hy] at hY
    rw [hx] at hX
    have hs : Real.sin (2 * π * t) = 0 := by linarith
    have hc : Real.cos (2 * π * t) = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h | h
      · exact h
      · linarith
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
    exact ⟨k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)⟩
  · rintro ⟨rfl, k, rfl⟩
    have hc : Real.cos (2 * π * (k : ℝ)) = 1 := (Real.cos_eq_one_iff _).2 ⟨k, by ring⟩
    have hs : Real.sin (2 * π * (k : ℝ)) = 0 := by
      rw [show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi _
    exact mem_edgeSet_one (by rw [hx, hc]; norm_num) (by rw [hy, hs, mul_zero])

/-- The circle has period one. -/
theorem circle_eq_iff {s t : ℝ} : circle hg s = circle hg t ↔ ∃ k : ℤ, t = s + k :=
  loopPoint_eq_iff hg

/-- The circle crosses the folded edge transversely. -/
theorem circle_velocity_ne (h0 : g 0 = 0) (hsm : ContDiff ℝ ∞ g) {t : ℝ} {e : Fin 2}
    (he : circle hg t ∈ triangulation.edgeSet e) {γ : ℝ → surface} (hγ0 : γ 0 = circle hg t)
    (hγe : ∀ u, γ u ∈ triangulation.edgeSet e) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ univ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (circle hg) univ t (1 : ℝ) := by
  intro h
  obtain ⟨rfl, k, rfl⟩ := (circle_mem_edgeSet_iff hg h0 t e).1 he
  have hval : ∀ x : surface, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2)
      (Subtype.val : surface → EuclideanHalfSpace 2) x := fun x =>
    (contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (circle hg) (k : ℝ) :=
    ((contMDiff_loopPoint hg hsm).comp
      (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiableAt (by simp)
  have h1 : HasFDerivWithinAt (fun r => (γ r).1.val)
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (γ 0)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ univ 0)) univ 0 :=
    hasMFDerivWithinAt_halfSpace_iff.1
      ((hval _).hasMFDerivAt.comp_hasMFDerivWithinAt 0
        hd.mdifferentiableWithinAt.hasMFDerivWithinAt)
  have h2 : HasFDerivWithinAt (fun r => (circle hg r).1.val)
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (circle hg k)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (circle hg) univ (k : ℝ))) univ (k : ℝ) :=
    hasMFDerivWithinAt_halfSpace_iff.1
      ((hval _).hasMFDerivAt.comp_hasMFDerivWithinAt _
        hc.mdifferentiableWithinAt.hasMFDerivWithinAt)
  have p1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt 0
    h1).hasDerivWithinAt
  have p2 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt (k : ℝ)
    h2).hasDerivWithinAt
  have q1 : HasDerivWithinAt (fun r => (γ r).1.val 1) 0 univ 0 := by
    have hz : ∀ r, (γ r).1.val 1 = 0 := fun r => by
      rcases coord_of_mem_edgeSet (hγe r) with ⟨h, -⟩ | ⟨-, -, h⟩
      · exact absurd h (by decide)
      · exact h
    simp only [hz]
    exact hasDerivWithinAt_const _ _ _
  have q2 : HasDerivWithinAt (fun r => (circle hg r).1.val 1)
      (1 / 2 * (2 * π * Real.cos (2 * π * k))) univ (k : ℝ) := by
    have hy : (fun r => (circle hg r).1.val 1) = fun r => 1 / 2 * Real.sin (2 * π * r) :=
      funext fun r => by rw [circle, loopPoint_val_one, loopY, radius, h0, add_zero]
    rw [hy]
    refine HasDerivAt.hasDerivWithinAt ?_
    have := (((hasDerivAt_id (k : ℝ)).const_mul (2 * π)).sin).const_mul (1 / 2 : ℝ)
    simpa [mul_comm] using this
  have e1 := (uniqueDiffOn_univ 0 (mem_univ _)).eq_deriv _ p1 q1
  have e2 := (uniqueDiffOn_univ (k : ℝ) (mem_univ _)).eq_deriv _ p2 q2
  rw [hγ0] at e1
  have ev := congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (circle hg k) v)) h
  have e3 := e2.symm.trans (ev.symm.trans e1)
  have hc1 : Real.cos (2 * π * (k : ℝ)) = 1 := (Real.cos_eq_one_iff _).2 ⟨k, by ring⟩
  rw [hc1] at e3
  simp [Real.pi_ne_zero] at e3

/-- A piece of the circle inside the triangle runs from the side `2` to the side `1`. -/
theorem circle_piece (h0 : g 0 = 0) {f : Unit} {u v : ℝ}
    {η : unitInterval → Surface.idealTriangle} {k l : Fin 3} (huv : u < v) (hη : Continuous η)
    (hpos : ∀ τ, τ ≠ 0 → τ ≠ 1 → ∀ i, 0 < (η τ : Fin 3 → ℝ) i)
    (hface : ∀ τ : unitInterval, triangulation.faceMap f (η τ) = circle hg (u + τ * (v - u)))
    (hk : (η 0 : Fin 3 → ℝ) (k + 2) = 0) (hl : (η 1 : Fin 3 → ℝ) (l + 2) = 0) : k ≠ l := by
  have e0 : circle hg u ∈ triangulation.edgeSet (triangulation.side f k) :=
    ⟨f, k, η 0, rfl, hk, by simpa using hface 0⟩
  have e1 : circle hg v ∈ triangulation.edgeSet (triangulation.side f l) :=
    ⟨f, l, η 1, rfl, hl, by simpa using hface 1⟩
  obtain ⟨hk1, m, hu⟩ := (circle_mem_edgeSet_iff hg h0 _ _).1 e0
  obtain ⟨hl1, n, hv⟩ := (circle_mem_edgeSet_iff hg h0 _ _).1 e1
  have hmn : m < n := by
    rw [hu, hv] at huv
    exact_mod_cast huv
  have hnone : ¬ m + 1 < n := fun hlt => by
    have hlt' : (m : ℝ) + 1 < n := by exact_mod_cast hlt
    have hd : (0 : ℝ) < (n : ℝ) - m := by linarith
    let τ : unitInterval := ⟨1 / ((n : ℝ) - m), by positivity,
      by rw [div_le_one hd]; linarith⟩
    have h1 : circle hg (u + τ * (v - u)) ∈ triangulation.edgeSet 1 :=
      (circle_mem_edgeSet_iff hg h0 _ _).2 ⟨rfl, m + 1, by
        show u + 1 / ((n : ℝ) - m) * (v - u) = _
        rw [hu, hv]
        push_cast
        field_simp⟩
    rw [← hface τ] at h1
    refine Surface.IdealTriangulation.faceMap_notMem_edgeSet_of_pos _ (hpos τ ?_ ?_) 1 h1
    · intro h
      have : (1 : ℝ) / ((n : ℝ) - m) = 0 := congrArg Subtype.val h
      rw [div_eq_zero_iff] at this
      rcases this with h | h <;> linarith
    · intro h
      have : (1 : ℝ) / ((n : ℝ) - m) = 1 := congrArg Subtype.val h
      rw [div_eq_one_iff_eq hd.ne'] at this
      linarith
  have hnm : n = m + 1 := by omega
  subst hnm
  have hcv : ∀ τ : unitInterval, (triangulation.faceMap f (η τ)).1.val 1 =
      1 / 2 * Real.sin (2 * π * τ) := fun τ => by
    rw [hface, circle, loopPoint_val_one, loopY, radius, h0, add_zero, hu, hv]
    congr 1
    push_cast
    rw [show 2 * π * ((m : ℝ) + (τ : ℝ) * ((m : ℝ) + 1 - m)) = 2 * π * τ + m * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi]
  have hc : ∀ i : Fin 3, Continuous fun r : ℝ =>
      (η (projIcc 0 1 zero_le_one r) : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp (hη.comp continuous_projIcc))
  have hstart : (η 0 : Fin 3 → ℝ) 1 ≤ (η 0 : Fin 3 → ℝ) 0 := by
    have h := le_of_tendsto_of_tendsto ((hc 1).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      ((hc 0).tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    · simpa [projIcc_left] using h
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, by linarith [hr.2]⟩
    refine ((compare_coords f _).2 ?_).le
    rw [hcv, projIcc_of_mem _ hr']
    exact mul_pos one_half_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hr.1])
      (by nlinarith [Real.pi_pos, hr.2]))
  have hstop : (η 1 : Fin 3 → ℝ) 0 ≤ (η 1 : Fin 3 → ℝ) 1 := by
    have h := le_of_tendsto_of_tendsto ((hc 0).tendsto 1 |>.mono_left nhdsWithin_le_nhds)
      ((hc 1).tendsto 1 |>.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    · simpa [projIcc_right] using h
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2.le⟩
    refine ((compare_coords f _).1 ?_).le
    rw [hcv, projIcc_of_mem _ hr']
    refine mul_neg_of_pos_of_neg one_half_pos ?_
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, hr.2])
      (by nlinarith [Real.pi_pos, hr.1])
  intro hkl
  obtain ⟨a0, a1, a2, as⟩ := coords (η 0).2.1
  obtain ⟨b0, b1, b2, bs⟩ := coords (η 1).2.1
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · exact absurd (show side f 0 = 1 from hk1) (by simp [side])
  · have hk' : (η 0 : Fin 3 → ℝ) 0 = 0 := hk
    exact (η 0).2.2 2 (by linarith)
  · subst hkl
    have hl' : (η 1 : Fin 3 → ℝ) 1 = 0 := hl
    exact (η 1).2.2 2 (by linarith)

/-- If `g' 0 = 0` no bands with the same points are flat. -/
theorem not_flat_of_deriv_eq_zero (hsm : ContDiff ℝ ∞ g) (hd : deriv g 0 = 0) {p q : ℕ}
    {c : Fin p → ℝ × ℝ → surface × ℝ} {a : Fin q → ℝ × ℝ → surface × ℝ}
    (h : IsMarkedLinkParam (𝓡∂ 2) (∅ : Set surface) c a)
    (hL : (loopLink hg hsm).1 = bandSystemSet c a) :
    ∃ i, ∃ z : ℝ × ℝ, |z.2| ≤ 1 ∧
      ¬Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun w => (c i w).1) z) := by
  have hloop : bandSystemSet c a =
      bandSet (fun _ : Fin 1 => loopBand hg) := by
    rw [← hL]
    exact bandSystemSet_elim0_right _
  have hmem : loopBand hg (0, 0) ∈ bandSystemSet c a := by
    rw [hloop]
    exact ⟨0, 0, 0, by simp, rfl⟩
  obtain ⟨i, t, s, hs, hz⟩ : loopBand hg (0, 0) ∈ bandSet c := by
    rcases hmem with h' | h'
    · exact h'
    · obtain ⟨j, -⟩ := mem_iUnion.1 h'
      obtain ⟨z, ⟨-, -, hz⟩, -⟩ := h.2.2.1 j 0 (by simp)
      exact absurd hz (notMem_empty _)
  refine ⟨i, (t, s), hs, fun hinj => ?_⟩
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc (-1 : ℝ) 1
  have hzS : ((t, s) : ℝ × ℝ) ∈ S := ⟨mem_univ _, abs_le.1 hs⟩
  have hS : UniqueDiffWithinAt ℝ S (t, s) :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) _ hzS
  have hci : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (c i) := h.1.1.1 i
  have hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun w => (c i w).1) (t, s) :=
    (contMDiff_fst.comp hci).mdifferentiableAt (by simp)
  obtain ⟨D, hDdef⟩ : ∃ D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      D = (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (c i (t, s)).1).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun w => (c i w).1) (t, s)) := ⟨_, rfl⟩
  have hD : HasFDerivWithinAt (fun w => (c i w).1.1.val) D S (t, s) := by
    rw [hDdef]
    exact hasMFDerivWithinAt_halfSpace_iff.1
      (((contMDiff_subtype_val (n := 1) _).mdifferentiableAt
          one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt
        (t, s) hP.hasMFDerivAt.hasMFDerivWithinAt)
  have hDinj : Function.Injective D := by
    intro v w hvw
    rw [hDdef] at hvw
    refine hinj ?_
    have hid : Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (Subtype.val : surface → EuclideanHalfSpace 2) (c i (t, s)).1) := by
      rw [Manifold.mfderiv_opens_subtype_val]
      exact fun a b h => h
    exact hid hvw
  have hH : DifferentiableAt ℝ (fun w => (c i w).2) (t, s) :=
    ((contMDiff_snd.comp hci).contDiff.differentiable (by simp)).differentiableAt
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt (t, s) hD
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt (t, s) hD
  have hz1 : (c i (t, s)).1 = loopPoint hg (0, 0) := congrArg Prod.fst hz
  have hz2 : (c i (t, s)).2 = 0 := congrArg Prod.snd hz
  have hr : HasFDerivWithinAt (fun w => radius g (c i w).2) (0 : ℝ × ℝ →L[ℝ] ℝ) S (t, s) := by
    have hg' : HasDerivAt g 0 (c i (t, s)).2 := by
      rw [hz2]
      simpa [hd] using ((hsm.differentiable (by simp)).differentiableAt (x := (0 : ℝ))).hasDerivAt
    have := (hg'.comp_hasFDerivWithinAt (t, s)
        (hH.hasFDerivAt.hasFDerivWithinAt (s := S))).const_add (1 / 2)
    simpa [radius, Function.comp_def] using this
  have hsq : ∀ w ∈ S, ((c i w).1.1.val 0 - 1) ^ 2 + (c i w).1.1.val 1 ^ 2 =
      radius g (c i w).2 ^ 2 := fun w hw => by
    have hw' : c i w ∈ bandSet (fun _ : Fin 1 => loopBand hg) := by
      rw [← hloop]
      exact Or.inl ⟨i, w.1, w.2, abs_le.2 hw.2, rfl⟩
    obtain ⟨j, t', s', -, he⟩ := hw'
    rw [← he]
    show ((loopPoint hg (t', s')).1.val 0 - 1) ^ 2 + (loopPoint hg (t', s')).1.val 1 ^ 2 = _
    rw [loopPoint_val_zero, loopPoint_val_one]
    exact sq_loop g (t', s')
  have hlhs := ((hx.sub_const 1).pow 2).add (hy.pow 2)
  have hrhs := (hr.pow 2).congr hsq (hsq _ hzS)
  have heq := hS.eq hlhs hrhs
  have hpx : (c i (t, s)).1.1.val 0 = 3 / 2 + g 0 := by
    rw [hz1, loopPoint_val_zero]
    simp [loopX, radius]
    ring
  have hpy : (c i (t, s)).1.1.val 1 = 0 := by
    rw [hz1, loopPoint_val_one]
    simp [loopY]
  have hrank : ∀ v, D v 0 = 0 := fun v => by
    have := DFunLike.congr_fun heq v
    simp [hpx, hpy] at this
    rcases this with h' | h'
    · exfalso
      have := (abs_le.1 (hg 0)).1
      linarith
    · exact h'
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (by simp)).1 hDinj
      (EuclideanSpace.single 0 1)
  have := hrank v
  have hv' : D v = EuclideanSpace.single 0 1 := hv
  rw [hv'] at this
  simp at this

/-- A profile with positive derivative. -/
def flatProfile (s : ℝ) : ℝ := Real.arctan s / 8

/-- A profile whose derivative vanishes at `0` only. -/
def foldProfile (s : ℝ) : ℝ := (Real.arctan s - s / (1 + s ^ 2)) / 16

/-- `flatProfile` is bounded by `1/4`. -/
theorem abs_flatProfile_le (s : ℝ) : |flatProfile s| ≤ 1 / 4 := by
  have h1 := Real.arctan_lt_pi_div_two s
  have h2 := Real.neg_pi_div_two_lt_arctan s
  have h3 := Real.pi_lt_d2
  rw [abs_le, flatProfile]
  constructor <;> linarith

/-- `foldProfile` is bounded by `1/4`. -/
theorem abs_foldProfile_le (s : ℝ) : |foldProfile s| ≤ 1 / 4 := by
  have h1 := Real.arctan_lt_pi_div_two s
  have h2 := Real.neg_pi_div_two_lt_arctan s
  have h3 := Real.pi_lt_d2
  have hd : 0 < 1 + s ^ 2 := by positivity
  have h4 : s / (1 + s ^ 2) ≤ 1 := by rw [div_le_one hd]; nlinarith [sq_nonneg (s - 1)]
  have h5 : -1 ≤ s / (1 + s ^ 2) := by rw [le_div_iff₀ hd]; nlinarith [sq_nonneg (s + 1)]
  rw [abs_le, foldProfile]
  constructor <;> linarith

/-- `flatProfile` is smooth. -/
theorem contDiff_flatProfile : ContDiff ℝ ∞ flatProfile :=
  Real.contDiff_arctan.div_const _

/-- `foldProfile` is smooth. -/
theorem contDiff_foldProfile : ContDiff ℝ ∞ foldProfile :=
  (Real.contDiff_arctan.sub (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
    fun s => by positivity)).div_const _

/-- `flatProfile` has no critical point. -/
theorem deriv_flatProfile_ne (s : ℝ) : deriv flatProfile s ≠ 0 := by
  have h : HasDerivAt flatProfile (1 / (1 + s ^ 2) / 8) s := (Real.hasDerivAt_arctan s).div_const _
  rw [h.deriv]
  positivity

/-- The derivative of `foldProfile`. -/
theorem deriv_foldProfile (s : ℝ) : deriv foldProfile s = s ^ 2 / (1 + s ^ 2) ^ 2 / 8 := by
  have hd : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
  have h : HasDerivAt foldProfile ((1 / (1 + s ^ 2) -
      (1 * (1 + s ^ 2) - s * (2 * s)) / (1 + s ^ 2) ^ 2) / 16) s := by
    refine ((Real.hasDerivAt_arctan s).sub ((hasDerivAt_id s).div ?_ hd)).div_const _
    simpa using ((hasDerivAt_id s).pow 2).const_add 1
  rw [h.deriv]
  field_simp
  ring

/-- The flat annulus round the puncture. -/
def circleLink : MarkedLink (𝓡∂ 2) (∅ : Set surface) :=
  loopLink abs_flatProfile_le contDiff_flatProfile

/-- The annulus round the puncture which stands upright along its middle circle. -/
def foldedLink : MarkedLink (𝓡∂ 2) (∅ : Set surface) :=
  loopLink abs_foldProfile_le contDiff_foldProfile

end Export.FoldedTriangle
