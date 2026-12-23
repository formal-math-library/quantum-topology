/-
The half-plane with two punctures on its edge, as an ideal triangle with a band across it.
-/
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Skein.MarkedLink
import Mathlib.Analysis.Real.Sqrt

/-!
# The twice punctured half-plane as an ideal triangle

The closed half-plane without the points `(0, -1/2)` and `(0, 1/2)` of its edge is one ideal
triangle, with the third vertex at infinity. The semicircular band from `(0, -1)` to `(0, 1)` is
a marked link in it, flat over an arc from the side `2` to the side `1`.

## Main definitions

* `Export.HalfPlaneTriangle.surface`, `Export.HalfPlaneTriangle.triangulation`;
* `Export.HalfPlaneTriangle.band`, `Export.HalfPlaneTriangle.marks`: the band and its two marked
  points; `Export.HalfPlaneTriangle.core`: its middle curve.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.HalfPlaneTriangle

open Skein Skein.HalfPlaneBand

/-- The two vertices on the edge of the half-plane. -/
def vertices : Set (EuclideanHalfSpace 2) := {pt 0 (-(1 / 2)), pt 0 (1 / 2)}

/-- The half-plane without the two vertices. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨verticesᶜ, haveI : T1Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t1Space
    ((finite_singleton (pt 0 (1 / 2))).insert _).isClosed.isOpen_compl⟩

/-- The surface consists of the points other than `(0, ±1/2)`. -/
theorem mem_surface_iff {u : EuclideanHalfSpace 2} :
    u ∈ surface ↔ ¬(u.val 0 = 0 ∧ |2 * u.val 1| = 1) := by
  have key : ∀ b : ℝ, u = pt 0 b ↔ u.val 0 = 0 ∧ u.val 1 = b := fun b => by
    constructor
    · rintro rfl
      simp [pt_val]
    · rintro ⟨h0, h1⟩
      apply EuclideanHalfSpace.ext
      rw [pt_val]
      ext i
      fin_cases i <;> simp [h0, h1]
  show u ∉ vertices ↔ _
  rw [vertices, mem_insert_iff, mem_singleton_iff, key, key, abs_eq zero_le_one]
  constructor
  · rintro h ⟨h0, h1 | h1⟩
    · exact h (Or.inr ⟨h0, by linarith⟩)
    · exact h (Or.inl ⟨h0, by linarith⟩)
  · rintro h (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact h ⟨h0, Or.inr (by linarith)⟩
    · exact h ⟨h0, Or.inl (by linarith)⟩

/-- The coordinates of a point of a triangle, as functions on it. -/
theorem coords (x : Surface.idealTriangle) :
    0 ≤ x.1 0 ∧ 0 ≤ x.1 1 ∧ 0 ≤ x.1 2 ∧ x.1 0 + x.1 1 + x.1 2 = 1 ∧ x.1 2 < 1 := by
  obtain ⟨hn, hs, hne⟩ := Surface.mem_idealTriangle_iff.1 x.2
  exact ⟨hn 0, hn 1, hn 2, hs, lt_of_le_of_ne (by linarith [hn 0, hn 1]) (hne 2)⟩

/-- The difference of two coordinates is at most their sum. -/
theorem abs_sub_le (x : Surface.idealTriangle) : |x.1 1 - x.1 0| ≤ x.1 0 + x.1 1 := by
  obtain ⟨h0, h1, -⟩ := coords x
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The first coordinate of the image of a point of the triangle. -/
def depth (x : Surface.idealTriangle) : ℝ :=
  x.1 2 * (x.1 0 + x.1 1 - |x.1 1 - x.1 0|) / (x.1 0 + x.1 1) ^ 3

/-- The image lies in the half-plane. -/
theorem depth_nonneg (x : Surface.idealTriangle) : 0 ≤ depth x := by
  obtain ⟨h0, h1, h2, -⟩ := coords x
  exact div_nonneg (mul_nonneg h2 (sub_nonneg.2 (abs_sub_le x))) (pow_nonneg (by linarith) 3)

/-- The point of the half-plane over a point of the triangle. -/
def toPlane (x : Surface.idealTriangle) : EuclideanHalfSpace 2 :=
  pt (depth x) ((x.1 1 - x.1 0) / (2 * (x.1 0 + x.1 1) ^ 2))

/-- The first coordinate of the image. -/
theorem toPlane_zero (x : Surface.idealTriangle) : (toPlane x).val 0 = depth x := by
  rw [toPlane, pt_val_zero, max_eq_left (depth_nonneg x)]

/-- The second coordinate of the image. -/
theorem toPlane_one (x : Surface.idealTriangle) :
    (toPlane x).val 1 = (x.1 1 - x.1 0) / (2 * (x.1 0 + x.1 1) ^ 2) := pt_val_one _ _

/-- The parameter `1 / (x₀ + x₁)` of a point, from its image. -/
def scale (X y : ℝ) : ℝ := (1 + |y| + Real.sqrt ((1 - |y|) ^ 2 + 4 * X)) / 2

/-- The parameter is the larger root of `(s - 1) (s - |y|) = X`. -/
theorem scale_spec {X : ℝ} (hX : 0 ≤ X) (y : ℝ) :
    1 ≤ scale X y ∧ |y| ≤ scale X y ∧ (scale X y - 1) * (scale X y - |y|) = X := by
  have hd : 0 ≤ (1 - |y|) ^ 2 + 4 * X := by positivity
  have hs := Real.sq_sqrt hd
  have hge : |(1 - |y|)| ≤ Real.sqrt ((1 - |y|) ^ 2 + 4 * X) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  obtain ⟨hl, hr⟩ := abs_le.1 hge
  unfold scale
  exact ⟨by linarith, by linarith, by nlinarith [hs]⟩

/-- The parameter is positive. -/
theorem scale_pos {X : ℝ} (hX : 0 ≤ X) (y : ℝ) : 0 < scale X y :=
  zero_lt_one.trans_le (scale_spec hX y).1

/-- The barycentric coordinates of the point over a point of the half-plane. -/
def baryFun (X y : ℝ) : Fin 3 → ℝ :=
  ![(scale X y - y) / (2 * scale X y ^ 2), (scale X y + y) / (2 * scale X y ^ 2),
    1 - 1 / scale X y]

/-- The barycentric coordinates of a point of the surface are those of a point of the triangle. -/
theorem baryFun_mem (u : surface) :
    baryFun (u.1.val 0) (2 * u.1.val 1) ∈ Surface.idealTriangle := by
  have hX : 0 ≤ u.1.val 0 := u.1.2
  set X := u.1.val 0
  set y := 2 * u.1.val 1 with hy
  obtain ⟨hp1, hpy, hpX⟩ := scale_spec hX y
  have hp := scale_pos hX y
  obtain ⟨hl, hr⟩ := abs_le.1 hpy
  have hu := mem_surface_iff.1 u.2
  rw [Surface.mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · fin_cases i
    · exact div_nonneg (by linarith) (by positivity)
    · exact div_nonneg (by linarith) (by positivity)
    · show 0 ≤ 1 - 1 / scale X y
      rw [sub_nonneg, div_le_one hp]
      exact hp1
  · simp only [baryFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring
  · fin_cases i
    · have h : (scale X y - y) / (2 * scale X y ^ 2) = 1 := hi
      rw [div_eq_one_iff_eq (by positivity)] at h
      have hq : scale X y = 1 := le_antisymm (by nlinarith) hp1
      exact hu ⟨show X = 0 by rw [← hpX, hq]; ring,
        show |y| = 1 by rw [abs_of_nonpos] <;> nlinarith⟩
    · have h : (scale X y + y) / (2 * scale X y ^ 2) = 1 := hi
      rw [div_eq_one_iff_eq (by positivity)] at h
      have hq : scale X y = 1 := le_antisymm (by nlinarith) hp1
      exact hu ⟨show X = 0 by rw [← hpX, hq]; ring,
        show |y| = 1 by rw [abs_of_nonneg] <;> nlinarith⟩
    · have h : 1 - 1 / scale X y = 1 := hi
      have : 0 < 1 / scale X y := by positivity
      linarith

/-- The parameter of an image is `1 / (x₀ + x₁)`. -/
theorem scale_toPlane (x : Surface.idealTriangle) :
    scale ((toPlane x).val 0) (2 * (toPlane x).val 1) = 1 / (x.1 0 + x.1 1) := by
  obtain ⟨h0, h1, h2, hs, h2'⟩ := coords x
  have ha : 0 < x.1 0 + x.1 1 := by linarith
  have hab := abs_sub_le x
  rw [toPlane_zero, toPlane_one, depth]
  set a := x.1 0 + x.1 1 with ha'
  have hy : |2 * ((x.1 1 - x.1 0) / (2 * a ^ 2))| = |x.1 1 - x.1 0| / a ^ 2 := by
    rw [show 2 * ((x.1 1 - x.1 0) / (2 * a ^ 2)) = (x.1 1 - x.1 0) / a ^ 2 by field_simp,
      abs_div, abs_of_pos (pow_pos ha 2)]
  set m := |x.1 1 - x.1 0|
  have hx2 : x.1 2 = 1 - a := by linarith
  have hroot : (0 : ℝ) ≤ 2 / a - 1 - m / a ^ 2 := by
    rw [show 2 / a - 1 - m / a ^ 2 = (2 * a - a ^ 2 - m) / a ^ 2 by field_simp]
    exact div_nonneg (by nlinarith) (by positivity)
  have hdisc : (1 - m / a ^ 2) ^ 2 + 4 * (x.1 2 * (a - m) / a ^ 3) =
      (2 / a - 1 - m / a ^ 2) ^ 2 := by
    rw [hx2]
    field_simp
    ring
  rw [scale, hy, hdisc, Real.sqrt_sq hroot]
  field_simp
  ring

/-- The image avoids the two vertices. -/
theorem toPlane_mem (x : Surface.idealTriangle) : toPlane x ∈ surface := by
  rw [mem_surface_iff]
  rintro ⟨hX, hy⟩
  obtain ⟨h0, h1, h2, hs, h2'⟩ := coords x
  have hne := (Surface.mem_idealTriangle_iff.1 x.2).2.2
  have h := scale_toPlane x
  rw [hX, scale, hy, sub_self, mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_zero] at h
  have ha : x.1 0 + x.1 1 = 1 := by
    have ha0 : x.1 0 + x.1 1 ≠ 0 := by linarith
    have h' : 1 / (x.1 0 + x.1 1) = 1 := by linarith
    field_simp at h'
    linarith
  rw [toPlane_one, ha] at hy
  rw [show 2 * ((x.1 1 - x.1 0) / (2 * (1 : ℝ) ^ 2)) = x.1 1 - x.1 0 by ring] at hy
  rcases (abs_eq zero_le_one).1 hy with h' | h'
  · exact hne 1 (by linarith)
  · exact hne 0 (by linarith)

/-- The ideal triangle is homeomorphic to the twice punctured half-plane. -/
def homeomorph : Surface.idealTriangle ≃ₜ surface where
  toFun x := ⟨toPlane x, toPlane_mem x⟩
  invFun u := ⟨baryFun (u.1.val 0) (2 * u.1.val 1), baryFun_mem u⟩
  left_inv x := by
    obtain ⟨h0, h1, h2, hs, h2'⟩ := coords x
    have ha : 0 < x.1 0 + x.1 1 := by linarith
    apply Subtype.ext
    show baryFun _ _ = x.1
    rw [baryFun, scale_toPlane, toPlane_one]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      field_simp
      linarith
  right_inv u := by
    have hX : 0 ≤ u.1.val 0 := u.1.2
    obtain ⟨hp1, hpy, hpX⟩ := scale_spec hX (2 * u.1.val 1)
    have hp := scale_pos hX (2 * u.1.val 1)
    apply Subtype.ext
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · show (toPlane _).val 0 = u.1.val 0
      rw [toPlane_zero, depth]
      simp only [baryFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      generalize scale (u.1.val 0) (2 * u.1.val 1) = p at hp1 hpy hpX hp ⊢
      have e1 : (p - 2 * u.1.val 1) / (2 * p ^ 2) + (p + 2 * u.1.val 1) / (2 * p ^ 2) = 1 / p := by
        field_simp
        ring
      have e2 : (p + 2 * u.1.val 1) / (2 * p ^ 2) - (p - 2 * u.1.val 1) / (2 * p ^ 2) =
          (2 * u.1.val 1) / p ^ 2 := by
        field_simp
        ring
      rw [e1, e2, abs_div, abs_of_pos (pow_pos hp 2)]
      conv_rhs => rw [← hpX]
      field_simp
    · show (toPlane _).val 1 = u.1.val 1
      rw [toPlane_one]
      simp only [baryFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize scale (u.1.val 0) (2 * u.1.val 1) = p at hp
      have hp' := hp.ne'
      field_simp
      ring_nf
      field_simp
  continuous_toFun := by
    have hc : ∀ i : Fin 3, Continuous fun x : Surface.idealTriangle => x.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    have ha : ∀ x : Surface.idealTriangle, (x.1 0 + x.1 1) ≠ 0 := fun x => by
      obtain ⟨h0, h1, h2, hs, h2'⟩ := coords x
      linarith
    refine Continuous.subtype_mk ?_ _
    refine (𝓡∂ 2).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact ((hc 2).mul (((hc 0).add (hc 1)).sub ((hc 1).sub (hc 0)).abs)).div
        (((hc 0).add (hc 1)).pow 3) fun x => pow_ne_zero 3 (ha x)
    · exact ((hc 1).sub (hc 0)).div (continuous_const.mul (((hc 0).add (hc 1)).pow 2))
        fun x => mul_ne_zero two_ne_zero (pow_ne_zero 2 (ha x))
  continuous_invFun := by
    have hv : ∀ i : Fin 2, Continuous fun u : surface => u.1.val i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hy : Continuous fun u : surface => 2 * u.1.val 1 := continuous_const.mul (hv 1)
    have hp : Continuous fun u : surface => scale (u.1.val 0) (2 * u.1.val 1) := by
      unfold scale
      exact (((continuous_const.add hy.abs).add (Real.continuous_sqrt.comp
        (((continuous_const.sub hy.abs).pow 2).add (continuous_const.mul (hv 0))))).div_const 2)
    have hne : ∀ u : surface, scale (u.1.val 0) (2 * u.1.val 1) ≠ 0 := fun u =>
      (scale_pos u.1.2 _).ne'
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (hp.sub hy).div (continuous_const.mul (hp.pow 2))
        fun u => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne u))
    · exact (hp.add hy).div (continuous_const.mul (hp.pow 2))
        fun u => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne u))
    · exact continuous_const.sub (continuous_const.div hp hne)

/-- The triangulation of the twice punctured half-plane by one triangle. -/
def triangulation : Surface.IdealTriangulation surface Unit (Fin 3) where
  side := fun _ k => k
  finite_faces := inferInstance
  side_surjective e := ⟨(), e, rfl⟩
  side_le_two p q r hpq hqr := Or.inl (Prod.ext rfl hpq)
  toHomeomorph :=
    Surface.IdealRealization.homeomorphOfIsQuotientMap (fun p => homeomorph p.2)
      (homeomorph.isQuotientMap.comp
        (Topology.IsQuotientMap.of_inverse (f := Sigma.mk ()) continuous_sigmaMk
          (continuous_sigma fun _ => continuous_id) fun _ => rfl))
      (fun p q => by
        constructor
        · intro h
          exact Or.inl (Sigma.ext rfl (heq_of_eq (homeomorph.injective h)))
        · rintro (rfl | ⟨k, l, hkl, hs, -⟩)
          · rfl
          · exact absurd (Prod.ext (Subsingleton.elim _ _) hs) hkl)

/-- The face is mapped by the homeomorphism. -/
theorem faceMap_eq (f : Unit) (x : Surface.idealTriangle) :
    triangulation.faceMap f x = homeomorph x := rfl

/-- An edge is where the opposite coordinate vanishes. -/
theorem mem_edgeSet_iff (e : Fin 3) (u : surface) :
    u ∈ triangulation.edgeSet e ↔ baryFun (u.1.val 0) (2 * u.1.val 1) (e + 2) = 0 := by
  constructor
  · rintro ⟨f, k, x, rfl, hx, rfl⟩
    have h : homeomorph.symm (homeomorph x) = x := homeomorph.symm_apply_apply x
    exact (congrFun (congrArg Subtype.val h) _).trans hx
  · intro h
    exact ⟨(), e, homeomorph.symm u, rfl, h, homeomorph.apply_symm_apply u⟩

/-- The edges lie on the edge line of the half-plane. -/
theorem coord_zero_of_mem_edgeSet {e : Fin 3} {u : surface} (h : u ∈ triangulation.edgeSet e) :
    u.1.val 0 = 0 := by
  rw [mem_edgeSet_iff] at h
  obtain ⟨hp1, hpy, hpX⟩ := scale_spec u.1.2 (2 * u.1.val 1)
  have hp := scale_pos u.1.2 (2 * u.1.val 1)
  obtain ⟨hl, hr⟩ := abs_le.1 hpy
  have h2 : (0 : ℝ) < 2 * scale (u.1.val 0) (2 * u.1.val 1) ^ 2 := by positivity
  rw [← hpX]
  fin_cases e
  · have h' : 1 - 1 / scale (u.1.val 0) (2 * u.1.val 1) = 0 := h
    rw [sub_eq_zero, eq_div_iff hp.ne', one_mul] at h'
    rw [h', sub_self, zero_mul]
  · have h' := (div_eq_zero_iff.1
      (show (scale (u.1.val 0) (2 * u.1.val 1) - 2 * u.1.val 1) /
        (2 * scale (u.1.val 0) (2 * u.1.val 1) ^ 2) = 0 from h)).resolve_right h2.ne'
    rw [sub_eq_zero] at h'
    rw [abs_of_nonneg (show 0 ≤ 2 * u.1.val 1 by linarith), h', sub_self, mul_zero]
  · have h' := (div_eq_zero_iff.1
      (show (scale (u.1.val 0) (2 * u.1.val 1) + 2 * u.1.val 1) /
        (2 * scale (u.1.val 0) (2 * u.1.val 1) ^ 2) = 0 from h)).resolve_right h2.ne'
    rw [abs_of_nonpos (show 2 * u.1.val 1 ≤ 0 by linarith)]
    rw [show scale (u.1.val 0) (2 * u.1.val 1) - -(2 * u.1.val 1) = 0 by linarith, mul_zero]

/-- The projection of the band: the semicircular band of scale one. -/
theorem arc_mem {p : ℝ × ℝ} (hp : p ∈ bandRect) : pt (arcX 1 p) (arcY 1 p) ∈ surface := by
  rw [mem_surface_iff, pt_val_zero, pt_val_one, max_eq_left (arcX_nonneg_of_mem one_pos hp)]
  rintro ⟨hx, hy⟩
  have hr : 1 / 2 < rho p.2 := by unfold rho; linarith [(bandRect_snd hp).1]
  rcases (arcX_eq_zero_iff one_ne_zero (bandRect_fst hp) (bandRect_snd hp).1).1 hx with h | h
  · rw [arcY, h, mul_zero, Real.cos_zero, abs_mul,
      abs_of_nonpos (show -(1 * 1) * rho p.2 ≤ 0 by linarith)] at hy
    norm_num at hy
    linarith
  · rw [arcY, h, mul_one, Real.cos_pi, abs_mul,
      abs_of_nonneg (show 0 ≤ -(1 * -1) * rho p.2 by linarith)] at hy
    norm_num at hy
    linarith

/-- The origin lies on the surface. -/
theorem centre_mem : pt 0 0 ∈ surface := by
  rw [mem_surface_iff, pt_val_one]
  norm_num

open Classical in
/-- The point of the band over a parameter. -/
def point (p : ℝ × ℝ) : surface :=
  if h : p ∈ bandRect then ⟨pt (arcX 1 p) (arcY 1 p), arc_mem h⟩ else ⟨pt 0 0, centre_mem⟩

/-- The coordinates of the point of the band over a parameter. -/
theorem point_coe {p : ℝ × ℝ} (hp : p ∈ bandRect) : (point p).1 = pt (arcX 1 p) (arcY 1 p) := by
  rw [point, dif_pos hp]

/-- The band, at height `0`. -/
def band (p : ℝ × ℝ) : surface × ℝ := (point p, 0)

/-- The two marked points: the middles of the ends of the band. -/
def marks : Set surface := {point (0, 1 / 2), point (1, 1 / 2)}

/-- The middle curve of the band. -/
def core (t : ℝ) : surface := point (t, 1 / 2)

/-- The projection of the band is smooth. -/
theorem contMDiffOn_point : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ point bandRect := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  refine ((contMDiffOn_pt (T := bandRect) (fun q hq => ?_) (fun q hq => ?_)
    fun q hq => arcX_nonneg_of_mem one_pos hq) p hp).congr (fun q hq => point_coe hq) (point_coe hp)
  · exact ContDiff.contDiffWithinAt (by unfold arcX rho; fun_prop)
  · exact ContDiff.contDiffWithinAt (by unfold arcY rho; fun_prop)

/-- The projection of the band is an immersion. -/
theorem injective_mfderivWithin_point {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) point bandRect p) := by
  have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ point) bandRect p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (point p)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) point bandRect p) :=
    mfderiv_comp_mfderivWithin p ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero)
      ((contMDiffOn_point p hp).mdifferentiableWithinAt (by simp)) (uniqueMDiffOn_bandRect p hp)
  have hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ point) bandRect p) := by
    rw [mfderivWithin_congr (f := fun q => pt (arcX 1 q) (arcY 1 q)) (f₁ := Subtype.val ∘ point)
      (fun q hq => point_coe hq) (point_coe hp)]
    exact injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp)
      (hasFDerivAt_arcX 1 p).hasFDerivWithinAt (hasFDerivAt_arcY 1 p).hasFDerivWithinAt
      (fun _ hq => arcX_nonneg_of_mem one_pos hq)
      fun v h1 h2 => arc_deriv_injective one_ne_zero (rho_pos (bandRect_snd hp).1).ne' v h1 h2
  intro v w hvw
  refine hinj ?_
  rw [hc]
  exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (point p))
    hvw

/-- The band is a system of one band with its ends on the edge line. -/
theorem isBandSystem_band :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ)
      (fun _ : Fin 1 => band) := by
  refine isBandSystem_single (contMDiffOn_point.prodMk contMDiffOn_const) (fun p hp => ?_)
    (fun p hp q hq h => ?_) fun p hp => ?_
  · have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) point bandRect p :=
      (contMDiffOn_point p hp).mdifferentiableWithinAt (by simp)
    have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) band bandRect p = _ :=
      (h1.hasMFDerivWithinAt.prodMk
        (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) bandRect
            p)).mfderivWithin
          (uniqueMDiffOn_bandRect p hp)
    rw [h2]
    exact fun v w hvw => injective_mfderivWithin_point hp (congrArg Prod.fst hvw)
  · have h' := congrArg (fun z : surface × ℝ => z.1.1) h
    simp only [band, point_coe hp, point_coe hq, pt_eq_iff,
      max_eq_left (arcX_nonneg_of_mem one_pos hp),
          max_eq_left (arcX_nonneg_of_mem one_pos hq)] at h'
    exact arc_injective one_ne_zero (bandRect_fst hp) (bandRect_snd hp).1 (bandRect_fst hq)
      (bandRect_snd hq).1 h'.1 h'.2
  · rw [ModelWithCorners.boundary_of_boundaryless_right]
    show (point p ∈ (𝓡∂ 2).boundary surface ∧ (band p).2 ∈ univ) ↔ _
    have hb : point p ∈ (𝓡∂ 2).boundary surface ↔
        (point p).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by rfl
    rw [and_iff_left (mem_univ _), hb, point_coe hp, pt_mem_boundary_iff,
      ← arcX_eq_zero_iff one_ne_zero (bandRect_fst hp) (bandRect_snd hp).1]
    exact ⟨fun h => le_antisymm h (arcX_nonneg_of_mem one_pos hp), fun h => h.le⟩

/-- The middle line lies in the rectangle of parameters. -/
theorem mem_bandRect_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t, (1 / 2 : ℝ)) ∈ bandRect :=
  mk_half_mem_bandRect ht

/-- The middle curve is the unit semicircle. -/
theorem core_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (core t).1 = pt (Real.sin (Real.pi * t)) (-Real.cos (Real.pi * t)) := by
  rw [core, point_coe (mem_bandRect_half ht), arcX, arcY, rho_half]
  simp

/-- The band parametrises a link with ends at the two marked points. -/
theorem isMarkedLinkParam_band :
    IsMarkedLinkParam (𝓡∂ 2) marks (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ)
      (fun _ : Fin 1 => band) := by
  refine ⟨isBandSystem_band, fun _ _ _ _ _ _ _ => rfl, fun _ t ht => ?_, fun _ => ?_⟩
  · obtain ⟨q, ⟨hq, hqt, hqB⟩, huni⟩ :=
      existsUnique_arcBand_end_markedPair (fun _ => (0 : ℝ)) ht
    have key : ∀ r ∈ bandRect, point r ∈ marks ↔ (arcBand 1 (fun _ => 0) r).1 ∈ markedPair := by
      intro r hr
      have e0 : (point (0, 1 / 2)).1 = pt 0 (-1) := by
        rw [← core, core_coe (by simp)]; simp
      have e1 : (point (1, 1 / 2)).1 = pt 0 1 := by
        rw [← core, core_coe (by simp)]; simp
      simp only [marks, markedPair, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, e0, e1,
        point_coe hr, arcBand_fst]
    exact ⟨q, ⟨hq, hqt, (key q hq).2 hqB⟩,
      fun r ⟨hr, hrt, hrB⟩ => huni r ⟨hr, hrt, (key r hr).1 hrB⟩⟩
  · refine ⟨fun _ _ => band, isSmoothBandDeformation_const (fun i => i.elim0)
      (fun _ => isBandSystem_band.2.1 0), fun _ _ => isBandSystem_band, fun _ _ _ _ _ => rfl,
      fun _ _ => rfl, fun p hp => ?_⟩
    exact injective_mfderivWithin_point hp

/-- The marked link of the band. -/
def link : MarkedLink (𝓡∂ 2) marks :=
  ⟨band '' bandRect, 0, 1, _, _, isMarkedLinkParam_band, (bandSystemSet_single band).symm⟩

/-- The middle curve is injective. -/
theorem core_injOn : InjOn core (Icc 0 1) := fun s hs t ht h => by
  have h' := congrArg Subtype.val h
  rw [core, core, point_coe (mem_bandRect_half hs), point_coe (mem_bandRect_half ht), pt_eq_iff,
    max_eq_left (arcX_nonneg_of_mem one_pos (mem_bandRect_half hs)),
    max_eq_left (arcX_nonneg_of_mem one_pos (mem_bandRect_half ht))] at h'
  exact congrArg Prod.fst (arc_injective one_ne_zero hs (by norm_num) ht (by norm_num) h'.1 h'.2)

/-- The middle curve meets the edges at its two ends only: the edge `2` first and `1` last. -/
theorem core_mem_edgeSet_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (e : Fin 3) :
    core t ∈ triangulation.edgeSet e ↔ t = 0 ∧ e = 2 ∨ t = 1 ∧ e = 1 := by
  have h0 : ∀ e, core t ∈ triangulation.edgeSet e → t = 0 ∨ t = 1 := by
    intro e he
    have h := coord_zero_of_mem_edgeSet he
    rw [core, point_coe (mem_bandRect_half ht), pt_val_zero,
      max_eq_left (arcX_nonneg_of_mem one_pos (mem_bandRect_half ht))] at h
    exact (arcX_eq_zero_iff one_ne_zero ht (by norm_num)).1 h
  have hval : ∀ y : ℝ, |y| = 2 → scale 0 y = 2 := fun y hy => by
    rw [scale, hy]; norm_num
  have i0 : (0 : Fin 3) + 2 = 2 := rfl
  have i1 : (1 : Fin 3) + 2 = 0 := rfl
  have i2 : (2 : Fin 3) + 2 = 1 := rfl
  rw [mem_edgeSet_iff]
  constructor
  · intro h
    obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by fin_cases e <;> simp
    all_goals
      rcases h0 _ ((mem_edgeSet_iff _ _).2 h) with rfl | rfl <;>
        rw [core_coe ht, pt_val_zero, pt_val_one] at h <;>
        norm_num [baryFun, hval, i0, i1, i2, Matrix.cons_val_two] at h <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      (rw [core_coe ht, pt_val_zero, pt_val_one]
       norm_num [baryFun, hval, i1, i2])

/-- At its ends the middle curve is transverse to the edge line. -/
theorem core_velocity_ne {t : ℝ} (ht : t = 0 ∨ t = 1) {γ : ℝ → surface} (hγ0 : γ 0 = core t)
    (hline : ∀ u, (γ u).1.val 0 = 0) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ univ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) core (Icc 0 1) t (1 : ℝ) := by
  intro h
  have hmem : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hval : ∀ x : surface, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2)
      (Subtype.val : surface → EuclideanHalfSpace 2) x := fun x =>
    (contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero
  have hι : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r : ℝ => (r, (1 / 2 : ℝ))) (Icc 0 1) :=
    (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
  have hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) core (Icc 0 1) t :=
    ((contMDiffOn_point.comp hι fun _ hr => mem_bandRect_half hr) t hmem).mdifferentiableWithinAt
      (by simp)
  have hu := (uniqueDiffOn_Icc zero_lt_one t hmem).uniqueMDiffWithinAt
  have h1 : HasFDerivWithinAt (fun r => (γ r).1.val)
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (γ 0)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ univ 0)) univ 0 :=
    hasMFDerivWithinAt_halfSpace_iff.1
      ((hval _).hasMFDerivAt.comp_hasMFDerivWithinAt 0
        hd.mdifferentiableWithinAt.hasMFDerivWithinAt)
  have h2 : HasFDerivWithinAt (fun r => (core r).1.val)
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (core t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) core (Icc 0 1) t)) (Icc 0 1) t :=
    hasMFDerivWithinAt_halfSpace_iff.1
      ((hval _).hasMFDerivAt.comp_hasMFDerivWithinAt t hc.hasMFDerivWithinAt)
  have p1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt 0
    h1).hasDerivWithinAt
  have p2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt t
    h2).hasDerivWithinAt
  have q1 : HasDerivWithinAt (fun r => (γ r).1.val 0) 0 univ 0 := by
    simp only [hline]
    exact hasDerivWithinAt_const _ _ _
  have q2 : HasDerivWithinAt (fun r => (core r).1.val 0) (1 * (Real.pi * Real.cos (Real.pi * t)))
      (Icc 0 1) t := by
    refine ((hasDerivAt_sin_pi 1 t).hasDerivWithinAt).congr (fun r hr => ?_) ?_
    · rw [core_coe hr, pt_val_zero,
        max_eq_left (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hr.1])
          (by nlinarith [Real.pi_pos, hr.2]))]
      ring
    · rw [core_coe hmem, pt_val_zero]
      rcases ht with rfl | rfl <;> simp
  have e1 := (uniqueDiffOn_univ 0 (mem_univ _)).eq_deriv _ p1 q1
  have e2 := (uniqueDiffOn_Icc zero_lt_one t hmem).eq_deriv _ p2 q2
  rw [hγ0] at e1
  have e := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (core t) v)) h
  replace e1 := (e.symm.trans e1)
  replace e1 := e2.symm.trans e1
  rcases ht with rfl | rfl <;> simp [Real.pi_ne_zero] at e1

/-- A marked point is an end of the middle curve. -/
theorem core_mem_marks {u : surface} (hu : u ∈ marks) : u = core 0 ∨ u = core 1 := hu

/-- The ends of the middle curve of the band are on the sides `2` and `1`. -/
theorem marks_subset_edgeSet {u : surface} (hu : u ∈ marks) :
    u = core 0 ∧ u ∈ triangulation.edgeSet 2 ∨ u = core 1 ∧ u ∈ triangulation.edgeSet 1 := by
  rcases core_mem_marks hu with rfl | rfl
  · exact Or.inl ⟨rfl, (core_mem_edgeSet_iff (by simp) 2).2 (Or.inl ⟨rfl, rfl⟩)⟩
  · exact Or.inr ⟨rfl, (core_mem_edgeSet_iff (by simp) 1).2 (Or.inr ⟨rfl, rfl⟩)⟩

/-- In every parametrisation of the link of the band some rectangle ends at a marked point. -/
theorem exists_arc {p q : ℕ} {c : Fin p → ℝ × ℝ → surface × ℝ} {a : Fin q → ℝ × ℝ → surface × ℝ}
    (h : IsMarkedLinkParam (𝓡∂ 2) marks c a) (hL : link.1 = bandSystemSet c a) : 0 < q := by
  have hmem : band (0, 1 / 2) ∈ bandSystemSet c a :=
    hL ▸ mem_image_of_mem band (mem_bandRect_half (by simp))
  refine pos_of_mem_boundary h.1.1 hmem ?_
  exact (isBandSystem_band.2.2.2.2.1 0 _ (mem_bandRect_half (by simp))).2 (Or.inl rfl)

/-- In any parametrisation of the link of the band, a straight line across a rectangle between
marked points meets the edges only at its ends, which lie on the sides `2` and `1` or `1` and
`2`. -/
theorem arc_facts {p q : ℕ} {c : Fin p → ℝ × ℝ → surface × ℝ} {a : Fin q → ℝ × ℝ → surface × ℝ}
    (h : IsMarkedLinkParam (𝓡∂ 2) marks c a) (hL : link.1 = bandSystemSet c a) (j : Fin q)
    {σ : ℝ × ℝ} (h0 : |σ.1| ≤ 1) (h1 : |σ.2| ≤ 1) (m0 : (a j (0, σ.1)).1 ∈ marks)
    (m1 : (a j (1, σ.2)).1 ∈ marks) :
    ∃ η : unitInterval → Surface.idealTriangle, Continuous η ∧
      (∀ τ, τ ≠ 0 → τ ≠ 1 → ∀ i, 0 < (η τ : Fin 3 → ℝ) i) ∧
      (∀ τ : unitInterval, triangulation.faceMap () (η τ) =
        (a j ((τ : ℝ), (1 - (τ : ℝ)) * σ.1 + (τ : ℝ) * σ.2)).1) ∧
      ∃ k l : Fin 3, k ≠ l ∧ (η 0 : Fin 3 → ℝ) (k + 2) = 0 ∧ (η 1 : Fin 3 → ℝ) (l + 2) = 0 := by
  let par : unitInterval → ℝ × ℝ := fun τ => ((τ : ℝ), (1 - (τ : ℝ)) * σ.1 + (τ : ℝ) * σ.2)
  have hpar : ∀ τ, par τ ∈ bandRect := fun τ => by
    obtain ⟨a0, a1⟩ := τ.2
    obtain ⟨b0, b1⟩ := abs_le.1 h0
    obtain ⟨c0, c1⟩ := abs_le.1 h1
    exact ⟨τ.2, by show -1 ≤ _; nlinarith, by show _ ≤ (1 : ℝ); nlinarith⟩
  have hcont : Continuous fun τ => homeomorph.symm (a j (par τ)).1 :=
    homeomorph.symm.continuous.comp
      (((h.1.2.1 j).continuousOn.fst).comp_continuous (by fun_prop) hpar)
  refine ⟨fun τ => homeomorph.symm (a j (par τ)).1, hcont, fun τ hτ0 hτ1 i => ?_,
    fun τ => homeomorph.apply_symm_apply _, ?_⟩
  · refine lt_of_le_of_ne ((Surface.mem_idealTriangle_iff.1 (homeomorph.symm _).2).1 i) fun hi => ?_
    have he : (a j (par τ)).1 ∈ triangulation.edgeSet (i + 1) := by
      refine ⟨(), i + 1, homeomorph.symm (a j (par τ)).1, rfl, ?_, homeomorph.apply_symm_apply _⟩
      rw [show i + 1 + 2 = i by fin_cases i <;> rfl]
      exact hi.symm
    have hb : a j (par τ) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (surface × ℝ) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      refine ⟨?_, mem_univ _⟩
      have hx := coord_zero_of_mem_edgeSet he
      show (a j (par τ)).1.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)
      have hpt : (a j (par τ)).1.1 = pt 0 ((a j (par τ)).1.1.val 1) := by
        apply EuclideanHalfSpace.ext
        rw [pt_val]
        ext i
        fin_cases i <;> simp [hx]
      rw [hpt, pt_mem_boundary_iff]
    rcases (h.1.2.2.2.2.1 j _ (hpar τ)).1 hb with h' | h'
    · exact hτ0 (Subtype.ext h')
    · exact hτ1 (Subtype.ext h')
  · have e0 : (a j (par 0)).1 = (a j (0, σ.1)).1 := by simp [par]
    have e1 : (a j (par 1)).1 = (a j (1, σ.2)).1 := by simp [par]
    have key : ∀ (u : surface) (e : Fin 3), u ∈ triangulation.edgeSet e →
        (homeomorph.symm u : Fin 3 → ℝ) (e + 2) = 0 := fun u e he => (mem_edgeSet_iff e u).1 he
    have height : ∀ r ∈ bandRect, (a j r).2 = 0 := fun r hr => by
      obtain ⟨z, -, hz⟩ : a j r ∈ link.1 := by rw [hL]; exact arc_mem_bandSystemSet c a j hr
      exact (congrArg Prod.snd hz).symm
    have hne : (a j (0, σ.1)).1 ≠ (a j (1, σ.2)).1 := fun he => by
      have hr0 : ((0 : ℝ), σ.1) ∈ bandRect :=
        ⟨by simp, (abs_le.1 h0).1, (abs_le.1 h0).2⟩
      have hr1 : ((1 : ℝ), σ.2) ∈ bandRect :=
        ⟨by simp, (abs_le.1 h1).1, (abs_le.1 h1).2⟩
      have := (h.1.2.2.2.1 j j _ hr0 _ hr1
        (Prod.ext he ((height _ hr0).trans (height _ hr1).symm))).2
      simpa using congrArg Prod.fst this
    rcases marks_subset_edgeSet m0 with ⟨q0, k0⟩ | ⟨q0, k0⟩ <;>
      rcases marks_subset_edgeSet m1 with ⟨q1, k1⟩ | ⟨q1, k1⟩
    · exact absurd (q0.trans q1.symm) hne
    · exact ⟨2, 1, by decide, by beta_reduce; rw [e0]; exact key _ _ k0,
        by beta_reduce; rw [e1]; exact key _ _ k1⟩
    · exact ⟨1, 2, by decide, by beta_reduce; rw [e0]; exact key _ _ k0,
        by beta_reduce; rw [e1]; exact key _ _ k1⟩
    · exact absurd (q0.trans q1.symm) hne

end Export.HalfPlaneTriangle
