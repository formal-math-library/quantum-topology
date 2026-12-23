/-
Tests for geodesic lines and ideal triangles of hyperbolic 3-space.
-/
import Canon.Hyperbolic.Geodesic
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.IdealTriangle
import Canon.Lemmas.Hyperbolic.IdealTriangleModel

/-!
# Tests for `Hyperbolic.IsGeodesicLine` and `Hyperbolic.IsIdealTriangle`

Geodesic lines: vertical half-lines and half-circles over the real axis as examples, with the
hyperbolic distance along a vertical half-line, the difference of the logarithms of the heights;
the geodesic lines are the images of one vertical half-line under `SL(2, ℂ)`, and they are
exactly the ranges of the isometric maps of the real line; through two distinct points there is
exactly one; the fixed points of an elliptic element form a geodesic line; the empty set, points,
rays, horocycles, totally geodesic planes are not geodesic lines.

Ideal triangles: the standard one and the one with vertices `-2`, `2`, `∞` as examples; any three
distinct points of the boundary plane are the vertices of one; invariance under `SL(2, ℂ)`, and
a symmetry of order three that permutes the sides; an ideal triangle contains exactly three
geodesic lines, its sides, which are pairwise disjoint and come arbitrarily close to each other;
geodesic lines, half-planes and strips are not ideal triangles; an ideal triangle is homeomorphic
to the ideal triangle of surface theory, `Surface.idealTriangle`, sides onto sides.
-/

namespace Hyperbolic

namespace Geodesic

namespace Sanity

open Matrix UpperHalfSpace

/-- Example. Every vertical half-line is a geodesic line. -/
theorem verticalLine (b : ℂ) : IsGeodesicLine {p | p.z = b} :=
  Or.inl ⟨b, rfl⟩

/-- Value. On a vertical geodesic line the points at heights `h₁` and `h₂` are at hyperbolic
distance `|log h₂ - log h₁|`: the logarithm of the height is an arc length parameter. -/
theorem dist_verticalLine (b : ℂ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    IsGeodesicLine {p : UpperHalfSpace | p.z = b} ∧
      dist (mk b h₁ hh₁) (mk b h₂ hh₂) = |Real.log h₂ - Real.log h₁| := by
  refine ⟨verticalLine b, ?_⟩
  have h : Real.cosh (dist (mk b h₁ hh₁) (mk b h₂ hh₂)) =
      Real.cosh (Real.log h₂ - Real.log h₁) := by
    rw [cosh_dist, Real.cosh_eq, Real.exp_neg, Real.exp_sub, Real.exp_log hh₁, Real.exp_log hh₂]
    simp only [mk_z, mk_t, sub_self, map_zero, zero_add]
    field_simp
    ring
  have h1 := (Real.cosh_le_cosh.mp h.le).antisymm (Real.cosh_le_cosh.mp h.ge)
  rwa [abs_of_nonneg dist_nonneg] at h1

/-- Example. The half-circle of radius `1` over the real axis, centred at `0`, is a geodesic
line. -/
theorem unitHalfCircle : IsGeodesicLine {p | p.z.im = 0 ∧ p.z.re ^ 2 + p.t ^ 2 = 1} := by
  refine Or.inr ⟨0, 1, 1, one_ne_zero, one_ne_zero, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, zero_add, mul_one, sub_zero, Complex.normSq_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.z.re, Complex.ext rfl (by simpa using h1)⟩, by rw [h1]; linarith⟩
  · rintro ⟨⟨s, hs⟩, h2⟩
    have h1 : p.z.im = 0 := by rw [hs]; simp
    exact ⟨h1, by rw [h1] at h2; linarith⟩

/-- Example. The half-circle over the real axis with end points `0` and `1` is a geodesic
line. -/
theorem halfCircle_zero_one :
    IsGeodesicLine {p | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  refine Or.inr ⟨1 / 2, 1, 1 / 2, one_ne_zero, by norm_num, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, mul_one, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have e2 : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨p.z.re - 1 / 2, Complex.ext ?_ ?_⟩, ?_⟩
    · simp
    · simpa using h1
    · rw [h1]
      linarith
  · rintro ⟨⟨s, hs⟩, h2⟩
    have h1 : p.z.im = 0 := by
      rw [hs]
      simp
    exact ⟨h1, by rw [h1] at h2; linarith⟩

/-- Characterisation. The geodesic lines are the images of the vertical half-line over `0`
under the Möbius action of `SL(2, ℂ)`. -/
theorem iff_exists_smul_axis (L : Set UpperHalfSpace) :
    IsGeodesicLine L ↔
      ∃ g : SpecialLinearGroup (Fin 2) ℂ, L = (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} :=
  verticalLine_or_halfCircle_iff L

/-- Property. The Möbius action of `SL(2, ℂ)` sends geodesic lines to geodesic lines. -/
theorem smul (g : SpecialLinearGroup (Fin 2) ℂ) (L : Set UpperHalfSpace) (hL : IsGeodesicLine L) :
    IsGeodesicLine ((fun p : UpperHalfSpace => g • p) '' L) := by
  obtain ⟨h, rfl⟩ := (iff_exists_smul_axis L).mp hL
  exact (iff_exists_smul_axis _).mpr ⟨g * h, image_smul_image_smul g h _⟩

/-- Characterisation. The geodesic lines are the ranges of the isometric maps of the real line
into hyperbolic 3-space: a geodesic line is parametrised by arc length so that hyperbolic
distances along it add up, and every set that is so parametrised is a vertical half-line or a
half-circle orthogonal to the boundary plane. -/
theorem iff_exists_isometry (L : Set UpperHalfSpace) :
    IsGeodesicLine L ↔ ∃ γ : ℝ → UpperHalfSpace, Isometry γ ∧ Set.range γ = L := by
  constructor
  · intro hL
    obtain ⟨g, rfl⟩ := (iff_exists_smul_axis L).mp hL
    exact exists_isometry_range_eq g
  · rintro ⟨γ, hγ, rfl⟩
    exact (iff_exists_smul_axis _).mpr (exists_range_eq_image_axis_of_isometry hγ)

/-- Property. Through two distinct points of hyperbolic 3-space there is exactly one geodesic
line. -/
theorem existsUnique_of_ne (p q : UpperHalfSpace) (hpq : p ≠ q) :
    ∃! L, IsGeodesicLine L ∧ p ∈ L ∧ q ∈ L := by
  obtain ⟨g, hp, hq⟩ := exists_image_axis_mem_mem p q
  refine ⟨_, ⟨(iff_exists_smul_axis _).mpr ⟨g, rfl⟩, hp, hq⟩, ?_⟩
  rintro L ⟨hL, hp', hq'⟩
  obtain ⟨h, rfl⟩ := (iff_exists_smul_axis L).mp hL
  exact image_axis_eq_of_two_points h g hpq hp' hq' hp hq

/-- Property. A geodesic line contains two points at hyperbolic distance `1`; in particular it
is neither empty nor a single point. -/
theorem exists_dist_eq_one (L : Set UpperHalfSpace) (hL : IsGeodesicLine L) :
    ∃ p ∈ L, ∃ q ∈ L, dist p q = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := (iff_exists_isometry L).mp hL
  exact ⟨γ 1, ⟨1, rfl⟩, γ 0, ⟨0, rfl⟩, by rw [hγ.dist_eq]; simp⟩

/-- Property. No geodesic line is properly contained in another one. -/
theorem eq_of_subset (L L' : Set UpperHalfSpace) (hL : IsGeodesicLine L)
    (hL' : IsGeodesicLine L') (h : L ⊆ L') : L = L' := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_dist_eq_one L hL
  have hne : p ≠ q := by
    rintro rfl
    rw [dist_self] at hpq
    exact zero_ne_one hpq
  exact (existsUnique_of_ne p q hne).unique ⟨hL, hp, hq⟩ ⟨hL', h hp, h hq⟩

/-- Property. An elliptic element of `SL(2, ℂ)`, a matrix with real trace of absolute value less
than `2`, rotates hyperbolic 3-space about a geodesic line, its axis: the set of its fixed points
is a geodesic line. -/
theorem fixedPoints_of_elliptic (g : SpecialLinearGroup (Fin 2) ℂ)
    (him : (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).im = 0)
    (hre : |(Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re| < 2) :
    IsGeodesicLine {p : UpperHalfSpace | g • p = p} := by
  rw [Matrix.trace_fin_two] at him hre
  obtain ⟨P, hP⟩ := exists_fixedPoints_eq_image_axis g him hre
  exact (iff_exists_smul_axis _).mpr ⟨P, hP⟩

/-- Non-example. The empty set is not a geodesic line. -/
theorem not_empty : ¬ IsGeodesicLine (∅ : Set UpperHalfSpace) := by
  intro h
  obtain ⟨p, hp, -⟩ := exists_dist_eq_one _ h
  exact hp

/-- Non-example. A single point is not a geodesic line. -/
theorem not_singleton (p : UpperHalfSpace) : ¬ IsGeodesicLine {p} := by
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ := exists_dist_eq_one _ h
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, dist_self] at hab
  exact zero_ne_one hab

/-- Non-example. The whole space is not a geodesic line. -/
theorem not_univ : ¬ IsGeodesicLine (Set.univ : Set UpperHalfSpace) := by
  intro h
  have h1 := eq_of_subset _ _ (verticalLine 0) h (Set.subset_univ _)
  have h2 : mk 1 1 one_pos ∈ (Set.univ : Set UpperHalfSpace) := trivial
  rw [← h1] at h2
  exact one_ne_zero (show (1 : ℂ) = 0 from h2)

/-- Non-example. The vertical half-plane over the real axis, a totally geodesic plane, is not a
geodesic line. -/
theorem not_verticalPlane : ¬ IsGeodesicLine {p : UpperHalfSpace | p.z.im = 0} := by
  intro h
  have h0 : ({p | p.z = 0} : Set UpperHalfSpace) ⊆ {p | p.z.im = 0} := by
    intro p hp
    show p.z.im = 0
    rw [show p.z = 0 from hp]
    rfl
  have h1 := eq_of_subset _ _ (verticalLine 0) h h0
  have h2 : mk 1 1 one_pos ∈ {p : UpperHalfSpace | p.z.im = 0} := by
    show (1 : ℂ).im = 0
    simp
  rw [← h1] at h2
  exact one_ne_zero (show (1 : ℂ) = 0 from h2)

/-- Non-example. The unit hemisphere centred at `0`, a totally geodesic plane, is not a geodesic
line. -/
theorem not_hemisphere :
    ¬ IsGeodesicLine {p : UpperHalfSpace | Complex.normSq p.z + p.t * p.t = 1} := by
  intro h
  have h0 : ({p | p.z.im = 0 ∧ p.z.re ^ 2 + p.t ^ 2 = 1} : Set UpperHalfSpace) ⊆
      {p | Complex.normSq p.z + p.t * p.t = 1} := by
    rintro p ⟨hp1, hp2⟩
    show Complex.normSq p.z + p.t * p.t = 1
    rw [Complex.normSq_apply, hp1]
    linarith
  have h1 := eq_of_subset _ _ unitHalfCircle h h0
  have h2 : mk ((4 / 5 : ℝ) * Complex.I) (3 / 5) (by norm_num) ∈
      {p : UpperHalfSpace | Complex.normSq p.z + p.t * p.t = 1} := by
    show Complex.normSq ((4 / 5 : ℝ) * Complex.I) + (3 / 5 : ℝ) * (3 / 5) = 1
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I]
    norm_num
  rw [← h1] at h2
  have h3 : ((4 / 5 : ℝ) * Complex.I).im = 0 := h2.1
  rw [Complex.im_ofReal_mul, Complex.I_im] at h3
  norm_num at h3

/-- Non-example. The upper half of the vertical half-line over `0`, a geodesic ray, is not a
geodesic line: geodesic lines are complete. -/
theorem not_ray : ¬ IsGeodesicLine {p : UpperHalfSpace | p.z = 0 ∧ 1 ≤ p.t} := by
  intro h
  have h1 := eq_of_subset _ _ h (verticalLine 0) fun p hp => hp.1
  have h2 : mk 0 (1 / 2) (by norm_num) ∈ {p : UpperHalfSpace | p.z = 0} := rfl
  rw [← h1] at h2
  have h3 : (1 : ℝ) ≤ 1 / 2 := h2.2
  norm_num at h3

/-- Non-example. The horizontal line at height `1` over the real axis, a horocycle, is not a
geodesic line. -/
theorem not_horizontalLine : ¬ IsGeodesicLine {p : UpperHalfSpace | p.z.im = 0 ∧ p.t = 1} := by
  rintro (⟨b, h⟩ | ⟨c, u, r, hu, hr, h⟩)
  · have h1 : mk b 2 two_pos ∈ {p : UpperHalfSpace | p.z = b} := rfl
    rw [← h] at h1
    have h2 : (2 : ℝ) = 1 := h1.2
    norm_num at h2
  · have h1 : ∀ x : ℝ, Complex.normSq ((x : ℂ) - c) + 1 = r * r := by
      intro x
      have h2 : mk (x : ℂ) 1 one_pos ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ p.t = 1} :=
        ⟨Complex.ofReal_im x, rfl⟩
      rw [h] at h2
      simpa using h2.2
    have h3 := h1 c.re
    have h4 := h1 (c.re + 1)
    have h5 := h1 (c.re + 2)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im] at h3 h4 h5
    nlinarith

/-- Example. The standard ideal triangle is an ideal triangle. -/
theorem standard : IsIdealTriangle standardIdealTriangle :=
  ⟨1, by simp⟩

/-- Example. The triangle `-2 ≤ x ≤ 2`, `x² + t² ≥ 4` in the vertical half-plane over the real
axis, with vertices `-2`, `2` and `∞`, is an ideal triangle. -/
theorem triangle_neg_two_two :
    IsIdealTriangle {p | p.z.im = 0 ∧ -2 ≤ p.z.re ∧ p.z.re ≤ 2 ∧ 4 ≤ p.z.re ^ 2 + p.t ^ 2} :=
  ⟨scaleMatrix, image_triangle_eq_triangle_neg_two_two.symm⟩

/-- Property. The Möbius action of `SL(2, ℂ)` sends ideal triangles to ideal triangles. -/
theorem idealTriangle_smul (g : SpecialLinearGroup (Fin 2) ℂ) (T : Set UpperHalfSpace)
    (hT : IsIdealTriangle T) : IsIdealTriangle ((fun p : UpperHalfSpace => g • p) '' T) := by
  obtain ⟨h, rfl⟩ := hT
  exact ⟨g * h, image_smul_image_smul g h _⟩

/-- Property. Any two ideal triangles are isometric: each is the image of the other under the
Möbius action of some element of `SL(2, ℂ)`. -/
theorem exists_smul_eq (T T' : Set UpperHalfSpace) (hT : IsIdealTriangle T)
    (hT' : IsIdealTriangle T') :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, T' = (fun p : UpperHalfSpace => g • p) '' T := by
  obtain ⟨h, rfl⟩ := hT
  obtain ⟨h', rfl⟩ := hT'
  exact ⟨h' * h⁻¹, by rw [image_smul_image_smul, inv_mul_cancel_right]⟩

/-- Property. An ideal triangle has three sides: three pairwise disjoint geodesic lines contained
in it, and these are the only geodesic lines that it contains. -/
theorem exists_sides (T : Set UpperHalfSpace) (hT : IsIdealTriangle T) :
    ∃ L₁ L₂ L₃ : Set UpperHalfSpace, Disjoint L₁ L₂ ∧ Disjoint L₁ L₃ ∧ Disjoint L₂ L₃ ∧
      ∀ L, IsGeodesicLine L ∧ L ⊆ T ↔ L = L₁ ∨ L = L₂ ∨ L = L₃ := by
  obtain ⟨g, rfl⟩ := hT
  have inj := MulAction.injective (β := UpperHalfSpace) g
  refine ⟨_, _, _, (Set.disjoint_image_iff inj).mpr disjoint_sides.1,
    (Set.disjoint_image_iff inj).mpr disjoint_sides.2.1,
    (Set.disjoint_image_iff inj).mpr disjoint_sides.2.2, fun L => ⟨?_, ?_⟩⟩
  · rintro ⟨hL, hsub⟩
    obtain ⟨h, rfl⟩ := (iff_exists_smul_axis L).mp hL
    exact (image_axis_subset_image_triangle_iff g h).mp hsub
  · rintro (rfl | rfl | rfl)
    · exact ⟨smul g _ (verticalLine 0), Set.image_mono verticalLine_zero_subset_triangle⟩
    · exact ⟨smul g _ (verticalLine 1), Set.image_mono verticalLine_one_subset_triangle⟩
    · exact ⟨smul g _ halfCircle_zero_one, Set.image_mono halfCircle_zero_one_subset_triangle⟩

/-- Property. An ideal triangle contains exactly three geodesic lines. -/
theorem ncard_lines (T : Set UpperHalfSpace) (hT : IsIdealTriangle T) :
    {L | IsGeodesicLine L ∧ L ⊆ T}.ncard = 3 := by
  obtain ⟨L₁, L₂, L₃, h12, h13, h23, h⟩ := exists_sides T hT
  have ne : ∀ L, IsGeodesicLine L → L ≠ ⊥ := by
    rintro L hL rfl
    exact not_empty hL
  have h1 := ((h L₁).mpr (Or.inl rfl)).1
  have h2 := ((h L₂).mpr (Or.inr (Or.inl rfl))).1
  refine Set.ncard_eq_three.mpr ⟨L₁, L₂, L₃, h12.ne (ne _ h1), h13.ne (ne _ h1),
    h23.ne (ne _ h2), ?_⟩
  ext L
  exact h L

/-- Property. Two distinct geodesic lines contained in an ideal triangle are disjoint. -/
theorem disjoint_of_subset (T : Set UpperHalfSpace) (hT : IsIdealTriangle T)
    (L L' : Set UpperHalfSpace) (hL : IsGeodesicLine L) (hL' : IsGeodesicLine L') (hsub : L ⊆ T)
    (hsub' : L' ⊆ T) (hne : L ≠ L') : Disjoint L L' := by
  obtain ⟨L₁, L₂, L₃, h12, h13, h23, h⟩ := exists_sides T hT
  rcases (h L).mp ⟨hL, hsub⟩ with rfl | rfl | rfl <;>
    rcases (h L').mp ⟨hL', hsub'⟩ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | assumption
    | exact Disjoint.symm (by assumption)

/-- Property. The vertices of an ideal triangle are at infinity: two of its sides do not meet,
and yet they contain points at arbitrarily small hyperbolic distance from each other, as they
have a common end point on the sphere at infinity. -/
theorem exists_dist_lt_of_subset (T : Set UpperHalfSpace) (hT : IsIdealTriangle T)
    (L L' : Set UpperHalfSpace) (hL : IsGeodesicLine L) (hL' : IsGeodesicLine L') (hsub : L ⊆ T)
    (hsub' : L' ⊆ T) (ε : ℝ) (hε : 0 < ε) : ∃ p ∈ L, ∃ q ∈ L', dist p q < ε := by
  obtain ⟨g, rfl⟩ := hT
  obtain ⟨h, rfl⟩ := (iff_exists_smul_axis L).mp hL
  obtain ⟨h', rfl⟩ := (iff_exists_smul_axis L').mp hL'
  obtain ⟨h12, h13, h23⟩ := exists_dist_lt_sides hε
  have key : ∀ A B : Set UpperHalfSpace, (∃ p ∈ A, ∃ q ∈ B, dist p q < ε) →
      ∃ p ∈ (fun p : UpperHalfSpace => g • p) '' A,
        ∃ q ∈ (fun p : UpperHalfSpace => g • p) '' B, dist p q < ε := by
    rintro A B ⟨p, hp, q, hq, hd⟩
    exact ⟨g • p, ⟨p, hp, rfl⟩, g • q, ⟨q, hq, rfl⟩, by rwa [dist_smul]⟩
  have symm : ∀ A B : Set UpperHalfSpace, (∃ p ∈ A, ∃ q ∈ B, dist p q < ε) →
      ∃ p ∈ B, ∃ q ∈ A, dist p q < ε := by
    rintro A B ⟨p, hp, q, hq, hd⟩
    exact ⟨q, hq, p, hp, by rwa [dist_comm]⟩
  have diag : ∀ A : Set UpperHalfSpace, IsGeodesicLine A → ∃ p ∈ A, ∃ q ∈ A, dist p q < ε := by
    intro A hA
    obtain ⟨p, hp, -⟩ := exists_dist_eq_one A hA
    exact ⟨p, hp, p, hp, by rwa [dist_self]⟩
  rcases (image_axis_subset_image_triangle_iff g h).mp hsub with e | e | e <;>
    rcases (image_axis_subset_image_triangle_iff g h').mp hsub' with e' | e' | e' <;>
    rw [e, e']
  · exact diag _ (e ▸ hL)
  · exact key _ _ h12
  · exact key _ _ h13
  · exact symm _ _ (key _ _ h12)
  · exact diag _ (e ▸ hL)
  · exact key _ _ h23
  · exact symm _ _ (key _ _ h13)
  · exact symm _ _ (key _ _ h23)
  · exact diag _ (e ▸ hL)

/-- Property. Every ideal triangle has a symmetry of order three that permutes its three sides
cyclically: an element `g` of `SL(2, ℂ)` with `g ^ 3 = 1` that sends the triangle onto itself and
none of its sides onto itself.  For the standard triangle it is the Möbius transformation
`z ↦ 1 / (1 - z)`, which permutes the vertices `0`, `1` and `∞`. -/
theorem exists_rotation (T : Set UpperHalfSpace) (hT : IsIdealTriangle T) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, g ^ 3 = 1 ∧ (fun p : UpperHalfSpace => g • p) '' T = T ∧
      ∀ L, IsGeodesicLine L → L ⊆ T → (fun p : UpperHalfSpace => g • p) '' L ≠ L := by
  obtain ⟨h, rfl⟩ := hT
  refine ⟨h * rotationMatrix * h⁻¹, ?_, ?_, ?_⟩
  · rw [conj_pow, pow_three', rotationMatrix_pow_three, mul_one, mul_inv_cancel]
  · rw [image_smul_image_smul, inv_mul_cancel_right, ← image_smul_image_smul]
    exact congrArg _ image_rotationMatrix_triangle
  · intro L hL hsub
    obtain ⟨k, rfl⟩ := (iff_exists_smul_axis L).mp hL
    have inj := (MulAction.injective h).image_injective (β := UpperHalfSpace)
    obtain ⟨n1, n2, n3⟩ := image_rotationMatrix_side_ne
    rcases (image_axis_subset_image_triangle_iff h k).mp hsub with e | e | e <;>
      rw [e, image_smul_image_smul, inv_mul_cancel_right, ← image_smul_image_smul]
    · exact fun e' => n1 (inj e')
    · exact fun e' => n2 (inj e')
    · exact fun e' => n3 (inj e')

/-- Property. Any three distinct points `a`, `b`, `c` of the boundary plane are the vertices of
an ideal triangle: it contains the three geodesic lines that join them, the half-circles
orthogonal to the boundary plane with end points `a, b`, then `b, c`, then `a, c`. -/
theorem exists_of_three_points (a b c : ℂ) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ T, IsIdealTriangle T ∧
      {p : UpperHalfSpace | (∃ s : ℝ, p.z = (a + b) / 2 + s * (b - a)) ∧
        Complex.normSq (p.z - (a + b) / 2) + p.t * p.t = ‖b - a‖ / 2 * (‖b - a‖ / 2)} ⊆ T ∧
      {p : UpperHalfSpace | (∃ s : ℝ, p.z = (b + c) / 2 + s * (c - b)) ∧
        Complex.normSq (p.z - (b + c) / 2) + p.t * p.t = ‖c - b‖ / 2 * (‖c - b‖ / 2)} ⊆ T ∧
      {p : UpperHalfSpace | (∃ s : ℝ, p.z = (a + c) / 2 + s * (c - a)) ∧
        Complex.normSq (p.z - (a + c) / 2) + p.t * p.t = ‖c - a‖ / 2 * (‖c - a‖ / 2)} ⊆ T := by
  obtain ⟨g, e1, e2, e3⟩ := exists_image_sides_eq hab hbc hac
  refine ⟨_, ⟨g, rfl⟩, ?_, ?_, ?_⟩
  · rw [← e3]
    exact Set.image_mono halfCircle_zero_one_subset_triangle
  · rw [← e2]
    exact Set.image_mono verticalLine_one_subset_triangle
  · rw [← e1]
    exact Set.image_mono verticalLine_zero_subset_triangle

/-- Non-example. A geodesic line is not an ideal triangle. -/
theorem not_idealTriangle_of_isGeodesicLine (L : Set UpperHalfSpace) (hL : IsGeodesicLine L) :
    ¬ IsIdealTriangle L := by
  intro hT
  have h1 := ncard_lines L hT
  have h2 : {L' | IsGeodesicLine L' ∧ L' ⊆ L} = {L} := by
    ext L'
    constructor
    · rintro ⟨h3, h4⟩
      exact eq_of_subset _ _ h3 hL h4
    · rintro rfl
      exact ⟨hL, subset_rfl⟩
  rw [h2, Set.ncard_singleton] at h1
  norm_num at h1

/-- Non-example. The empty set is not an ideal triangle. -/
theorem not_idealTriangle_empty : ¬ IsIdealTriangle (∅ : Set UpperHalfSpace) := by
  intro hT
  obtain ⟨L₁, L₂, L₃, -, -, -, h⟩ := exists_sides _ hT
  obtain ⟨h1, h2⟩ := (h L₁).mpr (Or.inl rfl)
  rw [Set.subset_empty_iff.mp h2] at h1
  exact not_empty h1

/-- Non-example. The vertical half-plane over the real axis, which contains ideal triangles, is
not an ideal triangle: it contains geodesic lines that cross. -/
theorem not_idealTriangle_verticalPlane :
    ¬ IsIdealTriangle {p : UpperHalfSpace | p.z.im = 0} := by
  intro hT
  have h1 := disjoint_of_subset _ hT _ _ (verticalLine 0) unitHalfCircle
    (fun p hp => by
      show p.z.im = 0
      rw [show p.z = 0 from hp]
      rfl)
    (fun p hp => hp.1)
    (fun e => by
      have h2 : mk 0 2 two_pos ∈ {p : UpperHalfSpace | p.z = 0} := rfl
      rw [e] at h2
      have h3 := h2.2
      rw [mk_z, mk_t, Complex.zero_re] at h3
      norm_num at h3)
  exact Set.disjoint_left.mp h1 (show mk 0 1 one_pos ∈ {p : UpperHalfSpace | p.z = 0} from rfl)
    ⟨by simp, by simp⟩

/-- Non-example. The vertical strip `0 ≤ x ≤ 1` over the real axis, bounded by two geodesic lines
that share the end point `∞`, is not an ideal triangle. -/
theorem not_idealTriangle_strip :
    ¬ IsIdealTriangle {p : UpperHalfSpace | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1} := by
  intro hT
  have h1 := disjoint_of_subset _ hT _ _ (verticalLine (1 / 2)) halfCircle_zero_one
    (fun p hp => by
      have hp' : p.z = 1 / 2 := hp
      have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      have e2 : (1 / 2 : ℂ).im = 0 := by norm_num
      refine ⟨?_, ?_, ?_⟩ <;> rw [hp'] <;> norm_num [e1, e2])
    (fun p hp => by
      have h3 := halfCircle_zero_one_subset_triangle hp
      exact ⟨h3.1, h3.2.1, h3.2.2.1⟩)
    (fun e => by
      have h2 : mk (1 / 2) 2 two_pos ∈ {p : UpperHalfSpace | p.z = 1 / 2} := rfl
      rw [e] at h2
      have h3 := h2.2
      have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [mk_z, mk_t, e1] at h3
      norm_num at h3)
  refine Set.disjoint_left.mp h1
    (show mk (1 / 2) (1 / 2) (by norm_num) ∈ {p : UpperHalfSpace | p.z = 1 / 2} from rfl) ⟨?_, ?_⟩
  · rw [mk_z]
    norm_num
  · have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    rw [mk_z, mk_t, e1]
    norm_num

/-- Link with the ideal triangle of surface theory, `Surface.idealTriangle`, the closed triangle
of barycentric coordinates without its three vertices: the standard ideal triangle is
homeomorphic to it, by a map under which the sides over `0` and over `1` are the sides on which
the first and the second barycentric coordinate vanish, and the side on the half-circle is the
side on which the third one vanishes. -/
theorem exists_homeomorph_idealTriangle :
    IsIdealTriangle standardIdealTriangle ∧
      ∃ φ : standardIdealTriangle ≃ₜ Surface.idealTriangle, ∀ p : standardIdealTriangle,
        ((φ p : Fin 3 → ℝ) 0 = 0 ↔ (p : UpperHalfSpace).z.re = 0) ∧
        ((φ p : Fin 3 → ℝ) 1 = 0 ↔ (p : UpperHalfSpace).z.re = 1) ∧
        ((φ p : Fin 3 → ℝ) 2 = 0 ↔
          (p : UpperHalfSpace).z.re * (1 - (p : UpperHalfSpace).z.re) =
            (p : UpperHalfSpace).t * (p : UpperHalfSpace).t) :=
  ⟨standard, triangleHomeomorph, fun p =>
    ⟨triangleHomeomorph_apply_zero_eq_zero_iff p, triangleHomeomorph_apply_one_eq_zero_iff p,
      triangleHomeomorph_apply_two_eq_zero_iff p⟩⟩

/-- Link with the ideal triangle of surface theory. Every ideal triangle of hyperbolic space is
homeomorphic to `Surface.idealTriangle`, the closed triangle without its three vertices. -/
theorem nonempty_homeomorph_idealTriangle (T : Set UpperHalfSpace) (hT : IsIdealTriangle T) :
    Nonempty (T ≃ₜ Surface.idealTriangle) := by
  obtain ⟨g, rfl⟩ := hT
  exact nonempty_homeomorph_image_triangle g

end Sanity

end Geodesic

end Hyperbolic
