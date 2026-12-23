/-
Tests for the splitting of the 3-sphere along the Clifford torus.
-/
import Canon.Export.TQFT.CliffordSplitting
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Topology.RegularCells.SphereChains
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.WRT.CollarHeights

/-!
# Tests for the splitting along the Clifford torus

* Such a splitting exists; it is the one with the collar and the two solid tori of the Clifford
  torus, and with it the orientation of the sphere is determined.
* The first solid torus is `|z₂| < |z₁|`, the second `|z₁| < |z₂|`, and they are cut apart by the
  torus `|z₁|² = |z₂|² = 1/2`, reached at the height `0`; the closed solid tori are `|z₂|² ≤ 1/2`
  and `|z₁|² ≤ 1/2`.
* The circle `{1} × Circle` bounds a disc in the first solid torus and the circle `Circle × {1}`
  one in the second; the core of each solid torus is a great circle in a coordinate plane.
* Values of the collar at two heights, and the direction of the second circle.
* With other heights of the collar the skeins of the torus have the same operators.
* The splitting along the torus `|z₁| = 2 |z₂|` is not one along the Clifford torus, and neither is
  one with the circles of the torus identified with a twist.
-/

noncomputable section

namespace Export

open scoped Manifold ContDiff
open Metric Set WRT

variable {s s' : HeegaardSplitting Surface.torusOrientation 1}

/-- The coordinates of the collar of the Clifford torus. -/
theorem cliffordBicollar_apply (u w : Circle) (t : ℝ) :
    (Clifford.bicollar ((u, w), t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[√(1 - (1 + t / √(1 + t ^ 2)) / 2) * (u : ℂ).re,
        √(1 - (1 + t / √(1 + t ^ 2)) / 2) * (u : ℂ).im,
        √((1 + t / √(1 + t ^ 2)) / 2) * (w : ℂ).re,
        √((1 + t / √(1 + t ^ 2)) / 2) * (w : ℂ).im] := by
  ext i
  fin_cases i <;> simp [Clifford.bicollar, Complex.spherePair, Clifford.weight]

/-- A splitting along the Clifford torus has the solid torus and the collar of that torus. -/
theorem isCliffordSplitting_iff : IsCliffordSplitting s ↔
    s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar := by
  constructor
  · intro h
    refine ⟨TopologicalSpace.Opens.ext (Set.ext fun x => h.mem_lower_iff x), ?_⟩
    funext ⟨⟨u, w⟩, t⟩
    exact Subtype.ext ((h.bicollar_apply u w t).trans (cliffordBicollar_apply u w t).symm)
  · rintro ⟨hl, hb⟩
    exact ⟨fun x => by rw [hl]; rfl, fun u w t => by rw [hb]; exact cliffordBicollar_apply u w t⟩

/-- A splitting along the Clifford torus exists. -/
theorem exists_isCliffordSplitting :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1, IsCliffordSplitting s := by
  obtain ⟨s, hl, -, hb⟩ := Clifford.exists_heegaardSplitting
  exact ⟨s, isCliffordSplitting_iff.2 ⟨hl, hb⟩⟩

/-- Two splittings along the Clifford torus orient the sphere alike. -/
theorem IsCliffordSplitting.orientation_eq (h : IsCliffordSplitting s)
    (h' : IsCliffordSplitting s') : s.orientation = s'.orientation := by
  have hb : s'.bicollar = s.bicollar :=
    (isCliffordSplitting_iff.1 h').2.trans (isCliffordSplitting_iff.1 h).2.symm
  have h₂ := s'.preserves
  rw [hb] at h₂
  have hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) 1 s.bicollar :=
    s.isLocalDiffeomorph.contMDiff.of_le (by norm_num)
  have hf' : ∀ x, Function.Bijective
      (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) s.bicollar x) :=
    fun x => (s.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  have e₁ := (Manifold.Orientation.preserves_iff_eq_comap hf hf').1 s.preserves
  have e₂ := (Manifold.Orientation.preserves_iff_eq_comap hf hf').1 h₂
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  rcases Manifold.Orientation.eq_or_eq_neg s.orientation s'.orientation with e | e
  · exact e
  · rw [e, Manifold.Orientation.comap_neg, ← e₂] at e₁
    have := congrArg (fun o => o.toFun ((1, 1), 0)) e₁
    exact absurd this (Module.Ray.ne_neg_self _)

/-- The two open solid tori are the sides of the torus `|z₁| = |z₂|`. -/
theorem IsCliffordSplitting.mem_upper_iff (h : IsCliffordSplitting s)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ s.upper ↔ x.1 0 ^ 2 + x.1 1 ^ 2 < x.1 2 ^ 2 + x.1 3 ^ 2 := by
  have hb := (isCliffordSplitting_iff.1 h).2
  have hl := (isCliffordSplitting_iff.1 h).1
  have hz := s.image_zero
  rw [hb, Clifford.image_bicollar_zero, compl_inj_iff, hl] at hz
  change x ∈ s.upper ↔ x ∈ Clifford.upper
  have hd : ∀ y, y ∈ Clifford.lower → y ∉ s.upper := fun y hy hy' => by
    have h₁ : y ∉ range s.fstEmbedding := by rw [s.range_fstEmbedding]; exact fun h => h hy'
    have h₂ : y ∉ range s.sndEmbedding := by
      rw [s.range_sndEmbedding, hl]; exact fun h => h hy
    have hu : y ∈ range s.fstEmbedding ∪ range s.sndEmbedding := by
      rw [s.range_union_range]; exact mem_univ y
    exact hu.elim h₁ h₂
  have hd' : ∀ y, y ∈ Clifford.lower → y ∉ Clifford.upper := fun y
    (hy : Clifford.normSq₂ y.1 < Clifford.normSq₁ y.1)
    (hy' : Clifford.normSq₁ y.1 < Clifford.normSq₂ y.1) => lt_asymm hy hy'
  constructor
  · intro hx
    rcases hz.symm.subset (Or.inr hx) with hx' | hx'
    · exact absurd hx (hd x hx')
    · exact hx'
  · intro hx
    rcases hz.subset (Or.inr hx) with hx' | hx'
    · exact absurd hx (hd' x hx')
    · exact hx'

/-- The level `0` of the collar is the torus `|z₁|² = |z₂|² = 1/2`. -/
theorem IsCliffordSplitting.image_zero_eq (h : IsCliffordSplitting s) :
    s.bicollar '' (univ ×ˢ {0}) =
      {x | x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2} := by
  rw [s.image_zero]
  ext x
  have hs := Clifford.normSq_add x
  simp only [Clifford.normSq₁, Clifford.normSq₂] at hs
  simp only [mem_compl_iff, mem_union, SetLike.mem_coe, h.mem_lower_iff, h.mem_upper_iff,
    not_or, not_lt, mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

/-- The core circle of each solid torus lies in that torus. -/
theorem IsCliffordSplitting.cores (h : IsCliffordSplitting s)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((x.1 2 = 0 ∧ x.1 3 = 0) → x ∈ s.lower) ∧ ((x.1 0 = 0 ∧ x.1 1 = 0) → x ∈ s.upper) := by
  have hs := Clifford.normSq_add x
  simp only [Clifford.normSq₁, Clifford.normSq₂] at hs
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h.mem_lower_iff, h₁, h₂]
    rw [h₁, h₂] at hs
    nlinarith
  · rintro ⟨h₁, h₂⟩
    rw [h.mem_upper_iff, h₁, h₂]
    rw [h₁, h₂] at hs
    nlinarith

/-- The circle `{1} × Circle` of the level `0` bounds the disc `x₁ = 0 < x₀` of the first solid
torus: the points of the sphere there are either in that torus, on this circle, or outside. -/
theorem IsCliffordSplitting.meridian_bounds (h : IsCliffordSplitting s) (w : Circle)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : x.1 = !₂[√(1 - r), 0, √r * (w : ℂ).re, √r * (w : ℂ).im]) :
    x ∈ s.lower ∧
      (s.bicollar ((1, w), 0) : EuclideanSpace ℝ (Fin 4)) =
        !₂[√(1 - 1 / 2), 0, √(1 / 2) * (w : ℂ).re, √(1 / 2) * (w : ℂ).im] := by
  refine ⟨?_, ?_⟩
  · rw [h.mem_lower_iff, hx]
    have hw : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
      have := Circle.normSq_coe w
      rwa [Complex.normSq_apply] at this
    simp [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - r by linarith)]
    nlinarith
  · rw [h.bicollar_apply]
    simp

/-- The circle `Circle × {1}` of the level `0` bounds a disc of the second solid torus. -/
theorem IsCliffordSplitting.longitude_bounds (h : IsCliffordSplitting s) (u : Circle)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : x.1 = !₂[√r * (u : ℂ).re, √r * (u : ℂ).im, √(1 - r), 0]) :
    x ∈ s.upper ∧
      (s.bicollar ((u, 1), 0) : EuclideanSpace ℝ (Fin 4)) =
        !₂[√(1 - 1 / 2) * (u : ℂ).re, √(1 - 1 / 2) * (u : ℂ).im, √(1 / 2), 0] := by
  refine ⟨?_, ?_⟩
  · rw [h.mem_upper_iff, hx]
    have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
      have := Circle.normSq_coe u
      rwa [Complex.normSq_apply] at this
    simp [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - r by linarith)]
    nlinarith
  · rw [h.bicollar_apply]
    simp

/-- The height `3/4` of the collar has `|z₁|² = 1/5`, and the point `(1, i)` of the height `0`
has a positive last coordinate. -/
theorem IsCliffordSplitting.values (h : IsCliffordSplitting s) :
    (s.bicollar ((1, 1), 3 / 4) : EuclideanSpace ℝ (Fin 4)) 0 = √(1 / 5) ∧
      0 < (s.bicollar ((1, Circle.exp (Real.pi / 2)), 0) : EuclideanSpace ℝ (Fin 4)) 3 := by
  constructor
  · rw [h.bicollar_apply]
    have e : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
      rw [show (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    simp only [e, Matrix.cons_val_zero, Circle.coe_one, Complex.one_re,
      mul_one]
    norm_num
  · rw [h.bicollar_apply]
    simp [Circle.coe_exp]

/-- The negative heights lie in the first solid torus: the height `-3/4` has `|z₁|² = 4/5`. -/
theorem IsCliffordSplitting.values_negative (h : IsCliffordSplitting s) :
    (s.bicollar ((1, 1), -3 / 4) : EuclideanSpace ℝ (Fin 4)) 0 = √(4 / 5) ∧
      s.bicollar ((1, 1), -3 / 4) ∈ s.lower := by
  refine ⟨?_, s.mem_lower _ _ (by norm_num)⟩
  rw [h.bicollar_apply]
  have e : √(1 + (-3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 + (-3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [e, Matrix.cons_val_zero, Circle.coe_one, Complex.one_re, mul_one]
  norm_num

/-- Some splitting along the Clifford torus takes these values: at the height `3/4` it has
`|z₁|² = 1/5`, and the point `(1, i)` of the level `0` has a positive last coordinate. -/
theorem exists_isCliffordSplitting_values :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1, IsCliffordSplitting s ∧
      (s.bicollar ((1, 1), 3 / 4) : EuclideanSpace ℝ (Fin 4)) 0 = √(1 / 5) ∧
      0 < (s.bicollar ((1, Circle.exp (Real.pi / 2)), 0) : EuclideanSpace ℝ (Fin 4)) 3 := by
  obtain ⟨s, h⟩ := exists_isCliffordSplitting
  exact ⟨s, h, h.values⟩

/-- The two closed solid tori and the torus between them in the form of the source. -/
theorem IsCliffordSplitting.solid_tori (h : IsCliffordSplitting s) :
    (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ =
        {x | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2} ∧
      (s.lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ =
        {x | x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 / 2} := by
  constructor <;> ext x
  · have hs := Clifford.normSq_add x
    simp only [Clifford.normSq₁, Clifford.normSq₂] at hs
    rw [mem_compl_iff, SetLike.mem_coe, h.mem_upper_iff, not_lt, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · have hs := Clifford.normSq_add x
    simp only [Clifford.normSq₁, Clifford.normSq₂] at hs
    rw [mem_compl_iff, SetLike.mem_coe, h.mem_lower_iff, not_lt, mem_ofPred_eq]
    constructor <;> intro h <;> linarith

/-- In some splitting along the Clifford torus the circle `Circle × {1}` of the torus lies in the
half-plane `x₃ = 0`, which cuts the second solid torus in a disc, and the circle `{1} × Circle` in
the half-plane `x₁ = 0`, which cuts the first in a disc. -/
theorem exists_isCliffordSplitting_curves :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1, IsCliffordSplitting s ∧
      (∀ u : Circle, (s.bicollar ((u, 1), 0) : EuclideanSpace ℝ (Fin 4)) 3 = 0) ∧
      ∀ w : Circle, (s.bicollar ((1, w), 0) : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
  obtain ⟨s, h⟩ := exists_isCliffordSplitting
  exact ⟨s, h, fun u => by simp [h.bicollar_apply], fun w => by simp [h.bicollar_apply]⟩

/-- **Another identification of the torus.**  With the torus twisted by `(u, w) ↦ (u, u w)`, so that
the circle `Circle × {1}` winds around the second solid torus and bounds no disc there, the
splitting is not one along the Clifford torus in the sense of this notion. -/
theorem exists_not_isCliffordSplitting :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = Clifford.lower ∧ ¬ IsCliffordSplitting s := by
  obtain ⟨s, hs⟩ := exists_isCliffordSplitting
  let D := Torus.linDiffeomorph (a := 1) (b := 0) (c := 1) (d := 1) (by norm_num)
  refine ⟨{ s with
    bicollar := fun p => s.bicollar (D p.1, p.2)
    isLocalDiffeomorph := fun x => ?_
    injective := fun p q e => ?_
    preserves := ?_
    image_zero := ?_
    mem_lower := fun p t ht => s.mem_lower _ t ht
    mem_upper := fun p t ht => s.mem_upper _ t ht },
    (isCliffordSplitting_iff.1 hs).1, fun h => ?_⟩
  · exact ((D.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorphAt_comp_diffeomorph_iff
      (f := s.bicollar) (x := x)).2 (s.isLocalDiffeomorph _)
  · have e' := Prod.ext_iff.1 (s.injective e)
    exact Prod.ext (D.injective e'.1) e'.2
  · exact fun x => (s.preserves _).comp (Skein.preserves_prodMap_id_of_contMDiff D.contMDiff
      (Surface.preserves_torusOrientation_linMap (by norm_num)) x)
      (s.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((D.contMDiff.prodMap contMDiff_id).mdifferentiableAt (by simp))
  · rw [← s.image_zero]
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      exact ⟨(D p, t), ht, rfl⟩
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      exact ⟨(D.symm p, t), ht, by simp⟩
  · have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3)
      (h.bicollar_apply (Circle.exp (Real.pi / 2)) 1 0)
    have h₂ := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3)
      (hs.bicollar_apply (Circle.exp (Real.pi / 2)) (Circle.exp (Real.pi / 2)) 0)
    have e : D (Circle.exp (Real.pi / 2), 1) = (Circle.exp (Real.pi / 2),
        Circle.exp (Real.pi / 2)) := by
      show Torus.linMap 1 0 1 1 _ = _
      simp [Torus.linMap]
    simp only [e] at h₁
    have h₃ := h₂.symm.trans h₁
    simp [Circle.coe_exp] at h₃

/-! ### Other heights of the collar -/

/-- Every smooth increasing function between `0` and `1` is the one of the Clifford torus at other
heights. -/
theorem exists_weight_eq {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hd : ∀ t, 0 < deriv σ t)
    (hl : ∀ t, 0 < σ t) (hu : ∀ t, σ t < 1) :
    ∃ φ, IsReparam φ ∧ ∀ t, Clifford.weight (φ t) = σ t := by
  have hp : ∀ t, 0 < σ t * (1 - σ t) := fun t => mul_pos (hl t) (sub_pos.2 (hu t))
  have hq : ∀ t, 0 < √(σ t * (1 - σ t)) := fun t => Real.sqrt_pos.2 (hp t)
  have hw : ∀ t, Clifford.weight ((2 * σ t - 1) / (2 * √(σ t * (1 - σ t)))) = σ t := fun t => by
    have e : 1 + ((2 * σ t - 1) / (2 * √(σ t * (1 - σ t)))) ^ 2 =
        (1 / (2 * √(σ t * (1 - σ t)))) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (hp t).le]
      have h₁ := (hl t).ne'
      have h₂ : 1 - σ t ≠ 0 := (sub_pos.2 (hu t)).ne'
      field_simp
      ring
    have := (hq t).ne'
    rw [Clifford.weight, e, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  refine ⟨fun t => (2 * σ t - 1) / (2 * √(σ t * (1 - σ t))), ⟨?_, fun t => ?_⟩, hw⟩
  · exact ((contDiff_const.mul hσ).sub contDiff_const).div
      (contDiff_const.mul ((hσ.mul (contDiff_const.sub hσ)).sqrt fun t => (hp t).ne'))
      fun t => (mul_pos two_pos (hq t)).ne'
  · have h := (hσ.differentiable (by simp) t).hasDerivAt
    have h' := ((h.const_mul 2).sub_const 1).div
      (((h.mul (h.const_sub 1)).sqrt (hp t).ne').const_mul 2) (mul_pos two_pos (hq t)).ne'
    refine lt_of_lt_of_eq ?_ h'.deriv.symm
    have e : 2 * deriv σ t * (2 * √(σ t * (1 - σ t))) - (2 * σ t - 1) *
        (2 * ((deriv σ t * (1 - σ t) + σ t * -deriv σ t) / (2 * √(σ t * (1 - σ t))))) =
          deriv σ t / √(σ t * (1 - σ t)) := by
      have := (hq t).ne'
      have e₁ : √(σ t * (1 - σ t)) ^ 2 = σ t * (1 - σ t) := Real.sq_sqrt (hp t).le
      field_simp
      rw [e₁]
      ring
    exact div_pos (e ▸ div_pos (hd t) (hq t)) (by have := hq t; positivity)

/-- **The heights of the collar do not matter.**  With the squared modulus `|z₂|² = σ t` of any
smooth increasing function at the height `t` instead, the torus being reached at the height `0`,
the skeins of the torus have the same operators. -/
theorem IsCliffordSplitting.exists_changeHeights (h : IsCliffordSplitting s) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hd : ∀ t, 0 < deriv σ t) (hl : ∀ t, 0 < σ t) (hu : ∀ t, σ t < 1)
    (hσ₀ : σ 0 = 1 / 2) : ∃ (φ : ℝ → ℝ) (hφ : IsReparam φ) (h₀ : φ 0 = 0),
      (∀ (u w : Circle) (t : ℝ),
        ((s.changeHeights hφ h₀).bicollar ((u, w), t) : EuclideanSpace ℝ (Fin 4)) =
          !₂[√(1 - σ t) * (u : ℂ).re, √(1 - σ t) * (u : ℂ).im,
            √(σ t) * (w : ℂ).re, √(σ t) * (w : ℂ).im]) ∧
      ∀ (R : Type) [CommRing R] (A : Rˣ) (x : Skein.SkeinAlgebra Surface.torusOrientation R A),
        skeinOperator (s.changeHeights hφ h₀) R A x = skeinOperator s R A x := by
  obtain ⟨φ, hφ, hw⟩ := exists_weight_eq hσ hd hl hu
  have h₀ : φ 0 = 0 := by
    have e := (hw 0).trans hσ₀
    exact le_antisymm (not_lt.1 fun h => (((Clifford.half_lt_weight_iff _).2 h).ne' e))
      (not_lt.1 fun h => ((Clifford.weight_lt_half_iff _).2 h).ne e)
  refine ⟨φ, hφ, h₀, fun u w t => ?_, fun R _ A x => s.skeinOperator_changeHeights hφ h₀ R A x⟩
  rw [← hw t]
  exact h.bicollar_apply u w (φ t)

/-! ### Another torus -/

/-- The linear map `(z₁, z₂) ↦ (2 z₁, z₂)`. -/
def stretch : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x := !₂[2 * x 0, 2 * x 1, x 2, x 3]
      invFun x := !₂[x 0 / 2, x 1 / 2, x 2, x 3]
      map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
      map_smul' c x := by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv x := by ext i; fin_cases i <;> simp
      right_inv x := by ext i; fin_cases i <;> simp [mul_div_cancel₀] }

/-- The parallel torus `|z₁| = 2 |z₂|` splits the sphere into two solid tori. -/
theorem isHeegaardSplitting_parallel : Manifold3.IsHeegaardSplitting 1
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      4 * Clifford.normSq₂ x.1 ≤ Clifford.normSq₁ x.1}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      Clifford.normSq₁ x.1 ≤ 4 * Clifford.normSq₂ x.1} := by
  have h := Clifford.isHeegaardSplitting.image
    (Topology.sphereHomeomorphOfContinuousLinearEquiv stretch)
  have key : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ c : ℝ, 0 < c ∧
      Clifford.normSq₁ (Topology.sphereHomeomorphOfContinuousLinearEquiv stretch x).1 =
        4 * (c * Clifford.normSq₁ x.1) ∧
      Clifford.normSq₂ (Topology.sphereHomeomorphOfContinuousLinearEquiv stretch x).1 =
        c * Clifford.normSq₂ x.1 := by
    intro x
    have hp : 0 < ‖stretch x.1‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (by simp [ne_zero_of_mem_unit_sphere x]))
    refine ⟨‖stretch x.1‖⁻¹ ^ 2, pow_pos hp 2, ?_, ?_⟩
    · show (‖stretch x.1‖⁻¹ * (2 * x.1 0)) ^ 2 + (‖stretch x.1‖⁻¹ * (2 * x.1 1)) ^ 2 =
        4 * (‖stretch x.1‖⁻¹ ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2))
      ring
    · show (‖stretch x.1‖⁻¹ * x.1 2) ^ 2 + (‖stretch x.1‖⁻¹ * x.1 3) ^ 2 =
        ‖stretch x.1‖⁻¹ ^ 2 * (x.1 2 ^ 2 + x.1 3 ^ 2)
      ring
  convert h using 1 <;>
  · ext y
    obtain ⟨x, rfl⟩ := (Topology.sphereHomeomorphOfContinuousLinearEquiv stretch).surjective y
    obtain ⟨c, hc, h₁, h₂⟩ := key x
    rw [(Topology.sphereHomeomorphOfContinuousLinearEquiv stretch).injective.mem_set_image,
      mem_ofPred_eq, h₁, h₂, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4),
      mul_le_mul_iff_right₀ hc]
    exact not_lt.symm

/-- The squared modulus `|z₂|²` increases with the height. -/
theorem strictMono_weight : StrictMono Clifford.weight := fun a b h => by
  have := Real.strictMonoOn_sin (Ioo_subset_Icc_self (Real.arctan_mem_Ioo a))
    (Ioo_subset_Icc_self (Real.arctan_mem_Ioo b)) (Real.arctan_strictMono h)
  rw [Real.sin_arctan, Real.sin_arctan] at this
  unfold Clifford.weight
  linarith

/-- At the height `-3/4` the squared modulus `|z₂|²` is `1/5`. -/
theorem weight_neg : Clifford.weight (-3 / 4) = 1 / 5 := by
  have e : √(1 + (-3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 + (-3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [Clifford.weight, e]
  norm_num

/-- **A splitting of genus one along another torus**, the torus `|z₁| = 2 |z₂|`, is not one along
the Clifford torus. -/
theorem exists_not_isCliffordSplitting_torus :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ s.lower ↔
        4 * (x.1 2 ^ 2 + x.1 3 ^ 2) < x.1 0 ^ 2 + x.1 1 ^ 2) ∧ ¬ IsCliffordSplitting s := by
  obtain ⟨s, hl, hu, hb⟩ := Clifford.exists_heegaardSplitting
  have hn₁ : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Clifford.normSq₁ x.1 := by unfold Clifford.normSq₁; fun_prop
  have hn₂ : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Clifford.normSq₂ x.1 := by unfold Clifford.normSq₂; fun_prop
  let L : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨{x | 4 * Clifford.normSq₂ x.1 < Clifford.normSq₁ x.1}, isOpen_lt (hn₂.const_mul 4) hn₁⟩
  let U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨{x | Clifford.normSq₁ x.1 < 4 * Clifford.normSq₂ x.1}, isOpen_lt hn₁ (hn₂.const_mul 4)⟩
  have hr : IsReparam fun t => t - 3 / 4 := ⟨contDiff_id.sub contDiff_const, fun t => by simp⟩
  have hv : ∀ p, Clifford.normSq₁ (s.bicollar (p, -3 / 4)).1 = 4 / 5 ∧
      Clifford.normSq₂ (s.bicollar (p, -3 / 4)).1 = 1 / 5 := fun p => by
    rw [hb, Clifford.normSq₁_bicollar, Clifford.normSq₂_bicollar, weight_neg]
    norm_num
  refine ⟨HeegaardSplitting.ofIsHeegaardSplitting s.orientation L U
    (fun p => s.bicollar (p.1, p.2 - 3 / 4)) ?_ (fun p => ?_) (fun p q e => ?_)
    (Skein.Collar.preserves_level s.isLocalDiffeomorph.contMDiff s.preserves hr.1 hr.2) ?_ ?_ ?_,
    fun x => Iff.rfl, fun h => ?_⟩
  · convert isHeegaardSplitting_parallel using 1
    · exact Set.ext fun x => not_lt (a := Clifford.normSq₁ x.1) (b := 4 * Clifford.normSq₂ x.1)
    · exact Set.ext fun x => not_lt (a := 4 * Clifford.normSq₂ x.1) (b := Clifford.normSq₁ x.1)
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) _
      (IsLocalDiffeomorph.prodMap (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
        (Manifold.isLocalDiffeomorph_of_deriv_ne_zero hr.1 fun t => (hr.2 t).ne') p)
      (s.isLocalDiffeomorph _)
  · have e' := Prod.ext_iff.1 (s.injective e)
    exact Prod.ext e'.1 (sub_left_injective e'.2)
  · ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      obtain ⟨h₁, h₂⟩ := hv p
      rw [show (-3 / 4 : ℝ) = 0 - 3 / 4 by norm_num] at h₁ h₂
      rintro (h | h)
      · have h : 4 * Clifford.normSq₂ (s.bicollar (p, 0 - 3 / 4)).1 <
          Clifford.normSq₁ (s.bicollar (p, 0 - 3 / 4)).1 := h
        linarith
      · have h : Clifford.normSq₁ (s.bicollar (p, 0 - 3 / 4)).1 <
          4 * Clifford.normSq₂ (s.bicollar (p, 0 - 3 / 4)).1 := h
        linarith
    · intro hx
      have h₀ := Clifford.normSq_add x
      have h₁ : ¬ 4 * Clifford.normSq₂ x.1 < Clifford.normSq₁ x.1 := fun h => hx (Or.inl h)
      have h₂ : ¬ Clifford.normSq₁ x.1 < 4 * Clifford.normSq₂ x.1 := fun h => hx (Or.inr h)
      have e : Clifford.normSq₂ x.1 = 1 / 5 := by linarith
      obtain ⟨⟨p, t⟩, rfl⟩ : x ∈ range Clifford.bicollar := by
        rw [Clifford.range_bicollar]
        exact ⟨(Clifford.normSq₁_pos_iff _).1 (by linarith),
          (Clifford.normSq₂_pos_iff _).1 (by linarith)⟩
      rw [Clifford.normSq₂_bicollar, ← weight_neg] at e
      refine ⟨(p, 0), ⟨trivial, rfl⟩, ?_⟩
      rw [hb, show t = 0 - 3 / 4 from (strictMono_weight.injective e).trans (by norm_num)]
  · intro p t ht
    have := strictMono_weight (show t - 3 / 4 < -3 / 4 by linarith)
    rw [weight_neg] at this
    show 4 * Clifford.normSq₂ (s.bicollar (p, t - 3 / 4)).1 <
      Clifford.normSq₁ (s.bicollar (p, t - 3 / 4)).1
    rw [hb, Clifford.normSq₁_bicollar, Clifford.normSq₂_bicollar]
    linarith
  · intro p t ht
    have := strictMono_weight (show -3 / 4 < t - 3 / 4 by linarith)
    rw [weight_neg] at this
    show Clifford.normSq₁ (s.bicollar (p, t - 3 / 4)).1 <
      4 * Clifford.normSq₂ (s.bicollar (p, t - 3 / 4)).1
    rw [hb, Clifford.normSq₁_bicollar, Clifford.normSq₂_bicollar]
    linarith
  · obtain ⟨h₁, h₂⟩ := hv (1, 1)
    have hm : 4 * Clifford.normSq₂ (s.bicollar ((1, 1), -3 / 4)).1 <
        Clifford.normSq₁ (s.bicollar ((1, 1), -3 / 4)).1 :=
      (h.mem_lower_iff (s.bicollar ((1, 1), -3 / 4))).2 (h₂.trans_lt (h₁.trans_gt (by norm_num)))
    linarith

end Export

end
