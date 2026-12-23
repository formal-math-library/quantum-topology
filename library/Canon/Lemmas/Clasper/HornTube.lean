/-
The horn torus in `ℝ × ℂ`, a solid torus which touches itself at one point, and the manifold
obtained by cutting out its core and gluing the open solid torus back with its angles exchanged.
-/
import Canon.Lemmas.Clasper.RoundTube
import Canon.Lemmas.Manifold3.OrientedSurgeryExists

/-!
# The horn torus

The horn torus in `ℝ × ℂ` is the set of the points at distance at most `2` from the horizontal
circle of radius `2` about the vertical axis.  Its interior is an open solid torus around this
circle, but the closed set is not a solid torus: all its meridian discs pass through the origin.
This file parametrises it and reglues its interior: the core is cut out, and the open solid torus
is glued back with its two angles exchanged.  The result is a manifold, although the closed solid
torus is not embedded.

## Main definitions

* `Clasper.hornTube`: the parametrisation, by `ℝ × ℂ` with the disc coordinate in the unit disc.
* `Clasper.hornTurn a b c d`: the bijection of `ℝ × ℂ` which changes the two angles of the
  punctured open horn torus linearly and fixes all other points.
* `Clasper.hornRegluing`: the regluing, by the exchange of the angles.

## Main results

* `Clasper.hornTube_eq_iff`, `Clasper.preservesAt_hornTube`: the open horn torus is embedded,
  preserving orientation.
* `Clasper.hornTube_neg_one`: the meridian discs of the closed horn torus meet at the origin.
* `Clasper.exists_orientation_hornRegluing`: the reglued manifold is oriented, compatibly with
  the complement of the core and with the open horn torus.
* `Clasper.hornTurn_hornTube`: the gluing rule.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

open Manifold3 (expCoord angleChange norm_expCoord_angleChange stdOrientationRealComplex)
open Manifold.Orientation (ofModel)

/-! ### The change of the angles -/

/-- Two points in exponential coordinates on the open horn torus with the same image differ by a
period in each angle. -/
theorem exists_int_of_roundTube_expCoord_eq {x x' : ℝ × ℂ} (hx : ‖(expCoord x).2‖ < 2)
    (hx' : ‖(expCoord x').2‖ < 2) (h : roundTube (expCoord x) = roundTube (expCoord x')) :
    ∃ k m : ℤ, x.1 = x'.1 + k * (2 * Real.pi) ∧ x.2 = x'.2 + m * (2 * Real.pi * Complex.I) := by
  obtain ⟨h1, h2⟩ := (roundTube_eq_iff hx hx').1 h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨k, m, ?_, hm⟩
  have h3 : ((x.1 - x'.1 - k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = 0 := by
    have h4 : (x.1 : ℂ) * Complex.I = (x'.1 : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := hk
    push_cast
    linear_combination h4
  have h5 := (mul_eq_zero.1 h3).resolve_right Complex.I_ne_zero
  have h6 : x.1 - x'.1 - k * (2 * Real.pi) = 0 := by exact_mod_cast h5
  linarith

/-- A change of the angles by an integral matrix is compatible with the periods. -/
theorem roundTube_expCoord_angleChange_congr (a b c d : ℤ) {x x' : ℝ × ℂ}
    (hx : ‖(expCoord x).2‖ < 2) (hx' : ‖(expCoord x').2‖ < 2)
    (h : roundTube (expCoord x) = roundTube (expCoord x')) :
    roundTube (expCoord (angleChange a b c d x)) =
      roundTube (expCoord (angleChange a b c d x')) := by
  obtain ⟨k, m, h1, h2⟩ := exists_int_of_roundTube_expCoord_eq hx hx' h
  have him : x.2.im = x'.2.im + m * (2 * Real.pi) := by
    rw [h2]
    simp
  have hre : x.2.re = x'.2.re := by
    rw [h2]
    simp
  refine (roundTube_eq_iff ?_ ?_).2 ⟨?_, ?_⟩
  · rwa [norm_expCoord_angleChange]
  · rwa [norm_expCoord_angleChange]
  · simp only [expCoord]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨d * m + c * k, ?_⟩
    rw [Manifold3.angleChange_apply, Manifold3.angleChange_apply, hre, him, h1]
    push_cast
    ring
  · simp only [expCoord]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨b * m + a * k, ?_⟩
    rw [Manifold3.angleChange_apply, Manifold3.angleChange_apply, him, h1]
    push_cast
    ring

open Classical in
/-- The linear change of the two angles of the punctured open horn torus by the matrix with
entries `a`, `b`, `c`, `d`; it fixes all other points of `ℝ × ℂ`. -/
def hornTurn (a b c d : ℤ) (y : ℝ × ℂ) : ℝ × ℂ :=
  if h : ∃ x, ‖(expCoord x).2‖ < 2 ∧ roundTube (expCoord x) = y then
    roundTube (expCoord (angleChange a b c d h.choose))
  else y

/-- The change of the angles on the punctured open horn torus. -/
theorem hornTurn_apply (a b c d : ℤ) {x : ℝ × ℂ} (hx : ‖(expCoord x).2‖ < 2) :
    hornTurn a b c d (roundTube (expCoord x)) = roundTube (expCoord (angleChange a b c d x)) := by
  have h : ∃ x', ‖(expCoord x').2‖ < 2 ∧ roundTube (expCoord x') = roundTube (expCoord x) :=
    ⟨x, hx, rfl⟩
  rw [hornTurn, dif_pos h]
  exact roundTube_expCoord_angleChange_congr a b c d h.choose_spec.1 hx h.choose_spec.2

/-- The change of the angles fixes the points off the punctured open horn torus. -/
theorem hornTurn_of_not {a b c d : ℤ} {y : ℝ × ℂ}
    (h : ¬ ∃ x, ‖(expCoord x).2‖ < 2 ∧ roundTube (expCoord x) = y) : hornTurn a b c d y = y :=
  dif_neg h

/-- A change of the angles of determinant one is undone by the change with the inverse matrix. -/
theorem hornTurn_hornTurn {a b c d : ℤ} (h : a * d - b * c = 1) (y : ℝ × ℂ) :
    hornTurn d (-b) (-c) a (hornTurn a b c d y) = y := by
  by_cases hy : ∃ x, ‖(expCoord x).2‖ < 2 ∧ roundTube (expCoord x) = y
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [hornTurn_apply a b c d hx, hornTurn_apply _ _ _ _ (by rwa [norm_expCoord_angleChange])]
    have h1 : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
    rw [Int.cast_neg, Int.cast_neg, Manifold3.angleChange_inv_apply h1]
  · rw [hornTurn_of_not hy, hornTurn_of_not hy]

/-! ### The open horn torus as a subset -/

/-- The point of the round torus with disc coordinate `w` has distance `‖w‖` from the core. -/
theorem sq_add_sq_roundTube (t : ℝ) {w : ℂ} (hw : ‖w‖ < 2) :
    (roundTube (t, w)).1 ^ 2 + (‖(roundTube (t, w)).2‖ - 2) ^ 2 = ‖w‖ ^ 2 := by
  have h1 : 0 < 2 + w.re := by linarith [(abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)).1]
  have h2 : ‖(roundTube (t, w)).2‖ = 2 + w.re := by
    rw [roundTube, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h1.le]
  rw [h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [roundTube]
  ring

/-- The points at distance less than `2` from the core form the open horn torus. -/
theorem exists_roundTube_eq {y : ℝ × ℂ} (h : y.1 ^ 2 + (‖y.2‖ - 2) ^ 2 < 4) :
    ∃ (t : ℝ) (w : ℂ), ‖w‖ < 2 ∧ roundTube (t, w) = y := by
  refine ⟨Complex.arg y.2, ((‖y.2‖ - 2 : ℝ) : ℂ) - (y.1 : ℂ) * Complex.I, ?_, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im, Complex.mul_im,
      add_zero, zero_sub]
    nlinarith
  · unfold roundTube
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]
      rw [add_sub_cancel]
      exact Complex.norm_mul_exp_arg_mul_I y.2

/-- The points of the open horn torus off its core are those with exponential coordinates. -/
theorem mem_punctured_iff {y : ℝ × ℂ} :
    (y.1 ≠ 0 ∨ ‖y.2‖ ≠ 2) ∧ y.1 ^ 2 + (‖y.2‖ - 2) ^ 2 < 4 ↔
      ∃ x, ‖(expCoord x).2‖ < 2 ∧ roundTube (expCoord x) = y := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, w, hw, rfl⟩ := exists_roundTube_eq h2
    have hw0 : w ≠ 0 := by
      rintro rfl
      have h3 := sq_add_sq_roundTube t (w := 0) (by simp)
      rw [norm_zero] at h3
      obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
        (h3.trans (zero_pow two_ne_zero))
      exact h1.elim (fun h => h ((pow_eq_zero_iff two_ne_zero).1 h4))
        fun h => h (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5))
    refine ⟨(t, Complex.log w), ?_, ?_⟩
    · simpa [expCoord, Complex.exp_log hw0] using hw
    · simp [expCoord, Complex.exp_log hw0]
  · rintro ⟨x, hx, rfl⟩
    have h3 : (roundTube (expCoord x)).1 ^ 2 + (‖(roundTube (expCoord x)).2‖ - 2) ^ 2 =
        ‖(expCoord x).2‖ ^ 2 := sq_add_sq_roundTube x.1 hx
    have h4 : 0 < ‖(expCoord x).2‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
    refine ⟨?_, by rw [h3]; nlinarith⟩
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [h.1, h.2] at h3
    nlinarith

/-! ### Smoothness and orientation -/

/-- The round torus preserves orientation where its disc coordinate has norm less than `2`. -/
theorem preservesAt_roundTube_of_lt_two {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) :
    (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) roundTube q := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [det_fderiv_roundTube]
  linarith [(abs_lt.1 ((Complex.abs_re_le_norm q.2).trans_lt hq)).1]

/-- The round torus in exponential coordinates is smooth. -/
theorem contDiff_roundTube_expCoord : ContDiff ℝ ∞ (roundTube ∘ expCoord) :=
  contDiff_roundTube.comp Manifold3.contDiff_expCoord

/-- The round torus in exponential coordinates preserves orientation on the open horn torus. -/
theorem preservesAt_roundTube_expCoord {x : ℝ × ℂ} (hx : ‖(expCoord x).2‖ < 2) :
    (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (roundTube ∘ expCoord) x :=
  (preservesAt_roundTube_of_lt_two hx).comp (Manifold3.preservesAt_expCoord x)
    (contDiff_roundTube.differentiable (by simp) _).mdifferentiableAt
    (Manifold3.hasFDerivAt_expCoord x).differentiableAt.mdifferentiableAt

/-- The condition to lie in the open horn torus is open in exponential coordinates. -/
theorem eventually_norm_expCoord_lt {x : ℝ × ℂ} (hx : ‖(expCoord x).2‖ < 2) :
    ∀ᶠ z in 𝓝 x, ‖(expCoord z).2‖ < 2 := by
  have hc : Continuous fun z : ℝ × ℂ => ‖(expCoord z).2‖ := by
    unfold expCoord
    fun_prop
  exact hc.continuousAt.eventually_lt_const hx

/-- The change of the angles is smooth on the punctured open horn torus. -/
theorem contMDiffAt_hornTurn (a b c d : ℤ) {x : ℝ × ℂ} (hx : ‖(expCoord x).2‖ < 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (hornTurn a b c d) (roundTube (expCoord x)) := by
  refine Manifold.contMDiffAt_of_comp_eventuallyEq (f := roundTube ∘ expCoord)
    (f' := (roundTube ∘ expCoord) ∘ angleChange a b c d) (by simp)
    contDiff_roundTube_expCoord.contMDiff.contMDiffAt ?_ ?_ ?_
  · obtain ⟨A, hA, -⟩ := preservesAt_roundTube_expCoord hx
    have h : ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (roundTube ∘ expCoord) x) = A :=
      funext fun v => (hA v).symm
    rw [h]
    exact A.bijective
  · exact (contDiff_roundTube_expCoord.comp
      (angleChange a b c d : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)).contDiff).contMDiff.contMDiffAt
  · filter_upwards [eventually_norm_expCoord_lt hx] with z hz
    exact hornTurn_apply a b c d hz

/-- A change of the angles of determinant one preserves orientation on the punctured open horn
torus. -/
theorem preservesAt_hornTurn {a b c d : ℤ} (h : a * d - b * c = 1) {x : ℝ × ℂ}
    (hx : ‖(expCoord x).2‖ < 2) :
    (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (hornTurn a b c d)
      (roundTube (expCoord x)) := by
  have hdet : (0 : ℝ) < a * d - b * c := by
    have h1 : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
    linarith
  have hd := contDiff_roundTube_expCoord.differentiable (by simp)
  have h1 : (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      ((roundTube ∘ expCoord) ∘ angleChange a b c d) x :=
    (preservesAt_roundTube_expCoord (by rwa [norm_expCoord_angleChange])).comp
      (Manifold3.preservesAt_angleChange hdet x) (hd _).mdifferentiableAt
      (angleChange a b c d).differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := roundTube ∘ expCoord)
    (preservesAt_roundTube_expCoord hx) (h1.congr_of_eventuallyEq ?_)
    ((contMDiffAt_hornTurn a b c d hx).mdifferentiableAt (by simp)) (hd _).mdifferentiableAt
  filter_upwards [eventually_norm_expCoord_lt hx] with z hz
  exact (hornTurn_apply a b c d hz).symm

/-! ### The regluing -/

/-- The regluing of `ℝ × ℂ` along the horn torus: the complement of the core and the open horn
torus are glued along the punctured open horn torus by the exchange of its two angles. -/
def hornRegluing : Manifold.Regluing (ℝ × ℂ) where
  U := ⟨{y | y.1 ≠ 0 ∨ ‖y.2‖ ≠ 2}, (isOpen_ne_fun continuous_fst continuous_const).union
    (isOpen_ne_fun continuous_snd.norm continuous_const)⟩
  Z := ⟨{y | y.1 ^ 2 + (‖y.2‖ - 2) ^ 2 < 4}, isOpen_lt ((continuous_fst.pow 2).add
    ((continuous_snd.norm.sub continuous_const).pow 2)) continuous_const⟩
  σ := hornTurn 0 1 (-1) 0
  τ := hornTurn 0 (-1) 1 0
  cover y := by
    by_cases h : y.1 ≠ 0 ∨ ‖y.2‖ ≠ 2
    · exact Or.inl h
    · rw [not_or, not_not, not_not] at h
      refine Or.inr ?_
      change y.1 ^ 2 + (‖y.2‖ - 2) ^ 2 < 4
      rw [h.1, h.2]
      norm_num
  τ_σ y := hornTurn_hornTurn (a := 0) (b := 1) (c := -1) (d := 0) (by norm_num) y
  σ_τ y := hornTurn_hornTurn (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) y
  σ_mem y hU hZ := by
    obtain ⟨x, hx, rfl⟩ := mem_punctured_iff.1 ⟨hU, hZ⟩
    rw [hornTurn_apply _ _ _ _ hx]
    exact mem_punctured_iff.2 ⟨_, by rwa [norm_expCoord_angleChange], rfl⟩
  σ_of_notMem y h := hornTurn_of_not fun h' => h (mem_punctured_iff.2 h')
  continuousOn_σ y hy := by
    obtain ⟨x, hx, rfl⟩ := mem_punctured_iff.1 hy
    exact (contMDiffAt_hornTurn _ _ _ _ hx).continuousAt.continuousWithinAt
  continuousOn_τ y hy := by
    obtain ⟨x, hx, rfl⟩ := mem_punctured_iff.1 hy
    exact (contMDiffAt_hornTurn _ _ _ _ hx).continuousAt.continuousWithinAt

/-- The gluing map of the horn torus is smooth. -/
theorem isSmooth_hornRegluing : hornRegluing.IsSmooth 𝓘(ℝ, ℝ × ℂ) ∞ := by
  constructor <;>
  · intro y hU hZ
    obtain ⟨x, hx, rfl⟩ := mem_punctured_iff.1 ⟨hU, hZ⟩
    exact contMDiffAt_hornTurn _ _ _ _ hx

instance : IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ hornRegluing.Space :=
  Manifold.Regluing.isManifold isSmooth_hornRegluing

/-- The complement of the core is smoothly embedded in the reglued manifold. -/
theorem contMDiffAt_hornRegluing_mk {y : ℝ × ℂ} (hy : y ∈ hornRegluing.U) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Manifold.Regluing.Space.mk (D := hornRegluing)) y :=
  contMDiffAt_subtype_iff.1
    ((Manifold.Regluing.contMDiff_inU isSmooth_hornRegluing).contMDiffAt (x := ⟨y, hy⟩))

/-- The open horn torus is smoothly embedded in the reglued manifold. -/
theorem contMDiffAt_hornRegluing_turn {y : ℝ × ℂ} (hy : y ∈ hornRegluing.Z) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun y => Manifold.Regluing.Space.mk (D := hornRegluing) (hornTurn 0 1 (-1) 0 y)) y := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ fun b : hornRegluing.Z =>
      Manifold.Regluing.Space.mk (D := hornRegluing) (hornRegluing.σ b) :=
    Manifold.Regluing.contMDiff_inZ isSmooth_hornRegluing
  exact (contMDiffAt_subtype_iff (U := hornRegluing.Z) (x := ⟨y, hy⟩)
    (f := fun y => Manifold.Regluing.Space.mk (D := hornRegluing) (hornRegluing.σ y))).1
    (h ⟨y, hy⟩)

/-- The reglued manifold has an orientation which agrees with that of `ℝ × ℂ` on the complement
of the core and on the open horn torus. -/
theorem exists_orientation_hornRegluing :
    ∃ o' : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) hornRegluing.Space,
      (∀ y ∈ hornRegluing.U, (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o'
        Manifold.Regluing.Space.mk y) ∧
      ∀ y ∈ hornRegluing.Z, (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o'
        (fun y => Manifold.Regluing.Space.mk (hornTurn 0 1 (-1) 0 y)) y := by
  set o := ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex
  have hD1 : hornRegluing.IsSmooth 𝓘(ℝ, ℝ × ℂ) 1 :=
    ⟨fun y hU hZ => (isSmooth_hornRegluing.1 y hU hZ).of_le (by simp),
      fun y hU hZ => (isSmooth_hornRegluing.2 y hU hZ).of_le (by simp)⟩
  obtain ⟨o', h1, h2⟩ := Manifold.Regluing.exists_orientation hD1 o fun y hU hZ => by
    obtain ⟨x, hx, rfl⟩ := mem_punctured_iff.1 ⟨hU, hZ⟩
    exact preservesAt_hornTurn (by norm_num) hx
  refine ⟨o', fun y hy => ?_, fun y hy => ?_⟩
  · exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (o.restrictOpens_preserves hornRegluing.U ⟨y, hy⟩) (h1 ⟨y, hy⟩)
      ((contMDiffAt_hornRegluing_mk hy).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (o.restrictOpens_preserves hornRegluing.Z ⟨y, hy⟩) (h2 ⟨y, hy⟩)
      ((contMDiffAt_hornRegluing_turn hy).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

/-! ### The horn torus -/

/-- The horn torus: the round solid torus `Clasper.roundTube` with its disc coordinate doubled. -/
def hornTube (p : ℝ × ℂ) : ℝ × ℂ := roundTube (p.1, 2 * p.2)

/-- The horn torus is smooth. -/
theorem contDiff_hornTube : ContDiff ℝ ∞ hornTube :=
  contDiff_roundTube.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

/-- The meridian discs of the horn torus all touch the origin. -/
theorem hornTube_neg_one (t : ℝ) : hornTube (t, -1) = 0 := by
  simp [hornTube, roundTube]

private theorem norm_two_mul_lt {w : ℂ} (hw : ‖w‖ < 1) : ‖2 * w‖ < 2 := by
  rw [norm_mul, Complex.norm_ofNat]
  linarith

/-- The open horn torus is embedded, up to the period of the angle. -/
theorem hornTube_eq_iff {q q' : ℝ × ℂ} (hq : ‖q.2‖ < 1) (hq' : ‖q'.2‖ < 1) :
    hornTube q = hornTube q' ↔
      q.2 = q'.2 ∧ Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
  rw [hornTube, hornTube, roundTube_eq_iff (norm_two_mul_lt hq) (norm_two_mul_lt hq')]
  simp

/-- The open horn torus preserves orientation. -/
theorem preservesAt_hornTube {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) :
    (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) hornTube q := by
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, 2 * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_smul (2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by simp))
  refine Manifold.Orientation.PreservesAt.comp (f := fun p : ℝ × ℂ => (p.1, 2 * p.2))
    (g := roundTube) (preservesAt_roundTube_of_lt_two (norm_two_mul_lt hq)) ?_
    (contDiff_roundTube.differentiable (by simp) _).mdifferentiableAt
    hd.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h3 : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ) :
      ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap LinearMap.id ((2 : ℝ) • LinearMap.id) := by
    ext p <;> simp
  rw [hd.fderiv, ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    LinearMap.det_smul, LinearMap.det_id]
  simp

/-- The open horn torus is the second open subset of the regluing. -/
theorem hornTube_mem {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) : hornTube q ∈ hornRegluing.Z := by
  change (hornTube q).1 ^ 2 + (‖(hornTube q).2‖ - 2) ^ 2 < 4
  rw [hornTube, sq_add_sq_roundTube q.1 (norm_two_mul_lt hq)]
  nlinarith [norm_two_mul_lt hq, norm_nonneg (2 * q.2)]

/-- The core of the horn torus is the horizontal circle of radius `2`. -/
theorem exists_hornTube_zero_eq_iff {y : ℝ × ℂ} :
    (∃ t : ℝ, hornTube (t, 0) = y) ↔ y.1 = 0 ∧ ‖y.2‖ = 2 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hornTube, roundTube, Complex.norm_exp_ofReal_mul_I]
  · rintro ⟨h1, h2⟩
    refine ⟨Complex.arg y.2, Prod.ext (by simp [hornTube, roundTube, h1]) ?_⟩
    have h3 := Complex.norm_mul_exp_arg_mul_I y.2
    rw [h2] at h3
    simpa [hornTube, roundTube] using h3

/-- The exchange of the angles fixes the core. -/
theorem hornTurn_hornTube_zero (a b c d : ℤ) (s : ℝ) :
    hornTurn a b c d (hornTube (s, 0)) = hornTube (s, 0) :=
  hornTurn_of_not fun h => by
    have h1 := exists_hornTube_zero_eq_iff.1 ⟨s, rfl⟩
    exact (mem_punctured_iff.2 h).1.elim (fun h => h h1.1) fun h => h h1.2

/-- The gluing rule: the exchange of the angles carries the point `(-φ, r e^{it})` of the horn
torus to the point `(t, r e^{iφ})`. -/
theorem hornTurn_hornTube (t φ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    hornTurn 0 1 (-1) 0 (hornTube (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
      hornTube (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
  have hpos : 0 < 2 * r := by linarith [hr.1]
  have key : ∀ s ψ : ℝ, hornTube (s, (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
      roundTube (expCoord (s, (Real.log (2 * r) : ℂ) + (ψ : ℂ) * Complex.I)) := by
    intro s ψ
    have h1 : (2 : ℂ) * ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
        Complex.exp ((Real.log (2 * r) : ℂ) + (ψ : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos]
      push_cast
      ring
    rw [hornTube, expCoord, h1]
  have hn : ‖(expCoord (-φ, (Real.log (2 * r) : ℂ) + (t : ℂ) * Complex.I)).2‖ < 2 := by
    simp only [expCoord, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [Real.exp_log hpos]
    linarith [hr.2]
  rw [key, key, hornTurn_apply _ _ _ _ hn]
  congr 2
  rw [Manifold3.angleChange_apply]
  simp

end Clasper
