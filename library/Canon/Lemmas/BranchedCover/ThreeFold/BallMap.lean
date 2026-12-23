/-
The ball covered by a thin symmetric tube.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.CubicModel
import Canon.Lemmas.BranchedCover.ThreeFold.Swap
import Canon.Lemmas.BranchedCover.ThreeFold.TubeRadius
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The balls under the tubes

A tube of good radius, turned and squeezed to all of `ℝ × ℂ`, goes by the standard covering to an
open ball in the sphere, and there it is `tubeFold`: this gives an open embedding `ballMap` of
`ℝ × ℂ`, disjoint for different components, in which the branch circles are the lines `(a, ± 1)`.

## Main definitions

* `BranchedCover.squeezeShear`: the turn and the squeeze of a tube.
* `BranchedCover.LiftedLink.Tubes.ballMap`, `BranchedCover.LiftedLink.Tubes.newBranch`.

## Main results

* `BranchedCover.LiftedLink.Tubes.ballMap_tubeFold`,
  `BranchedCover.LiftedLink.Tubes.IsGoodRadius.isOpenEmbedding_ballMap`,
  `BranchedCover.LiftedLink.Tubes.IsGoodRadius.ballMap_eq_imp`,
  `BranchedCover.LiftedLink.Tubes.IsGoodRadius.ballMap_mem_cubicBranch_iff`.
-/

open Metric Set Function Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BranchedCover

/-- A simple three-fold model is an open map. -/
theorem IsThreeFoldModel.isOpenMap {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [T1Space X] {p : M → X} {K : Set X} (h : IsThreeFoldModel p K) : IsOpenMap p := by
  refine IsOpenMap.of_nhds_le fun x => ?_
  by_cases hx : p x ∈ K
  · obtain ⟨m, hm, e, f, hmaps, -, hxe, -, -, -, hef, -⟩ :
        ∃ m, HasBranchingIndex ℝ p K x m :=
      (h.hasBranchingIndex hx).elim (fun h => ⟨2, h⟩) fun h => ⟨1, h⟩
    set g : ℂ × ℝ → ℂ × ℝ := fun q => (q.1 ^ m, q.2)
    have hg : IsOpenMap g := by
      refine (show IsOpenMap fun z : ℂ => z ^ m from ?_).prodMap IsOpenMap.id
      have hd : Differentiable ℂ fun z : ℂ => z ^ m := by fun_prop
      rcases (hd.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpen
        isPreconnected_univ with ⟨w, hw⟩ | hopen
      · exact absurd ((hw 0 trivial).trans (hw 1 trivial).symm) (by simp [hm.ne'])
      · exact fun U hU => hopen U (subset_univ U) hU
    intro S hS
    rw [Filter.mem_map] at hS
    obtain ⟨U, hUS, hU, hxU⟩ :=
      _root_.mem_nhds_iff.1 (Filter.inter_mem hS (e.open_source.mem_nhds hxe))
    have h1 : IsOpen (g '' (e '' U)) :=
      hg _ (e.isOpen_image_of_subset_source hU fun y hy => (hUS hy).2)
    have h2 : g '' (e '' U) = f '' (p '' U) := by
      rw [image_image, image_image]
      exact image_congr fun y hy => (hef y (hUS hy).2).symm
    have h3 : p '' U ⊆ f.source := image_subset_iff.2 fun y hy => hmaps (hUS hy).2
    rw [h2, f.isOpen_image_iff_of_subset_source h3] at h1
    exact Filter.mem_of_superset (h1.mem_nhds (mem_image_of_mem p hxU))
      (image_subset_iff.2 fun y hy => (hUS hy).1)
  · rw [(h.isCoveringMapOn.isLocalHomeomorphOn).map_nhds_eq hx]

/-- The standard covering is open. -/
theorem isOpenMap_cubicCover : IsOpenMap cubicCover :=
  isThreeFoldModel_cubicCover.isOpenMap

/-- The turn and the squeeze of `ℝ × ℂ` onto the tube of radius `ρ`. -/
def squeezeShear (ρ : ℝ) (m : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, ((ρ / Real.sqrt (1 + ‖p.2‖ ^ 2) : ℝ) : ℂ) * p.2 *
    Complex.exp ((2 * Real.pi * m * p.1 : ℝ) * Complex.I))

/-- The squeezed tube is thinner than `ρ`. -/
theorem norm_squeezeShear_lt {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) (p : ℝ × ℂ) :
    ‖(squeezeShear ρ m p).2‖ < ρ := by
  rw [squeezeShear, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  gcongr
  rw [← Real.sqrt_sq (norm_nonneg p.2)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [Real.sq_sqrt (sq_nonneg _)]; linarith)

/-- The squeeze and the turn as an open embedding. -/
theorem isOpenEmbedding_squeezeShear {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) :
    IsOpenEmbedding (squeezeShear ρ m) := by
  set e : ℝ → ℂ := fun t => Complex.exp ((2 * Real.pi * m * t : ℝ) * Complex.I)
  set S : ℝ × ℂ ≃ₜ ℝ × ℂ :=
    { toFun := fun p => (p.1, (ρ : ℂ) * p.2 * e p.1)
      invFun := fun p => (p.1, p.2 / ((ρ : ℂ) * e p.1))
      left_inv := fun p => Prod.ext rfl (by
        have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        have : e p.1 ≠ 0 := Complex.exp_ne_zero _
        field_simp)
      right_inv := fun p => Prod.ext rfl (by
        have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        have : e p.1 ≠ 0 := Complex.exp_ne_zero _
        field_simp)
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.prodMk (continuous_snd.div (by fun_prop) fun p =>
        mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)) }
  have h := S.isOpenEmbedding.comp
    (((OpenPartialHomeomorph.refl ℝ).prod
      (OpenPartialHomeomorph.univUnitBall (E := ℂ))).isOpenEmbedding
        (by simp [OpenPartialHomeomorph.univUnitBall]))
  convert h using 1
  funext p
  refine Prod.ext rfl ?_
  show _ = (ρ : ℂ) * ((Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹ • p.2) * e p.1
  simp only [squeezeShear, e, Complex.real_smul, div_eq_mul_inv]
  push_cast
  ring

/-- Whole turns commute with the squeeze and the turn. -/
theorem squeezeShear_add_intCast (ρ : ℝ) (m : ℤ) (t : ℝ) (k : ℤ) (z : ℂ) :
    squeezeShear ρ m (t + k, z) = (t + k, (squeezeShear ρ m (t, z)).2) := by
  refine Prod.ext rfl ?_
  simp only [squeezeShear]
  rw [show ((2 * Real.pi * m * (t + k) : ℝ) : ℂ) * Complex.I =
    (2 * Real.pi * m * t : ℝ) * Complex.I + (m * k : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The flip commutes with the squeeze and the turn. -/
theorem squeezeShear_tubeFlip (ρ : ℝ) (m : ℤ) (p : ℝ × ℂ) :
    squeezeShear ρ m (tubeFlip p) = tubeFlip (squeezeShear ρ m p) := by
  refine Prod.ext rfl ?_
  simp only [squeezeShear, tubeFlip, map_mul, Complex.conj_ofReal, Complex.norm_conj,
    ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- An orbit consists of the shifts of the point and of its flip. -/
theorem sameFold_iff_eq_shift {p q : ℝ × ℂ} : SameFold p q ↔
    ∃ k : ℤ, q = (p.1 + k, p.2) ∨ q = ((tubeFlip p).1 + k, (tubeFlip p).2) := by
  simp only [SameFold, tubeFlip, Prod.ext_iff]
  grind

/-- The squeeze and the turn respect the orbits. -/
theorem SameFold.squeezeShear {p q : ℝ × ℂ} (h : SameFold p q) (ρ : ℝ) (m : ℤ) :
    SameFold (BranchedCover.squeezeShear ρ m p) (BranchedCover.squeezeShear ρ m q) := by
  rw [sameFold_iff_eq_shift] at h ⊢
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨k, .inl (squeezeShear_add_intCast ρ m p.1 k p.2)⟩
  · exact ⟨k, .inr (by rw [← squeezeShear_tubeFlip]; exact squeezeShear_add_intCast ρ m _ k _)⟩

/-- A map whose differential is bijective is open there. -/
theorem nhds_le_map_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {x : E} (hf : ContDiffAt ℝ 1 f x) (hb : Bijective (fderiv ℝ f x)) :
    𝓝 (f x) ≤ Filter.map f (𝓝 x) := by
  set e : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hb).toContinuousLinearEquiv
  have h : HasStrictFDerivAt f (e : E →L[ℝ] F) x := (hf.hasStrictFDerivAt one_ne_zero).congr_fderiv
    (ContinuousLinearMap.ext fun v => rfl)
  rw [h.map_nhds_eq_of_equiv]

namespace LiftedLink

variable {L : LiftedLink} (T : L.Tubes) (ρ : ℝ) (n : Fin L.numComponents → ℤ)
  (i : Fin L.numComponents)

/-- The turned tube in squeezed coordinates. -/
theorem Tubes.sphereTube_eq (p : ℝ × ℂ) :
    T.sphereTube ρ n i p = cosPoint (T.map i (squeezeShear ρ (n i) p)) :=
  rfl

/-- The turned tube is continuous. -/
theorem Tubes.continuous_sphereTube : Continuous (T.sphereTube ρ n i) := by
  refine continuous_cosPoint.comp ((T.contDiff_map i).continuous.comp
    (continuous_fst.prodMk (Continuous.mul (Continuous.mul (Complex.continuous_ofReal.comp
      (continuous_const.div (by fun_prop) fun p => by positivity)) continuous_snd) (by fun_prop))))

/-- The turned tube has period `1`. -/
theorem Tubes.sphereTube_add_intCast (t : ℝ) (k : ℤ) (z : ℂ) :
    T.sphereTube ρ n i (t + k, z) = T.sphereTube ρ n i (t, z) := by
  rw [Tubes.sphereTube_eq, Tubes.sphereTube_eq, squeezeShear_add_intCast, T.map_add_intCast]
  rfl

/-- Points in one orbit have one image downstairs. -/
theorem Tubes.cubicCover_sphereTube_eq {p q : ℝ × ℂ} (h : SameFold p q) :
    cubicCover (T.sphereTube ρ n i p) = cubicCover (T.sphereTube ρ n i q) := by
  obtain ⟨h1, h2⟩ := T.cos_three_map_eq i (h.squeezeShear ρ (n i))
  rw [Tubes.sphereTube_eq, Tubes.sphereTube_eq, cubicCover_cosPoint, cubicCover_cosPoint]
  simp only [cosPoint, h1, h2]

/-- The ball under the tube, in the coordinates of the folded tube. -/
def Tubes.ballMap (w : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  cubicCover (T.sphereTube ρ n i (surjInv tubeFold_surjective w))

/-- The branch set after the exchange in the balls. -/
def Tubes.newBranch : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (cubicBranch \ ⋃ i, range (T.ballMap ρ n i)) ∪
    ⋃ i, T.ballMap ρ n i '' (crossHomeomorph '' {w | w.2 = 1 ∨ w.2 = -1})

/-- On the tube the ball map is the covering. -/
theorem Tubes.ballMap_tubeFold (p : ℝ × ℂ) :
    T.ballMap ρ n i (tubeFold p) = cubicCover (T.sphereTube ρ n i p) :=
  T.cubicCover_sphereTube_eq ρ n i (tubeFold_eq_iff.1 (surjInv_eq tubeFold_surjective _))

/-- The ball map is continuous. -/
theorem Tubes.continuous_ballMap : Continuous (T.ballMap ρ n i) := by
  rw [isQuotientMap_tubeFold.continuous_iff]
  exact (continuous_cubicCover.comp (T.continuous_sphereTube ρ n i)).congr fun p =>
    (T.ballMap_tubeFold ρ n i p).symm

variable {T ρ n i}

/-- The turned tube lies in the box. -/
theorem Tubes.IsGoodRadius.map_mem_coordBox (hg : T.IsGoodRadius ρ) (p : ℝ × ℂ) :
    T.map i (squeezeShear ρ (n i) p) ∈ coordBox :=
  hg.mem_box i _ (norm_squeezeShear_lt hg.pos _ p).le

/-- The turned tube is open. -/
theorem Tubes.IsGoodRadius.isOpenMap_sphereTube (hg : T.IsGoodRadius ρ) :
    IsOpenMap (T.sphereTube ρ n i) := by
  intro U hU
  have h1 : IsOpen (squeezeShear ρ (n i) '' U) :=
    (isOpenEmbedding_squeezeShear hg.pos _).isOpenMap U hU
  have h2 : IsOpen (T.map i '' (squeezeShear ρ (n i) '' U)) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, -, rfl⟩ := id hx
    exact nhds_le_map_of_bijective_fderiv ((T.contDiff_map i).contDiffAt.of_le (by simp))
      (hg.deriv_bijective i _ (norm_squeezeShear_lt hg.pos _ p).le)
      (Filter.image_mem_map (h1.mem_nhds hx))
  have h3 := isOpen_image_cosPoint h2 (by
    rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
    exact hg.map_mem_coordBox p)
  rwa [image_image, image_image] at h3

/-- Two points of tubes with one image downstairs are in one orbit of one tube. -/
theorem Tubes.IsGoodRadius.sameFold_of_cubicCover_eq (hg : T.IsGoodRadius ρ)
    {j : Fin L.numComponents} {p q : ℝ × ℂ}
    (h : cubicCover (T.sphereTube ρ n i p) = cubicCover (T.sphereTube ρ n j q)) :
    i = j ∧ SameFold p q := by
  obtain ⟨rfl, hs⟩ := hg.eq_imp i j _ _ (norm_squeezeShear_lt hg.pos _ p).le
    (norm_squeezeShear_lt hg.pos _ q).le h
  refine ⟨rfl, ?_⟩
  have hinj := (isOpenEmbedding_squeezeShear hg.pos (n i)).injective
  obtain ⟨k, hk | hk⟩ := sameFold_iff_eq_shift.1 hs
  · exact sameFold_iff_eq_shift.2 ⟨k, .inl (hinj (hk.trans
      (squeezeShear_add_intCast ρ (n i) p.1 k p.2).symm))⟩
  · exact sameFold_iff_eq_shift.2 ⟨k, .inr (hinj (hk.trans (by
      rw [← squeezeShear_tubeFlip]; exact (squeezeShear_add_intCast ρ (n i) _ k _).symm)))⟩

/-- Different balls are disjoint and each is injectively parametrised. -/
theorem Tubes.IsGoodRadius.ballMap_eq_imp (hg : T.IsGoodRadius ρ) {j : Fin L.numComponents}
    {v w : ℝ × ℂ} (h : T.ballMap ρ n i v = T.ballMap ρ n j w) : i = j ∧ v = w := by
  obtain ⟨p, rfl⟩ := tubeFold_surjective v
  obtain ⟨q, rfl⟩ := tubeFold_surjective w
  rw [ballMap_tubeFold, ballMap_tubeFold] at h
  obtain ⟨hij, hs⟩ := hg.sameFold_of_cubicCover_eq h
  exact ⟨hij, tubeFold_eq_iff.2 hs⟩

/-- The ball map is an open embedding. -/
theorem Tubes.IsGoodRadius.isOpenEmbedding_ballMap (hg : T.IsGoodRadius ρ) :
    IsOpenEmbedding (T.ballMap ρ n i) := by
  refine .of_continuous_injective_isOpenMap (T.continuous_ballMap ρ n i)
    (fun v w h => (hg.ballMap_eq_imp h).2) fun U hU => ?_
  have h : T.ballMap ρ n i '' U = cubicCover '' (T.sphereTube ρ n i '' (tubeFold ⁻¹' U)) := by
    conv_lhs => rw [← tubeFold_surjective.image_preimage U]
    rw [image_image, image_image]
    exact image_congr fun p _ => T.ballMap_tubeFold ρ n i p
  rw [h]
  exact isOpenMap_cubicCover _ (hg.isOpenMap_sphereTube _ (hU.preimage continuous_tubeFold))

/-- In a ball the branch circles are the two lines. -/
theorem Tubes.IsGoodRadius.ballMap_mem_cubicBranch_iff (hg : T.IsGoodRadius ρ) (w : ℝ × ℂ) :
    T.ballMap ρ n i w ∈ cubicBranch ↔ w.2 = 1 ∨ w.2 = -1 := by
  obtain ⟨p, rfl⟩ := tubeFold_surjective w
  rw [ballMap_tubeFold, Tubes.sphereTube_eq,
    hg.mem_branch_iff i _ (norm_squeezeShear_lt hg.pos _ p).le, tubeFold_snd_eq_one_iff,
    tubeFold_snd_eq_neg_one_iff]
  have him : ∀ k : ℤ, 2 * p.1 = k → ((squeezeShear ρ (n i) p).2.im = 0 ↔ p.2.im = 0) := by
    intro k hk
    have hc : (0 : ℝ) < ρ / Real.sqrt (1 + ‖p.2‖ ^ 2) := div_pos hg.pos (by positivity)
    have hs : Real.sin (2 * Real.pi * n i * p.1) = 0 := by
      rw [show 2 * Real.pi * n i * p.1 = ((n i * k : ℤ) : ℝ) * Real.pi by
        push_cast; linear_combination Real.pi * n i * hk]
      exact Real.sin_int_mul_pi _
    have hne : Real.cos (2 * Real.pi * n i * p.1) ≠ 0 := fun h0 => by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * n i * p.1)
      rw [hs, h0] at this
      norm_num at this
    have e : (squeezeShear ρ (n i) p).2.im =
        ρ / Real.sqrt (1 + ‖p.2‖ ^ 2) * Real.cos (2 * Real.pi * n i * p.1) * p.2.im := by
      simp only [squeezeShear, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, hs]
      ring
    rw [e, mul_eq_zero, mul_eq_zero]
    simp [hc.ne', hne]
  constructor
  · rintro ⟨h0, k, hk⟩
    have h0' := (him k hk).1 h0
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Int.even_or_odd k
    · exact .inl ⟨h0', j, by simp [squeezeShear] at hk; linarith⟩
    · exact .inr ⟨h0', j, by simp [squeezeShear] at hk; linarith⟩
  · rintro (⟨h0, j, hj⟩ | ⟨h0, j, hj⟩)
    · exact ⟨(him (2 * j) (by rw [hj]; push_cast; ring)).2 h0, 2 * j,
        by simp [squeezeShear, hj]⟩
    · exact ⟨(him (2 * j + 1) (by rw [hj]; push_cast; ring)).2 h0, 2 * j + 1,
        by simp [squeezeShear, hj]; ring⟩

end LiftedLink

end BranchedCover
