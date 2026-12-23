/-
The angle-doubling map of the 3-sphere about a great circle.
-/
import Canon.Lemmas.BranchedCover.EvenlyCovered
import Canon.Lemmas.BranchedCover.Models
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Doubling the angle about a great circle

The 3-sphere is the unit sphere of `ℝ⁴`, with the complex coordinates `z = x 0 + i x 1` and
`w = x 2 + i x 3`; the great circle `Sphere3.greatCircle` is `w = 0`.  The map

`Sphere3.polarCover : (z, w) ↦ (z, w² / |w|)`

doubles the angle around that circle.  Its fibres are the orbits of the half turn
`(z, w) ↦ (z, -w)`, and it is a covering off the circle.

## Main results

* `Sphere3.isConnected_compl_greatCircle`, `Sphere3.dense_compl_greatCircle`,
  `Sphere3.hasBasis_nhds_of_mem_greatCircle`: the complement of the great circle is connected and
  dense, and small balls about the points of the circle stay connected when the circle is removed.
* `Sphere3.polarCover_eq_iff`, `Sphere3.isCoveringMapOn_polarCover`: the angle-doubling map.
* `Sphere3.isConnected_univ_sphere`, `Sphere3.locallyConnectedSpace_sphere`: the 3-sphere is
  connected and locally connected.
-/

open Set Topology Metric

namespace BranchedCover

/-- The angle-doubling map of the plane is continuous. -/
theorem continuous_polarDouble : Continuous polarDouble := by
  have h : polarDouble = fun z => sqrtScale z ^ 2 := funext polarDouble_eq_sq
  rw [h]
  exact sqrtScale.continuous.pow 2

/-- The angle-doubling map takes the same value exactly at `z` and `-z`. -/
theorem polarDouble_eq_iff (z w : ℂ) : polarDouble z = polarDouble w ↔ w = z ∨ w = -z := by
  have hneg : ∀ u : ℂ, sqrtScale (-u) = -sqrtScale u := fun u => by
    rw [sqrtScale_apply, sqrtScale_apply, norm_neg, smul_neg]
  rw [polarDouble_eq_sq, polarDouble_eq_sq, sq_eq_sq_iff, ← hneg, sqrtScale.injective.eq_iff,
    sqrtScale.injective.eq_iff]

end BranchedCover

namespace Sphere3

open BranchedCover

/-- The squares of the four coordinates of a point of the 3-sphere add up to one. -/
theorem sum_sq_eq_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
  rw [← norm_sq_eq, mem_sphere_zero_iff_norm.1 x.2, one_pow]

/-- A vector of `ℝ⁴` whose squared coordinates add up to one lies on the 3-sphere. -/
theorem mem_sphere_of_sum_sq {v : EuclideanSpace ℝ (Fin 4)}
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1) :
    v ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    norm_sq_eq, h]

/-- Two points of the 3-sphere with the same four coordinates are equal. -/
theorem ext_coord {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h0 : x.1 0 = y.1 0)
    (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) (h3 : x.1 3 = y.1 3) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The rotation of the 3-sphere by a half turn about the great circle `x 2 = x 3 = 0`. -/
def halfTurn (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[x.1 0, x.1 1, -x.1 2, -x.1 3], mem_sphere_of_sum_sq (by
    have h := sum_sq_eq_one x
    simp only [Matrix.cons_val]
    nlinarith)⟩

/-- The map `(z, w) ↦ (z, w² / |w|)` of the 3-sphere, in the complex coordinates `z = x 0 + i x 1`
and `w = x 2 + i x 3`: it doubles the angle around the great circle `w = 0`. -/
noncomputable def polarCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[x.1 0, x.1 1, (polarDouble ⟨x.1 2, x.1 3⟩).re, (polarDouble ⟨x.1 2, x.1 3⟩).im],
    mem_sphere_of_sum_sq (by
      have h := sum_sq_eq_one x
      have h1 := Complex.sq_norm (polarDouble ⟨x.1 2, x.1 3⟩)
      rw [norm_polarDouble, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h1
      simp only [Matrix.cons_val]
      nlinarith)⟩

/-- The last two coordinates of the image, read as a complex number. -/
theorem polarCover_coord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (⟨(polarCover x).1 2, (polarCover x).1 3⟩ : ℂ) = polarDouble ⟨x.1 2, x.1 3⟩ := rfl

/-- The half turn is continuous. -/
theorem continuous_halfTurn : Continuous halfTurn := by
  refine Continuous.subtype_mk ?_ _
  have h0 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 0 := by fun_prop
  have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 1 := by fun_prop
  have h2 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => -x.1 2 := by fun_prop
  have h3 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => -x.1 3 := by fun_prop
  fun_prop

/-- The map `polarCover` is continuous. -/
theorem continuous_polarCover : Continuous polarCover := by
  refine Continuous.subtype_mk ?_ _
  have h0 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 0 := by fun_prop
  have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 1 := by fun_prop
  have hw : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      polarDouble ⟨x.1 2, x.1 3⟩ :=
    continuous_polarDouble.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2)
        (g := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 3) (by fun_prop)
        (by fun_prop)))
  have h2 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (polarDouble ⟨x.1 2, x.1 3⟩).re := Complex.continuous_re.comp hw
  have h3 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (polarDouble ⟨x.1 2, x.1 3⟩).im := Complex.continuous_im.comp hw
  fun_prop

/-- The half turn is an involution. -/
theorem halfTurn_halfTurn (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    halfTurn (halfTurn x) = x :=
  ext_coord rfl rfl (neg_neg _) (neg_neg _)

/-- The half turn fixes exactly the points of the great circle. -/
theorem halfTurn_eq_self_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    halfTurn x = x ↔ x ∈ greatCircle := by
  constructor
  · intro h
    have h2 : (halfTurn x).1 2 = x.1 2 := by rw [h]
    have h3 : (halfTurn x).1 3 = x.1 3 := by rw [h]
    have h2' : -x.1 2 = x.1 2 := h2
    have h3' : -x.1 3 = x.1 3 := h3
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, h3⟩
    exact ext_coord rfl rfl (by show -x.1 2 = x.1 2; rw [h2, neg_zero])
      (by show -x.1 3 = x.1 3; rw [h3, neg_zero])

/-- The fibres of `polarCover` are the orbits of the half turn. -/
theorem polarCover_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    polarCover x = polarCover y ↔ y = x ∨ y = halfTurn x := by
  constructor
  · intro h
    have h0 : (polarCover x).1 0 = (polarCover y).1 0 := by rw [h]
    have h1 : (polarCover x).1 1 = (polarCover y).1 1 := by rw [h]
    have hw : polarDouble ⟨x.1 2, x.1 3⟩ = polarDouble ⟨y.1 2, y.1 3⟩ := by
      rw [← polarCover_coord, ← polarCover_coord, h]
    rcases (polarDouble_eq_iff _ _).1 hw with hw | hw
    · have h2 := congrArg Complex.re hw
      have h3 := congrArg Complex.im hw
      exact Or.inl (ext_coord h0.symm h1.symm h2 h3)
    · have h2 := congrArg Complex.re hw
      have h3 := congrArg Complex.im hw
      refine Or.inr (ext_coord h0.symm h1.symm ?_ ?_)
      · show y.1 2 = -x.1 2
        simpa using h2
      · show y.1 3 = -x.1 3
        simpa using h3
  · rintro (rfl | rfl)
    · rfl
    · refine ext_coord rfl rfl ?_ ?_
      · show (polarDouble ⟨x.1 2, x.1 3⟩).re = (polarDouble ⟨-x.1 2, -x.1 3⟩).re
        have : (⟨-x.1 2, -x.1 3⟩ : ℂ) = -⟨x.1 2, x.1 3⟩ := by apply Complex.ext <;> simp
        rw [this, polarDouble_neg]
      · show (polarDouble ⟨x.1 2, x.1 3⟩).im = (polarDouble ⟨-x.1 2, -x.1 3⟩).im
        have : (⟨-x.1 2, -x.1 3⟩ : ℂ) = -⟨x.1 2, x.1 3⟩ := by apply Complex.ext <;> simp
        rw [this, polarDouble_neg]

/-- A point lies on the great circle exactly when its image under `polarCover` does. -/
theorem polarCover_mem_greatCircle_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    polarCover x ∈ greatCircle ↔ x ∈ greatCircle := by
  have key : polarCover x ∈ greatCircle ↔ polarDouble ⟨x.1 2, x.1 3⟩ = 0 := by
    rw [← polarCover_coord]
    constructor
    · rintro ⟨h2, h3⟩
      exact Complex.ext h2 h3
    · intro h
      exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  rw [key, polarDouble_eq_zero_iff]
  constructor
  · intro h
    exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  · rintro ⟨h2, h3⟩
    exact Complex.ext h2 h3

/-- The preimage of the great circle under `polarCover` is the great circle. -/
theorem preimage_polarCover_greatCircle : polarCover ⁻¹' greatCircle = greatCircle :=
  Set.ext polarCover_mem_greatCircle_iff

/-- The preimage of the complement of the great circle under `polarCover` is that
complement. -/
theorem preimage_polarCover_compl_greatCircle : polarCover ⁻¹' greatCircleᶜ = greatCircleᶜ := by
  rw [preimage_compl, preimage_polarCover_greatCircle]

/-- The map `polarCover` is onto. -/
theorem polarCover_surjective : Function.Surjective polarCover := by
  intro y
  obtain ⟨w, hw⟩ := polarDouble_surjective ⟨y.1 2, y.1 3⟩
  have hn : w.re ^ 2 + w.im ^ 2 = y.1 2 ^ 2 + y.1 3 ^ 2 := by
    have h1 := norm_polarDouble w
    rw [hw] at h1
    have h2 := congrArg (fun t : ℝ => t ^ 2) h1
    simp only [Complex.sq_norm, Complex.normSq_apply] at h2
    nlinarith
  refine ⟨⟨!₂[y.1 0, y.1 1, w.re, w.im], mem_sphere_of_sum_sq ?_⟩, ?_⟩
  · have h := sum_sq_eq_one y
    simp only [Matrix.cons_val]
    nlinarith
  · refine ext_coord rfl rfl ?_ ?_
    · show (polarDouble ⟨w.re, w.im⟩).re = y.1 2
      rw [Complex.eta, hw]
    · show (polarDouble ⟨w.re, w.im⟩).im = y.1 3
      rw [Complex.eta, hw]

/-- The complement of the great circle is connected. -/
theorem isConnected_compl_greatCircle : IsConnected (greatCircleᶜ) :=
  (isPathConnected_iff_pathConnectedSpace.2 inferInstance).isConnected

/-- The part of the open unit disc of the plane on one side of a line is convex. -/
theorem convex_disc_inter_halfPlane (a b c : ℝ) :
    Convex ℝ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 ∧ c < a * q.1 + b * q.2} := by
  rintro ⟨u, v⟩ ⟨h1, h2⟩ ⟨u', v'⟩ ⟨h1', h2'⟩ s t hs ht hst
  have h1 : u ^ 2 + v ^ 2 < 1 := h1
  have h2 : c < a * u + b * v := h2
  have h1' : u' ^ 2 + v' ^ 2 < 1 := h1'
  have h2' : c < a * u' + b * v' := h2'
  have hs1 : s = 1 - t := by linarith
  subst hs1
  have key : ∀ A B : ℝ, A < 1 → B < 1 → (1 - t) * A + t * B < 1 := by
    intro A B hA hB
    rcases ht.eq_or_lt with rfl | ht'
    · simpa using hA
    · have k1 := mul_lt_mul_of_pos_left hB ht'
      have k2 := mul_le_mul_of_nonneg_left hA.le hs
      linarith
  constructor
  · show ((1 - t) * u + t * u') ^ 2 + ((1 - t) * v + t * v') ^ 2 < 1
    have e : ((1 - t) * u + t * u') ^ 2 + ((1 - t) * v + t * v') ^ 2 =
        (1 - t) * (u ^ 2 + v ^ 2) + t * (u' ^ 2 + v' ^ 2) -
          t * (1 - t) * ((u - u') ^ 2 + (v - v') ^ 2) := by ring
    have k : 0 ≤ t * (1 - t) * ((u - u') ^ 2 + (v - v') ^ 2) :=
      mul_nonneg (mul_nonneg ht hs) (by positivity)
    have k' := key _ _ h1 h1'
    linarith
  · show c < a * ((1 - t) * u + t * u') + b * ((1 - t) * v + t * v')
    have e : a * ((1 - t) * u + t * u') + b * ((1 - t) * v + t * v') =
        c + 1 - ((1 - t) * (1 - (a * u + b * v - c)) + t * (1 - (a * u' + b * v' - c))) := by
      ring
    have k' := key (1 - (a * u + b * v - c)) (1 - (a * u' + b * v' - c)) (by linarith)
      (by linarith)
    linarith

/-- The point of `ℝ⁴` with first two coordinates `q` and with the last two coordinates at the
angle `θ`, on the unit sphere when `q` lies in the unit disc. -/
noncomputable def discAnglePt (p : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p.1.1, p.1.2, Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2) * Real.cos p.2,
    Real.sqrt (1 - p.1.1 ^ 2 - p.1.2 ^ 2) * Real.sin p.2]

/-- The map `discAnglePt` is continuous. -/
theorem continuous_discAnglePt : Continuous discAnglePt := by
  unfold discAnglePt
  fun_prop

/-- The squared distance of two points of the 3-sphere, the second on the great circle. -/
theorem dist_sq_of_mem_greatCircle (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ greatCircle) :
    dist y x ^ 2 = 2 - 2 * (x.1 0 * y.1 0 + x.1 1 * y.1 1) := by
  have h1 := sum_sq_eq_one x
  have h2 := sum_sq_eq_one y
  rw [Subtype.dist_eq, dist_eq_norm, norm_sq_eq]
  simp only [PiLp.sub_apply]
  rw [hx.1, hx.2] at h1 ⊢
  nlinarith

/-- A ball of the 3-sphere about a point of the great circle, with the great circle removed, is
connected. -/
theorem isConnected_ball_diff_greatCircle {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ greatCircle) {ε : ℝ} (hε : 0 < ε) : IsConnected (ball x ε ∩ greatCircleᶜ) := by
  have hx1 := sum_sq_eq_one x
  rw [hx.1, hx.2] at hx1
  have hab : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by linarith
  set C : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 ∧ 1 - ε ^ 2 / 2 < x.1 0 * q.1 + x.1 1 * q.2} with hC
  have hCne : C.Nonempty := by
    obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < ε ^ 2 / 2 :=
      ⟨min (1 / 2) (ε ^ 2 / 4), by positivity, (min_le_left _ _).trans_lt (by norm_num),
        (min_le_right _ _).trans_lt (by linarith [sq_pos_of_pos hε])⟩
    refine ⟨((1 - δ) * x.1 0, (1 - δ) * x.1 1), ?_, ?_⟩
    · show ((1 - δ) * x.1 0) ^ 2 + ((1 - δ) * x.1 1) ^ 2 < 1
      have e : ((1 - δ) * x.1 0) ^ 2 + ((1 - δ) * x.1 1) ^ 2 =
          (1 - δ) ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) := by ring
      rw [e, hab, mul_one]
      nlinarith [mul_pos hδ0 (by linarith : (0 : ℝ) < 2 - δ)]
    · show 1 - ε ^ 2 / 2 < x.1 0 * ((1 - δ) * x.1 0) + x.1 1 * ((1 - δ) * x.1 1)
      have e : x.1 0 * ((1 - δ) * x.1 0) + x.1 1 * ((1 - δ) * x.1 1) =
          (1 - δ) * (x.1 0 ^ 2 + x.1 1 ^ 2) := by ring
      rw [e, hab, mul_one]
      linarith
  have hconn : IsConnected (discAnglePt '' (C ×ˢ (univ : Set ℝ))) :=
    (((convex_disc_inter_halfPlane _ _ _).isConnected hCne).prod isConnected_univ).image _
      continuous_discAnglePt.continuousOn
  have himg : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ''
      (ball x ε ∩ greatCircleᶜ) = discAnglePt '' (C ×ˢ (univ : Set ℝ)) := by
    ext v
    constructor
    · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
      have hy1 := sum_sq_eq_one y
      have hpos := sq_add_sq_pos_of_notMem hyK
      have hd : dist y x ^ 2 < ε ^ 2 := by
        rw [mem_ball] at hy
        exact pow_lt_pow_left₀ hy dist_nonneg two_ne_zero
      rw [dist_sq_of_mem_greatCircle y hx] at hd
      have hr : Real.sqrt (1 - y.1 0 ^ 2 - y.1 1 ^ 2) = ‖(⟨y.1 2, y.1 3⟩ : ℂ)‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        congr 1
        linarith
      refine ⟨((y.1 0, y.1 1), Complex.arg ⟨y.1 2, y.1 3⟩), ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
      · show y.1 0 ^ 2 + y.1 1 ^ 2 < 1
        linarith
      · show 1 - ε ^ 2 / 2 < x.1 0 * y.1 0 + x.1 1 * y.1 1
        linarith
      · ext i
        fin_cases i
        · rfl
        · rfl
        · show Real.sqrt (1 - y.1 0 ^ 2 - y.1 1 ^ 2) * Real.cos (Complex.arg ⟨y.1 2, y.1 3⟩) = y.1 2
          rw [hr, Complex.norm_mul_cos_arg]
        · show Real.sqrt (1 - y.1 0 ^ 2 - y.1 1 ^ 2) * Real.sin (Complex.arg ⟨y.1 2, y.1 3⟩) = y.1 3
          rw [hr, Complex.norm_mul_sin_arg]
    · rintro ⟨⟨⟨u, w⟩, θ⟩, ⟨⟨hq1, hq2⟩, -⟩, rfl⟩
      have hq1' : u ^ 2 + w ^ 2 < 1 := hq1
      have hq2' : 1 - ε ^ 2 / 2 < x.1 0 * u + x.1 1 * w := hq2
      have hrpos : 0 < Real.sqrt (1 - u ^ 2 - w ^ 2) := Real.sqrt_pos.2 (by linarith)
      have hrsq : Real.sqrt (1 - u ^ 2 - w ^ 2) ^ 2 = 1 - u ^ 2 - w ^ 2 :=
        Real.sq_sqrt (by linarith)
      have hcs := Real.cos_sq_add_sin_sq θ
      have hmem : discAnglePt ((u, w), θ) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
        apply mem_sphere_of_sum_sq
        simp only [discAnglePt, Matrix.cons_val]
        nlinarith
      refine ⟨⟨_, hmem⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_ball]
        have hd := dist_sq_of_mem_greatCircle ⟨_, hmem⟩ hx
        have hd' : dist (⟨_, hmem⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x ^ 2 < ε ^ 2 := by
          rw [hd]
          show 2 - 2 * (x.1 0 * u + x.1 1 * w) < ε ^ 2
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 hε.le hd'
      · rintro ⟨h2, h3⟩
        have h2' : Real.sqrt (1 - u ^ 2 - w ^ 2) * Real.cos θ = 0 := h2
        have h3' : Real.sqrt (1 - u ^ 2 - w ^ 2) * Real.sin θ = 0 := h3
        have hc : Real.cos θ = 0 := by
          rcases mul_eq_zero.1 h2' with h | h
          · exact absurd h hrpos.ne'
          · exact h
        have hs : Real.sin θ = 0 := by
          rcases mul_eq_zero.1 h3' with h | h
          · exact absurd h hrpos.ne'
          · exact h
        rw [hc, hs] at hcs
        norm_num at hcs
  rw [← himg] at hconn
  exact ⟨hconn.nonempty.of_image,
    (Topology.IsInducing.subtypeVal.isPreconnected_image).1 hconn.isPreconnected⟩

/-- A point of the great circle has a basis of open neighbourhoods whose parts off the great
circle are connected. -/
theorem hasBasis_nhds_of_mem_greatCircle {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ greatCircle) :
    (𝓝 x).HasBasis (fun V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      IsOpen V ∧ x ∈ V ∧ IsConnected (V ∩ greatCircleᶜ)) id := by
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
    exact ⟨ball x ε, ⟨isOpen_ball, mem_ball_self hε, isConnected_ball_diff_greatCircle hx hε⟩,
      hball⟩
  · rintro ⟨V, ⟨hVo, hxV, -⟩, hVt⟩
    exact Filter.mem_of_superset (hVo.mem_nhds hxV) hVt

/-- The complement of the great circle is dense in the 3-sphere. -/
theorem dense_compl_greatCircle : Dense (greatCircleᶜ) := by
  intro x
  by_cases hx : x ∈ greatCircle
  · rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨V, ⟨-, -, hV⟩, hVt⟩ := (hasBasis_nhds_of_mem_greatCircle hx).mem_iff.1 ht
    obtain ⟨y, hyV, hyK⟩ := hV.nonempty
    exact ⟨y, hVt hyV, hyK⟩
  · exact subset_closure hx

/-- Every point off the great circle is evenly covered by `polarCover`. -/
theorem isCoveringMapOn_polarCover : IsCoveringMapOn polarCover greatCircleᶜ := by
  intro y hy
  obtain ⟨x, rfl⟩ := polarCover_surjective y
  have hx : halfTurn x ≠ x := fun h =>
    hy ((polarCover_mem_greatCircle_iff x).2 ((halfTurn_eq_self_iff x).1 h))
  have hq : IsQuotientMap polarCover :=
    continuous_polarCover.isClosedMap.isQuotientMap continuous_polarCover polarCover_surjective
  exact (isEvenlyCovered_fin_two_of_involution hq continuous_halfTurn halfTurn_halfTurn
    polarCover_eq_iff hx).to_isEvenlyCovered_preimage

/-- The 3-sphere is locally connected. -/
theorem locallyConnectedSpace_sphere :
    LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _

/-- The fibres of `polarCover` are finite. -/
theorem finite_preimage_polarCover (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (polarCover ⁻¹' {y}).Finite := by
  obtain ⟨x, rfl⟩ := polarCover_surjective y
  exact (toFinite ({x, halfTurn x} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).subset
    fun z hz => (polarCover_eq_iff x z).1 (Eq.symm hz)

/-- The 3-sphere is connected. -/
theorem isConnected_univ_sphere :
    IsConnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have h : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_sphere (by
      have h1 := Module.lt_rank_of_lt_finrank (R := ℝ) (M := EuclideanSpace ℝ (Fin 4)) (n := 1)
        (by rw [finrank_euclideanSpace_fin]; norm_num)
      exact_mod_cast h1) 0 zero_le_one
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 h
  exact isConnected_univ

end Sphere3
