/-
Closed curves that wind around the vertical axis, and the loops of configurations they sweep.
-/
import Canon.Lemmas.Braid.AngularStrands
import Canon.Lemmas.Braid.ConfLoop.HolonomyPerm
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves winding around the axis

A system of closed curves in `ℝ³` *winds around the vertical axis* (`Braid.IsWinding`) if the
curves are continuous, simple and pairwise disjoint, and seen from above every one of them turns
counterclockwise around the axis: from every point of a curve the chords to the points that follow
shortly after turn counterclockwise.  No differentiability is asked, so that closed polygons with
edges that turn counterclockwise are included as well as smooth closed braids.

Such a system has an angle (`Braid.IsAngle`): a continuous, strictly increasing choice of the
polar angle along every curve, which grows by `2π d` in a period if the curve winds `d` times
around the axis.  The half-plane at the angle `θ` then meets the curve in `d` points, the
strands, and as the half-plane turns the strands of all the curves form a loop of configurations
(`Braid.strandRadius`, `Braid.strandHeight`), whose holonomy is a braid.

## Main definitions

* `Braid.IsWinding γ`: the closed curves `γ c` wind around the vertical axis.
* `Braid.IsAngle γ d Θ`: `Θ` is an angle of the curves `γ`, which wind `d c` times around the
  axis.
* `Braid.strandRadius γ d Θ`, `Braid.strandHeight γ d Θ`: the path of configurations of the
  strands, which are numbered by the pairs `(c, k)`, `k < d c`.
* `Braid.IsHolonomyOf γ g`: the braid `g` is the holonomy of the strands of `γ` over a full
  turn.

## Main results

* `Braid.exists_continuous_angle`: a continuous map to the punctured plane, on a simply connected
  space, has a continuous angle.
* `Braid.exists_chord_pos_of_hasDerivWithinAt_euclidean`: a curve turns counterclockwise where its
  velocity to the right does.
* `Braid.exists_isAngle_family`: a continuous family of winding systems has a continuous family
  of angles; `Braid.IsWinding.exists_isAngle` is the case of one system.
* `Braid.IsAngle.continuous_strandRadius`, `Braid.IsAngle.strandRadius_add_two_pi`,
  `Braid.IsAngle.strand_injective`: the strands form a continuous loop of configurations of
  distinct points, whose monodromy rotates the strands of every curve.
* `Braid.IsAngle.exists_perm_strand`: another angle of the same curves gives the same strands
  with other labels.
* `Braid.IsHolonomyOf.comp`: the holonomy does not depend on the parametrisation of the curves.
* `Braid.isConj_of_winding_family`, `Braid.IsHolonomyOf.isConj_of_family`: **the holonomies of
  the two ends of a continuous family of winding systems are conjugate braids.**
-/

open Real Set

namespace Braid

/-! ### Angles of continuous functions -/

/-- A continuous map to the plane that avoids the origin, defined on a simply connected and
locally path connected space, has a continuous angle. -/
theorem exists_continuous_angle {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {x y : A → ℝ} (hx : Continuous x) (hy : Continuous y)
    (h0 : ∀ a, x a ≠ 0 ∨ y a ≠ 0) :
    ∃ Θ : A → ℝ, Continuous Θ ∧ ∀ a, x a = √(x a ^ 2 + y a ^ 2) * cos (Θ a) ∧
      y a = √(x a ^ 2 + y a ^ 2) * sin (Θ a) := by
  have hne : ∀ a, (⟨x a, y a⟩ : ℂ) ≠ 0 := by
    intro a h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rcases h0 a with h3 | h3
    · exact h3 h1
    · exact h3 h2
  have hcont : Continuous fun a => (⟨x a, y a⟩ : ℂ) := by
    have : (fun a => (⟨x a, y a⟩ : ℂ)) = fun a => (x a : ℂ) + (y a : ℂ) * Complex.I := by
      funext a
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun a => (⟨x a, y a⟩ : ℂ), hcont⟩ (a₀ := a₀) (e₀ := Complex.log ⟨x a₀, y a₀⟩)
    (Complex.exp_log (hne a₀)) (fun a => hne a)
  refine ⟨fun a => (F a).im, Complex.continuous_im.comp F.continuous, fun a => ?_⟩
  have h1 : Complex.exp (F a) = ⟨x a, y a⟩ := congrFun hF a
  have h2 : √(x a ^ 2 + y a ^ 2) = Real.exp (F a).re := by
    have h3 : ‖(⟨x a, y a⟩ : ℂ)‖ = Real.exp (F a).re := by
      rw [← h1, Complex.norm_exp]
    rw [← h3, Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  rw [h2]
  constructor
  · have := congrArg Complex.re h1
    rw [Complex.exp_re] at this
    exact this.symm
  · have := congrArg Complex.im h1
    rw [Complex.exp_im] at this
    exact this.symm

/-- Two real numbers with the same cosine and the same sine differ by an integer multiple of
`2π`. -/
theorem exists_int_of_cos_eq_of_sin_eq {a b : ℝ} (hc : cos a = cos b) (hs : sin a = sin b) :
    ∃ k : ℤ, a - b = k * (2 * π) := by
  have h : (a : Real.Angle) = b := Real.Angle.cos_sin_inj (by simpa using hc) (by simpa using hs)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by rw [hk]; ring⟩

/-- If the sine of the increase of a continuous function from `a` is positive on `(a, b]`, the
function increases from `a` to `b`, by less than `π`. -/
theorem lt_of_forall_sin_sub_pos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : ∀ s ∈ Ioc a b, 0 < sin (f s - f a)) : f a < f b ∧ f b < f a + π := by
  have hg : ContinuousOn (fun s => f s - f a) (Icc a b) := (hf.sub continuous_const).continuousOn
  have hb : b ∈ Ioc a b := ⟨hab, le_rfl⟩
  have hpi := Real.pi_pos
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    have h1 : f b - f a ≠ 0 := by
      intro h2
      have := h b hb
      rw [h2, sin_zero] at this
      exact lt_irrefl _ this
    have h2 : f b - f a < 0 := lt_of_le_of_ne (by linarith) h1
    rcases le_or_gt (f b - f a) (-π) with h3 | h3
    · have hmem : -π ∈ Icc (f b - f a) (f a - f a) := ⟨h3, by simp [hpi.le]⟩
      obtain ⟨c, hc, hc2⟩ := intermediate_value_Icc' hab.le hg hmem
      have hca : c ≠ a := by
        rintro rfl
        simp only [sub_self] at hc2
        linarith
      have := h c ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), hc.2⟩
      simp only at hc2
      rw [hc2, sin_neg, sin_pi] at this
      simp at this
    · have := h b hb
      have h4 := Real.sin_neg_of_neg_of_neg_pi_lt h2 h3
      linarith
  · by_contra hcon
    rw [not_lt] at hcon
    have hmem : π ∈ Icc (f a - f a) (f b - f a) := ⟨by simp [hpi.le], by linarith⟩
    obtain ⟨c, hc, hc2⟩ := intermediate_value_Icc hab.le hg hmem
    have hca : c ≠ a := by
      rintro rfl
      simp only [sub_self] at hc2
      linarith
    have := h c ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), hc.2⟩
    simp only at hc2
    rw [hc2, sin_pi] at this
    exact lt_irrefl _ this

/-- A continuous function that increases to the right of every point, locally, is strictly
increasing. -/
theorem strictMono_of_forall_exists_lt {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t, ∃ ε > 0, ∀ s, t < s → s < t + ε → f t < f s) : StrictMono f := by
  intro a b hab
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hf.continuousOn
  have key : ∀ t ∈ Icc a b, t < b → ∃ s ∈ Icc a b, f t < f s := by
    intro t ht htb
    obtain ⟨ε, hε, hloc⟩ := h t
    refine ⟨min b (t + ε / 2), ⟨le_min hab.le (by linarith [ht.1]), min_le_left _ _⟩,
      hloc _ (lt_min htb (by linarith)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩
  have hcb : c = b := by
    by_contra hne
    obtain ⟨s, hs, hlt⟩ := key c hc (lt_of_le_of_ne hc.2 hne)
    exact absurd (hmax hs) (not_le.2 hlt)
  subst hcb
  obtain ⟨s, hs, hlt⟩ := key a ⟨le_rfl, hab.le⟩ hab
  exact lt_of_lt_of_le hlt (hmax hs)

/-- A continuous function on the line all of whose values are integer multiples of `2π` is
constant. -/
theorem eq_of_forall_exists_int_mul_two_pi {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t, ∃ k : ℤ, g t = k * (2 * π)) (a b : ℝ) : g a = g b := by
  have hpi := Real.pi_pos
  by_contra hne
  obtain ⟨ka, hka⟩ := h a
  obtain ⟨kb, hkb⟩ := h b
  have hk : ka ≠ kb := by
    rintro rfl
    exact hne (hka.trans hkb.symm)
  have hmem : ((min ka kb : ℤ) + 1 / 2 : ℝ) * (2 * π) ∈ uIcc (g a) (g b) := by
    rw [hka, hkb]
    rcases lt_or_gt_of_ne hk with h1 | h1
    · have h2 : ((ka : ℝ) + 1) ≤ kb := by exact_mod_cast h1
      rw [min_eq_left h1.le, uIcc_of_le (by nlinarith)]
      constructor <;> nlinarith
    · have h2 : ((kb : ℝ) + 1) ≤ ka := by exact_mod_cast h1
      rw [min_eq_right h1.le, uIcc_of_ge (by nlinarith)]
      constructor <;> nlinarith
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (hg.continuousOn (s := uIcc a b)) hmem
  obtain ⟨kc, hkc⟩ := h c
  rw [hkc] at hc
  have h3 : (kc : ℝ) = (min ka kb : ℤ) + 1 / 2 := by
    have h2pi : (2 * π) ≠ 0 := by positivity
    exact mul_right_cancel₀ h2pi hc
  have h4 : (2 * kc : ℝ) = 2 * (min ka kb : ℤ) + 1 := by linarith
  have h5 : 2 * kc = 2 * min ka kb + 1 := by exact_mod_cast h4
  omega

/-- The inverses of a continuous family of strictly increasing functions form a continuous
family. -/
theorem continuous_inverse_family {Θ T : ℝ → ℝ → ℝ}
    (hΘ : Continuous fun p : ℝ × ℝ => Θ p.1 p.2) (hmono : ∀ u, StrictMono (Θ u))
    (hT : ∀ u x, Θ u (T u x) = x) : Continuous fun p : ℝ × ℝ => T p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, x₀⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h1 : Θ u₀ a < x₀ := by
      rw [← hT u₀ x₀]
      exact hmono u₀ ha
    have h2 : IsOpen {p : ℝ × ℝ | Θ p.1 a < p.2} :=
      isOpen_lt (hΘ.comp (continuous_fst.prodMk continuous_const)) continuous_snd
    filter_upwards [h2.mem_nhds (show (u₀, x₀) ∈ {p : ℝ × ℝ | Θ p.1 a < p.2} from h1)] with p hp
    have h3 : Θ p.1 a < Θ p.1 (T p.1 p.2) := by rw [hT]; exact hp
    exact (hmono p.1).lt_iff_lt.1 h3
  · have h1 : x₀ < Θ u₀ b := by
      rw [← hT u₀ x₀]
      exact hmono u₀ hb
    have h2 : IsOpen {p : ℝ × ℝ | p.2 < Θ p.1 b} :=
      isOpen_lt continuous_snd (hΘ.comp (continuous_fst.prodMk continuous_const))
    filter_upwards [h2.mem_nhds (show (u₀, x₀) ∈ {p : ℝ × ℝ | p.2 < Θ p.1 b} from h1)] with p hp
    have h3 : Θ p.1 (T p.1 p.2) < Θ p.1 b := by rw [hT]; exact hp
    exact (hmono p.1).lt_iff_lt.1 h3

/-- If the chords from every point of a plane curve to the points that follow shortly after turn
counterclockwise about the origin, a continuous angle of the curve is strictly increasing. -/
theorem strictMono_of_chord_pos {x y Θ : ℝ → ℝ} (hΘ : Continuous Θ)
    (hx : ∀ t, x t = √(x t ^ 2 + y t ^ 2) * cos (Θ t))
    (hy : ∀ t, y t = √(x t ^ 2 + y t ^ 2) * sin (Θ t))
    (hchord : ∀ t, ∃ ε > 0, ∀ s, t < s → s < t + ε → 0 < x t * y s - y t * x s) :
    StrictMono Θ := by
  refine strictMono_of_forall_exists_lt hΘ fun t => ?_
  obtain ⟨ε, hε, hloc⟩ := hchord t
  refine ⟨ε, hε, fun s hts hsε => (lt_of_forall_sin_sub_pos hΘ hts fun s' hs' => ?_).1⟩
  have h1 := hloc s' hs'.1 (lt_of_le_of_lt hs'.2 hsε)
  have h2 : x t * y s' - y t * x s' =
      √(x t ^ 2 + y t ^ 2) * √(x s' ^ 2 + y s' ^ 2) * sin (Θ s' - Θ t) := by
    rw [sin_sub]
    have e1 := hx t
    have e2 := hy t
    have e3 := hx s'
    have e4 := hy s'
    generalize √(x t ^ 2 + y t ^ 2) = ρ at e1 e2 ⊢
    generalize √(x s' ^ 2 + y s' ^ 2) = ρ' at e3 e4 ⊢
    rw [e1, e2, e3, e4]
    ring
  rw [h2] at h1
  have h3 : 0 ≤ √(x t ^ 2 + y t ^ 2) * √(x s' ^ 2 + y s' ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact pos_of_mul_pos_right h1 h3

/-- A plane curve whose velocity to the right at the time `t` turns counterclockwise about the
origin has counterclockwise chords from its point at the time `t` to the points that follow
shortly after. -/
theorem exists_chord_pos_of_hasDerivWithinAt {x y : ℝ → ℝ} {t x' y' : ℝ}
    (hx : HasDerivWithinAt x x' (Ici t) t) (hy : HasDerivWithinAt y y' (Ici t) t)
    (h : 0 < x t * y' - y t * x') :
    ∃ ε > 0, ∀ s, t < s → s < t + ε → 0 < x t * y s - y t * x s := by
  have hφ : HasDerivWithinAt (fun s => x t * y s - y t * x s) (x t * y' - y t * x') (Ici t) t :=
    (hy.const_mul (x t)).sub (hx.const_mul (y t))
  have hφ' : HasDerivWithinAt (fun s => x t * y s - y t * x s) (x t * y' - y t * x') (Ioi t) t :=
    hφ.mono Ioi_subset_Ici_self
  have hev := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1 hφ'
  have hpos : ∀ᶠ s in nhdsWithin t (Ioi t),
      0 < slope (fun s => x t * y s - y t * x s) t s := hev.eventually (lt_mem_nhds h)
  obtain ⟨ε, hε, hε2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show t < t + 1 by linarith)).1 hpos
  refine ⟨ε - t, sub_pos.2 hε, fun s hts hs => ?_⟩
  have h1 : 0 < slope (fun s => x t * y s - y t * x s) t s := hε2 ⟨hts, by linarith⟩
  rw [slope_def_field] at h1
  have h2 : 0 < (x t * y s - y t * x s - (x t * y t - y t * x t)) :=
    (div_pos_iff_of_pos_right (sub_pos.2 hts)).1 h1
  linarith

/-- A curve in `ℝ³` whose velocity to the right at the time `t` turns counterclockwise about the
vertical axis has counterclockwise chords from its point at the time `t` to the points that follow
shortly after. -/
theorem exists_chord_pos_of_hasDerivWithinAt_euclidean {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hγ : HasDerivWithinAt γ v (Ici t) t)
    (h : 0 < γ t 0 * v 1 - γ t 1 * v 0) :
    ∃ ε > 0, ∀ s, t < s → s < t + ε → 0 < γ t 0 * γ s 1 - γ t 1 * γ s 0 := by
  have h0 : HasDerivWithinAt (fun s => γ s 0) (v 0) (Ici t) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have h1 : HasDerivWithinAt (fun s => γ s 1) (v 1) (Ici t) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hγ
  exact exists_chord_pos_of_hasDerivWithinAt h0 h1 h

/-! ### Winding curves and their angles -/

variable {C : Type*}

/-- The distance of a point of `ℝ³` from the vertical axis. -/
noncomputable def axisDist (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(x 0 ^ 2 + x 1 ^ 2)

/-- The distance from the vertical axis is continuous. -/
theorem continuous_axisDist : Continuous axisDist := by
  unfold axisDist
  fun_prop

/-- The distance from the axis of a point given in cylindrical coordinates. -/
theorem axisDist_cyl {p : ℝ × ℝ} (hp : 0 ≤ p.1) (θ : ℝ) :
    axisDist (ClosedBraid.cyl p θ) = p.1 := by
  have h1 : (p.1 * cos θ) ^ 2 + (p.1 * sin θ) ^ 2 = p.1 ^ 2 := by
    have := cos_sq_add_sin_sq θ
    linear_combination p.1 ^ 2 * this
  show √((p.1 * cos θ) ^ 2 + (p.1 * sin θ) ^ 2) = p.1
  rw [h1, Real.sqrt_sq hp]

/-- The closed curves `γ c` in `ℝ³` wind around the vertical axis: they are continuous of period
`2π`, simple and pairwise disjoint, and seen from above each of them turns counterclockwise
around the axis, in the sense that from every point of a curve the chords to the points that
follow shortly after turn counterclockwise. -/
structure IsWinding (γ : C → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The curves are continuous. -/
  continuous : ∀ c, Continuous (γ c)
  /-- The curves have period `2π`. -/
  periodic : ∀ c, Function.Periodic (γ c) (2 * π)
  /-- From every point the chords to the points that follow shortly after turn counterclockwise
  around the axis. -/
  chord_pos : ∀ c t, ∃ ε > 0, ∀ s, t < s → s < t + ε →
    0 < γ c t 0 * γ c s 1 - γ c t 1 * γ c s 0
  /-- The curves are simple and pairwise disjoint. -/
  injective : ∀ c c' t t', γ c t = γ c' t' → c = c' ∧ ∃ k : ℤ, t - t' = k * (2 * π)

/-- `Θ` is an angle of the closed curves `γ`, which wind `d c` times around the vertical axis:
`Θ c t` is a polar angle of the point `γ c t` seen from above, it is continuous and strictly
increasing in `t`, and it grows by `2π d c` in a period. -/
structure IsAngle (γ : C → ℝ → EuclideanSpace ℝ (Fin 3)) (d : C → ℕ) (Θ : C → ℝ → ℝ) : Prop where
  /-- The angle is continuous. -/
  continuous : ∀ c, Continuous (Θ c)
  /-- The angle is strictly increasing. -/
  strictMono : ∀ c, StrictMono (Θ c)
  /-- In a period the angle grows by `2π d c`. -/
  add_two_pi : ∀ c t, Θ c (t + 2 * π) = Θ c t + 2 * π * d c
  /-- The curves do not meet the axis. -/
  axisDist_pos : ∀ c t, 0 < axisDist (γ c t)
  /-- The first coordinate in terms of the distance from the axis and the angle. -/
  coord_zero : ∀ c t, γ c t 0 = axisDist (γ c t) * cos (Θ c t)
  /-- The second coordinate in terms of the distance from the axis and the angle. -/
  coord_one : ∀ c t, γ c t 1 = axisDist (γ c t) * sin (Θ c t)

/-- The parameter at which the curve `a.1` passes through its strand `a`, the `a.2`-th of its
`d a.1` strands, at the angle `θ`. -/
noncomputable def strandParam (d : C → ℕ) (Θ : C → ℝ → ℝ) (a : Σ c, Fin (d c)) (θ : ℝ) : ℝ :=
  Function.invFun (Θ a.1) (θ + 2 * π * a.2.val)

/-- The distance from the axis of the strand `a` of the curves `γ` at the angle `θ`. -/
noncomputable def strandRadius (γ : C → ℝ → EuclideanSpace ℝ (Fin 3)) (d : C → ℕ)
    (Θ : C → ℝ → ℝ) (a : Σ c, Fin (d c)) (θ : ℝ) : ℝ :=
  axisDist (γ a.1 (strandParam d Θ a θ))

/-- The height of the strand `a` of the curves `γ` at the angle `θ`. -/
noncomputable def strandHeight (γ : C → ℝ → EuclideanSpace ℝ (Fin 3)) (d : C → ℕ)
    (Θ : C → ℝ → ℝ) (a : Σ c, Fin (d c)) (θ : ℝ) : ℝ :=
  γ a.1 (strandParam d Θ a θ) 2

namespace IsAngle

variable {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)} {d : C → ℕ} {Θ : C → ℝ → ℝ}

/-- Every curve winds at least once around the axis. -/
theorem winding_pos (h : IsAngle γ d Θ) (c : C) : 0 < d c := by
  have h1 := h.strictMono c (show (0 : ℝ) < 0 + 2 * π by positivity)
  rw [h.add_two_pi] at h1
  have h2 : (0 : ℝ) < 2 * π * d c := by linarith
  have h3 : (0 : ℝ) < d c := pos_of_mul_pos_right h2 (by positivity)
  exact_mod_cast h3

/-- In `n` periods the angle grows by `n` times `2π d c`. -/
theorem add_nat_mul (h : IsAngle γ d Θ) (c : C) (n : ℕ) (t : ℝ) :
    Θ c (t + n * (2 * π)) = Θ c t + n * (2 * π * d c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : t + ((n + 1 : ℕ) : ℝ) * (2 * π) = t + n * (2 * π) + 2 * π := by
      push_cast; ring
    rw [h1, h.add_two_pi, ih]
    push_cast
    ring

/-- In `k` periods the angle grows by `k` times `2π d c`, for every integer `k`. -/
theorem add_int_mul (h : IsAngle γ d Θ) (c : C) (k : ℤ) (t : ℝ) :
    Θ c (t + k * (2 * π)) = Θ c t + k * (2 * π * d c) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using h.add_nat_mul c n t
  · have h1 := h.add_nat_mul c n (t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π))
    have h2 : t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) + n * (2 * π) = t := by
      push_cast; ring
    rw [h2] at h1
    rw [h1]
    push_cast
    ring

/-- The angle takes every value. -/
theorem surjective (h : IsAngle γ d Θ) (c : C) : Function.Surjective (Θ c) := by
  have hd : (0 : ℝ) < 2 * π * d c :=
    mul_pos (by positivity) (by exact_mod_cast h.winding_pos c)
  apply (h.continuous c).surjective
  · refine Filter.tendsto_atTop_atTop_of_monotone (h.strictMono c).monotone fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - Θ c 0) / (2 * π * d c))
    refine ⟨0 + n * (2 * π), ?_⟩
    rw [h.add_nat_mul]
    rw [div_lt_iff₀ hd] at hn
    linarith
  · refine Filter.tendsto_atBot_atBot_of_monotone (h.strictMono c).monotone fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((Θ c 0 - b) / (2 * π * d c))
    refine ⟨0 + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π), ?_⟩
    rw [h.add_int_mul]
    rw [div_lt_iff₀ hd] at hn
    push_cast
    linarith

/-- The inverse of the angle is a right inverse. -/
theorem apply_invFun (h : IsAngle γ d Θ) (c : C) (x : ℝ) :
    Θ c (Function.invFun (Θ c) x) = x :=
  Function.rightInverse_invFun (h.surjective c) x

/-- The inverse of the angle is a left inverse. -/
theorem invFun_apply (h : IsAngle γ d Θ) (c : C) (t : ℝ) :
    Function.invFun (Θ c) (Θ c t) = t :=
  Function.leftInverse_invFun (h.strictMono c).injective t

/-- The parameter grows by `k` periods when the angle grows by `k` times `2π d c`. -/
theorem invFun_add_int_mul (h : IsAngle γ d Θ) (c : C) (k : ℤ) (x : ℝ) :
    Function.invFun (Θ c) (x + k * (2 * π * d c)) = Function.invFun (Θ c) x + k * (2 * π) := by
  apply (h.strictMono c).injective
  rw [h.apply_invFun, h.add_int_mul, h.apply_invFun]

/-- The inverse of the angle is continuous. -/
theorem continuous_invFun (h : IsAngle γ d Θ) (c : C) : Continuous (Function.invFun (Θ c)) := by
  have h1 := continuous_inverse_family (Θ := fun _ => Θ c)
    (T := fun _ => Function.invFun (Θ c)) ((h.continuous c).comp continuous_snd)
    (fun _ => h.strictMono c) (fun _ x => h.apply_invFun c x)
  exact h1.comp (Continuous.prodMk (continuous_const (y := (0 : ℝ))) continuous_id)

/-- The angle at the parameter of the strand `a` at the angle `θ` is `θ` plus `a.2` turns. -/
theorem apply_strandParam (h : IsAngle γ d Θ) (a : Σ c, Fin (d c)) (θ : ℝ) :
    Θ a.1 (strandParam d Θ a θ) = θ + 2 * π * a.2.val :=
  h.apply_invFun _ _

/-- The strand `(c, k)` passes through the point of parameter `t` of the curve `c` at the angle
`Θ c t - 2π k`. -/
theorem strandParam_apply (h : IsAngle γ d Θ) (c : C) (k : Fin (d c)) (t : ℝ) :
    strandParam d Θ ⟨c, k⟩ (Θ c t - 2 * π * k.val) = t := by
  simp only [strandParam]
  rw [sub_add_cancel, h.invFun_apply]

/-- The distance from the axis of the strand `(c, k)` at the angle `Θ c t - 2π k` is that of the
point of parameter `t` of the curve `c`. -/
theorem strandRadius_apply (h : IsAngle γ d Θ) (c : C) (k : Fin (d c)) (t : ℝ) :
    strandRadius γ d Θ ⟨c, k⟩ (Θ c t - 2 * π * k.val) = axisDist (γ c t) := by
  simp only [strandRadius]
  rw [h.strandParam_apply]

/-- The height of the strand `(c, k)` at the angle `Θ c t - 2π k` is that of the point of
parameter `t` of the curve `c`. -/
theorem strandHeight_apply (h : IsAngle γ d Θ) (c : C) (k : Fin (d c)) (t : ℝ) :
    strandHeight γ d Θ ⟨c, k⟩ (Θ c t - 2 * π * k.val) = γ c t 2 := by
  simp only [strandHeight]
  rw [h.strandParam_apply]

/-- The distances of the strands from the axis are determined by their values along the
curves. -/
theorem strandRadius_eq_of_forall (h : IsAngle γ d Θ) {r : (Σ c, Fin (d c)) → ℝ → ℝ}
    (hr : ∀ (c : C) (k : Fin (d c)) (t : ℝ), r ⟨c, k⟩ (Θ c t - 2 * π * k.val) = axisDist (γ c t)) :
    strandRadius γ d Θ = r := by
  funext a θ
  obtain ⟨c, k⟩ := a
  have h1 := hr c k (strandParam d Θ ⟨c, k⟩ θ)
  rw [h.apply_strandParam ⟨c, k⟩ θ, add_sub_cancel_right] at h1
  exact h1.symm

/-- The heights of the strands are determined by their values along the curves. -/
theorem strandHeight_eq_of_forall (h : IsAngle γ d Θ) {z : (Σ c, Fin (d c)) → ℝ → ℝ}
    (hz : ∀ (c : C) (k : Fin (d c)) (t : ℝ), z ⟨c, k⟩ (Θ c t - 2 * π * k.val) = γ c t 2) :
    strandHeight γ d Θ = z := by
  funext a θ
  obtain ⟨c, k⟩ := a
  have h1 := hz c k (strandParam d Θ ⟨c, k⟩ θ)
  rw [h.apply_strandParam ⟨c, k⟩ θ, add_sub_cancel_right] at h1
  exact h1.symm

/-- The parameter of a strand is a continuous function of the angle. -/
theorem continuous_strandParam (h : IsAngle γ d Θ) (a : Σ c, Fin (d c)) :
    Continuous (strandParam d Θ a) :=
  (h.continuous_invFun a.1).comp (continuous_id.add continuous_const)

/-- The distance of a strand from the axis is a continuous function of the angle. -/
theorem continuous_strandRadius (h : IsAngle γ d Θ) (hγ : ∀ c, Continuous (γ c))
    (a : Σ c, Fin (d c)) : Continuous (strandRadius γ d Θ a) :=
  continuous_axisDist.comp ((hγ a.1).comp (h.continuous_strandParam a))

/-- The height of a strand is a continuous function of the angle. -/
theorem continuous_strandHeight (h : IsAngle γ d Θ) (hγ : ∀ c, Continuous (γ c))
    (a : Σ c, Fin (d c)) : Continuous (strandHeight γ d Θ a) :=
  (EuclideanSpace.proj (2 : Fin 3)).continuous.comp ((hγ a.1).comp (h.continuous_strandParam a))

/-- The strands do not meet the axis. -/
theorem strandRadius_pos (h : IsAngle γ d Θ) (a : Σ c, Fin (d c)) (θ : ℝ) :
    0 < strandRadius γ d Θ a θ :=
  h.axisDist_pos _ _

/-- After a full turn a strand continues as the next strand of its curve: the parameters agree
up to periods. -/
theorem strandParam_add_two_pi (h : IsAngle γ d Θ) (a : Σ c, Fin (d c)) (θ : ℝ) :
    strandParam d Θ a (θ + 2 * π) =
      strandParam d Θ (Equiv.sigmaCongrRight (fun c => finRotate (d c)) a) θ +
        ((a.2.val + 1) / d a.1 : ℕ) * (2 * π) := by
  obtain ⟨c, k⟩ := a
  show Function.invFun (Θ c) (θ + 2 * π + 2 * π * (k.val : ℝ)) =
    Function.invFun (Θ c) (θ + 2 * π * ((finRotate (d c) k).val : ℝ)) +
      (((k.val + 1) / d c : ℕ) : ℝ) * (2 * π)
  have hdm := Nat.div_add_mod (k.val + 1) (d c)
  have h1 : ((k.val : ℝ) + 1) = d c * ((k.val + 1) / d c : ℕ) + ((k.val + 1) % d c : ℕ) := by
    exact_mod_cast hdm.symm
  have hx : θ + 2 * π + 2 * π * (k.val : ℝ) =
      θ + 2 * π * ((finRotate (d c) k).val : ℝ) +
        ((((k.val + 1) / d c : ℕ) : ℤ) : ℝ) * (2 * π * d c) := by
    rw [AngularStrands.val_finRotate, Int.cast_natCast]
    linear_combination (2 * π) * h1
  rw [hx, h.invFun_add_int_mul, Int.cast_natCast]

/-- After a full turn the distance from the axis of a strand is that of the next strand of its
curve. -/
theorem strandRadius_add_two_pi (h : IsAngle γ d Θ)
    (hper : ∀ c, Function.Periodic (γ c) (2 * π)) (a : Σ c, Fin (d c)) (θ : ℝ) :
    strandRadius γ d Θ a (θ + 2 * π) =
      strandRadius γ d Θ (Equiv.sigmaCongrRight (fun c => finRotate (d c)) a) θ := by
  simp only [strandRadius]
  rw [h.strandParam_add_two_pi]
  exact congrArg axisDist ((hper a.1).nat_mul _ _)

/-- After a full turn the height of a strand is that of the next strand of its curve. -/
theorem strandHeight_add_two_pi (h : IsAngle γ d Θ)
    (hper : ∀ c, Function.Periodic (γ c) (2 * π)) (a : Σ c, Fin (d c)) (θ : ℝ) :
    strandHeight γ d Θ a (θ + 2 * π) =
      strandHeight γ d Θ (Equiv.sigmaCongrRight (fun c => finRotate (d c)) a) θ := by
  simp only [strandHeight]
  rw [h.strandParam_add_two_pi]
  exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) ((hper a.1).nat_mul _ _)

/-- The point of a curve at the parameter of a strand, in terms of the strand. -/
theorem apply_strandParam_eq (h : IsAngle γ d Θ) (a : Σ c, Fin (d c)) (θ : ℝ) :
    γ a.1 (strandParam d Θ a θ) =
      ClosedBraid.cyl (strandRadius γ d Θ a θ, strandHeight γ d Θ a θ) θ := by
  have h0 := h.coord_zero a.1 (strandParam d Θ a θ)
  have h1 := h.coord_one a.1 (strandParam d Θ a θ)
  rw [h.apply_strandParam, mul_comm (2 * π), cos_add_nat_mul_two_pi] at h0
  rw [h.apply_strandParam, mul_comm (2 * π), sin_add_nat_mul_two_pi] at h1
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa [ClosedBraid.cyl, strandRadius] using h0
  · simpa [ClosedBraid.cyl, strandRadius] using h1
  · simp [ClosedBraid.cyl, strandHeight]

/-- At every angle distinct strands of simple, pairwise disjoint curves are at distinct points
of the half-plane. -/
theorem strand_injective (h : IsAngle γ d Θ)
    (hinj : ∀ c c' t t', γ c t = γ c' t' → c = c' ∧ ∃ k : ℤ, t - t' = k * (2 * π)) (θ : ℝ)
    {a b : Σ c, Fin (d c)} (hr : strandRadius γ d Θ a θ = strandRadius γ d Θ b θ)
    (hz : strandHeight γ d Θ a θ = strandHeight γ d Θ b θ) : a = b := by
  have hpt : γ a.1 (strandParam d Θ a θ) = γ b.1 (strandParam d Θ b θ) := by
    rw [h.apply_strandParam_eq, h.apply_strandParam_eq, hr, hz]
  obtain ⟨hc, j, hj⟩ := hinj _ _ _ _ hpt
  obtain ⟨c, k⟩ := a
  obtain ⟨c', l⟩ := b
  simp only at hc
  subst hc
  have h1 := h.apply_strandParam ⟨c, k⟩ θ
  have h2 := h.apply_strandParam ⟨c, l⟩ θ
  have h3 : strandParam d Θ ⟨c, k⟩ θ = strandParam d Θ ⟨c, l⟩ θ + j * (2 * π) := by linarith
  rw [h3, h.add_int_mul, h2] at h1
  have hpi : (2 * π) ≠ 0 := by positivity
  have h4 : ((k.val : ℝ) - l.val) = j * d c := by
    apply mul_left_cancel₀ hpi
    simp only at h1
    linarith
  have h5 : (k.val : ℤ) - l.val = j * d c := by exact_mod_cast h4
  have hzero : (k.val : ℤ) - l.val = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := (d c : ℤ))
    · exact ⟨j, by rw [h5]; ring⟩
    · have hk := k.isLt
      have hl := l.isLt
      rw [abs_lt]
      constructor <;> omega
  have hkl : k = l := Fin.ext (by omega)
  rw [hkl]

/-- Two angles of the same curves differ, on every curve, by an integer multiple of `2π`. -/
theorem exists_int_eq_add (h : IsAngle γ d Θ) {d' : C → ℕ} {Θ' : C → ℝ → ℝ}
    (h' : IsAngle γ d' Θ') (c : C) : ∃ j : ℤ, ∀ t, Θ' c t = Θ c t + j * (2 * π) := by
  have hk : ∀ t, ∃ k : ℤ, Θ' c t - Θ c t = k * (2 * π) := by
    intro t
    have hρ := (h.axisDist_pos c t).ne'
    refine exists_int_of_cos_eq_of_sin_eq ?_ ?_
    · exact mul_left_cancel₀ hρ ((h'.coord_zero c t).symm.trans (h.coord_zero c t))
    · exact mul_left_cancel₀ hρ ((h'.coord_one c t).symm.trans (h.coord_one c t))
  obtain ⟨j, hj⟩ := hk 0
  refine ⟨j, fun t => ?_⟩
  have h1 := eq_of_forall_exists_int_mul_two_pi ((h'.continuous c).sub (h.continuous c)) hk t 0
  simp only [Pi.sub_apply] at h1
  linarith

/-- The numbers of turns of the curves around the axis do not depend on the angle. -/
theorem winding_unique (h : IsAngle γ d Θ) {d' : C → ℕ} {Θ' : C → ℝ → ℝ}
    (h' : IsAngle γ d' Θ') : d = d' := by
  funext c
  obtain ⟨j, hj⟩ := h.exists_int_eq_add h' c
  have h1 := h'.add_two_pi c 0
  rw [hj, hj, h.add_two_pi] at h1
  have hpi : (2 * π) ≠ 0 := by positivity
  have h2 : (d c : ℝ) = d' c := by
    apply mul_left_cancel₀ hpi
    linarith
  exact_mod_cast h2

/-- **The strands do not depend on the angle, up to their labels.** Two angles of the same
curves give the same strands, numbered differently: the strands of every curve are renumbered
among themselves. -/
theorem exists_perm_strand (h : IsAngle γ d Θ) {Θ' : C → ℝ → ℝ} (h' : IsAngle γ d Θ')
    (hper : ∀ c, Function.Periodic (γ c) (2 * π)) :
    ∃ σ : Equiv.Perm (Σ c, Fin (d c)), (∀ a, (σ a).1 = a.1) ∧ ∀ a θ,
      strandRadius γ d Θ' a θ = strandRadius γ d Θ (σ a) θ ∧
        strandHeight γ d Θ' a θ = strandHeight γ d Θ (σ a) θ := by
  choose j hj using fun c => h.exists_int_eq_add h' c
  -- the strand `(c, k)` of `Θ'` is the strand `(c, k - j c)` of `Θ`, modulo `d c`
  set s : C → ℕ := fun c => ((-j c) % (d c : ℤ)).toNat with hs
  refine ⟨Equiv.sigmaCongrRight fun c => finRotate (d c) ^ s c, fun a => rfl, fun a θ => ?_⟩
  obtain ⟨c, k⟩ := a
  have hd : (d c : ℤ) ≠ 0 := by exact_mod_cast (h.winding_pos c).ne'
  set l : ℕ := ((finRotate (d c) ^ s c) k).val with hl
  have hl2 : l = (k.val + s c) % d c := AngularStrands.val_finRotate_pow _ _ _
  set q : ℤ := (-j c) / (d c : ℤ) + ((k.val : ℤ) + s c) / (d c : ℤ) with hq
  have hkey : (k.val : ℤ) - j c = l + q * d c := by
    have h1 : ((s c : ℕ) : ℤ) = (-j c) % (d c : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hd)
    have h2 := Int.emod_add_mul_ediv (-j c) (d c : ℤ)
    have h3 := Int.emod_add_mul_ediv ((k.val : ℤ) + s c) (d c : ℤ)
    have h4 : (l : ℤ) = ((k.val : ℤ) + s c) % (d c : ℤ) := by
      rw [hl2]
      push_cast
      rfl
    rw [hq, h4]
    linarith
  have hkeyR : (k.val : ℝ) - j c = l + q * d c := by exact_mod_cast hkey
  have hparam : strandParam d Θ' ⟨c, k⟩ θ =
      strandParam d Θ ⟨c, (finRotate (d c) ^ s c) k⟩ θ + q * (2 * π) := by
    apply (h.strictMono c).injective
    have h1 := h'.apply_strandParam ⟨c, k⟩ θ
    rw [hj] at h1
    have h2 := h.apply_strandParam ⟨c, (finRotate (d c) ^ s c) k⟩ θ
    simp only at h1 h2
    rw [h.add_int_mul, h2, ← hl]
    linear_combination h1 + (2 * π) * hkeyR
  have hpt : γ c (strandParam d Θ' ⟨c, k⟩ θ) =
      γ c (strandParam d Θ ⟨c, (finRotate (d c) ^ s c) k⟩ θ) := by
    rw [hparam]
    exact (hper c).int_mul q _
  exact ⟨congrArg axisDist hpt, congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hpt⟩

/-- An angle of reparametrised curves: the parameter of every curve is changed by a continuous,
strictly increasing map that commutes with the translation by the period. -/
theorem comp (h : IsAngle γ d Θ) {φ : C → ℝ → ℝ} (hφc : ∀ c, Continuous (φ c))
    (hφm : ∀ c, StrictMono (φ c)) (hφ : ∀ c t, φ c (t + 2 * π) = φ c t + 2 * π) :
    IsAngle (fun c t => γ c (φ c t)) d fun c t => Θ c (φ c t) where
  continuous c := (h.continuous c).comp (hφc c)
  strictMono c := (h.strictMono c).comp (hφm c)
  add_two_pi c t := by rw [hφ, h.add_two_pi]
  axisDist_pos c t := h.axisDist_pos c _
  coord_zero c t := h.coord_zero c _
  coord_one c t := h.coord_one c _

/-- Reparametrised curves have the same strands: distances from the axis. -/
theorem strandRadius_comp (h : IsAngle γ d Θ) {φ : C → ℝ → ℝ} (hφc : ∀ c, Continuous (φ c))
    (hφm : ∀ c, StrictMono (φ c)) (hφ : ∀ c t, φ c (t + 2 * π) = φ c t + 2 * π) :
    strandRadius (fun c t => γ c (φ c t)) d (fun c t => Θ c (φ c t)) = strandRadius γ d Θ :=
  (h.comp hφc hφm hφ).strandRadius_eq_of_forall fun c k t => h.strandRadius_apply c k (φ c t)

/-- Reparametrised curves have the same strands: heights. -/
theorem strandHeight_comp (h : IsAngle γ d Θ) {φ : C → ℝ → ℝ} (hφc : ∀ c, Continuous (φ c))
    (hφm : ∀ c, StrictMono (φ c)) (hφ : ∀ c t, φ c (t + 2 * π) = φ c t + 2 * π) :
    strandHeight (fun c t => γ c (φ c t)) d (fun c t => Θ c (φ c t)) = strandHeight γ d Θ :=
  (h.comp hφc hφm hφ).strandHeight_eq_of_forall fun c k t => h.strandHeight_apply c k (φ c t)

end IsAngle

/-- Translating the parameters of a winding system of curves gives a winding system. -/
theorem IsWinding.comp_add_const {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsWinding γ)
    (a : C → ℝ) : IsWinding fun c t => γ c (t + a c) where
  continuous c := (h.continuous c).comp (continuous_id.add continuous_const)
  periodic c t := by
    have h1 : t + 2 * π + a c = t + a c + 2 * π := by ring
    simp only
    rw [h1, h.periodic c]
  chord_pos c t := by
    obtain ⟨ε, hε, hloc⟩ := h.chord_pos c (t + a c)
    exact ⟨ε, hε, fun s hts hs => hloc (s + a c) (by linarith) (by linarith)⟩
  injective c c' t t' heq := by
    obtain ⟨hc, k, hk⟩ := h.injective c c' _ _ heq
    subst hc
    exact ⟨rfl, k, by linarith⟩

/-- Closed curves with any positive periods `T c` that are continuous, simple, pairwise disjoint
and turn counterclockwise around the axis wind around the axis once they are reparametrised to
the period `2π`. -/
theorem isWinding_comp_mul {T : C → ℝ} (hT : ∀ c, 0 < T c)
    {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ c, Continuous (γ c))
    (hper : ∀ c, Function.Periodic (γ c) (T c))
    (hchord : ∀ c t, ∃ ε > 0, ∀ s, t < s → s < t + ε →
      0 < γ c t 0 * γ c s 1 - γ c t 1 * γ c s 0)
    (hinj : ∀ c c' t t', γ c t = γ c' t' → c = c' ∧ ∃ k : ℤ, t - t' = k * T c) :
    IsWinding fun c t => γ c (T c / (2 * π) * t) where
  continuous c := (hγ c).comp (continuous_const.mul continuous_id)
  periodic c t := by
    have hpi : (2 * π) ≠ 0 := by positivity
    have h1 : T c / (2 * π) * (t + 2 * π) = T c / (2 * π) * t + T c := by
      field_simp
    simp only
    rw [h1, hper c]
  chord_pos c t := by
    have hq : 0 < T c / (2 * π) := div_pos (hT c) (by positivity)
    obtain ⟨ε, hε, hloc⟩ := hchord c (T c / (2 * π) * t)
    refine ⟨ε / (T c / (2 * π)), div_pos hε hq, fun s hts hs => ?_⟩
    refine hloc _ (mul_lt_mul_of_pos_left hts hq) ?_
    have h1 := mul_lt_mul_of_pos_left hs hq
    rwa [mul_add, mul_div_cancel₀ _ hq.ne'] at h1
  injective c c' t t' heq := by
    have hpi : (2 * π) ≠ 0 := by positivity
    obtain ⟨hc, k, hk⟩ := hinj c c' _ _ heq
    subst hc
    refine ⟨rfl, k, ?_⟩
    have hTc := (hT c).ne'
    field_simp at hk
    linear_combination hk

/-! ### Families of winding curves -/

/-- **A continuous family of winding systems of curves has a continuous family of angles**, and
the numbers of turns around the axis are the same for all members of the family. -/
theorem exists_isAngle_family {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2) (hw : ∀ u, IsWinding (Γ u)) :
    ∃ (d : C → ℕ) (Θ : C → ℝ → ℝ → ℝ), (∀ c, Continuous fun p : ℝ × ℝ => Θ c p.1 p.2) ∧
      ∀ u, IsAngle (Γ u) d fun c => Θ c u := by
  have hne : ∀ c (p : ℝ × ℝ), Γ p.1 c p.2 0 ≠ 0 ∨ Γ p.1 c p.2 1 ≠ 0 := by
    intro c p
    obtain ⟨ε, hε, hloc⟩ := (hw p.1).chord_pos c p.2
    have h1 := hloc (p.2 + ε / 2) (by linarith) (by linarith)
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h1
    simp at h1
  have hx : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2 0 := fun c =>
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (hΓ c)
  have hy : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2 1 := fun c =>
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (hΓ c)
  choose Φ hΦc hΦ using fun c => exists_continuous_angle (hx c) (hy c) (hne c)
  have hcont : ∀ c u, Continuous fun t => Φ c (u, t) := fun c u =>
    (hΦc c).comp (continuous_const.prodMk continuous_id)
  have hmono : ∀ c u, StrictMono fun t => Φ c (u, t) := fun c u =>
    strictMono_of_chord_pos (x := fun t => Γ u c t 0) (y := fun t => Γ u c t 1) (hcont c u)
      (fun t => (hΦ c (u, t)).1) (fun t => (hΦ c (u, t)).2) ((hw u).chord_pos c)
  have hpos : ∀ c u t, 0 < axisDist (Γ u c t) := by
    intro c u t
    unfold axisDist
    apply Real.sqrt_pos.2
    rcases hne c (u, t) with h1 | h1
    · have := sq_pos_of_ne_zero h1
      have := sq_nonneg (Γ u c t 1)
      simp only at *
      linarith
    · have := sq_pos_of_ne_zero h1
      have := sq_nonneg (Γ u c t 0)
      simp only at *
      linarith
  -- the growth of the angle in a period
  have hk : ∀ c u t, ∃ k : ℤ, Φ c (u, t + 2 * π) - Φ c (u, t) = k * (2 * π) := by
    intro c u t
    have hρ := (hpos c u t).ne'
    have hper := (hw u).periodic c t
    have h1 := (hΦ c (u, t + 2 * π)).1
    have h2 := (hΦ c (u, t + 2 * π)).2
    have h3 := (hΦ c (u, t)).1
    have h4 := (hΦ c (u, t)).2
    simp only [hper] at h1 h2
    refine exists_int_of_cos_eq_of_sin_eq ?_ ?_
    · exact mul_left_cancel₀ hρ (h1.symm.trans h3)
    · exact mul_left_cancel₀ hρ (h2.symm.trans h4)
  have hconst : ∀ c u t, Φ c (u, t + 2 * π) - Φ c (u, t) = Φ c (0, 0 + 2 * π) - Φ c (0, 0) := by
    intro c u t
    have h1 := eq_of_forall_exists_int_mul_two_pi
      (g := fun t => Φ c (u, t + 2 * π) - Φ c (u, t))
      (((hΦc c).comp (continuous_const.prodMk (continuous_id.add continuous_const))).sub
        (hcont c u)) (hk c u) t 0
    have h2 := eq_of_forall_exists_int_mul_two_pi
      (g := fun u => Φ c (u, 0 + 2 * π) - Φ c (u, 0))
      (((hΦc c).comp (continuous_id.prodMk continuous_const)).sub
        ((hΦc c).comp (continuous_id.prodMk continuous_const))) (fun u => hk c u 0) u 0
    exact h1.trans h2
  choose D hD using fun c => hk c 0 0
  have hDpos : ∀ c, 0 < D c := by
    intro c
    have h1 := hmono c 0 (show (0 : ℝ) < 0 + 2 * π by positivity)
    have h2 : (0 : ℝ) < D c * (2 * π) := by
      rw [← hD c]
      linarith
    have h3 : (0 : ℝ) < D c := pos_of_mul_pos_left h2 (by positivity)
    exact_mod_cast h3
  refine ⟨fun c => (D c).toNat, fun c u t => Φ c (u, t), hΦc, fun u => ?_⟩
  refine ⟨fun c => hcont c u, fun c => hmono c u, fun c t => ?_, fun c t => hpos c u t,
    fun c t => (hΦ c (u, t)).1, fun c t => (hΦ c (u, t)).2⟩
  have h1 := hconst c u t
  rw [hD c] at h1
  have h2 : (((D c).toNat : ℕ) : ℝ) = D c := by
    have : (((D c).toNat : ℕ) : ℤ) = D c := Int.toNat_of_nonneg (hDpos c).le
    exact_mod_cast this
  rw [h2]
  linarith

/-- A winding system of curves has an angle. -/
theorem IsWinding.exists_isAngle {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsWinding γ) :
    ∃ (d : C → ℕ) (Θ : C → ℝ → ℝ), IsAngle γ d Θ := by
  obtain ⟨d, Θ, -, hΘ⟩ := exists_isAngle_family (Γ := fun _ => γ)
    (fun c => (h.continuous c).comp continuous_snd) (fun _ => h)
  exact ⟨d, fun c => Θ c 0, hΘ 0⟩

/-- The parameters of the strands of a continuous family of winding systems depend continuously
on the member of the family and on the angle. -/
theorem continuous_strandParam_family {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)} {d : C → ℕ}
    {Θ : C → ℝ → ℝ → ℝ} (hΘc : ∀ c, Continuous fun p : ℝ × ℝ => Θ c p.1 p.2)
    (hΘ : ∀ u, IsAngle (Γ u) d fun c => Θ c u) (a : Σ c, Fin (d c)) :
    Continuous fun p : ℝ × ℝ => strandParam d (fun c => Θ c p.1) a p.2 := by
  have h1 := continuous_inverse_family (Θ := Θ a.1)
    (T := fun u => Function.invFun (Θ a.1 u)) (hΘc a.1) (fun u => (hΘ u).strictMono a.1)
    (fun u x => (hΘ u).apply_invFun a.1 x)
  exact h1.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))

/-! ### The holonomy of a family -/

/-- Renumbering the points of a path of configurations does not change its holonomy. -/
theorem Holonomy.relabel {m : ℕ} {r z : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {g : BraidGroup (m + 1)}
    (h : Holonomy r z α β g) (τ : Equiv.Perm (Fin (m + 1))) :
    Holonomy (fun a => r (τ a)) (fun a => z (τ a)) α β g := by
  induction h with
  | @piece α β hαβ hp =>
    have hp' : PatternOn (fun a => r (τ a)) (fun a => z (τ a)) α β :=
      fun θ hθ θ' hθ' a b hab => hp θ hθ θ' hθ' (τ a) (τ b) (τ.injective.ne hab)
    have h1 := Holonomy.piece hαβ hp'
    have heq : transportAt (fun a => r (τ a)) (fun a => z (τ a)) α β = transportAt r z α β :=
      transport_relabel (hp α ⟨le_rfl, hαβ⟩ α ⟨le_rfl, hαβ⟩) (hp β ⟨hαβ, le_rfl⟩ β ⟨hαβ, le_rfl⟩) τ
    rwa [heq] at h1
  | trans _ _ ih ih' => exact ih.trans ih'

/-- **The holonomies of the two ends of a continuous family of winding systems are conjugate, by
a braid that follows the curves.** Let `Γ u`, for `u` in the unit interval, be a continuous
family of systems of closed curves that wind around the vertical axis. The strands of `Γ 0` and
of `Γ 1`, taken with respect to any angles and numbered in any way by `0, …, m`, are paths of
configurations; if `g` and `g'` are their holonomies over a full turn, then `g' = c⁻¹ * g * c`
for a braid `c` whose permutation carries every slot of the first configuration of `Γ 1` to a
slot of the first configuration of `Γ 0` that lies on the same curve. -/
theorem exists_conj_of_winding_family {m : ℕ} {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2)
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u))
    {d d' : C → ℕ} {Θ Θ' : C → ℝ → ℝ} (hΘ : IsAngle (Γ 0) d Θ) (hΘ' : IsAngle (Γ 1) d' Θ')
    (e : (Σ c, Fin (d c)) ≃ Fin (m + 1)) (e' : (Σ c, Fin (d' c)) ≃ Fin (m + 1))
    {g g' : BraidGroup (m + 1)}
    (hg : Holonomy (fun a => strandRadius (Γ 0) d Θ (e.symm a))
      (fun a => strandHeight (Γ 0) d Θ (e.symm a)) 0 (2 * π) g)
    (hg' : Holonomy (fun a => strandRadius (Γ 1) d' Θ' (e'.symm a))
      (fun a => strandHeight (Γ 1) d' Θ' (e'.symm a)) 0 (2 * π) g') :
    ∃ c : BraidGroup (m + 1), g' = c⁻¹ * g * c ∧ ∀ k,
      (e'.symm (slotPerm (fun a => strandRadius (Γ 1) d' Θ' (e'.symm a) 0)
        (fun a => strandHeight (Γ 1) d' Θ' (e'.symm a) 0) k)).1 =
      (e.symm (slotPerm (fun a => strandRadius (Γ 0) d Θ (e.symm a) 0)
        (fun a => strandHeight (Γ 0) d Θ (e.symm a) 0) (BraidGroup.toPerm (m + 1) c k))).1 := by
  -- the family is extended to all parameters by clamping
  set κ : ℝ → ℝ := fun u => max 0 (min u 1) with hκdef
  have hκ : Continuous κ := continuous_const.max (continuous_id.min continuous_const)
  have hκmem : ∀ u, κ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hκid : ∀ u ∈ Icc (0 : ℝ) 1, κ u = u := fun u hu => by
    simp only [hκdef]
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hκ0 : κ 0 = 0 := hκid 0 ⟨le_rfl, zero_le_one⟩
  have hκ1 : κ 1 = 1 := hκid 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨n, Φ, hΦc, hΦ⟩ := exists_isAngle_family (Γ := fun u => Γ (κ u))
    (fun c => (hΓ c).comp ((hκ.comp continuous_fst).prodMk continuous_snd))
    (fun u => hw _ (hκmem u))
  have h0 : IsAngle (Γ 0) n fun c => Φ c 0 := by
    have := hΦ 0
    rwa [hκ0] at this
  have h1 : IsAngle (Γ 1) n fun c => Φ c 1 := by
    have := hΦ 1
    rwa [hκ1] at this
  obtain rfl : d = n := hΘ.winding_unique h0
  obtain rfl : d = d' := h1.winding_unique hΘ'
  have hw0 := hw 0 ⟨le_rfl, zero_le_one⟩
  have hw1 := hw 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨σ, hσ1, hσ⟩ := hΘ.exists_perm_strand h0 hw0.periodic
  obtain ⟨σ', hσ'1, hσ'⟩ := hΘ'.exists_perm_strand h1 hw1.periodic
  -- the loops of configurations of the family
  set R : ℝ → Fin (m + 1) → ℝ → ℝ :=
    fun u a θ => strandRadius (Γ (κ u)) d (fun c => Φ c u) (e.symm a) θ with hR
  set Z : ℝ → Fin (m + 1) → ℝ → ℝ :=
    fun u a θ => strandHeight (Γ (κ u)) d (fun c => Φ c u) (e.symm a) θ with hZ
  have hpt : ∀ a : Fin (m + 1), Continuous fun p : ℝ × ℝ =>
      Γ (κ p.1) (e.symm a).1 (strandParam d (fun c => Φ c p.1) (e.symm a) p.2) := fun a =>
    (hΓ (e.symm a).1).comp ((hκ.comp continuous_fst).prodMk
      (continuous_strandParam_family hΦc hΦ (e.symm a)))
  -- the first and the last loop are the given ones, renumbered
  set τ : Equiv.Perm (Fin (m + 1)) := e.symm.trans (σ.trans e) with hτ
  set τ' : Equiv.Perm (Fin (m + 1)) := e.symm.trans (σ'.trans e') with hτ'
  have hR0 : R 0 = fun a => strandRadius (Γ 0) d Θ (e.symm (τ a)) := by
    funext a θ
    simp only [hR, hκ0, hτ, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (hσ _ θ).1
  have hZ0 : Z 0 = fun a => strandHeight (Γ 0) d Θ (e.symm (τ a)) := by
    funext a θ
    simp only [hZ, hκ0, hτ, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (hσ _ θ).2
  have hR1 : R 1 = fun a => strandRadius (Γ 1) d Θ' (e'.symm (τ' a)) := by
    funext a θ
    simp only [hR, hκ1, hτ', Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (hσ' _ θ).1
  have hZ1 : Z 1 = fun a => strandHeight (Γ 1) d Θ' (e'.symm (τ' a)) := by
    funext a θ
    simp only [hZ, hκ1, hτ', Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (hσ' _ θ).2
  obtain ⟨c, hc, hcperm⟩ := @Holonomy.slotConj_of_family m R Z
    (e.symm.trans ((Equiv.sigmaCongrRight fun c => finRotate (d c)).trans e))
    (fun a => continuous_axisDist.comp (hpt a))
    (fun a => (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hpt a))
    (fun u _ θ _ a b hab => by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hab (e.symm.injective
        ((hΦ u).strand_injective (hw _ (hκmem u)).injective θ hcon.1 hcon.2)))
    (fun u _ a => by
      have h2 := (hΦ u).strandRadius_add_two_pi (hw _ (hκmem u)).periodic (e.symm a) 0
      rw [zero_add] at h2
      simp only [hR, h2, Equiv.trans_apply, Equiv.symm_apply_apply])
    (fun u _ a => by
      have h2 := (hΦ u).strandHeight_add_two_pi (hw _ (hκmem u)).periodic (e.symm a) 0
      rw [zero_add] at h2
      simp only [hZ, h2, Equiv.trans_apply, Equiv.symm_apply_apply])
    g g' (by rw [hR0, hZ0]; exact hg.relabel τ) (by rw [hR1, hZ1]; exact hg'.relabel τ')
  refine ⟨c, hc, fun k => ?_⟩
  -- the slots of the first configurations of the first and of the last loop
  have hpat : ∀ {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)} {Ψ : C → ℝ → ℝ}
      (f : (Σ c, Fin (d c)) ≃ Fin (m + 1)), IsAngle γ d Ψ → IsWinding γ →
      SamePattern (fun a => strandRadius γ d Ψ (f.symm a) 0)
        (fun a => strandHeight γ d Ψ (f.symm a) 0)
        (fun a => strandRadius γ d Ψ (f.symm a) 0) (fun a => strandHeight γ d Ψ (f.symm a) 0) := by
    intro γ Ψ f hΨ hγ a b hab
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have hr := mul_self_eq_zero.1 (le_antisymm hcon.1 (mul_self_nonneg _))
    have hz := mul_self_eq_zero.1 (le_antisymm hcon.2 (mul_self_nonneg _))
    exact hab (f.symm.injective
      (hΨ.strand_injective hγ.injective 0 (sub_eq_zero.1 hr) (sub_eq_zero.1 hz)))
  have hs0 : slotPerm (fun a => R 0 a 0) (fun a => Z 0 a 0) =
      τ⁻¹ * slotPerm (fun a => strandRadius (Γ 0) d Θ (e.symm a) 0)
        (fun a => strandHeight (Γ 0) d Θ (e.symm a) 0) := by
    rw [hR0, hZ0]
    exact slotPerm_relabel (hpat e hΘ hw0) τ
  have hs1 : slotPerm (fun a => R 1 a 0) (fun a => Z 1 a 0) =
      τ'⁻¹ * slotPerm (fun a => strandRadius (Γ 1) d Θ' (e'.symm a) 0)
        (fun a => strandHeight (Γ 1) d Θ' (e'.symm a) 0) := by
    rw [hR1, hZ1]
    exact slotPerm_relabel (hpat e' hΘ' hw1) τ'
  rw [hcperm, hs0, hs1]
  set b := slotPerm (fun a => strandRadius (Γ 1) d Θ' (e'.symm a) 0)
    (fun a => strandHeight (Γ 1) d Θ' (e'.symm a) 0) k with hb
  have hb' : e'.symm b = σ' (e.symm (τ'⁻¹ b)) := by
    have h2 : τ' (τ'⁻¹ b) = b := by simp
    rw [← h2]
    simp [hτ']
  have hrhs : (slotPerm (fun a => strandRadius (Γ 0) d Θ (e.symm a) 0)
      (fun a => strandHeight (Γ 0) d Θ (e.symm a) 0))
        (((τ⁻¹ * slotPerm (fun a => strandRadius (Γ 0) d Θ (e.symm a) 0)
          (fun a => strandHeight (Γ 0) d Θ (e.symm a) 0))⁻¹ *
            (τ'⁻¹ * slotPerm (fun a => strandRadius (Γ 1) d Θ' (e'.symm a) 0)
              (fun a => strandHeight (Γ 1) d Θ' (e'.symm a) 0))) k) = τ (τ'⁻¹ b) := by
    simp [hb, mul_inv_rev]
  rw [hrhs, hb', hσ'1]
  simp only [hτ, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hσ1]

/-- **The holonomies of the two ends of a continuous family of winding systems are conjugate.**
Let `Γ u`, for `u` in the unit interval, be a continuous family of systems of closed curves that
wind around the vertical axis. The strands of `Γ 0` and of `Γ 1`, taken with respect to any
angles and numbered in any way by `0, …, m`, are paths of configurations; if `g` and `g'` are
their holonomies over a full turn, then `g` and `g'` are conjugate in the braid group. -/
theorem isConj_of_winding_family {m : ℕ} {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2)
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u))
    {d d' : C → ℕ} {Θ Θ' : C → ℝ → ℝ} (hΘ : IsAngle (Γ 0) d Θ) (hΘ' : IsAngle (Γ 1) d' Θ')
    (e : (Σ c, Fin (d c)) ≃ Fin (m + 1)) (e' : (Σ c, Fin (d' c)) ≃ Fin (m + 1))
    {g g' : BraidGroup (m + 1)}
    (hg : Holonomy (fun a => strandRadius (Γ 0) d Θ (e.symm a))
      (fun a => strandHeight (Γ 0) d Θ (e.symm a)) 0 (2 * π) g)
    (hg' : Holonomy (fun a => strandRadius (Γ 1) d' Θ' (e'.symm a))
      (fun a => strandHeight (Γ 1) d' Θ' (e'.symm a)) 0 (2 * π) g') :
    IsConj g g' := by
  obtain ⟨c, hc, -⟩ := exists_conj_of_winding_family hΓ hw hΘ hΘ' e e' hg hg'
  rw [isConj_iff]
  exact ⟨c⁻¹, by rw [hc, inv_inv]⟩

/-! ### The braid of a winding system -/

/-- The braid `g` on `m + 1` strands is the holonomy of the system of curves `γ`, which winds
around the vertical axis: for some angle of `γ` and some numbering of the strands by
`0, …, m`, the holonomy over a full turn of the path of configurations formed by the strands is
`g`. -/
def IsHolonomyOf {m : ℕ} (γ : C → ℝ → EuclideanSpace ℝ (Fin 3)) (g : BraidGroup (m + 1)) : Prop :=
  ∃ (d : C → ℕ) (Θ : C → ℝ → ℝ) (e : (Σ c, Fin (d c)) ≃ Fin (m + 1)), IsAngle γ d Θ ∧
    Holonomy (fun a => strandRadius γ d Θ (e.symm a)) (fun a => strandHeight γ d Θ (e.symm a))
      0 (2 * π) g

/-- **The holonomy does not depend on the parametrisation of the curves.** -/
theorem IsHolonomyOf.comp {m : ℕ} {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)}
    {g : BraidGroup (m + 1)} (h : IsHolonomyOf γ g) {φ : C → ℝ → ℝ}
    (hφc : ∀ c, Continuous (φ c)) (hφm : ∀ c, StrictMono (φ c))
    (hφ : ∀ c t, φ c (t + 2 * π) = φ c t + 2 * π) : IsHolonomyOf (fun c t => γ c (φ c t)) g := by
  obtain ⟨d, Θ, e, hΘ, hg⟩ := h
  refine ⟨d, fun c t => Θ c (φ c t), e, hΘ.comp hφc hφm hφ, ?_⟩
  rw [hΘ.strandRadius_comp hφc hφm hφ, hΘ.strandHeight_comp hφc hφm hφ]
  exact hg

/-- The holonomy does not change when the parameters of the curves are translated. -/
theorem IsHolonomyOf.comp_add_const {m : ℕ} {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)}
    {g : BraidGroup (m + 1)} (h : IsHolonomyOf γ g) (a : C → ℝ) :
    IsHolonomyOf (fun c t => γ c (t + a c)) g :=
  h.comp (fun c => continuous_id.add continuous_const)
    (fun c _ _ hst => (add_lt_add_iff_right (a c)).2 hst) (fun c t => by ring)

/-- **The holonomies of the two ends of a continuous family of winding systems are conjugate.**
Let `Γ u`, for `u` in the unit interval, be a continuous family of systems of closed curves that
wind around the vertical axis. If `g` is the holonomy of `Γ 0` and `g'` is the holonomy of `Γ 1`,
then `g` and `g'` are conjugate in the braid group. -/
theorem IsHolonomyOf.isConj_of_family {m : ℕ} {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2)
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u)) {g g' : BraidGroup (m + 1)}
    (hg : IsHolonomyOf (Γ 0) g) (hg' : IsHolonomyOf (Γ 1) g') : IsConj g g' := by
  obtain ⟨d, Θ, e, hΘ, hg⟩ := hg
  obtain ⟨d', Θ', e', hΘ', hg'⟩ := hg'
  exact isConj_of_winding_family hΓ hw hΘ hΘ' e e' hg hg'

end Braid
