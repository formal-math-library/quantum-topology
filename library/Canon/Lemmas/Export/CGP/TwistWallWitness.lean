/-
Examples and first properties of the twist wall, of the twists inside it and of bundles near it.
-/
import Canon.Export.CGP.TwistWall
import Canon.Lemmas.RibbonGraph.InManifold
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Examples at the twist wall

The full twists fix what is outside the cylinder, above and below, they compose as the integers,
and one twist turns a point of the middle plane by a half turn and starts towards the second
axis.  Off the wall they are smooth bijections, and one twist cannot be continued over it.  The
empty graph is the bundle without strands.

## Main results

* `Export.wallTwist_wallTwist`: twists compose as the integers.
* `Export.wallTwist_one_middle`, `Export.wallTwist_one_pos`: the value and the direction.
* `Export.contDiffOn_wallTwist`, `Export.bijOn_wallTwist`, `Export.not_continuousAt_wallTwist`: the
  twists are diffeomorphisms of the complement of the wall only.
* `Export.isStraightBundle_void_iff`: the empty graph is a bundle only without strands.
* `Export.isUnionWithLink_zero_iff`: the union with the empty link is the graph itself.
-/

open CategoryTheory MonoidalCategory Set
open Filter
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace Export

/-- The point `(1, 0, 0)` is on the wall. -/
theorem mem_twistWall_unit : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ twistWall := by
  simp [twistWall]

/-- The ends of the wall belong to it. -/
theorem mem_twistWall_top : (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∈ twistWall := by
  simp [twistWall]

/-- The vertical axis misses the wall. -/
theorem axis_not_mem_twistWall (z : ℝ) : (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) ∉ twistWall := by
  simp [twistWall]

/-- A twist moves no point outside the open cylinder. -/
theorem wallTwist_of_one_le (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 1 ≤ p 0 ^ 2 + p 1 ^ 2) : wallTwist k p = p :=
  if_neg hp.not_gt

/-- Below the height `-1` a twist is the identity. -/
theorem wallTwist_of_le_neg_one (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 ≤ -1) :
    wallTwist k p = p := by
  have h : Real.smoothTransition ((p 2 + 1) / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold wallTwist
  split_ifs
  · ext i
    fin_cases i <;> simp [h]
  · rfl

/-- Above the height `1` a twist is the identity. -/
theorem wallTwist_of_one_le_height (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 ≤ p 2) :
    wallTwist k p = p := by
  have h : Real.smoothTransition ((p 2 + 1) / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hc : Real.cos (2 * Real.pi * k) = 1 := by
    rw [mul_comm]
    exact Real.cos_int_mul_two_pi k
  have hs : Real.sin (2 * Real.pi * k) = 0 := by
    rw [show 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  unfold wallTwist
  split_ifs
  · ext i
    fin_cases i <;> simp [h, hc, hs]
  · rfl

/-- No twist is the identity. -/
theorem wallTwist_zero (p : EuclideanSpace ℝ (Fin 3)) : wallTwist 0 p = p := by
  unfold wallTwist
  split_ifs
  · ext i
    fin_cases i <;> simp
  · rfl

/-- A twist keeps heights. -/
theorem wallTwist_height (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : wallTwist k p 2 = p 2 := by
  unfold wallTwist
  split_ifs <;> simp

/-- A twist keeps the distance from the vertical axis. -/
theorem wallTwist_radius (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    wallTwist k p 0 ^ 2 + wallTwist k p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  unfold wallTwist
  split_ifs
  · set a := 2 * Real.pi * k * Real.smoothTransition ((p 2 + 1) / 2)
    simp
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq a
  · rfl

/-- Twists compose as the integers. -/
theorem wallTwist_wallTwist (k m : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    wallTwist k (wallTwist m p) = wallTwist (k + m) p := by
  by_cases hp : p 0 ^ 2 + p 1 ^ 2 < 1
  · have hr := wallTwist_radius m p
    have h0 : wallTwist m p 2 = p 2 := wallTwist_height m p
    have he : ∀ j : ℤ, ∀ q : EuclideanSpace ℝ (Fin 3), q 0 ^ 2 + q 1 ^ 2 < 1 →
        wallTwist j q =
          !₂[Real.cos (2 * Real.pi * j * Real.smoothTransition ((q 2 + 1) / 2)) * q 0 -
              Real.sin (2 * Real.pi * j * Real.smoothTransition ((q 2 + 1) / 2)) * q 1,
            Real.sin (2 * Real.pi * j * Real.smoothTransition ((q 2 + 1) / 2)) * q 0 +
              Real.cos (2 * Real.pi * j * Real.smoothTransition ((q 2 + 1) / 2)) * q 1, q 2] :=
      fun j q hq => if_pos hq
    rw [he k _ (hr.symm ▸ hp), he (k + m) p hp, h0, he m p hp]
    ext i
    fin_cases i <;>
      simp [mul_add, add_mul, Real.cos_add, Real.sin_add] <;> ring
  · rw [wallTwist_of_one_le m (not_lt.1 hp), wallTwist_of_one_le k (not_lt.1 hp),
      wallTwist_of_one_le (k + m) (not_lt.1 hp)]

/-- One twist makes a half turn in the middle plane. -/
theorem wallTwist_one_middle :
    wallTwist 1 !₂[1 / 2, 0, 0] = (!₂[-(1 / 2), 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
  have h : Real.smoothTransition (2⁻¹ : ℝ) = 2⁻¹ := by
    have hpos := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.smoothTransition, show (2⁻¹ : ℝ) = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  have h2 : 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi := by ring
  unfold wallTwist
  rw [if_pos (by simp; norm_num)]
  ext i
  fin_cases i <;> simp [h, h2]

/-- A positive twist starts from the first axis towards the second. -/
theorem wallTwist_one_pos : 0 < wallTwist 1 !₂[1 / 2, 0, -(1 / 2)] 1 := by
  set τ := Real.smoothTransition ((-(1 / 2) + 1) / 2) with hτ
  have hlt : τ < 1 / 2 := by
    have h1 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
    have h3 : expNegInvGlue (1 / 4) < expNegInvGlue (3 / 4) := by
      unfold expNegInvGlue
      norm_num
    rw [hτ, Real.smoothTransition, show (-(1 / 2 : ℝ) + 1) / 2 = 1 / 4 by norm_num,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, div_lt_iff₀ (by linarith)]
    linarith
  have hpos : 0 < τ := Real.smoothTransition.pos_of_pos (by norm_num)
  have hs : 0 < Real.sin (2 * Real.pi * τ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hτ' : Real.smoothTransition ((-2⁻¹ + 1) / 2) = τ := by
    rw [hτ]
    norm_num
  unfold wallTwist
  rw [if_pos (by simp; norm_num)]
  simp [hτ']
  positivity

/-- A twist is smooth off the wall. -/
theorem contDiffOn_wallTwist (k : ℤ) : ContDiffOn ℝ ∞ (wallTwist k) twistWallᶜ := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  set q : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => p 0 ^ 2 + p 1 ^ 2
  have hq : Continuous q := by fun_prop
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
  rcases lt_trichotomy (q p) 1 with h | h | h
  · refine ContDiffAt.congr_of_eventuallyEq (ContDiff.contDiffAt ?_)
      (((isOpen_lt hq continuous_const).eventually_mem h).mono fun y hy => if_pos hy)
    refine contDiff_euclidean.2 fun i => ?_
    have hs := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
    fin_cases i <;> simp <;> fun_prop
  · have hz : 1 < |p 2| := lt_of_not_ge fun hz => hp ⟨h, hz⟩
    have hev : ∀ᶠ y in 𝓝 p, wallTwist k y = id y := by
      rcases lt_abs.1 hz with hz | hz
      · exact ((isOpen_lt continuous_const h2).eventually_mem hz).mono
          fun y hy => wallTwist_of_one_le_height k hy.le
      · exact ((isOpen_lt h2 continuous_const).eventually_mem (show p 2 < -1 by linarith)).mono
          fun y hy => wallTwist_of_le_neg_one k hy.le
    exact contDiff_id.contDiffAt.congr_of_eventuallyEq hev
  · exact contDiff_id.contDiffAt.congr_of_eventuallyEq
      (((isOpen_lt continuous_const hq).eventually_mem h).mono
        fun y hy => wallTwist_of_one_le k hy.le)

/-- A twist takes the complement of the wall onto itself. -/
theorem bijOn_wallTwist (k : ℤ) : BijOn (wallTwist k) twistWallᶜ twistWallᶜ := by
  have hmaps : ∀ j, MapsTo (wallTwist j) twistWallᶜ twistWallᶜ := fun j p hp h => hp
    ⟨(wallTwist_radius j p).symm.trans h.1, by simpa [wallTwist_height] using h.2⟩
  refine InvOn.bijOn (f' := wallTwist (-k)) ⟨fun p _ => ?_, fun p _ => ?_⟩ (hmaps k) (hmaps (-k))
  · rw [wallTwist_wallTwist, neg_add_cancel, wallTwist_zero]
  · rw [wallTwist_wallTwist, add_neg_cancel, wallTwist_zero]

/-- One twist cannot be continued over the wall. -/
theorem not_continuousAt_wallTwist :
    ¬ ContinuousAt (wallTwist 1) (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
  intro h
  have hc : Continuous fun t : ℝ => (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  have h1 : Tendsto (fun t : ℝ => wallTwist 1 !₂[t, 0, 0] 0) (𝓝[<] 1) (𝓝 1) := by
    have := ((EuclideanSpace.proj (0 : Fin 3)).continuous.continuousAt.comp
      (h.comp (f := fun t : ℝ => (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3))) (x := 1)
        hc.continuousAt)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa [Function.comp_def, wallTwist_of_one_le] using this
  have hhalf : Real.smoothTransition ((0 + 1) / 2) = 1 / 2 := by
    have hpos := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.smoothTransition, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  have h2 : Tendsto (fun t : ℝ => wallTwist 1 !₂[t, 0, 0] 0) (𝓝[<] 1) (𝓝 (-1)) := by
    refine ((continuous_neg.tendsto 1).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    unfold wallTwist
    rw [if_pos (by simpa using abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)]
    have e : 2 * Real.pi * ((1 : ℤ) : ℝ) * Real.smoothTransition ((0 + 1) / 2) = Real.pi := by
      rw [hhalf]
      push_cast
      ring
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e ⊢
    rw [e]
    simp
  exact absurd (tendsto_nhds_unique h1 h2) (by norm_num)

/-- The lane of a single strand is the axis. -/
theorem bundleLane_single (σ : ℝ) : bundleLane σ 1 0 = 0 := by
  simp [bundleLane]
  right
  norm_num

section Graphs

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The empty graph is its own image under every map. -/
theorem isImageUnder_void (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsImageUnder f (InManifold.void (C := C) (Manifold.Orientation.euclidean 3))
      (InManifold.void (Manifold.Orientation.euclidean 3)) :=
  ⟨(image_empty _).symm, (image_empty _).symm⟩

/-- The empty graph is a straight bundle exactly without strands, in a cylinder with a point in
its height interval. -/
theorem isStraightBundle_void_iff (s : List (C × Bool)) (D : Set (ℝ × ℝ)) (σ : ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    IsStraightBundle (InManifold.void (C := C) (Manifold.Orientation.euclidean 3)) s D σ a b ↔
      s = [] := by
  constructor
  · rintro ⟨-, h, -⟩
    by_contra hs
    obtain ⟨z, hz, -⟩ := h ⟨0, List.length_pos_iff.2 hs⟩ a ⟨le_rfl, hab⟩
    exact hz.elim
  · rintro rfl
    exact ⟨fun z hz => hz.elim, fun j => absurd j.2 (by simp), fun w hw => hw.elim⟩

/-- The union with a link without components is the graph itself. -/
theorem isUnionWithLink_zero_iff (T U : InManifold C (Manifold.Orientation.euclidean 3))
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0) (c : Fin 0 → C) :
    IsUnionWithLink T L c U ↔ U.strands = T.strands ∧ U.coupons = T.coupons := by
  constructor
  · rintro ⟨-, hc, hs⟩
    refine ⟨hs.trans (union_eq_left.2 ?_), hc⟩
    rintro z ⟨i, -⟩
    exact i.elim0
  · rintro ⟨hs, hc⟩
    refine ⟨fun i => i.elim0, hc, hs.trans (union_eq_left.2 ?_).symm⟩
    rintro z ⟨i, -⟩
    exact i.elim0

end Graphs

end Export

end
