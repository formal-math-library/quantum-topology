/-
Changes of crossings in two diagrams of one link can be made in one diagram.
-/
import Canon.Lemmas.Checks.Splitting.OppositeResolutions
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Knot.AmbientEquivalence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Two diagrams of one link

Some crossings are chosen in each of two plane diagrams of one link.  An orientation preserving
diffeomorphism of `ℝ³` carries a link over the first diagram to a link over the second, and nothing
over small discs about the chosen crossings of the first diagram to something over such discs of
the second.  The heights over these discs are multiplied by factors with a parameter for each
chosen crossing.  If all parameters are positive this gives the link itself, and a crossing changes
when its parameter becomes negative.  At parameter zero the curves have transversal double points,
and the two opposite resolutions are the links of the two diagrams with the chosen crossings
changed.  Hence these two links have diagrams that differ only at crossings that come from the
chosen ones.

## Main results

* `Checks.SplittingNumber.TwoDiagrams`: two diagrams of one link with chosen crossings.
* `Checks.SplittingNumber.TwoDiagrams.exists_switch`: the links of the two diagrams with the chosen
  crossings changed have diagrams that differ by changes of crossings.
-/

open scoped Manifold ContDiff Topology
open Diagram Knot

namespace Checks.SplittingNumber

variable {n k : ℕ}

/-- The point of `ℝ³` over the same point of the plane whose height is `r` times that of `y`. -/
noncomputable def scale (r : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  y + ((r - 1) * y 2) • EuclideanSpace.single 2 1

/-- The height of the rescaled point. -/
@[simp] theorem scale_apply_two (r : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (scale r y) 2 = r * y 2 := by
  simp [scale]
  ring

/-- Rescaling the height does not change the point of the plane below. -/
@[simp] theorem vertProj_scale (r : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    vertProj (scale r y) = vertProj y := by
  ext i
  fin_cases i <;> simp [scale, vertProj]

/-- The factor one changes nothing. -/
@[simp] theorem scale_one (y : EuclideanSpace ℝ (Fin 3)) : scale 1 y = y := by
  simp [scale]

/-- Rescaling twice multiplies the factors. -/
theorem scale_scale (r s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    scale r (scale s y) = scale (r * s) y :=
  eq_of_vertProj_eq_of_apply_two_eq (by simp) (by simp [mul_assoc])

/-- The rescaled point depends smoothly on the factor and the point. -/
theorem contDiff_scale : ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => scale x.1 x.2 := by
  have h : ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => x.2 2 :=
    (RegularProjection.coord 2).contDiff.comp contDiff_snd
  exact contDiff_snd.add (((contDiff_fst.sub contDiff_const).mul h).smul contDiff_const)

/-- The height of the rescaled point changes with the factor at the rate of the height. -/
theorem hasDerivAt_scale (r : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r => scale r y) (y 2 • EuclideanSpace.single 2 1) r := by
  have h := ((((hasDerivAt_id r).sub_const 1).mul_const (y 2)).smul_const
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))).const_add y
  simpa [scale] using h

/-- Two vectors with linearly independent projections and a vertical vector are linearly
independent. -/
theorem linearIndependent_of_vertProj {v w : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    (h : LinearIndependent ℝ ![vertProj v, vertProj w]) (hc : c ≠ 0) :
    LinearIndependent ℝ ![v, w, c • EuclideanSpace.single 2 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hg
  have h1 := congrArg vertProjL hg
  have h2 : vertProjL (EuclideanSpace.single 2 1) = 0 := by
    rw [vertProjL_apply]
    ext i
    fin_cases i <;> simp [vertProj]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h2, smul_zero, smul_zero, add_zero,
    map_zero] at h1
  obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 h _ _ h1
  rw [h3, h4, zero_smul, zero_smul, zero_add, zero_add, smul_smul] at hg
  have h5 : g 2 = 0 := by
    have h6 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hg
    simpa [hc] using h6
  intro i
  fin_cases i
  · exact h3
  · exact h4
  · exact h5

/-- Two plane diagrams of one link with some of their crossings: a link over the first diagram, an
orientation preserving diffeomorphism of `ℝ³` that carries it to a link over the second diagram,
and `k` crossings `point l` of the diagrams `diagram (side l)`, with the parameters `branch l` of
their two branches.  Discs of the same radius about these points contain no other crossings, and
the diffeomorphism carries no point over a disc of the first diagram, of height at most `bound`,
over a disc of the second diagram. -/
structure TwoDiagrams (n k : ℕ) where
  /-- The first diagram is `diagram true`, the second `diagram false`. -/
  diagram : Bool → PlaneDiagram n
  /-- A link over the first diagram. -/
  link : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n
  /-- A diffeomorphism from the first link to the second. -/
  diffeo : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3)
  /-- The diffeomorphism preserves the orientation. -/
  det_pos : ∀ x, 0 < (fderiv ℝ diffeo x).det
  /-- The first link lies over the first diagram. -/
  isProjectionOf_link : (diagram true).IsProjectionOf link
  /-- The second link lies over the second diagram. -/
  isProjectionOf_map : (diagram false).IsProjectionOf (link.mapDiffeo diffeo)
  /-- The diagram of a chosen crossing. -/
  side : Fin k → Bool
  /-- The chosen crossings. -/
  point : Fin k → EuclideanSpace ℝ (Fin 2)
  /-- The parameters of the two branches. -/
  branch : Fin k → Bool → Fin n × ℝ
  /-- The branches pass through the crossing. -/
  branch_apply : ∀ l b, diagram (side l) (branch l b).1 (branch l b).2 = point l
  /-- The two branches are different. -/
  not_sameParam : ∀ l, ¬ SameParam (branch l true).1 (branch l false).1 (branch l true).2
    (branch l false).2
  /-- The chosen crossings of one diagram are different. -/
  point_injective : ∀ l l', side l = side l' → point l = point l' → l = l'
  /-- The radius of the discs. -/
  radius : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- No other crossing lies in a disc. -/
  le_dist : ∀ l, ∀ c ∈ (diagram (side l)).crossings, c ≠ point l → radius ≤ dist c (point l)
  /-- The bound for the heights. -/
  bound : ℝ
  /-- The first link lies far below the bound. -/
  height_le : ∀ i t, (1 + 2 * k) * |link i t 2| ≤ bound
  /-- Nothing over a disc of the first diagram is carried over a disc of the second one. -/
  separated : ∀ l l', side l = true → side l' = false → ∀ y : EuclideanSpace ℝ (Fin 3),
    |y 2| ≤ bound → dist (vertProj y) (point l) ≤ radius →
      radius < dist (vertProj (diffeo y)) (point l')

namespace TwoDiagrams

variable (T : TwoDiagrams n k)

/-- The bump function of a chosen crossing. -/
noncomputable def window (l : Fin k) : ContDiffBump (T.point l) :=
  ⟨T.radius / 2, T.radius, half_pos T.radius_pos, half_lt_self T.radius_pos⟩

/-- The factor by which the heights over the first or the second plane are multiplied: it is `u l`
at the `l`-th chosen crossing and `1` away from the discs. -/
noncomputable def factor (s : Bool) (u : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ∑ l, if T.side l = s then (1 - u l) * T.window l x else 0

/-- The factor depends smoothly on the coordinates and on the point of the plane. -/
theorem contDiff_factor (s : Bool) : ContDiff ℝ ∞
    fun w : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 2) => T.factor s w.1 w.2 := by
  refine contDiff_const.sub (ContDiff.sum fun l _ => ?_)
  split_ifs
  · exact (contDiff_const.sub ((contDiff_apply ℝ ℝ l).comp contDiff_fst)).mul
      ((T.window l).contDiff.comp contDiff_snd)
  · exact contDiff_const

/-- The bump function of a chosen crossing vanishes outside its disc. -/
theorem window_eq_zero {l : Fin k} {x : EuclideanSpace ℝ (Fin 2)}
    (h : T.radius ≤ dist x (T.point l)) : T.window l x = 0 :=
  (T.window l).zero_of_le_dist h

/-- The bump function of a chosen crossing is one at the crossing. -/
theorem window_point (l : Fin k) : T.window l (T.point l) = 1 :=
  (T.window l).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos T.radius_pos).le)

/-- The factor is one outside the discs. -/
theorem factor_eq_one {s : Bool} {x : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ l, T.side l = s → T.radius ≤ dist x (T.point l)) (u : Fin k → ℝ) :
    T.factor s u x = 1 := by
  unfold factor
  rw [Finset.sum_eq_zero, sub_zero]
  intro l _
  split_ifs with hl
  · rw [T.window_eq_zero (h l hl), mul_zero]
  · rfl

/-- The chosen points are crossings of their diagrams. -/
theorem point_mem_crossings (l : Fin k) : T.point l ∈ (T.diagram (T.side l)).crossings := by
  rw [← T.branch_apply l true]
  exact (T.diagram _).mem_crossings ((T.branch_apply l true).trans (T.branch_apply l false).symm)
    (T.not_sameParam l)

/-- At a chosen crossing the factor is the coordinate of this crossing. -/
theorem factor_point (l : Fin k) (u : Fin k → ℝ) : T.factor (T.side l) u (T.point l) = u l := by
  unfold factor
  rw [Finset.sum_eq_single l]
  · rw [if_pos rfl, window_point]
    ring
  · intro l' _ hl'
    split_ifs with h
    · rw [T.window_eq_zero, mul_zero]
      refine T.le_dist l' _ (h ▸ T.point_mem_crossings l) fun h' => hl' ?_
      exact (T.point_injective l l' h.symm h').symm
    · rfl
  · exact fun h => absurd (Finset.mem_univ l) h

/-- At a crossing of the diagram the factor vanishes only if it is a chosen crossing whose
coordinate is zero. -/
theorem exists_of_factor_eq_zero {s : Bool} {u : Fin k → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (T.diagram s).crossings) (h : T.factor s u x = 0) :
    ∃ l, T.side l = s ∧ T.point l = x ∧ u l = 0 := by
  by_cases h1 : ∃ l, T.side l = s ∧ T.point l = x
  · obtain ⟨l, rfl, rfl⟩ := h1
    exact ⟨l, rfl, rfl, by rw [← T.factor_point l u, h]⟩
  · rw [T.factor_eq_one fun l hl => ?_] at h
    · exact absurd h one_ne_zero
    · subst hl
      exact T.le_dist l x hx fun h2 => h1 ⟨l, rfl, h2.symm⟩

/-- For coordinates between `-1` and `1` the factor is bounded. -/
theorem abs_factor_le (s : Bool) {u : Fin k → ℝ} (hu : ∀ l, |u l| ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) : |T.factor s u x| ≤ 1 + 2 * k := by
  have h1 : |∑ l, if T.side l = s then (1 - u l) * T.window l x else 0| ≤ ∑ _l : Fin k, 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    split_ifs
    · rw [abs_mul, abs_of_nonneg ((T.window l).nonneg : 0 ≤ T.window l x)]
      have h2 := abs_le.1 (hu l)
      have h3 : |1 - u l| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      calc |1 - u l| * T.window l x ≤ 2 * 1 :=
            mul_le_mul h3 (T.window l).le_one (T.window l).nonneg zero_le_two
        _ = 2 := mul_one 2
    · simp
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  linarith

/-- Two different parameters of a chosen crossing are those of its two branches. -/
theorem exists_branch {l : Fin k} {i j : Fin n} {s t : ℝ}
    (hi : T.diagram (T.side l) i s = T.point l) (hj : T.diagram (T.side l) j t = T.point l)
    (hst : ¬ SameParam i j s t) :
    ∃ b, SameParam i (T.branch l b).1 s (T.branch l b).2 ∧
      SameParam j (T.branch l !b).1 t (T.branch l !b).2 := by
  have h1 : ∀ b, SameParam i (T.branch l b).1 s (T.branch l b).2 ∨
      SameParam j (T.branch l b).1 t (T.branch l b).2 := fun b =>
    ((T.diagram (T.side l)).sameParam_or_sameParam (hi.trans hj.symm)
      ((T.branch_apply l b).trans hi.symm) hst).imp SameParam.symm SameParam.symm
  rcases h1 true with h2 | h2
  · exact ⟨true, h2, (h1 false).resolve_left fun h3 => T.not_sameParam l (h2.symm.trans h3)⟩
  · exact ⟨false, (h1 false).resolve_right fun h3 => T.not_sameParam l (h2.symm.trans h3), h2⟩

/-- The first link with the heights over the first plane rescaled. -/
noncomputable def lower (u : Fin k → ℝ) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  scale (T.factor true u (T.diagram true i t)) (T.link i t)

/-- The family of closed curves: the heights are rescaled over the first plane, the curve is carried
to the second link by the diffeomorphism, and the heights are rescaled over the second plane. -/
noncomputable def family (u : Fin k → ℝ) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  scale (T.factor false u (vertProj (T.diffeo (T.lower u i t)))) (T.diffeo (T.lower u i t))

/-- The rescaled first link lies over the curves of the first diagram. -/
theorem vertProj_lower (u : Fin k → ℝ) (i : Fin n) (t : ℝ) :
    vertProj (T.lower u i t) = T.diagram true i t := by
  rw [lower, vertProj_scale]
  exact (T.isProjectionOf_link.1 i t).symm

/-- The second rescaling does not change the point of the second plane. -/
theorem vertProj_family (u : Fin k → ℝ) (i : Fin n) (t : ℝ) :
    vertProj (T.family u i t) = vertProj (T.diffeo (T.lower u i t)) :=
  vertProj_scale _ _

/-- The image of the first link lies over the curves of the second diagram. -/
theorem vertProj_diffeo_link (i : Fin n) (t : ℝ) :
    vertProj (T.diffeo (T.link i t)) = T.diagram false i t :=
  (T.isProjectionOf_map.1 i t).symm

/-- The rescaled first link stays below the bound for the heights. -/
theorem abs_lower_le {u : Fin k → ℝ} (hu : ∀ l, |u l| ≤ 1) (i : Fin n) (t : ℝ) :
    |T.lower u i t 2| ≤ T.bound := by
  rw [lower, scale_apply_two, abs_mul]
  exact (mul_le_mul_of_nonneg_right (T.abs_factor_le true hu _) (abs_nonneg _)).trans
    (T.height_le i t)

/-- Outside the discs of the first diagram the first link is not changed. -/
theorem lower_eq_link {i : Fin n} {t : ℝ}
    (h : ∀ l, T.side l = true → T.radius < dist (T.diagram true i t) (T.point l))
    (u : Fin k → ℝ) : T.lower u i t = T.link i t := by
  rw [lower, T.factor_eq_one fun l hl => (h l hl).le, scale_one]

/-- A point of the family over a disc of the second diagram comes from a point of the first link
that lies over no disc of the first diagram. -/
theorem lt_dist_of_near {u : Fin k → ℝ} (hu : ∀ l, |u l| ≤ 1) {i : Fin n} {t : ℝ} {l' : Fin k}
    (hl' : T.side l' = false)
    (h : dist (vertProj (T.diffeo (T.lower u i t))) (T.point l') ≤ T.radius) (l : Fin k)
    (hl : T.side l = true) : T.radius < dist (T.diagram true i t) (T.point l) := by
  by_contra h1
  refine absurd h (not_le.2 (T.separated l l' hl hl' _ (T.abs_lower_le hu i t) ?_))
  rw [vertProj_lower]
  exact not_lt.1 h1

/-- Where the factor is not one, a chosen crossing is near. -/
theorem exists_near_of_factor_ne_one {u : Fin k → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {s : Bool}
    (h : T.factor s u x ≠ 1) : ∃ l, T.side l = s ∧ dist x (T.point l) < T.radius := by
  by_contra h1
  push Not at h1
  exact h (T.factor_eq_one h1 u)

/-- **The double points of the family.**  Two parameters have the same image only if they are the
same point of the circles or the two branches of a chosen crossing whose coordinate is zero. -/
theorem sameParam_or_of_family_eq {u : Fin k → ℝ} (hu : ∀ l, |u l| ≤ 1) {i j : Fin n} {s t : ℝ}
    (h : T.family u i s = T.family u j t) : SameParam i j s t ∨
      ∃ l b, u l = 0 ∧ SameParam i (T.branch l b).1 s (T.branch l b).2 ∧
        SameParam j (T.branch l !b).1 t (T.branch l !b).2 := by
  by_cases hst : SameParam i j s t
  · exact Or.inl hst
  right
  have h1 : vertProj (T.diffeo (T.lower u i s)) = vertProj (T.diffeo (T.lower u j t)) := by
    rw [← vertProj_family, ← vertProj_family, h]
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [family, scale_apply_two] at h2
  rw [← h1] at h2
  by_cases h3 : T.factor false u (vertProj (T.diffeo (T.lower u i s))) = 0
  · obtain ⟨l', hl', h4⟩ := T.exists_near_of_factor_ne_one (by rw [h3]; exact zero_ne_one)
    have h5 := T.lower_eq_link (T.lt_dist_of_near hu hl' h4.le) u
    have h6 := T.lower_eq_link (T.lt_dist_of_near hu hl' (h1 ▸ h4.le)) u
    rw [h5, h6, vertProj_diffeo_link, vertProj_diffeo_link] at h1
    rw [h5, vertProj_diffeo_link] at h3
    obtain ⟨l, hl, hl2, hl3⟩ := T.exists_of_factor_eq_zero
      ((T.diagram false).mem_crossings h1 hst) h3
    obtain ⟨b, hb⟩ := T.exists_branch (l := l) (by rw [hl, hl2]) (by rw [hl, hl2, h1]) hst
    exact ⟨l, b, hl3, hb⟩
  · have h4 : T.lower u i s = T.lower u j t :=
      T.diffeo.injective (eq_of_vertProj_eq_of_apply_two_eq h1 (mul_left_cancel₀ h3 h2))
    have h5 : T.diagram true i s = T.diagram true j t := by
      rw [← T.vertProj_lower u, h4, T.vertProj_lower u]
    have h6 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h4
    simp only [lower, scale_apply_two] at h6
    rw [← h5] at h6
    have h7 : T.factor true u (T.diagram true i s) = 0 := by
      by_contra h8
      refine hst (T.link.injective (eq_of_vertProj_eq_of_apply_two_eq ?_ (mul_left_cancel₀ h8 h6)))
      rw [← T.isProjectionOf_link.1, ← T.isProjectionOf_link.1, h5]
    obtain ⟨l, hl, hl2, hl3⟩ := T.exists_of_factor_eq_zero
      ((T.diagram true).mem_crossings h5 hst) h7
    obtain ⟨b, hb⟩ := T.exists_branch (l := l) (by rw [hl, hl2]) (by rw [hl, hl2, h5]) hst
    exact ⟨l, b, hl3, hb⟩

/-- The diffeomorphism is smooth as a map of `ℝ³`. -/
theorem contDiff_diffeo : ContDiff ℝ ∞ T.diffeo := contMDiff_iff_contDiff.1 T.diffeo.contMDiff

/-- The inverse of the diffeomorphism is smooth as a map of `ℝ³`. -/
theorem contDiff_diffeo_symm : ContDiff ℝ ∞ T.diffeo.symm :=
  contMDiff_iff_contDiff.1 T.diffeo.symm.contMDiff

/-- The rescaled first link depends smoothly on the coordinates and the parameter. -/
theorem contDiff_lower (i : Fin n) :
    ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => T.lower x.1 i x.2 :=
  contDiff_scale.comp (((T.contDiff_factor true).comp (contDiff_fst.prodMk
    (((T.diagram true).contDiff' i).comp contDiff_snd))).prodMk
      ((T.link.contDiff i).comp contDiff_snd))

/-- The family is smooth. -/
theorem contDiff_family (i : Fin n) :
    ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => T.family x.1 i x.2 := by
  have h1 := T.contDiff_diffeo.comp (T.contDiff_lower i)
  exact contDiff_scale.comp (((T.contDiff_factor false).comp (contDiff_fst.prodMk
    (vertProjL.contDiff.comp h1))).prodMk h1)

/-- The curves of the rescaled first link are differentiable. -/
theorem differentiable_lower (u : Fin k → ℝ) (i : Fin n) : Differentiable ℝ (T.lower u i) :=
  ((T.contDiff_lower i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- The curves of the rescaled first link are closed. -/
theorem periodic_lower (u : Fin k → ℝ) (i : Fin n) :
    Function.Periodic (T.lower u i) (2 * Real.pi) := fun t => by
  rw [lower, lower, T.link.periodic i t, (T.diagram true).periodic i t]

/-- The curves of the family are closed. -/
theorem periodic_family (u : Fin k → ℝ) (i : Fin n) :
    Function.Periodic (T.family u i) (2 * Real.pi) := fun t => by
  rw [family, family, T.periodic_lower u i t]

/-- A curve with a smooth function of it that moves is itself moving. -/
theorem deriv_ne_zero_of_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E} {c : ℝ → F} {ψ : E → F} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hψ : DifferentiableAt ℝ ψ (γ t))
    (h : (fun s => ψ (γ s)) =ᶠ[𝓝 t] c) (hc : deriv c t ≠ 0) : deriv γ t ≠ 0 := by
  intro h0
  refine hc ?_
  rw [← h.deriv_eq]
  have h1 := (hψ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv
  rw [h0, map_zero] at h1
  exact h1

/-- Where the second factor does not vanish, the rescaled first link can be recovered from the
family. -/
noncomputable def back (u : Fin k → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  T.diffeo.symm (scale (T.factor false u (vertProj y))⁻¹ y)

/-- The map `back` undoes the second rescaling and the diffeomorphism. -/
theorem back_family {u : Fin k → ℝ} {i : Fin n} {t : ℝ}
    (h : T.factor false u (vertProj (T.family u i t)) ≠ 0) :
    T.back u (T.family u i t) = T.lower u i t := by
  rw [vertProj_family] at h
  rw [back, vertProj_family, family, scale_scale, inv_mul_cancel₀ h, scale_one]
  exact T.diffeo.symm_apply_apply _

/-- The factor of the second diagram is a smooth function of the point of `ℝ³`. -/
theorem contDiff_factor_vertProj (u : Fin k → ℝ) :
    ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => T.factor false u (vertProj y) :=
  (T.contDiff_factor false).comp (contDiff_const.prodMk vertProjL.contDiff)

/-- The map `back` is differentiable where the second factor does not vanish. -/
theorem differentiableAt_back {u : Fin k → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (h : T.factor false u (vertProj y) ≠ 0) : DifferentiableAt ℝ (T.back u) y := by
  have h1 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => ((T.factor false u (vertProj y))⁻¹, y)) y :=
    ((((T.contDiff_factor_vertProj u).differentiable (by simp)) y).inv h).prodMk
      differentiableAt_id
  have h2 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => scale (T.factor false u (vertProj y))⁻¹ y) y :=
    ((contDiff_scale.differentiable (by simp)) _).comp y h1
  exact ((T.contDiff_diffeo_symm.differentiable (by simp)) _).comp y h2

/-- Each curve of the family is smooth. -/
theorem contDiff_family_right (u : Fin k → ℝ) (i : Fin n) : ContDiff ℝ ∞ (T.family u i) :=
  ContDiff.comp (g := fun x : (Fin k → ℝ) × ℝ => T.family x.1 i x.2) (f := fun t : ℝ => (u, t))
    (T.contDiff_family i) (contDiff_const.prodMk contDiff_id)

/-- Each curve of the family is differentiable. -/
theorem differentiable_family (u : Fin k → ℝ) (i : Fin n) : Differentiable ℝ (T.family u i) :=
  (T.contDiff_family_right u i).differentiable (by simp)

/-- Each curve of the family is continuous. -/
theorem continuous_family (u : Fin k → ℝ) (i : Fin n) : Continuous (T.family u i) :=
  (T.differentiable_family u i).continuous

/-- Near a parameter over a disc of the second diagram the family projects to the second diagram. -/
theorem eventually_vertProj_family {u : Fin k → ℝ} (hu : ∀ l, |u l| ≤ 1) {i : Fin n} {t : ℝ}
    {l' : Fin k} (hl' : T.side l' = false)
    (h : dist (vertProj (T.family u i t)) (T.point l') < T.radius) :
    ∀ᶠ s in 𝓝 t, T.lower u i s = T.link i s := by
  have h1 : Continuous fun s => dist (vertProj (T.family u i s)) (T.point l') :=
    (vertProjL.continuous.comp (T.continuous_family u i)).dist continuous_const
  filter_upwards [h1.continuousAt.eventually (gt_mem_nhds h)] with s hs
  rw [vertProj_family] at hs
  exact T.lower_eq_link (T.lt_dist_of_near hu hl' hs.le) u

/-- The curves of the family are immersed. -/
theorem deriv_family_ne_zero {u : Fin k → ℝ} (hu : ∀ l, |u l| ≤ 1) (i : Fin n) (t : ℝ) :
    deriv (T.family u i) t ≠ 0 := by
  by_cases h : T.factor false u (vertProj (T.family u i t)) = 0
  · obtain ⟨l', hl', h1⟩ := T.exists_near_of_factor_ne_one (by rw [h]; exact zero_ne_one)
    refine deriv_ne_zero_of_comp (c := T.diagram false i) (ψ := vertProjL)
      (T.differentiable_family u i t) vertProjL.differentiableAt ?_
      ((T.diagram false).deriv_ne_zero' i t)
    filter_upwards [T.eventually_vertProj_family hu hl' h1] with s hs
    rw [vertProjL_apply, vertProj_family, hs, vertProj_diffeo_link]
  · refine deriv_ne_zero_of_comp (c := T.diagram true i) (ψ := fun y => vertProjL (T.back u y))
      (T.differentiable_family u i t)
      (vertProjL.differentiableAt.comp _ (T.differentiableAt_back h)) ?_
      ((T.diagram true).deriv_ne_zero' i t)
    have h1 : Continuous fun s => T.factor false u (vertProj (T.family u i s)) :=
      (T.contDiff_factor_vertProj u).continuous.comp (T.continuous_family u i)
    filter_upwards [h1.continuousAt.eventually_ne h] with s hs
    rw [T.back_family hs, vertProjL_apply, vertProj_lower]

/-- At a chosen crossing of the second diagram the first link is not changed. -/
theorem lower_branch {l : Fin k} (hl : T.side l = false) (u : Fin k → ℝ) (b : Bool) :
    T.lower u (T.branch l b).1 (T.branch l b).2 = T.link (T.branch l b).1 (T.branch l b).2 := by
  refine T.lower_eq_link (fun l' hl' => ?_) u
  by_contra h1
  have h2 := T.separated l' l hl' hl (T.link (T.branch l b).1 (T.branch l b).2) ?_ ?_
  · rw [vertProj_diffeo_link, ← hl, T.branch_apply, dist_self] at h2
    exact absurd h2 (not_lt.2 T.radius_pos.le)
  · refine le_trans ?_ (T.height_le (T.branch l b).1 (T.branch l b).2)
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · rw [← T.isProjectionOf_link.1]
    exact not_lt.1 h1

/-- At a chosen crossing of the first diagram the heights of the first link are multiplied by the
coordinate of the crossing. -/
theorem lower_branch_of_true {l : Fin k} (hl : T.side l = true) (u : Fin k → ℝ) (b : Bool) :
    T.lower u (T.branch l b).1 (T.branch l b).2 =
      scale (u l) (T.link (T.branch l b).1 (T.branch l b).2) := by
  have h := T.branch_apply l b
  rw [hl] at h
  rw [lower, h]
  conv_lhs => rw [← hl, T.factor_point]

/-- At a chosen crossing of the second diagram the heights of the second link are multiplied by the
coordinate of the crossing. -/
theorem family_branch {l : Fin k} (hl : T.side l = false) (u : Fin k → ℝ) (b : Bool) :
    T.family u (T.branch l b).1 (T.branch l b).2 =
      scale (u l) (T.diffeo (T.link (T.branch l b).1 (T.branch l b).2)) := by
  have h := T.branch_apply l b
  rw [hl] at h
  rw [family, T.lower_branch hl, vertProj_diffeo_link, h]
  conv_lhs => rw [← hl, T.factor_point]

/-- **The walls.**  A chosen crossing is a double point of the family while its coordinate is
zero. -/
theorem family_wall {u : Fin k → ℝ} {l : Fin k} (h : u l = 0) :
    T.family u (T.branch l true).1 (T.branch l true).2 =
      T.family u (T.branch l false).1 (T.branch l false).2 := by
  have h1 : ∀ y z : EuclideanSpace ℝ (Fin 3), vertProj y = vertProj z → scale 0 y = scale 0 z :=
    fun y z hyz => eq_of_vertProj_eq_of_apply_two_eq (by simp [hyz]) (by simp)
  have h2 := (T.branch_apply l true).trans (T.branch_apply l false).symm
  cases hl : T.side l
  · rw [T.family_branch hl, T.family_branch hl, h]
    refine h1 _ _ ?_
    rw [vertProj_diffeo_link, vertProj_diffeo_link]
    rwa [hl] at h2
  · rw [family, family, T.lower_branch_of_true hl, T.lower_branch_of_true hl, h]
    rw [hl] at h2
    rw [h1 _ _ ((T.isProjectionOf_link.1 _ _).symm.trans (h2.trans (T.isProjectionOf_link.1 _ _)))]

/-- The factor of one diagram does not depend on the coordinates of the other. -/
theorem factor_update {s : Bool} {l : Fin k} (hl : T.side l ≠ s) (u : Fin k → ℝ) (x : ℝ) :
    T.factor s (Function.update u l x) = T.factor s u := by
  funext y
  unfold factor
  refine congrArg _ (Finset.sum_congr rfl fun l' _ => ?_)
  split_ifs with h
  · rw [Function.update_of_ne fun h' => hl (by rw [← h', h])]
  · rfl

/-- A point of the family depends smoothly on one coordinate. -/
theorem contDiff_family_update (l : Fin k) (i : Fin n) (t : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ => T.family (Function.update 0 l x) i t := by
  have h : ContDiff ℝ ∞ fun x : ℝ => (Function.update (0 : Fin k → ℝ) l x, t) :=
    (contDiff_update ∞ (0 : Fin k → ℝ) l).prodMk contDiff_const
  exact ContDiff.comp (g := fun x : (Fin k → ℝ) × ℝ => T.family x.1 i x.2)
    (f := fun x : ℝ => (Function.update (0 : Fin k → ℝ) l x, t)) (T.contDiff_family i) h

/-- **The frames.**  At a chosen crossing the velocities of the two branches of the double point
and the velocity at which they separate are linearly independent. -/
theorem linearIndependent_family (l : Fin k) :
    LinearIndependent ℝ ![deriv (T.family 0 (T.branch l true).1) (T.branch l true).2,
      deriv (T.family 0 (T.branch l false).1) (T.branch l false).2,
      deriv (fun x => T.family (Function.update 0 l x) (T.branch l true).1 (T.branch l true).2) 0 -
        deriv (fun x => T.family (Function.update 0 l x) (T.branch l false).1
          (T.branch l false).2) 0] := by
  have hu : ∀ l : Fin k, |(0 : Fin k → ℝ) l| ≤ 1 := fun l => by simp
  have happ := (T.branch_apply l true).trans (T.branch_apply l false).symm
  have htr := (T.diagram (T.side l)).transversal' _ _ _ _ happ (T.not_sameParam l)
  cases hl : T.side l
  · rw [hl] at happ htr
    have h1 : ∀ b, vertProj (deriv (T.family 0 (T.branch l b).1) (T.branch l b).2) =
        deriv (T.diagram false (T.branch l b).1) (T.branch l b).2 := by
      intro b
      rw [← deriv_vertProj_comp (T.differentiable_family 0 _ _)]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [T.eventually_vertProj_family hu hl (t := (T.branch l b).2)
        (i := (T.branch l b).1) (by
          rw [vertProj_family, T.lower_branch hl, vertProj_diffeo_link, ← hl, T.branch_apply,
            dist_self]
          exact T.radius_pos)] with s hs
      rw [vertProj_family, hs, vertProj_diffeo_link]
    have h2 : ∀ b, deriv (fun x => T.family (Function.update 0 l x) (T.branch l b).1
        (T.branch l b).2) 0 = T.diffeo (T.link (T.branch l b).1 (T.branch l b).2) 2 •
          EuclideanSpace.single 2 1 := by
      intro b
      simp only [T.family_branch hl, Function.update_self]
      exact (hasDerivAt_scale _ _).deriv
    rw [h2, h2, ← sub_smul]
    refine linearIndependent_of_vertProj ?_ ?_
    · rw [h1, h1]
      exact htr
    · rw [sub_ne_zero]
      intro h3
      refine T.not_sameParam l ((T.link.mapDiffeo T.diffeo).injective
        (eq_of_vertProj_eq_of_apply_two_eq ?_ h3))
      rw [← T.isProjectionOf_map.1, ← T.isProjectionOf_map.1]
      exact happ
  · rw [hl] at happ htr
    have hp : ∀ b, T.diagram true (T.branch l b).1 (T.branch l b).2 = T.point l := fun b => by
      rw [← hl, T.branch_apply]
    have hfac : ∀ b, T.factor false 0
        (vertProj (T.family 0 (T.branch l b).1 (T.branch l b).2)) ≠ 0 := by
      intro b
      rw [T.factor_eq_one fun l' hl' => ?_]
      · exact one_ne_zero
      · rw [vertProj_family]
        refine (T.separated l l' hl hl' _ (T.abs_lower_le hu _ _) ?_).le
        rw [vertProj_lower, hp, dist_self]
        exact T.radius_pos.le
    set y := T.family 0 (T.branch l true).1 (T.branch l true).2 with hy
    have hyb : ∀ b, T.family 0 (T.branch l b).1 (T.branch l b).2 = y := by
      intro b
      cases b
      · exact (T.family_wall rfl).symm
      · rfl
    have hback : ∀ b, HasFDerivAt (T.back 0) (fderiv ℝ (T.back 0) y)
        (T.family 0 (T.branch l b).1 (T.branch l b).2) := by
      intro b
      rw [hyb b]
      exact (T.differentiableAt_back (hfac true)).hasFDerivAt
    have h1 : ∀ b, fderiv ℝ (T.back 0) y (deriv (T.family 0 (T.branch l b).1) (T.branch l b).2) =
        deriv (T.lower 0 (T.branch l b).1) (T.branch l b).2 := by
      intro b
      rw [← ((hback b).comp_hasDerivAt (T.branch l b).2
        (T.differentiable_family 0 (T.branch l b).1 (T.branch l b).2).hasDerivAt).deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      have h2 : Continuous fun s => T.factor false 0 (vertProj (T.family 0 (T.branch l b).1 s)) :=
        (T.contDiff_factor_vertProj 0).continuous.comp (T.continuous_family 0 _)
      filter_upwards [h2.continuousAt.eventually_ne (hfac b)] with s hs
      exact T.back_family hs
    have h2 : ∀ b, fderiv ℝ (T.back 0) y (deriv (fun x => T.family (Function.update 0 l x)
        (T.branch l b).1 (T.branch l b).2) 0) =
          T.link (T.branch l b).1 (T.branch l b).2 2 • EuclideanSpace.single 2 1 := by
      intro b
      have h3 := T.contDiff_family_update l (T.branch l b).1 (T.branch l b).2
      have h4 : T.family (Function.update 0 l (0 : ℝ)) (T.branch l b).1 (T.branch l b).2 =
          T.family 0 (T.branch l b).1 (T.branch l b).2 := by
        rw [← Pi.zero_apply (M := fun _ : Fin k => ℝ) l, Function.update_eq_self]
      have h5 := hback b
      rw [← h4] at h5
      rw [← (h5.comp_hasDerivAt 0 (h3.differentiable (by simp) 0).hasDerivAt).deriv,
        ← (hasDerivAt_scale 0 (T.link (T.branch l b).1 (T.branch l b).2)).deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      have h6 : Continuous fun x : ℝ => T.factor false 0 (vertProj (T.family (Function.update 0 l x)
          (T.branch l b).1 (T.branch l b).2)) :=
        (T.contDiff_factor_vertProj 0).continuous.comp h3.continuous
      filter_upwards [h6.continuousAt.eventually_ne (by rw [h4]; exact hfac b)] with x hx
      have h7 : T.back 0 = T.back (Function.update 0 l x) := by
        funext z
        rw [back, back, T.factor_update (by rw [hl]; decide)]
      rw [← T.factor_update (s := false) (l := l) (by rw [hl]; decide) 0 x] at hx
      rw [Function.comp_apply, h7, T.back_family hx, T.lower_branch_of_true hl,
        Function.update_self]
    refine LinearIndependent.of_comp (fderiv ℝ (T.back 0) y).toLinearMap ?_
    have h3 : (fderiv ℝ (T.back 0) y).toLinearMap ∘
        ![deriv (T.family 0 (T.branch l true).1) (T.branch l true).2,
          deriv (T.family 0 (T.branch l false).1) (T.branch l false).2,
          deriv (fun x => T.family (Function.update 0 l x) (T.branch l true).1
            (T.branch l true).2) 0 -
          deriv (fun x => T.family (Function.update 0 l x) (T.branch l false).1
            (T.branch l false).2) 0] =
        ![deriv (T.lower 0 (T.branch l true).1) (T.branch l true).2,
          deriv (T.lower 0 (T.branch l false).1) (T.branch l false).2,
          (T.link (T.branch l true).1 (T.branch l true).2 2 -
            T.link (T.branch l false).1 (T.branch l false).2 2) • EuclideanSpace.single 2 1] := by
      funext i
      fin_cases i
      · exact h1 true
      · exact h1 false
      · simp only [sub_smul, ← h2]
        exact map_sub _ _ _
    rw [h3]
    refine linearIndependent_of_vertProj ?_ ?_
    · have h4 : ∀ i t, vertProj (deriv (T.lower 0 i) t) = deriv (T.diagram true i) t := by
        intro i t
        rw [← deriv_vertProj_comp (T.differentiable_lower 0 i t)]
        exact congrArg (deriv · t) (funext fun s => T.vertProj_lower 0 i s)
      rw [h4, h4]
      exact htr
    · rw [sub_ne_zero]
      intro h4
      refine T.not_sameParam l (T.link.injective (eq_of_vertProj_eq_of_apply_two_eq ?_ h4))
      rw [← T.isProjectionOf_link.1, ← T.isProjectionOf_link.1]
      exact happ

/-- Members of the family on the same side of all walls are isotopic. -/
theorem isotopic_family {w w' : Fin k → ℝ} (hw : ∀ l, |w l| ≤ 1) (hw' : ∀ l, |w' l| ≤ 1)
    (h : ∀ l, 0 < w l * w' l)
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ∀ i t, L i t = T.family w i t) (hL' : ∀ i t, L' i t = T.family w' i t) :
    L.IsotopicB L' := by
  have h1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ l, |((1 - τ) • w + τ • w') l| ≤ 1 := by
    intro τ hτ l
    have h2 := abs_le.1 (hw l)
    have h3 := abs_le.1 (hw' l)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact abs_le.2 ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
  have h2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ l, ((1 - τ) • w + τ • w') l ≠ 0 := by
    intro τ hτ l h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3
    have h4 : (1 - τ) * (w l) ^ 2 + τ * (w l * w' l) = 0 := by
      linear_combination (w l) * h3
    have h5 : w l ≠ 0 := fun h6 => by simpa [h6] using h l
    have h6 := sq_pos_of_ne_zero h5
    rcases eq_or_lt_of_le hτ.2 with rfl | h7
    · have := h l
      linarith
    · have h8 := mul_pos (sub_pos.2 h7) h6
      have h9 := mul_nonneg hτ.1 (h l).le
      linarith
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((1 - x.1) • w + x.1 • w', x.2) :=
    (((contDiff_const.sub contDiff_fst).smul contDiff_const).add
      (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd
  refine Link.isotopic_of_curveFamily L L' (fun τ i t => T.family ((1 - τ) • w + τ • w') i t)
    (fun i => ContDiff.comp (g := fun x : (Fin k → ℝ) × ℝ => T.family x.1 i x.2)
      (f := fun x : ℝ × ℝ => ((1 - x.1) • w + x.1 • w', x.2)) (T.contDiff_family i) h3)
    (fun τ _ i => T.periodic_family _ i) (fun τ hτ i t => T.deriv_family_ne_zero (h1 τ hτ) i t)
    (fun τ hτ i j s t hst => ?_) (fun i t => by simp [hL]) fun i t => by simp [hL']
  rcases T.sameParam_or_of_family_eq (h1 τ hτ) hst with h4 | ⟨l, b, h4, -⟩
  · exact h4
  · exact absurd h4 (h2 τ hτ l)

end TwoDiagrams

/-- A link over a plane diagram whose heights are multiplied, at the crossings of a set `X` by a
negative factor and at the others by a positive one, lies over the diagram with the crossings of
`X` changed. -/
theorem isProjectionOf_switch {D : PlaneDiagram n}
    {L N : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsProjectionOf L) {X : Set (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} (hN : ∀ i t, N i t = scale (c (D i t)) (L i t))
    (hX : ∀ x ∈ X, c x < 0) (hX' : ∀ x ∈ D.crossings, x ∉ X → 0 < c x) :
    (D.switch X).IsProjectionOf N := by
  refine ⟨fun i t => ?_, fun i j s t h hst => ?_⟩
  · rw [hN, vertProj_scale]
    exact hL.1 i t
  · have h1 : D i s = D j t := h
    have h2 := hL.2 i j s t h1 hst
    rw [hN, hN, scale_apply_two, scale_apply_two, ← h1]
    by_cases hx : D i s ∈ X
    · rw [D.switch_isOver_of_mem h1 hst hx, D.isOver_xor h1 hst, not_not,
        hL.2 j i t s h1.symm fun h3 => hst h3.symm, mul_lt_mul_left_of_neg (hX _ hx)]
    · rw [D.switch_isOver_of_notMem hx, h2, mul_lt_mul_iff_right₀
        (hX' _ (D.mem_crossings h1 hst) hx)]

namespace TwoDiagrams

variable (T : TwoDiagrams n k)

/-- The chosen crossings of the first or the second diagram. -/
def chosen (s : Bool) : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∃ l, T.side l = s ∧ T.point l = p}

/-- If the coordinates of one diagram are negative, so is its factor at the chosen crossings. -/
theorem factor_neg {s : Bool} {w : Fin k → ℝ} (hw : ∀ l, T.side l = s → w l < 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.chosen s) : T.factor s w x < 0 := by
  obtain ⟨l, rfl, rfl⟩ := hx
  rw [factor_point]
  exact hw l rfl

/-- The factor is positive at the crossings that are not chosen. -/
theorem factor_pos (s : Bool) (w : Fin k → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (T.diagram s).crossings) (hx' : x ∉ T.chosen s) : 0 < T.factor s w x := by
  rw [T.factor_eq_one]
  · exact one_pos
  · rintro l rfl
    exact T.le_dist l x hx fun h => hx' ⟨l, rfl, h.symm⟩

/-- If the coordinates of one diagram are one, its factor is one. -/
theorem factor_of_eq_one {s : Bool} {w : Fin k → ℝ} (hw : ∀ l, T.side l = s → w l = 1)
    (x : EuclideanSpace ℝ (Fin 2)) : T.factor s w x = 1 := by
  unfold factor
  rw [Finset.sum_eq_zero, sub_zero]
  intro l _
  split_ifs with h
  · rw [hw l h, sub_self, zero_mul]
  · rfl

/-- The link of the family at a point off the walls. -/
noncomputable def familyLink (w : Fin k → ℝ) (hw : ∀ l, |w l| ≤ 1) (hw0 : ∀ l, w l ≠ 0) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Link.ofContDiff (T.family w)
    (T.contDiff_family_right w) (T.periodic_family w)
    (T.deriv_family_ne_zero hw) fun _ _ _ _ h =>
      (T.sameParam_or_of_family_eq hw h).resolve_right fun ⟨l, _, hl, _⟩ => hw0 l hl

/-- The curves of the link of the family. -/
theorem familyLink_apply (w : Fin k → ℝ) (hw : ∀ l, |w l| ≤ 1) (hw0 : ∀ l, w l ≠ 0) (i : Fin n)
    (t : ℝ) : T.familyLink w hw hw0 i t = T.family w i t := rfl

/-- The members of the family beyond the walls of the first diagram are links of the first diagram
with the chosen crossings changed. -/
theorem isDiagramOf_familyLink_true {w : Fin k → ℝ} (hw : ∀ l, |w l| ≤ 1) (hw0 : ∀ l, w l ≠ 0)
    (ht : ∀ l, T.side l = true → w l < 0) (hf : ∀ l, T.side l = false → 0 < w l) :
    ((T.diagram true).switch (T.chosen true)).IsDiagramOf (T.familyLink w hw hw0) := by
  classical
  let w' : Fin k → ℝ := fun l => if T.side l = false then 1 else w l
  have hw' : ∀ l, |w' l| ≤ 1 := fun l => by
    simp only [w']
    split_ifs
    · simp
    · exact hw l
  have hpos : ∀ l, 0 < w l * w' l := fun l => by
    simp only [w']
    split_ifs with h
    · simpa using hf l h
    · exact mul_self_pos.2 (hw0 l)
  have hw'0 : ∀ l, w' l ≠ 0 := fun l h => by simpa [h] using hpos l
  let N := (T.familyLink w' hw' hw'0).mapDiffeo T.diffeo.symm
  have hN : ∀ i t, N i t = T.lower w' i t := by
    intro i t
    have h1 : T.family w' i t = T.diffeo (T.lower w' i t) := by
      rw [family, T.factor_of_eq_one (fun l hl => ?_), scale_one]
      simp [w', hl]
    change T.diffeo.symm (T.family w' i t) = _
    rw [h1]
    exact T.diffeo.symm_apply_apply _
  have hiso : (T.familyLink w' hw' hw'0).IsotopicB N := by
    have h1 : N.mapDiffeo T.diffeo = T.familyLink w' hw' hw'0 :=
      Link.ext fun i t => T.diffeo.apply_symm_apply _
    rw [← h1]
    exact Link.isotopic_mapDiffeo_of_det_pos N T.diffeo T.det_pos
  refine ⟨N, (T.isotopic_family hw hw' hpos (fun _ _ => rfl) fun _ _ => rfl).trans hiso,
    isProjectionOf_switch T.isProjectionOf_link (c := T.factor true w') hN
      (fun x hx => T.factor_neg (fun l hl => ?_) hx) fun x hx hx' => T.factor_pos true w' hx hx'⟩
  simp only [w', hl]
  simpa using ht l hl

/-- The members of the family beyond the walls of the second diagram are links of the second
diagram with the chosen crossings changed. -/
theorem isDiagramOf_familyLink_false {w : Fin k → ℝ} (hw : ∀ l, |w l| ≤ 1) (hw0 : ∀ l, w l ≠ 0)
    (ht : ∀ l, T.side l = true → 0 < w l) (hf : ∀ l, T.side l = false → w l < 0) :
    ((T.diagram false).switch (T.chosen false)).IsDiagramOf (T.familyLink w hw hw0) := by
  classical
  let w' : Fin k → ℝ := fun l => if T.side l = true then 1 else w l
  have hw' : ∀ l, |w' l| ≤ 1 := fun l => by
    simp only [w']
    split_ifs
    · simp
    · exact hw l
  have hpos : ∀ l, 0 < w l * w' l := fun l => by
    simp only [w']
    split_ifs with h
    · simpa using ht l h
    · exact mul_self_pos.2 (hw0 l)
  have hw'0 : ∀ l, w' l ≠ 0 := fun l h => by simpa [h] using hpos l
  refine ⟨T.familyLink w' hw' hw'0, T.isotopic_family hw hw' hpos (fun _ _ => rfl) fun _ _ => rfl,
    isProjectionOf_switch T.isProjectionOf_map (c := T.factor false w') (fun i t => ?_)
      (fun x hx => T.factor_neg (fun l hl => ?_) hx) fun x hx hx' => T.factor_pos false w' hx hx'⟩
  · have h1 : T.lower w' i t = T.link i t := by
      rw [lower, T.factor_of_eq_one (fun l hl => ?_), scale_one]
      simp [w', hl]
    rw [familyLink_apply, family, h1, vertProj_diffeo_link]
    rfl
  · simp only [w', hl]
    simpa using hf l hl

/-- **Changes in two diagrams of one link can be made in one diagram.**  There are a plane diagram
`F` and a set `X` of its crossings such that `F` is a diagram of every link of the first diagram
with the chosen crossings changed, and `F` with the crossings of `X` changed is a diagram of every
link of the second diagram with the chosen crossings changed. -/
theorem exists_switch : ∃ (F : PlaneDiagram n) (X : Set (EuclideanSpace ℝ (Fin 2))),
    (∀ K, ((T.diagram true).switch (T.chosen true)).IsDiagramOf K → F.IsDiagramOf K) ∧
    (∀ K, ((T.diagram false).switch (T.chosen false)).IsDiagramOf K → (F.switch X).IsDiagramOf K) ∧
    ∀ x ∈ X, ∃ l, F (T.branch l true).1 (T.branch l true).2 = x ∧
      F (T.branch l false).1 (T.branch l false).2 = x := by
  classical
  have hdist : ∀ l b l' b', SameParam (T.branch l b).1 (T.branch l' b').1 (T.branch l b).2
      (T.branch l' b').2 → l = l' ∧ b = b' := by
    have h1 : ∀ l b l' b', T.side l = true → T.side l' = false → ¬ SameParam (T.branch l b).1
        (T.branch l' b').1 (T.branch l b).2 (T.branch l' b').2 := by
      intro l b l' b' hl hl' h
      have h2 := T.lt_dist_of_near (u := 0) (fun l => by simp) (i := (T.branch l b).1)
        (t := (T.branch l b).2) hl' ?_ l hl
      · rw [← hl, T.branch_apply, dist_self] at h2
        exact absurd h2 (not_lt.2 T.radius_pos.le)
      · have h3 : T.lower 0 (T.branch l b).1 (T.branch l b).2 =
            T.lower 0 (T.branch l' b').1 (T.branch l' b').2 :=
          apply_eq_of_sameParam (T.periodic_lower 0) h
        rw [h3, T.lower_branch hl', vertProj_diffeo_link, ← hl', T.branch_apply, dist_self]
        exact T.radius_pos.le
    intro l b l' b' h
    have hs : T.side l = T.side l' := by
      cases hl : T.side l <;> cases hl' : T.side l'
      · rfl
      · exact absurd h.symm (h1 l' b' l b hl' hl)
      · exact absurd h (h1 l b l' b' hl hl')
      · rfl
    obtain rfl : l = l' := T.point_injective l l' hs (by
      rw [← T.branch_apply l b, ← T.branch_apply l' b', hs]
      exact (T.diagram _).apply_eq_of_sameParam h)
    refine ⟨rfl, ?_⟩
    cases b <;> cases b'
    · rfl
    · exact absurd h.symm (T.not_sameParam l)
    · exact absurd h (T.not_sameParam l)
    · rfl
  obtain ⟨δ, hδ, H⟩ := exists_switch_of_family T.contDiff_family T.periodic_family
    (T.deriv_family_ne_zero fun l => by simp)
    (fun i j s t h => (T.sameParam_or_of_family_eq (fun l => by simp) h).imp_right
      fun ⟨l, b, _, h1⟩ => ⟨l, b, h1⟩) hdist
    (Filter.Eventually.of_forall fun u l h => T.family_wall h) T.linearIndependent_family
  set r := min δ 1 with hr
  have hr0 : 0 < r := lt_min hδ one_pos
  let u : Fin k → ℝ := fun l => if T.side l = true then -r else r
  have hu : ∀ l, |u l| = r := fun l => by
    simp only [u]
    split_ifs
    · rw [abs_neg, abs_of_pos hr0]
    · exact abs_of_pos hr0
  have hu1 : ∀ l, |u l| ≤ 1 := fun l => (hu l).trans_le (min_le_right _ _)
  have hu0 : ∀ l, u l ≠ 0 := fun l h => hr0.ne' (by rw [← hu l, h, abs_zero])
  have hu1' : ∀ l, |(-u) l| ≤ 1 := fun l => by
    rw [Pi.neg_apply, abs_neg]
    exact hu1 l
  have hu0' : ∀ l, (-u) l ≠ 0 := fun l => neg_ne_zero.2 (hu0 l)
  obtain ⟨F, X, hF, hX, hFX⟩ := H u hu0 (fun l => (hu l).trans_le (min_le_left _ _))
    (T.familyLink u hu1 hu0) (T.familyLink (-u) hu1' hu0') (fun _ _ => rfl) fun _ _ => rfl
  have hiso : ∀ {D D' : PlaneDiagram n} {K L}, D.IsDiagramOf K → D.IsDiagramOf L →
      D'.IsDiagramOf L → D'.IsDiagramOf K := fun h h' ⟨L₁, h1, h2⟩ =>
    ⟨L₁, (h.isotopic h').trans h1, h2⟩
  refine ⟨F, X, fun K hK => hiso hK (T.isDiagramOf_familyLink_true hu1 hu0 ?_ ?_) hF,
    fun K hK => hiso hK (T.isDiagramOf_familyLink_false hu1' hu0' ?_ ?_) hX, hFX⟩
  all_goals
    intro l hl
    simp [u, hl, hr0]

end TwoDiagrams

end Checks.SplittingNumber
