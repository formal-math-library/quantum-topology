import Canon.Lemmas.Braid.Homological.Conf.LemniscateLog
import Canon.Lemmas.Braid.Homological.Config.Basic
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The torus of figure eights and its lifts

One point on each of `n` figure eights in disjoint vertical strips, each around two real marked
points that are mirror images in the line through its node, gives a map of the flat torus to the
configurations.  Along any lift of it to the cover by the logarithms of the two functions the
logarithms are sums of logarithms along the single curves.

## Main definitions and results

* `Braid.Config.EightData P n`: the nodes, half widths and heights.
* `Braid.Config.EightData.torus`: the map of the torus.
* `Braid.Config.EightData.log_lift_eq`: the logarithms of a lift.
-/

open Set Metric Function UnorderedConfigurationSpace
open scoped Real

namespace Braid.Config

/-- Figure eights in disjoint vertical strips of the disc, each around two real marked points that
are mirror images in the line through its node, the other marked points outside its strip. -/
structure EightData (P : Finset (ball (0 : ℂ) 1)) (n : ℕ) where
  /-- The data from their parts. -/
  ofData ::
  /-- The nodes. -/
  node : Fin n → ℝ
  /-- The half widths. -/
  width : Fin n → ℝ
  /-- The heights. -/
  height : Fin n → ℝ
  /-- The half widths are positive. -/
  width_pos : ∀ i, 0 < width i
  /-- The heights are positive. -/
  height_pos : ∀ i, 0 < height i
  /-- The strips follow each other from left to right. -/
  node_add_lt : ∀ i j, i < j → node i + width i < node j - width j
  /-- The curves stay in the disc. -/
  norm_le : ∀ i θ, ‖Lemniscate.curve (node i) (width i) (height i) θ‖ ≤ 1
  /-- The left one of the two marked points of each figure eight. -/
  left : Fin n → ball (0 : ℂ) 1
  /-- The right one. -/
  right : Fin n → ball (0 : ℂ) 1
  /-- The left one is marked. -/
  left_mem : ∀ i, left i ∈ P
  /-- The right one is marked. -/
  right_mem : ∀ i, right i ∈ P
  /-- The left one is in the left lobe. -/
  left_re : ∀ i, (left i : ℂ).re ∈ Ioo (node i - width i) (node i)
  /-- They are mirror images in the line through the node. -/
  left_add_right : ∀ i, (left i : ℂ).re + (right i : ℂ).re = 2 * node i
  /-- The marked points are real. -/
  im_eq_zero : ∀ p ∈ P, (p : ℂ).im = 0
  /-- The other marked points are outside the strip. -/
  outside : ∀ i, ∀ p ∈ P, p ≠ left i → p ≠ right i → width i < |(p : ℂ).re - node i|

namespace EightData

variable {P : Finset (ball (0 : ℂ) 1)} {n : ℕ} (D : EightData P n)

/-- The curve number `i`. -/
noncomputable def curve (i : Fin n) (θ : ℝ) : ℂ :=
  Lemniscate.curve (D.node i) (D.width i) (D.height i) θ

include D in
/-- A marked point is a real number. -/
theorem coe_eq {p : ball (0 : ℂ) 1} (hp : p ∈ P) : (p : ℂ) = ((p : ℂ).re : ℂ) :=
  Complex.ext rfl (by simpa using D.im_eq_zero p hp)

include D in
/-- The right marked point is in the right lobe. -/
theorem right_re (i : Fin n) :
    (D.right i : ℂ).re ∈ Ioo (D.node i) (D.node i + D.width i) := by
  have h := D.left_re i
  have e := D.left_add_right i
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- A marked point is neither a node nor an end of a figure eight. -/
theorem re_ne (i : Fin n) {p : ball (0 : ℂ) 1} (hp : p ∈ P) :
    (p : ℂ).re ≠ D.node i ∧ |(p : ℂ).re - D.node i| ≠ D.width i := by
  have hl := D.left_re i
  have hr := D.right_re i
  by_cases h1 : p = D.left i
  · subst h1
    exact ⟨hl.2.ne, by rw [abs_of_neg (by linarith [hl.2])]; intro e; linarith [hl.1]⟩
  by_cases h2 : p = D.right i
  · subst h2
    exact ⟨hr.1.ne', by rw [abs_of_pos (by linarith [hr.1])]; intro e; linarith [hr.2]⟩
  have h := D.outside i p hp h1 h2
  exact ⟨fun e => by rw [e, sub_self, abs_zero] at h; linarith [D.width_pos i], h.ne'⟩

/-- The curves avoid the marked points. -/
theorem curve_notMem (i : Fin n) (θ : ℝ) : D.curve i θ ∉ punctures P := by
  rintro ⟨p, hp, e⟩
  obtain ⟨h1, h2⟩ := D.re_ne i hp
  exact Lemniscate.curve_sub_ne_zero (D.width_pos i) (D.height_pos i) h1 h2 θ
    (sub_eq_zero.2 (e.symm.trans (D.coe_eq hp)))

/-- Two curves stay in different strips. -/
theorem re_curve_lt {i j : Fin n} (hij : i < j) (θ θ' : ℝ) :
    (D.curve i θ).re < (D.curve j θ').re := by
  have h1 : |(D.curve i θ).re - D.node i| ≤ D.width i :=
    Lemniscate.abs_re_curve_sub_le (D.width_pos i).le θ
  have h2 : |(D.curve j θ').re - D.node j| ≤ D.width j :=
    Lemniscate.abs_re_curve_sub_le (D.width_pos j).le θ'
  have h3 := D.node_add_lt i j hij
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

/-- The point of the curve number `i` as an unmarked point of the disc. -/
noncomputable def pointAt (i : Fin n) (θ : ℝ) : UnmarkedPoint P :=
  ⟨⟨D.curve i θ, mem_closedBall_zero_iff.2 (D.norm_le i θ)⟩, D.curve_notMem i θ⟩

/-- The tuple of the points at the times `θ`. -/
noncomputable def tupleAt (θ : Fin n → ℝ) : Tuples P n :=
  ⟨fun i => D.pointAt i (θ i), fun i j h => by
    have hre : (D.curve i (θ i)).re = (D.curve j (θ j)).re :=
      congrArg (fun z : UnmarkedPoint P => (z.1 : ℂ).re) h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd hre (D.re_curve_lt h' _ _).ne
    · exact h'
    · exact absurd hre (D.re_curve_lt h' _ _).ne'⟩

/-- The points of the tuple. -/
theorem point_tupleAt (θ : Fin n → ℝ) (i : Fin n) : point (D.tupleAt θ) i = D.curve i (θ i) :=
  rfl

/-- The tuple depends continuously on the times. -/
theorem continuous_tupleAt : Continuous D.tupleAt :=
  continuous_tuple fun i => Continuous.subtype_mk (Continuous.subtype_mk
    (Lemniscate.continuous_curve.comp (continuous_apply i)) _) _

/-- The map of the torus to the configurations. -/
noncomputable def torusFun (x : Manifold.FlatTorus n) : Space P n :=
  mk (D.tupleAt fun i => Manifold.FlatTorus.lift x i)

/-- Its values at the image of a vector of times. -/
theorem torusFun_proj (θ : EuclideanSpace ℝ (Fin n)) :
    D.torusFun (Manifold.FlatTorus.proj θ) = mk (D.tupleAt fun i => θ i) := by
  refine congrArg mk (Subtype.ext (funext fun i => Subtype.ext (Subtype.ext ?_)))
  obtain ⟨k, hk⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1
    (Manifold.FlatTorus.proj_lift (Manifold.FlatTorus.proj θ)) i
  have h := Lemniscate.curve_periodic (m := D.node i) (w := D.width i) (h := D.height i)
    |>.int_mul k (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj θ) i)
  rw [mul_one, ← hk, add_sub_cancel] at h
  exact h.symm

/-- The projection onto the torus is a quotient map. -/
theorem isQuotientMap_proj :
    Topology.IsQuotientMap (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin n) → _) :=
  (Manifold.FlatTorus.isLocalHomeomorph_proj.isOpenMap).isQuotientMap
    Manifold.FlatTorus.isLocalHomeomorph_proj.continuous
    fun x => ⟨_, Manifold.FlatTorus.proj_lift x⟩

/-- **The torus of figure eights.** -/
noncomputable def torus : C(Manifold.FlatTorus n, Space P n) :=
  ⟨D.torusFun, by
    rw [isQuotientMap_proj.continuous_iff]
    have e : D.torusFun ∘ Manifold.FlatTorus.proj =
        fun θ : EuclideanSpace ℝ (Fin n) => mk (D.tupleAt fun i => θ i) :=
      funext D.torusFun_proj
    rw [e]
    exact continuous_mk.comp (D.continuous_tupleAt.comp
      (continuous_pi fun i => (EuclideanSpace.proj i).continuous))⟩

/-- Its values. -/
theorem torus_proj (θ : EuclideanSpace ℝ (Fin n)) :
    D.torus (Manifold.FlatTorus.proj θ) = mk (D.tupleAt fun i => θ i) :=
  D.torusFun_proj θ

/-- The chosen logarithm along the curve number `i` at a marked point. -/
noncomputable def pointLog (i : Fin n) (p : ball (0 : ℂ) 1) : ℝ → ℂ :=
  if h : (p : ℂ).re ≠ D.node i ∧ |(p : ℂ).re - D.node i| ≠ D.width i then
    (Lemniscate.exists_log (D.width_pos i) (D.height_pos i) h.1 h.2).choose
  else 0

/-- Its properties. -/
theorem pointLog_spec (i : Fin n) {p : ball (0 : ℂ) 1} (hp : p ∈ P) :
    Continuous (D.pointLog i p) ∧
      (∀ θ, Complex.exp (D.pointLog i p θ) = D.curve i θ - ((p : ℂ).re : ℂ)) ∧
      D.pointLog i p 0 = LKCover.lowerLog ((D.node i - (p : ℂ).re : ℝ) : ℂ) := by
  rw [pointLog, dif_pos (D.re_ne i hp)]
  exact (Lemniscate.exists_log (D.width_pos i) (D.height_pos i) (D.re_ne i hp).1
    (D.re_ne i hp).2).choose_spec

/-- The sum of the logarithms over the points and the marked points. -/
noncomputable def prodLogAt (θ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ i, ∑ p ∈ P, D.pointLog i p (θ i)

/-- The sum of the logarithms over the pairs of points. -/
noncomputable def sepLogAt (θ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog (D.curve j (θ j) - D.curve i (θ i))

/-- They are continuous. -/
theorem continuous_logsAt : Continuous D.prodLogAt ∧ Continuous D.sepLogAt := by
  have hi : ∀ i, Continuous fun θ : EuclideanSpace ℝ (Fin n) => θ i := fun i =>
    (EuclideanSpace.proj i).continuous
  refine ⟨continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun p hp =>
    (D.pointLog_spec i hp).1.comp (hi i), continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j hj => continuous_const.mul
      (LKCover.continuous_lowerLog_comp ((Lemniscate.continuous_curve.comp (hi j)).sub
        (Lemniscate.continuous_curve.comp (hi i))) fun θ h => ?_)⟩
  have := D.re_curve_lt (Finset.mem_Ioi.1 hj) (θ i) (θ j)
  have h1 := h.1
  rw [Complex.sub_re] at h1
  exact absurd (sub_eq_zero.1 h1) this.ne'

/-- They are logarithms of the two functions. -/
theorem exp_logsAt (θ : EuclideanSpace ℝ (Fin n)) :
    Complex.exp (D.prodLogAt θ) = punctureProd (mk (D.tupleAt fun i => θ i)) ∧
      Complex.exp (D.sepLogAt θ) = sepSq (mk (D.tupleAt fun i => θ i)) := by
  constructor
  · rw [prodLogAt, Complex.exp_sum, punctureProd_mk]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun p hp => by
      rw [(D.pointLog_spec i hp).2.1, point_tupleAt, ← D.coe_eq hp]
  · rw [sepLogAt, Complex.exp_sum, sepSq_mk]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [point_tupleAt, point_tupleAt, two_mul, Complex.exp_add, LKCover.exp_lowerLog]
    · ring
    intro e
    exact (D.re_curve_lt (Finset.mem_Ioi.1 hj) (θ i) (θ j)).ne'
      (congrArg Complex.re (sub_eq_zero.1 e))

/-- At the nodes the first is the sum of the branches cut upwards. -/
theorem prodLogAt_zero :
    D.prodLogAt 0 = ∑ i, ∑ p ∈ P, LKCover.lowerLog ((D.node i - (p : ℂ).re : ℝ) : ℂ) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ hp => (D.pointLog_spec i hp).2.2

/-- **The logarithms of a lift** differ from those of the curves by their values at the nodes. -/
theorem log_lift_eq (T : C(Manifold.FlatTorus n, LogCover.Total (funs (P := P) (n := n))))
    (hT : ∀ x, LogCover.proj (T x) = D.torus x) (θ : EuclideanSpace ℝ (Fin n)) :
    LogCover.log (T (Manifold.FlatTorus.proj θ)) 0 =
        D.prodLogAt θ + (LogCover.log (T 0) 0 - D.prodLogAt 0) ∧
      LogCover.log (T (Manifold.FlatTorus.proj θ)) 1 =
        D.sepLogAt θ + (LogCover.log (T 0) 1 - D.sepLogAt 0) := by
  have key : ∀ (k : Fin 2) (L : EuclideanSpace ℝ (Fin n) → ℂ), Continuous L →
      (∀ θ, Complex.exp (L θ) = funs k (mk (D.tupleAt fun i => θ i))) →
      LogCover.log (T (Manifold.FlatTorus.proj θ)) k = L θ + (LogCover.log (T 0) k - L 0) := by
    intro k L hL he
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul
      (g := fun θ => LogCover.log (T (Manifold.FlatTorus.proj θ)) k - L θ)
      (((LogCover.continuous_log k).comp (T.continuous.comp
        Manifold.FlatTorus.isLocalHomeomorph_proj.continuous)).sub hL)
      (fun θ => by
        rw [← Complex.exp_eq_one_iff, Complex.exp_sub, LogCover.exp_log, hT, D.torus_proj, he,
          div_self (funs_ne_zero k _)]) θ 0
    rw [Manifold.FlatTorus.proj_zero] at h
    linear_combination h
  exact ⟨key 0 _ D.continuous_logsAt.1 fun θ => (D.exp_logsAt θ).1,
    key 1 _ D.continuous_logsAt.2 fun θ => (D.exp_logsAt θ).2⟩

end EightData

end Braid.Config
