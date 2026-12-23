/-
The solid torus as a smooth oriented three-manifold with boundary.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Tactic

/-!
# The solid torus in polar coordinates

`SolidModel` is the set of the pairs `(w, v)` of complex numbers with `‖w‖ ≤ 1` and `‖v‖ = 1`.
Away from the core `w = 0` its charts are the depth `1 - ‖w‖` and the angles of `w` and `v`; about
the core they are `w + 2` and the angle of `v`.  It is oriented so that the inward vector followed
by the two angles is positive, by pulling back along the solid torus of revolution.

## Main results

* `BorderedFloer.SolidModel.contMDiffAt_of_coe`: maps into it are smooth when the pair is.
* `BorderedFloer.SolidModel.boundary_eq`: its boundary.
* `BorderedFloer.SolidModel.orientation_eq_iff`: its positive bases.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Module

noncomputable section

namespace BorderedFloer

/-- The solid torus: pairs of a point of the closed unit disc and a point of the unit circle. -/
def SolidModel : Type :=
  {p : ℂ × ℂ // ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1}

namespace SolidModel

instance : TopologicalSpace SolidModel :=
  inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1})

instance : T2Space SolidModel :=
  inferInstanceAs (T2Space {p : ℂ × ℂ // ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1})

/-- The pair of a point. -/
def coe (y : SolidModel) : ℂ × ℂ := y.1

/-- The pair determines the point. -/
theorem isEmbedding_coe : Topology.IsEmbedding coe := Topology.IsEmbedding.subtypeVal

/-- The pair depends continuously on the point. -/
theorem continuous_coe : Continuous coe := continuous_subtype_val

/-- The disc coordinate has norm at most one. -/
theorem norm_fst (y : SolidModel) : ‖(coe y).1‖ ≤ 1 := y.2.1

/-- The circle coordinate has norm one. -/
theorem norm_snd (y : SolidModel) : ‖(coe y).2‖ = 1 := y.2.2

instance : CompactSpace SolidModel := by
  refine (isCompact_iff_compactSpace (s := {p : ℂ × ℂ | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1})).1 ?_
  exact (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset
    ((isClosed_le (continuous_fst.norm) continuous_const).inter
      (isClosed_eq continuous_snd.norm continuous_const))
    fun p hp => mem_closedBall_zero_iff.2 (max_le hp.1 hp.2.le)

/-- The circle coordinate as a point of the circle. -/
def angle (y : SolidModel) : Circle := ⟨(coe y).2, by simpa [Submonoid.unitSphere] using norm_snd y⟩

open Classical in
/-- The point of a pair, and the point `(0, 1)` for a pair outside. -/
def point (p : ℂ × ℂ) : SolidModel :=
  if h : ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1 then ⟨p, h⟩ else ⟨(0, 1), by simp⟩

/-- A pair of the solid torus is the pair of its point. -/
theorem coe_point {p : ℂ × ℂ} (h : ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1) : coe (point p) = p := by
  simp [point, h, coe]

/-- A point is the point of its pair. -/
theorem point_coe (y : SolidModel) : point (coe y) = y :=
  isEmbedding_coe.injective (coe_point y.2)

/-- Continuous pairs give continuous points. -/
theorem continuousOn_point {X : Type*} [TopologicalSpace X] {f : X → ℂ × ℂ} {s : Set X}
    (hf : ContinuousOn f s) (h : ∀ x ∈ s, ‖(f x).1‖ ≤ 1 ∧ ‖(f x).2‖ = 1) :
    ContinuousOn (fun x => point (f x)) s :=
  isEmbedding_coe.continuousOn_iff.2 (hf.congr fun x hx => coe_point (h x hx))

/-! ### Charts -/

/-- Three coordinates. -/
def triple (x y z : ℝ) : (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 ![x, y, z]

/-- The first entry. -/
theorem triple_zero (x y z : ℝ) : triple x y z 0 = x := rfl
/-- The second entry. -/
theorem triple_one (x y z : ℝ) : triple x y z 1 = y := rfl
/-- The third entry. -/
theorem triple_two (x y z : ℝ) : triple x y z 2 = z := rfl

/-- The triple of the coordinates of a vector. -/
theorem triple_eta (X : EuclideanSpace ℝ (Fin 3)) : triple (X 0) (X 1) (X 2) = X := by
  ext i; fin_cases i <;> rfl

/-- The pair at given coordinates: about the core for `none`, about the ray `a` for `some a`. -/
def param (c : Option Circle × Circle) (X : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ :=
  (match c.1 with
    | none => ((X 0 - 2 : ℝ) : ℂ) + (X 1 : ℂ) * I
    | some a => ((1 - X 0 : ℝ) : ℂ) * ((a : ℂ) * exp ((X 1 : ℂ) * I)),
  (c.2 : ℂ) * exp ((X 2 : ℂ) * I))

/-- The coordinates of a pair. -/
def coord (c : Option Circle × Circle) (p : ℂ × ℂ) : (EuclideanSpace ℝ (Fin 3)) :=
  match c.1 with
  | none => triple (p.1.re + 2) p.1.im (p.2 * conj (c.2 : ℂ)).arg
  | some a => triple (1 - ‖p.1‖) (p.1 * conj (a : ℂ)).arg (p.2 * conj (c.2 : ℂ)).arg

/-- The pairs on which the coordinates are used. -/
def dom (c : Option Circle × Circle) : Set (ℂ × ℂ) :=
  {p | (match c.1 with
    | none => ‖p.1‖ < 1
    | some a => p.1 * conj (a : ℂ) ∈ slitPlane) ∧ p.2 * conj (c.2 : ℂ) ∈ slitPlane}

/-- The coordinates reached. -/
def target (c : Option Circle × Circle) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | (match c.1 with
    | none => (X 0 - 2) ^ 2 + X 1 ^ 2 < 1
    | some _ => X 0 < 1 ∧ |X 1| < π) ∧ |X 2| < π}

/-- The domain of the coordinates is open. -/
theorem isOpen_dom (c : Option Circle × Circle) : IsOpen (dom c) := by
  have h2 : IsOpen {p : ℂ × ℂ | p.2 * conj (c.2 : ℂ) ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_snd.mul continuous_const)
  obtain ⟨_ | a, b⟩ := c
  · exact (isOpen_lt continuous_fst.norm continuous_const).inter h2
  · exact (isOpen_slitPlane.preimage (continuous_fst.mul continuous_const)).inter h2

/-- The reached coordinates form an open set. -/
theorem isOpen_target (c : Option Circle × Circle) : IsOpen (target c) := by
  have hc : ∀ i, Continuous fun X : (EuclideanSpace ℝ (Fin 3)) => X i :=
      fun i => PiLp.continuous_apply 2 _ i
  obtain ⟨_ | a, b⟩ := c
  · exact (isOpen_lt (((hc 0).sub continuous_const).pow 2 |>.add ((hc 1).pow 2))
      continuous_const).inter (isOpen_lt (hc 2).abs continuous_const)
  · exact ((isOpen_lt (hc 0) continuous_const).inter
      (isOpen_lt (hc 1).abs continuous_const)).inter (isOpen_lt (hc 2).abs continuous_const)

/-- The pair depends smoothly on the coordinates. -/
theorem contDiff_param (c : Option Circle × Circle) : ContDiff ℝ ∞ (param c) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun X : (EuclideanSpace ℝ (Fin 3)) => (X i : ℂ) := fun i =>
    ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have he : ∀ i, ContDiff ℝ ∞ fun X : (EuclideanSpace ℝ (Fin 3)) => exp ((X i : ℂ) * I) := fun i =>
    ((hc i).mul contDiff_const).cexp
  unfold param
  obtain ⟨_ | a, b⟩ := c <;> push_cast
  · exact (((hc 0).sub contDiff_const).add ((hc 1).mul contDiff_const)).prodMk
      (contDiff_const.mul (he 2))
  · exact ((contDiff_const.sub (hc 0)).mul (contDiff_const.mul (he 1))).prodMk
      (contDiff_const.mul (he 2))

/-- The argument is smooth on the slit plane. -/
theorem contDiffAt_arg {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have h : Complex.arg = fun w => (Complex.log w).im := funext fun w => (Complex.log_im w).symm
  rw [h]
  exact imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)

/-- The coordinates are smooth on their domain. -/
theorem contDiffOn_coord (c : Option Circle × Circle) : ContDiffOn ℝ ∞ (coord c) (dom c) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p.2 * conj (c.2 : ℂ)).arg) p :=
    (contDiffAt_arg hp.2).comp p ((contDiff_snd.mul contDiff_const).contDiffAt (x := p))
  have key : ∀ f g h : ℂ × ℂ → ℝ, ContDiffAt ℝ ∞ f p → ContDiffAt ℝ ∞ g p →
      ContDiffAt ℝ ∞ h p → ContDiffAt ℝ ∞ (fun q => triple (f q) (g q) (h q)) p :=
    fun f g h hf hg hh => (contDiffAt_euclidean (𝕜 := ℝ)).2 fun i => by
      fin_cases i <;> assumption
  obtain ⟨_ | a, b⟩ := c
  · exact key _ _ _ ((reCLM.contDiff.comp contDiff_fst).contDiffAt.add contDiffAt_const)
      (imCLM.contDiff.comp contDiff_fst).contDiffAt h2
  · refine key _ _ _ (contDiffAt_const.sub ((contDiff_fst.contDiffAt).norm ℝ ?_))
      ((contDiffAt_arg hp.1).comp p ((contDiff_fst.mul contDiff_const).contDiffAt (x := p))) h2
    intro h0
    exact slitPlane_ne_zero hp.1 (by simp [show p.1 = 0 from h0])

/-- On the unit circle multiplying by the conjugate is dividing. -/
theorem mul_conj_cancel (a : Circle) (z : ℂ) : (a : ℂ) * (z * conj (a : ℂ)) = z := by
  rw [mul_left_comm, mul_conj, Circle.normSq_coe, ofReal_one, mul_one]

/-- A point of the circle times a positive real and an angle, turned back. -/
theorem polar_mul_conj (a : Circle) (r θ : ℝ) :
    (r : ℂ) * ((a : ℂ) * exp ((θ : ℂ) * I)) * conj (a : ℂ) = (r : ℂ) * exp ((θ : ℂ) * I) := by
  rw [show (r : ℂ) * ((a : ℂ) * exp ((θ : ℂ) * I)) * conj (a : ℂ) =
    (r : ℂ) * exp ((θ : ℂ) * I) * ((a : ℂ) * conj (a : ℂ)) by ring, mul_conj,
    Circle.normSq_coe, ofReal_one, mul_one]

/-- Positive polar coordinates within a half turn lie in the slit plane with that argument. -/
theorem polar_mem_slitPlane {r θ : ℝ} (hr : 0 < r) (hθ : |θ| < π) :
    (r : ℂ) * exp ((θ : ℂ) * I) ∈ slitPlane ∧ ((r : ℂ) * exp ((θ : ℂ) * I)).arg = θ := by
  rw [abs_lt] at hθ
  have ha : ((r : ℂ) * exp ((θ : ℂ) * I)).arg = θ := by
    rw [arg_real_mul _ hr, ← Circle.coe_exp, Circle.arg_exp hθ.1 hθ.2.le]
  refine ⟨mem_slitPlane_iff_arg.2 ⟨by rw [ha]; exact hθ.2.ne, mul_ne_zero ?_ (exp_ne_zero _)⟩, ha⟩
  exact_mod_cast hr.ne'

/-- In the half-space the coordinates reached give pairs of the solid torus and are given back. -/
theorem param_spec {c : Option Circle × Circle} {X : EuclideanSpace ℝ (Fin 3)} (hX :
    X ∈ target c) (h0 : 0 ≤ X 0) :
    (‖(param c X).1‖ ≤ 1 ∧ ‖(param c X).2‖ = 1) ∧ param c X ∈ dom c ∧
      coord c (param c X) = X := by
  obtain ⟨o, b⟩ := c
  have hb : ‖(b : ℂ) * exp ((X 2 : ℂ) * I)‖ = 1 := by
    rw [norm_mul, Circle.norm_coe, norm_exp_ofReal_mul_I, mul_one]
  have hb' : (b : ℂ) * exp ((X 2 : ℂ) * I) * conj (b : ℂ) ∈ slitPlane ∧
      ((b : ℂ) * exp ((X 2 : ℂ) * I) * conj (b : ℂ)).arg = X 2 := by
    have := polar_mul_conj b 1 (X 2)
    rw [ofReal_one, one_mul, one_mul] at this
    rw [this]
    simpa using polar_mem_slitPlane one_pos hX.2
  cases o with
  | none =>
    have hn : ‖((X 0 - 2 : ℝ) : ℂ) + (X 1 : ℂ) * I‖ < 1 := by
      rw [norm_add_mul_I, Real.sqrt_lt' one_pos, one_pow]
      exact hX.1
    refine ⟨⟨hn.le, hb⟩, ⟨hn, hb'.1⟩, ?_⟩
    conv_rhs => rw [← triple_eta X]
    simp only [coord, param, hb'.2]
    congr 1 <;> simp
  | some a =>
    have hr : 0 < 1 - X 0 := by linarith [hX.1.1]
    have hn : ‖((1 - X 0 : ℝ) : ℂ) * ((a : ℂ) * exp ((X 1 : ℂ) * I))‖ = 1 - X 0 := by
      rw [norm_mul, norm_mul, Circle.norm_coe, norm_exp_ofReal_mul_I, mul_one, mul_one,
        norm_real, Real.norm_of_nonneg hr.le]
    obtain ⟨h1, h2⟩ := polar_mem_slitPlane hr hX.1.2
    refine ⟨⟨hn.le.trans (by linarith), hb⟩, ⟨?_, hb'.1⟩, ?_⟩
    · change ((1 - X 0 : ℝ) : ℂ) * ((a : ℂ) * exp ((X 1 : ℂ) * I)) * conj (a : ℂ) ∈ slitPlane
      rwa [polar_mul_conj]
    · conv_rhs => rw [← triple_eta X]
      simp only [coord, param, hn, hb'.2, polar_mul_conj, h2, sub_sub_cancel]

/-- A pair of the solid torus in the domain has coordinates in the half-space that give it back. -/
theorem coord_spec {c : Option Circle × Circle} {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1)
    (hd : p ∈ dom c) : coord c p ∈ target c ∧ 0 ≤ coord c p 0 ∧ param c (coord c p) = p := by
  obtain ⟨o, b⟩ := c
  have harg : ∀ z : ℂ, z ∈ slitPlane → |z.arg| < π := fun z hz =>
    abs_lt.2 ⟨neg_pi_lt_arg z, (arg_le_pi z).lt_of_ne (mem_slitPlane_iff_arg.1 hz).1⟩
  have hb : (b : ℂ) * exp (((p.2 * conj (b : ℂ)).arg : ℂ) * I) = p.2 := by
    have := norm_mul_exp_arg_mul_I (p.2 * conj (b : ℂ))
    rw [norm_mul, norm_conj, Circle.norm_coe, hp.2, mul_one, ofReal_one, one_mul] at this
    rw [this, mul_conj_cancel]
  cases o with
  | none =>
    have hn := hd.1
    refine ⟨⟨?_, harg _ hd.2⟩, ?_, Prod.ext ?_ hb⟩
    · change (p.1.re + 2 - 2) ^ 2 + p.1.im ^ 2 < 1
      have : ‖p.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg p.1]
      rw [← normSq_eq_norm_sq, normSq_apply] at this
      nlinarith
    · change 0 ≤ p.1.re + 2
      linarith [neg_le_of_abs_le ((abs_re_le_norm p.1).trans hp.1)]
    · change ((p.1.re + 2 - 2 : ℝ) : ℂ) + (p.1.im : ℂ) * I = p.1
      simp
  | some a =>
    have h0 : p.1 ≠ 0 := fun h => slitPlane_ne_zero hd.1 (by simp [h])
    refine ⟨⟨⟨?_, harg _ hd.1⟩, harg _ hd.2⟩, ?_, Prod.ext ?_ hb⟩
    · change 1 - ‖p.1‖ < 1
      linarith [norm_pos_iff.2 h0]
    · change 0 ≤ 1 - ‖p.1‖
      linarith [hp.1]
    · change ((1 - (1 - ‖p.1‖) : ℝ) : ℂ) *
        ((a : ℂ) * exp (((p.1 * conj (a : ℂ)).arg : ℂ) * I)) = p.1
      have h := norm_mul_exp_arg_mul_I (p.1 * conj (a : ℂ))
      rw [norm_mul, norm_conj, Circle.norm_coe, mul_one] at h
      rw [sub_sub_cancel, mul_left_comm, h, mul_conj_cancel]

/-- The chart of given coordinates. -/
def chart (c : Option Circle × Circle) : OpenPartialHomeomorph SolidModel
    (EuclideanHalfSpace 3) where
  toFun y := (𝓡∂ 3).symm (coord c (coe y))
  invFun X := point (param c X.1)
  source := coe ⁻¹' dom c
  target := Subtype.val ⁻¹' target c
  map_source' y hy := by
    obtain ⟨h1, h0, -⟩ := coord_spec y.2 hy
    change ((𝓡∂ 3).symm (coord c (coe y))).1 ∈ target c
    rw [← modelWithCornersEuclideanHalfSpace_toFun 3, (𝓡∂ 3).right_inv]
    · exact h1
    · rw [range_modelWithCornersEuclideanHalfSpace]; exact h0
  map_target' X hX := by
    obtain ⟨h1, h2, -⟩ := param_spec hX X.2
    change coe (point (param c X.1)) ∈ dom c
    rwa [coe_point h1]
  left_inv' y hy := by
    obtain ⟨-, h0, h⟩ := coord_spec y.2 hy
    have : ((𝓡∂ 3).symm (coord c (coe y))).1 = coord c (coe y) :=
      (𝓡∂ 3).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h0)
    rw [this]
    exact (congrArg point h).trans (point_coe y)
  right_inv' X hX := by
    obtain ⟨h1, -, h3⟩ := param_spec hX X.2
    rw [coe_point h1, h3]
    exact (𝓡∂ 3).left_inv X
  open_source := (isOpen_dom c).preimage continuous_coe
  open_target := (isOpen_target c).preimage continuous_subtype_val
  continuousOn_toFun := (𝓡∂ 3).continuous_symm.comp_continuousOn
    ((contDiffOn_coord c).continuousOn.comp continuous_coe.continuousOn fun _ hy => hy)
  continuousOn_invFun := continuousOn_point
    ((contDiff_param c).continuous.comp continuous_subtype_val).continuousOn
    fun X hX => (param_spec hX X.2).1

open Classical in
/-- The preferred coordinates at a point. -/
def centre (y : SolidModel) : Option Circle × Circle :=
  (if h : (coe y).1 = 0 then none else some ⟨(‖(coe y).1‖⁻¹ : ℝ) * (coe y).1, by
    simp [Submonoid.unitSphere, h]⟩, angle y)

/-- A point lies in its preferred domain. -/
theorem mem_dom_centre (y : SolidModel) : coe y ∈ dom (centre y) := by
  have hb : (coe y).2 * conj ((angle y : Circle) : ℂ) ∈ slitPlane := by
    change (coe y).2 * conj (coe y).2 ∈ slitPlane
    rw [mul_conj, normSq_eq_norm_sq, norm_snd]
    simp
  unfold centre
  split_ifs with h
  · exact ⟨by simp [h], hb⟩
  · refine ⟨?_, hb⟩
    change (coe y).1 * conj (((‖(coe y).1‖⁻¹ : ℝ) : ℂ) * (coe y).1) ∈ slitPlane
    rw [map_mul, conj_ofReal, mul_left_comm, mul_conj, ← ofReal_mul]
    refine ofReal_mem_slitPlane.2 (mul_pos ?_ ?_) <;> simp [h, normSq_pos]

instance : ChartedSpace (EuclideanHalfSpace 3) SolidModel where
  atlas := range chart
  chartAt y := chart (centre y)
  mem_chart_source := mem_dom_centre
  chart_mem_atlas _ := mem_range_self _

/-- The pair read in a chart is the parametrisation. -/
theorem coe_chart_symm {c : Option Circle × Circle} {X : EuclideanSpace ℝ (Fin 3)} (hX :
    X ∈ target c) (h0 : 0 ≤ X 0) :
    coe ((chart c).symm ((𝓡∂ 3).symm X)) = param c X := by
  have : ((𝓡∂ 3).symm X).1 = X :=
    (𝓡∂ 3).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h0)
  change coe (point (param c ((𝓡∂ 3).symm X).1)) = _
  rw [this, coe_point (param_spec hX h0).1]

instance : IsManifold (𝓡∂ 3) ∞ SolidModel := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
  rintro X ⟨⟨ht, hs⟩, hr⟩
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  have hval : ((𝓡∂ 3).symm X).1 = X :=
    (𝓡∂ 3).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hr)
  have hX : X ∈ target c := hval ▸ ht
  have hd : param c X ∈ dom c' := (coe_chart_symm hX hr) ▸ hs
  have hsm : ContDiffWithinAt ℝ ∞ (fun Z => coord c' (param c Z))
      ((𝓡∂ 3).symm ⁻¹' ((chart c).symm ≫ₕ chart c').source ∩ range (𝓡∂ 3)) X :=
    (((contDiffOn_coord c').contDiffAt ((isOpen_dom c').mem_nhds hd)).comp X
      (contDiff_param c).contDiffAt).contDiffWithinAt
  have heq : ∀ Z ∈ (𝓡∂ 3).symm ⁻¹' ((chart c).symm ≫ₕ chart c').source ∩ range (𝓡∂ 3),
      ((𝓡∂ 3) ∘ ((chart c).symm ≫ₕ chart c') ∘ (𝓡∂ 3).symm) Z = coord c' (param c Z) := by
    rintro Z ⟨⟨hZ, hZs⟩, hZr⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hZr
    have hZv : ((𝓡∂ 3).symm Z).1 = Z :=
      (𝓡∂ 3).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hZr)
    have hZt : Z ∈ target c := hZv ▸ hZ
    have h : coe ((chart c).symm ((𝓡∂ 3).symm Z)) = param c Z := coe_chart_symm hZt hZr
    change ((𝓡∂ 3).symm (coord c' (coe ((chart c).symm ((𝓡∂ 3).symm Z))))).1 = _
    rw [h]
    refine (𝓡∂ 3).right_inv ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (coord_spec (param_spec hZt hZr).1 (h ▸ hZs)).2.1
  exact hsm.congr heq (heq X ⟨⟨ht, hs⟩, by rw [range_modelWithCornersEuclideanHalfSpace]; exact hr⟩)

/-- The preferred extended chart is given by the coordinates. -/
theorem extChartAt_apply (y : SolidModel) {z : SolidModel}
    (hz : coe z ∈ dom (centre y)) :
    extChartAt (𝓡∂ 3) y z = coord (centre y) (coe z) := by
  rw [extChartAt_coe]
  change ((𝓡∂ 3).symm (coord (centre y) (coe z))).1 = _
  refine (𝓡∂ 3).right_inv ?_
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (coord_spec z.2 hz).2.1

/-- A map into the solid torus is smooth where its pair is. -/
theorem contMDiffAt_of_coe {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → SolidModel} {x : M} (h : ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ (fun z => coe (f z)) x) :
    ContMDiffAt I (𝓡∂ 3) ∞ f x := by
  have hc : ContinuousAt f x :=
    isEmbedding_coe.isInducing.continuousAt_iff.2 h.continuousAt
  refine contMDiffAt_iff_target.2 ⟨hc, ?_⟩
  have hd : ∀ᶠ z in 𝓝 x, coe (f z) ∈ dom (centre (f x)) :=
    h.continuousAt.preimage_mem_nhds ((isOpen_dom _).mem_nhds (mem_dom_centre (f x)))
  refine ((((contDiffOn_coord _).contDiffAt
    ((isOpen_dom _).mem_nhds (mem_dom_centre
        (f x)))).contMDiffAt).comp x h).congr_of_eventuallyEq ?_
  filter_upwards [hd] with z hz
  exact extChartAt_apply _ hz

/-- The pair is smooth, with the differential of the parametrisation in the preferred chart. -/
theorem hasMFDerivAt_coe (y : SolidModel) :
    HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y
      (fderiv ℝ (param (centre y)) (coord (centre y) (coe y))) ∧
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) ∞ coe y := by
  obtain ⟨ht, h0, -⟩ := coord_spec y.2 (mem_dom_centre y)
  set X := coord (centre y) (coe y) with hX
  have he : extChartAt (𝓡∂ 3) y y = X := extChartAt_apply y (mem_dom_centre y)
  have hw : writtenInExtChartAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) y coe =ᶠ[𝓝[range (𝓡∂ 3)] X]
      param (centre y) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_target _).mem_nhds ht)] with Z hZr hZ
    rw [range_modelWithCornersEuclideanHalfSpace] at hZr
    exact coe_chart_symm hZ hZr
  have hXr : X ∈ range (𝓡∂ 3) := by rw [range_modelWithCornersEuclideanHalfSpace]; exact h0
  constructor
  · refine ⟨continuous_coe.continuousAt, ?_⟩
    rw [he]
    exact (((contDiff_param _).differentiable (by simp)).differentiableAt.hasFDerivAt
      |>.hasFDerivWithinAt).congr_of_eventuallyEq hw (hw.eq_of_nhdsWithin hXr)
  · refine contMDiffAt_iff.2 ⟨continuous_coe.continuousAt, ?_⟩
    rw [he]
    exact (contDiff_param _).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hw
      (hw.eq_of_nhdsWithin hXr)

/-- The boundary is the torus `‖w‖ = 1`. -/
theorem boundary_eq : (𝓡∂ 3).boundary SolidModel = {y | ‖(coe y).1‖ = 1} := by
  ext y
  change (𝓡∂ 3).IsBoundaryPoint y ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_apply y (mem_dom_centre y),
    frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, mem_ofPred_eq]
  unfold centre
  split_ifs with h
  · change 0 = (coe y).1.re + 2 ↔ _
    simp [h]
  · change 0 = 1 - ‖(coe y).1‖ ↔ _
    constructor <;> intro e <;> linarith

/-- Inside, the disc coordinate has norm less than one. -/
theorem isInteriorPoint_iff (y : SolidModel) :
    (𝓡∂ 3).IsInteriorPoint y ↔ ‖(coe y).1‖ < 1 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  change y ∉ (𝓡∂ 3).boundary SolidModel ↔ _
  rw [boundary_eq, mem_ofPred_eq]
  exact ⟨fun h => (norm_fst y).lt_of_ne h, ne_of_lt⟩

instance : ConnectedSpace SolidModel := by
  have e : range (fun x : Metric.closedBall (0 : ℂ) 1 × Circle => point ((x.1 : ℂ), (x.2 : ℂ))) =
      univ := by
    refine eq_univ_of_forall fun y => ?_
    exact ⟨(⟨(coe y).1, mem_closedBall_zero_iff.2 (norm_fst y)⟩, angle y), point_coe y⟩
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      (((convex_closedBall (0 : ℂ) 1)).isConnected ⟨0, by simp⟩)
  have hc : Continuous fun x : Metric.closedBall (0 : ℂ) 1 × Circle =>
      point ((x.1 : ℂ), (x.2 : ℂ)) := continuousOn_univ.1 (continuousOn_point
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn
    fun x _ => ⟨mem_closedBall_zero_iff.1 x.1.2, Circle.norm_coe x.2⟩)
  exact connectedSpace_iff_univ.2 (e ▸ isConnected_range hc)

/-! ### Orientation -/

/-- The solid torus of revolution. -/
def revolve (p : ℂ × ℂ) : (EuclideanSpace ℝ (Fin 3)) :=
  triple ((2 + p.1.re) * p.2.re) ((2 + p.1.re) * p.2.im) p.1.im

/-- The differential of the solid torus of revolution. -/
def revolveDeriv (p q : ℂ × ℂ) : (EuclideanSpace ℝ (Fin 3)) :=
  triple (q.1.re * p.2.re + (2 + p.1.re) * q.2.re) (q.1.re * p.2.im + (2 + p.1.re) * q.2.im) q.1.im

/-- Revolution is smooth. -/
theorem contDiff_revolve : ContDiff ℝ ∞ revolve := by
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.add (reCLM.contDiff.comp contDiff_fst)).mul
      (reCLM.contDiff.comp contDiff_snd)
  · exact (contDiff_const.add (reCLM.contDiff.comp contDiff_fst)).mul
      (imCLM.contDiff.comp contDiff_snd)
  · exact imCLM.contDiff.comp contDiff_fst

/-- The differential of revolution is as named. -/
theorem fderiv_revolve (p q : ℂ × ℂ) : fderiv ℝ revolve p q = revolveDeriv p q := by
  have hl : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have h1 := ((contDiff_revolve.differentiable (by simp)).differentiableAt (x := p + (0 : ℝ) • q)
    |>.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
  rw [zero_smul, add_zero] at h1
  ext i
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
  refine h2.unique ?_
  have hlin : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  fin_cases i
  · refine ((((hlin p.1.re q.1.re).const_add 2).mul
        (hlin p.2.re q.2.re)).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    · simp [revolveDeriv, triple]
    · simp [revolve, triple]
  · refine ((((hlin p.1.re q.1.re).const_add 2).mul
        (hlin p.2.im q.2.im)).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    · simp [revolveDeriv, triple]
    · simp [revolve, triple]
  · refine ((hlin p.1.im q.1.im).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    · simp [revolveDeriv, triple]
    · simp [revolve, triple]

/-- The coordinates of a vector `(a + b i, i v y)` tangent at `(w, v)` to the solid torus. -/
def tangentCoords (v : ℂ) (q : ℂ × ℂ) : (EuclideanSpace ℝ (Fin 3)) :=
  triple q.1.im q.1.re (q.2 * conj v).im

/-- Three tangent vectors are revolved to a frame with the sign of their coordinates. -/
theorem det_revolveDeriv {p : ℂ × ℂ} (hv : ‖p.2‖ = 1) {q : Fin 3 → ℂ × ℂ}
    (hq : ∀ i, ((q i).2 * conj p.2).re = 0) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => revolveDeriv p (q i)) =
      (2 + p.1.re) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun i => tangentCoords p.2 (q i)) := by
  have hv2 : p.2.re * p.2.re + p.2.im * p.2.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hv, one_pow]
  have hy : ∀ i, (q i).2.re = -p.2.im * ((q i).2 * conj p.2).im ∧
      (q i).2.im = p.2.re * ((q i).2 * conj p.2).im := fun i => by
    have h := hq i
    simp only [mul_re, mul_im, conj_re, conj_im] at h ⊢
    constructor
    · linear_combination -(q i).2.re * hv2 + p.2.re * h
    · linear_combination -(q i).2.im * hv2 + p.2.im * h
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → ℝ, ∀ i, (q i).1.re = A i := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → ℝ, ∀ i, (q i).1.im = B i := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin 3 → ℝ, ∀ i, ((q i).2 * conj p.2).im = T i := ⟨_, fun _ => rfl⟩
  have e1 : (fun i => revolveDeriv p (q i)) = fun i => triple
      (A i * p.2.re - (2 + p.1.re) * p.2.im * T i) (A i * p.2.im + (2 + p.1.re) * p.2.re * T i)
      (B i) := funext fun i => by
    rw [revolveDeriv, (hy i).1, (hy i).2, hA, hB, hT]
    congr 1 <;> ring
  have e2 : (fun i => tangentCoords p.2 (q i)) = fun i => triple (B i) (A i) (T i) :=
    funext fun i => by rw [tangentCoords, hA, hB, hT]
  rw [e1, e2, Basis.det_apply, Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, triple_zero, triple_one, triple_two]
  linear_combination (2 + p.1.re) * (B 0 * (A 1 * T 2 - A 2 * T 1) -
    A 0 * (B 1 * T 2 - B 2 * T 1) + T 0 * (B 1 * A 2 - B 2 * A 1)) * hv2

/-- The differential of the parametrisation. -/
theorem fderiv_param (c : Option Circle × Circle) (X v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ
    (param c) X v =
      (match c.1 with
        | none => (v 0 : ℂ) + (v 1 : ℂ) * I
        | some a => (-(v 0 : ℂ) + ((1 - X 0 : ℝ) : ℂ) * (v 1 : ℂ) * I) *
            ((a : ℂ) * exp ((X 1 : ℂ) * I)),
        (v 2 : ℂ) * I * ((c.2 : ℂ) * exp ((X 2 : ℂ) * I))) := by
  have hi : ∀ i, HasDerivAt (fun t : ℝ => (((X + t • v) i : ℝ) : ℂ)) (v i : ℂ) 0 := fun i => by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (X i)).ofReal_comp
    simpa [PiLp.add_apply, PiLp.smul_apply] using this
  have hl : HasDerivAt (fun t : ℝ => X + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add X
  have h1 := (((contDiff_param c).differentiable (by simp)).differentiableAt
    (x := X + (0 : ℝ) • v) |>.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
  rw [zero_smul, add_zero] at h1
  refine h1.unique ?_
  have he : ∀ i, HasDerivAt (fun t : ℝ => exp ((((X + t • v) i : ℝ) : ℂ) * I))
      ((v i : ℂ) * I * exp ((X i : ℂ) * I)) 0 := fun i => by
    simpa [mul_comm, mul_assoc] using ((hi i).mul_const I).cexp
  have h2 : HasDerivAt (fun t : ℝ => (c.2 : ℂ) * exp ((((X + t • v) 2 : ℝ) : ℂ) * I))
      ((v 2 : ℂ) * I * ((c.2 : ℂ) * exp ((X 2 : ℂ) * I))) 0 := by
    refine ((he 2).const_mul (c.2 : ℂ)).congr_deriv ?_
    ring
  obtain ⟨o, b⟩ := c
  cases o with
  | none =>
    refine HasDerivAt.prodMk ?_ h2
    refine (((hi 0).sub_const 2).add ((hi 1).mul_const I)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp
  | some a =>
    refine HasDerivAt.prodMk ?_ h2
    refine ((((hi 0).const_sub 1).mul ((he 1).const_mul (a :
        ℂ))).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    · simp
      ring
    · simp

/-- The differential of the parametrisation: tangent to the solid torus, and of full rank. -/
theorem fderiv_param_spec (y : SolidModel) :
    (∀ v, ((fderiv ℝ (param (centre y)) (coord (centre y) (coe y)) v).2 *
        conj (coe y).2).re = 0) ∧
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => tangentCoords (coe y).2
        (fderiv ℝ (param (centre y)) (coord (centre y) (coe y))
          (EuclideanSpace.single i 1))) ≠ 0 := by
  obtain ⟨-, -, hX⟩ := coord_spec y.2 (mem_dom_centre y)
  set c := centre y with hc
  set X := coord c (coe y) with hXdef
  have hd := fderiv_param c X
  have hb : (c.2 : ℂ) * exp ((X 2 : ℂ) * I) = (coe y).2 := congrArg Prod.snd hX
  have hn := norm_snd y
  have hv2 : (coe y).2.re * (coe y).2.re + (coe y).2.im * (coe y).2.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hn, one_pow]
  have hsnd : ∀ v : (EuclideanSpace ℝ (Fin 3)), (fderiv ℝ (param c) X v).2 * conj (coe y).2 =
      (v 2 : ℂ) * I := fun v => by
    rw [hd]
    change (v 2 : ℂ) * I * ((c.2 : ℂ) * exp ((X 2 : ℂ) * I)) * conj (coe y).2 = _
    rw [hb, mul_assoc, mul_conj, normSq_eq_norm_sq, hn]
    simp
  refine ⟨fun v => by rw [hsnd]; simp, ?_⟩
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, tangentCoords, hsnd]
  obtain ⟨o, b⟩ := c
  cases o with
  | none =>
    simp only [hd]
    simp [triple]
  | some a =>
    obtain ⟨u, hudef⟩ : ∃ u : ℂ, (a : ℂ) * exp ((X 1 : ℂ) * I) = u := ⟨_, rfl⟩
    have hcol : ∀ v : (EuclideanSpace ℝ (Fin 3)), (fderiv ℝ (param (some a, b)) X v).1 =
        (-(v 0 : ℂ) + ((1 - X 0 : ℝ) : ℂ) * (v 1 : ℂ) * I) * u := fun v => by
      rw [← hudef, hd]
    have hw : (coe y).1 = ((1 - X 0 : ℝ) : ℂ) * u := by
      rw [← hudef]
      exact (congrArg Prod.fst hX).symm
    have hu : u.re * u.re + u.im * u.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, ← hudef]
      simp [norm_exp_ofReal_mul_I, Circle.norm_coe]
    have hr : (1 - X 0) ≠ 0 := fun h => by
      have h0 := (mem_dom_centre y).1
      rw [← hc] at h0
      exact slitPlane_ne_zero h0 (by rw [hw, h]; simp)
    intro e
    refine hr ?_
    simp only [hcol, triple_zero, triple_one, triple_two, PiLp.single_apply] at e
    simp at e
    linear_combination e + (X 0 - 1) * hu

/-- Revolution has bijective differentials on the solid torus. -/
theorem revolve_spec : ContMDiff (𝓡∂ 3) (𝓡 3) 1 (fun y : SolidModel => revolve (coe y)) ∧
    ∀ y : SolidModel, (∀ v, mfderiv (𝓡∂ 3) (𝓡 3) (fun z : SolidModel => revolve (coe z)) y v =
        revolveDeriv (coe y) (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y v)) ∧
      Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (fun z : SolidModel => revolve (coe z)) y) := by
  refine ⟨fun y => (((contDiff_revolve.contMDiff (coe y)).comp y
    (hasMFDerivAt_coe y).2)).of_le (by simp), fun y => ?_⟩
  have h1 := (hasMFDerivAt_coe y).1
  have h := ((contDiff_revolve.differentiable (by simp)).differentiableAt (x := coe y)
    |>.hasFDerivAt.hasMFDerivAt).comp y h1
  have hval : ∀ v, mfderiv (𝓡∂ 3) (𝓡 3) (fun z : SolidModel => revolve (coe z)) y v =
      revolveDeriv (coe y) (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y v) := fun v => by
    rw [show (fun z : SolidModel => revolve (coe z)) = revolve ∘ coe from rfl, h.mfderiv,
      h1.mfderiv]
    exact fderiv_revolve _ _
  refine ⟨hval, ?_⟩
  obtain ⟨hre, hdet⟩ := fderiv_param_spec y
  obtain ⟨L, hL⟩ : ∃ L : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)), ∀ v,
      L v = mfderiv (𝓡∂ 3) (𝓡 3) (fun z : SolidModel => revolve (coe z)) y v :=
    ⟨(mfderiv (𝓡∂ 3) (𝓡 3) (fun z : SolidModel => revolve (coe z)) y).toLinearMap, fun _ => rfl⟩
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hne : B.det (fun i => L (B i)) ≠ 0 := by
    have e : (fun i => L (B i)) = fun i => revolveDeriv (coe y)
        (fderiv ℝ (param (centre y)) (coord (centre y) (coe y)) (EuclideanSpace.single i 1)) := by
      funext i
      refine (hL _).trans ((hval _).trans ?_)
      rw [h1.mfderiv]
      simp [B]
      rfl
    rw [e, det_revolveDeriv (norm_snd y) fun i => hre _]
    exact mul_ne_zero (by linarith [neg_le_of_abs_le ((abs_re_le_norm _).trans (norm_fst y))]) hdet
  have hdetL : LinearMap.det L ≠ 0 := fun h0 => hne (by
    rw [show (fun i => L (B i)) = L ∘ B from rfl, Basis.det_comp, h0, zero_mul])
  have hb : Function.Bijective L :=
    (LinearEquiv.ofIsUnitDet (f := L) (v := B) (v' := B)
      (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hdetL)).bijective
  refine ⟨fun v w e => hb.1 ((hL v).trans (e.trans (hL w).symm)), fun w => ?_⟩
  obtain ⟨v, hv⟩ := hb.2 w
  exact ⟨v, (hL v).symm.trans hv⟩

/-- The orientation of the solid torus. -/
def orientation : Manifold.Orientation (𝓡∂ 3) SolidModel :=
  (Manifold.Orientation.euclidean 3).comap (fun y : SolidModel => revolve (coe y))
    revolve_spec.1 fun y => (revolve_spec.2 y).2

/-- A basis is positive exactly when the coordinates of its images have positive determinant. -/
theorem orientation_eq_iff (y : SolidModel)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) y)) :
    b.orientation = orientation.toFun y ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i : Fin 3 =>
        tangentCoords (coe y).2 (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y
          (b (i.cast finrank_euclideanSpace_fin.symm))) := by
  obtain ⟨hval, -⟩ := revolve_spec.2 y
  obtain ⟨A, hA, hAo'⟩ := Manifold.Orientation.preserves_comap (Manifold.Orientation.euclidean 3)
    (fun z : SolidModel => revolve (coe z)) revolve_spec.1 (fun z => (revolve_spec.2 z).2) y
  have hAo : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
      (orientation.toFun y) =
      (Manifold.Orientation.euclidean 3).toFun (revolve (coe y)) :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo'
  let S : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)
  have hS : (Manifold.Orientation.euclidean 3).toFun (revolve (coe y)) = S.orientation :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation_reindex _).symm
  obtain ⟨bE, hbE1, hbE2⟩ : ∃ bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (EuclideanSpace ℝ (Fin 3)), (∀ k, bE k = A (b k)) ∧
      bE.orientation = _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ
          (Fin 3)))) A b.orientation :=
    ⟨b.map A, fun k => Basis.map_apply _ _ _, Basis.orientation_map _ _⟩
  have h1 : b.orientation = orientation.toFun y ↔ S.orientation = bE.orientation :=
    ⟨fun e => (hbE2.trans ((congrArg _ e).trans (hAo.trans hS))).symm, fun e =>
      (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A).injective
        ((hbE2.symm.trans e.symm).trans (hAo.trans hS).symm)⟩
  refine (h1.trans (Basis.orientation_eq_iff_det_pos S bE)).trans ?_
  have e : S.det bE = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun i : Fin 3 => revolveDeriv (coe y) (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y
        (b (i.cast finrank_euclideanSpace_fin.symm)))) := by
    rw [show S.det = _ from Basis.det_reindex' _ _]
    simp only [AlternatingMap.domDomCongr_apply]
    congr 1
    funext i
    change bE _ = _
    rw [hbE1, hA, ← hval]
    rfl
  have hre : ∀ i : Fin 3, ((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y
      (b (i.cast finrank_euclideanSpace_fin.symm)) : ℂ × ℂ).2 * conj (coe y).2).re = 0 :=
          fun i => by
    rw [(hasMFDerivAt_coe y).1.mfderiv]
    exact (fderiv_param_spec y).1 _
  refine (Iff.of_eq (congrArg (fun r : ℝ => 0 < r)
    (e.trans (det_revolveDeriv (norm_snd y) hre)))).trans (mul_pos_iff_of_pos_left ?_)
  linarith [neg_le_of_abs_le ((abs_re_le_norm _).trans (norm_fst y))]

end SolidModel

end BorderedFloer
