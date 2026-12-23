/-
Charts and the flat metric on the three-torus of the great circle.
-/
import Mathlib.Tactic
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Sutured.Models.EuclideanTorusClosure

/-!
# The three-torus of the great circle, marked everywhere

The three angles, one of them reversed where the orientation asks for it, make the torus that
closes the exterior of the great circle a bifold without singular points with positive charts,
the flat metric and a constant unit field.  A bundle marked on all of it would extend across the
marking, so there is no marked connection, and without the condition that `w` is a curve every
perturbation would be good and there would be no generator.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module
open InstantonWeb InstantonWeb.FlatModel
open Sutured

noncomputable section

namespace InstantonFloer.Admissible.KnotTorusModel

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The torus. -/
abbrev Torus : Type := EuclideanTorus.Torus

/-- The orientation of the torus as a closure. -/
abbrev torusOrientation : Manifold.Orientation (𝓡 3) Torus :=
  Manifold.OverEuclidean.orientation 3 SolidTorus.torusOrientation

/-- The three angles of a point of space, the first multiplied by `s`. -/
def angles (s : ℝ) (x : Coord 3) : Circle × Circle × Circle :=
  (Circle.exp (s * x 0), Circle.exp (x 1), Circle.exp (x 2))

/-- The covering of the torus by space. -/
def cover (s : ℝ) (x : Coord 3) : Torus := EuclideanTorus.toTorus (SolidTorus.mk3 (angles s x))

/-- The factor by which each angle is multiplied. -/
def factor (s : ℝ) (k : Fin 3) : ℝ := ![s, 1, 1] k

/-- The three angles of a point of the torus, as complex numbers. -/
def phase (y : Torus) : Fin 3 → ℂ :=
  let q := SolidTorus.coord3 (EuclideanTorus.toTorus.symm y)
  ![(q.1 : ℂ), (q.2.1 : ℂ), (q.2.2 : ℂ)]

theorem phase_cover (s : ℝ) (x : Coord 3) (k : Fin 3) :
    phase (cover s x) k = Complex.exp (((factor s k * x k : ℝ) : ℂ) * Complex.I) := by
  simp only [phase, cover, Diffeomorph.symm_apply_apply, SolidTorus.coord3_mk3]
  fin_cases k <;> simp [angles, factor, Circle.coe_exp]

theorem contMDiff_cover (s : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (cover s) := by
  refine EuclideanTorus.toTorus.contMDiff.comp (SolidTorus.contMDiff_mk3.comp ?_)
  have hp : ∀ (k : Fin 3) (c : ℝ),
      ContMDiff (𝓡 3) (𝓡 1) ∞ fun x : Coord 3 => Circle.exp (c * x k) := fun k c =>
    contMDiff_circleExp.comp ((contDiff_const.mul (contDiff_piLp_apply (p := 2))).contMDiff)
  exact (hp 0 s).prodMk ((by simpa using hp 1 1 : ContMDiff (𝓡 3) (𝓡 1) ∞
    fun x : Coord 3 => Circle.exp (x 1)).prodMk (by simpa using hp 2 1))

theorem contMDiff_phase (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => phase y k := by
  have hq := SolidTorus.contMDiff_coord3.comp EuclideanTorus.toTorus.symm.contMDiff
  fin_cases k
  · exact contMDiff_coe_sphere.comp (contMDiff_fst.comp hq)
  · exact contMDiff_coe_sphere.comp ((contMDiff_fst.comp contMDiff_snd).comp hq)
  · exact contMDiff_coe_sphere.comp ((contMDiff_snd.comp contMDiff_snd).comp hq)

/-- The derivative of one angle of the covering. -/
theorem fderiv_phase (s : ℝ) (k : Fin 3) (x v : Coord 3) :
    fderiv ℝ (fun q => phase (cover s q) k) x v =
      Complex.exp (((factor s k * x k : ℝ) : ℂ) * Complex.I) *
        (((factor s k * v k : ℝ) : ℂ) * Complex.I) := by
  let L : Coord 3 →L[ℝ] ℂ :=
    ((EuclideanSpace.proj k : Coord 3 →L[ℝ] ℝ).smulRight ((factor s k : ℂ) * Complex.I))
  have hL : ∀ q : Coord 3, L q = ((factor s k * q k : ℝ) : ℂ) * Complex.I := fun q => by
    show q k • ((factor s k : ℂ) * Complex.I) = _
    rw [Complex.real_smul, Complex.ofReal_mul]
    ring
  have h := (L.hasFDerivAt (x := x)).cexp
  rw [show (fun q => phase (cover s q) k) = fun q => Complex.exp (L q) from
    funext fun q => by rw [phase_cover, hL], h.fderiv]
  simp [hL]

theorem bijective_mfderiv_cover {s : ℝ} (hs : s ≠ 0) (x : Coord 3) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (cover s) x) := by
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) (cover s) x).toLinearMap
  have hi : Function.Injective D := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
    ext k
    have hc := mfderiv_comp x ((contMDiff_phase k _).mdifferentiableAt (by simp))
      ((contMDiff_cover s x).mdifferentiableAt (by simp))
    have he : fderiv ℝ (fun q => phase (cover s q) k) x v = 0 := by
      rw [← mfderiv_eq_fderiv]
      refine (DFunLike.congr_fun hc v).trans ?_
      exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => phase y k) (cover s x)) hv).trans
        (map_zero _)
    rw [fderiv_phase] at he
    have hf : factor s k ≠ 0 := by fin_cases k <;> simp [factor, hs]
    simpa [Complex.exp_ne_zero, hf] using he
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩

/-- The covering is open. -/
theorem isOpenMap_cover {s : ℝ} (hs : s ≠ 0) : IsOpenMap (cover s) := by
  have he : IsOpenMap fun t : ℝ => Circle.exp t := isLocalHomeomorph_circleExp.isOpenMap
  have hscale : IsOpenMap fun t : ℝ => Circle.exp (s * t) :=
    he.comp (Homeomorph.mulLeft₀ s hs).isOpenMap
  have ha : IsOpenMap (angles s) := by
    let split : Coord 3 ≃ₜ ℝ × ℝ × ℝ :=
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun q => WithLp.toLp 2 ![q.1, q.2.1, q.2.2]
        left_inv := fun x => by ext k; fin_cases k <;> simp
        right_inv := fun q => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ((hscale.prodMap (he.prodMap he)).comp split.isOpenMap)
  have hm : IsOpenMap SolidTorus.mk3 :=
    IsOpenMap.of_inverse SolidTorus.contMDiff_coord3.continuous SolidTorus.mk3_coord3
      SolidTorus.coord3_mk3
  exact EuclideanTorus.toTorus.toHomeomorph.isOpenMap.comp (hm.comp ha)

theorem exp_eq_of_cover_eq {s : ℝ} {x y : Coord 3} (h : cover s x = cover s y) (k : Fin 3) :
    Circle.exp (factor s k * x k) = Circle.exp (factor s k * y k) := by
  have := congrArg (fun p => phase p k) h
  simp only [phase_cover] at this
  exact Subtype.ext (by simpa [Circle.coe_exp] using this)

theorem injOn_cover {s : ℝ} (hs : |s| = 1) (c : Coord 3) :
    InjOn (cover s) (Metric.ball c (1 / 2)) := by
  intro x hx y hy h
  refine coord_ext fun k => ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_eq_of_cover_eq h k)
  have hk : |x k - y k| ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) k
  have hd : ‖x - y‖ < 1 := by
    have := dist_triangle_right x y c
    rw [← dist_eq_norm]
    rw [Metric.mem_ball] at hx hy
    linarith
  have hf : |factor s k| = 1 := by fin_cases k <;> simp [factor, hs]
  have hlt : |(m : ℝ) * (2 * Real.pi)| < 1 := by
    have : (m : ℝ) * (2 * Real.pi) = factor s k * (x k - y k) := by rw [mul_sub]; linarith
    rw [this, abs_mul, hf, one_mul]
    linarith
  obtain rfl : m = 0 := by
    by_contra hm0
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    nlinarith [Real.pi_gt_three]
  have : factor s k ≠ 0 := fun e => by simp [e] at hf
  exact mul_left_cancel₀ this (by simpa using hm)

/-- Translations between two points over one point of the torus commute with the covering. -/
theorem cover_add {s : ℝ} {x y : Coord 3} (h : cover s x = cover s y) (z : Coord 3) :
    cover s (z + (y - x)) = cover s z := by
  have e := exp_eq_of_cover_eq h
  have key : ∀ k, Circle.exp (factor s k * (z + (y - x)) k) = Circle.exp (factor s k * z k) := by
    intro k
    rw [show factor s k * (z + (y - x)) k =
      factor s k * z k + (factor s k * y k - factor s k * x k) by simp; ring,
      Circle.exp_add, Circle.exp_sub, e k, div_self', mul_one]
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  simp [factor] at h0 h1 h2
  simp [cover, angles, h0, h1, h2]

/-- The atlas by the balls of radius one half. -/
def atlas {s : ℝ} (hs : |s| = 1) : BifoldAtlas 3 (𝓡 3) Torus (∅ : Set Torus) where
  Index := Coord 3
  axes _ := ∅
  card_axes _ := by simp
  domain c := Metric.ball c (1 / 2)
  isOpen_domain _ := Metric.isOpen_ball
  stable_domain _ _ hg _ hx := by simpa [mem_signGroup_empty.1 hg] using hx
  chart _ := cover s
  continuousOn_chart _ := (contMDiff_cover s).continuous.continuousOn
  isOpen_image _ U hU _ := isOpenMap_cover (fun e => by simp [e] at hs) U hU
  chart_eq_iff c x hx y hy := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using (injOn_cover hs c hx hy h).symm⟩
    · rintro ⟨g, hg, rfl⟩
      simp [mem_signGroup_empty.1 hg]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := by
    have hs0 : s ≠ 0 := fun e => by simp [e] at hs
    obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ q, EuclideanTorus.toTorus (SolidTorus.mk3 q) = p :=
      ⟨SolidTorus.coord3 (EuclideanTorus.toTorus.symm p), by simp⟩
    obtain ⟨ta, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ a) |>.imp fun _ h => h.2
    obtain ⟨tb, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ b) |>.imp fun _ h => h.2
    obtain ⟨tc, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ c) |>.imp fun _ h => h.2
    refine ⟨WithLp.toLp 2 ![ta / s, tb, tc], WithLp.toLp 2 ![ta / s, tb, tc],
      Metric.mem_ball_self (by norm_num), ?_⟩
    simp [cover, angles, mul_div_cancel₀ _ hs0]
  contMDiffAt_chart _ x _ _ := contMDiff_cover s x
  bijective_mfderiv _ x _ _ := bijective_mfderiv_cover (fun e => by simp [e] at hs) x
  exists_lift c c' x hx y hy h :=
    ⟨Metric.ball c (1 / 2) ∩ (fun z => z + (y - x)) ⁻¹' Metric.ball c' (1 / 2),
      fun z => z + (y - x), Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)),
      ⟨hx, by simpa using hy⟩, inter_subset_left, by simp, fun z hz => hz.2, by fun_prop,
      fun r _ => cover_add h r⟩

variable {s : ℝ} (hs : |s| = 1)

/-- The changes of charts have the differential one. -/
theorem fderiv_lift {i j : (atlas hs).Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : (atlas hs).IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    fderiv ℝ ψ r = ContinuousLinearMap.id ℝ (Coord 3) := by
  obtain ⟨hU, -, -, hsm, hc⟩ := hl
  have hψ : DifferentiableAt ℝ ψ r :=
    (hsm.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
  refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
  have hp : Differentiable ℝ fun q => phase (cover s q) k :=
    ((contMDiff_phase k).comp (contMDiff_cover s)).contDiff.differentiable (by simp)
  have he : ((fun q => phase (cover s q) k) ∘ ψ) =ᶠ[𝓝 r] fun q => phase (cover s q) k := by
    filter_upwards [hU.mem_nhds hr] with q hq
    exact congrArg (fun p => phase p k) (hc q hq)
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_comp r (hp _) hψ, ContinuousLinearMap.comp_apply, fderiv_phase, fderiv_phase,
    show Complex.exp (((factor s k * ψ r k : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((factor s k * r k : ℝ) : ℂ) * Complex.I) by
        rw [← phase_cover, ← phase_cover, show cover s (ψ r) = cover s r from hc r hr]] at hd
  have hf : factor s k ≠ 0 := by
    have : s ≠ 0 := fun e => by simp [e] at hs
    fin_cases k <;> simp [factor, this]
  simpa [Complex.exp_ne_zero, hf] using hd

theorem jacobian_lift {i j : (atlas hs).Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : (atlas hs).IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) : jacobian ψ r = 1 := by
  ext a b
  simp [jacobian, fderiv_lift hs hl hr, Matrix.one_apply]

theorem isOriented_atlas : (atlas hs).IsOriented := fun i j V ψ hl r hr => by
  simp [jacobian_lift hs hl hr]

/-- The flat metric. -/
def metric : BifoldMetric (atlas hs) where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by simp [jacobian_lift hs hl hr]

/-- The field along the first angle. -/
def field : UnitField (metric hs) where
  toFun _ _ := EuclideanSpace.single 0 1
  contDiffOn_toFun _ := contDiffOn_const
  unit _ x _ := by
    show ∑ μ, ∑ ν, (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * _ * _ = 1
    simp [Matrix.one_apply]
  fderiv_lift i j U ψ hl r hr := by
    rw [fderiv_lift hs hl hr]
    rfl

/-- Marked everywhere the torus carries no marked connection. -/
theorem isEmpty_markedConnection :
    IsEmpty (MarkedConnection (atlas hs) (univ : Set Torus) univ) := by
  refine ⟨fun c => ?_⟩
  refine (c.isMarking.2 (cover s 0) ⟨⟨mem_univ _, mem_univ _⟩, notMem_empty _⟩).2
    (cover s '' Metric.ball 0 (1 / 2))
    (isOpenMap_cover (fun e => by simp [e] at hs) _ Metric.isOpen_ball)
    ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩ (by simp)
    { pieces := {((0 : Coord 3), Metric.ball (0 : Coord 3) (1 / 2))}
      isOpen_piece := by
        rintro p rfl
        exact ⟨Metric.isOpen_ball, fun x hx => ⟨⟨hx, isFree_empty x⟩, x, hx, rfl⟩⟩
      exists_piece := by
        rintro m ⟨x, hx, rfl⟩
        exact ⟨_, rfl, x, hx, rfl⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := by
        rintro p rfl q rfl x hx y hy h
        obtain rfl := injOn_cover hs 0 hx hy h
        rw [c.bundle.transition_self _ x ⟨hx, isFree_empty x⟩]
        exact liftsRotation_one
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => one_mul 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const } ?_
  exact ⟨fun _ _ _ _ => 1, fun _ _ _ _ _ _ _ _ _ hT => absurd (mem_univ _) hT.2,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT => absurd (mem_univ _) hT.2,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩

/-- The coordinate frame of space, numbered by the dimension. -/
def stdFrame : Basis (Fin (finrank ℝ (Coord 3))) ℝ (Coord 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin).symm

/-- The orientation of space of the coordinate frame. -/
def spaceOrientation : Manifold.Orientation (𝓡 3) (Coord 3) :=
  Manifold.Orientation.ofModel (𝓡 3) stdFrame.orientation

/-- The reflection of the first coordinate. -/
def flip : Coord 3 →L[ℝ] Coord 3 :=
  LinearMap.toContinuousLinearMap
    (stdFrame.constr ℝ fun k =>
      if (Fin.cast finrank_euclideanSpace_fin k : Fin 3) = 0 then -stdFrame k else stdFrame k)

theorem stdFrame_apply (k : Fin (finrank ℝ (Coord 3))) :
    stdFrame k = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) 1 := by
  simp [stdFrame]

theorem flip_apply (x : Coord 3) : flip x = WithLp.toLp 2 ![-x 0, x 1, x 2] := by
  have h : (flip : Coord 3 →ₗ[ℝ] Coord 3) =
      { toFun := fun q => WithLp.toLp 2 ![-q 0, q 1, q 2]
        map_add' := fun a b => by ext k; fin_cases k <;> simp; ring
        map_smul' := fun a b => by ext k; fin_cases k <;> simp } := by
    refine stdFrame.ext fun k => ?_
    show stdFrame.constr ℝ _ (stdFrame k) = WithLp.toLp 2 _
    rw [Basis.constr_basis, stdFrame_apply]
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast finrank_euclideanSpace_fin.symm j = k :=
      ⟨Fin.cast finrank_euclideanSpace_fin k, rfl⟩
    ext l
    fin_cases j <;> fin_cases l <;> simp
  exact DFunLike.congr_fun h x

/-- A family of vectors that a linear isomorphism makes of a positive basis is positive. -/
theorem frameSign_of_map {o o' : _root_.Orientation ℝ (Coord 3) (Fin (finrank ℝ (Coord 3)))}
    {b : Basis (Fin (finrank ℝ (Coord 3))) ℝ (Coord 3)} (hb : b.orientation = o)
    (A : Coord 3 ≃ₗ[ℝ] Coord 3) (h : finrank ℝ (Coord 3) = finrank ℝ (Coord 3))
    (ho : _root_.Orientation.reindex ℝ (Coord 3) (finCongr h)
      (_root_.Orientation.map (Fin (finrank ℝ (Coord 3))) A o) = o')
    {v : Fin (finrank ℝ (Coord 3)) → Coord 3} (hv : ∀ k, v k = A (b k)) :
    Manifold.frameSign o' v = 1 := by
  rw [show v = ⇑((b.map A).reindex (finCongr h)) from funext fun k => by
    rw [hv, Basis.reindex_apply, Basis.map_apply]
    rfl]
  refine Manifold.frameSign_basis_of_eq ?_
  rw [Basis.orientation_reindex, Basis.orientation_map, hb, ho]

theorem flip_stdFrame (k : Fin (finrank ℝ (Coord 3))) :
    flip (stdFrame k) = stdFrame.unitsSMul
      (Function.update 1 (Fin.cast finrank_euclideanSpace_fin.symm 0) (-1)) k := by
  rw [Basis.unitsSMul_apply]
  show stdFrame.constr ℝ _ (stdFrame k) = _
  rw [Basis.constr_basis]
  by_cases hk : k = Fin.cast finrank_euclideanSpace_fin.symm 0
  · subst hk
    simp
  · have hk' : ¬(Fin.cast finrank_euclideanSpace_fin k : Fin 3) = 0 := fun e =>
      hk (Fin.ext (by simpa [Fin.ext_iff] using e))
    rw [Function.update_of_ne hk, if_neg hk']
    simp

/-- One of the two coverings respects the orientations: a sign for which the charts are positive. -/
theorem exists_isPositiveAtlas :
    ∃ (s : ℝ) (hs : |s| = 1), IsPositiveAtlas torusOrientation (atlas hs) := by
  have h1 : ∀ x, ContMDiffAt (𝓡 3) (𝓡 3) 1 (cover 1) x :=
    fun x => (contMDiff_cover 1 x).of_le (by simp)
  have hb := bijective_mfderiv_cover (s := 1) one_ne_zero
  rcases Manifold.Orientation.preservesAt_or_neg spaceOrientation torusOrientation (hb 0)
    with h | h
  · refine ⟨1, abs_one, fun i => ⟨convex_ball (E := Coord 3) i _, fun x _ => ?_⟩⟩
    obtain ⟨A, hA, ho⟩ := h.of_isPreconnected isPreconnected_univ (fun y _ => h1 y)
      (fun y _ => hb y) (mem_univ _) (mem_univ x)
    refine frameSign_of_map (b := stdFrame) rfl A A.finrank_eq ho fun k => ?_
    exact ((hA _).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) (cover 1) x) (stdFrame_apply k))).symm
  · refine ⟨-1, by norm_num, fun i => ⟨convex_ball (E := Coord 3) i _, fun x _ => ?_⟩⟩
    obtain ⟨A, hA, ho⟩ := h.of_isPreconnected isPreconnected_univ (fun y _ => h1 y)
      (fun y _ => hb y) (mem_univ _) (mem_univ (flip x))
    have hcomp : cover (-1) = cover 1 ∘ flip := by
      funext q
      simp [cover, angles, flip_apply]
    have hp : cover 1 (flip x) = cover (-1) x := by rw [hcomp]; rfl
    let o' : _root_.Orientation ℝ (Coord 3) (Fin (finrank ℝ (Coord 3))) :=
      torusOrientation.toFun (cover 1 (flip x))
    have hsign : Manifold.frameSign o' (fun k => mfderiv (𝓡 3) (𝓡 3) (cover (-1)) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1 := by
      refine frameSign_of_map (b := stdFrame.unitsSMul
        (Function.update 1 (Fin.cast finrank_euclideanSpace_fin.symm 0) (-1)))
        (o := -stdFrame.orientation) (Basis.orientation_neg_single _ _) A A.finrank_eq ?_
        fun k => ?_
      · exact ((congrArg _ (_root_.Orientation.map_neg _ _)).trans
          (_root_.Orientation.reindex_neg _ _)).trans ((congrArg (fun z => -z) ho).trans
            (neg_neg (torusOrientation.toFun (cover 1 (flip x)))))
      · rw [hcomp]
        have hc := DFunLike.congr_fun (mfderiv_comp x ((contMDiff_cover 1 _).mdifferentiableAt
          (by simp)) flip.differentiableAt.mdifferentiableAt) (stdFrame k)
        refine (congrArg (mfderiv (𝓡 3) (𝓡 3) (cover 1 ∘ flip) x) (stdFrame_apply k)).symm.trans
          (hc.trans ?_)
        refine Eq.trans ?_ (congrArg A (flip_stdFrame k))
        show mfderiv (𝓡 3) (𝓡 3) (cover 1) (flip x) (mfderiv (𝓡 3) (𝓡 3) flip x (stdFrame k)) = _
        rw [mfderiv_eq_fderiv, flip.fderiv]
        exact (hA _).symm
    show Manifold.frameSign (torusOrientation.toFun (cover (-1) x)) _ = 1
    rw [← hp]
    exact hsign

/-- The surface of the closure has infinitely many points: a circle of it is parametrised. -/
theorem infinite_surface : EuclideanTorus.torusClosure.surface.Infinite := by
  have hmem : ∀ t : ℝ, EuclideanTorus.toTorus (SolidTorus.mk3
      (Circle.exp Real.pi, Circle.exp t, 1)) ∈ EuclideanTorus.torusClosure.surface := by
    intro t
    have e : EuclideanTorus.torusClosure.surface =
        EuclideanTorus.toTorus.toHomeomorph '' SolidTorus.closure.surface := by
      show (_ ∪ _ : Set EuclideanTorus.Torus) = _
      simp only [SuturedManifold.Closure.surface, image_union, ← image_comp]
      rfl
    rw [e, EuclideanTorus.surface_closure]
    exact ⟨_, by simp, rfl⟩
  have hinj : InjOn (fun t : ℝ => EuclideanTorus.toTorus (SolidTorus.mk3
      (Circle.exp Real.pi, Circle.exp t, 1))) (Ioo (0 : ℝ) 1) := by
    intro t ht u hu e
    have e' := congrArg (fun q : Circle × Circle × Circle => q.2.1)
      (SolidTorus.mk3_injective (EuclideanTorus.toTorus.injective e))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e'
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith [ht.1, hu.2, Real.pi_gt_three]
    · simpa [hm0] using hm
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [ht.2, hu.1, Real.pi_gt_three]
  exact ((Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image hinj).mono
    (image_subset_iff.2 fun t _ => hmem t)

end InstantonFloer.Admissible.KnotTorusModel

end
