/-
Tests for real fibred classes.
-/
import Canon.Lemmas.CircleFibration.ForwardCone
import Canon.Lemmas.CircleFibration.SmoothForward
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.OverHalfSpaceT2
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.FurtherTheorems.FibredClass.Pullback
import Canon.Lemmas.FurtherTheorems.FibredClass.Torus
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleFibre
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold3.Models.SolidTorus
import Canon.Manifold3.RealClass
import Canon.Manifold3.SmoothlyFibred
import Canon.FurtherTheorems.FibredClass
import Canon.Topology.FibersOverCircle
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for `FurtherTheorems.FibredClass.IsFibred`

* A closed one-form has exactly one class (`existsUnique_represents`), which is additive and zero
  exactly for the differentials of functions (`represents_add`, `represents_zero_iff`); the angular
  form of a map to the circle has the class of the map (`represents_angularForm`).
* Links: the class of a smooth surface bundle over the circle is fibred
  (`isFibred_of_isSmoothlyFibred`), and a fibred integral class of a compact manifold is the class
  of a bundle over the circle (`fibersOverCircle_of_isFibred`).
* The nonzero multiples of a fibred class and the classes that it induces on coverings are fibred
  (`isFibred_smul`, `isFibred_comp_map`).
* Non-examples: the trivial class of a compact manifold is not fibred, although on a ball it is
  represented by the form `dx`, which has no zero (`exists_represents_zero_closedBall`); a manifold
  with a sphere as a component has no fibred class (`not_isFibred_sum_sphere`).
* Examples: the projection of the solid torus (`isFibred_solidTorus`), and on the three-torus classes
  that are no multiples of integral ones (`exists_isFibred_irrational`).
-/

namespace FurtherTheorems.FibredClass.Sanity

open Manifold3 Set
open scoped Manifold ContDiff

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} {η η' : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A one-form is non-degenerate when at every point it is not zero on some vector, tangent to the
boundary if the point lies there. -/
theorem isNondegenerate_iff : IsNondegenerate η ↔ ∀ x, ∃ v : EuclideanSpace ℝ (Fin 3),
    ((𝓡∂ 3).IsBoundaryPoint x → v 0 = 0) ∧ η x ![v] ≠ 0 := by
  constructor
  · rintro ⟨h, hb⟩ x
    by_cases hx : (𝓡∂ 3).IsBoundaryPoint x
    · obtain ⟨w, hw, hw0⟩ := hb x hx
      exact ⟨w, fun _ => (Manifold.mem_boundaryTangentSpace_iff hx w).1 hw, hw0⟩
    · by_contra hc
      push Not at hc
      refine h x (ContinuousAlternatingMap.ext fun v => ?_)
      have h1 := hc (v 0) fun h => absurd h hx
      rwa [show ![v 0] = v from funext fun i => by rw [Subsingleton.elim i 0]; rfl] at h1
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨v, -, hv⟩ := h x
      exact hv (by rw [hx]; rfl)
    · obtain ⟨v, hv, hv0⟩ := h x
      exact ⟨v, (Manifold.mem_boundaryTangentSpace_iff hx v).2 (hv hx), hv0⟩

/-! ### The class of a closed form -/

/-- Property.  The class of a sum of closed forms is the sum of their classes. -/
theorem represents_add {v w : RealFirstCohomology N x₀} (h : Represents η v)
    (h' : Represents η' w) : Represents (η + η') (v + w) := by
  refine ⟨h.1.add h'.1, by rw [Manifold.extDeriv_add h.1 h'.1, h.2.1, h'.2.1, add_zero],
    fun c γ hc hγ => ?_⟩
  have hi := fun {η} {u : RealFirstCohomology N x₀} (hη : Represents η u) =>
    (continuous_speed (exists_isLocalPrimitive hη.1 hη.2.1) hc).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1
  refine (intervalIntegral.integral_add (hi h) (hi h')).trans ?_
  exact congrArg₂ (· + ·) (h.2.2 c γ hc hγ) (h'.2.2 c γ hc hγ)

/-- Property.  The class of a multiple of a closed form is the multiple of its class. -/
theorem represents_smul {v : RealFirstCohomology N x₀} (h : Represents η v) (t : ℝ) :
    Represents (t • η) (t • v) := by
  refine ⟨h.1.const_smul t, by rw [Manifold.extDeriv_smul, h.2.1, smul_zero],
    fun c γ hc hγ => ?_⟩
  refine (intervalIntegral.integral_const_mul t _).trans ?_
  exact congrArg (t * ·) (h.2.2 c γ hc hγ)

/-- Property.  A closed form has at most one class. -/
theorem represents_unique {v w : RealFirstCohomology N x₀} (h : Represents η v)
    (h' : Represents η w) : v = w := by
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a.toMul)
  obtain ⟨c, δ, hc, -, hδ, hh⟩ := Manifold.exists_contMDiff_path_homotopic (I := 𝓡∂ 3) γ
  have h1 := (h.2.2 c δ hc hδ).symm.trans (h'.2.2 c δ hc hδ)
  rw [Path.Homotopic.Quotient.eq.2 hh, hγ] at h1
  exact h1

/-- Value.  The angular form of a smooth map to the circle has the class of the map. -/
theorem represents_angularForm (g : C(N, Circle))
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) :
    Represents (Manifold.angularForm (𝓡∂ 3) fun y => (g y : ℂ)) (realClass
      ((Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀))) := by
  obtain ⟨h1, h2⟩ := CircleLattice.smooth_closed_angularForm hg fun y => Circle.norm_coe _
  refine ⟨h1, h2, fun c γ hc hγ => (integral_angularForm hg hc hγ).trans ?_⟩
  rw [← Circle.ofAdd_round_monodromy_exp]
  rfl

/-- Property.  A closed form has exactly one class. -/
theorem existsUnique_represents (hs : Manifold.IsSmoothForm (𝓡∂ 3) η)
    (hd : Manifold.extDeriv (𝓡∂ 3) η = 0) (x₀ : N) :
    ∃! v : RealFirstCohomology N x₀, Represents η v := by
  obtain ⟨v, hv, -⟩ := exists_periods (exists_isLocalPrimitive hs hd) x₀
  exact ⟨v, ⟨hs, hd, hv⟩, fun w hw => represents_unique hw ⟨hs, hd, hv⟩⟩

/-- Property.  On a connected manifold the closed forms with trivial class are the differentials of
functions. -/
theorem represents_zero_iff [ConnectedSpace N] (x₀ : N) :
    Represents η (0 : RealFirstCohomology N x₀) ↔
      ∃ f : N → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ f ∧ ∀ x v, η x ![v] = mvfderiv (𝓡∂ 3) f x v := by
  constructor
  · intro h
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
    have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨v, hv, hf⟩ := exists_periods (exists_isLocalPrimitive h.1 h.2.1) x₀
    obtain ⟨f, hf⟩ := hf (represents_unique ⟨h.1, h.2.1, hv⟩ h)
    exact ⟨f, fun x => (hf x).self_of_nhds.1, fun x v => ((hf x).self_of_nhds.2 v).symm⟩
  · rintro ⟨f, hf, hη⟩
    exact ⟨(isClosed_of_eq_mvfderiv hf hη).1, (isClosed_of_eq_mvfderiv hf hη).2,
      fun c γ hc hγ => integral_speed_eq_zero hf hη hc hγ⟩

/-- Property.  The nonzero multiples of a fibred class are fibred. -/
theorem isFibred_smul {v : RealFirstCohomology N x₀} (h : IsFibred v) {t : ℝ} (ht : t ≠ 0) :
    IsFibred (t • v) := by
  obtain ⟨η, hη, h0, hb⟩ := h
  refine ⟨t • η, represents_smul hη t, fun x => smul_ne_zero ht (h0 x), fun x hx => ?_⟩
  obtain ⟨w, hw, hw0⟩ := hb x hx
  exact ⟨w, hw, mul_ne_zero ht hw0⟩

/-- Link with `Manifold3.IsSmoothlyFibred`.  The class of a smooth surface bundle over the circle is
fibred. -/
theorem isFibred_of_isSmoothlyFibred {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : IsSmoothlyFibred φ) : IsFibred (realClass φ) := by
  obtain ⟨g, hg, hφ⟩ := h
  have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ) :=
    Circle.contMDiff_of_trivializations (J := 𝓡∂ 2) fun b => by
      obtain ⟨F, _, _, _, e, hb, he, -⟩ := hg b
      exact ⟨F, _, _, e, hb, he⟩
  obtain rfl : (Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀) = φ :=
    MonoidHom.ext hφ
  refine ⟨_, represents_angularForm g hs, isNondegenerate_iff.2 fun x => ?_⟩
  obtain ⟨F, _, _, _, e, hb, -, he⟩ := hg (g x)
  obtain ⟨v, hv, hv0⟩ := Circle.exists_forward_vector_of_trivialization hs e hb he
  refine ⟨v, hv, ?_⟩
  rw [angularForm_eq_angularSpeed hs]
  positivity

/-- Property.  On a compact connected manifold a closed form with an integral class is the angular
form of a map to the circle in this class. -/
theorem exists_angularForm_eq [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : Represents η (realClass φ)) :
    ∃ g : C(N, Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (g y : ℂ)) ∧
      Manifold.angularForm (𝓡∂ 3) (fun y => (g y : ℂ)) = η ∧
      ∀ γ, Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, hg, hφ⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡∂ 3)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) N) φ
  have hgr := represents_angularForm (x₀ := x₀) g hg
  rw [show (Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀) = φ from
    MonoidHom.ext fun γ => (Circle.ofAdd_round_monodromy_exp _ _).trans (hφ γ)] at hgr
  have h0 := represents_add h (represents_smul hgr (-1))
  rw [neg_one_smul, add_neg_cancel] at h0
  obtain ⟨f, hf, hfd⟩ := (represents_zero_iff x₀).1 h0
  obtain ⟨G, hG, hG1, hGd⟩ := CircleLattice.exists_circleMap_add hg (fun y => Circle.norm_coe _) hf
  obtain ⟨G, rfl⟩ : ∃ G' : C(N, Circle), (fun y => (G' y : ℂ)) = G :=
    ⟨⟨fun x => ⟨G x, mem_sphere_zero_iff_norm.2 (hG1 x)⟩, hG.continuous.subtype_mk _⟩, rfl⟩
  have hGη : Manifold.angularForm (𝓡∂ 3) (fun y => (G y : ℂ)) = η := by
    refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
    have h1 := (hGd x (v 0)).trans (congrArg _ (hfd x (v 0)).symm)
    have h2 : ∀ a b : ℝ, a + (b + -1 * a) = b := fun a b => by ring
    rw [show v = ![v 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
    exact h1.trans (h2 _ _)
  refine ⟨G, hG, hGη, fun γ => ?_⟩
  have hGr := represents_angularForm (x₀ := x₀) G hG
  rw [hGη] at hGr
  have h3 := DFunLike.congr_fun (represents_unique hGr h) (.ofMul γ)
  exact Multiplicative.toAdd.injective (Int.cast_injective (α := ℝ) h3)

/-- Link with `Topology.FibersOverCircle`.  On a compact connected manifold a fibred integral class
is the class of a locally trivial map to the circle: the non-degenerate form is integrated to such
a map (Tischler). -/
theorem fibersOverCircle_of_isFibred [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : IsFibred (realClass φ)) :
    Topology.FibersOverCircle φ := by
  obtain ⟨η, hη, hnd⟩ := h
  obtain ⟨g, hg, rfl, hφ⟩ := exists_angularForm_eq hη
  obtain ⟨v, hv, htan, hpos⟩ := Circle.exists_field_angularSpeed_pos hg fun x => by
    obtain ⟨v, hv, hv0⟩ := isNondegenerate_iff.1 hnd x
    rw [angularForm_eq_angularSpeed hg] at hv0
    rcases (right_ne_zero_of_mul hv0).lt_or_gt with h | h
    · refine ⟨(-1 : ℝ) • v, fun hx => by simp [hv hx], ?_⟩
      rw [Circle.angularSpeed_smul]
      linarith
    · exact ⟨v, hv, h⟩
  exact ⟨g, Circle.exists_trivialization_of_angularSpeed_pos hg hv htan hpos, hφ⟩

/-! ### The trivial class and the boundary -/

/-- Property.  The trivial class of a compact connected manifold is not fibred. -/
theorem not_isFibred_zero [T2Space N] [CompactSpace N] [ConnectedSpace N] (x₀ : N) :
    ¬ IsFibred (0 : RealFirstCohomology N x₀) := by
  rw [show (0 : RealFirstCohomology N x₀) = realClass 1 from by ext; simp [realClass]]
  intro h
  obtain ⟨f, hf, hφ⟩ := fibersOverCircle_of_isFibred h
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y, hy⟩ := Circle.exists_map_nhds_ne_of_map_eq_one f x₀ fun γ =>
    (Circle.fundamentalGroupEquiv _).injective <| by
      rw [← Circle.ofAdd_round_monodromy_exp]
      exact (hφ γ).trans (map_one _).symm
  obtain ⟨e, he⟩ := hf (f y)
  exact hy (e.map_proj_nhds (e.mem_source.2 he))

/-- Non-example.  On the closed ball of dimension three the differential `dx` of a coordinate is a
closed form without zeros with trivial class, and the trivial class is not fibred: the restriction
of `dx` to the boundary sphere vanishes at two poles. -/
theorem exists_represents_zero_closedBall (x₀ : Manifold.ClosedBall 3) :
    (∃ η, Represents η (0 : RealFirstCohomology (Manifold.ClosedBall 3) x₀) ∧ ∀ x, η x ≠ 0) ∧
      ¬ IsFibred (0 : RealFirstCohomology (Manifold.ClosedBall 3) x₀) := by
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ fun x : Manifold.ClosedBall 3 => x.val 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contMDiff.comp
      Manifold.ClosedBall.contMDiff_val
  have hd := fun x => Manifold.extDeriv_constOfIsEmpty_apply _ x ((hf x).mdifferentiableAt (by simp))
  refine ⟨⟨_, (represents_zero_iff x₀).2 ⟨_, hf, hd⟩, fun x hx => ?_⟩, not_isFibred_zero x₀⟩
  obtain ⟨v, hv⟩ := (Manifold.ClosedBall.bijective_mvfderiv_val x).2 (EuclideanSpace.single 0 1)
  have h := hd x v
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.hasMFDerivAt.comp x
    ((Manifold.ClosedBall.contMDiff_val x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := congrArg (fun L => L v) h1.mfderiv
  rw [hx] at h
  refine zero_ne_one (h.trans (h2.trans ?_))
  exact (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) hv).trans (by simp)

/-! ### Coverings and components -/

section Pullback

variable {N' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace 3) N']
  [IsManifold (𝓡∂ 3) ∞ N'] {p : C(N', N)}

/-- Property.  The pull-back of a form has the pull-back of its class. -/
theorem represents_pullback (hp : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ p) {y₀ : N'}
    {v : RealFirstCohomology N (p y₀)} (h : Represents η v) :
    Represents (Manifold.pullback (𝓡∂ 3) (𝓡∂ 3) p η)
      (v.comp (MonoidHom.toAdditive (FundamentalGroup.map p y₀))) := by
  refine ⟨h.1.pullback hp, by rw [Manifold.extDeriv_pullback h.1 hp, h.2.1]; rfl,
    fun c γ hc hγ => ?_⟩
  refine Eq.trans ?_ (h.2.2 (p ∘ c) (γ.map p.continuous) (hp.comp hc) fun t => congrArg p (hγ t))
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hm := mfderiv_comp t ((hp (c t)).mdifferentiableAt (by simp))
    ((hc t).mdifferentiableAt (by simp))
  show η (p (c t)) (fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) p (c t) (![mfderiv 𝓘(ℝ) (𝓡∂ 3) c t (1 : ℝ)] i)) =
    η (p (c t)) ![mfderiv 𝓘(ℝ) (𝓡∂ 3) (p ∘ c) t (1 : ℝ)]
  refine congrArg _ (funext fun i => ?_)
  rw [Subsingleton.elim i 0, hm]
  rfl

omit [IsManifold (𝓡∂ 3) ∞ N] [IsManifold (𝓡∂ 3) ∞ N'] in
/-- Property.  The pull-back of a non-degenerate form along a local diffeomorphism is
non-degenerate. -/
theorem isNondegenerate_pullback (hp : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p)
    (h : IsNondegenerate η) : IsNondegenerate (Manifold.pullback (𝓡∂ 3) (𝓡∂ 3) p η) := by
  refine ⟨fun x hx => h.1 (p x) (ContinuousAlternatingMap.ext fun v => ?_), fun x hx => ?_⟩
  · obtain ⟨u, hu⟩ := (hp.mfderivToContinuousLinearEquiv (by simp) x).surjective (v 0)
    have h1 := congrArg (fun L => L ![u]) hx
    rw [show v = fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) p x (![u] i) from funext fun i => by
      rw [Subsingleton.elim i 0]; exact hu.symm]
    exact h1
  · obtain ⟨w, hw, hw0⟩ := h.2 (p x) ((Set.ext_iff.1 (hp.preimage_boundary (by simp)) x).2 hx)
    obtain ⟨v, hv, rfl⟩ := exists_mfderiv_eq hp hw
    refine ⟨v, hv, fun h0 => hw0 (Eq.trans (congrArg _ (funext fun i => ?_)) h0)⟩
    rw [Subsingleton.elim i 0]
    rfl

/-- Property.  The class that a fibred class induces on a covering space, such as a finite cover, is
fibred. -/
theorem isFibred_comp_map (hp : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p) {y₀ : N'}
    {v : RealFirstCohomology N (p y₀)} (h : IsFibred v) :
    IsFibred (v.comp (MonoidHom.toAdditive (FundamentalGroup.map p y₀))) :=
  let ⟨_, hη, hnd⟩ := h
  ⟨_, represents_pullback hp.contMDiff hη, isNondegenerate_pullback hp hnd⟩

end Pullback

/-- Non-example.  A manifold with a three-sphere as a component has no fibred class: on the sphere a
closed form is the differential of a function, and this has a maximum. -/
theorem not_isFibred_sum_sphere
    {x₀ : Torus ⊕ Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (v : RealFirstCohomology _ x₀) : ¬ IsFibred v := by
  rintro ⟨η, hη, hnd⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let S := Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have y : S := Classical.arbitrary S
  let p : C(S, Torus ⊕ S) := ⟨Sum.inr, continuous_inr⟩
  have hp : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p := isLocalDiffeomorphAt_inr
  obtain ⟨w, hw, -⟩ := existsUnique_represents (hη.1.pullback hp.contMDiff)
    (by rw [Manifold.extDeriv_pullback hη.1 hp.contMDiff, hη.2.1]; rfl) y
  refine not_isFibred_zero y ⟨_, ?_, isNondegenerate_pullback hp hnd⟩
  rwa [show (0 : RealFirstCohomology S y) = w from AddMonoidHom.ext fun a => by
    rw [Subsingleton.elim a 0, map_zero, map_zero]]

/-! ### Examples -/

/-- The projection of the solid torus `S¹ × D²` to the circle. -/
noncomputable def solidTorusAngle : C(SolidTorus, Circle) :=
  ⟨SolidTorus.angle, SolidTorus.contMDiff_angle.continuous⟩

attribute [local instance] finrank_real_complex_fact' in
/-- Example.  On the solid torus the class of the projection to the circle is fibred, with discs as
fibres. -/
theorem isFibred_solidTorus (x₀ : SolidTorus) :
    IsFibred (realClass ((Circle.windingNumber (solidTorusAngle x₀)).comp
      (FundamentalGroup.map solidTorusAngle x₀))) := by
  have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (solidTorusAngle y : ℂ) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp SolidTorus.contMDiff_angle
  have key : ∀ x : SolidTorus, ∃ c : ℝ → SolidTorus, ContMDiff 𝓘(ℝ) (𝓡∂ 3) ∞ c ∧ c 0 = x ∧
      (x ∈ (𝓡∂ 3).boundary SolidTorus → ∀ t, c t ∈ (𝓡∂ 3).boundary SolidTorus) ∧
      speed (Manifold.angularForm (𝓡∂ 3) fun y => (solidTorusAngle y : ℂ)) c 0 ≠ 0 := fun x => by
    have hc : ContMDiff 𝓘(ℝ) (𝓡∂ 3) ∞ fun t =>
        SolidTorus.mk (SolidTorus.angle x * Circle.exp t) (SolidTorus.disc x) :=
      SolidTorus.contMDiff_mk
        ((contMDiff_mul_left (I := 𝓡 1) (a := SolidTorus.angle x)).comp contMDiff_circleExp)
        contMDiff_const
    refine ⟨_, hc, by simp, fun hx t => ?_, ?_⟩
    · rw [SolidTorus.boundary_eq] at hx ⊢
      exact hx
    · rw [speed_angularForm_of_turning hs hc (z := solidTorusAngle x) (a := 1)
        fun t => by simp [solidTorusAngle]]
      simp [Real.pi_ne_zero]
  refine ⟨_, represents_angularForm solidTorusAngle hs, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨c, -, rfl, -, hc⟩ := key x
    exact hc (by rw [speed, hx]; rfl)
  · obtain ⟨c, hc, rfl, hb, hc0⟩ := key x
    exact ⟨_, Submodule.subset_span ⟨1, one_pos, c, hc.contMDiffOn, fun t _ => hb hx t, rfl, rfl⟩,
      hc0⟩

/-- The class `[da] + s [db]` of the three-torus with coordinates `a`, `b`, `c` of period one. -/
noncomputable def torusClass (x₀ : Torus) (s : ℝ) : RealFirstCohomology Torus x₀ :=
  realClass ((Circle.windingNumber (torusFirst x₀)).comp (FundamentalGroup.map torusFirst x₀)) +
    s • realClass ((Circle.windingNumber (torusSecond x₀)).comp
      (FundamentalGroup.map torusSecond x₀))

/-- Value.  The form `da + s db` has the class `[da] + s [db]`. -/
theorem represents_torusForm (x₀ : Torus) (s : ℝ) : Represents (torusForm s) (torusClass x₀ s) :=
  represents_add (represents_angularForm torusFirst contMDiff_torusFirst)
    (represents_smul (represents_angularForm torusSecond contMDiff_torusSecond) s)

/-- Example.  On the three-torus every class `[da] + s [db]` is fibred, `s` rational or not. -/
theorem isFibred_threeTorus (x₀ : Torus) (s : ℝ) : IsFibred (torusClass x₀ s) := by
  refine ⟨_, represents_torusForm x₀ s, torusForm_ne_zero s, fun x hx => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact hx.elim

/-- Example.  On the three-torus the fibred class `[da] + √2 [db]` is no multiple of an integral
class. -/
theorem exists_isFibred_irrational : ∃ (x₀ : Torus) (v : RealFirstCohomology Torus x₀),
    IsFibred v ∧ ∀ (t : ℝ) (φ : FundamentalGroup Torus x₀ →* Multiplicative ℤ),
      v ≠ t • realClass φ := by
  let x₀ : Torus := torusCurve (1, 1, 1) 0 0 0
  refine ⟨x₀, _, isFibred_threeTorus _ √2, fun t φ h => ?_⟩
  have key : ∀ m n : ℤ, ∃ k : ℤ, m + √2 * n = t * k := fun m n => by
    have hc := contMDiff_torusCurve (1, 1, 1) (2 * Real.pi * m) (2 * Real.pi * n)
    have he : ∀ k : ℤ, Circle.exp (2 * Real.pi * k) = 1 := fun k => by
      rw [mul_comm, Circle.exp_int_mul_two_pi]
    let γ : Path x₀ x₀ :=
      { toFun := fun u => torusCurve (1, 1, 1) (2 * Real.pi * m) (2 * Real.pi * n) u
        continuous_toFun := hc.continuous.comp continuous_subtype_val
        source' := by simp [torusCurve, x₀]
        target' := by simp [torusCurve, x₀, he] }
    have h1 := (represents_torusForm x₀ √2).2.2 _ γ hc fun _ => rfl
    rw [h] at h1
    refine ⟨_, Eq.trans ?_ h1⟩
    refine Eq.trans ?_ (intervalIntegral.integral_congr fun u _ => (speed_torusForm _ _ _ _ u).symm)
    rw [intervalIntegral.integral_const]
    field_simp
    ring
  obtain ⟨k, hk⟩ := key 1 0
  obtain ⟨l, hl⟩ := key 0 1
  simp only [Int.cast_one, Int.cast_zero, mul_zero, add_zero, zero_add, mul_one] at hk hl
  have hk0 : (k : ℝ) ≠ 0 := fun h0 => by simp [h0] at hk
  refine irrational_sqrt_two ⟨l / k, ?_⟩
  push_cast
  rw [div_eq_iff hk0, hl]
  linear_combination (l : ℝ) * hk

end FurtherTheorems.FibredClass.Sanity
