/-
Tests for the gauge action, the holonomy, the pairing and the two-form on connections.
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Geometry.Manifold.LoopGroup.LoopManifold.Sanity
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceFibre
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneForm
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneRotationLoopSpace
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyEquivariance
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TwoFormOnCircle
import Canon.Lemmas.Geometry.Manifold.LoopGroup.VelocityCurve
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CoadjointOrbitExample
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action
import Canon.Lemmas.Checks.LoopGroup.HolonomyManifolds
import Canon.Lemmas.FurtherNotions.LoopGroup.MirrorPlane
import Canon.Lemmas.FurtherNotions.LoopGroup.ModelSpaceForms
import Canon.Lemmas.FurtherNotions.LoopGroup.OnePointGroup
import Canon.Lemmas.FurtherNotions.LoopGroup.UnclosedForm
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceModels
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TwoFormAtZero

/-!
# Tests for loop groups and connections

A loop `t ↦ c t` of a one-parameter subgroup with velocity `v` has logarithmic derivative the
constant `v`, moves the zero connection to `-v`, and the constant connection `v` has holonomy
`c`; the pairing of functions is the integral of their product, in coefficients it
joins degree `n` to degree `-n`, and it embeds the connections in the dual of the loop algebra;
at the zero connection the two-form is `(1/2) ∫ ((∫ α, β) - (∫ β, α))`.  With the generating
fields of `exp (t ξ)` the contraction formula holds, so `σ + Ψ^* ϖ` is horizontal for the based loops; with the other
sign, `-σ + Ψ^* ϖ`, it is horizontal at no point, as on the orbit of `SU(2)`.  The based loops act
freely on such a space, and its model is complete: an incomplete symplectic space and a half-plane
are none.  For the one-point group these spaces are the weakly symplectic Banach manifolds.  The
holonomy manifold is unique up to one isomorphism, and it is that of spaces of several models.
-/

namespace LieGroup.LoopGroupSanity

open Set Function SobolevCircle Filter MeasureTheory
open scoped Manifold ContDiff Topology Quaternion Matrix.Norms.L2Operator

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

omit [FiniteDimensional ℝ E] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] hs in
/-- The loop of a smooth periodic path. -/
theorem exists_smoothLoop {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (hp : Periodic c 1) :
    ∃ γ : SobolevLoop E G s, ∀ t : ℝ, γ (t : AddCircle (1 : ℝ)) = c t :=
  SobolevLoop.exists_apply_eq hc hp

/-- The logarithmic derivative satisfies the chain rule, and only it does. -/
theorem isRightLogDeriv_rightLogDeriv (γ : SobolevLoop E G s) :
    γ.IsRightLogDeriv γ.rightLogDeriv ∧ ∀ η, γ.IsRightLogDeriv η → η = γ.rightLogDeriv :=
  (SobolevLoop.existsUnique_isRightLogDeriv γ).choose_spec

/-- A constant loop has logarithmic derivative zero. -/
theorem rightLogDeriv_const {γ : SobolevLoop E G s} {g : G} (h : ∀ x, γ x = g) :
    γ.rightLogDeriv = 0 :=
  ((isRightLogDeriv_rightLogDeriv γ).2 0 fun V _ _ _ f hf => by
    have hc : γ.comp f hf = Vec.const (1 : ℝ) (f g) :=
      Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [h]
    rw [map_zero, hc, Vec.deriv_const _ hs.out (LoopGauge.abs_sub_one_le hs.out)]).symm

/-- **The loop of a one-parameter subgroup** has constant logarithmic derivative its velocity. -/
theorem rightLogDeriv_oneParameter {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c)
    (h : ∀ t u, c (t + u) = c t * c u) (hp : Periodic c 1) {v : E}
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v) {γ : SobolevLoop E G s}
    (hγ : ∀ t : ℝ, γ (t : AddCircle (1 : ℝ)) = c t) :
    γ.rightLogDeriv = Vec.const (1 : ℝ) v :=
  ((isRightLogDeriv_rightLogDeriv γ).2 _
    (SobolevLoop.isRightLogDeriv_oneParameter hc h hp hv hγ)).symm

/-- Constant loops act by the adjoint action of their value. -/
theorem gaugeAction_const {γ : SobolevLoop E G s} {g : G} (h : ∀ x, γ x = g) (a : LoopAlgebra E s) :
    γ.gaugeAction (Vec.incl (sub_le_self s zero_le_one) a) =
      Vec.incl (sub_le_self s zero_le_one) (Vec.map (adjointMap E g) a) := by
  rw [SobolevLoop.gaugeAction, rightLogDeriv_const h, sub_zero,
    ← Vec.incl_bilin _ hs.out (LoopGauge.abs_sub_one_le hs.out) (LoopGauge.abs_self_le hs.out)]
  exact congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [h])

/-- The loop of a one-parameter subgroup moves the zero connection to minus its velocity. -/
theorem gaugeAction_oneParameter_zero {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c)
    (h : ∀ t u, c (t + u) = c t * c u) (hp : Periodic c 1) {v : E}
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v) {γ : SobolevLoop E G s}
    (hγ : ∀ t : ℝ, γ (t : AddCircle (1 : ℝ)) = c t) :
    γ.gaugeAction 0 = -Vec.const (1 : ℝ) v := by
  rw [SobolevLoop.gaugeAction, rightLogDeriv_oneParameter hc h hp hv hγ, map_zero, zero_sub]

omit [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- The pairing with a connection of class `H^s` is the integral of the product. -/
theorem loopPairing_incl (m : OrthogonalStructure 𝓘(ℝ, E) G) (a ξ : LoopAlgebra E s) :
    loopPairing m (Vec.incl (sub_le_self s zero_le_one) a) ξ =
      ∫ t in (0 : ℝ)..1, m.formCLM (Vec.vals hs.out ξ (t : AddCircle (1 : ℝ)))
        (Vec.vals hs.out a (t : AddCircle (1 : ℝ))) := by
  rw [loopPairing, ← Vec.incl_bilin _ hs.out (LoopGauge.abs_sub_one_le hs.out)
    (LoopGauge.abs_self_le hs.out), Vec.mean_incl,
    Vec.mean_bilin_eq_integral (1 : ℝ) _ hs.out hs.out]
  simp

omit [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- The connections embed by the pairing in the topological dual of the loop algebra: the pairing
is continuous and bilinear and only the zero connection pairs to zero with every element. -/
theorem loopPairing_embeds (m : OrthogonalStructure 𝓘(ℝ, E) G) :
    ∃ L : LoopConnection E s →L[ℝ] LoopAlgebra E s →L[ℝ] ℝ,
      Injective L ∧ ∀ A ξ, L A ξ = loopPairing m A ξ := by
  refine ⟨(ContinuousLinearMap.compL ℝ (LoopAlgebra E s) (Vec ℝ (s - 1)) ℝ Vec.mean).comp
    (Vec.bilin m.formCLM hs.out (LoopGauge.abs_sub_one_le hs.out)).flip,
    (injective_iff_map_eq_zero _).2 fun A hA => ?_, fun A ξ => rfl⟩
  exact Vec.eq_zero_of_forall_mean_bilin m.formCLM hs.out (LoopGauge.abs_sub_one_le hs.out)
    (fun w hw => m.nondegenerate.2 w hw) A fun ξ => DFunLike.congr_fun hA ξ

omit [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- The pairing in Fourier coefficients: the degree `n` of the loop meets the degree `-n` of the
connection, through the inner products of the basis vectors. -/
theorem loopPairing_eq_tsum_coeff (m : OrthogonalStructure 𝓘(ℝ, E) G) (A : LoopConnection E s)
    (ξ : LoopAlgebra E s) :
    ((loopPairing m A ξ : ℝ) : ℂ) = ∑ i, ∑ j,
      (m.form (Module.finBasis ℝ E i) (Module.finBasis ℝ E j) : ℂ) *
        ∑' n : ℤ, LoopAlgebra.coeff ξ i n * A.coeff j (-n) := by
  have hB : loopPairing m A ξ = ∑ i, ∑ j, m.form (Module.finBasis ℝ E i) (Module.finBasis ℝ E j) *
      Space.constCoeff (Space.mul hs.out (LoopGauge.abs_sub_one_le hs.out) (ξ i) (A j)) := by
    refine (Vec.coordEquiv ℝ).injective (funext fun k => ?_)
    rw [loopPairing, Vec.coord_mean, Vec.bilin_apply]
    simp only [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hc : ∀ x y : ℝ, Vec.coordEquiv ℝ x k * y = Vec.coordEquiv ℝ (x * y) k := fun x y => by
      rw [mul_comm x y, ← smul_eq_mul y x, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact hc _ _
  simp [hB, Space.ofReal_constCoeff, Space.coeff_mul, LoopAlgebra.coeff, LoopConnection.coeff]

omit [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- On functions the pairing is symmetric. -/
theorem loopPairing_incl_comm (m : OrthogonalStructure 𝓘(ℝ, E) G) (a ξ : LoopAlgebra E s) :
    loopPairing m (Vec.incl (sub_le_self s zero_le_one) a) ξ =
      loopPairing m (Vec.incl (sub_le_self s zero_le_one) ξ) a := by
  rw [loopPairing_incl, loopPairing_incl]
  exact intervalIntegral.integral_congr fun t _ => m.isSymm.eq _ _

/-- The holonomy is the continuous extension of the parallel transport, and the only one. -/
theorem isHolonomy_loopHolonomy :
    IsHolonomy (loopHolonomy : LoopConnection E s → ℝ → G) ∧
      ∀ F : LoopConnection E s → ℝ → G, IsHolonomy F → F = loopHolonomy :=
  existsUnique_isHolonomy.choose_spec

/-- The holonomy of the constant connection `v` is the one-parameter subgroup of velocity `v`. -/
theorem loopHolonomy_const {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c)
    (h : ∀ t u, c (t + u) = c t * c u) {v : E}
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v) (t : ℝ) :
    loopHolonomy (Vec.const (1 : ℝ) v : LoopConnection E s) t = c t :=
  isHolonomy_loopHolonomy.1.apply_const hc h hv t

/-- The trivial connection has trivial holonomy. -/
theorem loopHolonomy_zero (t : ℝ) : (loopHolonomy (0 : LoopConnection E s) t : G) = 1 := by
  have h := loopHolonomy_const (E := E) (G := G) (s := s) (c := fun _ : ℝ => (1 : G))
    contMDiff_const (fun _ _ => (one_mul 1).symm) (v := (0 : E))
    (by rw [mfderiv_const]; rfl) t
  rwa [map_zero] at h

/-- Every connection, also one that is a distribution, has holonomy `1` at the time `0`. -/
theorem loopHolonomy_time_zero (a : LoopConnection E s) : (loopHolonomy a 0 : G) = 1 :=
  congrFun (Vec.eq_of_forall_incl ((isHolonomy_loopHolonomy (E := E) (G := G)).1.1 0)
    continuous_const (sub_le_self s zero_le_one)
    fun b => ((isHolonomy_loopHolonomy (E := E) (G := G)).1.2 b).1) a

/-- As the connection is periodic, one more turn puts the holonomy before the transport. -/
theorem loopHolonomy_add_one (a : LoopConnection E s) (t : ℝ) :
    (loopHolonomy a (t + 1) : G) = loopHolonomy a 1 * loopHolonomy a t := by
  have hH := (isHolonomy_loopHolonomy (E := E) (G := G) (s := s)).1
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine congrFun (Vec.eq_of_forall_incl (hH.1 (t + 1)) ((hH.1 1).mul (hH.1 t))
    (sub_le_self s zero_le_one) fun b => ?_) a
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  set y := (loopHolonomy (Vec.incl (sub_le_self s zero_le_one) b : LoopConnection E s) : ℝ → G)
  have hd := hasDerivAt_rep_of_isLoopTransport hι he (hH.2 b)
  have hz : ∀ u : ℝ, HasDerivAt (fun u => ι (y (u + 1)) * star (ι (y u))) 0 u := fun u => by
    refine (((hd (u + 1)).comp_add_const u 1).mul (hd u).star).congr_deriv ?_
    rw [star_mul, LoopGauge.star_eq_neg_of_mem hu h𝔤 (e _).2]
    simp only [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
    noncomm_ring
  have hk := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt) (fun u => (hz u).deriv) t 0
  rw [show y 0 = 1 from (hH.2 b).1, map_one, star_one, mul_one] at hk
  refine hinj ?_
  show ι (y (t + 1)) = ι (y 1 * y t)
  rw [zero_add] at hk
  rw [map_mul, ← hk, mul_assoc, (Unitary.mem_iff.1 (hu (y t))).1, mul_one]

/-- The two-form is continuous and equals the integral on data of class `H^s`. -/
theorem isLoopConnectionForm_loopConnectionForm (m : OrthogonalStructure 𝓘(ℝ, E) G) :
    IsLoopConnectionForm (s := s) m loopHolonomy (loopConnectionForm (s := s) m) ∧
      ∀ ϖ, IsLoopConnectionForm (s := s) m loopHolonomy ϖ → ϖ = loopConnectionForm m :=
  (existsUnique_isLoopConnectionForm m (existsUnique_isHolonomy (s := s)).choose_spec.1).choose_spec

/-- The velocity is the differential of evaluation at each point. -/
theorem vals_velocity (X : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s))
    (x : AddCircle (1 : ℝ)) : Vec.vals hs.out (SobolevLoop.velocity X) x =
      mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (SobolevLoop.evalHom (E := E) (G := G) x) 1 X :=
  SobolevLoop.existsUnique_velocity.choose_spec.1 X x

/-- The velocity of a smooth curve of loops through the unit is, at each point of the circle, the
velocity of the curve of values, whatever charts the loop group has. -/
theorem vals_velocity_curve {c : ℝ → SobolevLoop E G s}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, LoopAlgebra E s) ∞ c) (h0 : c 0 = 1) (x : AddCircle (1 : ℝ)) :
    (Vec.vals hs.out (SobolevLoop.velocity (E := E) (G := G)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LoopAlgebra E s) c 0 (1 : ℝ))) x : E) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => c t x) 0 (1 : ℝ) :=
  SobolevLoop.vals_velocity_curve ((hc 0).mdifferentiableAt (by simp)) h0 x

/-- The curve of constant loops along a one-parameter subgroup of velocity `v` has as velocity the
constant `v`. -/
theorem velocity_constant_oneParameter {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c)
    (h0 : c 0 = 1) {v : E} (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v)
    {k : ℝ → SobolevLoop E G s} (hk : ∀ t x, k t x = c t) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, LoopAlgebra E s) ∞ k ∧
      SobolevLoop.velocity (E := E) (G := G)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, LoopAlgebra E s) k 0 (1 : ℝ)) =
        Vec.const (1 : ℝ) v := by
  obtain ⟨l, hl, hval⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  have hkl : k = fun t => l (c t) := funext fun t => SobolevLoop.ext fun x => by rw [hk, hval]
  have hks : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, LoopAlgebra E s) ∞ k := hkl ▸ hl.comp hc
  refine ⟨hks, Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_⟩
  refine ((vals_velocity_curve hks
    (SobolevLoop.ext fun y => by rw [hk, h0, SobolevLoop.one_apply]) x).trans ?_).trans
      (Vec.vals_const (T := (1 : ℝ)) hs.out v x).symm
  rw [show (fun t => k t x) = c from funext fun t => hk t x]
  exact hv

/-- The smooth structure of the loop group, and so the velocity, is no choice: any structure with
the universal property of the composites is carried to it by a diffeomorphism. -/
theorem contMDiff_of_universal {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (LoopAlgebra E s) Y] (φ : Y ≃ SobolevLoop E G s)
    (huniv : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {N : Type} [TopologicalSpace N]
      [ChartedSpace P N] (ψ : N → Y), ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ ψ ↔
        ∀ (n : ℕ) (f : G → Fin n → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ f),
          ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Vec (Fin n → ℝ) s) ∞ fun p => (φ (ψ p)).comp f hf) :
    ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ∧
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ φ.symm :=
  ⟨SobolevLoop.contMDiff_iff_forall_comp.2 ((huniv id).1 contMDiff_id),
    (huniv φ.symm).2 fun n f hf =>
      (SobolevLoop.contMDiff_iff_forall_comp.1 contMDiff_id n f hf).congr fun γ => by
        rw [φ.apply_symm_apply]; rfl⟩

omit [CompactSpace G] in
/-- A chart at the unit given by smooth maps, with unit differential at `0`. -/
theorem exists_logExp : ∃ (p : G → E) (q : E → G) (O : Set G),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q ∧ IsOpen O ∧ (1 : G) ∈ O ∧
      (∀ g ∈ O, q (p g) = g) ∧ p 1 = 0 ∧ q 0 = 1 ∧
      ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q 0 v = v := by
  obtain ⟨p, q, N, B, hp, hq, hN, h1N, hB, h0B, hp1, hNB, hBN⟩ :=
    exists_globalChart (I := 𝓘(ℝ, E)) (G := G)
  have hq0 : q 0 = 1 := by rw [← hp1]; exact (hNB 1 h1N).2
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q 0
  let P : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) p 1
  have hPL : ∀ v : E, P (L v) = v := fun v => by
    have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (p ∘ q) 0 = ContinuousLinearMap.id ℝ E := by
      rw [(Filter.eventuallyEq_of_mem (hB.mem_nhds h0B) fun v hv => (hBN v hv).2 :
        (p ∘ q) =ᶠ[𝓝 0] id).mfderiv_eq]
      exact mfderiv_id
    have hc := mfderiv_comp (I'' := 𝓘(ℝ, E)) 0 ((hp (q 0)).mdifferentiableAt (by simp))
      ((hq 0).mdifferentiableAt (by simp))
    rw [h, hq0] at hc
    exact (DFunLike.congr_fun hc v).symm
  have hinj : Injective L := HasLeftInverse.injective ⟨P, hPL⟩
  have hsurj : Surjective L := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj
  have hLP : ∀ v : E, L (P v) = v := fun v => by
    obtain ⟨w, rfl⟩ := hsurj v
    rw [hPL]
  refine ⟨fun g => L (p g), fun v => q (P v), N, L.contMDiff.comp hp, hq.comp P.contMDiff, hN, h1N,
    fun g hg => by simp only [hPL, (hNB g hg).2], by simp [hp1], by simp [hq0], fun v => ?_⟩
  have hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (q ∘ P) 0 =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (P 0)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) P 0) :=
    mfderiv_comp 0 ((hq _).mdifferentiableAt (by simp))
      ((P.contMDiff (n := ∞) 0).mdifferentiableAt (by simp))
  rw [map_zero, P.hasMFDerivAt.mfderiv] at hc
  exact (DFunLike.congr_fun hc v).trans (hLP v)

/-- **The velocity identifies the Lie algebra of the loop group with the loop algebra.** -/
theorem bijective_velocity :
    Bijective (SobolevLoop.velocity (E := E) (G := G) (s := s)) := by
  obtain ⟨p, q, O, hp, hq, hO, h1O, hqp, hp1, hq0, hdq⟩ := exists_logExp (E := E) (G := G)
  -- pointwise exponential
  have hmem : ∀ ξ : LoopAlgebra E s, ∃ γ : SobolevLoop E G s, ∀ x, γ x = q (Vec.vals hs.out ξ x) :=
    fun ξ => ⟨⟨⟨fun x => q (Vec.vals hs.out ξ x), hq.continuous.comp (map_continuous _)⟩,
      fun f hf => by
        have h : (fun x : AddCircle (1 : ℝ) => ((f (q (Vec.vals hs.out ξ x)) : ℝ) : ℂ)) =
            fun x => ((Space.toFun hs.out (Space.comp (1 : ℝ) hs.out
              ((contMDiff_iff_contDiff.1 (hf.comp hq)).comp (Vec.coordEquiv E).symm.contDiff) ξ) x :
                ℝ) : ℂ) := funext fun x => by
          rw [Space.toFun_comp]
          rfl
        show energy s (fun x : AddCircle (1 : ℝ) => ((f (q (Vec.vals hs.out ξ x)) : ℝ) : ℂ)) ≠ ⊤
        rw [h, Space.energy_toFun]
        exact ENNReal.pow_ne_top enorm_ne_top⟩, fun _ => rfl⟩
  choose D hD using hmem
  have hDs : ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ D :=
    SobolevLoop.contMDiff_iff_forall_comp.2 fun n f hf =>
      ((Vec.contDiff_compMap (T := (1 : ℝ)) hs.out
        (contMDiff_iff_contDiff.1 (hf.comp hq))).contMDiff).congr fun ξ =>
          Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [hD]
  have hD0 : D 0 = 1 := SobolevLoop.ext fun x => by simp [hD, hq0]
  have hvD : ∀ ξ, SobolevLoop.velocity
      (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) D 0 ξ) = ξ := fun ξ => by
    refine Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_
    refine (vals_velocity (E := E) (G := G) (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) D 0 ξ) x).trans ?_
    let ev : LoopAlgebra E s →L[ℝ] E := (ContinuousMap.evalCLM ℝ x).comp (Vec.vals hs.out)
    have he : ((SobolevLoop.evalHom (E := E) (G := G) x) ∘ D) = q ∘ ev := funext fun ξ => hD ξ x
    have h1 := mfderiv_comp (I'' := 𝓘(ℝ, E)) 0
      ((SobolevLoop.contMDiff_evalHom (E := E) (G := G) (s := s) x (D 0)).mdifferentiableAt (by simp))
      ((hDs 0).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I'' := 𝓘(ℝ, E)) (0 : LoopAlgebra E s)
      ((hq (ev 0)).mdifferentiableAt (by simp))
      ((ev.contMDiff (n := ∞) 0).mdifferentiableAt (by simp))
    rw [he, h2, hD0, map_zero, ev.hasMFDerivAt.mfderiv] at h1
    exact (DFunLike.congr_fun h1 ξ).symm.trans (hdq _)
  refine ⟨fun X Y hXY => ?_, fun ξ => ⟨_, hvD ξ⟩⟩
  -- near the unit the loops are images of their logarithms
  let C : SobolevLoop E G s → LoopAlgebra E s := fun γ => γ.comp p hp
  have hC := SobolevLoop.contMDiff_comp (s := s) hp
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨W, hW, hWO⟩ := c.isClosedEmbedding_e.isEmbedding.isInducing.isOpen_iff.1 hO
  have hU : ∀ᶠ γ in 𝓝 (1 : SobolevLoop E G s), D (C γ) = γ := by
    have hopen := Space.isOpen_setOf_forall_tupleFun_mem (T := (1 : ℝ)) hs.out
      (hW.preimage (Vec.coordEquiv (Fin c.n → ℝ)).symm.continuous)
    have hv : ∀ (γ : SobolevLoop E G s) x, (Vec.coordEquiv (Fin c.n → ℝ)).symm
        (Space.tupleFun hs.out (γ.comp c.e c.contMDiff_e) x) = c.e (γ x) :=
      fun γ x => SobolevLoop.vals_comp hs.out γ c.e c.contMDiff_e x
    filter_upwards [(hopen.preimage (SobolevLoop.contMDiff_comp (s := s) c.contMDiff_e).continuous)
      |>.mem_nhds fun x => by
        show _ ∈ W
        rw [hv, SobolevLoop.one_apply, ← Set.mem_preimage, hWO]
        exact h1O] with γ hγ
    refine SobolevLoop.ext fun x => ?_
    have hx : γ x ∈ O := by
      rw [← hWO, Set.mem_preimage, ← hv]
      exact hγ x
    rw [hD, SobolevLoop.vals_comp, hqp _ hx]
  have hC1 : C 1 = 0 := Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [C, hp1]
  have hinv : ∀ Z, mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) D 0
      (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) C 1 Z) = Z := fun Z => by
    have h : mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) (D ∘ C) 1 =
        ContinuousLinearMap.id ℝ _ := by
      have h' : (D ∘ C) =ᶠ[𝓝 1] id := hU
      rw [h'.mfderiv_eq]
      exact mfderiv_id
    have hc := mfderiv_comp (I'' := 𝓘(ℝ, LoopAlgebra E s)) 1
      ((hDs (C 1)).mdifferentiableAt (by simp)) ((hC 1).mdifferentiableAt (by simp))
    rw [h, hC1] at hc
    exact (DFunLike.congr_fun hc Z).symm
  have hXeq := hvD (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) C 1 X)
  have hYeq := hvD (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) C 1 Y)
  rw [hinv] at hXeq hYeq
  rw [← hinv X, ← hXeq, hXY, hYeq, hinv]

/-- **The two-form at the zero connection.** -/
theorem loopConnectionForm_zero (m : OrthogonalStructure 𝓘(ℝ, E) G) (α β : LoopAlgebra E s) :
    loopConnectionForm m (0 : LoopConnection E s)
        ![Vec.incl (sub_le_self s zero_le_one) α, Vec.incl (sub_le_self s zero_le_one) β] =
      1 / 2 * ∫ t in (0 : ℝ)..1,
        (m.formCLM (∫ u in (0 : ℝ)..t, Vec.vals hs.out α (u : AddCircle (1 : ℝ)))
            (Vec.vals hs.out β (t : AddCircle (1 : ℝ))) -
          m.formCLM (∫ u in (0 : ℝ)..t, Vec.vals hs.out β (u : AddCircle (1 : ℝ)))
            (Vec.vals hs.out α (t : AddCircle (1 : ℝ)))) :=
  (isLoopConnectionForm_loopConnectionForm m).1.apply_zero isHolonomy_loopHolonomy.1 α β

/-- The gauge transformations are an action, which the holonomy intertwines with conjugation. -/
theorem gaugeAction_laws (γ δ : SobolevLoop E G s) (A : LoopConnection E s) :
    (1 : SobolevLoop E G s).gaugeAction A = A ∧
      (γ * δ).gaugeAction A = γ.gaugeAction (δ.gaugeAction A) ∧
      (loopHolonomy (γ.gaugeAction A) 1 : G) =
        γ (0 : AddCircle (1 : ℝ)) * loopHolonomy A 1 * (γ (0 : AddCircle (1 : ℝ)))⁻¹ :=
  ⟨SobolevLoop.gaugeAction_one A, SobolevLoop.gaugeAction_mul γ δ A, loopHolonomy_gaugeAction γ A⟩

/-- The two-form of connections is invariant under gauge transformations. -/
theorem pullback_gaugeAction_eq (m : OrthogonalStructure 𝓘(ℝ, E) G) (γ : SobolevLoop E G s) :
    Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, LoopConnection E s) γ.gaugeAction
      (loopConnectionForm (s := s) m) = loopConnectionForm m :=
  pullback_gaugeAction_loopConnectionForm m γ

/-- **The structure equation** `(γ δ)' (γ δ)⁻¹ = γ' γ⁻¹ + Ad γ (δ' δ⁻¹)` and the logarithmic
derivative of the inverse. -/
theorem rightLogDeriv_mul_inv (γ δ : SobolevLoop E G s) :
    (γ * δ).rightLogDeriv = γ.rightLogDeriv +
        Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out
          (LoopGauge.abs_sub_one_le hs.out) (γ.comp (adjointMap E) contMDiff_adjointMap)
          δ.rightLogDeriv ∧
      γ⁻¹.rightLogDeriv = -Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out
          (LoopGauge.abs_sub_one_le hs.out) (γ⁻¹.comp (adjointMap E) contMDiff_adjointMap)
          γ.rightLogDeriv :=
  ⟨SobolevLoop.rightLogDeriv_mul γ δ, SobolevLoop.rightLogDeriv_inv γ⟩

/-- A constant factor on the left acts on the derivative by `Ad`: the derivative is the right, not
the left one. -/
theorem rightLogDeriv_mul_const {γ : SobolevLoop E G s} {g : G} (h : ∀ x, γ x = g)
    (δ : SobolevLoop E G s) :
    (γ * δ).rightLogDeriv = Vec.map (adjointMap E g) δ.rightLogDeriv ∧
      (δ * γ).rightLogDeriv = δ.rightLogDeriv :=
  ⟨SobolevLoop.rightLogDeriv_mul_of_forall_eq_left h δ,
    SobolevLoop.rightLogDeriv_mul_of_forall_eq_right δ h⟩

/-- The differential of the logarithmic derivative at the unit is the derivative of the velocity:
the infinitesimal gauge action at the zero connection. -/
theorem mfderiv_rightLogDeriv
    (ξ : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s)) :
    mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s)
      (fun γ : SobolevLoop E G s => γ.rightLogDeriv) 1 ξ =
        Vec.deriv (1 : ℝ) (SobolevLoop.velocity ξ) :=
  SobolevLoop.mfderiv_rightLogDeriv_one ξ

/-- The holonomy at every time intertwines the gauge action with translations by the values at
`0` and at that time. -/
theorem loopHolonomy_equivariant (γ : SobolevLoop E G s) (a : LoopConnection E s) (t : ℝ) :
    loopHolonomy (γ.gaugeAction a) t =
      γ (0 : AddCircle (1 : ℝ)) * loopHolonomy a t * (γ (t : AddCircle (1 : ℝ)))⁻¹ :=
  loopHolonomy_gaugeAction_apply γ a t

/-- The holonomy of a connected group is a bundle with the based loops as structure group: it is
onto, its fibres are their orbits and they act freely. -/
theorem loopHolonomy_bundle [ConnectedSpace G] :
    Surjective (fun a : LoopConnection E s => (loopHolonomy a 1 : G)) ∧
      (∀ a b : LoopConnection E s, (loopHolonomy a 1 : G) = loopHolonomy b 1 ↔
        ∃ γ ∈ SobolevLoop.basedSubgroup E G s, γ.gaugeAction a = b) ∧
      ∀ γ ∈ SobolevLoop.basedSubgroup E G s, ∀ a : LoopConnection E s,
        γ.gaugeAction a = a → γ = 1 :=
  ⟨surjective_loopHolonomy, loopHolonomy_eq_iff, fun _ hγ _ => eq_one_of_gaugeAction_eq hγ⟩

/-- Conjugation acts on velocities by the adjoint action at each point. -/
theorem velocity_conj (γ : SobolevLoop E G s)
    (X : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s)) (x : AddCircle (1 : ℝ)) :
    Vec.vals hs.out (SobolevLoop.velocity (E := E) (G := G) (mfderiv 𝓘(ℝ, LoopAlgebra E s)
        𝓘(ℝ, LoopAlgebra E s) (fun u : SobolevLoop E G s => γ * u * γ⁻¹) 1 X)) x =
      adjointMap E (γ x) (Vec.vals hs.out (SobolevLoop.velocity (E := E) (G := G) X) x) :=
  SobolevLoop.vals_velocity_conj γ X x

section Circle

/-- A winding loop of the circle has a constant nonzero logarithmic derivative, and moves the
zero connection to minus it. -/
theorem exists_circle_gaugeAction_zero :
    ∃ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle s) (v : EuclideanSpace ℝ (Fin 1)),
      v ≠ 0 ∧ γ.rightLogDeriv = Vec.const (1 : ℝ) v ∧ γ.gaugeAction 0 = -Vec.const (1 : ℝ) v := by
  obtain ⟨c, v, hc, h, hp, hv, hv0, -⟩ := exists_circle_winding
  obtain ⟨γ, hγ⟩ := exists_smoothLoop (s := s) hc hp
  exact ⟨γ, v, hv0, rightLogDeriv_oneParameter hc h hp hv hγ,
    gaugeAction_oneParameter_zero hc h hp hv hγ⟩

/-- A constant nonzero connection on the circle has holonomy different from one. -/
theorem exists_circle_loopHolonomy_ne_one :
    ∃ a : LoopConnection (EuclideanSpace ℝ (Fin 1)) s,
      (loopHolonomy a (1 / 2) : Circle) ≠ 1 ∧ (loopHolonomy a 1 : Circle) = 1 := by
  obtain ⟨c, v, hc, h, hp, hv, -, hhalf⟩ := exists_circle_winding
  refine ⟨Vec.const (1 : ℝ) v, by rwa [loopHolonomy_const hc h hv], ?_⟩
  rw [loopHolonomy_const hc h hv, hp.eq]
  exact mul_left_cancel (a := c 0) (by rw [← h, mul_one, zero_add])

/-- The pairing of a nonzero constant with itself is its squared length. -/
theorem loopPairing_const_circle (v : EuclideanSpace ℝ (Fin 1)) :
    loopPairing (s := s) circleInner (Vec.const (1 : ℝ) v) (Vec.const (1 : ℝ) v) = ‖v‖ ^ 2 := by
  rw [← Vec.incl_const (1 : ℝ) (sub_le_self s zero_le_one) v, loopPairing_incl]
  simp only [Vec.vals_const, intervalIntegral.integral_const, sub_zero, one_smul]
  exact real_inner_self_eq_norm_sq v

/-- The two-form of the circle at the zero connection pairs a constant with `sin (2π t)` to
`-1/(2π)` times the squared length. -/
theorem exists_circle_loopConnectionForm_value (v : EuclideanSpace ℝ (Fin 1)) :
    ∃ β : LoopAlgebra (EuclideanSpace ℝ (Fin 1)) s,
      (∀ t : ℝ, Vec.vals hs.out β (t : AddCircle (1 : ℝ)) = Real.sin (2 * Real.pi * t) • v) ∧
      loopConnectionForm circleInner (0 : LoopConnection (EuclideanSpace ℝ (Fin 1)) s)
          ![Vec.incl (sub_le_self s zero_le_one) (Vec.const (1 : ℝ) v),
            Vec.incl (sub_le_self s zero_le_one) β] = -(‖v‖ ^ 2) / (2 * Real.pi) := by
  obtain ⟨β, hβ⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (s := s)
    (f := fun t : ℝ => Real.sin (2 * Real.pi * t) • v)
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
    (fun t => by simp [mul_add, Real.sin_add_two_pi]) hs.out
  exact ⟨β, hβ, (isLoopConnectionForm_loopConnectionForm circleInner).1.apply_zero_const_sin
    isHolonomy_loopHolonomy.1 hβ⟩

/-- With the trivial action no space is a Hamiltonian loop group space of the circle: the moment
map cannot follow the gauge action of a winding loop. -/
theorem not_isHamiltonianLoopSpace_trivialAction {F K : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace K] (J : ModelWithCorners ℝ F K) {N : Type}
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [Nonempty N]
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle s) N]
    (htriv : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle s) (x : N), γ • x = x)
    (σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    (Ψ : N → LoopConnection (EuclideanSpace ℝ (Fin 1)) s) :
    ¬ IsHamiltonianLoopSpace J circleInner σ Ψ := fun h => by
  obtain ⟨x⟩ := ‹Nonempty N›
  obtain ⟨γ, v, hv, hη, -⟩ := exists_circle_gaugeAction_zero (s := s)
  have hAd : ∀ g : Circle, adjointMap (EuclideanSpace ℝ (Fin 1)) g =
      ContinuousLinearMap.id ℝ _ := fun g => by
    have hid : (fun a : Circle => g * a * g⁻¹) = id := funext fun a => by
      rw [mul_comm g a, mul_inv_cancel_right]; rfl
    unfold adjointMap adjointRep
    rw [hid, mfderiv_id]
    rfl
  have hbil : ∀ a : LoopConnection (EuclideanSpace ℝ (Fin 1)) s,
      γ.gaugeAction a = a - γ.rightLogDeriv := fun a => by
    rw [SobolevLoop.gaugeAction]
    congr 1
    refine congrFun (Vec.eq_of_forall_incl (F := fun a => Vec.bilin (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) hs.out
      (LoopGauge.abs_sub_one_le hs.out) (γ.comp (adjointMap _) contMDiff_adjointMap) a)
      (G := fun a => a) (ContinuousLinearMap.continuous _)
      continuous_id (sub_le_self s zero_le_one) fun b => ?_) a
    show (Vec.bilin _ _ _ _) _ = _
    rw [← Vec.incl_bilin _ hs.out (LoopGauge.abs_sub_one_le hs.out)
      (LoopGauge.abs_self_le hs.out)]
    exact congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [hAd])
  have he := h.momentMap_smul γ x
  rw [htriv, hbil, hη, eq_comm, sub_eq_self] at he
  refine hv ?_
  have := congrArg (fun a : LoopConnection (EuclideanSpace ℝ (Fin 1)) s =>
    loopPairing circleInner a (Vec.const (1 : ℝ) v)) he
  simp only [loopPairing_const_circle] at this
  simpa [loopPairing] using this

end Circle

/-- The zero form makes no space of positive dimension a Hamiltonian loop group space. -/
theorem not_isHamiltonianLoopSpace_zero {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] (J : ModelWithCorners ℝ F K) {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] [IsManifold J ∞ N] [MulAction (SobolevLoop E G s) N]
    (m : OrthogonalStructure 𝓘(ℝ, E) G) (Ψ : N → LoopConnection E s) {x : N}
    {v : TangentSpace J x} (hv : v ≠ 0) : ¬ IsHamiltonianLoopSpace J m 0 Ψ :=
  fun h => hv (h.eq_zero_of_forall x v fun _ => rfl)

/-- **The based loops act freely** on a Hamiltonian loop group space, since they do so on the
connections and the moment map is equivariant. -/
theorem eq_one_of_smul_eq {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] [IsManifold J ∞ N] [MulAction (SobolevLoop E G s) N]
    {m : OrthogonalStructure 𝓘(ℝ, E) G} {σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    {Ψ : N → LoopConnection E s} (h : IsHamiltonianLoopSpace J m σ Ψ) {γ : SobolevLoop E G s}
    (hγ : γ ∈ SobolevLoop.basedSubgroup E G s) {x : N} (hx : γ • x = x) : γ = 1 :=
  eq_one_of_gaugeAction_eq hγ (a := Ψ x) (by rw [← h.momentMap_smul, hx])

/-- The differential of the two-form is minus the pullback of the Cartan form by the holonomy. -/
theorem extDeriv_loopConnectionForm_eq (m : OrthogonalStructure 𝓘(ℝ, E) G) :
    Manifold.extDeriv 𝓘(ℝ, LoopConnection E s) (loopConnectionForm (s := s) m) =
      -Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
        (fun a : LoopConnection E s => (loopHolonomy a 1 : G)) m.cartanThreeForm :=
  extDeriv_loopConnectionForm m

section Generating

attribute [local instance] SobolevLoop.gaugeMulAction

/-- **The generating field is the velocity of `c t • x`** along a curve of loops `c` through
the unit with velocity `ξ`, so it moves forwards along `exp (t ξ)`. -/
theorem generatingVectorField_eq_velocity {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] (J : ModelWithCorners ℝ F K) {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] [MulAction (SobolevLoop E G s) N]
    [ContMDiffSMul 𝓘(ℝ, LoopAlgebra E s) J ∞ (SobolevLoop E G s) N]
    {c : ℝ → SobolevLoop E G s} (hc : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, LoopAlgebra E s) c 0)
    (h0 : c 0 = 1) (x : N) :
    (mfderiv 𝓘(ℝ) J (fun t => c t • x) 0 (1 : ℝ) : F) =
      generatingVectorField 𝓘(ℝ, LoopAlgebra E s) J (G := SobolevLoop E G s)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, LoopAlgebra E s) c 0 (1 : ℝ)) x :=
  mfderiv_comp_apply_of_eq (g := fun u : SobolevLoop E G s => u • x) (f := c) 0
    (mdifferentiableAt_orbitMap x 1) hc h0 (1 : ℝ)

/-- **The generating field of the gauge action** at the trivial connection is `-dξ`: the velocity
of `exp (t ξ) • A`, for `A ^ g = Ad g A - g^* θ̄`. -/
theorem generatingVectorField_gauge_zero
    (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) :
    (show LoopConnection E s from generatingVectorField 𝓘(ℝ, LoopAlgebra E s)
        𝓘(ℝ, LoopConnection E s) ξ (0 : LoopConnection E s)) =
      -Vec.deriv (1 : ℝ) (SobolevLoop.velocity ξ) := by
  have h : (fun u : SobolevLoop E G s => u • (0 : LoopConnection E s)) =
      -fun u : SobolevLoop E G s => u.rightLogDeriv :=
    funext fun u => SobolevLoop.gaugeAction_zero u
  rw [generatingVectorField, h, mfderiv_neg]
  exact congrArg Neg.neg (SobolevLoop.mfderiv_rightLogDeriv_one ξ)

/-- **The contraction formula** `ι (v_ξ) ϖ = -d⟨A, ξ⟩ + (1/2) Hol^* (θ + θ̄, ξ 0)` holds with the
generating fields `v_ξ` of `exp (t ξ)`. -/
theorem loopConnectionForm_contraction (m : OrthogonalStructure 𝓘(ℝ, E) G)
    (a v : LoopConnection E s)
    (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) :
    loopConnectionForm m a
        ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s) ξ a, v] =
      -loopPairing m v (SobolevLoop.velocity ξ) + 1 / 2 * m.form
        (show E from Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
          (fun b : LoopConnection E s => (loopHolonomy b 1 : G))
          (leftMaurerCartan 𝓘(ℝ, E) + rightMaurerCartan 𝓘(ℝ, E)) a ![v])
        (Vec.vals hs.out (SobolevLoop.velocity ξ) (0 : AddCircle (1 : ℝ))) := by
  rw [vals_velocity]
  exact loopConnectionForm_generatingVector m a v ξ

/-- **The differential of the transport on a generating field**:
`θ̄ (d Hol_t v_ξ) = ξ 0 - Ad (Hol_t A) (ξ t)`, read along `u ↦ Hol_t (u • A)`. -/
theorem rightMaurerCartan_loopHolonomy_gauge (a : LoopConnection E s) (t : ℝ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) :
    rightMaurerCartan 𝓘(ℝ, E) (loopHolonomy a t : G)
        ![mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E)
          (fun u : SobolevLoop E G s => (loopHolonomy (u • a) t : G)) 1 ξ] =
      Vec.vals hs.out (SobolevLoop.velocity ξ) (0 : AddCircle (1 : ℝ)) -
        adjointMap E (loopHolonomy a t : G)
          (Vec.vals hs.out (SobolevLoop.velocity ξ) (t : AddCircle (1 : ℝ))) := by
  set h : G := loopHolonomy a t
  let p : SobolevLoop E G s → G := fun u => u (0 : AddCircle (1 : ℝ))
  let q : SobolevLoop E G s → G := fun u => u (t : AddCircle (1 : ℝ))
  have hp : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) p 1 :=
    (SobolevLoop.contMDiff_evalHom (E := E) (G := G) (s := s) _ 1).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) q 1 :=
    (SobolevLoop.contMDiff_evalHom (E := E) (G := G) (s := s) _ 1).mdifferentiableAt (by simp)
  have hp1 : p 1 = 1 := SobolevLoop.one_apply _
  have hq1 : q 1 = 1 := SobolevLoop.one_apply _
  have hi : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => g⁻¹) (q 1) :=
    (contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) (q 1)⁻¹ :=
    mdifferentiableAt_conj _ h _
  have hf : (fun u : SobolevLoop E G s => (loopHolonomy (u • a) t : G)) =
      fun u => p u * h * (q u)⁻¹ :=
    funext fun u => loopHolonomy_gaugeAction_apply u a t
  let r : SobolevLoop E G s → G := (fun g : G => h * g * h⁻¹) ∘ ((fun g : G => g⁻¹) ∘ q)
  have hr : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) r 1 := hc.comp 1 (hi.comp 1 hq)
  have hfd : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E)
      (fun u : SobolevLoop E G s => p u * h * (q u)⁻¹) 1 :=
    ((((SobolevLoop.contMDiff_evalHom (E := E) (G := G) (s := s) _ 1).mul
      contMDiffAt_const).mul
        (SobolevLoop.contMDiff_evalHom (E := E) (G := G) (s := s) _ 1).inv).mdifferentiableAt
          (by simp))
  rw [hf]
  refine ((mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, E)) (g := fun g : G => g * h⁻¹)
    (f := fun u : SobolevLoop E G s => p u * h * (q u)⁻¹) 1
    (mdifferentiableAt_mul_const h⁻¹ h) hfd (by simp [hp1, hq1]) ξ).symm.trans ?_)
  rw [show (fun g : G => g * h⁻¹) ∘ (fun u : SobolevLoop E G s => p u * h * (q u)⁻¹) =
      fun u => p u * r u from funext fun u => by simp [r, mul_assoc]]
  refine (mfderiv_mul_of_eq_one hp hr hp1 (by simp [r, hq1]) ξ).trans ?_
  rw [sub_eq_add_neg, vals_velocity, vals_velocity]
  refine congrArg₂ (· + ·) rfl ?_
  refine ((mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, E)) 1 hc (hi.comp 1 hq) rfl ξ).trans ?_)
  rw [mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, E)) 1 hi hq rfl ξ, hq1, inv_one]
  refine (congrArg (adjointMap E h) (mfderiv_inv_one _)).trans ?_
  exact map_neg (adjointMap E h) _

/-- With this sign the form `σ + Ψ^* ϖ` of a Hamiltonian loop group space contracts with every
generating field to `(1/2) (Hol ∘ Ψ)^* (θ + θ̄, ξ 0)`: it is horizontal for the based loops. -/
theorem isHamiltonianLoopSpace_contraction {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] [IsManifold J ∞ N] [MulAction (SobolevLoop E G s) N]
    {m : OrthogonalStructure 𝓘(ℝ, E) G} {σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    {Ψ : N → LoopConnection E s} (h : IsHamiltonianLoopSpace J m σ Ψ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) (x : N)
    (v : TangentSpace J x) :
    (σ + Manifold.pullback J 𝓘(ℝ, LoopConnection E s) Ψ (loopConnectionForm m)) x
        ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) J ξ x, v] =
      1 / 2 * m.form
        (show E from Manifold.pullback J 𝓘(ℝ, E)
          (fun y => (loopHolonomy (Ψ y) 1 : G))
          (leftMaurerCartan 𝓘(ℝ, E) + rightMaurerCartan 𝓘(ℝ, E)) x ![v])
        (Vec.vals hs.out (SobolevLoop.velocity ξ) (0 : AddCircle (1 : ℝ))) := by
  have := h.contMDiffSMul
  have hΨ : MDifferentiableAt J 𝓘(ℝ, LoopConnection E s) Ψ x :=
    (h.contMDiff_momentMap x).mdifferentiableAt (by simp)
  have hgen := mfderiv_comp_apply_of_eq (g := Ψ) (f := fun u : SobolevLoop E G s => u • x) 1 hΨ
    (mdifferentiableAt_orbitMap x 1) (one_smul _ x) ξ
  rw [show Ψ ∘ (fun u : SobolevLoop E G s => u • x) = fun u => u • Ψ x from
    funext fun u => h.momentMap_smul u x] at hgen
  have hhd : MDifferentiableAt 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
      (fun b : LoopConnection E s => (loopHolonomy b 1 : G)) (Ψ x) :=
    (contMDiff_loopHolonomy.mdifferentiable (by simp)) _
  rw [Manifold.pullback_apply (I := J) (I' := 𝓘(ℝ, E)) (fun y => (loopHolonomy (Ψ y) 1 : G)),
    show (fun y => (loopHolonomy (Ψ y) 1 : G)) =
      (fun b : LoopConnection E s => (loopHolonomy b 1 : G)) ∘ Ψ from rfl,
    mfderiv_comp x hhd hΨ]
  refine (congrArg₂ (· + ·) (h.apply_generatingVectorField ξ x v)
    ((Manifold.pullback_apply (I := J) (I' := 𝓘(ℝ, LoopConnection E s)) Ψ (loopConnectionForm m)
      x _).trans ((congrArg (loopConnectionForm m (Ψ x)) (funext fun i => ?_)).trans
        (loopConnectionForm_contraction m (Ψ x) (mfderiv J 𝓘(ℝ, LoopConnection E s) Ψ x v)
          ξ)))).trans ?_
  · fin_cases i
    · exact hgen.symm
    · rfl
  · rw [← add_assoc, add_neg_cancel, zero_add,
      Manifold.pullback_apply (I := 𝓘(ℝ, LoopConnection E s)) (I' := 𝓘(ℝ, E))
        (fun b : LoopConnection E s => (loopHolonomy b 1 : G))]
    congr 3

/-- The holonomy up to a time in the period is smooth in the connection. -/
theorem mdifferentiable_loopHolonomy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MDifferentiable 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
      (fun a : LoopConnection E s => (loopHolonomy a t : G)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨H, hH, hHsm, -, -⟩ :=
    LoopGauge.exists_groupTransport (T := (1 : ℝ)) (E := E) hι hinj hu h𝔤 hs.out
  refine (((hHsm t ht).comp
    (show LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) from Vec.map (e : E →L[ℝ] 𝔤)).contMDiff).congr
      fun a => hinj ?_).mdifferentiable (by simp)
  rw [rep_loopHolonomy hι hinj hu h𝔤 he, comp_apply, hH]

/-- **The other sign fails**: at every point of a Hamiltonian loop group space and for every
based `ξ` that is not zero, the form `-σ + Ψ^* ϖ` does not vanish on the generating field of
`ξ`, so it is not horizontal for the based loops. -/
theorem exists_neg_form_contraction_ne_zero {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] [IsManifold J ∞ N] [MulAction (SobolevLoop E G s) N]
    {m : OrthogonalStructure 𝓘(ℝ, E) G} {σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    {Ψ : N → LoopConnection E s} (h : IsHamiltonianLoopSpace J m σ Ψ)
    {ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)}
    (h0 : Vec.vals hs.out (SobolevLoop.velocity ξ) (0 : AddCircle (1 : ℝ)) = 0) {t : ℝ}
    (hI : t ∈ Icc (0 : ℝ) 1)
    (ht : Vec.vals hs.out (SobolevLoop.velocity ξ) (t : AddCircle (1 : ℝ)) ≠ 0) (x : N) :
    ∃ v, (-σ + Manifold.pullback J 𝓘(ℝ, LoopConnection E s) Ψ (loopConnectionForm m)) x
      ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) J ξ x, v] ≠ 0 := by
  by_contra hv
  simp only [not_exists, ne_eq, not_not, Pi.add_apply, Pi.neg_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply] at hv
  have hgen : generatingVectorField 𝓘(ℝ, LoopAlgebra E s) J ξ x = 0 := by
    refine h.eq_zero_of_forall x _ fun v => ?_
    have hc := isHamiltonianLoopSpace_contraction h ξ x v
    rw [h0] at hc
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply] at hc
    have hc' := hc.trans (mul_eq_zero_of_right _ (LinearMap.map_zero _))
    linarith [hv v]
  have := h.contMDiffSMul
  have hΨ : MDifferentiableAt J 𝓘(ℝ, LoopConnection E s) Ψ x :=
    (h.contMDiff_momentMap x).mdifferentiableAt (by simp)
  have hhd : MDifferentiableAt 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
      (fun b : LoopConnection E s => (loopHolonomy b t : G)) (Ψ x) :=
    mdifferentiable_loopHolonomy hI _
  have hz : mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E)
      (fun u : SobolevLoop E G s => (loopHolonomy (u • Ψ x) t : G)) 1 ξ = 0 := by
    rw [show (fun u : SobolevLoop E G s => (loopHolonomy (u • Ψ x) t : G)) =
      ((fun b : LoopConnection E s => (loopHolonomy b t : G)) ∘ Ψ) ∘ fun u => u • x from
      funext fun u => congrArg (fun b => (loopHolonomy b t : G)) (h.momentMap_smul u x).symm]
    exact (mfderiv_comp_apply_of_eq 1 (hhd.comp x hΨ) (mdifferentiableAt_orbitMap x 1)
      (one_smul _ x) ξ).trans ((congrArg (mfderiv J 𝓘(ℝ, E) _ x) hgen).trans (map_zero _))
  have hk := rightMaurerCartan_loopHolonomy_gauge (Ψ x) t ξ
  rw [hz, h0] at hk
  simp only [zero_sub] at hk
  rw [ContinuousAlternatingMap.map_coord_zero _ 0 (by rfl)] at hk
  have hA : adjointMap E (loopHolonomy (Ψ x) t : G)
      (Vec.vals hs.out (SobolevLoop.velocity ξ) (t : AddCircle (1 : ℝ))) = 0 :=
    neg_eq_zero.1 hk.symm
  refine ht ((adjointRep_inv_apply (I := 𝓘(ℝ, E)) (loopHolonomy (Ψ x) t : G) _).symm.trans ?_)
  exact (congrArg (adjointRep 𝓘(ℝ, E) (loopHolonomy (Ψ x) t : G)⁻¹) hA).trans (map_zero _)

end Generating

section UnitQuaternions

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- **A coadjoint orbit of the loop group of `SU(2)`**: the connections with holonomy in a
non-central class are a Hamiltonian loop group space with the inclusion as moment map, which some
loop moves, and the class is its holonomy manifold. -/
theorem exists_su2_loopSpace :
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1)) (d : ℕ)
      (M : QuasiHamiltonianSpace.{0} m d) (N : HamiltonianLoopSpace.{0} m s)
      (q : N.carrier → M.carrier) (c : Metric.sphere (0 : ℍ[ℝ]) 1),
      IsHamiltonianLoopSpace 𝓘(ℝ, N.Model) m N.form N.momentMap ∧ Injective N.momentMap ∧
      Set.range N.momentMap =
        {A | IsConj c (loopHolonomy A 1 : Metric.sphere (0 : ℍ[ℝ]) 1)} ∧
      IsHolonomyManifold 𝓘(ℝ, N.Model) (𝓡 d) m N.form N.momentMap M.momentMap q ∧
      ∃ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : ℍ[ℝ]) 1) s)
        (x : N.carrier), N.momentMap (γ • x) ≠ N.momentMap x := by
  obtain ⟨m, d, M, N, q, c, -, -, hH, -, hi, hR, -, hmove⟩ :=
    exists_coadjointOrbit_loopSpace_unitQuaternions (s := s)
  exact ⟨m, d, M, N, q, c, N.isHamiltonian, hi, hR, hH.1, hmove⟩

/-- **The other sign fails on the orbit of `SU(2)`**: some based `ξ` has a generating field on
which the negated form and `Ψ^* ϖ` do not cancel. -/
theorem exists_su2_neg_form_not_horizontal :
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1))
      (N : HamiltonianLoopSpace.{0} m s)
      (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra (EuclideanSpace ℝ (Fin 3)) s)
        (SobolevLoop (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : ℍ[ℝ]) 1) s))
      (x : N.carrier) (v : TangentSpace 𝓘(ℝ, N.Model) x),
      Vec.vals hs.out (SobolevLoop.velocity ξ) (0 : AddCircle (1 : ℝ)) = 0 ∧
      (-N.form + Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 3)) s)
        N.momentMap (loopConnectionForm m)) x
        ![generatingVectorField 𝓘(ℝ, LoopAlgebra (EuclideanSpace ℝ (Fin 3)) s)
          𝓘(ℝ, N.Model) ξ x, v] ≠ 0 := by
  obtain ⟨m, -, -, N, -, -, hN, -, -, -, -, x, -⟩ := exists_su2_loopSpace (s := s)
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  obtain ⟨β, hβ⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (s := s)
    (f := fun t : ℝ => Real.sin (2 * Real.pi * t) • u)
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
    (fun t => by simp [mul_add, Real.sin_add_two_pi]) hs.out
  obtain ⟨ξ, hξ⟩ :=
    (bijective_velocity (G := Metric.sphere (0 : ℍ[ℝ]) 1) (s := s)).2 β
  have h0 : Vec.vals hs.out (SobolevLoop.velocity ξ) (0 : AddCircle (1 : ℝ)) = 0 := by
    simpa [hξ] using hβ 0
  have ht : Vec.vals hs.out (SobolevLoop.velocity ξ) ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    rw [hξ, hβ, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_smul]
    exact fun h => one_ne_zero (α := ℝ) (by simpa [u] using congrArg (fun w => w 0) h)
  obtain ⟨v, hv⟩ := exists_neg_form_contraction_ne_zero hN h0 (t := 1 / 4)
    ⟨by norm_num, by norm_num⟩ ht x
  exact ⟨m, N, ξ, x, v, h0, hv⟩

end UnitQuaternions

section Structures

attribute [local instance] LoopGauge.unitCharts LoopGauge.lieGroup_unit

/-- For the one-point group the plane with a nonvanishing multiple of its area is a Hamiltonian
loop group space. -/
theorem isHamiltonianLoopSpace_area
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (ℝ × ℝ)]
    (htriv : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (x : ℝ × ℝ), γ • x = x)
    {c : ℝ} (hc : 0 < c) :
    IsHamiltonianLoopSpace 𝓘(ℝ, ℝ × ℝ) (s := s) LoopGauge.unitForm
      (LoopGauge.areaForm fun _ => c) (fun _ => 0) := by
  have hsub := LoopGauge.subsingleton_vec (V := EuclideanSpace ℝ (Fin 0)) s
  exact
  { completeSpace := inferInstance
    boundarylessManifold := inferInstance
    contMDiffSMul := ⟨contMDiff_snd.congr fun p => htriv p.1 p.2⟩
    isSmoothForm := (Manifold.isSmoothForm_self_iff _).2 contDiff_const
    contMDiff_momentMap := contMDiff_const
    momentMap_smul := fun _ _ =>
      (LoopGauge.subsingleton_vec (V := EuclideanSpace ℝ (Fin 0)) (s - 1)).elim _ _
    pullback_smul := fun γ => by
      rw [show (fun x : ℝ × ℝ => γ • x) = id from funext (htriv γ)]
      exact Manifold.pullback_id _
    extDeriv_eq_zero := LoopGauge.extDeriv_plane _
    apply_generatingVectorField := fun ξ x v => by
      rw [show ξ = 0 from hsub.elim _ _]
      have h0 : generatingVectorField 𝓘(ℝ, LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s) 𝓘(ℝ, ℝ × ℝ)
          (0 : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s)
            (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s)) x = 0 := map_zero _
      rw [h0, map_zero]
      simp only [loopPairing, map_zero]
      refine (LoopGauge.areaForm_apply _ x 0 v).trans (Eq.trans ?_ (map_zero Vec.mean).symm)
      simp
    eq_zero_of_forall := fun x v => LoopGauge.eq_zero_of_areaForm (fun _ => hc) x v }

/-- **Weakly symplectic manifolds.** For the one-point group the Hamiltonian loop group spaces are
the Banach manifolds with a smooth closed weakly nondegenerate two-form. -/
theorem isHamiltonianLoopSpace_unit_iff {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] (J : ModelWithCorners ℝ F K) {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] [IsManifold J ∞ N]
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) N]
    (σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    (Ψ : N → LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :
    IsHamiltonianLoopSpace J LoopGauge.unitForm σ Ψ ↔
      CompleteSpace F ∧ BoundarylessManifold J N ∧ Manifold.IsSmoothForm J σ ∧
        Manifold.extDeriv J σ = 0 ∧
          ∀ (x : N) (v : TangentSpace J x), (∀ w, σ x ![v, w] = 0) → v = 0 :=
  FurtherNotions.LoopGroup.isHamiltonianLoopSpace_unit_iff J σ Ψ

/-- **Banach manifolds.** For the one-point group a model space with a constant nondegenerate
two-form is a Hamiltonian loop group space if and only if it is complete and has no boundary. -/
theorem isHamiltonianLoopSpace_constantForm_iff {F K : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) K]
    {η : F [⋀^Fin 2]→L[ℝ] ℝ} (hη : ∀ v, (∀ w, η ![v, w] = 0) → v = 0) :
    IsHamiltonianLoopSpace J (s := s) LoopGauge.unitForm (FurtherNotions.constantForm J η)
      (fun _ => 0) ↔ CompleteSpace F ∧ BoundarylessManifold J K :=
  (FurtherNotions.LoopGroup.isHamiltonianLoopSpace_unit_iff J _ _).trans
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, FurtherNotions.isSmoothForm_constantForm J η,
      FurtherNotions.extDeriv_constantForm J η, fun _ => hη⟩⟩

/-- The square of the sequences with finitely many nonzero terms is a symplectic space, but it is
not complete, so it is no Hamiltonian loop group space of the one-point group. -/
theorem not_isHamiltonianLoopSpace_finiteSequences
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s)
      (FurtherNotions.finiteSequences × FurtherNotions.finiteSequences)] :
    ¬ IsHamiltonianLoopSpace 𝓘(ℝ, FurtherNotions.finiteSequences × FurtherNotions.finiteSequences) (s := s)
      LoopGauge.unitForm
      (FurtherNotions.constantForm _ (FurtherNotions.pairForm FurtherNotions.finiteSequences))
      (fun _ => 0) := fun h =>
  FurtherNotions.not_completeSpace_finiteSequences (completeSpace_prod_of_nonempty.1
    ((isHamiltonianLoopSpace_constantForm_iff _ (FurtherNotions.eq_zero_of_pairForm _)).1 h).1).1

/-- The closed half-plane with its area form has a boundary, so it is no Hamiltonian loop group
space of the one-point group. -/
theorem not_isHamiltonianLoopSpace_halfPlane
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (EuclideanHalfSpace 2)] :
    ¬ IsHamiltonianLoopSpace (𝓡∂ 2) (s := s) LoopGauge.unitForm
      (FurtherNotions.constantForm (𝓡∂ 2) FurtherNotions.planeForm) (fun _ => 0) := fun h =>
  FurtherNotions.not_boundarylessManifold_halfPlane
    ((isHamiltonianLoopSpace_constantForm_iff _ FurtherNotions.eq_zero_of_planeForm).1 h).2

/-- For the one-point group an area form with a jump is not one of a Hamiltonian loop group
space. -/
theorem not_isHamiltonianLoopSpace_jump
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (ℝ × ℝ)]
    (_htriv : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (x : ℝ × ℝ), γ • x = x) :
    ¬ IsHamiltonianLoopSpace 𝓘(ℝ, ℝ × ℝ) (s := s) LoopGauge.unitForm
      (LoopGauge.areaForm LoopGauge.jump) (fun _ => 0) := fun h =>
  LoopGauge.not_isSmoothForm_areaForm_jump h.isSmoothForm

/-- A nondegenerate form that is not closed is not one of a Hamiltonian loop group space. -/
theorem not_isHamiltonianLoopSpace_unclosedForm
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) FurtherNotions.FourSpace] :
    ¬ IsHamiltonianLoopSpace 𝓘(ℝ, FurtherNotions.FourSpace) (s := s) LoopGauge.unitForm
      FurtherNotions.unclosedForm (fun _ => 0) := fun h =>
  FurtherNotions.extDeriv_unclosedForm_ne_zero h.extDeriv_eq_zero

/-- For the one-point group the identity is the projection of the plane with its area to its
holonomy manifold. -/
theorem isHolonomyManifold_id
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (ℝ × ℝ)]
    [MulAction Unit (ℝ × ℝ)]
    (htriv : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (x : ℝ × ℝ), γ • x = x) :
    IsHolonomyManifold 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (s := s) LoopGauge.unitForm
      (LoopGauge.areaForm fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => ()) id where
  isHamiltonian := isHamiltonianLoopSpace_area htriv one_pos
  surjective := surjective_id
  contMDiff := contMDiff_id
  surjective_mfderiv _ := by rw [mfderiv_id]; exact surjective_id
  eq_iff x y := ⟨fun h => ⟨1, Subgroup.one_mem _, (one_smul _ x).trans h⟩,
    fun ⟨γ, _, h⟩ => (htriv γ x).symm.trans h⟩
  map_smul γ x := (htriv γ x).trans (one_smul Unit x).symm
  momentMap_eq _ := Subsingleton.elim _ _

/-- A bijection with a critical point is not the projection to the holonomy manifold, though all
else holds. -/
theorem not_isHolonomyManifold_cube
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (ℝ × ℝ)]
    [MulAction Unit (ℝ × ℝ)]
    (_htriv : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (x : ℝ × ℝ), γ • x = x) :
    ¬ IsHolonomyManifold 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (s := s) LoopGauge.unitForm
      (LoopGauge.areaForm fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => ())
      (fun x : ℝ × ℝ => (x.1 ^ 3, x.2)) := fun h => by
  obtain ⟨u, hu⟩ := h.surjective_mfderiv (0, 0) ((1, 0) : ℝ × ℝ)
  have h0 : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ 3) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) :=
    ((hasDerivAt_pow 3 (0 : ℝ)).comp_hasFDerivAt_of_eq ((0, 0) : ℝ × ℝ)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))) rfl).congr_fderiv
        (by simp)
  rw [(h0.prodMk hasFDerivAt_snd).hasMFDerivAt.mfderiv] at hu
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Prod.fst hu).symm

/-- Only Hamiltonian loop group spaces have holonomy manifolds: the plane with the zero form has
none. -/
theorem not_isHolonomyManifold_zero
    [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (ℝ × ℝ)]
    [MulAction Unit (ℝ × ℝ)] :
    ¬ IsHolonomyManifold 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (s := s) LoopGauge.unitForm 0 (fun _ => 0)
      (fun _ : ℝ × ℝ => ()) id := fun h =>
  not_isHamiltonianLoopSpace_zero 𝓘(ℝ, ℝ × ℝ) LoopGauge.unitForm (fun _ => 0)
    (x := ((0, 0) : ℝ × ℝ)) (v := ((1, 0) : ℝ × ℝ))
    (fun e => one_ne_zero (α := ℝ) (congrArg Prod.fst e)) h.isHamiltonian

/-- Without a proper moment map there may be no holonomy manifold: a symplectic Hilbert space of
infinite dimension has none for the one-point group. -/
theorem exists_forall_not_isHolonomyManifold :
    ∃ (N : Type) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N)
      (_ : MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) N)
      (σ : (x : N) → TangentSpace 𝓘(ℝ, N) x [⋀^Fin 2]→L[ℝ] ℝ),
      IsHamiltonianLoopSpace 𝓘(ℝ, N) (s := s) LoopGauge.unitForm σ (fun _ => 0) ∧
        ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
          [IsManifold (𝓡 d) ∞ M] [MulAction Unit M] (Φ : M → Unit) (q : N → M),
          ¬ IsHolonomyManifold 𝓘(ℝ, N) (𝓡 d) (s := s) LoopGauge.unitForm σ (fun _ => 0) Φ q := by
  obtain ⟨N, i₁, i₂, i₃, σ, h, hn⟩ :=
    Checks.exists_isHamiltonianLoopSpace_forall_not_isHolonomyManifold (s := s)
  exact ⟨N, i₁, i₂, i₃, σ, h, fun _ M => hn _ _ M _⟩

end Structures

section Example

/-- A point over the unit is a quasi-Hamiltonian space of the circle. -/
theorem isQuasiHamiltonian_point [MulAction Circle (EuclideanSpace ℝ (Fin 0))]
    (hG : ∀ (g : Circle) (p : EuclideanSpace ℝ (Fin 0)), g • p = p) :
    IsQuasiHamiltonian (𝓡 0) circleInner 0 (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : Circle)) where
  contMDiffSMul := ⟨contMDiff_snd.congr fun p => hG p.1 p.2⟩
  isSmoothForm := Manifold.isSmoothForm_zero
  contMDiff_momentMap := contMDiff_const
  momentMap_smul g _ := by rw [mul_one, mul_inv_cancel]
  pullback_smul _ := Manifold.pullback_zero _
  extDeriv_eq := funext fun x => ContinuousAlternatingMap.ext fun v => by
    have hz : v = 0 := funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) (v i) 0
    rw [hz, ContinuousAlternatingMap.map_zero, ContinuousAlternatingMap.map_zero]
  apply_generatingVectorField ξ x v := by
    have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0
    subst hv
    refine Eq.trans rfl (Eq.symm ?_)
    have hP := ContinuousAlternatingMap.map_coord_zero (Manifold.pullback (𝓡 0) (𝓡 1)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : Circle))
      (leftMaurerCartan (𝓡 1) + rightMaurerCartan (𝓡 1)) x)
      (m := ![(0 : EuclideanSpace ℝ (Fin 0))]) 0 rfl
    refine (congrArg (fun a : EuclideanSpace ℝ (Fin 1) => 1 / 2 * circleInner.form a ξ) hP).trans ?_
    show 1 / 2 * inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (ξ : EuclideanSpace ℝ (Fin 1)) = 0
    exact mul_eq_zero_of_right _ (inner_zero_left (E := EuclideanSpace ℝ (Fin 1)) ξ)
  kernel_eq x v := ⟨fun _ => ⟨0, by simp,
    Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩, fun _ w => rfl⟩

/-- Over the point there is a Hamiltonian loop group space of the circle with proper moment map:
its moment map is injective onto the connections with holonomy one, which holds the trivial
connection and that of every winding loop, and its holonomy manifold is the point. -/
theorem exists_circle_loopSpace :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (N : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace F N) (_ : IsManifold 𝓘(ℝ, F) ∞ N)
      (_ : MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle s) N)
      (_ : MulAction Circle (EuclideanSpace ℝ (Fin 0)))
      (σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ)
      (Ψ : N → LoopConnection (EuclideanSpace ℝ (Fin 1)) s) (q : N → EuclideanSpace ℝ (Fin 0)),
      IsHamiltonianLoopSpace 𝓘(ℝ, F) circleInner σ Ψ ∧ IsProperMap Ψ ∧ Injective Ψ ∧
        Set.range Ψ = {A | (loopHolonomy A 1 : Circle) = 1} ∧
        IsHolonomyManifold 𝓘(ℝ, F) (𝓡 0) circleInner σ Ψ (fun _ => (1 : Circle)) q ∧
        Manifold.pullback 𝓘(ℝ, F) (𝓡 0) q 0 = σ + Manifold.pullback 𝓘(ℝ, F)
          𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 1)) s) Ψ
          (loopConnectionForm circleInner) := by
  let act : MulAction Circle (EuclideanSpace ℝ (Fin 0)) :=
    { smul := fun _ p => p, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : CompactSpace (EuclideanSpace ℝ (Fin 0)) := Finite.compactSpace
  have hm : ∀ X, X ≠ 0 → 0 < circleInner.form X X := fun X hX =>
    show 0 < inner ℝ (id X : EuclideanSpace ℝ (Fin 1)) (id X) from
      (real_inner_self_pos (F := EuclideanSpace ℝ (Fin 1))).2 hX
  obtain ⟨F, i₁, i₂, i₃, ch, mf, a, -, -, -, -, hN, hp, hH⟩ :=
    (isQuasiHamiltonian_point (fun _ _ => rfl)).exists_loopSpace (s := s) hm
  refine ⟨F, i₁, i₂, _, _, ch, mf, a, act, _, _, _, hN, hp, fun x y h => ?_, ?_, hH.1, hH.2⟩
  · exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) h)
  · ext A
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2.symm, fun h => ⟨⟨(0, A), h.symm⟩, rfl⟩⟩

/-- The moment map of the quotient is the holonomy itself.  For every `c` in the circle there is a
Hamiltonian loop group space whose connections are those with holonomy `c`, and a constant `b` is
the moment map of its holonomy manifold, a point, exactly when `b = c`. -/
theorem exists_isHolonomyManifold_iff_eq (c : Circle) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (N : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace F N) (_ : IsManifold 𝓘(ℝ, F) ∞ N)
      (_ : MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle s) N)
      (_ : MulAction Circle (EuclideanSpace ℝ (Fin 0)))
      (σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ)
      (Ψ : N → LoopConnection (EuclideanSpace ℝ (Fin 1)) s) (q : N → EuclideanSpace ℝ (Fin 0)),
      Set.range Ψ = {A | (loopHolonomy A 1 : Circle) = c} ∧
        ∀ b : Circle, IsHolonomyManifold 𝓘(ℝ, F) (𝓡 0) circleInner σ Ψ (fun _ => b) q ↔ b = c := by
  let act := trivialAction Circle (EuclideanSpace ℝ (Fin 0))
  obtain ⟨F, i₁, i₂, -, N, i₃, -, i₄, i₅, i₆, σ, Ψ, q, -, -, ⟨x⟩, ⟨hH, -⟩, -, hr, -⟩ :=
    exists_pointLoopSpace (s := s) c
  refine ⟨F, i₁, i₂, N, i₃, i₄, i₅, i₆, act, σ, Ψ, q, ?_, fun b => ⟨fun h => ?_, ?_⟩⟩
  · ext A
    refine ⟨fun ⟨y, hy⟩ => hy ▸ (hH.momentMap_eq y).symm, fun h => ?_⟩
    obtain ⟨y, hy⟩ := (hr (0, A)).2 h.symm
    exact ⟨y, congrArg Prod.snd hy⟩
  · exact (h.momentMap_eq x).trans (hH.momentMap_eq x).symm
  · rintro rfl
    exact hH

open PlaneRotation in
attribute [local instance] rotCharts lieGroup_rot in
/-- With a group that reflects the plane the area form is not invariant, so it is not one of a
Hamiltonian loop group space. -/
theorem not_isHamiltonianLoopSpace_mirror :
    letI := FurtherNotions.mirrorAction
    letI := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
    ¬ IsHamiltonianLoopSpace (𝓡 2) (s := s) rotForm (area 1) (fun _ : Plane => 0) := by
  let := FurtherNotions.mirrorAction
  let := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  intro h
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := EuclideanSpace ℝ (Fin 0)) (G := Rot)
    (s := s)
  refine FurtherNotions.pullback_mirror_ne (Eq.trans ?_ (h.pullback_smul (c (Multiplicative.ofAdd 1))))
  congr 1
  exact funext fun v => congrArg (· • v) (hc _ 0).symm

open PlaneRotation in
attribute [local instance] rotCharts lieGroup_rot in
/-- Only the based loops are divided out: the plane turned by right angles through the value at
`0` is its own holonomy manifold. -/
theorem isHolonomyManifold_plane :
    letI := rotAction
    letI := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
    IsHolonomyManifold (𝓡 2) (𝓡 2) (s := s) rotForm (area 1) (fun _ : Plane => 0)
      (fun _ : Plane => (1 : Rot)) id := by
  let := rotAction
  let := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
    (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  exact
  { isHamiltonian := PlaneRotation.isHamiltonianLoopSpace
      (fun g => ⟨turn g, fun _ => rfl, fun ε => pullback_turn ε g⟩) one_ne_zero
    surjective := surjective_id
    contMDiff := contMDiff_id
    surjective_mfderiv := fun _ => by rw [mfderiv_id]; exact surjective_id
    eq_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, (one_smul _ x).trans h⟩,
      fun ⟨γ, hγ, h⟩ => by
        refine (Eq.trans ?_ h : (x : Plane) = y)
        show x = SobolevLoop.evalHom (0 : AddCircle (1 : ℝ)) γ • x
        rw [MonoidHom.mem_ker.1 hγ, one_smul]⟩
    map_smul := fun _ _ => rfl
    momentMap_eq := fun _ => (loopHolonomy_zero (1 : ℝ)).symm }

/-- **The holonomy manifold is unique** up to one isomorphism: a second manifold has the properties
if and only if an equivariant diffeomorphism carries the projection and the moment map of the first
one to its own. -/
theorem isHolonomyManifold_iff_exists_diffeomorph {F K : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
    {N : Type} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [MulAction (SobolevLoop E G s) N] {d d' : ℕ} {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [MulAction G M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin d')) M'] [IsManifold (𝓡 d') ∞ M']
    [MulAction G M'] {m : OrthogonalStructure 𝓘(ℝ, E) G}
    {σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ : N → LoopConnection E s} {Φ : M → G}
    {q : N → M} {Φ' : M' → G} {q' : N → M'} (h : IsHolonomyManifold J (𝓡 d) m σ Ψ Φ q) :
    IsHolonomyManifold J (𝓡 d') m σ Ψ Φ' q' ↔
      ∃! f : M ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M', (∀ (g : G) p, f (g • p) = g • f p) ∧ (∀ p, Φ' (f p) = Φ p) ∧
        ∀ x, f (q x) = q' x :=
  Checks.isHolonomyManifold_iff_exists_diffeomorph h

/-- **Spaces of several models.**  A loop group space, taken as a space of several models with one
piece, has the manifold `M d` of one dimension as its holonomy manifold there exactly when some
projection makes `M d` its holonomy manifold and pulls back the two-form of `M d` to `σ + Ψ^* ϖ`. -/
theorem isHolonomyManifold_loopManifold_iff {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (N : HamiltonianLoopSpace.{0} m s) {M : (d : ℕ) → QuasiHamiltonianSpace.{0} m d} {d : ℕ}
    (hM : ∀ k, k ≠ d → IsEmpty (M k).carrier) :
    (LoopManifoldSanity.single N).IsHolonomyManifold M ↔ ∃ q : N.carrier → (M d).carrier,
      IsHolonomyManifold 𝓘(ℝ, N.Model) (𝓡 d) m N.form N.momentMap (M d).momentMap q ∧
        Manifold.pullback 𝓘(ℝ, N.Model) (𝓡 d) q (M d).form =
          N.form + Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap
            (loopConnectionForm m) :=
  LoopManifoldSanity.isHolonomyManifold_single_iff N hM

end Example

end

end LieGroup.LoopGroupSanity
