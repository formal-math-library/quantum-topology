/-
The period of the part in hyperbolic space of one lifted tetrahedron.
-/
import Canon.Lemmas.ExtendedBloch.CuspClass
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.AffinePeriod
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CubicDensity
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Measure

/-!
# The integral over a tetrahedron with ideal vertices

A smooth map to `SL(3, ℂ)` that stays in one coset of `N` on each horoball is made, on a
tetrahedron with ideal vertices, into a smooth map of the closed simplex, by letting it be
constant near those vertices. The small pieces of the tetrahedron that lie in horoballs have
period zero, so the periods of the others add up to the integral of the cubic density over the
open tetrahedron.

## Main definitions and results

* `FiniteTypeFoundations.cellJacobian`: the Jacobian matrix of a cell.
* `FiniteTypeFoundations.cubicTrace_eq_zero`: maps into one coset have density zero.
* `FiniteTypeFoundations.exists_period_eq_integral`: the period of a lifted tetrahedron.
-/

open Finsupp SingularSubdivision MeasureTheory CuspChains Filter Topology Hyperbolic
  Hyperbolic.UpperHalfSpace Gauge
open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace FiniteTypeFoundations

variable {n : ℕ}

/-- The sum of triple products of the entries of three matrices is three times the trace of their
antisymmetrised product. -/
theorem three_mul_cubicTrace (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ) :
    3 * cubicTrace A = ∑ i, ∑ j, ∑ k,
      (fun a => A a i j) ⬝ᵥ ((fun a => A a j k) ⨯₃ fun a => A a k i) := by
  have tr3 : ∀ a b c, (A a * (A b * A c)).trace =
      ∑ i, ∑ j, ∑ k, A a i j * (A b j k * A c k i) := fun a b c => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  have c1 : (A 1 * (A 2 * A 0)).trace = (A 0 * (A 1 * A 2)).trace := by
    rw [← mul_assoc, trace_mul_comm]
  have c2 : (A 2 * (A 0 * A 1)).trace = (A 0 * (A 1 * A 2)).trace := by
    rw [trace_mul_comm, mul_assoc]
  have c3 : (A 1 * (A 0 * A 2)).trace = (A 0 * (A 2 * A 1)).trace := by
    rw [trace_mul_comm, mul_assoc]
  have c4 : (A 2 * (A 1 * A 0)).trace = (A 0 * (A 2 * A 1)).trace := by
    rw [← mul_assoc, trace_mul_comm]
  have hs : ∑ i, ∑ j, ∑ k, (fun a => A a i j) ⬝ᵥ ((fun a => A a j k) ⨯₃ fun a => A a k i) =
      (A 0 * (A 1 * A 2)).trace - (A 0 * (A 2 * A 1)).trace +
        ((A 1 * (A 2 * A 0)).trace - (A 1 * (A 0 * A 2)).trace) +
          ((A 2 * (A 0 * A 1)).trace - (A 2 * (A 1 * A 0)).trace) := by
    simp only [tr3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [hs, c1, c2, c3, c4, cubicTrace, mul_sub, Matrix.trace_sub]
  ring

/-- An element of a coset of `N` lies in the plane of the coset. -/
theorem mem_cosetPlane {a b : SpecialLinearGroup (Fin n) ℂ}
    (h : a⁻¹ * b ∈ Ptolemy.unipotentSubgroup n) :
    (b : Matrix (Fin n) (Fin n) ℂ) ∈ cosetPlane a := by
  intro i j hij
  obtain ⟨u, hu, he⟩ := h
  refine Eq.trans ?_ (show ((u : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j from ?_)
  · exact (congrArg (fun g : SpecialLinearGroup (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) i j)
      he).symm
  · rcases hij.lt_or_eq with h' | rfl
    · rw [u.2 h', Matrix.one_apply_ne (ne_of_gt h')]
    · rw [Matrix.one_apply_eq]
      exact congrFun hu j

/-- **A map into one coset of `N` has density zero.** -/
theorem cubicTrace_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → Matrix (Fin n) (Fin n) ℂ} {x : E} (a : SpecialLinearGroup (Fin n) ℂ)
    (h : ∀ᶠ y in 𝓝 x, u y ∈ cosetPlane a) (hu : DifferentiableAt ℝ u x) (v : Fin 3 → E) :
    cubicTrace (fun i => (u x).adjugate * fderiv ℝ u x (v i)) = 0 := by
  set b : Matrix (Fin n) (Fin n) ℂ := ↑a⁻¹
  set W := b * u x
  have hba : (a : Matrix (Fin n) (Fin n) ℂ) * b = 1 := congrArg Subtype.val (mul_inv_cancel a)
  have hd : ∀ w i j, j ≤ i → (b * fderiv ℝ u x w) i j = 0 := fun w i j hij => by
    let T : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      ((Matrix.entryLinearMap ℝ ℂ i j).comp (LinearMap.mulLeft ℝ b))
    have e := (T.hasFDerivAt.comp x hu.hasFDerivAt).congr_of_eventuallyEq
      (f₁ := fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) i j) (h.mono fun y hy => (hy i j hij).symm)
    exact congrArg (fun L : E →L[ℝ] ℂ => L w) (e.unique (hasFDerivAt_const _ x))
  have hW : W.IsUpperTriangular := fun i j hij => by
    have hji : j < i := hij
    exact (h.self_of_nhds i j hji.le).trans (Matrix.one_apply_ne hji.ne')
  have hWd : W.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hW]
    exact Finset.prod_eq_one fun i _ =>
      (h.self_of_nhds i i le_rfl).trans (Matrix.one_apply_eq i)
  have hadj : (u x).adjugate = W.adjugate * b := by
    have e : W.adjugate * b * u x = (u x).adjugate * u x := by
      rw [mul_assoc, adjugate_mul, adjugate_mul, hWd, det_of_mem_cosetPlane h.self_of_nhds]
    have e' := congrArg (· * (u x).adjugate) e
    simp only [mul_assoc, mul_adjugate, det_of_mem_cosetPlane h.self_of_nhds, one_smul,
      mul_one] at e'
    exact e'.symm
  have hstrict : ∀ w i j, j ≤ i → ((u x).adjugate * fderiv ℝ u x w) i j = 0 := fun w i j hij => by
    rw [hadj, mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k < i
    · have : Invertible W := W.invertibleOfIsUnitDet (hWd ▸ isUnit_one)
      have := Matrix.blockTriangular_inv_of_blockTriangular hW (i := i) (j := k)
      rw [show W.adjugate i k = W⁻¹ i k by rw [Matrix.inv_def, hWd, Ring.inverse_one, one_smul],
        this hk, zero_mul]
    · rw [hd w k j (hij.trans (not_lt.1 hk)), mul_zero]
  have h3 := three_mul_cubicTrace fun i => (u x).adjugate * fderiv ℝ u x (v i)
  rw [Finset.sum_eq_zero
    (fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_)]
    at h3
  · simpa using h3
  · have z : ∀ i j, j ≤ i → (fun a => ((u x).adjugate * fderiv ℝ u x (v a)) i j) = 0 :=
      fun i j hij => funext fun a => hstrict (v a) i j hij
    by_cases h1 : j ≤ i
    · simp [z i j h1]
    by_cases h2 : k ≤ j
    · simp [z j k h2]
    simp [z k i ((not_le.1 h1).le.trans (not_le.1 h2).le)]

/-- The entries as a matrix valued function. -/
def matrixFun (f : UpperHalfSpace → SpecialLinearGroup (Fin n) ℂ) (y : ℂ × ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (matrixEntries f y)

/-- At the coordinates of a point it is the value. -/
theorem matrixFun_coords (f : UpperHalfSpace → SpecialLinearGroup (Fin n) ℂ)
    (p : UpperHalfSpace) : matrixFun f (coords p) = f p :=
  matrixEntries_coords f p

/-- The passage from entries to matrices. -/
def entriesToMatrix (n : ℕ) : (Fin n → Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The derivative of the matrix valued function. -/
theorem hasFDerivAt_matrixFun {f : UpperHalfSpace → SpecialLinearGroup (Fin n) ℂ} {y : ℂ × ℝ}
    (hf : DifferentiableAt ℝ (matrixEntries f) y) :
    HasFDerivAt (matrixFun f) ((entriesToMatrix n).comp (fderiv ℝ (matrixEntries f) y)) y :=
  (entriesToMatrix n).hasFDerivAt.comp y hf.hasFDerivAt

/-- The Jacobian matrix of a map of the affine simplex to the coordinate space. -/
def cellJacobian (ψ : (Fin 3 → ℝ) → ℂ × ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun b a => axisCoord (fderiv ℝ ψ x (Pi.single a 1)) b

/-- **The density along a map of affine three-space.** -/
theorem periodDensity_comp {f : UpperHalfSpace → SpecialLinearGroup (Fin n) ℂ}
    {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {ψ : (Fin 3 → ℝ) → ℂ × ℝ} {x : Fin 3 → ℝ}
    (hg : g =ᶠ[𝓝 x] fun y => matrixFun f (ψ y)) (hψ : DifferentiableAt ℝ ψ x) (hpos : 0 < (ψ x).2)
    (hf : DifferentiableAt ℝ (matrixEntries f) (ψ x)) :
    -(1 / 6 : ℂ) * periodDensity g x = (cellJacobian ψ x).det * cubicDensity f (ψ x) := by
  have hd := (((hasFDerivAt_matrixFun hf).comp x hψ.hasFDerivAt).congr_of_eventuallyEq hg).fderiv
  have hadj : (g x).adjugate = (Matrix.of (matrixEntries f (ψ x)))⁻¹ := by
    obtain ⟨p, hp⟩ := exists_coords_eq hpos
    have hone : (matrixFun f (ψ x)).det = 1 := by rw [← hp, matrixFun_coords]; exact (f p).2
    rw [hg.eq_of_nhds, Matrix.inv_def, show (Matrix.of (matrixEntries f (ψ x))).det = 1 from hone,
      Ring.inverse_one, one_smul]
    rfl
  have hent : ∀ i j, (fun a => ((g x).adjugate * fderiv ℝ g x (Pi.single a 1)) i j) =
      mcForm f i j (ψ x) ᵥ* (cellJacobian ψ x).map Complex.ofReal := fun i j => by
    funext a
    rw [hd, hadj]
    show ((Matrix.of (matrixEntries f (ψ x)))⁻¹ * entriesToMatrix n
      (fderiv ℝ (matrixEntries f) (ψ x) (fderiv ℝ ψ x (Pi.single a 1)))) i j = _
    rw [← sum_axisCoord_smul (fderiv ℝ ψ x (Pi.single a 1))]
    simp only [map_sum, map_smul, Finset.mul_sum, Matrix.sum_apply, Matrix.mul_smul,
      Matrix.smul_apply, Complex.real_smul]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show entriesToMatrix n (fderiv ℝ (matrixEntries f) (ψ x) (coordAxis b)) =
      Matrix.of (fderiv ℝ (matrixEntries f) (ψ x) (coordAxis b)) from rfl,
      inv_mul_fderiv_apply hpos hf b i j, mul_comm]
    rfl
  have hdet : ((cellJacobian ψ x).map Complex.ofReal).det = ((cellJacobian ψ x).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (cellJacobian ψ x)).symm
  rw [periodDensity, three_mul_cubicTrace, cubicDensity_eq_sum_triple hpos hf]
  simp only [hent, triple_vecMul, hdet, ← Finset.mul_sum]
  ring

/-- The interior points of the affine simplex have positive barycentric coordinates. -/
theorem pos_of_mem_interior_affineSimplex {k : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ interior (Manifold.affineSimplex k)) (i : Fin (k + 1)) :
    0 < Manifold.barycentric x i := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hmem : ∀ (j : Fin k) (s : ℝ), |s| < ε → x + Pi.single j s ∈ Manifold.affineSimplex k :=
    fun j s hs => hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt (pi_norm_le_iff_of_nonneg (abs_nonneg s) |>.2 fun l => by
        rcases eq_or_ne l j with rfl | hl <;> simp [*]) hs)
  induction i using Fin.cases with
  | zero =>
    simp only [Manifold.barycentric, Fin.cons_zero]
    rcases isEmpty_or_nonempty (Fin k) with he | ⟨⟨j⟩⟩
    · simp
    · have h := (hmem j (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).2
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        if_true] at h
      linarith
  | succ j =>
    have h := (hmem j (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).1 j
    simp only [Pi.add_apply, Pi.single_eq_same] at h
    simp only [Manifold.barycentric, Fin.cons_succ]
    linarith

variable {G P : Type*} [Group G] [MulAction G UpperHalfSpace] [MulAction G P]

/-- A completed ball is open. -/
theorem isOpen_hatBall (B : BallSystem G UpperHalfSpace P) (p : P) : IsOpen (B.hatBall p) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [show B.incl ⁻¹' B.hatBall p = B.ball p from Set.ext fun x => B.incl_mem_hatBall]
    exact B.isOpen_ball p
  · obtain rfl := B.ideal_mem_hatBall.1 hq
    exact Filter.mem_of_superset (B.ball_mem_nhd q) fun x hx => B.incl_mem_hatBall.2 hx

/-- A point lies in one completed ball only. -/
theorem eq_of_mem_hatBall (B : BallSystem G UpperHalfSpace P) {p q : P} {y : B.Hat}
    (hp : y ∈ B.hatBall p) (hq : y ∈ B.hatBall q) : p = q := by
  rcases y with y | r
  · exact B.eq_of_mem (B.incl_mem_hatBall.1 hp) (B.incl_mem_hatBall.1 hq)
  · exact (B.ideal_mem_hatBall.1 hp).symm.trans (B.ideal_mem_hatBall.1 hq)

/-- **The period of a lifted tetrahedron.** Let `F` lie on each horoball in one coset of `N`, and
let the ideal points of a tetrahedron of the completed space be among its vertices, the other
points being given in the coordinates by a smooth map `Λ`. Then the part in hyperbolic space of
the relative chain of the tetrahedron is smooth after `F`, and `-1/6` of its period is the
integral of the cubic density over the open tetrahedron. -/
theorem exists_period_eq_integral (B : BallSystem G UpperHalfSpace P)
    (F : C(UpperHalfSpace, SpecialLinearGroup (Fin 3) ℂ))
    (hF : ContDiffOn ℝ ∞ (matrixEntries F) {x | 0 < x.2})
    (a : P → SpecialLinearGroup (Fin 3) ℂ)
    (ha : ∀ p, ∀ x ∈ B.ball p, (a p)⁻¹ * F x ∈ Ptolemy.unipotentSubgroup 3)
    (σ : C(Splx 3, B.Hat))
    (hσ : ∀ x : Splx 3, (∀ e, x ≠ stdSimplex.vertex e) → σ x ∈ Set.range B.incl)
    {Ω : Set (Fin 4 → ℝ)} {Λ : (Fin 4 → ℝ) → ℂ × ℝ} (hΩ : IsOpen Ω)
    (hΛ : ContDiffOn ℝ ∞ Λ Ω) (hpos : ∀ y ∈ Ω, 0 < (Λ y).2)
    (hval : ∀ x y, σ x = B.incl y → x.1 ∈ Ω ∧ Λ x.1 = coords y) :
    ∃ d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ) (detSlit 3) 3 →₀ ℤ,
      Manifold.toSChain 3 d = push (slInclusion 3) 3 (push F 3
        (B.project (ContinuousMap.id _) 3 (B.toRelative 3 (Finsupp.single σ 1)))) ∧
      -(1 / 6 : ℂ) * cubicPeriod (unitDet 3) d =
        ∫ x in interior (Manifold.affineSimplex 3),
          ((cellJacobian (Λ ∘ Manifold.barycentric) x).det : ℂ) *
            cubicDensity F (Λ (Manifold.barycentric x)) := by
  classical
  -- the pieces
  let 𝒰 : Set (Set (Splx 3)) := (σ ⁻¹' ·) '' B.cover
  have hiff : ∀ (k : ℕ) (τ : C(Splx k, Splx 3)),
      IsSmall B.cover (σ.comp τ) ↔ IsSmall 𝒰 τ := fun k τ => by
    constructor
    · rintro ⟨U, hU, h⟩
      exact ⟨_, ⟨U, hU, rfl⟩, fun _ ⟨t, ht⟩ => ht ▸ h ⟨t, rfl⟩⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, h⟩
      exact ⟨U, hU, fun _ ⟨t, ht⟩ => ht ▸ h ⟨t, rfl⟩⟩
  have hcov : ⋃ U ∈ 𝒰, interior U = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.1 (B.iUnion_interior_cover.ge (Set.mem_univ (σ x)))
    exact Set.mem_biUnion ⟨U, hU, rfl⟩ (preimage_interior_subset_interior_preimage σ.continuous hx)
  obtain ⟨c, hc, hcP⟩ := exists_toSmall_period (n := 3) 𝒰 (ContinuousMap.id (Splx 3))
  have hsmall : ∀ w ∈ c.support, IsSmall B.cover (σ.comp (affine w)) := fun w hw => by
    refine (hiff 3 _).2 ?_
    have hinj : Function.Injective fun w : Fin 4 → Splx 3 =>
        (ContinuousMap.id (Splx 3)).comp (affine w) := fun w w' hww => funext fun i => by
      rw [← affine_vertex w i, ← affine_vertex w' i]
      exact DFunLike.congr_fun hww (stdSimplex.vertex i)
    have key : (ContinuousMap.id (Splx 3)).comp (affine w) ∈
        (toSmall 𝒰 3 (Finsupp.single (ContinuousMap.id (Splx 3)) 1)).support := ?_
    · simpa using smallSupp_toSmall hcov _ _ key
    rw [hc]
    show _ ∈ (Finsupp.mapDomain _ c).support
    rw [Finsupp.mapDomain_support_of_injective hinj]
    exact Finset.mem_image_of_mem _ hw
  -- neighbourhoods of the ideal vertices
  let J := {e : Fin 4 // ∃ p, σ (stdSimplex.vertex e) = B.ideal p}
  choose pt hpt using fun e : J => e.2
  let K : Set (Fin 4 → ℝ) := ⋃ w ∈ c.support,
    if Set.range (σ.comp (affine w)) ⊆ Set.range B.incl then Set.range fun t => (affine w t).1
    else ∅
  have hK : IsCompact K := c.support.finite_toSet.isCompact_biUnion fun w _ => by
    split_ifs
    · exact isCompact_range (continuous_subtype_val.comp (affine w).continuous)
    · exact isCompact_empty
  have hrad : ∀ e : J, ∃ r > 0, r ≤ 1 / 3 ∧
      ∀ y, dist y (stdSimplex.vertex (S := ℝ) e.1).1 ≤ r →
        y ∉ K ∧ ∀ h : y ∈ stdSimplex ℝ (Fin 4), σ ⟨y, h⟩ ∈ B.hatBall (pt e) := fun e => by
    have he : (stdSimplex.vertex (S := ℝ) e.1).1 ∉ K := fun he => by
      simp only [K, Set.mem_iUnion] at he
      obtain ⟨w, hw, he⟩ := he
      split_ifs at he with hin
      · obtain ⟨t, ht⟩ := he
        obtain ⟨y, hy⟩ := hin ⟨t, rfl⟩
        rw [ContinuousMap.comp_apply, show affine w t = stdSimplex.vertex e.1 from Subtype.ext ht,
          hpt e] at hy
        exact Sum.inl_ne_inr hy
      · exact he
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
      ((isOpen_hatBall B (pt e)).preimage σ.continuous)
    have hemem : (stdSimplex.vertex (S := ℝ) e.1).1 ∈ O :=
      (Set.ext_iff.1 hOe (stdSimplex.vertex e.1)).2 (show σ _ ∈ B.hatBall _ from
        hpt e ▸ Or.inl rfl)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.sdiff hK.isClosed) _ ⟨hemem, he⟩
    have hm : (0 : ℝ) < min r (1 / 3) := lt_min hr (by norm_num)
    exact ⟨min r (1 / 3) / 2, half_pos hm, (half_le_self hm.le).trans (min_le_right _ _),
      fun y hy =>
      have hy' := hball (Metric.mem_ball.2 ((hy.trans_lt (half_lt_self hm)).trans_le
        (min_le_left _ _)))
      ⟨hy'.2, fun h => (Set.ext_iff.1 hOe ⟨y, h⟩).1 hy'.1⟩⟩
  choose r hr hr3 hrK using hrad
  let β : ∀ e : J, ContDiffBump (stdSimplex.vertex (S := ℝ) e.1).1 := fun e =>
    ⟨r e / 2, r e, half_pos (hr e), half_lt_self (hr e)⟩
  have hβ : ∀ e y, r e ≤ dist y (stdSimplex.vertex (S := ℝ) e.1).1 → β e y = 0 := fun e y =>
    (β e).zero_of_le_dist
  have hdisj : ∀ e e' y, dist y (stdSimplex.vertex (S := ℝ) e.1).1 < r e →
      dist y (stdSimplex.vertex (S := ℝ) e'.1).1 < r e' → e = e' := fun e e' y he he' => by
    by_contra hne
    have h1 := dist_le_pi_dist (stdSimplex.vertex (S := ℝ) e.1).1
      (stdSimplex.vertex (S := ℝ) e'.1).1 e.1
    simp only [Pi.single_eq_same,
      Pi.single_eq_of_ne (fun h => hne (Subtype.ext h)), dist_zero_right, norm_one] at h1
    have h2 := dist_triangle_left (stdSimplex.vertex (S := ℝ) e.1).1
      (stdSimplex.vertex (S := ℝ) e'.1).1 y
    have := hr3 e
    have := hr3 e'
    simp only at h2 he he'
    linarith
  -- the map of the closed simplex
  let M : (Fin 4 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ := fun y => matrixFun F (Λ y)
  let Φ : (Fin 4 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ := fun y =>
    (1 - ∑ e, β e y) • M y + ∑ e, β e y • (a (pt e) : Matrix (Fin 3) (Fin 3) ℂ)
  have hM : ∀ y ∈ Ω, ContDiffAt ℝ ∞ M y := fun y hy =>
    (entriesToMatrix 3).contDiff.contDiffAt.comp y
      (((hF _ (hpos y hy)).contDiffAt (isOpen_halfSpace.mem_nhds (hpos y hy))).comp y
        ((hΛ y hy).contDiffAt (hΩ.mem_nhds hy)))
  let U₀ : Set (Fin 4 → ℝ) :=
    Ω ∪ ⋃ e : J, Metric.ball (stdSimplex.vertex (S := ℝ) e.1).1 (r e / 2)
  have hU₀ : IsOpen U₀ := hΩ.union (isOpen_iUnion fun e => Metric.isOpen_ball)
  have hnear : ∀ e : J, ∀ y, dist y (stdSimplex.vertex (S := ℝ) e.1).1 < r e / 2 →
      Φ y = (a (pt e) : Matrix (Fin 3) (Fin 3) ℂ) := fun e y hy => by
    have h1 : β e y = 1 := (β e).one_of_mem_closedBall (Metric.mem_closedBall.2 hy.le)
    have h0 : ∀ e', e' ≠ e → β e' y = 0 := fun e' he' => hβ e' y <| not_lt.1 fun h =>
      he' (hdisj e' e y h (hy.trans (half_lt_self (hr e))))
    simp only [Φ]
    rw [Finset.sum_eq_single e (fun e' _ h => h0 e' h) (by simp),
      Finset.sum_eq_single e (fun e' _ h => by rw [h0 e' h, zero_smul]) (by simp), h1, sub_self,
      zero_smul, zero_add, one_smul]
  have hΦ : ContDiffOn ℝ ∞ Φ U₀ := fun y hy => ContDiffAt.contDiffWithinAt <| by
    rcases hy with hy | hy
    · exact ((contDiffAt_const.sub (ContDiffAt.sum fun e _ => (β e).contDiffAt)).smul
        (hM y hy)).add (ContDiffAt.sum fun e _ => (β e).contDiffAt.smul contDiffAt_const)
    · obtain ⟨e, hy⟩ := Set.mem_iUnion.1 hy
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz =>
          hnear e z (Metric.mem_ball.1 hz))
  -- its values
  have hplane : ∀ (x : Splx 3) p, σ x ∈ B.hatBall p → Φ x.1 ∈ cosetPlane (a p) := fun x p hxp => by
    have hap : (a p : Matrix (Fin 3) (Fin 3) ℂ) ∈ cosetPlane (a p) :=
      mem_cosetPlane (by rw [inv_mul_cancel]; exact one_mem _)
    by_cases hx : σ x ∈ Set.range B.incl
    · obtain ⟨y, hy⟩ := hx
      have hyp : y ∈ B.ball p := B.incl_mem_hatBall.1 (hy ▸ hxp)
      have hMy : M x.1 ∈ cosetPlane (a p) := by
        simp only [M, (hval x y hy.symm).2, matrixFun_coords]
        exact mem_cosetPlane (ha p y hyp)
      have hp : ∀ e, β e x.1 ≠ 0 → pt e = p := fun e he => eq_of_mem_hatBall B
        ((hrK e x.1 (not_le.1 fun h => he (hβ e x.1 h)).le).2 x.2) hxp
      by_cases hall : ∀ e, β e x.1 = 0
      · simpa [Φ, hall] using hMy
      · push Not at hall
        obtain ⟨e, he⟩ := hall
        have h0 : ∀ e', e' ≠ e → β e' x.1 = 0 := fun e' he' => by
          by_contra h
          exact he' (hdisj e' e x.1 (not_le.1 fun h' => h (hβ e' _ h'))
            (not_le.1 fun h' => he (hβ e _ h')))
        simp only [Φ]
        rw [Finset.sum_eq_single e (fun e' _ h => h0 e' h) (by simp),
          Finset.sum_eq_single e (fun e' _ h => by rw [h0 e' h, zero_smul]) (by simp), hp e he]
        exact convex_cosetPlane (a p) hMy hap (sub_nonneg.2 (β e).le_one) (β e).nonneg (by ring)
    · obtain ⟨q, hq⟩ : ∃ q, σ x = B.ideal q := by
        rcases hσx : σ x with y | q
        · exact absurd ⟨y, hσx.symm⟩ hx
        · exact ⟨q, rfl⟩
      obtain ⟨e, rfl⟩ : ∃ e, x = stdSimplex.vertex e := by
        by_contra h
        exact hx (hσ x (not_exists.1 h))
      have hpe : pt ⟨e, q, hq⟩ = p :=
        eq_of_mem_hatBall B (Or.inl (hpt ⟨e, q, hq⟩)) hxp
      rw [hnear ⟨e, q, hq⟩ _ (by rw [dist_self]; exact half_pos (hr _)), hpe]
      exact hap
  have hfar : ∀ (x : Splx 3) y, σ x = B.incl y → (∀ e, β e x.1 = 0) →
      Φ x.1 = (F y : Matrix (Fin 3) (Fin 3) ℂ) := fun x y hy h0 => by
    simp [Φ, M, h0, (hval x y hy).2, matrixFun_coords]
  have hdet : ∀ x : Splx 3, (Φ x.1).det = 1 := fun x => by
    by_cases hall : ∀ e, β e x.1 = 0
    · by_cases hx : σ x ∈ Set.range B.incl
      · obtain ⟨y, hy⟩ := hx
        rw [hfar x y hy.symm hall]
        exact (F y).2
      · rcases hσx : σ x with y | q
        · exact absurd ⟨y, hσx.symm⟩ hx
        · exact det_of_mem_cosetPlane (hplane x q (hσx ▸ Or.inl rfl))
    · push Not at hall
      obtain ⟨e, he⟩ := hall
      exact det_of_mem_cosetPlane
        (hplane x _ ((hrK e x.1 (not_le.1 fun h => he (hβ e x.1 h)).le).2 x.2))
  have hmem : ∀ x : Splx 3, x.1 ∈ U₀ ∩ Φ ⁻¹' detSlit 3 := fun x => by
    refine ⟨?_, ?_⟩
    · by_cases hx : σ x ∈ Set.range B.incl
      · obtain ⟨y, hy⟩ := hx
        exact Or.inl (hval x y hy.symm).1
      · obtain ⟨e, rfl⟩ : ∃ e, x = stdSimplex.vertex e := by
          by_contra h
          exact hx (hσ x (not_exists.1 h))
        rcases hσx : σ (stdSimplex.vertex e) with y | q
        · exact absurd ⟨y, hσx.symm⟩ hx
        · exact Or.inr (Set.mem_iUnion.2 ⟨⟨e, q, hσx⟩, Metric.mem_ball_self (half_pos (hr _))⟩)
    · show (Φ x.1).det ∈ Complex.slitPlane
      rw [hdet]
      exact Complex.one_mem_slitPlane
  let τ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ) (detSlit 3) 3 :=
    ⟨fun x => intoDetSlit 3 (Φ x.1), _, fun y => intoDetSlit 3 (Φ y),
      hΦ.continuousOn.isOpen_inter_preimage hU₀ (detSlit 3).2, fun x hx => hmem ⟨x, hx⟩,
      (contMDiffOn_intoDetSlit 3).comp (hΦ.mono Set.inter_subset_left).contMDiffOn
        fun y hy => hy.2, fun _ => rfl⟩
  obtain ⟨f₄, hf₄, hτ⟩ := τ.exists_eq_map_inclusion
  let f : (Fin 3 → ℝ) → detSlit 3 := f₄ ∘ Manifold.barycentric
  have hf : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ) ∞ f :=
    hf₄.comp (Manifold.contDiff_barycentric 3).contMDiff
  have hfval : ∀ x : Splx 3, (f (Fin.tail x.1)).1 = Φ x.1 := fun x => by
    show (f₄ (Manifold.barycentric (Fin.tail x.1))).1 = _
    rw [Manifold.barycentric_tail x.2.2,
      show f₄ x.1 = τ.1 x from (congrFun (congrArg Subtype.val hτ) x).symm]
    exact coe_intoDetSlit 3 (hmem x).2
  let g := (unitDet 3).comap hf
  have hgval : ∀ x : Splx 3, g (Fin.tail x.1) = Φ x.1 := fun x => by
    rw [GaugeTransformation.comap_apply, unitDet_apply_of_det_eq_one 3 (by rw [hfval, hdet]), hfval]
  -- the periods of the pieces
  let piece : (Fin 4 → Splx 3) → Manifold.SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 3 := fun w =>
    ⟨(standardMap 3).comp (affine w),
      Manifold.comp_affine_mem_smoothMaps (standardMap_mem 3) w⟩
  let keep : (Fin 4 → Splx 3) → Prop := fun w =>
    Set.range (σ.comp (affine w)) ⊆ Set.range B.incl ∧
      ∀ p, ¬ Set.range (σ.comp (affine w)) ⊆ B.hatBall p
  refine ⟨∑ w ∈ c.support,
    if keep w then Finsupp.single ((piece w).map hf) (c w) else 0, ?_, ?_⟩
  · -- the chain
    have e : B.project (ContinuousMap.id _) 3 (B.toRelative 3 (Finsupp.single σ 1)) =
        ∑ w ∈ c.support, c w •
          B.project (ContinuousMap.id _) 3 (B.reduceHat 3 (σ.comp (affine w))) := by
      have hpush : toSmall B.cover 3 (Finsupp.single σ 1) =
          push σ 3 (real (ContinuousMap.id _) 3 c) := by
        rw [← hc, push_toSmall σ hiff, push_single, ContinuousMap.comp_id]
      rw [BallSystem.toRelative, LinearMap.comp_apply, hpush, push_real, ContinuousMap.comp_id]
      conv_lhs => rw [← c.sum_single, Finsupp.sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finsupp.smul_single_one w, map_smul, map_smul, map_smul, real_single,
        linearCombination_single, one_smul]
    rw [e, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [map_smul]
    split_ifs with hk
    · have hnb : ∀ p, ¬ Set.range (B.restrict _ hk.1) ⊆ B.ball p := fun p hp => hk.2 p (by
        rintro _ ⟨t, rfl⟩
        rw [← B.incl_restrict _ hk.1 t]
        exact B.incl_mem_hatBall.2 (hp ⟨t, rfl⟩))
      rw [BallSystem.reduceHat, dif_pos hk.1, B.reduce_of_forall hnb]
      simp only [BallSystem.project, linearCombination_single, one_smul, push_single,
        ContinuousMap.id_comp, Finsupp.smul_single, smul_eq_mul, mul_one]
      refine (Finsupp.mapDomain_single).trans (congrArg (fun τ => Finsupp.single τ (c w)) ?_)
      refine ContinuousMap.ext fun t => Subtype.ext ?_
      show (f (Fin.tail (affine w t).1)).1 = (F (B.restrict _ hk.1 t) : Matrix (Fin 3) (Fin 3) ℂ)
      rw [hfval]
      refine hfar (affine w t) _ (B.incl_restrict _ hk.1 t).symm fun e => hβ e _ (not_lt.1 fun h =>
        (hrK e _ h.le).1 ?_)
      simp only [K, Set.mem_iUnion]
      exact ⟨w, hw, by rw [if_pos hk.1]; exact ⟨t, rfl⟩⟩
    · have hz : B.project (ContinuousMap.id _) 3 (B.reduceHat 3 (σ.comp (affine w))) = 0 := by
        obtain ⟨U, hU, hr'⟩ := hsmall w hw
        rcases hU with rfl | ⟨p, rfl⟩
        · simp only [keep, hr', true_and, not_forall, not_not] at hk
          obtain ⟨p, hp⟩ := hk
          rw [B.reduceHat_succ_of_subset hp, map_zero]
        · rw [B.reduceHat_succ_of_subset hr', map_zero]
      simp only [hz, map_zero, smul_zero]
  · -- the period
    have hgone : ∀ w, cubicPeriod g (Finsupp.single (piece w) 1) =
        cubicPeriod (unitDet 3) (Finsupp.single ((piece w).map hf) 1) := fun w => by
      rw [cubicPeriod_comap, Manifold.pushChain_single]
    have hd : cubicPeriod (unitDet 3)
        (∑ w ∈ c.support, if keep w then Finsupp.single ((piece w).map hf) (c w) else 0) =
        cubicPeriod g (∑ w ∈ c.support, Finsupp.single (piece w) (c w)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      conv_rhs => rw [← Finsupp.smul_single_one (piece w), map_zsmul, hgone]
      split_ifs with hk
      · rw [← Finsupp.smul_single_one, map_zsmul]
      · obtain ⟨p, hp⟩ : ∃ p, Set.range (σ.comp (affine w)) ⊆ B.hatBall p := by
          obtain ⟨U, hU, hr'⟩ := hsmall w hw
          rcases hU with rfl | ⟨p, rfl⟩
          · simpa only [keep, hr', true_and, not_forall, not_not] using hk
          · exact ⟨p, hr'⟩
        rw [map_zero, cubicPeriod_unitDet_eq_zero, smul_zero]
        rw [show Manifold.toSChain 3 (Finsupp.single ((piece w).map hf) (1 : ℤ)) =
          Finsupp.single (⟨((piece w).map hf).1, ((piece w).map hf).continuous⟩ :
            C(Splx 3, detSlit 3)) 1 from
            Finsupp.mapDomain_single]
        refine smallSupp_single (?_ : IsSmall (cosetCover 3) _) 1
        refine ⟨_, ⟨a p, rfl⟩, ?_⟩
        rintro _ ⟨t, rfl⟩
        show (f (Fin.tail (affine w t).1)).1 ∈ cosetPlane (a p)
        rw [hfval]
        exact hplane _ p (hp ⟨t, rfl⟩)
    have hreal : Manifold.toSChain 3 (∑ w ∈ c.support, Finsupp.single (piece w) (c w)) =
        real (standardMap 3) 3 c := by
      conv_rhs => rw [← c.sum_single, Finsupp.sum, map_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => Finsupp.mapDomain_single.trans ?_
      rw [← Finsupp.smul_single_one w, map_smul, real_single, Finsupp.smul_single, smul_eq_mul,
        mul_one]
      rfl
    rw [hd, hcP g _ hreal, cubicPeriod_standard, ← integral_const_mul]
    have hae : interior (Manifold.affineSimplex 3) =ᵐ[volume] Manifold.affineSimplex 3 := by
      refine interior_subset.eventuallyLE.antisymm (MeasureTheory.ae_le_set.2 ?_)
      exact measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure)
        ((AffineSimplex.convex 3).addHaar_frontier volume)
    rw [← setIntegral_congr_set hae]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx => ?_
    let z : Splx 3 := Manifold.affineSimplex.toStdSimplex ⟨x, interior_subset hx⟩
    have hz : z.1 = Manifold.barycentric x := rfl
    obtain ⟨y, hy⟩ := hσ z fun e he => by
      obtain ⟨i, hi⟩ := exists_ne e
      have h0 := pos_of_mem_interior_affineSimplex hx i
      rw [← hz, he] at h0
      change 0 < (stdSimplex.vertex e : Fin 4 → ℝ) i at h0
      simp [stdSimplex.vertex_coe, hi] at h0
    obtain ⟨hzΩ, hzy⟩ := hval z y hy.symm
    have hψ : DifferentiableAt ℝ (Λ ∘ Manifold.barycentric) x :=
      ((((hΛ _ hzΩ).contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by simp))).comp x
        ((Manifold.contDiff_barycentric 3).differentiable (by simp) x)
    have hentd : DifferentiableAt ℝ (matrixEntries F) (coords y) :=
      ((hF _ y.t_pos).contDiffAt (isOpen_halfSpace.mem_nhds y.t_pos)).differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ g.toFun x :=
      (contMDiff_iff_contDiff.1 g.smooth').differentiable (by simp) x
    by_cases hball : ∃ p, y ∈ B.ball p
    · obtain ⟨p, hp⟩ := hball
      have h1 : periodDensity g.toFun x = 0 := by
        refine mul_eq_zero_of_right _ (cubicTrace_eq_zero (a p) ?_ hgd _)
        have hc0 : ContinuousAt (fun u => σ (stdSimplex.map id (
            Manifold.affineSimplex.toStdSimplex u))) (⟨x, interior_subset hx⟩ :
              Manifold.affineSimplex 3) :=
          (σ.continuous.comp ((stdSimplex.continuous_map _).comp (Continuous.subtype_mk
            ((AffineSimplex.contDiff_cons 3).continuous.comp continuous_subtype_val)
              _))).continuousAt
        have hnhds := hc0.preimage_mem_nhds ((isOpen_hatBall B p).mem_nhds (by
          rw [stdSimplex.map_id_apply]
          exact hy ▸ B.incl_mem_hatBall.2 hp))
        rw [mem_nhds_subtype] at hnhds
        obtain ⟨V, hV, hsub⟩ := hnhds
        filter_upwards [hV, isOpen_interior.mem_nhds hx] with u hu hu'
        have hu'' := hsub (show (⟨u, interior_subset hu'⟩ : Manifold.affineSimplex 3) ∈
          Subtype.val ⁻¹' V from hu)
        rw [Set.mem_preimage, stdSimplex.map_id_apply] at hu''
        have e := hgval (Manifold.affineSimplex.toStdSimplex ⟨u, interior_subset hu'⟩)
        rw [show Fin.tail (Manifold.affineSimplex.toStdSimplex ⟨u, interior_subset hu'⟩).1 = u from
          Fin.tail_cons (α := fun _ : Fin 4 => ℝ) _ _] at e
        exact e ▸ hplane _ p hu''
      have h2 : cubicDensity F (coords y) = 0 := by
        have hopen : ∀ᶠ q in 𝓝 (coords y), matrixFun F q ∈ cosetPlane (a p) :=
          eventually_nhds_coords (eventually_of_mem ((B.isOpen_ball p).mem_nhds hp) fun q hq => by
            rw [matrixFun_coords]
            exact mem_cosetPlane (ha p q hq))
        have h0 := cubicTrace_eq_zero (a p) hopen (hasFDerivAt_matrixFun hentd).differentiableAt
          coordAxis
        rw [cubicTrace, (hasFDerivAt_matrixFun hentd).fderiv] at h0
        have hinv : (Matrix.of (matrixEntries F (coords y)))⁻¹ =
            (matrixFun F (coords y)).adjugate := by
          rw [Matrix.inv_def, show (Matrix.of (matrixEntries F (coords y))).det = 1 from
            det_of_mem_cosetPlane hopen.self_of_nhds, Ring.inverse_one, one_smul]
          rfl
        simp only [cubicDensity, hinv]
        exact mul_eq_zero_of_right _ h0
      rw [← hz, hzy, h1, h2, mul_zero, mul_zero]
    · have hev : g.toFun =ᶠ[𝓝 x] fun u => matrixFun F ((Λ ∘ Manifold.barycentric) u) := by
        have h0 : ∀ᶠ u in 𝓝 x, ∀ e, β e (Manifold.barycentric u) = 0 := by
          refine Filter.eventually_all.2 fun e => ?_
          by_cases hle : r e < dist z.1 (stdSimplex.vertex (S := ℝ) e.1).1
          · exact Filter.eventually_of_mem ((isOpen_lt continuous_const
              ((Manifold.contDiff_barycentric 3).continuous.dist continuous_const)).mem_nhds
                (show r e < dist (Manifold.barycentric x) _ from hle))
              fun u hu => hβ e _ hu.le
          · refine (hball ⟨pt e, B.incl_mem_hatBall.1 ?_⟩).elim
            exact hy ▸ (hrK e z.1 (not_lt.1 hle)).2 z.2
        filter_upwards [h0, isOpen_interior.mem_nhds hx] with u hu hu'
        let zu : Splx 3 := Manifold.affineSimplex.toStdSimplex ⟨u, interior_subset hu'⟩
        have e := hgval zu
        rw [show Fin.tail zu.1 = u from Fin.tail_cons (α := fun _ : Fin 4 => ℝ) _ _] at e
        refine e.trans ?_
        simp only [Φ, M, show zu.1 = Manifold.barycentric u from rfl, hu, Finset.sum_const_zero,
          sub_zero, one_smul, zero_smul, add_zero, Function.comp_apply]
      exact periodDensity_comp hev hψ (hpos _ hzΩ)
        (by rw [Function.comp_apply, ← hz, hzy]; exact hentd)

end FiniteTypeFoundations

end
