/-
The strata of the largest ones among linear functions.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Manifold
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Product
import Canon.Lemmas.OrientedStratified.MarkedCircle
import Canon.Lemmas.OrientedStratified.ModelsTopOriented
import Canon.Lemmas.OrientedStratified.SphereProdLine
import Canon.Lemmas.PL.SimplexSign

/-!
# Largest linear functions

Let `p` be a simplex in Euclidean space. The strata of the largest ones among the functions
`⟪p v, y⟫` are the cone over those on the unit sphere. If the simplex has full dimension, then the
origin is a stratum, whose sign is given by the orientation of the simplex.

## Main results

* `OrientedStratified.isTransverseAt_inner`, `OrientedStratified.isTransverseAt_inner_sphere`: the
  strata of Euclidean space and of the sphere.
* `OrientedStratified.isSphereOriented_ofLargest`: the sphere is oriented as the boundary of the
  ball.
* `OrientedStratified.isOrientedIsoAt_cone_ofLargest`: the strata of Euclidean space are the cone.
-/

open Set Filter Topology SignedModel MaximalAtlas Module
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

universe v

namespace OrientedStratified

section Transverse

variable {m n : ℕ} {V : Type v} [Fintype V] [Nonempty V] {p : V → Euc n}

theorem isTransverseAt_inner_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (o : Manifold.Orientation (𝓡 m) M) {f : M → Euc n} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) {x : M}
    (hp : AffineIndependent ℝ fun v : largest fun v => ⟪p v, f x⟫_ℝ => p v)
    (h : ∀ u : Euc n, (∀ v, ⟪u, mvfderiv (𝓡 m) f x v⟫_ℝ = 0) → ⟪u, f x⟫_ℝ = 0 → u = 0) :
    IsTransverseAt (ofOrientation o) (fun x v => ⟪p v, f x⟫_ℝ) x := by
  have hs : ContDiff ℝ ∞ fun (y : Euc n) v => ⟪p v, y⟫_ℝ :=
    contDiff_pi.2 fun v => contDiff_const.inner ℝ contDiff_id
  refine isTransverseAt_ofOrientation o (.of_forall fun y => (hs.contMDiff.comp hf).contMDiffAt) ?_
  let D : EuclideanSpace ℝ (Fin m) →L[ℝ] Euc n := mvfderiv (𝓡 m) f x
  have hd : ∀ v, mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun y => ⟪p v, f y⟫_ℝ) x = (innerSL ℝ (p v)).comp D :=
    fun v => ((innerSL ℝ (p v)).hasFDerivAt.hasMFDerivAt.comp x
      ((hf.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
  refine affineIndependent_iff.2 fun s w hw hs => ?_
  refine affineIndependent_iff.1 hp s w hw ?_
  refine h _ (fun u : EuclideanSpace ℝ (Fin m) => ?_) ?_
  · have h1 : ∑ v ∈ s, w v • (innerSL ℝ (p v)).comp D = 0 :=
      (Finset.sum_congr rfl fun v _ => congrArg (w v • ·) (hd v).symm).trans hs
    have h2 := DFunLike.congr_fun h1 u
    rw [sum_apply] at h2
    rw [sum_inner]
    exact (Finset.sum_congr rfl fun v _ => real_inner_smul_left _ _ _).trans h2
  · obtain ⟨v₀, hv₀⟩ := largest_nonempty fun v => ⟪p v, f x⟫_ℝ
    have h1 : ∀ v ∈ s, ⟪w v • p v, f x⟫_ℝ =
        w v * ⟪p v₀, f x⟫_ℝ := fun v _ => (real_inner_smul_left _ _ _).trans
      (congrArg (w v * ·) ((mem_largest.1 hv₀ v).antisymm (mem_largest.1 v.2 v₀)))
    rw [sum_inner, Finset.sum_congr rfl h1, ← Finset.sum_mul, hw, zero_mul]

theorem isTransverseAt_inner (hp : AffineIndependent ℝ p) (y : Euc n) :
    IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean n)) (fun y v => ⟪p v, y⟫_ℝ) y :=
  isTransverseAt_inner_comp _ contMDiff_id (hp.comp_embedding (.subtype _)) fun u hu _ =>
    inner_self_eq_zero.1 <| (congrArg (fun L : Euc n →L[ℝ] Euc n => ⟪u, L u⟫_ℝ)
      (mfderiv_id (I := 𝓡 n))).symm.trans (hu u)

theorem isTransverseAt_inner_sphere_of_largest {p : V → Euc (n + 1)} {x : UnitSphere n}
    (hp : AffineIndependent ℝ fun v : largest fun v => ⟪p v, (x : Euc (n + 1))⟫_ℝ => p v) :
    IsTransverseAt (roundSphere n) (fun x v => ⟪p v, (x : Euc (n + 1))⟫_ℝ) x := by
  have : Fact (finrank ℝ (Euc (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine isTransverseAt_inner_comp _ contMDiff_coe_sphere hp fun u hu hx => ?_
  obtain ⟨v, rfl⟩ := (range_mvfderiv_subtypeVal (n := n) x).ge
    ((Submodule.mem_orthogonal_singleton_iff_inner_left).2 hx)
  exact inner_self_eq_zero.1 (hu v)

theorem isTransverseAt_inner_sphere {p : V → Euc (n + 1)} (hp : AffineIndependent ℝ p)
    (x : UnitSphere n) :
    IsTransverseAt (roundSphere n) (fun x v => ⟪p v, (x : Euc (n + 1))⟫_ℝ) x :=
  isTransverseAt_inner_sphere_of_largest (hp.comp_embedding (.subtype _))

end Transverse

theorem largest_mul {V : Type v} [Fintype V] {r : ℝ} (hr : 0 < r) (b : V → ℝ) :
    largest (fun v => r * b v) = largest b := by
  ext v
  simp only [mem_largest, mul_le_mul_iff_right₀ hr]

theorem eucChart_mem_manifoldCharts (n : ℕ) :
    eucChart n ∈ manifoldCharts (Manifold.Orientation.euclidean n) := fun x _ =>
  ⟨(Diffeomorph.refl (𝓡 n) (Euc n) ∞).isLocalDiffeomorph x, by
    rw [show signedEuclidean n (eucChart n x).1 = Manifold.Orientation.euclidean n from if_pos rfl]
    exact Manifold.Orientation.preservesAt_id _ x⟩

/-- The two atlases of Euclidean space are the same. -/
theorem isIsoAt_eucAtlas {n : ℕ} (y : Euc n) :
    (ofOrientation (Manifold.Orientation.euclidean n)).topological.IsIsoAt (eucAtlas n _) id y :=
  ⟨eucChart n, subset_topological _ (subset_generate _ _ (eucChart_mem_manifoldCharts n)),
    eucChart n, by
      unfold eucAtlas singleChartAtlas
      exact subset_generate _ _ rfl, trivial, fun _ h => h, fun _ _ => rfl⟩

section Sphere

variable {n : ℕ} {V : Type v} [Fintype V] [LinearOrder V] {s : ℤˣ}

/-- The sphere with the strata of largest functions is oriented as the boundary of the ball. -/
theorem isSphereOriented_ofLargest {l : UnitSphere n → V → ℝ}
    (h : ∀ x, IsTransverseAt (roundSphere n) l x) :
    (Stratification.ofLargest s _ l h).IsSphereOriented := fun q =>
  ((isOrientedIsoAt_prodLine_ofLargest h q).1.comp
    (isIsoAt_prodLine_roundSphere q).topological).comp (isIsoAt_eucAtlas _)

variable {p : V → Euc (n + 1)}
  (hS : ∀ x, IsTransverseAt (roundSphere n) (fun x v => ⟪p v, (x : Euc (n + 1))⟫_ℝ) x)
  (hE : ∀ y, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean (n + 1)))
    (fun y v => ⟪p v, y⟫_ℝ) y)

theorem isOrientedIsoAt_cone_ofLargest_of_ne (ε : ℤˣ) {y : Euc (n + 1)} (hy : y ≠ 0) :
    ((Stratification.ofLargest s _ _ hS).cone ε).IsOrientedIsoAt (.ofLargest s _ _ hE) id y := by
  let q : UnitSphere n × (univ : Set ℝ) := (direction y hy, ⟨Real.log ‖y‖, trivial⟩)
  have hq : Real.exp q.2 • (q.1 : Euc (n + 1)) = y := by
    simp [q, direction, smul_smul, Real.exp_log (norm_pos_iff.2 hy), hy]
  have hl : ∀ (q : UnitSphere n × (univ : Set ℝ)) v, ⟪p v, Real.exp q.2 • (q.1 : Euc (n + 1))⟫_ℝ =
      Real.exp q.2 * ⟪p v, (q.1 : Euc (n + 1))⟫_ℝ := fun q v => real_inner_smul_right _ _ _
  have h1 := isOrientedIsoAt_ofLargest (s := s) (fun q => (hS q.1).prodLine q.2) hE
    (isIsoAt_prodLine_roundSphere q) (e := id) (strictMono_id.strictMonoOn _)
    (μ := fun q => Real.exp q.2) ?_
    (.of_forall fun q => ⟨by fun_prop, Real.exp_pos _, fun v _ w _ => ?_⟩)
  · have h2 := (Stratification.isOrientedIsoAt_cone_radial _ (isSphereOriented_ofLargest hS) ε
      q).of_comp_right (g := id) ((isOrientedIsoAt_prodLine_ofLargest hS q).comp h1)
    rwa [hq] at h2
  · rw [Finset.image_id]
    exact (congrArg largest (funext (hl q))).trans (largest_mul (Real.exp_pos _) _)
  · exact (congrArg₂ (· - ·) (hl q v) (hl q w)).trans (mul_sub _ _ _).symm

end Sphere

section Zero

/-- Linear coordinates with a sign. -/
theorem exists_chart_eq {n : ℕ} {ε : ℤˣ} {T : Euc n →L[ℝ] Euc n} (h : 0 < sign ε * T.det) :
    ∃ c ∈ (ofOrientation (Manifold.Orientation.euclidean n)).charts, c.source = univ ∧
      ∀ y, c y = (ε, ⟨WithLp.ofLp (T y), trivial⟩) := by
  have hT : T.det ≠ 0 := fun h0 => by simp [h0] at h
  let e := T.toContinuousLinearEquivOfDetNeZero hT
  refine ⟨e.toHomeomorph.toOpenPartialHomeomorph ≫ₕ (sheet n ε).symm,
    subset_generate _ _ fun y _ => ⟨e.toDiffeomorph.isLocalDiffeomorph y, ?_⟩,
    (OpenPartialHomeomorph.trans_source _ _).trans (by simp [sheet]), fun y => rfl⟩
  have h1 := Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos (f := e) (x := y)
  rw [show fderiv ℝ e y = T from T.fderiv] at h1
  change (Manifold.Orientation.euclidean n).PreservesAt (signedEuclidean n ε) e y
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [signedEuclidean, if_pos rfl, h1]
    simpa [sign] using h
  · rw [signedEuclidean, if_neg (by decide)]
    refine (Manifold.Orientation.preservesAt_or_neg _ _ ((e.toDiffeomorph.isLocalDiffeomorph
      y).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_left (mt h1.1 ?_)
    simp only [sign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      neg_pos] at h
    exact h.not_gt

variable {n : ℕ}

/-- The differences of the linear functions `⟪p v, y⟫`, multiplied by the sign `s`. -/
def signedDiff (s : ℤˣ) (p : Fin (n + 2) → Euc (n + 1)) : Euc (n + 1) →L[ℝ] Euc (n + 1) :=
  (Matrix.toEuclideanLin
    (sign s • Matrix.of fun i j => PL.simplexFrame p i j)).toContinuousLinearMap

variable {s : ℤˣ} {p : Fin (n + 2) → Euc (n + 1)} {ε : ℤˣ}

theorem signedDiff_apply (y : Euc (n + 1)) (i : Fin (n + 1)) :
    signedDiff s p y i = sign s * (⟪p i.succ, y⟫_ℝ - ⟪p 0, y⟫_ℝ) := by
  rw [← inner_sub_left]
  simp [signedDiff, PL.simplexFrame, Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.mul_sum,
    mul_comm, mul_left_comm]

theorem det_signedDiff : (signedDiff s p).det = sign (s ^ (n + 1)) *
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (PL.simplexFrame p) := by
  change LinearMap.det (Matrix.toEuclideanLin _) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_smul,
    Basis.det_apply, ← Matrix.det_transpose, Fintype.card_fin]
  simp only [sign, Units.val_pow_eq_pow_val, Int.cast_pow]
  rfl

/-- The signed differences of the linear functions as coordinates. -/
theorem exists_isAdapted_inner (hε : 0 < sign ε * (signedDiff s p).det) :
    ∃ c ∈ (ofOrientation (Manifold.Orientation.euclidean (n + 1))).charts, c.source = univ ∧
      IsAdapted s (fun y v => ⟪p v, y⟫_ℝ) 0 c ∧ ∀ y, (c y).1 = ε := by
  obtain ⟨c, hc, hcs, hcT⟩ := exists_chart_eq hε
  refine ⟨c, hc, hcs, ⟨Nat.zero_le _, Fin.ofNat (n + 2), fun _ => 1, fun i hi j hj hij => ?_,
    fun y _ => ⟨continuousAt_const, one_pos, fun v _ => ⟨v, by omega, by simp⟩, fun i _ => ?_⟩⟩,
    fun y => congrArg Prod.fst (hcT y)⟩
  · rw [mem_Iic, Nat.sub_zero] at hi hj
    rw [Fin.lt_def]
    simp [Nat.mod_eq_of_lt, Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hj, hij]
  · have h1 : Fin.ofNat (n + 2) (i + 1) = i.succ := Fin.ext (by simp [Nat.le_of_lt_succ i.2])
    rw [hcT, h1, show Fin.ofNat (n + 2) 0 = 0 from rfl, one_mul]
    exact signedDiff_apply y i

variable (hS : ∀ x, IsTransverseAt (roundSphere n) (fun x v => ⟪p v, (x : Euc (n + 1))⟫_ℝ) x)
  (hE : ∀ y, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean (n + 1)))
    (fun y v => ⟪p v, y⟫_ℝ) y)
  (hε : 0 < sign ε * (signedDiff s p).det)

include hε

theorem isOrientedIsoAt_cone_ofLargest_zero :
    ((Stratification.ofLargest s _ _ hS).cone ε).IsOrientedIsoAt (.ofLargest s _ _ hE) id 0 := by
  obtain ⟨c, hc, hcs, hca, hcε⟩ := exists_isAdapted_inner hε
  have hl : ∀ y : Euc (n + 1), (largest fun v => ⟪p v, y⟫_ℝ).card ≤ n + 1 + 1 := fun y => by
    simpa using Finset.card_le_univ (largest fun v => ⟪p v, y⟫_ℝ)
  have h0 : (largest fun v => ⟪p v, (0 : Euc (n + 1))⟫_ℝ) = Finset.univ := by
    ext v
    simp [mem_largest]
  have h1 : ∀ y : Euc (n + 1), n + 1 < (largest fun v => ⟪p v, y⟫_ℝ).card ↔ y = 0 := by
    refine fun y => ⟨fun h => c.injOn (hcs ▸ trivial) (hcs ▸ trivial) ?_, fun h => by
      rw [h, h0]
      simp⟩
    have h2 : ∀ y : Euc (n + 1), (largest fun v => ⟪p v, y⟫_ℝ) = Finset.univ →
        ((c y).2 : Fin (n + 1) → ℝ) = 0 := fun y hy => by
      obtain ⟨-, e, μ, -, h⟩ := hca
      have h3 : ∀ v w, ⟪p v, y⟫_ℝ ≤ ⟪p w, y⟫_ℝ := fun v w =>
        mem_largest.1 (hy ▸ Finset.mem_univ w) v
      exact funext fun i => ((h y (hcs ▸ trivial)).2.2.2 i i.2).trans
        (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (sub_eq_zero.2
          ((h3 _ _).antisymm (h3 _ _)))))
    have h4 := (Finset.card_eq_iff_eq_univ (largest fun v => ⟪p v, y⟫_ℝ)).1
      (((hl y).antisymm h).trans (Fintype.card_fin _).symm)
    exact Prod.ext ((hcε y).trans (hcε 0).symm) (Subtype.ext ((h2 y h4).trans (h2 0 h0).symm))
  refine ⟨(isIsoAt_eucAtlas (0 : Euc (n + 1))).of_comp_right (f' := id)
    (MaximalAtlas.isIsoAt_id _ _), .of_forall fun y j => ?_, fun j hj => ?_⟩
  · cases j with
    | zero => exact h1 y
    | succ j =>
      change n + 1 < (largest fun v => ⟪p v, y⟫_ℝ).card + (j + 1) ↔
        ∀ hy, n < (largest fun v => ⟪p v, ‖y‖⁻¹ • y⟫_ℝ).card + j
      by_cases hy : y = 0
      · have := (h1 y).2 hy
        exact iff_of_true (by omega) fun h => absurd hy h
      · simp only [inner_smul_right]
        rw [largest_mul (inv_pos.2 (norm_pos_iff.2 hy))]
        exact ⟨fun h _ => by omega, fun h => by have := h hy; omega⟩
  · obtain rfl : j = 0 := Nat.eq_zero_of_not_pos fun h => hj.2 0 h rfl
    have hT : (0 : Euc (n + 1)) ∈ stratumOf (largestSkeleton (n + 1) fun y v => ⟪p v, y⟫_ℝ) 0 :=
      ⟨(h1 0).2 rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have : Subsingleton (((Stratification.ofLargest s _ _ hS).cone ε).stratum 0) :=
      ⟨fun x y => Subtype.ext (x.2.1.trans y.2.1.symm)⟩
    obtain ⟨e, he, hxe⟩ :=
      (((Stratification.ofLargest s _ _ hS).cone ε).strataAtlas 0).exists_mem_source ⟨0, hj⟩
    have hd : MaximalAtlas.sliceChart hca.1 (hca.isSliceChart hl) ⟨0, hT⟩ ∈
        (MaximalAtlas.slice (isSlice s hE 0)).charts :=
      subset_generate _ _ ⟨c, ⟨hc, hca⟩, fun _ hy => hy, fun _ _ => rfl⟩
    exact ⟨fun _ => ⟨0, hT⟩, .of_forall fun y => y.2.1.symm, e, he, _, hd, hxe,
      fun _ _ => show (0 : Euc (n + 1)) ∈ c.source from hcs ▸ trivial,
      fun y hy => Prod.ext ((hcε 0).trans (MarkedCircle.sign_of_mem_signAtlas ε he hy).symm)
        (Subsingleton.elim _ _)⟩

/-- The strata of the largest linear functions are the cone over those on the sphere. -/
theorem isOrientedIsoAt_cone_ofLargest (y : Euc (n + 1)) :
    ((Stratification.ofLargest s _ _ hS).cone ε).IsOrientedIsoAt (.ofLargest s _ _ hE) id y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact isOrientedIsoAt_cone_ofLargest_zero hS hE hε
  · exact isOrientedIsoAt_cone_ofLargest_of_ne hS hE ε hy

end Zero

end OrientedStratified

end
