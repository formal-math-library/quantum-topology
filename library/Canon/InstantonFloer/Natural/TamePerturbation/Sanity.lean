/-
Tests for tame holonomy perturbations.
-/
import Canon.InstantonFloer.Natural.TamePerturbation
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.ConeMetric
import Canon.Lemmas.InstantonFloer.HopfFn
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.SobolevSections.OrbifoldSmooth
import Canon.Lemmas.InstantonFloer.TameSpace
import Canon.Lemmas.InstantonFloer.TubeCylinder
import Canon.Lemmas.FurtherNotions.SingularFamilies.CircleTubes
import Canon.Lemmas.FurtherProofs.SingularForms.ExistsData
import Canon.Lemmas.FurtherProofs.SingularForms.Meridian.Chart
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.BanachSpace
import Canon.Lemmas.InstantonFloer.HopfTube
import Canon.Lemmas.InstantonFloer.HopfModel.Exists

/-!
# Tests for `SingularInstanton.IsTame`

* The Hopf link of two great circles with its arc, the cone metric and the flat model connection
  have tame perturbations: the average of the real part of the holonomy around small circles that
  link the arc, or one of the great circles.  The value at the model connection is `-1` for the arc
  and `0` for the link, and on the singular connections all numbers between `-1` and `1` are values.
* For every link with an arc there is a tame perturbation for which all critical points are
  non-degenerate and irreducible and all trajectories are regular.
* For the complement of a link with an arc every sequence of cylinder functions whose curves agree
  near the base disc has weights with which it gives a Banach space of tame perturbations.
  So each of these functions is tame, and so are the constants.
* For the Hopf link with an arc a tame perturbation takes all values between `-1` and `1`.
* There are enough tame perturbations: for every metric and every model connection some of them has
  only non-degenerate and irreducible critical points and only regular trajectories.
* A Banach space of tame perturbations is one of the Banach spaces of perturbations that singular
  instanton homology uses.  So tame perturbations are smooth and have smooth gradients.
* Tame perturbations are bounded, invariant under gauge transformations, and depend on the
  connection on the complement only.  So the value of a connection at a point is not tame.
* Weights that grow like a power of the index are too small for every sequence of functions.  No
  number is a size for all densities, for all model connections, for all flat metrics, or for all
  speeds of the curves, fast or slow.  Curves that leave the base disc with different velocities
  have no size.
-/

namespace SingularInstanton

open scoped Quaternion ContDiff
open Filter Metric FurtherProofs.Orbifold OrbifoldSpace

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {U V : Set ℍ[ℝ]}
  {G : Gram} {A₀ : Form} {f : Form → ℝ} {F : ℕ → Form → ℝ} {C : ℕ → ℝ}

/-! ### Sizes and weights -/

/-- If a function is smooth at the points of a compact set and every point of a set has the same
derivatives as some point of the compact set, then large numbers bound the derivatives on the
set. -/
theorem eventually_hasDerivBound {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {K S : Set E} {f : E → E'} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hS : ∀ k, ∀ x ∈ S, ∃ y ∈ K, iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f y) (m : ℕ) :
    ∀ᶠ s in atTop, HasDerivBound S m s f :=
  hK.eventually_hasDerivBound hf hS m

/-- The data of a cylinder function whose curves agree near the base disc have sizes of every
order. -/
theorem eventually_isCylinderSize (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hG : ∀ a b, SmoothOn (fun x => G x a b) V) (hG0 : ∀ x ∈ V, 0 < (G x).det)
    (hA : ∀ a, SmoothOn (A₀ a) V) {l : ℕ} {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    {h : (Fin l → ℍ[ℝ]) → ℝ} {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : IsCylinder V q h μ) {r : ℝ}
    (hr : 0 < r) (hqr : ∀ j j' τ y, |τ| ≤ r → ‖y‖ ≤ 1 → q j τ y = q j' τ y) (m : ℕ) :
    ∀ᶠ s in atTop, IsCylinderSize G A₀ q h μ m s :=
  hq.eventually_isCylinderSize hU hV hG hG0 hA hr hqr m

/-- If the data of cylinder functions have sizes of every order, then the functions have weights
with which they give a Banach space of tame perturbations. -/
theorem exists_isTameSpace_of_eventually {l : ℕ → ℕ}
    {q : ∀ i, Fin (l i) → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {h : ∀ i, (Fin (l i) → ℍ[ℝ]) → ℝ}
    {μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : ∀ i, IsCylinder V (q i) (h i) (μ i) ∧ F i = cylinderFunctional (q i) (h i) (μ i))
    (hs : ∀ i m, ∀ᶠ s in atTop, IsCylinderSize G A₀ (q i) (h i) (μ i) m s) :
    ∃ C, IsTameSpace V G A₀ F C :=
  let ⟨C, hC⟩ := exists_forall_isTameSpace_of_eventually hq hs
  ⟨C, hC C fun _ => le_rfl⟩

/-- Every sequence of cylinder functions has weights. -/
theorem exists_isTameSpace (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hF : ∀ i, ∃ (l : ℕ) (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
      (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCylinder Γ.complement q h μ ∧
      (∃ r > 0, ∀ j j' τ y, |τ| ≤ r → ‖y‖ ≤ 1 → q j τ y = q j' τ y) ∧
      F i = cylinderFunctional q h μ) :
    ∃ C, IsTameSpace Γ.complement G A₀ F C :=
  let ⟨C, hC⟩ := exists_forall_isTameSpace hG hA hF
  ⟨C, hC C fun _ => le_rfl⟩

/-- The norm of the sequences is positive. -/
theorem IsTameSpace.norm_pos (hF : IsTameSpace V G A₀ F C) {π : ℕ → ℝ}
    (hπ : π ∈ perturbationSequences C) (h0 : π ≠ 0) : 0 < ∑' i, C i * |π i| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  exact hπ.tsum_pos (fun j => mul_nonneg (hF.1 j).le (abs_nonneg _)) i
    (mul_pos (hF.1 i) (abs_pos.2 hi))

/-- The functions of a Banach space of tame perturbations are tame. -/
theorem IsTameSpace.isTame (hF : IsTameSpace Γ.complement G A₀ F C) (hG : IsOrbifoldMetric Γ G)
    (hA : IsSingularModel Γ A₀) (i : ℕ) : IsTame Γ.complement G A₀ (F i) := by
  refine ⟨⟨n, Γ, rfl, hG, hA⟩, F, C, hF, Pi.single i 1,
    summable_of_ne_finset_zero (s := {i}) fun k hk => ?_, fun B _ => ?_⟩
  · simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hk)]
  · rw [tsum_eq_single i fun k hk => by rw [Pi.single_eq_of_ne hk, zero_mul], Pi.single_eq_same,
      one_mul]

/-- A cylinder function whose curves agree near the base disc is tame. -/
theorem isTame_cylinderFunctional (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀) {l : ℕ}
    {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {h : (Fin l → ℍ[ℝ]) → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : IsCylinder Γ.complement q h μ) {r : ℝ} (hr : 0 < r)
    (hqr : ∀ j j' τ y, |τ| ≤ r → ‖y‖ ≤ 1 → q j τ y = q j' τ y) :
    IsTame Γ.complement G A₀ (cylinderFunctional q h μ) := by
  obtain ⟨C, hC⟩ := exists_isTameSpace (F := fun _ => cylinderFunctional q h μ) hG hA fun _ =>
    ⟨l, q, h, μ, hq, ⟨r, hr, hqr⟩, rfl⟩
  exact hC.isTame hG hA 0

/-- Infinite sums are tame: for every sequence of cylinder functions whose curves agree near the base
disc there are positive coefficients with which the sum of the whole sequence is tame. -/
theorem exists_isTame_tsum (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hF : ∀ i, ∃ (l : ℕ) (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
      (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCylinder Γ.complement q h μ ∧
      (∃ r > 0, ∀ j j' τ y, |τ| ≤ r → ‖y‖ ≤ 1 → q j τ y = q j' τ y) ∧
      F i = cylinderFunctional q h μ) :
    ∃ π : ℕ → ℝ, (∀ i, 0 < π i) ∧ IsTame Γ.complement G A₀ fun B => ∑' i, π i * F i B := by
  obtain ⟨C, hC⟩ := exists_isTameSpace hG hA hF
  refine ⟨fun i => (1 / 2) ^ i / C i, fun i => div_pos (by positivity) (hC.1 i),
    ⟨n, Γ, rfl, hG, hA⟩, F, C, hC, _, ?_, fun _ _ => rfl⟩
  refine summable_geometric_two.congr fun i => ?_
  rw [abs_of_pos (div_pos (by positivity) (hC.1 i)), mul_div_cancel₀ _ (hC.1 i).ne']

/-- Constants have weights: they are cylinder functions of an empty family of curves. -/
theorem exists_isTameSpace_const (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (c : ℝ) :
    ∃ C, IsTameSpace V G A₀ (fun _ _ => c) C := by
  obtain ⟨μ, hμ⟩ := exists_discDensity
  have hq (W : Set ℍ[ℝ]) : IsCylinder W (l := 0) Fin.elim0 (fun _ => c) μ :=
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, contDiff_const,
      fun _ _ _ => rfl, hμ⟩
  exact exists_isTameSpace_of_eventually (V := V) (G := G) (A₀ := A₀)
    (F := fun _ _ => c) (fun _ => ⟨hq V, by
      funext B
      rw [cylinderFunctional, MeasureTheory.integral_const_mul, hμ.2.2.2, mul_one]⟩)
    fun _ m => eventually_isCylinderSize isOpen_empty (Set.empty_inter _).symm
      (fun a b x hx => hx.elim) (fun x hx => hx.elim) (fun a x hx => hx.elim) (hq ∅) one_pos
      (fun j => j.elim0) m

/-- Constants are tame. -/
theorem isTame_const (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀) (c : ℝ) :
    IsTame Γ.complement G A₀ fun _ => c :=
  let ⟨_, hC⟩ := exists_isTameSpace_const Γ.complement G A₀ c
  hC.isTame hG hA 0

/-- **A tame perturbation that is not constant**, for the Hopf link of two great circles with an
arc: the average of the real part of the holonomy around the circles of a tube.  On the singular
connections it takes all values between `-1` and `1`. -/
theorem exists_isTame_greatHopf : ∃ G A₀ f, IsTame greatHopf.complement G A₀ f ∧ ∀ c : ℝ,
    ∃ B ∈ configurationSpace greatHopf.complement G A₀, f B = Real.cos (c * (2 * Real.pi)) := by
  have hG := GaugeAnalysis.isOrbifoldMetric_coneMetric isDefiningFunction_hopfFn
  obtain ⟨q, μ, hq, -, h1⟩ := exists_isCylinder_arc hG isSingularModel_hopfModel
  refine ⟨_, _, _, isTame_cylinderFunctional hG isSingularModel_hopfModel hq one_pos
    fun j j' _ _ _ _ => by rw [Subsingleton.elim j j'], fun c => ?_⟩
  obtain ⟨B, hB, h⟩ := h1 c
  exact ⟨B, hB, h⟩

/-- **The choice of the cylinder functions is suitable**: for every link with an arc, every metric
and every model connection there is a tame perturbation for which all critical points are
non-degenerate and irreducible and all trajectories are regular. -/
theorem exists_isTame_isAdmissible (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀) :
    ∃ f, IsTame Γ.complement G A₀ f ∧ IsAdmissible Γ G A₀ f A₀ :=
  hG.exists_isTame hA

/-- A function with weights that is not constant: over the whole sphere with the round metric, the
average of the real part of the holonomy around the circles of a tube.  At the connection `c θ` its
value is `cos 2πc`. -/
theorem exists_isTameSpace_tube : ∃ F C, IsTameSpace (sphere 0 1) (fun _ => 1) 0 F C ∧
    ∀ (i : ℕ) (c : ℝ), F i (fun b _ => c • imUnit b) = Real.cos (c * (2 * Real.pi)) := by
  obtain ⟨μ, hμ⟩ := exists_isCylinder_tube
  obtain ⟨C, hC⟩ := exists_isTameSpace_of_eventually
    (F := fun _ => cylinderFunctional tubeCurve (fun w => (w 0).re) μ) (fun _ => ⟨hμ, rfl⟩)
    fun _ m => eventually_isCylinderSize (G := fun _ => 1) (A₀ := 0) isOpen_univ
      (Set.univ_inter _).symm (fun _ _ => contDiffOn_const) (by simp) (fun _ => contDiffOn_const) hμ
      one_pos (fun j j' _ _ _ _ => by rw [Subsingleton.elim j j']) m
  exact ⟨_, C, hC, fun _ => cylinderFunctional_tube hμ.2.2.2.2.2.2.2.2.2⟩

/-- What fails: weights that grow like a power of the index. -/
theorem not_isTameSpace_pow (k : ℕ) : ¬ IsTameSpace V G A₀ F fun i => ((i : ℝ) + 1) ^ k := by
  rintro ⟨-, l, q, h, μ, -, hs⟩
  obtain ⟨s, hs, hK⟩ := hs 0
  obtain ⟨K, hK⟩ := hK (k + 1)
  obtain ⟨i, hi⟩ := exists_nat_gt (K * 2 ^ k)
  have h1 : (0 : ℝ) < i + 1 := Nat.cast_add_one_pos i
  have h2 := hK (i + 1)
  simp only [Nat.cast_add_one] at h2
  have h3 : ((i : ℝ) + 1) ^ (k + 1) ≤ K * (i + 1 + 1) ^ k := (pow_le_pow_left₀ h1.le
    (le_add_of_nonneg_right ((Nat.cast_nonneg _).trans (hs _).1)) _).trans h2
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((pow_nonneg h1.le _).trans h3) (by positivity)
  have h4 : ((i : ℝ) + 1) * (i + 1) ^ k ≤ K * 2 ^ k * (i + 1) ^ k := by
    rw [← pow_succ', mul_assoc, ← mul_pow]
    exact h3.trans (by gcongr; linarith)
  linarith [le_of_mul_le_mul_right h4 (pow_pos h1 k)]

/-- What fails: no number is a size for all densities, even for those with values between `0` and
`1`, as it also has to bound how near to the unit circle the density reaches. -/
theorem exists_not_isCylinderSize {l : ℕ} (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
    (h : (Fin l → ℍ[ℝ]) → ℝ) (s : ℝ) : ∃ μ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ μ ∧ (∀ y, μ y ∈ Set.Icc (0 : ℝ) 1) ∧ (∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0) ∧
        ∫ y, μ y = 1 ∧ ¬ IsCylinderSize G A₀ q h μ 0 s := by
  have ht : 0 < max s 1 := lt_max_of_lt_right one_pos
  have ht1 : (max s 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
  have ht0 := inv_pos.2 ht
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨3 / 4, 1 - (max s 1)⁻¹ / 5, by norm_num, by linarith⟩
  have hφ (y : EuclideanSpace ℝ (Fin 2)) :
      φ.normed MeasureTheory.volume y ≠ 0 ↔ ‖y‖ < 1 - (max s 1)⁻¹ / 5 := by
    rw [← Function.mem_support, φ.support_normed_eq, mem_ball_zero_iff]
  refine ⟨_, φ.contDiff_normed, fun y => ⟨φ.nonneg_normed y,
    (φ.normed_le_div_measure_closedBall_rIn MeasureTheory.volume y).trans ?_⟩,
    ⟨_, by linarith, fun y hy => not_not.1 fun h0 => ((hφ y).1 h0).not_ge hy⟩,
    φ.integral_normed, fun H => ?_⟩
  · rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal φ.rIn_pos.le, ENNReal.toReal_ofReal Real.pi_nonneg]
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [show φ.rIn = 3 / 4 from rfl]
    linarith [Real.two_le_pi]
  · have h0 := H.2.2.1 0 le_rfl 0 trivial
    rw [norm_iteratedFDeriv_zero] at h0
    have hs : 0 < s := (norm_pos_iff.2 ((hφ 0).2 (by rw [norm_zero]; linarith))).trans_le h0
    have hy : ‖(1 - (max s 1)⁻¹) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ =
        1 - (max s 1)⁻¹ := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by linarith)]
    refine (hφ _).2 (hy.trans_lt (by linarith)) (H.2.2.2.1 _ (hy.symm.le.trans' ?_))
    gcongr
    exact le_max_left _ _

/-- What fails: curves that leave the base disc with different velocities have no size, although they
may agree on the disc. -/
theorem not_isCylinderSize_of_deriv_ne {l : ℕ} {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    {h : (Fin l → ℍ[ℝ]) → ℝ} {μ : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ} {s : ℝ} {j j' : Fin l}
    (hq : deriv (fun τ => q j τ 0) 0 ≠ deriv (fun τ => q j' τ 0) 0) :
    ¬ IsCylinderSize G A₀ q h μ m s := by
  intro hs
  have h1 : (1 : ℝ) ≤ s := le_trans (by exact_mod_cast j.pos) hs.1
  have h0 : 0 < s⁻¹ := inv_pos.2 (one_pos.trans_le h1)
  refine hq (Filter.EventuallyEq.deriv_eq ?_)
  filter_upwards [Icc_mem_nhds (neg_lt_zero.2 h0) h0] with τ hτ
  exact hs.2.2.2.2.1 j j' τ 0 (abs_le.2 hτ) (by simp)

/-- What fails: no number is a size for all model connections, even constant ones. -/
theorem exists_const_not_isCylinderSize {l : ℕ} (j : Fin l)
    (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) (h : (Fin l → ℍ[ℝ]) → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ) (s : ℝ) :
    ∃ c : ℝ, ¬ IsCylinderSize G (fun _ _ => (c : ℍ[ℝ])) q h μ m s := by
  refine ⟨|s| + 1, fun hs => ?_⟩
  have h1 := hs.2.2.2.2.2.1 j 0 zero_le (0, 0) (by simp)
  rw [norm_iteratedFDeriv_zero, Prod.norm_mk, Prod.norm_mk] at h1
  have h2 := (norm_le_pi_norm (fun _ => ((|s| + 1 : ℝ) : ℍ[ℝ])) 0).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans h1))
  rw [Quaternion.norm_coe, Real.norm_of_nonneg (by positivity)] at h2
  linarith [le_abs_self s]

/-- What fails: no number is a size for all metrics, even for flat ones that are no larger than the
standard one. -/
theorem exists_smul_one_not_isCylinderSize {l : ℕ} (j : Fin l)
    (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) (h : (Fin l → ℍ[ℝ]) → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ) (s : ℝ) :
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ¬ IsCylinderSize (fun _ => c • 1) A₀ q h μ m s := by
  have h0 : 0 < |s| + 1 := by positivity
  have h1 : (|s| + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg s])
  refine ⟨(|s| + 1)⁻¹, ⟨inv_pos.2 h0, h1⟩, fun hs => ?_⟩
  have h2 := hs.2.2.2.2.2.2.2 j 0 0 (by simp)
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h2
  have h3 : s * (|s| + 1)⁻¹ ^ 3 ≤ |s| * (|s| + 1)⁻¹ :=
    mul_le_mul (le_abs_self s) (pow_le_of_le_one (inv_pos.2 h0).le h1 three_ne_zero)
      (by positivity) (abs_nonneg s)
  have h4 : |s| * (|s| + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one h0]
    linarith
  linarith

/-- The velocity of a curve that is run at another speed. -/
theorem fderiv_comp_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → EuclideanSpace ℝ (Fin 2) → E} (c : ℝ)
    (hq : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2) (0, 0)) :
    fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q (c * p.1) p.2) (0, 0) (1, 0) =
      c • fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2) (0, 0) (1, 0) := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (c * p.1, p.2))
      ((c • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) (0, 0) :=
    (hasFDerivAt_fst.const_mul c).prodMk hasFDerivAt_snd
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2)
      (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2) (0, 0))
      (c * (0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
    rw [mul_zero]
    exact hq.hasFDerivAt
  have h3 := HasFDerivAt.comp ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) h2 h1
  have h4 := h3.fderiv
  change fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q (c * p.1) p.2) (0, 0) = _ at h4
  rw [h4, ← map_smul (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2) (0, 0))]
  simp

/-- What fails: no number is a size for all slow curves: the sizes say how well the solid tori are
immersed. -/
theorem exists_slow_not_isCylinderSize {l : ℕ} (j : Fin l)
    {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    (hq : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2)
    (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ) (s : ℝ) :
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ¬ IsCylinderSize G A₀ (fun j τ y => q j (c * τ) y) h μ m s := by
  let v := fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) (0, 0) (1, 0)
  have h0 : 0 < |s| * ‖v‖ + 1 := by positivity
  have h1 : (|s| * ‖v‖ + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  refine ⟨(|s| * ‖v‖ + 1)⁻¹, ⟨inv_pos.2 h0, h1⟩, fun hs => ?_⟩
  have h2 := hs.2.2.2.2.2.2.1 j (0, 0) (1, 0) (by simp)
  rw [fderiv_comp_speed _ (hq _), norm_smul, Real.norm_of_nonneg (inv_pos.2 h0).le] at h2
  have h3 : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))‖ = 1 := by simp [Prod.norm_mk]
  rw [h3] at h2
  have h4 : s * ((|s| * ‖v‖ + 1)⁻¹ * ‖v‖) ≤ |s| * ((|s| * ‖v‖ + 1)⁻¹ * ‖v‖) := by
    gcongr
    exact le_abs_self s
  have h5 : |s| * ((|s| * ‖v‖ + 1)⁻¹ * ‖v‖) < 1 := by
    rw [show |s| * ((|s| * ‖v‖ + 1)⁻¹ * ‖v‖) = |s| * ‖v‖ / (|s| * ‖v‖ + 1) by ring,
      div_lt_one h0]
    linarith
  exact absurd (h2.trans h4) (not_le.2 h5)

/-- What fails: no number is a size of order one for all fast curves, though they have the same
values. -/
theorem exists_fast_not_isCylinderSize {l : ℕ} (j : Fin l)
    {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    (hq : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2)
    (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ) :
    ∃ c : ℕ, 0 < c ∧ ¬ IsCylinderSize 1 0 (fun j τ y => q j (c * τ) y) h μ 1 s := by
  by_contra! H
  let v := fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) (0, 0) (1, 0)
  have h3 : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))‖ = 1 := by simp [Prod.norm_mk]
  have h1 := (H 1 one_pos).2.2.2.2.2.2.1 j (0, 0) (1, 0) (by simp)
  rw [fderiv_comp_speed _ (hq _), h3, Nat.cast_one, one_smul] at h1
  have hv : v ≠ 0 := fun h0 => by
    rw [show fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) (0, 0) (1, 0) = 0 from h0,
      norm_zero, mul_zero] at h1
    linarith
  obtain ⟨c, hc⟩ := exists_nat_gt (s / ‖v‖)
  rw [div_lt_iff₀ (norm_pos_iff.2 hv)] at hc
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at hc
    linarith [(H 1 one_pos).1, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have h2 := (H c hc0).2.2.2.2.2.1 j 1 le_rfl (0, 0) (by simp)
  rw [norm_iteratedFDeriv_one] at h2
  have hd : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j ((c : ℝ) * p.1) p.2) (0, 0) :=
    (hq _).comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ((c : ℝ) * p.1, p.2)) _ (by fun_prop)
  have h4 := (hd.hasFDerivAt.prodMk (hasFDerivAt_const
    ((fun a => (0 : Form) a 0, fun a b => (1 : Gram) 0 a b) :
      (Fin 3 → ℍ[ℝ]) × (Fin 3 → Fin 3 → ℝ)) ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))).fderiv
  have h5 := h4 ▸ h2
  have h6 := (ContinuousLinearMap.le_opNorm _ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).trans
    (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
  rw [h3, mul_one] at h6
  have h7 := (le_max_left _ _).trans h6
  rw [show ((fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j ((c : ℝ) * p.1) p.2) (0, 0)).prod
    0 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).1 = (c : ℝ) • v from fderiv_comp_speed _ (hq _),
    norm_smul, Real.norm_natCast] at h7
  exact absurd h7 (not_le.2 hc)

/-! ### Examples -/

/-- An example, for the Hopf link of two great circles with its arc, the cone metric and the flat
model connection: the average of the real part of the holonomy around circles that link the arc is
tame.  Its value at the model connection is `-1`, and every number between `-1` and `1` is its value
at a singular connection. -/
theorem exists_isTame_arc : ∃ f,
    IsTame greatHopf.complement (coneMetric hopfFn) hopfModel f ∧ f hopfModel = -1 ∧
      ∀ c ∈ Set.Icc (-1 : ℝ) 1, ∃ B ∈ configurationSpace greatHopf.complement (coneMetric hopfFn)
        hopfModel, f B = c := by
  have hG := GaugeAnalysis.isOrbifoldMetric_coneMetric isDefiningFunction_hopfFn
  obtain ⟨q, μ, hq, h0, h1⟩ := exists_isCylinder_arc hG isSingularModel_hopfModel
  refine ⟨_, isTame_cylinderFunctional hG isSingularModel_hopfModel hq one_pos
    fun j j' _ _ _ _ => by rw [Subsingleton.elim j j'], h0, fun c hc => ?_⟩
  obtain ⟨B, hB, h⟩ := h1 (Real.arccos c / (2 * Real.pi))
  refine ⟨B, hB, ?_⟩
  rw [h, div_mul_cancel₀ _ (by positivity), Real.cos_arccos hc.1 hc.2]

/-- The same for circles that link a great circle of the Hopf link: here the value at the model
connection is `0`. -/
theorem exists_isTame_link : ∃ f,
    IsTame greatHopf.complement (coneMetric hopfFn) hopfModel f ∧ f hopfModel = 0 ∧
      ∀ c ∈ Set.Icc (-1 : ℝ) 1, ∃ B ∈ configurationSpace greatHopf.complement (coneMetric hopfFn)
        hopfModel, f B = c := by
  have hG := GaugeAnalysis.isOrbifoldMetric_coneMetric isDefiningFunction_hopfFn
  obtain ⟨q, μ, hq, h0, h1⟩ := exists_isCylinder_link hG isSingularModel_hopfModel
  refine ⟨_, isTame_cylinderFunctional hG isSingularModel_hopfModel hq one_pos
    fun j j' _ _ _ _ => by rw [Subsingleton.elim j j'], h0, fun c hc => ?_⟩
  obtain ⟨B, hB, h⟩ := h1 (Real.arccos c / (2 * Real.pi))
  refine ⟨B, hB, ?_⟩
  rw [h, div_mul_cancel₀ _ (by positivity), Real.cos_arccos hc.1 hc.2]

/-- What fails: the round metric, which has cone angle `2π` along every link, has no tame
perturbations. -/
theorem not_isTame_one : ¬ IsTame V 1 A₀ f := fun ⟨⟨_, _, _, h, _⟩, _⟩ =>
  not_isOrbifoldMetric_one h

/-- What fails: the trivial connection, whose holonomy around a link is `1`, has no tame
perturbations. -/
theorem not_isTame_zero : ¬ IsTame V G 0 f := by
  rintro ⟨⟨n, Γ, -, ⟨ζ, hζ, -⟩, hA⟩, -⟩
  obtain ⟨η, U, S, t, ε, -, -, h⟩ := FurtherProofs.InstantonKnot.exists_isMeridianChart hζ
  obtain ⟨r, hr⟩ := (h 0 hA).exists
  simp [holonomyAround_zero_form] at hr

/-! ### Properties -/

/-- The size bounds the cylinder function on the connections with imaginary values. -/
theorem IsCylinderSize.abs_le {l : ℕ} {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    {h : (Fin l → ℍ[ℝ]) → ℝ} {μ : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ} {s : ℝ}
    (hs : IsCylinderSize G A₀ q h μ m s) (hq : IsCylinder V q h μ) {B : Form}
    (hB : ∀ a x, (B a x).re = 0) : |cylinderFunctional q h μ B| ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, hμ0, -, hμ1⟩ := hq
  have hint : MeasureTheory.Integrable fun y => s * μ y :=
    (MeasureTheory.Integrable.of_integral_ne_zero (hμ1.trans_ne one_ne_zero)).const_mul s
  have h1 := MeasureTheory.norm_integral_le_of_norm_le hint (f := fun y =>
    h (fun j => holonomyAround B fun τ => q j τ y) * μ y) (Eventually.of_forall fun y => ?_)
  · rwa [MeasureTheory.integral_const_mul, hμ1, mul_one] at h1
  · have h1 (j) : ‖holonomyAround B fun τ => q j τ y‖ = 1 :=
      norm_holonomyAround_of_re_eq_zero fun τ _ => by simp [alongCurve, hB]
    have h2 := hs.2.1 0 zero_le _ (mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (h1 j).le))
    rw [norm_iteratedFDeriv_zero] at h2
    rw [norm_mul, Real.norm_of_nonneg (hμ0 y)]
    exact mul_le_mul_of_nonneg_right h2 (hμ0 y)

/-- The weights bound the functions of a Banach space of tame perturbations. -/
theorem IsTameSpace.exists_abs_le (hF : IsTameSpace V G A₀ F C) :
    ∃ K, ∀ i, ∀ B : Form, (∀ a x, (B a x).re = 0) → |F i B| ≤ K * C i := by
  obtain ⟨-, l, q, h, μ, hq, hs⟩ := hF
  obtain ⟨s, hs, hK⟩ := hs 0
  obtain ⟨K, hK⟩ := hK 1
  refine ⟨K, fun i B hB => ?_⟩
  rw [(hq i).2]
  have h1 := hK i
  rw [pow_one] at h1
  linarith [(hs i).abs_le (hq i).1 hB, Nat.cast_nonneg (α := ℝ) i]

/-- The series of a tame perturbation converges. -/
theorem IsTameSpace.summable (hF : IsTameSpace V G A₀ F C) {π : ℕ → ℝ}
    (hπ : π ∈ perturbationSequences C) {B : Form} (hB : ∀ a x, (B a x).re = 0) :
    Summable fun i => π i * F i B := by
  obtain ⟨K, hK⟩ := hF.exists_abs_le
  refine (hπ.mul_left K).of_norm_bounded fun i => ?_
  rw [norm_mul, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK i B hB) (abs_nonneg _)

/-- **The Banach spaces of singular instanton homology.**  The weights bound the functions and their
gradients with all derivatives, with constants that do not depend on the function. -/
theorem isPerturbationSpace_of_isTameSpace (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hF : IsTameSpace Γ.complement G A₀ F C) : IsPerturbationSpace Γ.complement G A₀ F C :=
  hF.isPerturbationSpace hG hA

/-- A tame perturbation is a holonomy perturbation on the configuration space. -/
theorem IsTame.isHolonomyPerturbation (hf : IsTame V G A₀ f) :
    ∃ f', IsHolonomyPerturbation V G A₀ f' ∧ ∀ B ∈ configurationSpace V G A₀, f B = f' B :=
  hf.exists_isHolonomyPerturbation

/-- **Tame perturbations are smooth** along lines, and their gradients are differentiable, as the
Hessians at the critical points need it. -/
theorem IsTame.smooth (hf : IsTame V G A₀ f) : HasDifferentiableGradient V G A₀ f ∧
    ∀ B ∈ configurationSpace V G A₀, ∀ b : Form, IsOrbifoldSmooth V G A₀ (0, b) →
      ContDiff ℝ ∞ fun s : ℝ => f (B + s • b) :=
  ⟨hf.hasDifferentiableGradient, fun _ hB _ hb => hf.contDiff_line hB hb⟩

/-- A form in the configuration space has the values of a form with imaginary values. -/
theorem exists_re_eq_zero (hA : IsSingularModel Γ A₀) {B : Form}
    (hB : B ∈ configurationSpace Γ.complement G A₀) : ∃ B' : Form, (∀ a x, (B' a x).re = 0) ∧
      ∀ a, ∀ x ∈ Γ.complement, B a x = B' a x := by
  classical
  refine ⟨fun a x => if x ∈ Γ.complement then B a x else 0, fun a x => ?_, fun a x hx =>
    (if_pos hx).symm⟩
  dsimp only
  split_ifs with hx
  · have h1 := (hB.2.2.1 x hx).2 a
    have h2 := hA.2.1 a x hx
    simp only [Pi.sub_apply, Quaternion.re_sub] at h1
    linarith
  · rfl

/-- Tame perturbations are bounded on the space of singular connections. -/
theorem IsTame.exists_abs_le (hf : IsTame V G A₀ f) :
    ∃ K, ∀ B ∈ configurationSpace V G A₀, |f B| ≤ K := by
  obtain ⟨⟨n, Γ, rfl, -, hA⟩, F, C, hF, π, hπ, hfF⟩ := hf
  obtain ⟨K, hK⟩ := hF.exists_abs_le
  refine ⟨∑' i, K * (C i * |π i|), fun B hB => ?_⟩
  obtain ⟨B', h0, hB'⟩ := exists_re_eq_zero hA hB
  rw [hfF B hB]
  refine tsum_of_norm_bounded (f := fun i => π i * F i B) (hπ.mul_left K).hasSum fun i => ?_
  obtain ⟨-, l, q, h, μ, hq, -⟩ := hF
  have h1 : F i B = F i B' := by rw [(hq i).2, cylinderFunctional_congr (hq i).1 hB']
  rw [norm_mul, mul_comm, ← mul_assoc, h1]
  exact mul_le_mul_of_nonneg_right (hK i B' h0) (abs_nonneg _)

/-- Only the values at singular connections matter. -/
theorem IsTame.of_eqOn (hf : IsTame V G A₀ f) {g : Form → ℝ}
    (h : Set.EqOn g f (configurationSpace V G A₀)) : IsTame V G A₀ g := by
  obtain ⟨hV, F, C, hF, π, hπ, hfF⟩ := hf
  exact ⟨hV, F, C, hF, π, hπ, fun B hB => (h hB).trans (hfF B hB)⟩

/-- Tame perturbations depend on the connection over the complement of the link and the arc only. -/
theorem IsTame.congr (hf : IsTame V G A₀ f) {B B' : Form} (hB : B ∈ configurationSpace V G A₀)
    (hB' : B' ∈ configurationSpace V G A₀) (h : ∀ a, ∀ x ∈ V, B a x = B' a x) : f B = f B' := by
  obtain ⟨-, F, C, ⟨-, l, q, _, μ, hq, -⟩, π, -, hfF⟩ := hf
  rw [hfF B hB, hfF B' hB']
  exact tsum_congr fun i => by rw [(hq i).2, cylinderFunctional_congr (hq i).1 h]

/-- Tame perturbations are invariant under gauge transformations. -/
theorem IsTame.gaugeTransform_eq (hf : IsTame V G A₀ f) {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V)
    {B : Form} (hB : B ∈ configurationSpace V G A₀)
    (hgB : gaugeTransform g B ∈ configurationSpace V G A₀) : f (gaugeTransform g B) = f B := by
  obtain ⟨⟨n, Γ, rfl, -, -⟩, F, C, ⟨-, l, q, h, μ, hq, -⟩, π, -, hfF⟩ := hf
  rw [hfF B hB, hfF _ hgB]
  exact tsum_congr fun i => by
    rw [(hq i).2, cylinderFunctional_gaugeTransform Γ.isClosed_singularSet.isOpen_compl
      Γ.complement_eq_inter (hq i).1 hg]

/-- Singular connections have any imaginary value at a point of the complement. -/
theorem exists_mem_configurationSpace (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) (c : ℝ) :
    ∃ B ∈ configurationSpace Γ.complement G A₀, (B 0 x).imI = (A₀ 0 x).imI + c := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  have hx' := hx
  rw [hV] at hx'
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx'.1)
  let φ : ContDiffBump ((0, x) : ℝ × ℍ[ℝ]) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  classical
  obtain ⟨w, hw, hwc⟩ : ∃ w : ℍ[ℝ], w.re = 0 ∧ w.imI = c := ⟨⟨0, c, 0, 0⟩, rfl, rfl⟩
  let ψ : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun t y => if ‖y‖ = 1 then φ (t, y) • w else 0
  have hψ : ψ ∈ testFunctions Γ.complement := by
    refine ⟨?_, fun t y => ?_, closedBall (0, x) r ∩ {p | ‖p.2‖ = 1}, ?_, fun p hp => ?_,
      fun t y hty => ?_⟩
    · refine ContDiffOn.congr (f := fun p => φ (radial p) • w) ?_ fun p hp => ?_
      · exact fun p hp => ((φ.contDiff.contDiffAt.comp p (contDiffAt_radial hp)).smul
          contDiffAt_const).contDiffWithinAt
      · exact if_pos (norm_inv_norm_smul hp)
    · dsimp only [ψ]
      split_ifs
      · simp [hw]
      · rfl
    · exact (isCompact_closedBall _ _).inter_right
        (isClosed_eq (continuous_snd.norm) continuous_const)
    · rw [hV]
      refine ⟨hrU ?_, mem_sphere_zero_iff_norm.2 hp.2⟩
      have h1 := hp.1
      rw [mem_closedBall, Prod.dist_eq, max_le_iff] at h1
      exact h1.2
    · dsimp only [ψ]
      split_ifs with h
      · rw [φ.zero_of_le_dist (not_lt.1 fun h1 => hty ⟨mem_closedBall.2 h1.le, h⟩), zero_smul]
      · rfl
  have h1 := isOrbifoldSmooth_of_mem_testPairs hU hV
    (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
    (fun y hy => (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hy).det_pos) hA.1
    (φ := fun t => (0, fun a => if a = 0 then ψ t else 0))
    ⟨zero_mem_testFunctions, fun a => by
      by_cases ha : a = 0
      · simpa only [if_pos ha] using hψ
      · simp only [if_neg ha]
        exact zero_mem_testFunctions⟩ 0
  refine ⟨A₀ + fun a => if a = 0 then ψ 0 else 0, ?_, ?_⟩
  · rw [configurationSpace, Set.mem_ofPred_eq, add_sub_cancel_left]
    exact h1
  · have h2 : φ (0, x) = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
    simp [ψ, mem_sphere_zero_iff_norm.1 hx'.2, h2, hwc]

/-- What fails: the value of a connection at a point is not bounded, so it is not tame. -/
theorem not_isTame_imI {x : ℍ[ℝ]} (hx : x ∈ V) : ¬ IsTame V G A₀ fun B => (B 0 x).imI := by
  intro h
  obtain ⟨⟨n, Γ, rfl, hG, hA⟩, -⟩ := id h
  obtain ⟨K, hK⟩ := h.exists_abs_le
  obtain ⟨B, hB, hBx⟩ := exists_mem_configurationSpace hG hA hx (K + 1 - (A₀ 0 x).imI)
  have h1 := (le_abs_self _).trans (hK B hB)
  rw [hBx] at h1
  linarith

end SingularInstanton
