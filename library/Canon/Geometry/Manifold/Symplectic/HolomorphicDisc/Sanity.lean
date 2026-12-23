import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.FloerAnalysis.Energy
import Canon.Lemmas.FloerAnalysis.EN.ZeroEnergy
import Canon.Models.DiscSimplexModel
import Canon.Models.RiemannSphereOnePoint
import Canon.Models.SymplecticPlane
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.SingularHomology.SimplexDetect
import Canon.Lemmas.SingularHomology.SimplexSwap
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.RCLike.TangentCone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for holomorphic discs and spheres and their classes

For the standard structure of the plane the holomorphic maps of an open set are the complex
differentiable ones, `z^k` is a disc on the unit circle and `z̄` is none.  Only the closed disc and
the structure at its points matter for a disc.  The class of the
identical disc gives the positive generator of the local homology at `0`, that of a reflection
its negative; classes are natural and constants have class `0`.  Holomorphic spheres are the
smooth maps of the Riemann sphere with `J`-linear derivative; the identity is one, with class the
positive local generator.  The symplectic area of a holomorphic map is its Dirichlet energy, so
that a holomorphic map without area is constant.
-/

noncomputable section

namespace JHolomorphic.Sanity

open Set Metric Complex AlgebraicTopology CategoryTheory MeasureTheory
open Canon.Models.SymplecticPlane Canon.Models.DiscSimplexModel
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInv_zero sphereInv_coe_of_ne)
open scoped Manifold ContDiff

section Equation

/-- For an almost complex structure `J` the equation is `∂_s u + J(u) ∂_t u = 0` at `s + i t`. -/
theorem isHolomorphicOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hJ : ∀ (x : M) (v : TangentSpace I x), J x (J x v) = -v) {u : ℂ → M} {S : Set ℂ} :
    IsHolomorphicOn J u S ↔ ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u S ∧ UniqueDiffOn ℝ S ∧ ∀ z ∈ S,
      mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ) +
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I) = 0 := by
  refine ⟨fun h => ⟨h.1, h.2.2, fun z hz => ?_⟩, fun h =>
    isHolomorphicOn_of_apply_one hJ h.1 h.2.1 fun z hz => ?_⟩
  · rw [h.apply_one hz, hJ, add_neg_cancel]
  · rw [eq_neg_of_add_eq_zero_left (h.2.2 z hz), map_neg, hJ, neg_neg]

/-- A map with complex derivative `f'` has real derivative `v ↦ v f'`. -/
theorem fderivWithin_apply_of_hasDerivWithinAt {f : ℂ → ℂ} {f' z : ℂ} {S : Set ℂ}
    (h : HasDerivWithinAt f f' S z) (hS : UniqueDiffWithinAt ℝ S z) (v : ℂ) :
    fderivWithin ℝ f S z v = v * f' := by
  have h' := (h.hasFDerivWithinAt).restrictScalars ℝ
  rw [h'.fderivWithin hS]
  simp

/-- Complex differentiable maps with smooth real part structure are holomorphic discs for `i`. -/
theorem isHolomorphicOn_of_hasDerivWithinAt {f f' : ℂ → ℂ} {S : Set ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (hS : UniqueDiffOn ℝ S)
    (h : ∀ z ∈ S, HasDerivWithinAt f (f' z) S z) : IsHolomorphicOn (mulField I) f S := by
  refine ⟨hf.contMDiffOn, fun z hz w => ?_, hS⟩
  rw [mfderivWithin_eq_fderivWithin]
  change fderivWithin ℝ f S z (I * w) = I * fderivWithin ℝ f S z w
  rw [fderivWithin_apply_of_hasDerivWithinAt (h z hz) (hS z hz),
    fderivWithin_apply_of_hasDerivWithinAt (h z hz) (hS z hz), mul_assoc]

/-- On an open set the holomorphic maps for `i` are the complex differentiable ones. -/
theorem isHolomorphicOn_iff_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    IsHolomorphicOn (mulField I) f U ↔ DifferentiableOn ℂ f U := by
  refine ⟨fun h z hz => ?_, fun h => ?_⟩
  · have hd : DifferentiableAt ℝ f z :=
      ((contMDiffOn_iff_contDiffOn.1 h.1).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have he := h.apply_one hz
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen hU hz] at he
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd, ?_⟩).differentiableWithinAt
    rw [smul_eq_mul]
    exact he
  · have hc : ContDiffOn ℂ ∞ f U := h.contDiffOn hU
    exact isHolomorphicOn_of_hasDerivWithinAt (hc.restrict_scalars ℝ) (hU.uniqueDiffOn) fun z hz =>
      ((h z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt.hasDerivWithinAt

/-- No map is holomorphic on a single point, where every linear map is a derivative. -/
theorem not_isHolomorphicOn_singleton
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (u : ℂ → ℂ) (z : ℂ) :
    ¬ IsHolomorphicOn J u {z} := fun h => by
  have e : (0 : ℂ →L[ℝ] ℂ) = .id ℝ ℂ := (h.2.2 z rfl).eq (f := u) .singleton .singleton
  exact zero_ne_one (DFunLike.congr_fun e 1)

/-- On a line the derivative in the direction across it is not determined, so that no map is
holomorphic there. -/
theorem not_isHolomorphicOn_real
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (u : ℂ → ℂ) :
    ¬ IsHolomorphicOn J u {z : ℂ | z.im = 0} := fun h => by
  have h0 : HasFDerivWithinAt (fun z : ℂ => z.im) (0 : ℂ →L[ℝ] ℝ) {z : ℂ | z.im = 0} 0 :=
    (hasFDerivWithinAt_const (0 : ℝ) (0 : ℂ) _).congr (fun _ hz => hz) rfl
  have e := (h.2.2 0 rfl).eq h0 Complex.imCLM.hasFDerivAt.hasFDerivWithinAt
  exact zero_ne_one (DFunLike.congr_fun e I)

/-- The closed disc has unique derivatives. -/
theorem uniqueDiffOn_disc : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall])

/-- `z ↦ c z^k` with `|c| = 1` is a disc with boundary on the unit circle. -/
theorem isDisc_pow (k : ℕ) {c : ℂ} (hc : ‖c‖ = 1) :
    IsDisc (mulField I) (sphere (0 : ℂ) 1) (fun z => c * z ^ k) := by
  refine ⟨isHolomorphicOn_of_hasDerivWithinAt (f' := fun z => c * ((k : ℂ) * z ^ (k - 1)))
    (contDiff_const.mul (contDiff_id.pow k)).contDiffOn uniqueDiffOn_disc fun z _ =>
      (((hasDerivAt_pow k z).const_mul c).hasDerivWithinAt), fun z hz => ?_⟩
  rw [mem_sphere_zero_iff_norm] at hz ⊢
  simp [hc, hz]

/-- Constants in `L` are discs. -/
theorem isDisc_const {L : Set ℂ} {p : ℂ} (hp : p ∈ L) :
    IsDisc (mulField I) L (fun _ => p) :=
  ⟨isHolomorphicOn_of_hasDerivWithinAt (f' := fun _ => 0) contDiff_const.contDiffOn
    uniqueDiffOn_disc fun _ _ => hasDerivWithinAt_const _ _ _, fun _ _ => hp⟩

/-- The conjugation is no disc for `i`: it is holomorphic for `-i`. -/
theorem not_isDisc_conj :
    ¬ IsDisc (mulField I) (sphere (0 : ℂ) 1) (fun z => starRingEnd ℂ z) ∧
      IsDisc (mulField (-I)) (sphere (0 : ℂ) 1) (fun z => starRingEnd ℂ z) := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ v,
      fderivWithin ℝ (fun z : ℂ => starRingEnd ℂ z) (closedBall 0 1) z v = starRingEnd ℂ v :=
    fun z hz v => by
    have h : HasFDerivAt (fun z : ℂ => starRingEnd ℂ z) (conjCLE : ℂ →L[ℝ] ℂ) z :=
      (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    rw [h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_disc z hz)]
    rfl
  refine ⟨fun h => ?_, ⟨(conjCLE.contDiff.contDiffOn).contMDiffOn, fun z hz w => ?_,
    uniqueDiffOn_disc⟩, fun z hz => ?_⟩
  · have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    have := h.1.apply_one h0
    rw [mfderivWithin_eq_fderivWithin] at this
    have h' : starRingEnd ℂ I = I * starRingEnd ℂ 1 := by
      rw [← hd 0 h0 I, ← hd 0 h0 1]; exact this
    simp [Complex.ext_iff] at h'
    norm_num at h'
  · rw [mfderivWithin_eq_fderivWithin]
    refine (hd z hz (I * w)).trans ?_
    refine Eq.trans ?_ (congrArg (fun x : ℂ => -I * x) (hd z hz w).symm)
    simp
  · simpa [mem_sphere_zero_iff_norm] using hz

/-- The equation is asked on every vector: for the field `v ↦ (re v) i`, of rank one, the identity
is not holomorphic, though it takes `1` to `i` as the field does. -/
theorem not_isHolomorphicOn_id_of_reI
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)
    (hJ : ∀ (x : ℂ) (v : ℂ), J x v = ((v.re : ℝ) • I : ℂ)) :
    ¬ IsHolomorphicOn J (fun z : ℂ => z) univ := fun h => by
  have h1 := h.2.1 0 (mem_univ _) I
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_fun_id uniqueDiffWithinAt_univ] at h1
  have h2 : (I * I : ℂ) = (I.re : ℝ) • I := h1.trans (hJ 0 I)
  simp at h2

/-- The boundary condition is on the circle: `z / 2` is holomorphic and no disc on the circle. -/
theorem not_isDisc_half :
    IsHolomorphicOn (mulField I) (fun z : ℂ => 2⁻¹ * z) (closedBall 0 1) ∧
      ¬ IsDisc (mulField I) (sphere (0 : ℂ) 1) (fun z : ℂ => 2⁻¹ * z) := by
  refine ⟨isHolomorphicOn_of_hasDerivWithinAt (f' := fun _ => (2⁻¹ : ℂ) * 1)
    (contDiff_const.mul contDiff_id).contDiffOn uniqueDiffOn_disc
    fun z _ => ((hasDerivAt_id z).const_mul (2⁻¹ : ℂ)).hasDerivWithinAt, fun h => ?_⟩
  have := h.2 (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)
  norm_num [mem_sphere_zero_iff_norm] at this

open Classical in
/-- The identity of the disc with one changed boundary value is not continuous there. -/
theorem not_continuousWithinAt_jump :
    ¬ ContinuousWithinAt (fun z : ℂ => if z = 1 then -1 else z) (closedBall 0 1) 1 := fun h1 => by
  have hin : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 1 (Ico (0 : ℝ) 1))
      (nhdsWithin (1 : ℂ) (closedBall (0 : ℂ) 1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp [abs_of_nonneg ht.1, ht.2.le]
  have h2 := h1.tendsto.comp hin
  have h3 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 1 (Ico (0 : ℝ) 1))
      (nhds (1 : ℂ)) := (continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds
  have hne : (nhdsWithin (1 : ℝ) (Ico (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico zero_ne_one]; simp)
  have := tendsto_nhds_unique (h2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : (t : ℂ) ≠ 1 := by simp [ht.2.ne]
    simp [this])) h3
  norm_num at this

open Classical in
/-- A disc must be smooth up to the boundary: changing one boundary value spoils it. -/
theorem not_isDisc_jump :
    ¬ IsDisc (mulField I) (sphere (0 : ℂ) 1) (fun z : ℂ => if z = 1 then -1 else z) := fun h =>
  not_continuousWithinAt_jump ((h.1.1.continuousOn) 1 (by simp))

open Classical in
/-- A changed boundary value spoils a disc for every field: only the values on the open disc do
not decide it. -/
theorem not_isDisc_boundary_jump
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) :
    ¬ IsDisc J (sphere (0 : ℂ) 1) (fun z : ℂ => if z = 1 then -1 else z) := fun h =>
  not_continuousWithinAt_jump ((h.1.1.continuousOn) 1 (by simp))

/-- The square root of `1 - z` is continuous on the closed disc. -/
theorem continuousOn_root : ContinuousOn (fun z : ℂ => (1 - z) ^ (2⁻¹ : ℂ)) (closedBall 0 1) :=
  fun z hz => by
  have h : 0 ≤ (1 - z).re := by
    simpa using (re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  exact ContinuousWithinAt.comp (t := univ)
    (continuousAt_cpow_const_of_re_pos (Or.inl h) (by norm_num)).continuousWithinAt
    (by fun_prop) (mapsTo_univ _ _)

/-- On the closed disc `(1 - z)^{3/2}` has the complex derivative `-(3/2) (1 - z)^{1/2}`. -/
theorem hasDerivWithinAt_rough {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    HasDerivWithinAt (fun z : ℂ => (1 - z) ^ (3 / 2 : ℂ)) (-(3 / 2) * (1 - z) ^ (2⁻¹ : ℂ))
      (closedBall 0 1) z := by
  rcases eq_or_ne z 1 with rfl | h1
  · refine hasDerivWithinAt_iff_tendsto_slope.2 (Filter.Tendsto.congr' ?_
      ((continuousOn_root 1 hz).neg.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)) |>.trans ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have h0 : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw.2)
      have h3 : (1 - w) ^ (3 / 2 : ℂ) = (1 - w) * (1 - w) ^ (2⁻¹ : ℂ) := by
        rw [show (3 / 2 : ℂ) = 1 + 2⁻¹ by norm_num, cpow_add _ _ h0, cpow_one]
      rw [slope_def_field, h3, sub_self, zero_cpow (by norm_num), sub_zero, ← neg_sub 1 w, div_neg,
        mul_div_cancel_left₀ _ h0]
      rfl
    · simp
  · have hp : 0 < (1 - z).re := by
      have h := mem_closedBall_zero_iff.1 hz
      have hs : z.re * z.re + z.im * z.im ≤ 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq]
        exact pow_le_one₀ (norm_nonneg _) h
      by_contra hn
      simp only [sub_re, one_re, not_lt, sub_nonpos] at hn
      exact h1 (Complex.ext (by simp; nlinarith) (by simp; nlinarith))
    refine (((hasDerivAt_id z).const_sub 1).cpow_const (c := 3 / 2)
      (Or.inl hp)).hasDerivWithinAt.congr_deriv ?_
    rw [show (3 / 2 - 1 : ℂ) = 2⁻¹ by norm_num]
    simp

/-- A disc is smooth up to the boundary: `(1 - z)^{3/2}` is none for any field, though it has a
continuous complex derivative on the closed disc. -/
theorem not_isDisc_rough :
    ContDiffOn ℂ 1 (fun z : ℂ => (1 - z) ^ (3 / 2 : ℂ)) (closedBall 0 1) ∧
      ∀ J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x,
        ¬ IsDisc J univ (fun z : ℂ => (1 - z) ^ (3 / 2 : ℂ)) := by
  refine ⟨(contDiffOn_one_iff_derivWithin uniqueDiffOn_disc.of_real).2
    ⟨fun z hz => (hasDerivWithinAt_rough hz).differentiableWithinAt,
      (continuousOn_const.mul continuousOn_root).congr fun z hz =>
        (hasDerivWithinAt_rough hz).derivWithin (uniqueDiffOn_disc.of_real z hz)⟩, fun J h => ?_⟩
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hd := ((contMDiffOn_iff_contDiffOn.1 h.1.1).fderivWithin (m := 1) uniqueDiffOn_disc
    (by norm_cast)).differentiableOn one_ne_zero 1 h1
  have e : EqOn (fun z : ℂ => (1 - z) ^ (2⁻¹ : ℂ)) (fun z => -(2 / 3) * fderivWithin ℝ
      (fun z : ℂ => (1 - z) ^ (3 / 2 : ℂ)) (closedBall 0 1) z 1) (closedBall 0 1) := fun z hz => by
    simp only [fderivWithin_apply_of_hasDerivWithinAt (hasDerivWithinAt_rough hz)
      (uniqueDiffOn_disc z hz)]
    ring
  have hr := (((hd.clm_apply (differentiableWithinAt_const (1 : ℂ))).const_mul
    (-(2 / 3) : ℂ)).congr e (e h1)).hasFDerivWithinAt.pow 2
  have hr' : HasFDerivWithinAt (fun z : ℂ => 1 - z) (0 : ℂ →L[ℝ] ℂ) (closedBall 0 1) 1 := by
    simpa using hr
  have := (uniqueDiffOn_disc 1 h1).eq hr' ((hasFDerivWithinAt_id (𝕜 := ℝ) 1 _).const_sub 1)
  simpa using DFunLike.congr_fun this 1

/-- The identical disc is a disc on the circle for multiplication by `i`, however this field is
given. -/
theorem isDisc_id_of_mul_I (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)
    (hJ : ∀ (x : ℂ) (v : ℂ), J x v = (I * v : ℂ)) :
    IsDisc J (sphere (0 : ℂ) 1) (fun z : ℂ => z) := by
  have e : J = mulField I := funext fun x => ContinuousLinearMap.ext fun v => hJ x v
  simpa [e] using isDisc_pow 1 (c := 1) norm_one

/-- The field matters only at the points of the disc: the identical disc is one for every field that
is multiplication by `i` there, whatever the field is elsewhere. -/
theorem isDisc_id_of_mul_I_on_disc
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)
    (hJ : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ v : ℂ, J x v = (I * v : ℂ)) :
    IsDisc J (sphere (0 : ℂ) 1) (fun z : ℂ => z) := by
  refine ⟨⟨contMDiffOn_id, fun z hz w => ?_, uniqueDiffOn_disc⟩, mapsTo_id _⟩
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_fun_id (uniqueDiffOn_disc z hz)]
  exact (hJ z hz w).symm

/-- Only the values on the closed disc matter: a map that agrees with a disc there is one. -/
theorem isDisc_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
    {J : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x} {L : Set M} {u v : ℂ → M}
    (h : IsDisc J L u) (e : EqOn v u (closedBall 0 1)) : IsDisc J L v := by
  have hJ : ∀ {p q : M}, p = q → ∀ w : E, (J p w : E) = J q w := fun hpq _ => by rw [hpq]
  refine ⟨⟨h.1.1.congr e, fun z hz w => ?_, h.1.2.2⟩,
    h.2.congr (e.symm.mono sphere_subset_closedBall)⟩
  rw [mfderivWithin_congr e (e hz)]
  exact (h.1.2.1 z hz w).trans (hJ (e hz).symm _)

/-- A disc sends every point of the circle into the set. -/
theorem not_isDisc_of_boundary_point
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (u : ℂ → ℂ) (L : Set ℂ)
    (hu : u 1 ∉ L) : ¬ IsDisc J L u := fun h => hu (h.2 (by simp))

/-- The identity of the plane extended by `0` is a sphere for no field: it jumps at infinity. -/
theorem not_isSphere_jump (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) :
    ¬ IsSphere J (fun x : OnePoint ℂ => x.elim 0 id) := fun h => by
  have hc : ContinuousAt (fun z : ℂ => (sphereInv (z : OnePoint ℂ)).elim 0 id) 0 :=
    h.2.1.continuousOn.continuousAt Filter.univ_mem
  have h1 : Filter.Tendsto (fun z : ℂ => (sphereInv (z : OnePoint ℂ)).elim 0 id * z)
      (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) := by
    have := (hc.tendsto.mul (Filter.tendsto_id (x := nhds (0 : ℂ)))).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    simp only [mul_zero, id_eq] at this
    exact this
  have h2 : Filter.Tendsto (fun z : ℂ => (sphereInv (z : OnePoint ℂ)).elim 0 id * z)
      (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    simp [sphereInv_coe_of_ne hz, hz]
  exact zero_ne_one (tendsto_nhds_unique h1 h2)

/-- The function that is `1` at `0` and `0` elsewhere is a sphere for no field, though it is
constant in the coordinate `1 / z`. -/
theorem not_isSphere_jump_zero
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (v : OnePoint ℂ → ℂ)
    (h0 : v ((0 : ℂ) : OnePoint ℂ) = 1) (h1 : ∀ x ≠ ((0 : ℂ) : OnePoint ℂ), v x = 0) :
    ¬ IsSphere J v := fun h => by
  have hc : ContinuousAt (fun z : ℂ => v z) 0 := h.1.1.continuousOn.continuousAt Filter.univ_mem
  refine zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (h0 ▸ hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))))
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  exact (h1 z fun e => hz (OnePoint.coe_injective e)).symm

/-- Constant spheres are spheres, and `z ↦ z` extended by `0` is none. -/
theorem isSphere_const_and_not :
    IsSphere (mulField I) (fun _ : OnePoint ℂ => (3 : ℂ)) ∧
      ¬ IsSphere (mulField I) (fun x : OnePoint ℂ => x.elim 0 id) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact isHolomorphicOn_of_hasDerivWithinAt (f' := fun _ => 0) contDiff_const.contDiffOn
      uniqueDiffOn_univ fun _ _ => hasDerivWithinAt_const _ _ _
  · exact isHolomorphicOn_of_hasDerivWithinAt (f' := fun _ => 0) contDiff_const.contDiffOn
      uniqueDiffOn_univ fun _ _ => hasDerivWithinAt_const _ _ _
  · intro h
    exact not_isSphere_jump _ h

end Equation

section Classes

variable {M : Type} [TopologicalSpace M]

/-- The midpoint of an edge of the simplex goes to the circle. -/
theorem norm_discSimplex_edge (t : stdSimplex ℝ (Fin 3)) (h0 : t.1 0 = 1 / 2) (h1 : t.1 1 = 1 / 2)
    (h2 : t.1 2 = 0) : ‖discSimplex t‖ = 1 := by
  simp [norm_discSimplex, least, h0, h1, h2]

/-- The collapse keeps the centre, sends `1 / 2` to `1` and the circle to `∞`. -/
theorem discCollapse_values :
    discCollapse 0 = ((0 : ℂ) : OnePoint ℂ) ∧ discCollapse (1 / 2) = ((1 : ℂ) : OnePoint ℂ) ∧
      discCollapse I = OnePoint.infty := by
  refine ⟨by simp [discCollapse], ?_, by simp [discCollapse]⟩
  have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [discCollapse, h, if_pos (by norm_num)]
  congr 1
  norm_num

/-- The collapse keeps the direction of the imaginary axis: it preserves orientation. -/
theorem discCollapse_half_I : discCollapse (I / 2) = ((I : ℂ) : OnePoint ℂ) := by
  have h : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [discCollapse, h, if_pos (by norm_num)]
  congr 1
  push_cast
  ring

/-- The simplex runs over the disc in the positive sense: the half where the second coordinate
exceeds the third goes to the upper half plane. -/
theorem discSimplex_im_pos (t : stdSimplex ℝ (Fin 3)) (h : t.1 2 < t.1 1) :
    0 < (discSimplex t).im := by
  have him : 0 < (bary t).im := by
    rw [(bary_re_im t).2]
    exact mul_pos (by positivity) (sub_pos.2 h)
  have hl : 3 * least t < 1 := by
    have hs : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
    have h0 : least t ≤ t.1 0 := min_le_left _ _
    have h2 : least t ≤ t.1 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hn : 0 < ‖bary t‖ := norm_pos_iff.2 fun e => him.ne' (by rw [e, zero_im])
  rw [discSimplex_eq, Complex.smul_im, smul_eq_mul]
  exact mul_pos (div_pos (by linarith) hn) him

/-- The faces of the simplex over the disc go to the circle. -/
theorem discSimplex_stdFace (i : Fin 3) (x : stdSimplex ℝ (Fin 2)) :
    discSimplex (stdFace i x) ∈ sphere (0 : ℂ) 1 :=
  discSimplex_mem_sphere (stdFace_apply_self i x)

/-- A map continuous on the disc gives a continuous simplex. -/
theorem continuous_comp_discSimplex {u : ℂ → M} (hu : ContinuousOn u (closedBall 0 1)) :
    Continuous fun t => u (discSimplex t) :=
  hu.comp_continuous continuous_discSimplex discSimplex_mem

/-- Classes of discs are natural. -/
theorem map_discClass {M' : Type} [TopologicalSpace M'] {L : Set M} {L' : Set M'} {u : ℂ → M}
    (hu : ContinuousOn u (closedBall 0 1)) (hL : MapsTo u (sphere 0 1) L) (f : C(M, M'))
    (hf : MapsTo f L L') :
    (relativeHomology.map ℤ f (subset_univ L) (subset_univ L') (mapsTo_univ _ _) hf 2).hom
      (discClass L u) = discClass L' (f ∘ u) := by
  have h : Continuous (fun t => u (discSimplex t)) ∧ MapsTo u (sphere 0 1) L :=
    ⟨continuous_comp_discSimplex hu, hL⟩
  have h' : Continuous (fun t => (f ∘ u) (discSimplex t)) ∧ MapsTo (f ∘ u) (sphere 0 1) L' :=
    ⟨f.continuous.comp h.1, hf.comp hL⟩
  rw [discClass, dif_pos h, discClass, dif_pos h']
  exact relativeHomology.map_ofSimplex ℤ (subset_univ L) 2 f (subset_univ L') (mapsTo_univ _ _) hf
    ⟨_, h.1⟩ (fun _ => mem_univ _) (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 1 _
      (fun _ => mem_univ _) fun i x => hL (discSimplex_stdFace i x))

/-- A disc in `L`, for instance a constant one, has class `0`. -/
theorem discClass_eq_zero {L : Set M} {u : ℂ → M} (h : MapsTo u (closedBall 0 1) L) :
    discClass L u = 0 := by
  unfold discClass
  split_ifs
  · exact relativeHomology.ofSimplex_eq_zero_of_mem ℤ _ _ _ 2 _ fun t => h (discSimplex_mem t)
  · rfl

/-- Only the values on the closed disc matter. -/
theorem discClass_congr {L : Set M} {u v : ℂ → M} (h : EqOn u v (closedBall 0 1)) :
    discClass L u = discClass L v := by
  have e : (fun t => u (discSimplex t)) = fun t => v (discSimplex t) :=
    funext fun t => h (discSimplex_mem t)
  have hm : MapsTo u (sphere 0 1) L ↔ MapsTo v (sphere 0 1) L :=
    (h.mono sphere_subset_closedBall).mapsTo_iff
  unfold discClass
  by_cases hv : Continuous (fun t => v (discSimplex t)) ∧ MapsTo v (sphere 0 1) L
  · have hu : Continuous (fun t => u (discSimplex t)) ∧ MapsTo u (sphere 0 1) L :=
      ⟨e ▸ hv.1, hm.2 hv.2⟩
    rw [dif_pos hu, dif_pos hv]
    exact congrArg _ (ContinuousMap.ext fun t => h (discSimplex_mem t))
  · have hu : ¬ (Continuous (fun t => u (discSimplex t)) ∧ MapsTo u (sphere 0 1) L) := fun hu =>
      hv ⟨e ▸ hu.1, hm.1 hu.2⟩
    rw [dif_neg hu, dif_neg hv]

/-- The triangle with vertices `1, e^{2πi/3}, e^{4πi/3}` has edges forming a positive basis, and
its class generates the homology of the plane at `0`. -/
theorem triangle_positive_generates :
    0 < ((starRingEnd ℂ) (root 1 - root 0) * (root 2 - root 0)).im ∧
      Function.Bijective fun r : ℤ => r • relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ)
        (subset_univ _) 2 (SingularSimplex.affine root) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  refine ⟨by simp [root]; nlinarith, ?_⟩
  have hli : LinearIndependent ℝ ![root 1 - root 0, root 2 - root 0] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp [root, Complex.ext_iff] at hab
    obtain ⟨h1, h2⟩ := hab
    constructor <;> nlinarith
  have h0 : (0 : ℂ) ∈ openSimplex root := by
    refine ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩,
      fun _ => show (0 : ℝ) < 1 / 3 by norm_num, ?_⟩
    change ∑ i : Fin 3, (1 / 3 : ℝ) • root i = 0
    simp [Fin.sum_univ_three, root, Complex.ext_iff]
    ring
  convert relativeHomology.bijective_smul_ofSimplex_affine ℤ (d := 1) root
    (basisOfLinearIndependentOfCardEqFinrank hli (by simp [Complex.finrank_real_complex]))
    (fun i => by fin_cases i <;> simp) h0 using 2
  exact (int_smul_eq_zsmul _ _ _).symm

/-- The affine simplex on the roots is the point of the triangle. -/
theorem affine_root (x : stdSimplex ℝ (Fin 3)) : SingularSimplex.affine root x = bary x := by
  change ∑ i, x.1 i • root i = ∑ i, (x.1 i : ℂ) * root i
  exact Finset.sum_congr rfl fun i _ => Complex.real_smul

/-- The simplex and the triangle give the same local class at `0`. -/
theorem ofSimplex_discSimplex :
    relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 2
        ⟨discSimplex, continuous_discSimplex⟩ =
      relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 2
        (SingularSimplex.affine root) := by
  let S : Set (stdSimplex ℝ (Fin 3)) := {t | bary t ≠ 0}
  have hmaps : ∀ (f : C(stdSimplex ℝ (Fin 3), ℂ)) (hf : MapsTo f S ({0}ᶜ : Set ℂ)),
      (relativeHomology.map ℤ f (subset_univ S) (subset_univ _) (mapsTo_univ _ _) hf 2).hom
        (relativeHomology.ofSimplex ℤ univ S (subset_univ _) 2 (ContinuousMap.id _)) =
        relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 2 f := fun f hf =>
    relativeHomology.map_ofSimplex ℤ (subset_univ _) 2 f (subset_univ _) (mapsTo_univ _ _) hf
      (ContinuousMap.id _) (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 1 _ (fun _ => mem_univ _) fun i x hb => by
        have := discSimplex_stdFace i x
        rw [discSimplex_eq, show bary (stdFace i x) = 0 from hb, smul_zero] at this
        simp at this)
  let H : C(stdSimplex ℝ (Fin 3) × unitInterval, ℂ) :=
    ⟨fun p => (1 - (p.2 : ℝ)) • discSimplex p.1 + (p.2 : ℝ) • bary p.1, by
      have := continuous_discSimplex; have := continuous_bary; fun_prop⟩
  have hH : ∀ x ∈ S, ∀ t, H (x, t) ∈ ({0}ᶜ : Set ℂ) := fun x hx t h => by
    have e : H (x, t) = ((1 - (t : ℝ)) * ((1 - 3 * least x) / ‖bary x‖) + t) • bary x := by
      change (1 - (t : ℝ)) • discSimplex x + (t : ℝ) • bary x = _
      rw [discSimplex_eq, smul_smul, add_smul]
    rw [mem_singleton_iff, e, smul_eq_zero] at h
    rcases h with h | h
    · have hp : 0 < ‖bary x‖ := norm_pos_iff.2 hx
      have hl : 0 < 1 - 3 * least x := by
        have := norm_discSimplex x
        by_contra hle
        have h0 : least x = 1 / 3 := by linarith [(least_mem x).2]
        obtain ⟨a0, a1, a2⟩ := coord_eq x
        have l0 : least x ≤ x.1 0 := min_le_left _ _
        have l1 : least x ≤ x.1 1 := (min_le_right _ _).trans (min_le_left _ _)
        have l2 : least x ≤ x.1 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hs : x.1 0 + x.1 1 + x.1 2 = 1 := by simpa [Fin.sum_univ_three] using x.2.2
        have hre : (bary x).re = 0 := by rw [(bary_re_im x).1]; linarith
        have him : (bary x).im = 0 := by
          rw [(bary_re_im x).2, show x.1 1 - x.1 2 = 0 by linarith, mul_zero]
        exact hx (Complex.ext hre him)
      have hq : 0 < (1 - 3 * least x) / ‖bary x‖ := div_pos hl hp
      rcases eq_or_lt_of_le t.2.2 with ht | ht
      · rw [ht] at h; simp at h
      · have := mul_pos (show (0 : ℝ) < 1 - t by linarith) hq
        linarith [t.2.1]
    · exact hx h
  have hf : MapsTo (⟨discSimplex, continuous_discSimplex⟩ : C(stdSimplex ℝ (Fin 3), ℂ)) S
      ({0}ᶜ : Set ℂ) := fun x hx => by simpa [H] using hH x hx 0
  have hg : MapsTo (SingularSimplex.affine root) S ({0}ᶜ : Set ℂ) := fun x hx => by
    simpa [H, affine_root] using hH x hx 1
  rw [← hmaps _ hf, ← hmaps _ hg, relativeHomology.map_eq_of_homotopy ℤ hf hg H
    (fun x => by simp [H]) (fun x => by simp [H, affine_root])
    hH 2]

/-- The class of the identical disc, read at `0`, is that of the positive triangle. -/
theorem discClass_id :
    discClass ({0}ᶜ : Set ℂ) (fun z : ℂ => z) =
      relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 2
        (SingularSimplex.affine root) := by
  have h : Continuous (fun t => discSimplex t) ∧
      MapsTo (fun z : ℂ => z) (sphere 0 1) ({0}ᶜ : Set ℂ) :=
    ⟨continuous_discSimplex, fun z hz => by
      simp only [mem_compl_iff, mem_singleton_iff]
      exact ne_of_mem_sphere hz one_ne_zero⟩
  rw [discClass, dif_pos h, ← ofSimplex_discSimplex]

/-- The reflection exchanging the first two vertices gives the negative class. -/
theorem discClass_reflection :
    discClass ({0}ᶜ : Set ℂ) (fun z : ℂ => root 1 * starRingEnd ℂ z) =
      -relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 2
        (SingularSimplex.affine root) := by
  let r : C(ℂ, ℂ) := ⟨fun z => root 1 * starRingEnd ℂ z, by fun_prop⟩
  have h1 : root 1 ≠ 0 := by simp [root, Complex.ext_iff]
  have hr : MapsTo r ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := fun z hz => by
    simpa [r, h1] using hz
  have hsph : MapsTo (fun z : ℂ => z) (sphere 0 1) ({0}ᶜ : Set ℂ) := fun z hz =>
    ne_of_mem_sphere hz one_ne_zero
  have e : (fun z : ℂ => root 1 * starRingEnd ℂ z) = r ∘ fun z : ℂ => z := rfl
  rw [e, ← map_discClass (u := fun z : ℂ => z) continuousOn_id hsph r hr, discClass_id]
  have hne : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)),
      SingularSimplex.affine root (stdFace i x) ∈ ({0}ᶜ : Set ℂ) := fun i x hb => by
    have := discSimplex_stdFace i x
    have hb' : bary (stdFace i x) = 0 := by
      rw [← affine_root]; exact hb
    rw [discSimplex_eq, hb', smul_zero] at this
    simp at this
  refine (relativeHomology.map_ofSimplex ℤ (subset_univ _) 2 r (subset_univ _) (mapsTo_univ _ _) hr
    (SingularSimplex.affine root) (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 1 _ (fun _ => mem_univ _) hne)).trans ?_
  have hswap : r.comp (SingularSimplex.affine root) =
      SingularSimplex.affine (root ∘ Equiv.swap (0 : Fin 3) 1) := by
    ext t : 1
    simp [r, SingularSimplex.affine, Fin.sum_univ_three, root, Equiv.swap_apply_def]
    apply Complex.ext <;> simp <;> ring_nf <;>
      norm_num [Real.sq_sqrt] <;> ring
  rw [hswap]
  refine relativeHomology.ofSimplex_affine_swap ℤ (k := 1) root fun j v hv t hb => ?_
  have hcoord : ∃ s : stdSimplex ℝ (Fin 3), s.1 j = 0 ∧ bary s = 0 := by
    choose l hl hvl using hv
    refine ⟨stdSimplex.map l t, ?_, ?_⟩
    · simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, hl]
    · have : ∑ i, t i • v i = 0 := hb
      simp only [hvl] at this
      rw [← this]
      simp [bary, stdSimplex.map, FunOnFinite.linearMap_apply_apply, Complex.real_smul,
        Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_eq_single (l i) (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
  obtain ⟨s, hs, hb'⟩ := hcoord
  have := discSimplex_mem_sphere hs
  rw [discSimplex_eq, hb', smul_zero] at this
  simp at this

/-- The chain of a sphere is a cycle. -/
theorem isCycle_sphereChain {v : OnePoint ℂ → M}
    (h : Continuous fun t => v (discCollapse (discSimplex t))) :
    IsCycle ℤ (relativeChainComplex ℤ (univ : Set M) ∅ (subset_univ ∅)) 2
      (((toRelativeChainComplex ℤ (univ : Set M) ∅ (subset_univ ∅)).f 2).hom
        (singularChainComplexB.ofSimplex ℤ 2
            ⟨fun t => ⟨v (discCollapse (discSimplex t)), mem_univ _⟩, h.subtype_mk _⟩ -
          singularChainComplexB.ofSimplex ℤ 2
            (ContinuousMap.const _ ⟨v OnePoint.infty, mem_univ _⟩))) := by
  apply isCycle_map
  rw [isCycle_succ_iff, map_sub, singularChainComplexB.d_ofSimplex,
    singularChainComplexB.d_ofSimplex, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sub_eq_zero]
  congr 2
  ext x
  have := discSimplex_stdFace i x
  simp [discCollapse, mem_sphere_zero_iff_norm.1 this]

/-- The class of a continuous sphere is the class of its cycle. -/
theorem sphereClass_eq_cycleClass {v : OnePoint ℂ → M}
    (h : Continuous fun t => v (discCollapse (discSimplex t))) :
    sphereClass v = cycleClass ℤ (relativeChainComplex ℤ (univ : Set M) ∅ (subset_univ ∅)) 2
      (((toRelativeChainComplex ℤ (univ : Set M) ∅ (subset_univ ∅)).f 2).hom
        (singularChainComplexB.ofSimplex ℤ 2
            ⟨fun t => ⟨v (discCollapse (discSimplex t)), mem_univ _⟩, h.subtype_mk _⟩ -
          singularChainComplexB.ofSimplex ℤ 2
            (ContinuousMap.const _ ⟨v OnePoint.infty, mem_univ _⟩))) := by
  unfold sphereClass
  exact dif_pos h

/-- The class of a sphere is natural: a map carries it to the class of the composition. -/
theorem map_sphereClass {M' : Type} [TopologicalSpace M'] {v : OnePoint ℂ → M}
    (hv : Continuous v) (f : C(M, M')) :
    (relativeHomology.map ℤ f (subset_univ ∅) (subset_univ ∅) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2).hom (sphereClass v) = sphereClass (f ∘ v) := by
  have hc : Continuous fun t => v (discCollapse (discSimplex t)) :=
    hv.comp continuous_collapsed
  have hc' : Continuous fun t => (f ∘ v) (discCollapse (discSimplex t)) := f.continuous.comp hc
  rw [sphereClass_eq_cycleClass hc, sphereClass_eq_cycleClass hc']
  refine (relativeHomology.map_cycleClass ℤ (subset_univ ∅) 2 f (subset_univ ∅)
    (mapsTo_univ _ _) (mapsTo_empty _ _) _ (isCycle_sphereChain hc)).trans ?_
  congr 1
  simp only [map_sub, singularChainComplexB.map_ofSimplex]
  rfl

/-- The image of the class of a sphere relative to a set containing the image of `∞` is the
class of the disc obtained by collapsing the circle. -/
theorem map_sphereClass_eq_discClass {v : OnePoint ℂ → M} (hv : Continuous v) {L : Set M}
    (hL : v OnePoint.infty ∈ L) :
    (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ ∅) (subset_univ L)
      (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass v) =
        discClass L (v ∘ discCollapse) := by
  have hc : Continuous fun t => v (discCollapse (discSimplex t)) :=
    hv.comp continuous_collapsed
  have hd : Continuous (fun t => (v ∘ discCollapse) (discSimplex t)) ∧
      MapsTo (v ∘ discCollapse) (sphere 0 1) L := ⟨hc, fun z hz => by
    simpa [discCollapse, mem_sphere_zero_iff_norm.1 hz] using hL⟩
  have hmem : ∀ t, (⟨_, hd.1⟩ : C(stdSimplex ℝ (Fin 3), M)) t ∈ (univ : Set M) :=
    fun _ => mem_univ _
  have ed : discClass L (v ∘ discCollapse) =
      relativeHomology.ofSimplex ℤ univ L (subset_univ L) 2 ⟨_, hd.1⟩ := by
    unfold discClass
    exact dif_pos hd
  rw [sphereClass_eq_cycleClass hc, ed, relativeHomology.ofSimplex_of_mem ℤ univ L _ 2 _ hmem]
  refine (relativeHomology.map_cycleClass ℤ (subset_univ ∅) 2 (ContinuousMap.id M)
    (subset_univ L) (mapsTo_univ _ _) (mapsTo_empty _ _) _ (isCycle_sphereChain hc)).trans ?_
  congr 1
  have h0 : ((toRelativeChainComplex ℤ (univ : Set M) L (subset_univ L)).f 2).hom
      (singularChainComplexB.ofSimplex ℤ 2
        (ContinuousMap.const _ (⟨v OnePoint.infty, mem_univ _⟩ : (univ : Set M)))) = 0 := by
    have e := inclusionChainMap_ofSimplex ℤ (univ : Set M) L (subset_univ L) 2
      (ContinuousMap.const _ (v OnePoint.infty)) fun _ => hL
    exact (congrArg _ e.symm).trans
      (toRelativeChainComplex_inclusionChainMap_apply ℤ univ L (subset_univ L) 2 _)
  simp only [map_sub, singularChainComplexB.map_ofSimplex]
  exact (congrArg₂ (· - ·) rfl h0).trans (sub_zero _)

/-- A constant sphere has class `0`. -/
theorem sphereClass_const (p : M) : sphereClass (fun _ : OnePoint ℂ => p) = 0 := by
  unfold sphereClass
  refine (dif_pos continuous_const).trans ?_
  simp only [show (⟨fun _ : stdSimplex ℝ (Fin 3) => (⟨p, mem_univ p⟩ : (univ : Set M)),
      continuous_const⟩ : C(stdSimplex ℝ (Fin 3), (univ : Set M))) =
    ContinuousMap.const _ ⟨p, mem_univ p⟩ from rfl, sub_self, map_zero]
  exact cycleClass_zero ℤ 2

/-- The class of the identical sphere, read at `0`, is that of the positive triangle. -/
theorem sphereClass_id :
    (relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅)
      (subset_univ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2).hom (sphereClass id) =
    relativeHomology.ofSimplex ℤ univ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))
      (subset_univ _) 2
      ((⟨OnePoint.some, OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
        ⟨discSimplex, continuous_discSimplex⟩) := by
  rw [map_sphereClass_eq_discClass continuous_id (by simp)]
  let S : Set (stdSimplex ℝ (Fin 3)) := {t | discSimplex t ≠ 0}
  let P : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  have hmaps : ∀ (f : C(stdSimplex ℝ (Fin 3), OnePoint ℂ)) (hf : MapsTo f S P),
      (relativeHomology.map ℤ f (subset_univ S) (subset_univ _) (mapsTo_univ _ _) hf 2).hom
        (relativeHomology.ofSimplex ℤ univ S (subset_univ _) 2 (ContinuousMap.id _)) =
        relativeHomology.ofSimplex ℤ univ P (subset_univ _) 2 f := fun f hf =>
    relativeHomology.map_ofSimplex ℤ (subset_univ _) 2 f (subset_univ _) (mapsTo_univ _ _) hf
      (ContinuousMap.id _) (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 1 _ (fun _ => mem_univ _) fun i x hb => by
        have := discSimplex_stdFace i x
        rw [show discSimplex (stdFace i x) = 0 from hb] at this
        simp at this)
  let H : C(stdSimplex ℝ (Fin 3) × unitInterval, OnePoint ℂ) :=
    ⟨fun p => collapseFamily ((p.2 : ℝ), discSimplex p.1),
      continuousOn_collapseFamily.comp_continuous
        (by have := continuous_discSimplex; fun_prop) fun p => by
          have h1 := mem_closedBall_zero_iff.1 (discSimplex_mem p.1)
          change (p.2 : ℝ) * ‖discSimplex p.1‖ ≤ 1
          nlinarith [p.2.2.1, p.2.2.2, norm_nonneg (discSimplex p.1)]⟩
  have hH : ∀ x ∈ S, ∀ t, H (x, t) ∈ P := fun x hx t h => by
    have h' : collapseFamily ((t : ℝ), discSimplex x) = ((0 : ℂ) : OnePoint ℂ) := h
    unfold collapseFamily at h'
    split_ifs at h' with hlt
    · rw [OnePoint.coe_eq_coe, div_eq_zero_iff] at h'
      rcases h' with h' | h'
      · exact hx h'
      · rw [ofReal_eq_zero] at h'; linarith
    · exact OnePoint.infty_ne_coe _ h'
  have hc : Continuous (fun t => (id ∘ discCollapse) (discSimplex t)) ∧
      MapsTo (id ∘ discCollapse) (sphere (0 : ℂ) 1) P := ⟨continuous_collapsed, fun z hz => by
    simp [P, discCollapse, mem_sphere_zero_iff_norm.1 hz]⟩
  have h1 : ∀ x, H (x, 1) = (⟨_, hc.1⟩ : C(stdSimplex ℝ (Fin 3), OnePoint ℂ)) x := fun x => by
    simp [H, collapseFamily_one]
  have h0 : ∀ x, H (x, 0) =
      (⟨OnePoint.some, OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
        ⟨discSimplex, continuous_discSimplex⟩ x := fun x => by
    simp [H, collapseFamily_zero]
  have hf : MapsTo (⟨_, hc.1⟩ : C(stdSimplex ℝ (Fin 3), OnePoint ℂ)) S P := fun x hx =>
    h1 x ▸ hH x hx 1
  have hg : MapsTo ((⟨OnePoint.some, OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
      ⟨discSimplex, continuous_discSimplex⟩) S P := fun x hx => h0 x ▸ hH x hx 0
  rw [discClass, dif_pos hc, ← hmaps _ hf, ← hmaps _ hg,
    relativeHomology.map_eq_of_homotopy ℤ hg hf H h0 h1 hH 2]

/-- The class of the identical disc is not zero and is not a proper multiple. -/
theorem discClass_id_ne_zero :
    discClass ({0}ᶜ : Set ℂ) (fun z : ℂ => z) ≠ 0 ∧
      Function.Bijective fun r : ℤ => r • discClass ({0}ᶜ : Set ℂ) (fun z : ℂ => z) := by
  rw [discClass_id]
  refine ⟨fun h => ?_, triangle_positive_generates.2⟩
  have := triangle_positive_generates.2.1 (a₁ := 1) (a₂ := 0) (by
    simp [h])
  exact one_ne_zero this

/-- The class of the identical sphere, read at `0`, is the image of that of the positive
triangle under the inclusion of the plane. -/
theorem sphereClass_id_triangle :
    (relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅)
      (subset_univ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2).hom (sphereClass id) =
    (relativeHomology.map ℤ (⟨OnePoint.some, OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ))
      (subset_univ ({0}ᶜ : Set ℂ)) (subset_univ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)))
      (mapsTo_univ _ _) (fun _ hz h => hz (OnePoint.coe_injective h)) 2).hom
      (relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 2
        (SingularSimplex.affine root)) := by
  rw [sphereClass_id, ← ofSimplex_discSimplex]
  refine (relativeHomology.map_ofSimplex ℤ (subset_univ _) 2 _ (subset_univ _) (mapsTo_univ _ _) _
    ⟨discSimplex, continuous_discSimplex⟩ (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ univ ({0}ᶜ : Set ℂ) _ 1 _ (fun _ => mem_univ _)
      fun i x h => ?_)).symm
  have h' : discSimplex (stdFace i x) = 0 := h
  have := discSimplex_stdFace i x
  rw [h'] at this
  simp at this

/-- The class of the identical sphere, read at `0`, is not zero. -/
theorem map_sphereClass_id_ne_zero :
    (relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅)
      (subset_univ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2).hom (sphereClass id) ≠ 0 := by
  intro h
  have e := sphereClass_id_triangle
  rw [h] at e
  have hinj := (homologyAlong.bijective_map ℤ (OnePoint.some : ℂ → OnePoint ℂ)
    OnePoint.isOpenEmbedding_coe 0 2).1
  have hz : relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 2
      (SingularSimplex.affine root) = 0 := hinj (e.symm.trans (map_zero _).symm)
  exact discClass_id_ne_zero.1 (discClass_id.trans hz)

/-- The class of the identical sphere is not zero. -/
theorem sphereClass_id_ne_zero : sphereClass (id : OnePoint ℂ → OnePoint ℂ) ≠ 0 := fun h =>
  map_sphereClass_id_ne_zero (by rw [h, map_zero])

end Classes

section Sphere

open Canon.Models.RiemannSphereOnePoint

/-- The Riemann sphere is parametrised holomorphically by each of its two coordinates. -/
theorem isHolomorphicOn_chart_symm {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (ht : e.target = univ) :
    IsHolomorphicOn (M := OnePoint ℂ) (I := 𝓘(ℝ, ℂ))
      (fun _ => (ContinuousLinearMap.mul ℝ ℂ I : ℂ →L[ℝ] ℂ)) e.symm univ := by
  have hgc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm := by
    have h1 := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
      (IsManifold.subset_maximalAtlas he)
    rw [ht] at h1
    exact contMDiffOn_univ.1 h1
  have hgr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm := fun z => by
    have h2 := (hgc z).of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)
    rw [contMDiffAt_iff] at h2 ⊢
    exact ⟨h2.1, h2.2.restrict_scalars ℝ⟩
  refine isHolomorphicOn_of_apply_one (M := OnePoint ℂ) (I := 𝓘(ℝ, ℂ)) (fun _ (v : ℂ) => ?_)
    hgr.contMDiffOn uniqueDiffOn_univ fun z _ => ?_
  · show I * (I * v) = -v
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  rw [mfderivWithin_univ]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z := (hgr z).mdifferentiableAt (by simp)
  have hd := (((contMDiffAt_iff).1 (hgc z)).2.differentiableWithinAt (by simp))
  simp only [mfderiv]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have hd' : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z e.symm)
      (extChartAt 𝓘(ℝ, ℂ) z z) := by
    simpa [writtenInExtChartAt, Function.comp_def, differentiableWithinAt_univ] using hd
  rw [hd'.fderiv_restrictScalars ℝ]
  have := hd'.hasDerivAt.hasFDerivAt.fderiv
  rw [this]
  have key2 : ∀ d : ℂ, (ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ I =
      ContinuousLinearMap.mul ℝ ℂ I
        ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ 1) := fun d => by simp
  simp only [hmd]
  exact key2 _

/-- The identity of the Riemann sphere is a holomorphic sphere for its complex structure. -/
theorem isSphere_id :
    IsSphere (M := OnePoint ℂ) (I := 𝓘(ℝ, ℂ))
      (fun _ => (ContinuousLinearMap.mul ℝ ℂ I : ℂ →L[ℝ] ℂ)) id :=
  ⟨isHolomorphicOn_chart_symm chartZero_mem_atlas chartZero_target,
    isHolomorphicOn_chart_symm chartInfty_mem_atlas chartInfty_target⟩

/-- Each point of the Riemann sphere has the coordinate `z` or the coordinate `1 / z`. -/
theorem exists_coordinate (x : OnePoint ℂ) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, (e = chartZero ∨ e = chartInfty) ∧
      e.target = univ ∧ x ∈ e.source := by
  induction x using OnePoint.rec with
  | infty => exact ⟨chartInfty, Or.inr rfl, chartInfty_target, by simp [chartInfty_source]⟩
  | coe z => exact ⟨chartZero, Or.inl rfl, chartZero_target, by simp [chartZero_source]⟩

/-- The holomorphic spheres are the smooth maps of the Riemann sphere whose derivative takes
multiplication by `i` to `J`. -/
theorem isSphere_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
    {J : ∀ x : M, TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x} {v : OnePoint ℂ → M} :
    IsSphere J v ↔ ContMDiff 𝓘(ℝ, ℂ) 𝓜 ∞ v ∧ ∀ (x : OnePoint ℂ) (w : ℂ),
      mfderiv 𝓘(ℝ, ℂ) 𝓜 v x (I * w) = J (v x) (mfderiv 𝓘(ℝ, ℂ) 𝓜 v x w) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (OnePoint ℂ) :=
    isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ (OnePoint ℂ) fun e e' he he' => by
      simpa using ((contDiffOn_transition e e' he he').of_le le_top).restrict_scalars ℝ
  have hsph : IsSphere J v ↔ ∀ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ,
      (e = chartZero ∨ e = chartInfty) → IsHolomorphicOn J (fun z => v (e.symm z)) univ :=
    ⟨fun h e he => by rcases he with rfl | rfl; exacts [h.1, h.2],
      fun h => ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩⟩
  rw [hsph]
  constructor
  · intro h
    have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓜 ∞ v := fun x => by
      obtain ⟨e, he, -, hx⟩ := exists_coordinate x
      refine (((contMDiffOn_univ.1 (h e he).1) (e x)).comp x
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
          (e.open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp [e.left_inv hy]
    refine ⟨hs, fun x w => ?_⟩
    obtain ⟨e, he, ht, hx⟩ := exists_coordinate x
    obtain ⟨z, rfl⟩ : ∃ z, e.symm z = x := ⟨e x, e.left_inv hx⟩
    have hz : z ∈ e.target := ht ▸ mem_univ z
    have hm : e.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) := mdifferentiable_of_mem_atlas he
    have hc : mfderiv 𝓘(ℝ, ℂ) 𝓜 (fun z => v (e.symm z)) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓜 v (e.symm z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z) :=
      mfderiv_comp z ((hs _).mdifferentiableAt (by simp)) (hm.mdifferentiableAt_symm hz)
    obtain ⟨w', rfl⟩ := hm.symm.mfderiv_surjective hz w
    have h1 := (h e he).2.1 z (mem_univ z) w'
    have h2 := (isHolomorphicOn_chart_symm he ht).2.1 z (mem_univ z) w'
    rw [mfderivWithin_univ] at h1 h2
    rw [hc] at h1
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓜 v (e.symm z)) h2.symm).trans h1
  · rintro ⟨hs, hd⟩ e he
    have ht : e.target = univ := by
      rcases he with rfl | rfl
      exacts [chartZero_target, chartInfty_target]
    have h := isHolomorphicOn_chart_symm he ht
    refine ⟨(hs.comp (contMDiffOn_univ.1 h.1)).contMDiffOn, fun z hz w => ?_, uniqueDiffOn_univ⟩
    have hc : mfderiv 𝓘(ℝ, ℂ) 𝓜 (fun z => v (e.symm z)) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓜 v (e.symm z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z) :=
      mfderiv_comp z ((hs _).mdifferentiableAt (by simp))
        ((mdifferentiable_of_mem_atlas he).mdifferentiableAt_symm (ht ▸ mem_univ z))
    have h2 := h.2.1 z hz w
    rw [mfderivWithin_univ] at h2 ⊢
    rw [hc]
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓜 v (e.symm z)) h2).trans (hd _ _)

end Sphere

section Energy

/-- The symplectic area of a holomorphic map on an open set is its Dirichlet energy for a metric
whose norm is `ω(v, J v)`. -/
theorem area_eq_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (σ : SymplecticForm 𝓘(ℝ, E) M)
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ2 : ∀ x v, J x (J x v) = -v) (hJ : σ.IsTamed J)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x)
    (hg : ∀ x v, g.inner x v v = σ.toFun x ![v, J x v])
    {u : ℂ → M} {U : Set ℂ} (hU : IsOpen U) (hu : IsHolomorphicOn J u U)
    (hi : IntegrableOn (fun z => σ.toFun (u z)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I]) U) :
    ENNReal.ofReal (σ.area u U) = FloerAnalysis.energy g U u := by
  have hpos : ∀ x v, 0 ≤ g.inner x v v := fun x v => by
    by_cases h : v = 0
    · simp [h]
    · exact (hg x v).symm ▸ (hJ x v h).le
  have key : ∀ z ∈ U, σ.toFun (u z) ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I] = 2⁻¹ *
      (g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)) +
        g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I)) := by
    intro z hz
    have he := hu.apply_one hz
    rw [mfderivWithin_of_isOpen hU hz] at he
    set a := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ) with ha
    rw [he, hg, hg, hJ2]
    have hsw : ∀ v w : TangentSpace 𝓘(ℝ, E) (u z),
        σ.toFun (u z) ![v, w] = -σ.toFun (u z) ![w, v] := fun v w => by
      have h := (σ.toFun (u z)).toAlternatingMap.map_swap ![w, v]
        (show (0 : Fin 2) ≠ 1 by decide)
      have e : (![w, v] : Fin 2 → TangentSpace 𝓘(ℝ, E) (u z)) ∘ Equiv.swap 0 1 = ![v, w] := by
        funext i; fin_cases i <;> rfl
      rw [e] at h
      exact h
    have hneg : σ.toFun (u z) ![J (u z) a, -a] = σ.toFun (u z) ![a, J (u z) a] := by
      rw [hsw a]
      have h := (σ.toFun (u z)).toAlternatingMap.map_update_neg ![J (u z) a, a] 1 a
      have e1 : Function.update ![J (u z) a, a] 1 (-a) = ![J (u z) a, -a] := by
        funext i; fin_cases i <;> simp
      have e2 : Function.update ![J (u z) a, a] 1 a = ![J (u z) a, a] := by
        funext i; fin_cases i <;> simp
      rw [e1, e2] at h
      exact h
    rw [hneg]
    ring
  unfold SymplecticForm.area FloerAnalysis.energy
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem hU.measurableSet fun z hz => le_of_le_of_eq
      (mul_nonneg (by norm_num) (add_nonneg (hpos _ _) (hpos _ _))) (key z hz).symm),
    ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
  rw [key z hz, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos]
  simp

/-- A holomorphic map of a connected open set without symplectic area is constant. -/
theorem eq_of_area_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (σ : SymplecticForm 𝓘(ℝ, E) M)
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ2 : ∀ x v, J x (J x v) = -v) (hJ : σ.IsTamed J)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x)
    (hg : ∀ x v, g.inner x v v = σ.toFun x ![v, J x v])
    {u : ℂ → M} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (hu : IsHolomorphicOn J u U)
    (hi : IntegrableOn (fun z => σ.toFun (u z)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I]) U)
    (h0 : σ.area u U = 0) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) : u z = u w :=
  FloerAnalysis.eq_of_energy_eq_zero (G := g) hU hc (hu.1.of_le (by simp))
    (by rw [← area_eq_energy σ J hJ2 hJ g hg hU hu hi, h0, ENNReal.ofReal_zero]) hz hw

end Energy

end JHolomorphic.Sanity

end
