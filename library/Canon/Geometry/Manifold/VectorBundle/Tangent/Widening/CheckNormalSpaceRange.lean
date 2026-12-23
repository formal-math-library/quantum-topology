import Canon.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.PSeries
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

namespace TangentNormalChecks

open Bundle Manifold
open scoped ContDiff Manifold

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)]

/-- When the model space `F` of `N` is finite-dimensional, the range `Df_x(T_xM)` of the
differential of any map `f : M → N` and the normal space `Df_x(T_xM)^⊥` are complementary
subspaces of `T_{f x}N`: they meet in `0` and together span `T_{f x}N`. No smoothness of `f` is
assumed.
Catalogue: ht-def-normal-bundle-of-an-immersion. -/
theorem isCompl_range_mfderiv_normalSpace [FiniteDimensional ℝ F] (f : M → N) (x : M) :
    IsCompl (LinearMap.range (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)))
      (normalSpace I J f x) := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  exact Submodule.isCompl_orthogonal _

end FiniteDimensional

section Diagonal

/-- For `a ∈ ℓ²` the sequence `(aₙ / (n + 1))ₙ` lies in `ℓ²`: each of its terms is at most the
corresponding term of `a` in absolute value. -/
theorem memℓp_div_succ (a : lp (fun _ : ℕ => ℝ) 2) :
    Memℓp (fun n : ℕ => a n / ((n : ℝ) + 1)) 2 :=
  (lp.memℓp a).mono' fun n => by
    rw [norm_div]
    exact div_le_self (norm_nonneg _)
      ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (Real.le_norm_self _))

/-- The map `a ↦ (aₙ / (n + 1))ₙ` of `ℓ²` is a continuous linear operator. -/
theorem exists_clm_div_succ :
    ∃ T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2,
      ⇑T = fun a : lp (fun _ : ℕ => ℝ) 2 =>
        (⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩ : lp (fun _ : ℕ => ℝ) 2) := by
  let L : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
    { toFun := fun a => ⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩
      map_add' := fun a b => lp.ext (funext fun n => by
        change (a + b : lp (fun _ : ℕ => ℝ) 2) n / ((n : ℝ) + 1) =
          a n / ((n : ℝ) + 1) + b n / ((n : ℝ) + 1)
        rw [lp.coeFn_add, Pi.add_apply, add_div])
      map_smul' := fun c a => lp.ext (funext fun n => by simp [mul_div_assoc]) }
  refine ⟨L.mkContinuous 1 fun a => ?_, rfl⟩
  rw [one_mul]
  refine lp.norm_mono two_ne_zero fun n => ?_
  change ‖a n / ((n : ℝ) + 1)‖ ≤ ‖a n‖
  rw [norm_div]
  exact div_le_self (norm_nonneg _)
    ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (Real.le_norm_self _))

/-- The diagonal operator `a ↦ (aₙ / (n + 1))ₙ` of `ℓ²`, for the model `𝓘(ℝ, ℓ²)` on both
sides, is a smooth immersion: it is smooth, and its differential at every point (the operator
itself) is injective.
Catalogue: ht-def-normal-bundle-of-an-immersion. -/
theorem isSmoothImmersion_div_succ :
    IsSmoothImmersion 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2)
      (fun a : lp (fun _ : ℕ => ℝ) 2 =>
        (⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩ : lp (fun _ : ℕ => ℝ) 2)) := by
  obtain ⟨T, hT⟩ := exists_clm_div_succ
  rw [← hT]
  have hinj : Function.Injective T := by
    intro a b hab
    refine lp.ext (funext fun n => ?_)
    have hn : a n / ((n : ℝ) + 1) = b n / ((n : ℝ) + 1) := by
      have h := congrArg (fun v : lp (fun _ : ℕ => ℝ) 2 => v n) hab
      rw [hT] at h
      exact h
    exact (div_left_inj' (Nat.cast_add_one_ne_zero n)).1 hn
  refine ⟨T.contMDiff, fun x => ?_⟩
  rw [T.mfderiv_eq (x := x)]
  exact hinj

/-- The normal space of the diagonal operator `a ↦ (aₙ / (n + 1))ₙ` of `ℓ²`, for the standard
inner product on each tangent space, is `0` at every point: a vector orthogonal to the range is
orthogonal to each `(1/(n + 1)) eₙ`, so all its coordinates vanish. The range is not all of
`ℓ²`, so the normal space is not a complement of it.
Catalogue: ht-def-normal-bundle-of-an-immersion. -/
theorem normalSpace_div_succ_eq_bot (x : lp (fun _ : ℕ => ℝ) 2) :
    normalSpace 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2)
      (fun a : lp (fun _ : ℕ => ℝ) 2 =>
        (⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩ : lp (fun _ : ℕ => ℝ) 2)) x =
      ⊥ := by
  obtain ⟨T, hT⟩ := exists_clm_div_succ
  rw [← hT]
  unfold normalSpace Bundle.orthogonalComplement
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  rw [Submodule.mem_orthogonal] at hv
  refine lp.ext (funext fun n => ?_)
  have hs : T (lp.single (E := fun _ : ℕ => ℝ) 2 n 1) =
      lp.single (E := fun _ : ℕ => ℝ) 2 n (1 / ((n : ℝ) + 1)) := by
    rw [hT]
    refine lp.ext (funext fun m => ?_)
    change lp.single (E := fun _ : ℕ => ℝ) 2 n 1 m / ((m : ℝ) + 1) =
      lp.single (E := fun _ : ℕ => ℝ) 2 n (1 / ((n : ℝ) + 1)) m
    rw [lp.single_apply, lp.single_apply]
    rcases eq_or_ne m n with rfl | hmn
    · simp
    · simp [Pi.single_eq_of_ne hmn]
  have hmem : (lp.single (E := fun _ : ℕ => ℝ) 2 n (1 / ((n : ℝ) + 1)) :
      TangentSpace 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) (T x)) ∈
      LinearMap.range (mfderiv 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) T x :
        TangentSpace 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) x →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) (T x)) := by
    refine ⟨(lp.single (E := fun _ : ℕ => ℝ) 2 n 1 : lp (fun _ : ℕ => ℝ) 2), ?_⟩
    exact (congrArg (fun L => L (lp.single (E := fun _ : ℕ => ℝ) 2 n 1))
      (T.mfderiv_eq (x := x))).trans hs
  let w : lp (fun _ : ℕ => ℝ) 2 := v
  have h' : inner ℝ (lp.single (E := fun _ : ℕ => ℝ) 2 n (1 / ((n : ℝ) + 1))) w = 0 :=
    hv _ hmem
  rw [lp.inner_single_left] at h'
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  change w n = 0
  simp only [RCLike.inner_apply, conj_trivial] at h'
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact h0
  · exact absurd h0 hpos.ne'

/-- The sequence `(1 / (n + 1))ₙ` lies in `ℓ²`: the series `∑ 1 / (n + 1)²` converges. -/
theorem memℓp_one_div_succ : Memℓp (fun n : ℕ => 1 / ((n : ℝ) + 1)) 2 := by
  refine memℓp_gen ?_
  have h : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr fun n => ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (by positivity)]
  push_cast
  exact (one_div_pow _ _).symm

/-- The sequence `(1 / (n + 1))ₙ ∈ ℓ²` is not of the form `(aₙ / (n + 1))ₙ` with `a ∈ ℓ²`: such
an `a` would be the constant sequence `1`, whose terms do not tend to `0`. -/
theorem div_succ_ne_one_div_succ (a : lp (fun _ : ℕ => ℝ) 2) :
    (⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩ : lp (fun _ : ℕ => ℝ) 2) ≠
      ⟨fun n : ℕ => 1 / ((n : ℝ) + 1), memℓp_one_div_succ⟩ := by
  intro h
  have ha : ∀ n : ℕ, a n = 1 := fun n => by
    have hn := congrArg (fun v : lp (fun _ : ℕ => ℝ) 2 => v n) h
    exact (div_left_inj' (Nat.cast_add_one_ne_zero n)).1 hn
  have hs := (lp.memℓp a).summable (by norm_num)
  have ht := hs.tendsto_atTop_zero
  simp only [ha, norm_one, Real.one_rpow] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The operator `a ↦ (aₙ / (n + 1))ₙ` sends `c eᵢ` to `(c / (i + 1)) eᵢ`. -/
theorem div_succ_single (i : ℕ) (c : ℝ) :
    (⟨fun n : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 i c n / ((n : ℝ) + 1),
        memℓp_div_succ (lp.single 2 i c)⟩ : lp (fun _ : ℕ => ℝ) 2) =
      lp.single 2 i (c / ((i : ℝ) + 1)) := by
  refine lp.ext (funext fun m => ?_)
  change lp.single (E := fun _ : ℕ => ℝ) 2 i c m / ((m : ℝ) + 1) =
    lp.single (E := fun _ : ℕ => ℝ) 2 i (c / ((i : ℝ) + 1)) m
  rw [lp.single_apply, lp.single_apply]
  rcases eq_or_ne m i with rfl | hmi
  · simp
  · simp [Pi.single_eq_of_ne hmi]

/-- The range of the diagonal operator `a ↦ (aₙ / (n + 1))ₙ` is dense in `ℓ²`: it contains every
`c eᵢ`, hence every finitely supported sequence.
Catalogue: ht-def-normal-bundle-of-an-immersion. -/
theorem dense_range_div_succ :
    Dense (Set.range (fun a : lp (fun _ : ℕ => ℝ) 2 =>
      (⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩ : lp (fun _ : ℕ => ℝ) 2))) := by
  obtain ⟨T, hT⟩ := exists_clm_div_succ
  rw [← hT]
  intro f
  have hsum := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) ENNReal.ofNat_ne_top f
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
  have hK : ∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (f i) ∈
      LinearMap.range (T : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
    refine Submodule.sum_mem _ fun i _ => ⟨lp.single 2 i (f i * ((i : ℝ) + 1)), ?_⟩
    rw [ContinuousLinearMap.coe_coe, hT]
    refine (div_succ_single i _).trans ?_
    rw [mul_div_cancel_right₀ _ (Nat.cast_add_one_ne_zero i)]
  obtain ⟨b, hb⟩ := hK
  exact ⟨b, hb⟩

/-- The range of the diagonal operator `a ↦ (aₙ / (n + 1))ₙ` is not closed in `ℓ²`: it is dense,
and it misses `(1 / (n + 1))ₙ`.
Catalogue: ht-def-normal-bundle-of-an-immersion. -/
theorem not_isClosed_range_div_succ :
    ¬ IsClosed (Set.range (fun a : lp (fun _ : ℕ => ℝ) 2 =>
      (⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩ : lp (fun _ : ℕ => ℝ) 2))) := by
  intro hc
  have hu := dense_range_div_succ
    (⟨fun n : ℕ => 1 / ((n : ℝ) + 1), memℓp_one_div_succ⟩ : lp (fun _ : ℕ => ℝ) 2)
  rw [hc.closure_eq] at hu
  obtain ⟨a, ha⟩ := hu
  exact div_succ_ne_one_div_succ a ha

/-- Over `ℓ²` the range of the differential of the diagonal operator `a ↦ (aₙ / (n + 1))ₙ` and
its normal space are not complementary at any point: the normal space is `0` and the range is
not all of `ℓ²`. So finite dimension cannot be dropped from `isCompl_range_mfderiv_normalSpace`.
Catalogue: ht-def-normal-bundle-of-an-immersion. -/
theorem not_isCompl_range_mfderiv_normalSpace_div_succ (x : lp (fun _ : ℕ => ℝ) 2) :
    ¬ IsCompl (LinearMap.range (mfderiv 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2)
        (fun a : lp (fun _ : ℕ => ℝ) 2 =>
          (⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩ : lp (fun _ : ℕ => ℝ) 2)) x :
        TangentSpace 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2)
          (⟨fun n : ℕ => x n / ((n : ℝ) + 1), memℓp_div_succ x⟩ : lp (fun _ : ℕ => ℝ) 2)))
      (normalSpace 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2) 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 2)
        (fun a : lp (fun _ : ℕ => ℝ) 2 =>
          (⟨fun n : ℕ => a n / ((n : ℝ) + 1), memℓp_div_succ a⟩ : lp (fun _ : ℕ => ℝ) 2)) x) := by
  intro h
  rw [normalSpace_div_succ_eq_bot] at h
  have htop := h.sup_eq_top
  rw [sup_bot_eq] at htop
  obtain ⟨T, hT⟩ := exists_clm_div_succ
  rw [← hT] at htop
  obtain ⟨a, ha⟩ := (Submodule.eq_top_iff'.1 htop)
    (⟨fun n : ℕ => 1 / ((n : ℝ) + 1), memℓp_one_div_succ⟩ : lp (fun _ : ℕ => ℝ) 2)
  have hTa : T a = ⟨fun n : ℕ => 1 / ((n : ℝ) + 1), memℓp_one_div_succ⟩ :=
    (congrArg (fun L => L a) (T.mfderiv_eq (x := x))).symm.trans ha
  rw [hT] at hTa
  exact div_succ_ne_one_div_succ a hTa

end Diagonal

end TangentNormalChecks
