/-
Tests for the spectral flow of a path of bounded self-adjoint operators on a real or complex
Hilbert space.
-/
import Canon.Analysis.InnerProductSpace.PhillipsFlow
import Canon.Analysis.InnerProductSpace.PhillipsFlow.SanityPaths
import Canon.Lemmas.Analysis.ScalarOperator
import Canon.Lemmas.Analysis.SpectralFlowConcat
import Canon.Lemmas.SpectralFlow.Phillips
import Canon.Lemmas.SpectralFlow.RestrictScalars

/-!
# Tests for `ContinuousLinearMap.IsSpectralFlow`

* Scalar paths.  For a continuous real function `c` on `[0, 1]`, the path `c t • 1` on a nonzero
  finite-dimensional Hilbert space over `𝕜 = ℝ` or `ℂ` has exactly one spectral flow, whatever
  the subdivision: the dimension over `𝕜` times `[c 1 ≥ 0] - [c 0 ≥ 0]`.  On `ℂ`, a complex
  Hilbert space of dimension one: the eigenvalue `2t - 1` crosses zero upwards, flow `1` (not
  `2`, the real dimension); `1 - 2t` gives `-1`; `t - 1` reaches zero at the end and is counted,
  flow `1`; `t` starts at zero and is counted at both ends, flow `0`; `4t - 2` leaves every
  window it starts in, flow `1`.  On `ℂ²` the crossing has flow `2`: multiplicity counts.
* Uniqueness.  A path has at most one spectral flow, whatever the path: the sum does not depend
  on the subdivision nor on the levels (`IsSpectralFlow.unique`).  So, if one level has a window
  all along the path, the spectral flow is the change of the count between the two ends.
* The twin.  `SpectralFlow.IsSpectralFlow` is the spectral flow of a family of partially
  defined operators in a vector space over `𝕜`, with multiplicities over `𝕜`.  If `n` is the
  spectral flow of a path over `𝕜`, the family of its operators has the spectral flow `n` there
  and no other: the levels of a subdivision with windows are gap levels.  The real-linear
  operators underlying the path have the spectral flow `[𝕜 : ℝ] * n`.
* Real scalars.  On a real Hilbert space the levels, the spectrum and the eigenvalues are plain
  reals: a window and the count unfold to statements without coercions.
* Infinite dimensions.  On `ℓ²(ℕ)` the path that is `2t - 1` on a line and `3` on its orthogonal
  complement has spectral flow `1` and no other, with one piece of level `2`.  On `ℓ²(ℤ)` the
  path of diagonal operators with the eigenvalues `b (m + t - 1/2)`, `m ∈ ℤ`, where
  `b x = x / (1 + |x|)`, has spectral flow `1` and no other: infinitely many eigenvalues,
  accumulating at `±1`, of which one crosses zero; four pieces with the levels `b (1/8)`,
  `b (1/2)`, `b (1/2)`, `b (1/8)` carry it.
* Fredholm.  Every operator of a path with a spectral flow has a finite-dimensional kernel,
  and zero is isolated in its spectrum.  The zero path of an infinite-dimensional space has no
  spectral flow.
* Constant paths have spectral flow zero, and the path run backwards has the opposite
  spectral flow.
* Concatenation.  If a path from `x` to `y` has spectral flow `n` and a path from `y` to `z`
  has spectral flow `m`, their concatenation has spectral flow `n + m` and no other; a path
  followed by itself run backwards has spectral flow zero.
* What fails: a path that jumps over zero has no spectral flow, nor has a constant path at an
  operator that is not self-adjoint.
-/

namespace ContinuousLinearMap

open Set Module

section Scalar

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]

/-- The number of eigenvalues in `[0, a)` of a real multiple `r • 1` of the identity is the
dimension of the space if `0 ≤ r < a`, and zero otherwise. -/
theorem IsSpectralFlow.count_ofReal_smul_one (r a : ℝ) :
    IsSpectralFlow.count ((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) a =
      if r ∈ Ico 0 a then finrank 𝕜 𝓗 else 0 := by
  unfold IsSpectralFlow.count
  split_ifs with h
  · rw [iSup_eigenspace_ofReal_smul_one_of_mem h, finrank_top]
  · rw [iSup_eigenspace_ofReal_smul_one_of_notMem h, finrank_bot]

/-- A real `a` is a level with a window for `r • 1` on a nonzero finite-dimensional space
exactly when `r` is neither `a` nor `-a`. -/
theorem IsSpectralFlow.isWindow_ofReal_smul_one_iff [Nontrivial 𝓗] [FiniteDimensional 𝕜 𝓗]
    (r a : ℝ) :
    IsSpectralFlow.IsWindow ((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) a ↔ r ≠ a ∧ r ≠ -a := by
  unfold IsSpectralFlow.IsWindow
  simp only [spectrum_smul_one, mem_singleton_iff, RCLike.ofReal_inj]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, fun h => h2 h.symm,
      (finite_singleton r).subset fun μ hμ => hμ.2, fun _ _ => inferInstance⟩

/-- **Scalar paths, any subdivision.**  The path `c t • 1` on a nonzero finite-dimensional
Hilbert space over `𝕜`, for a continuous real function `c`, has exactly one spectral flow: the
dimension over `𝕜` times the net number `[c 1 ≥ 0] - [c 0 ≥ 0]` of passages from negative to
non-negative values.  Every subdivision with windows gives this sum, and one exists. -/
theorem isSpectralFlow_ofReal_smul_one_iff [CompleteSpace 𝓗] [Nontrivial 𝓗]
    [FiniteDimensional 𝕜 𝓗]
    {c : unitInterval → ℝ} (hc : Continuous c) (n : ℤ) :
    IsSpectralFlow (fun t => ((c t : ℝ) : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) n ↔
      n = finrank 𝕜 𝓗 * ((if 0 ≤ c 1 then 1 else 0) - (if 0 ≤ c 0 then 1 else 0)) := by
  have hI : ∀ (u a : ℝ), 0 < a → (IsSpectralFlow.count ((u : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) a : ℤ) =
      finrank 𝕜 𝓗 * ((if 0 ≤ u then 1 else 0) - (if a ≤ u then 1 else 0)) := by
    intro u a ha
    rw [IsSpectralFlow.count_ofReal_smul_one]
    rcases lt_or_ge u 0 with h | h
    · rw [if_neg fun hu => (not_le.2 h) hu.1, if_neg (not_le.2 h),
        if_neg (not_le.2 (by linarith))]
      simp
    · rcases lt_or_ge u a with h' | h'
      · rw [if_pos ⟨h, h'⟩, if_pos h, if_neg (not_le.2 h')]
        simp
      · rw [if_neg fun hu => (not_le.2 hu.2) h', if_pos h, if_pos h']
        simp
  constructor
  · rintro ⟨-, -, k, t, a, ht0, ht1, hmono, hwin, rfl⟩
    have key : ∀ i : Fin k,
        ((IsSpectralFlow.count (((c (t i.succ) : ℝ) : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) (a i) : ℤ) -
          IsSpectralFlow.count (((c (t i.castSucc) : ℝ) : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) (a i)) =
        finrank 𝕜 𝓗 * (if 0 ≤ c (t i.succ) then 1 else 0) -
          finrank 𝕜 𝓗 * (if 0 ≤ c (t i.castSucc) then 1 else 0) := by
      intro i
      have hne : ∀ s ∈ Icc (t i.castSucc) (t i.succ), c s ≠ a i := fun s hs =>
        ((IsSpectralFlow.isWindow_ofReal_smul_one_iff _ _).1 ((hwin i).2 s hs)).1
      have hiff := SpectralFlowSanity.le_iff_le_of_forall_ne hc
        (hmono (Fin.castSucc_le_succ i)) hne
      rw [hI _ _ (hwin i).1, hI _ _ (hwin i).1]
      simp only [hiff]
      ring
    rw [Finset.sum_congr rfl fun i _ => key i,
      SpectralFlowSanity.sum_fin_succ_sub_castSucc k
        (fun j => (finrank 𝕜 𝓗 : ℤ) * (if 0 ≤ c (t j) then 1 else 0)), ht1, ht0]
    ring
  · rintro rfl
    obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ s, |c s| < A := by
      obtain ⟨C, hC⟩ := (isCompact_range (continuous_abs.comp hc)).bddAbove
      exact ⟨C + 1, fun s => lt_of_le_of_lt (hC ⟨s, rfl⟩) (lt_add_one C)⟩
    have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg _) (hA 0)
    refine ⟨(show Continuous fun t => ((c t : ℝ) : 𝕜) from
        RCLike.continuous_ofReal.comp hc).smul continuous_const,
      fun t => isSelfAdjoint_ofReal_smul_one _, 1, ![0, 1], fun _ => A, rfl, rfl, ?_,
      fun i => ⟨hA0, fun s _ => ?_⟩, ?_⟩
    · exact Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact unitInterval.le_one'
    · rw [IsSpectralFlow.isWindow_ofReal_smul_one_iff]
      have := abs_lt.1 (hA s)
      exact ⟨by linarith, by linarith⟩
    · have h0 := abs_lt.1 (hA 0)
      have h1 := abs_lt.1 (hA 1)
      rw [Fin.sum_univ_one]
      change _ = ((IsSpectralFlow.count (((c 1 : ℝ) : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) A : ℤ) -
        IsSpectralFlow.count (((c 0 : ℝ) : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) A)
      rw [hI _ _ hA0, hI _ _ hA0, if_neg (not_le.2 h1.2), if_neg (not_le.2 h0.2)]
      ring

end Scalar


section Oracles

/-- **Crossing.**  On the complex Hilbert space `ℂ` the path `(2t - 1) • 1`, whose eigenvalue
runs from `-1` through zero to `1`, has spectral flow `1`: the multiplicity is the dimension
over `ℂ`. -/
theorem isSpectralFlow_crossing_iff (n : ℤ) :
    IsSpectralFlow (fun t : unitInterval => ((2 * (t : ℝ) - 1 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) n ↔
      n = 1 := by
  refine (isSpectralFlow_ofReal_smul_one_iff (𝕜 := ℂ) (𝓗 := ℂ)
    (c := fun t => 2 * (t : ℝ) - 1) (by fun_prop) n).trans ?_
  norm_num

/-- **Opposite crossing.**  The path `(1 - 2t) • 1` on `ℂ` has spectral flow `-1`. -/
theorem isSpectralFlow_reverse_iff (n : ℤ) :
    IsSpectralFlow (fun t : unitInterval => ((1 - 2 * (t : ℝ) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) n ↔
      n = -1 := by
  refine (isSpectralFlow_ofReal_smul_one_iff (𝕜 := ℂ) (𝓗 := ℂ)
    (c := fun t => 1 - 2 * (t : ℝ)) (by fun_prop) n).trans ?_
  norm_num

/-- **Zero at the end.**  The path `(t - 1) • 1` on `ℂ`, whose eigenvalue reaches zero at
`t = 1`, has spectral flow `1`: the eigenvalue zero counts as non-negative. -/
theorem isSpectralFlow_sub_one_iff (n : ℤ) :
    IsSpectralFlow (fun t : unitInterval => (((t : ℝ) - 1 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) n ↔
      n = 1 := by
  refine (isSpectralFlow_ofReal_smul_one_iff (𝕜 := ℂ) (𝓗 := ℂ)
    (c := fun t => (t : ℝ) - 1) (by fun_prop) n).trans ?_
  norm_num

/-- **Zero at the start.**  The path `t • 1` on `ℂ`, whose eigenvalue starts at zero, has
spectral flow `0`: the eigenvalue is counted at both ends. -/
theorem isSpectralFlow_id_iff (n : ℤ) :
    IsSpectralFlow (fun t : unitInterval => ((t : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) n ↔ n = 0 := by
  refine (isSpectralFlow_ofReal_smul_one_iff (𝕜 := ℂ) (𝓗 := ℂ)
    (c := fun t => (t : ℝ)) (by fun_prop) n).trans ?_
  norm_num

/-- **Leaving the window.**  The path `(4t - 2) • 1` on `ℂ` has spectral flow `1`, though the
level `1` is out of the spectrum at both ends and no eigenvalue is in `[0, 1)` there: the
level has to stay out of the spectrum all along a piece. -/
theorem isSpectralFlow_far_crossing_iff (n : ℤ) :
    IsSpectralFlow (fun t : unitInterval => ((4 * (t : ℝ) - 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) n ↔
      n = 1 := by
  refine (isSpectralFlow_ofReal_smul_one_iff (𝕜 := ℂ) (𝓗 := ℂ)
    (c := fun t => 4 * (t : ℝ) - 2) (by fun_prop) n).trans ?_
  norm_num

/-- **Multiplicity.**  On `ℂ²` the path `(2t - 1) • 1` has spectral flow `2`: the eigenvalue
that crosses zero has multiplicity two. -/
theorem isSpectralFlow_plane_iff (n : ℤ) :
    IsSpectralFlow (fun t : unitInterval => ((2 * (t : ℝ) - 1 : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) n ↔ n = 2 := by
  refine (isSpectralFlow_ofReal_smul_one_iff (𝕜 := ℂ) (𝓗 := EuclideanSpace ℂ (Fin 2))
    (c := fun t => 2 * (t : ℝ) - 1) (by fun_prop) n).trans ?_
  norm_num

end Oracles

section Real

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

omit [CompleteSpace 𝓗] in
/-- **Real scalars.**  Over the reals the count of `T` at the level `a` is the dimension of the
span of the eigenspaces of `T` for the reals of `[0, a)`. -/
theorem IsSpectralFlow.count_real (T : 𝓗 →L[ℝ] 𝓗) (a : ℝ) :
    IsSpectralFlow.count T a =
      finrank ℝ ↥(⨆ μ ∈ Ico 0 a, Module.End.eigenspace (T : Module.End ℝ 𝓗) μ) :=
  rfl

omit [CompleteSpace 𝓗] in
/-- **Real scalars.**  Over the reals `a` is a level with a window for `T` exactly when `a` and
`-a` are out of the spectrum of `T`, the spectrum meets `[-a, a]` in a finite set, and the
eigenspaces for the reals of `[-a, a]` are finite-dimensional. -/
theorem IsSpectralFlow.isWindow_real_iff (T : 𝓗 →L[ℝ] 𝓗) (a : ℝ) :
    IsSpectralFlow.IsWindow T a ↔
      a ∉ spectrum ℝ T ∧ -a ∉ spectrum ℝ T ∧ (spectrum ℝ T ∩ Icc (-a) a).Finite ∧
        ∀ μ ∈ Icc (-a) a, FiniteDimensional ℝ (Module.End.eigenspace (T : Module.End ℝ 𝓗) μ) := by
  have : {μ : ℝ | μ ∈ Icc (-a) a ∧ μ ∈ spectrum ℝ T} = spectrum ℝ T ∩ Icc (-a) a := by
    ext μ
    exact and_comm
  unfold IsSpectralFlow.IsWindow
  simp only [RCLike.ofReal_real_eq_id, id, this]

end Real

section Twin

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

omit [CompleteSpace 𝓗] in
/-- For a level `a` with a window for `T`, the number of eigenvalues of `T` in `[0, a]` in the
sense of `SpectralFlow.eigenCount` is the count of `T` in `[0, a)`. -/
theorem IsSpectralFlow.IsWindow.eigenCount_eq {T : 𝓗 →L[𝕜] 𝓗} {a : ℝ}
    (h : IsSpectralFlow.IsWindow T a) :
    SpectralFlow.eigenCount ((T : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) (Icc 0 a) =
      IsSpectralFlow.count T a :=
  h.eigenCount_Icc

/-- The level of a piece of a subdivision with windows is a gap level of the path over the
piece. -/
theorem IsSpectralFlow.isGapLevel {B : unitInterval → 𝓗 →L[𝕜] 𝓗} (hB : Continuous B)
    (hsa : ∀ t, IsSelfAdjoint (B t)) {u v : unitInterval} {a : ℝ} (ha : 0 < a)
    (hw : ∀ s ∈ Icc u v, IsSpectralFlow.IsWindow (B s) a) :
    SpectralFlow.IsGapLevel (fun s : ℝ =>
      (B (projIcc 0 1 zero_le_one s) : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) u v a :=
  IsSpectralFlow.isGapLevel_projIcc hB hsa ha hw

/-- **The twin.**  If `n` is the spectral flow of a path `B` of bounded self-adjoint operators
on a Hilbert space over `𝕜`, then `n` is the spectral flow over `[0, 1]` of the family of the
`B t` in the sense of `SpectralFlow.IsSpectralFlow`, whose multiplicities are dimensions over
`𝕜` as well. -/
theorem IsSpectralFlow.isSpectralFlow_toPMap {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n : ℤ}
    (h : IsSpectralFlow B n) :
    SpectralFlow.IsSpectralFlow (fun s : ℝ =>
      (B (projIcc 0 1 zero_le_one s) : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) 0 1 n :=
  h.isSpectralFlow_projIcc

/-- **The underlying real family.**  If `n` is the spectral flow of a path `B` of bounded
self-adjoint operators on a Hilbert space over `𝕜`, then the family of the real-linear
operators underlying the `B t` has the spectral flow `[𝕜 : ℝ] * n` over `[0, 1]` in the sense of
`SpectralFlow.IsSpectralFlow`: there the multiplicities are real dimensions. -/
theorem IsSpectralFlow.isSpectralFlow_restrictScalars [Module ℝ 𝓗] [IsScalarTower ℝ 𝕜 𝓗]
    {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n : ℤ} (h : IsSpectralFlow B n) :
    SpectralFlow.IsSpectralFlow (fun s : ℝ =>
        ((B (projIcc 0 1 zero_le_one s) : 𝓗 →ₗ[𝕜] 𝓗).restrictScalars ℝ).toPMap ⊤) 0 1
      (finrank ℝ 𝕜 * n) :=
  (SpectralFlow.isSpectralFlow_restrictScalars_iff
    (fun s : ℝ => (B (projIcc 0 1 zero_le_one s) : 𝓗 →ₗ[𝕜] 𝓗)) 0 1 n).mpr h.isSpectralFlow_toPMap

end Twin

section Unique

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

/-- **Uniqueness.**  A path has at most one spectral flow: the sum does not depend on the
subdivision and the levels. -/
theorem IsSpectralFlow.unique {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n m : ℤ}
    (hn : IsSpectralFlow B n) (hm : IsSpectralFlow B m) : n = m :=
  hn.isSpectralFlow_toPMap.unique hm.isSpectralFlow_toPMap

/-- For a path with a spectral flow, the integers that `SpectralFlow.IsSpectralFlow` gives to
the family of its operators over `[0, 1]` are its spectral flows: the two notions agree on the
paths of bounded self-adjoint operators with windows. -/
theorem IsSpectralFlow.isSpectralFlow_toPMap_iff {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {m : ℤ}
    (h : IsSpectralFlow B m) (n : ℤ) :
    SpectralFlow.IsSpectralFlow (fun s : ℝ =>
      (B (projIcc 0 1 zero_le_one s) : 𝓗 →ₗ[𝕜] 𝓗).toPMap ⊤) 0 1 n ↔ IsSpectralFlow B n :=
  ⟨fun hn => hn.unique h.isSpectralFlow_toPMap ▸ h, fun hn => hn.isSpectralFlow_toPMap⟩

end Unique

section Infinite

open SpectralFlowTerms

/-- **Infinite dimensions.**  The path on `ℓ²(ℕ)` which is `2t - 1` on a line and `3` on its
orthogonal complement has spectral flow `1` and no other: one piece with the level `2`, which
keeps the eigenvalue `3` of infinite multiplicity out of the window. -/
theorem isSpectralFlow_l2Path_iff (n : ℤ) : IsSpectralFlow l2Path n ↔ n = 1 := by
  have key : IsSpectralFlow l2Path 1 := by
    refine ⟨continuous_l2Path, isSelfAdjoint_l2Path, 1, ![0, 1], fun _ => 2, rfl, rfl, ?_,
      fun i => ⟨two_pos, fun s _ => (IsSpectralFlow.isWindow_real_iff _ _).2 (l2Path_window s)⟩,
      ?_⟩
    · exact Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact unitInterval.le_one'
    · rw [Fin.sum_univ_one]
      change (1 : ℤ) = (IsSpectralFlow.count (l2Path 1) 2 : ℤ) - IsSpectralFlow.count (l2Path 0) 2
      rw [IsSpectralFlow.count_real, IsSpectralFlow.count_real,
        finrank_iSup_eigenspace_l2Path_one, finrank_iSup_eigenspace_l2Path_zero]
      norm_num
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

/-- **Infinite dimensions.**  The path of the diagonal operators on `ℓ²(ℤ)` with the
eigenvalues `b (m + t - 1/2)`, `m ∈ ℤ`, where `b x = x / (1 + |x|)`, has spectral flow `1` and
no other: infinitely many eigenvalues, accumulating at `±1`, of which one crosses zero.  The
subdivision `0 ≤ 1/4 ≤ 1/2 ≤ 3/4 ≤ 1` with the levels `b (1/8)`, `b (1/2)`, `b (1/2)`, `b (1/8)`
has windows, and its sum is `0 + 1 + 0 + 0`. -/
theorem isSpectralFlow_circlePath_iff (n : ℤ) : IsSpectralFlow circlePath n ↔ n = 1 := by
  have key : IsSpectralFlow circlePath 1 :=
    ⟨continuous_circlePath, isSelfAdjoint_circlePath, 4, circleTimes, fun i => bt (circleX i),
      rfl, rfl, monotone_circleTimes,
      fun i => ⟨bt_circleX_pos i,
        fun s hs => (IsSpectralFlow.isWindow_real_iff _ _).2 (circlePath_window i s hs)⟩,
      by simp only [IsSpectralFlow.count_real]; exact sum_circlePath.symm⟩
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

end Infinite

section General

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

/-- The pieces of a subdivision cover `[0, 1]`. -/
theorem exists_mem_Icc_of_subdivision {k : ℕ} {t : Fin (k + 1) → unitInterval} (ht0 : t 0 = 0)
    (ht1 : t (Fin.last k) = 1) (s : unitInterval) :
    ∃ i : Fin k, s ∈ Icc (t i.castSucc) (t i.succ) := by
  have hk : k ≠ 0 := by
    rintro rfl
    have h : (0 : unitInterval) = 1 := ht0.symm.trans ht1
    exact zero_ne_one h
  have key : ∀ j : Fin (k + 1), s ≤ t j →
      s ≤ t 0 ∨ ∃ i : Fin k, s ∈ Icc (t i.castSucc) (t i.succ) := by
    intro j
    induction j using Fin.induction with
    | zero => exact fun h => Or.inl h
    | succ j ih =>
      intro h
      rcases le_or_gt s (t j.castSucc) with h' | h'
      · exact ih h'
      · exact Or.inr ⟨j, h'.le, h⟩
  rcases key (Fin.last k) (ht1 ▸ unitInterval.le_one') with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine ⟨0, ?_, ?_⟩
    · rw [Fin.castSucc_zero]
      exact ht0 ▸ unitInterval.nonneg'
    · exact (h.trans (ht0 ▸ le_rfl)).trans unitInterval.nonneg'
  · exact h

/-- Every operator of a path with a spectral flow has a level with a window. -/
theorem IsSpectralFlow.exists_isWindow {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n : ℤ}
    (h : IsSpectralFlow B n) (s : unitInterval) :
    ∃ a : ℝ, 0 < a ∧ IsSpectralFlow.IsWindow (B s) a := by
  obtain ⟨-, -, k, t, a, ht0, ht1, -, hwin, -⟩ := h
  obtain ⟨i, hi⟩ := exists_mem_Icc_of_subdivision ht0 ht1 s
  exact ⟨a i, (hwin i).1, (hwin i).2 s hi⟩

/-- **Fredholm.**  Every operator of a path with a spectral flow has a finite-dimensional
kernel. -/
theorem IsSpectralFlow.finiteDimensional_ker {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n : ℤ}
    (h : IsSpectralFlow B n) (s : unitInterval) :
    FiniteDimensional 𝕜 (LinearMap.ker (B s : 𝓗 →ₗ[𝕜] 𝓗)) := by
  obtain ⟨a, ha, -, -, -, hfd⟩ := h.exists_isWindow s
  have := hfd 0 ⟨by linarith, ha.le⟩
  rwa [RCLike.ofReal_zero, Module.End.eigenspace_zero] at this

/-- **Fredholm.**  Zero is not a limit of other points of the spectrum of an operator of a path
with a spectral flow. -/
theorem IsSpectralFlow.exists_forall_mem_spectrum {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n : ℤ}
    (h : IsSpectralFlow B n) (s : unitInterval) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ : ℝ, (μ : 𝕜) ∈ spectrum 𝕜 (B s) → |μ| < ε → μ = 0 := by
  obtain ⟨a, ha, -, -, hfin, -⟩ := h.exists_isWindow s
  have hcl : IsClosed ({μ : ℝ | μ ∈ Icc (-a) a ∧ (μ : 𝕜) ∈ spectrum 𝕜 (B s)} \ {0}) :=
    (hfin.subset sdiff_subset).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 fun h => h.2 rfl
  refine ⟨min ε a, lt_min hε ha, fun μ hμ hlt => ?_⟩
  by_contra hμ0
  have hμa := abs_lt.1 (hlt.trans_le (min_le_right _ _))
  exact hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hlt.trans_le (min_le_left _ _)) ⟨⟨⟨hμa.1.le, hμa.2.le⟩, hμ⟩, hμ0⟩

/-- A constant path has no spectral flow but zero. -/
theorem IsSpectralFlow.eq_zero_of_const {T : 𝓗 →L[𝕜] 𝓗} {n : ℤ}
    (h : IsSpectralFlow (fun _ : unitInterval => T) n) : n = 0 := by
  obtain ⟨-, -, k, t, a, -, -, -, -, rfl⟩ := h
  simp

/-- The constant path at a self-adjoint operator with a window has spectral flow zero. -/
theorem isSpectralFlow_const {T : 𝓗 →L[𝕜] 𝓗} (hT : IsSelfAdjoint T) {a : ℝ} (ha : 0 < a)
    (hw : IsSpectralFlow.IsWindow T a) : IsSpectralFlow (fun _ : unitInterval => T) 0 :=
  ⟨continuous_const, fun _ => hT, 1, ![0, 1], fun _ => a, rfl, rfl,
    Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact unitInterval.le_one',
    fun _ => ⟨ha, fun _ _ => hw⟩, by simp⟩

/-- **One level.**  If one level `a > 0` has a window all along a path with a spectral flow,
the spectral flow is the number of eigenvalues in `[0, a)` at the end minus their number at the
start. -/
theorem IsSpectralFlow.eq_of_isWindow {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n : ℤ}
    (h : IsSpectralFlow B n) {a : ℝ} (ha : 0 < a) (hw : ∀ s, IsSpectralFlow.IsWindow (B s) a) :
    n = (IsSpectralFlow.count (B 1) a : ℤ) - IsSpectralFlow.count (B 0) a :=
  h.unique ⟨h.1, h.2.1, 1, ![0, 1], fun _ => a, rfl, rfl,
    Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact unitInterval.le_one',
    fun _ => ⟨ha, fun s _ => hw s⟩, by rw [Fin.sum_univ_one]; rfl⟩

/-- The constant path at the identity of a nonzero Hilbert space, of any dimension, has
spectral flow zero. -/
theorem isSpectralFlow_const_one_iff [Nontrivial 𝓗] (n : ℤ) :
    IsSpectralFlow (fun _ : unitInterval => (1 : 𝓗 →L[𝕜] 𝓗)) n ↔ n = 0 := by
  refine ⟨IsSpectralFlow.eq_zero_of_const, ?_⟩
  rintro rfl
  have h1 : (1 : 𝓗 →L[𝕜] 𝓗) = ((1 : ℝ) : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) := by simp
  refine isSpectralFlow_const (IsSelfAdjoint.one _) (a := 1 / 2) (by norm_num) ?_
  rw [h1]
  refine ⟨?_, ?_, ?_, fun μ hμ => ?_⟩
  · rw [spectrum_smul_one, mem_singleton_iff, RCLike.ofReal_inj]
    norm_num
  · rw [spectrum_smul_one, mem_singleton_iff, RCLike.ofReal_inj]
    norm_num
  · simp only [spectrum_smul_one, mem_singleton_iff, RCLike.ofReal_inj]
    exact (finite_singleton (1 : ℝ)).subset fun μ hμ => hμ.2
  · rw [eigenspace_smul_one_of_ne]
    · infer_instance
    · rw [Ne, RCLike.ofReal_inj]
      have := hμ.2
      intro h
      norm_num [h] at this

/-- **Not Fredholm.**  The zero path of an infinite-dimensional Hilbert space has no spectral
flow: the kernel of the zero operator is not finite-dimensional. -/
theorem not_isSpectralFlow_zero (h : ¬ FiniteDimensional 𝕜 𝓗) (n : ℤ) :
    ¬ IsSpectralFlow (fun _ : unitInterval => (0 : 𝓗 →L[𝕜] 𝓗)) n := by
  intro hn
  have := hn.finiteDimensional_ker 0
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero] at this
  exact h (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := 𝕜) (M := 𝓗)))

/-- **Reversal.**  The path run backwards has the opposite spectral flow. -/
theorem IsSpectralFlow.symm {B : unitInterval → 𝓗 →L[𝕜] 𝓗} {n : ℤ} (h : IsSpectralFlow B n) :
    IsSpectralFlow (fun t => B (unitInterval.symm t)) (-n) := by
  obtain ⟨hB, hsa, k, t, a, ht0, ht1, hmono, hwin, rfl⟩ := h
  refine ⟨hB.comp unitInterval.continuous_symm, fun t => hsa _, k,
    fun j => unitInterval.symm (t j.rev), fun i => a i.rev, ?_, ?_, ?_, fun i => ⟨(hwin _).1,
      fun s hs => (hwin i.rev).2 _ ?_⟩, ?_⟩
  · simp only [Fin.rev_zero, ht1, unitInterval.symm_one]
  · simp only [Fin.rev_last, ht0, unitInterval.symm_zero]
  · intro i j hij
    exact unitInterval.symm_le_symm.2 (hmono (Fin.rev_le_rev.2 hij))
  · simp only [Fin.rev_castSucc, Fin.rev_succ] at hs
    exact ⟨unitInterval.le_symm_comm.1 hs.2, unitInterval.symm_le_comm.1 hs.1⟩
  · simp only [unitInterval.symm_symm, Fin.rev_succ, Fin.rev_castSucc]
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply]
    ring

/-- **Reversal.**  An integer is the spectral flow of the path run backwards exactly when its
opposite is the spectral flow of the path. -/
theorem isSpectralFlow_symm_iff (B : unitInterval → 𝓗 →L[𝕜] 𝓗) (n : ℤ) :
    IsSpectralFlow (fun t => B (unitInterval.symm t)) n ↔ IsSpectralFlow B (-n) := by
  constructor
  · intro h
    simpa using h.symm
  · intro h
    simpa using h.symm

end General

section Concatenation

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

/-- **Concatenation.**  If `n` is the spectral flow of a path `γ` from `x` to `y` and `m` is
the spectral flow of a path `γ'` from `y` to `z`, then `n + m` is the spectral flow of the
concatenation of `γ` and `γ'`. -/
theorem IsSpectralFlow.trans {x y z : 𝓗 →L[𝕜] 𝓗} {γ : Path x y} {γ' : Path y z} {n m : ℤ}
    (h : IsSpectralFlow γ n) (h' : IsSpectralFlow γ' m) :
    IsSpectralFlow (γ.trans γ') (n + m) := by
  refine ⟨(γ.trans γ').continuous, fun t => ?_, IsSpectralFlow.IsCountOn.trans h.2.2 h'.2.2⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [h.2.1 _, h'.2.1 _]

/-- **Concatenation.**  The concatenation of two paths with the spectral flows `n` and `m` has
the spectral flow `n + m` and no other. -/
theorem isSpectralFlow_trans_iff {x y z : 𝓗 →L[𝕜] 𝓗} {γ : Path x y} {γ' : Path y z} {n m : ℤ}
    (h : IsSpectralFlow γ n) (h' : IsSpectralFlow γ' m) (k : ℤ) :
    IsSpectralFlow (γ.trans γ') k ↔ k = n + m :=
  ⟨fun hk => hk.unique (h.trans h'), fun hk => hk ▸ h.trans h'⟩

/-- **There and back.**  A path with a spectral flow, followed by the same path run backwards,
has spectral flow zero and no other. -/
theorem isSpectralFlow_trans_symm_iff {x y : 𝓗 →L[𝕜] 𝓗} {γ : Path x y} {n : ℤ}
    (h : IsSpectralFlow γ n) (k : ℤ) : IsSpectralFlow (γ.trans γ.symm) k ↔ k = 0 := by
  have hs : IsSpectralFlow γ.symm (-n) := h.symm
  rw [isSpectralFlow_trans_iff h hs, add_neg_cancel]

end Concatenation

section Fails

/-- **Not continuous.**  A path that jumps from `-1` to `1` has no spectral flow, though its
eigenvalue changes sign. -/
theorem not_isSpectralFlow_jump (n : ℤ) :
    ¬ IsSpectralFlow (fun t : unitInterval =>
      ((if (t : ℝ) < 1 / 2 then -1 else 1 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) n := by
  rintro ⟨hB, -⟩
  have hc : Continuous fun t : unitInterval => (if (t : ℝ) < 1 / 2 then -1 else 1 : ℝ) := by
    have h1 : Continuous fun t : unitInterval =>
        ((((if (t : ℝ) < 1 / 2 then -1 else 1 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) (1 : ℂ)).re :=
      Complex.continuous_re.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp hB)
    simpa using h1
  have h0 : (0 : ℝ) ∈ Icc (if ((0 : unitInterval) : ℝ) < 1 / 2 then (-1 : ℝ) else 1)
      (if ((1 : unitInterval) : ℝ) < 1 / 2 then (-1 : ℝ) else 1) := by
    norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc h0
  dsimp only at ht
  split_ifs at ht <;> norm_num at ht

/-- **Not self-adjoint.**  The constant path at the operator `i` of `ℂ` has no spectral flow,
though it is continuous and the spectrum `{i}` has no real point. -/
theorem not_isSpectralFlow_const_I (n : ℤ) :
    ¬ IsSpectralFlow (fun _ : unitInterval => Complex.I • (1 : ℂ →L[ℂ] ℂ)) n := by
  rintro ⟨-, hsa, -⟩
  have h := hsa 0
  rw [IsSelfAdjoint, star_smul, star_one] at h
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ => (T 1).im) h
  norm_num at h1

end Fails

end ContinuousLinearMap
