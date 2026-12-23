/-
Gluing local frames in orthogonal blocks of a Hilbert space.
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing local frames in orthogonal blocks of a Hilbert space

Let `π : P → X` be a smooth map, commuting with maps of `P` over `X`. Suppose that over the
members of an open cover of `X` one is given finitely many rows `u_j : P → ℂ^n` that transform by a
family of matrices, have Gram matrix `1` and a given matrix `ϑ` as `∑ conj u du`. Multiplying the
rows by functions `φ` with `∑ φ² = 1` and putting them in separate coordinates of a Hilbert space
gives an orthonormal `n`-frame over all of `P` with the same properties: the terms `φ dφ` cancel.

## Main results

* `SmoothPartitionOfUnity.exists_sum_sq_eq_one`: functions with `∑ φ² = 1` subordinate to a cover.
* `ChernSimons.exists_frame_of_local_rows`: the glued frame.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace SmoothPartitionOfUnity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Functions with locally finite supports inside the members of an open cover whose squares add
up to one: near every point only the members of a finite set of them are nonzero, and on that
neighbourhood their squares sum to one. -/
theorem exists_sum_sq_eq_one {ι : Type*} {U : ι → Set M} (ho : ∀ i, IsOpen (U i))
    (hU : ∀ x, ∃ i, x ∈ U i) :
    ∃ φ : ι → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i)) ∧ (∀ i, tsupport (φ i) ⊆ U i) ∧
      LocallyFinite (fun i ↦ support (φ i)) ∧
      ∀ x, ∃ t : Finset ι, ∀ᶠ y in 𝓝 x,
        (∀ i, i ∉ t → φ i y = 0) ∧ ∑ i ∈ t, φ i y * φ i y = 1 := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ U ho
    fun x _ ↦ mem_iUnion.2 (hU x)
  let S : M → ℝ := fun y ↦ ∑ᶠ i, ρ i y * ρ i y
  have hS : ∀ (y : M) (t : Finset ι), (∀ i, i ∉ t → ρ i y = 0) →
      S y = ∑ i ∈ t, ρ i y * ρ i y := fun y t ht ↦
    finsum_eq_sum_of_support_subset _ fun i hi ↦ by
      by_contra h
      exact hi (by simp [ht i (by simpa using h)])
  have hSpos : ∀ y, 0 < S y := fun y ↦ by
    rw [hS y (ρ.finsupport y) fun i hi ↦ by simpa using hi]
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ y)
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨i, (ρ.mem_finsupport y).2 (mem_support.2 hi.ne'), mul_pos hi hi⟩
  have hSs : ContMDiff I 𝓘(ℝ, ℝ) ∞ S :=
    contMDiff_finsum (fun i ↦ (ρ i).contMDiff.mul (ρ i).contMDiff)
      (ρ.locallyFinite.subset fun i ↦ support_mul_subset_left _ _)
  have hsqrt : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y ↦ (Real.sqrt (S y))⁻¹ := fun y ↦
    (((Real.contDiffAt_sqrt (hSpos y).ne').inv
      (Real.sqrt_pos.2 (hSpos y)).ne').contMDiffAt).comp y (hSs y)
  refine ⟨fun i y ↦ ρ i y * (Real.sqrt (S y))⁻¹, fun i ↦ (ρ i).contMDiff.mul hsqrt,
    fun i ↦ (tsupport_mul_subset_left).trans (hρ i),
    ρ.locallyFinite.subset fun i ↦ support_mul_subset_left _ _,
    fun x ↦ ⟨ρ.fintsupport x, ?_⟩⟩
  filter_upwards [ρ.eventually_finsupport_subset x] with y hy
  have h0 : ∀ i, i ∉ ρ.fintsupport x → ρ i y = 0 := fun i hi ↦ by
    by_contra h
    exact hi (hy ((ρ.mem_finsupport y).2 (mem_support.2 h)))
  refine ⟨fun i hi ↦ by simp [h0 i hi], ?_⟩
  have h1 := Real.mul_self_sqrt (hSpos y).le
  calc ∑ i ∈ ρ.fintsupport x, ρ i y * (Real.sqrt (S y))⁻¹ * (ρ i y * (Real.sqrt (S y))⁻¹)
      = (∑ i ∈ ρ.fintsupport x, ρ i y * ρ i y) * (Real.sqrt (S y) * Real.sqrt (S y))⁻¹ := by
        rw [Finset.sum_mul, mul_inv]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 1 := by rw [h1, ← hS y _ h0, mul_inv_cancel₀ (hSpos y).ne']

end SmoothPartitionOfUnity

namespace ChernSimons

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type}
  [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

/-- **Gluing.** Let `π : P → X` be smooth with `π ∘ σ g = π`, and suppose that every point of `X`
has a neighbourhood over which finitely many rows `u_j : P → ℂ^n` satisfy
`u_j ∘ σ g = u_j * m g`, `∑ conj u_b u_c = δ_bc` and `∑ conj u_b du_c = ϑ_bc`. Then in every inner
product space with an orthonormal sequence some smooth `n`-frame `F` on `P` satisfies
`F_c ∘ σ g = ∑ m g_bc F_b`, `⟪F_b, F_c⟫ = δ_bc` and `⟪F_b, dF_c⟫ = ϑ_bc`. -/
theorem exists_frame_of_local_rows {π : P → X} (hπ : ContMDiff IP IX ∞ π) {G : Type*} {n : ℕ}
    (σ : G → P → P) (hσ : ∀ g q, π (σ g q) = π q) (m : G → Matrix (Fin n) (Fin n) ℂ)
    (ϑ : ∀ q : P, TangentSpace IP q → Matrix (Fin n) (Fin n) ℂ)
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ (k : ℕ) (u : Fin k → P → Fin n → ℂ),
      (∀ j c, ContMDiffOn IP 𝓘(ℝ, ℂ) ∞ (fun q ↦ u j q c) (π ⁻¹' U)) ∧
      (∀ g q, π q ∈ U → ∀ j c, u j (σ g q) c = ∑ b, u j q b * m g b c) ∧
      (∀ q, π q ∈ U → ∀ b c, ∑ j, conj (u j q b) * u j q c = if b = c then 1 else 0) ∧
      ∀ q, π q ∈ U → ∀ (v : TangentSpace IP q) (b c : Fin n),
        ∑ j, conj (u j q b) * @id ℂ (mfderiv IP 𝓘(ℝ, ℂ) (fun p ↦ u j p c) q v) = ϑ q v b c)
    {e : ℕ → V} (he : Orthonormal ℂ e) :
    ∃ F : P → Fin n → V, ContMDiff IP 𝓘(ℝ, Fin n → V) ∞ F ∧
      (∀ g q c, F (σ g q) c = ∑ b, m g b c • F q b) ∧
      (∀ q b c, inner ℂ (F q b) (F q c) = if b = c then (1 : ℂ) else 0) ∧
      ∀ (q : P) (v : TangentSpace IP q) (b c : Fin n),
        inner ℂ (F q b) (@id V (mfderiv IP 𝓘(ℝ, V) (fun p ↦ F p c) q v)) = ϑ q v b c := by
  classical
  have : LocallyCompactSpace HX := IX.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace HX X
  choose U hUo hxU k u hu hum hgram hder using hloc
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have : Countable s := hsc.to_subtype
  have hcov : ∀ x, ∃ i : s, x ∈ U i := fun x ↦ by
    have h : x ∈ ⋃ i ∈ s, U i := hs.symm ▸ mem_iUnion.2 ⟨x, hxU x⟩
    simpa using h
  obtain ⟨φ, hφ, hφU, hφlf, hφsum⟩ :=
    SmoothPartitionOfUnity.exists_sum_sq_eq_one (I := IX) (U := fun i : s ↦ U i)
      (fun i ↦ hUo i) hcov
  have : Countable (Σ i : s, Fin (k i)) := inferInstance
  obtain ⟨enc, henc⟩ := exists_injective_nat (Σ i : s, Fin (k i))
  let a : (Σ i : s, Fin (k i)) → P → Fin n → ℂ := fun z q c ↦
    (φ z.1 (π q) : ℂ) * u z.1 z.2 q c
  have hφπ : ∀ i, ContMDiff IP 𝓘(ℝ, ℂ) ∞ fun q ↦ ((φ i (π q) : ℝ) : ℂ) := fun i ↦
    Complex.ofRealCLM.contMDiff.comp ((hφ i).comp hπ)
  have ha : ∀ z c, ContMDiff IP 𝓘(ℝ, ℂ) ∞ fun q ↦ a z q c := fun z c ↦
    contMDiff_of_tsupport fun q hq ↦ by
      have hqU : π q ∈ U z.1 := hφU z.1 <| (closure_minimal (s := support fun q ↦ a z q c)
        (t := π ⁻¹' tsupport (φ z.1))
        (fun p hp ↦ subset_tsupport (φ z.1) fun h ↦ hp (by simp [a, h]))
        ((isClosed_tsupport _).preimage hπ.continuous) hq)
      exact contDiff_mul.comp_contMDiffAt (((hφπ z.1) q).prodMk_space
        ((hu z.1 z.2 c).contMDiffAt (((hUo _).preimage hπ.continuous).mem_nhds hqU)))
  let F : P → Fin n → V := fun q c ↦ ∑ᶠ z, a z q c • e (enc z)
  let W : (Σ i : s, Fin (k i)) → ℂ →L[ℝ] V := fun z ↦
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (e (enc z))).restrictScalars ℝ
  have hlf : ∀ c, LocallyFinite fun z ↦ support fun q ↦ a z q c • e (enc z) := fun c q ↦ by
    obtain ⟨N, hN, hfin⟩ := hφlf (π q)
    refine ⟨π ⁻¹' N, hπ.continuous.continuousAt.preimage_mem_nhds hN,
      (hfin.preimage' (f := Sigma.fst) fun i _ ↦ ?_).subset ?_⟩
    · exact (finite_range (Sigma.mk i)).subset fun z hz ↦ by
        obtain ⟨i', j⟩ := z
        obtain rfl : i' = i := hz
        exact mem_range_self j
    · rintro z ⟨p, hp, hpN⟩
      exact ⟨π p, fun h ↦ hp (by simp [a, h]), hpN⟩
  have hlocsum : ∀ q₀ : P, ∃ t : Finset s, ∀ᶠ q in 𝓝 q₀,
      (∀ c, F q c = ∑ z ∈ t.sigma (fun i ↦ Finset.univ), a z q c • e (enc z)) ∧
        ∑ i ∈ t, (φ i (π q) : ℂ) * (φ i (π q) : ℂ) = 1 := fun q₀ ↦ by
    obtain ⟨t, ht⟩ := hφsum (π q₀)
    refine ⟨t, ((hπ.continuous.continuousAt (x := q₀)).eventually ht).mono fun q hq ↦
      ⟨fun c ↦ finsum_eq_sum_of_support_subset _ fun z hz ↦ ?_, ?_⟩⟩
    · by_contra h
      exact hz (by simp [a, hq.1 z.1 (by simpa using h)])
    · exact_mod_cast congrArg ((↑) : ℝ → ℂ) hq.2
  have horth : ∀ (T : Finset (Σ i : s, Fin (k i))) (l₁ l₂ : (Σ i : s, Fin (k i)) → ℂ),
      inner ℂ (∑ z ∈ T, l₁ z • e (enc z)) (∑ z ∈ T, l₂ z • e (enc z)) =
        ∑ z ∈ T, conj (l₁ z) * l₂ z := fun T l₁ l₂ ↦
    (he.comp enc henc).inner_sum l₁ l₂ T
  refine ⟨F, contMDiff_pi_space.2 fun c ↦ contMDiff_finsum
    (fun z ↦ ((W z).contMDiff.comp (ha z c)).congr fun q ↦ rfl) (hlf c),
    fun g q c ↦ ?_, fun q b c ↦ ?_, fun q v b c ↦ ?_⟩
  · -- the law of transformation
    obtain ⟨t, ht⟩ := hφsum (π q)
    have h0 : ∀ p, π p = π q → ∀ c', F p c' =
        ∑ z ∈ t.sigma (fun i ↦ Finset.univ), a z p c' • e (enc z) := fun p hp c' ↦
      finsum_eq_sum_of_support_subset _ fun z hz ↦ by
        by_contra h
        exact hz (by simp [a, hp, ht.self_of_nhds.1 z.1 (by simpa using h)])
    rw [h0 _ (hσ g q) c]
    simp only [h0 q rfl, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    by_cases hz : φ z.1 (π q) = 0
    · simp [a, hσ g q, hz]
    · simp only [a, hσ g q, hum z.1 g q (hφU z.1 (subset_tsupport _ hz)) z.2 c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
  · -- the Gram matrix
    obtain ⟨t, ht⟩ := hlocsum q
    obtain ⟨hF, hone⟩ := ht.self_of_nhds
    rw [hF b, hF c, horth, Finset.sum_sigma]
    rw [show (if b = c then (1 : ℂ) else 0) =
      ∑ i ∈ t, (φ i (π q) : ℂ) * (φ i (π q) : ℂ) * (if b = c then (1 : ℂ) else 0) by
        rw [← Finset.sum_mul, hone, one_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hz : φ i (π q) = 0
    · simp [a, hz]
    · rw [← hgram i q (hφU i (subset_tsupport _ hz)) b c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [a, map_mul, Complex.conj_ofReal]; ring
  · -- the derivative
    obtain ⟨t, ht⟩ := hlocsum q
    obtain ⟨hF, hone⟩ := ht.self_of_nhds
    let T := t.sigma fun i ↦ (Finset.univ : Finset (Fin (k i)))
    let da : (Σ i : s, Fin (k i)) → TangentSpace IP q →L[ℝ] ℂ := fun z ↦
      mfderiv IP 𝓘(ℝ, ℂ) (fun p ↦ a z p c) q
    let dφ : s → TangentSpace IP q →L[ℝ] ℂ := fun i ↦
      mfderiv IP 𝓘(ℝ, ℂ) (fun p ↦ (φ i (π p) : ℂ)) q
    have hdφ : ∀ i, HasMFDerivAt IP 𝓘(ℝ, ℂ) (fun p ↦ (φ i (π p) : ℂ)) q (dφ i) := fun i ↦
      ((hφπ i).mdifferentiableAt (by simp)).hasMFDerivAt
    -- the squares sum to one, so `∑ φ dφ = 0`
    have hzero : ∑ i ∈ t, (φ i (π q) : ℂ) * dφ i v = 0 := by
      have h1 : HasMFDerivAt IP 𝓘(ℝ, ℂ)
          (∑ i ∈ t, (fun p ↦ (φ i (π p) : ℂ)) * fun p ↦ (φ i (π p) : ℂ)) q
          (∑ i ∈ t, ((φ i (π q) : ℂ) • dφ i + (φ i (π q) : ℂ) • dφ i : EP →L[ℝ] ℂ)) :=
        HasMFDerivAt.sum fun i _ ↦ (hdφ i).mul (hdφ i)
      have h2 : HasMFDerivAt IP 𝓘(ℝ, ℂ)
          (∑ i ∈ t, (fun p ↦ (φ i (π p) : ℂ)) * fun p ↦ (φ i (π p) : ℂ)) q
          (0 : EP →L[ℝ] ℂ) :=
        (hasMFDerivAt_const (1 : ℂ) q).congr_of_eventuallyEq
          (ht.mono fun p hp ↦ by simpa using hp.2)
      have h3 := congrArg (fun L : EP →L[ℝ] ℂ ↦ L v) (hasMFDerivAt_unique h1 h2)
      have h4 : ∑ i ∈ t, ((φ i (π q) : ℂ) * dφ i v + (φ i (π q) : ℂ) * dφ i v) = 0 :=
        (sum_apply (F := EP →L[ℝ] ℂ) _ _ (v : EP)).symm.trans h3
      rw [Finset.sum_add_distrib] at h4
      linear_combination (1 / 2 : ℂ) * h4
    have hFd : HasMFDerivAt IP 𝓘(ℝ, V) (fun p ↦ F p c) q
        (∑ z ∈ T, (W z).comp (da z) : EP →L[ℝ] V) := by
      refine (HasMFDerivAt.sum (f := fun z ↦ W z ∘ fun p ↦ a z p c) fun z _ ↦
        (W z).hasMFDerivAt.comp q ((ha z c).mdifferentiableAt (by simp)).hasMFDerivAt
        ).congr_of_eventuallyEq (ht.mono fun p hp ↦ ?_)
      simp [W, hp.1 c, T]
    rw [hFd.mfderiv, hF b]
    have hdF : @id V ((∑ z ∈ T, (W z).comp (da z) : EP →L[ℝ] V) v) =
        ∑ z ∈ T, @id ℂ (da z v) • e (enc z) :=
      sum_apply (F := EP →L[ℝ] V) _ _ (v : EP)
    refine (congrArg (fun w ↦ inner ℂ _ w) hdF).trans ?_
    rw [horth, Finset.sum_sigma]
    rw [show ϑ q v b c = ∑ i ∈ t, ((φ i (π q) : ℂ) * dφ i v * (if b = c then (1 : ℂ) else 0) +
        (φ i (π q) : ℂ) * (φ i (π q) : ℂ) * ϑ q v b c) by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hzero, hone]; ring]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hz : φ i (π q) = 0
    · simp [a, hz]
    · have hqU : π q ∈ U i := hφU i (subset_tsupport _ hz)
      have hd : ∀ j, @id ℂ (da ⟨i, j⟩ v) = (φ i (π q) : ℂ) *
            @id ℂ (mfderiv IP 𝓘(ℝ, ℂ) (fun p ↦ u i j p c) q v) + u i j q c * dφ i v := fun j ↦ by
        have h := (hdφ i).mul ((((hu i j c).contMDiffAt
          (((hUo _).preimage hπ.continuous).mem_nhds hqU)).mdifferentiableAt
            (by simp)).hasMFDerivAt)
        exact congrArg (fun L : EP →L[ℝ] ℂ ↦ L v) h.mfderiv
      rw [← hgram i q hqU b c, ← hder i q hqU v b c, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hd j]
      simp only [a, map_mul, Complex.conj_ofReal]
      ring

end ChernSimons
