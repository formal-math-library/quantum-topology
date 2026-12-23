/-
Forms that invert the summed Laplacian and tend to zero with a parameter.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Mollifier
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Preimage

/-!
# Mollified preimages

Let `L` invert the Laplacian up to smoothing, let `N` be the map whose form `R` has
`Δ R = L + smooth` and `δ R` smooth, and let `A τ` be a mollifier.  The forms of
`N τ = N - A τ N A τ` have the same properties for `τ ≠ 0` and `N τ` tends to zero on each map.
Cut off near the diagonal they lose a smooth kernel, which vanishes at `τ = 0` and is smooth in
both variables near it, since off the diagonal it is the mollified kernel of `R`.

## Main results

* `BVTheory.eqOn_of_forall_pairKernel`: kernels with equal values on products.
* `BVTheory.GaugeFixing.exists_mollifiedPreimages`: the maps `N τ` and the kernels.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

section

variable {E : FieldBundle n M}

omit [T2Space M] in
/-- A family of maps that takes smooth families to smooth families does so with parameters in a
power of the manifold. -/
theorem contMDiff_pow_family_param {A : ℝ → FieldOp E}
    (hA : ∀ (m : ℕ) (s : EuclideanSpace ℝ (Fin m) → ℝ)
      (Φ : EuclideanSpace ℝ (Fin m) → M → Fin E.size → ℝ), ContDiff ℝ ∞ s →
      ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          (fun q : EuclideanSpace ℝ (Fin m) × M => Φ q.1 q.2) →
        ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          fun q : EuclideanSpace ℝ (Fin m) × M => A (s q.1) (Φ q.1) q.2)
    {m k : ℕ} {s : EuclideanSpace ℝ (Fin m) → ℝ} (hs : ContDiff ℝ ∞ s)
    {Φ : EuclideanSpace ℝ (Fin m) × (Fin k → M) → M → Fin E.size → ℝ}
    (hΦ : ContMDiff (((𝓡 m).prod (powModel n k)).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × M => Φ q.1 q.2) :
    ContMDiff (((𝓡 m).prod (powModel n k)).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × M => A (s q.1.1) (Φ q.1) q.2 := by
  rintro ⟨p, y⟩
  obtain ⟨N, c, r, hr, hc, hinv⟩ := exists_parameter_chart (n := n) p
  have hsm := hA N (fun τ => s (r τ).1) (fun τ => Φ (r τ))
    (contMDiff_iff_contDiff.mp (hs.contMDiff.comp (contMDiff_fst.comp hr)))
    (hΦ.comp ((hr.comp contMDiff_fst).prodMk contMDiff_snd))
  refine (hsm.contMDiffAt.comp (p, y)
    ((hc.comp (p, y) contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hinv] with q hq
  simp only [Function.comp_apply, hq]

omit [T2Space M] in
/-- Such a family in one place of a smooth family of arrays. -/
theorem contMDiff_applyAt_param {A : ℝ → FieldOp E}
    (hA : ∀ (m : ℕ) (s : EuclideanSpace ℝ (Fin m) → ℝ)
      (Φ : EuclideanSpace ℝ (Fin m) → M → Fin E.size → ℝ), ContDiff ℝ ∞ s →
      ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          (fun q : EuclideanSpace ℝ (Fin m) × M => Φ q.1 q.2) →
        ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          fun q : EuclideanSpace ℝ (Fin m) × M => A (s q.1) (Φ q.1) q.2)
    (d : ℤ) {k : ℕ} (i : Fin k) {σ : ℝ → Kernel E k}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : ℝ × (Fin k → M) => σ q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : ℝ × (Fin k → M) => applyAt d (A q.1) i (σ q.1) q.2 := by
  let ι : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ =>
    (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ => τ
  let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun p => EuclideanSpace.equiv (Fin 1) ℝ p 0
  have hι : ContDiff ℝ ∞ ι :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
  have hπ : ContDiff ℝ ∞ π := contDiff_pi.1 (EuclideanSpace.equiv (Fin 1) ℝ).contDiff 0
  have hπι : ∀ τ, π (ι τ) = τ := fun τ => by simp [π, ι]
  refine contMDiff_pi_space.2 fun α => contMDiff_const.mul ?_
  have hΦ : ContMDiff (((𝓡 1).prod (powModel n k)).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin 1) × (Fin k → M)) × M =>
        slotField i q.1.2 α (σ (π q.1.1)) q.2 :=
    contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hσ (update α i c)).comp
      ((hπ.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).prodMk ((contMDiff_update i).comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))
  have h := contMDiff_pi_space.1 ((contMDiff_pow_family_param hA hπ
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × (Fin k → M) => slotField i p.2 α (σ (π p.1)))
      hΦ).comp (((hι.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
        ((contMDiff_pow_apply i).comp contMDiff_snd))) (α i)
  refine h.congr fun q => ?_
  simp only [Function.comp_apply, hπι]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {μ : Measure M}

/-- **Smooth kernels with equal values on the products** supported in two open sets agree over
them. -/
theorem eqOn_of_forall_pairKernel (hμ : IsSmoothPositiveDensity n μ) {k k' : Kernel E 2}
    (hk : IsSmoothKernel k) (hkP : E.projectKernel k = k) (hk' : IsSmoothKernel k')
    (hk'P : E.projectKernel k' = k') {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (h : ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      HasCompactSupport u → tsupport u ⊆ U → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v →
      HasCompactSupport v → tsupport v ⊆ V →
        kernelIntegral μ k (pairKernel u v) = kernelIntegral μ k' (pairKernel u v)) :
    EqOn k k' {x | x 0 ∈ U ∧ x 1 ∈ V} := by
  rintro y ⟨hy0, hy1⟩
  obtain ⟨θ₀, hθ₀, hθ₀c, hθ₀U, h0⟩ :=
    exists_bump_eq_one (n := n) hU (finite_singleton (y 0)) (singleton_subset_iff.2 hy0)
  obtain ⟨θ₁, hθ₁, hθ₁c, hθ₁V, h1⟩ :=
    exists_bump_eq_one (n := n) hV (finite_singleton (y 1)) (singleton_subset_iff.2 hy1)
  let φ : (Fin 2 → M) → ℝ := fun x => θ₀ (x 0) * θ₁ (x 1)
  have hφ : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ φ :=
    (hθ₀.comp (contMDiff_pow_apply 0)).mul (hθ₁.comp (contMDiff_pow_apply 1))
  have hφk : ∀ {K : Kernel E 2}, IsSmoothKernel K → E.projectKernel K = K →
      IsTestFunctional (kernelIntegral μ (φ • K : Kernel E 2)) :=
    fun {K} hK hKP => isTestFunctional_kernelIntegral hμ (hK.mul_fun hφ)
      (by rw [projectKernel_mul_fun, hKP])
  have hmove : ∀ (K : Kernel E 2) (u v : M → Fin E.size → ℝ),
      kernelIntegral μ (φ • K : Kernel E 2) (pairKernel u v) =
        kernelIntegral μ K (pairKernel (fun z => θ₀ z • u z) fun z => θ₁ z • v z) :=
    fun K u v => integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun b =>
      Finset.sum_congr rfl fun α _ => by simp [φ, pairKernel]; ring))
  have hsupp : ∀ {θ : M → ℝ} (u : M → Fin E.size → ℝ),
      tsupport (fun z => θ z • u z) ⊆ tsupport θ := fun {θ} u => tsupport_smul_subset_left θ u
  have hEq : (φ • k : Kernel E 2) = φ • k' := eq_of_kernelIntegral_eq hμ (hk.mul_fun hφ)
    (hk'.mul_fun hφ) fun t ht => (hφk hk hkP).eq_of_forall_pairKernel (hφk hk' hk'P)
      (fun u v hu _ hv _ => by
        rw [hmove, hmove]
        exact h _ _ (hθ₀.smul hu) (hθ₀c.of_isClosed_subset (isClosed_tsupport _) (hsupp u))
          ((hsupp u).trans hθ₀U) (hθ₁.smul hv)
          (hθ₁c.of_isClosed_subset (isClosed_tsupport _) (hsupp v)) ((hsupp v).trans hθ₁V)) ht
  funext α
  have e := congrFun (congrFun hEq y) α
  simpa [φ, (h0 (y 0) rfl).eq_of_nhds, (h1 (y 1) rfl).eq_of_nhds] using e

end

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {T : ClassicalTheory n M}

/-- **The mollified preimages.**  Maps `N τ` whose forms the summed Laplacian takes to the form of
an inverse of the Laplacian up to smoothing for `τ ≠ 0`, that vanish at `τ = 0` and that differ
from their cuts near the diagonal by kernels vanishing at `τ = 0` and smooth near it. -/
theorem GaugeFixing.exists_mollifiedPreimages (G : GaugeFixing T) :
    ∃ (L : FieldOp T.bundle) (N : ℝ → FieldOp T.bundle),
      HasSmoothKernel T.density (fun t => opForm T.density L
        (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0 t) -
          diagonalIntegral T.density T.coevaluation t) ∧
      (∀ τ, IsTransposePair T.density (N τ) (N τ) ∧ IsExchanging (N τ)) ∧
      (∀ u : M → Fin T.bundle.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞
            (fun q : ℝ × M => N q.1 u q.2) ∧ N 0 u = 0) ∧
      (∀ τ, τ ≠ 0 → HasSmoothKernel T.density (fun t =>
          ∑ i, opForm T.density (N τ)
            (applyAt 0 (BVTheory.transpose T.density G.laplacian) i t) - opForm T.density L t) ∧
        HasSmoothKernel T.density
          (placeSum (BVTheory.transpose T.density T.differential) (opForm T.density (N τ)))) ∧
      ∀ χ : (Fin 2 → M) → ℝ, ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ χ →
        (∀ p : M, χ =ᶠ[𝓝 fun _ => p] 1) → ∃ q : ℝ → Kernel T.bundle 2,
          (∀ x, q 0 x = 0) ∧
          (∀ τ, τ ≠ 0 → IsSmoothKernel (q τ) ∧ T.bundle.projectKernel (q τ) = q τ ∧
            ∀ t, IsTestKernel t →
              opForm T.density (N τ) t - opForm T.density (N τ) (χ • t) =
                kernelIntegral T.density (q τ) t) ∧
          ∀ x, ∃ O : Set (ℝ × (Fin 2 → M)), IsOpen O ∧ ((0 : ℝ), x) ∈ O ∧
            ContMDiffOn (𝓘(ℝ, ℝ).prod (powModel n 2))
              𝓘(ℝ, (Fin 2 → Fin T.bundle.size) → ℝ) ∞
              (fun r : ℝ × (Fin 2 → M) => q r.1 r.2) O := by
  classical
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨L, N₀, hL, hN₀, hex, hdef, hΔL, hΔN, hδN⟩ := G.exists_squareInverse
  obtain ⟨A, hA, hAfam, hA0, hAk, hAloc⟩ := exists_mollifier T.bundle hμ
  set D' := BVTheory.transpose T.density G.laplacian with hD'def
  have hD := G.isFieldOperator_laplacian
  have hDT := hD.1.isTransposePair_transpose hμ
  let X : ℝ → FieldOp T.bundle := fun τ => A τ ∘ (N₀ ∘ A τ)
  have hX : ∀ τ, IsTransposePair T.density (X τ) (X τ) := fun τ =>
    ((hA τ).1.comp hN₀).comp (hA τ).1
  let N : ℝ → FieldOp T.bundle := fun τ => N₀ + (-1 : ℝ) • X τ
  have hN : ∀ τ, IsTransposePair T.density (N τ) (N τ) := fun τ =>
    hN₀.add hμ ((hX τ).const_smul _)
  have hXex : ∀ τ, IsExchanging (X τ) := fun τ =>
    (hex.comp_homogeneous (hA τ).2 (hA τ).1.left).homogeneous_comp (hA τ).2
      (hN₀.left.comp (hA τ).1.left)
  have hform : ∀ τ {t : Kernel T.bundle 2}, IsTestKernel t → opForm T.density (N τ) t =
      opForm T.density N₀ t - opForm T.density (X τ) t := fun τ t ht => by
    rw [opForm_add hμ hN₀.left ((hX τ).left.const_smul _) ht,
      opForm_smul hμ (hX τ).left _ ht]
    ring
  -- off parameter zero the subtracted map is smoothing
  have hXk : ∀ τ, τ ≠ 0 → HasSmoothKernel T.density (opForm T.density (X τ)) := fun τ hτ =>
    ((hAk τ hτ).opForm_comp_left hμ (hA τ).1.left hN₀).opForm_comp_left hμ
      (hN₀.left.comp (hA τ).1.left) (hA τ).1
  have hRt := isTestFunctional_opForm hμ hN₀.left
  refine ⟨L, N, hdef, fun τ => ⟨hN τ, hex.add ((hXex τ).const_smul _)⟩, fun u hu => ⟨?_, ?_⟩,
    fun τ hτ => ⟨?_, ?_⟩, fun χ hχ hχ1 => ?_⟩
  · let ι : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ =>
      (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ => τ
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun p => EuclideanSpace.equiv (Fin 1) ℝ p 0
    have hι : ContDiff ℝ ∞ ι :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
    have hπ : ContDiff ℝ ∞ π := contDiff_pi.1 (EuclideanSpace.equiv (Fin 1) ℝ).contDiff 0
    have hπι : ∀ τ, π (ι τ) = τ := fun τ => by simp [π, ι]
    have h1 := hAfam 1 π (fun _ => u) hπ (hu.comp contMDiff_snd)
    have h2 := hN₀.left.contMDiff_family 1 (fun p => A (π p) u) h1
    have h3 := hAfam 1 π (fun p => N₀ (A (π p) u)) hπ h2
    have h4 := h3.comp ((hι.contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (J := 𝓡 n) (N := M)))
    have h5 := ((hN₀.left.contMDiff_apply hu).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (J := 𝓡 n) (N := M))).add
        ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul h4)
    refine h5.congr fun q => ?_
    simp [N, X, hπι]
  · have e : X 0 u = N₀ u := by
      show A 0 (N₀ (A 0 u)) = N₀ u
      rw [hA0, hA0, hN₀.left.apply_projectField u hu, hN₀.left.projectField_apply u hu]
    simp [N, e]
  · -- the summed Laplacian
    refine (hΔN.add hμ ((((hXk τ hτ).opForm_comp_left hμ (hX τ).left hDT).add hμ
      ((hXk τ hτ).opForm_comp_right hμ (hX τ).left hDT.symm)).const_smul (-1))).congr
        fun t ht => ?_
    have hD't : ∀ i, IsTestKernel (applyAt 0 D' i t) := fun i => hD.2.isTestKernel_applyAt 0 i ht
    simp only [hform τ (hD't _), Finset.sum_sub_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [sum_laplacian_opForm (hX τ).left ht]
    ring
  · -- closedness
    refine (hδN.add hμ (((hXk τ hτ).placeSum hμ T.isEllipticComplex.isFieldOperator).const_smul
      (-1))).congr fun t ht => ?_
    simp only [BVTheory.placeSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hform τ (T.isFieldOperator_transpose.isTestKernel_applyAt 1 _ ht), Finset.sum_sub_distrib]
    ring
  -- off the diagonal the form of `N₀` is a smooth array
  have hO : IsOpen {x : Fin 2 → M | x 0 ≠ x 1} :=
    isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)
  have hdiag : ∀ {t : Kernel T.bundle 2}, tsupport t ⊆ {x | x 0 ≠ x 1} →
      diagonalIntegral T.density T.coevaluation t = 0 := fun {t} hts => by
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
    simp [image_eq_zero_of_notMem_tsupport (f := t)
      fun h => hts h (show ![x, x] 0 = ![x, x] 1 from rfl)]
  obtain ⟨k₁, hk₁, hk₁t⟩ := hΔL
  obtain ⟨g, hg, hgt⟩ := (isTestFunctional_opForm hμ hL).exists_contMDiffOn_of_sum_laplacian
    (G := G) hO (f := k₁) hk₁.contMDiffOn fun t ht hts => by
      have e := hk₁t t ht
      simp only [hdiag hts, mul_zero, sub_zero] at e
      rw [e, kernelIntegral_eq_integral_pi hμ hk₁ ht]
  obtain ⟨k₂, hk₂, hk₂t⟩ := hΔN
  obtain ⟨ν, hν, hνt⟩ := hRt.exists_contMDiffOn_of_sum_laplacian
    (G := G) hO (f := g + k₂) (hg.add hk₂.contMDiffOn) fun t ht hts => by
      have e := hk₂t t ht
      have hint : ∀ f : Kernel T.bundle 2, ContinuousOn f {x | x 0 ≠ x 1} →
          Integrable (fun x => ∑ α, f x α * t x α) (Measure.pi fun _ : Fin 2 => T.density) :=
        fun f hf => (continuous_kernel_pairing hO hf ht.1.continuous
          hts).integrable_of_hasCompactSupport (HasCompactSupport.intro ht.2 fun x hx => by
            simp [image_eq_zero_of_notMem_tsupport hx])
      simp only at e
      rw [hgt t ht hts, kernelIntegral_eq_integral_pi hμ hk₂ ht] at e
      rw [sub_eq_iff_eq_add.mp e, add_comm, ← integral_add (hint g hg.continuousOn)
        (hint k₂ hk₂.continuous.continuousOn)]
      exact integral_congr_ae (.of_forall fun x => by simp [add_mul, Finset.sum_add_distrib])
  -- its part away from the diagonal
  let r₀ : Kernel T.bundle 2 := fun x => (1 - χ x) • ν x
  have hr₀ : IsSmoothKernel r₀ := fun x => by
    by_cases hx : x 0 = x 1
    · refine contMDiffAt_const (c := (0 : (Fin 2 → Fin T.bundle.size) → ℝ))
        |>.congr_of_eventuallyEq ?_
      rw [show x = fun _ => x 0 from funext fun i => by fin_cases i <;> simp [hx]]
      filter_upwards [hχ1 (x 0)] with y hy
      simp [r₀, hy]
    · exact (contMDiffAt_const.sub hχ.contMDiffAt).smul (hν.contMDiffAt (hO.mem_nhds hx))
  have hcut : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ (1 - χ) := contMDiff_const.sub hχ
  have hr₀t : ∀ t, IsTestKernel t →
      opForm T.density N₀ ((1 - χ) • t) = kernelIntegral T.density r₀ t := fun t ht => by
    have hoff : tsupport ((1 - χ) • t : Kernel T.bundle 2) ⊆ {x | x 0 ≠ x 1} := fun x hx h => by
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
      rw [show x = fun _ => x 0 from funext fun i => by fin_cases i <;> simp [h]]
      filter_upwards [hχ1 (x 0)] with y hy
      simp [hy]
    rw [hνt _ (ht.mul_fun hcut) hoff, kernelIntegral_eq_integral_pi hμ hr₀ ht]
    exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun α _ => by
      simp [r₀]; ring)
  -- the kernels of the subtracted forms
  have hex' : ∀ τ, ∃ k : Kernel T.bundle 2, IsSmoothKernel k ∧ T.bundle.projectKernel k = k ∧
      (τ ≠ 0 → ∀ t, IsTestKernel t → opForm T.density (X τ) t = kernelIntegral T.density k t) :=
    fun τ => by
      by_cases hτ : τ = 0
      · exact ⟨0, isSmoothKernel_zero, by funext x α; simp [FieldBundle.projectKernel],
          fun h => absurd hτ h⟩
      · obtain ⟨k, hk, hkP, hkt⟩ :=
          (hXk τ hτ).exists_projected (isTestFunctional_opForm hμ (hX τ).left)
        exact ⟨k, hk, hkP, fun _ => hkt⟩
  choose k hk hkP hkt using hex'
  let P : ℝ → Kernel T.bundle 2 := fun τ =>
    T.bundle.projectKernel (r₀ + (-1 : ℝ) • ((1 - χ) • k τ))
  have hPpt : ∀ τ y, P τ y =
      T.bundle.projectKernel r₀ y + (-1 : ℝ) • ((1 - χ y) • k τ y) := fun τ y => by
    funext α
    have e := congrFun (congrFun (hkP τ) y) α
    simp only [P, FieldBundle.projectKernel, Pi.add_apply, Pi.smul_apply, Pi.smul_apply',
      smul_eq_mul, Pi.sub_apply, Pi.one_apply, mul_add, Finset.sum_add_distrib] at e ⊢
    rw [← e, Finset.mul_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun β _ => by ring)
  refine ⟨fun τ => if τ = 0 then 0 else P τ, fun x => by simp, fun τ hτ => ?_, fun x => ?_⟩
  · simp only [if_neg hτ]
    have hks := (hk τ).mul_fun hcut
    refine ⟨(hr₀.add (hks.const_smul _)).projectKernel, projectKernel_projectKernel _,
      fun t ht => ?_⟩
    have hRN := isTestFunctional_opForm hμ (hN τ).left
    have hPt := ht.projectKernel
    show _ = kernelIntegral T.density (T.bundle.projectKernel _) t
    rw [kernelIntegral_projectKernel, kernelIntegral_add_left hμ hr₀ (hks.const_smul _) hPt,
      kernelIntegral_smul_left, ← hr₀t _ hPt,
      show kernelIntegral T.density ((1 - χ) • k τ : Kernel T.bundle 2)
          (T.bundle.projectKernel t) =
        kernelIntegral T.density (k τ) ((1 - χ) • T.bundle.projectKernel t) from
        integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun b =>
          Finset.sum_congr rfl fun α _ => by simp; ring)),
      ← hkt τ hτ _ (hPt.mul_fun hcut), neg_one_mul, ← sub_eq_add_neg,
      ← hform τ (hPt.mul_fun hcut), ← projectKernel_mul_fun,
      hRN.apply_projectKernel _ (ht.mul_fun hcut),
      show ((1 - χ) • t : Kernel T.bundle 2) = t + (-1 : ℝ) • (χ • t : Kernel T.bundle 2) by
        funext y α; simp; ring,
      hRN.map_add _ _ ht ((ht.mul_fun hχ).const_smul _), hRN.map_smul _ _ (ht.mul_fun hχ)]
    ring
  by_cases hx : x 0 = x 1
  · -- near the diagonal the kernels vanish
    have hxd : x = fun _ => x 0 := funext fun i => by fin_cases i <;> simp [hx]
    obtain ⟨W, hW1, hW, hxW⟩ := mem_nhds_iff.1 (hxd ▸ hχ1 (x 0) : χ =ᶠ[𝓝 x] 1)
    refine ⟨Prod.snd ⁻¹' W, hW.preimage continuous_snd, hxW,
      (contMDiff_const (c := (0 : (Fin 2 → Fin T.bundle.size) → ℝ))).contMDiffOn.congr
        fun r hr => ?_⟩
    show (if r.1 = 0 then (0 : Kernel T.bundle 2) else P r.1) r.2 = 0
    split_ifs
    · rfl
    · have h1 : χ r.2 = 1 := hW1 hr
      rw [hPpt]
      funext α
      simp [r₀, FieldBundle.projectKernel, h1]
  -- off the diagonal they are mollified kernels
  obtain ⟨U₀, V₀, hU₀, hV₀, hxU, hxV, hUV⟩ := t2_separation hx
  obtain ⟨C₀, hC₀, hC₀U, hC₀c⟩ := local_compact_nhds (hU₀.mem_nhds hxU)
  obtain ⟨C₁, hC₁, hC₁V, hC₁c⟩ := local_compact_nhds (hV₀.mem_nhds hxV)
  let B : Set (Fin 2 → M) := univ.pi ![C₀, C₁]
  have hBc : IsCompact B := isCompact_univ_pi fun i => by fin_cases i <;> assumption
  have hmemB : ∀ {y : Fin 2 → M}, y 0 ∈ C₀ → y 1 ∈ C₁ → y ∈ B := fun h0 h1 i _ => by
    fin_cases i <;> assumption
  have hBO : B ⊆ {y | y 0 ≠ y 1} := fun y hy h =>
    Set.disjoint_left.1 hUV (hC₀U (hy 0 trivial)) (h ▸ hC₁V (hy 1 trivial))
  obtain ⟨ρ, hρ, hρc, hρO, hρ1⟩ := exists_pow_cutoff (n := n) hBc hO hBO
  let r : Kernel T.bundle 2 := fun y => ρ y • ν y
  have hr : IsSmoothKernel r := fun y => by
    by_cases hy : y ∈ tsupport ρ
    · exact hρ.contMDiffAt.smul (hν.contMDiffAt (hO.mem_nhds (hρO hy)))
    · refine contMDiffAt_const (c := (0 : (Fin 2 → Fin T.bundle.size) → ℝ))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [r, hz]
  set Pr := T.bundle.projectKernel r with hPrdef
  have hPr : IsSmoothKernel Pr := hr.projectKernel
  have hPrP : T.bundle.projectKernel Pr = Pr := projectKernel_projectKernel r
  have hPrt : ∀ t, IsTestKernel t → tsupport t ⊆ B →
      opForm T.density N₀ t = kernelIntegral T.density Pr t := fun t ht hts => by
    have hPt := ht.projectKernel
    have hPs : tsupport (T.bundle.projectKernel t) ⊆ B := fun y hy => hts (closure_mono
      (fun z hz => mem_support.mpr fun h0 => mem_support.mp hz (by
        funext α; simp [FieldBundle.projectKernel, h0])) hy)
    rw [hPrdef, kernelIntegral_projectKernel, ← hRt.apply_projectKernel t ht,
      hνt _ hPt (hPs.trans hBO), kernelIntegral_eq_integral_pi hμ hr hPt]
    refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun α _ => ?_)
    by_cases hy : y ∈ tsupport (T.bundle.projectKernel t)
    · simp [r, (hρ1 y (hPs hy)).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  let m : ℝ → Kernel T.bundle 2 := fun τ => applyAt 0 (A τ) 1 (applyAt 0 (A τ) 0 Pr)
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (powModel n 2))
      𝓘(ℝ, (Fin 2 → Fin T.bundle.size) → ℝ) ∞ fun q : ℝ × (Fin 2 → M) => m q.1 q.2 :=
    contMDiff_applyAt_param hAfam 0 1 (σ := fun τ => applyAt 0 (A τ) 0 Pr)
      (contMDiff_applyAt_param hAfam 0 0 (σ := fun _ => Pr) (hPr.comp contMDiff_snd))
  have hm0 : m 0 = Pr := by
    have e : A 0 = T.bundle.projectField := funext hA0
    show applyAt 0 (A 0) 1 (applyAt 0 (A 0) 0 Pr) = Pr
    rw [e, hPrdef, applyAt_projectField, applyAt_projectField]
  obtain ⟨U, hU, hUev⟩ := hAloc (x 0) C₀ hC₀
  obtain ⟨V, hV, hVev⟩ := hAloc (x 1) C₁ hC₁
  obtain ⟨U', hU'U, hU', hxU'⟩ := mem_nhds_iff.1 (Filter.inter_mem hU hC₀)
  obtain ⟨V', hV'V, hV', hxV'⟩ := mem_nhds_iff.1 (Filter.inter_mem hV hC₁)
  obtain ⟨S, hS1, hS, h0S⟩ := mem_nhds_iff.1 (hUev.and hVev)
  let W : Set (Fin 2 → M) := {y | y 0 ∈ U' ∧ y 1 ∈ V'}
  have hW : IsOpen W :=
    (hU'.preimage (continuous_apply 0)).inter (hV'.preimage (continuous_apply 1))
  have hmk : ∀ τ ∈ S, τ ≠ 0 → EqOn (k τ) (m τ) W := fun τ hτS hτ => by
    have hAτ := (hA τ).1
    have hmP : T.bundle.projectKernel (m τ) = m τ := by
      rw [← hAτ.left.projectKernel_applyAt 0 1 (hAτ.left.isSmoothKernel_applyAt 0 0 hPr),
        ← hAτ.left.projectKernel_applyAt 0 0 hPr, hPrP]
    refine eqOn_of_forall_pairKernel hμ (hk τ) (hkP τ)
      (hAτ.left.isSmoothKernel_applyAt 0 1 (hAτ.left.isSmoothKernel_applyAt 0 0 hPr)) hmP hU' hV'
      fun u v hu huc hus hv hvc hvs => ?_
    have hAu := hAτ.left.contMDiff_apply hu
    have hAuc := hAτ.left.hasCompactSupport_apply hu huc
    have hAv := hAτ.left.contMDiff_apply hv
    have hAvc := hAτ.left.hasCompactSupport_apply hv hvc
    have huv := isTestKernel_pairKernel hu huc hv hvc (E := T.bundle)
    have huAv := isTestKernel_pairKernel hu huc hAv hAvc (E := T.bundle)
    have hAA := isTestKernel_pairKernel hAu hAuc hAv hAvc (E := T.bundle)
    have hbox : tsupport (pairKernel (A τ u) (A τ v) : Kernel T.bundle 2) ⊆ B :=
      closure_minimal (fun y hy => hmemB
        ((hS1 hτS).1 u (hus.trans (hU'U.trans inter_subset_left)) (subset_tsupport _ fun h =>
          hy (funext fun α => by simp [pairKernel, h])))
        ((hS1 hτS).2 v (hvs.trans (hV'V.trans inter_subset_left)) (subset_tsupport _ fun h =>
          hy (funext fun α => by simp [pairKernel, h])))) hBc.isClosed
    calc kernelIntegral T.density (k τ) (pairKernel u v)
        = ∫ y, ∑ a, u y a * A τ (N₀ (A τ v)) y a ∂T.density := by
          rw [← hkt τ hτ _ huv, opForm_pairKernel (hX τ).left u hv]
          rfl
      _ = ∫ y, ∑ a, A τ u y a * N₀ (A τ v) y a ∂T.density :=
          (hAτ.exists_integral_eq huc u _ hu subset_rfl (hN₀.left.contMDiff_apply hAv)).symm
      _ = opForm T.density N₀ (pairKernel (A τ u) (A τ v)) :=
          (opForm_pairKernel hN₀.left _ hAv).symm
      _ = kernelIntegral T.density Pr (pairKernel (A τ u) (A τ v)) := hPrt _ hAA hbox
      _ = _ := by
          rw [← hAτ.left.applyAt_zero_pairKernel 0 hu (v := A τ v),
            hAτ.kernelIntegral_applyAt_zero hμ hPr hPrP huAv,
            ← hAτ.left.applyAt_one_pairKernel u hv,
            hAτ.kernelIntegral_applyAt_one hμ (hAτ.left.isSmoothKernel_applyAt 0 0 hPr)
              (by rw [← hAτ.left.projectKernel_applyAt 0 0 hPr, hPrP]) huv]
  refine ⟨S ×ˢ W, hS.prod hW, ⟨h0S, hxU', hxV'⟩, ?_⟩
  refine ((hr₀.projectKernel.comp contMDiff_snd).add ((contMDiff_const (I' := 𝓘(ℝ, ℝ))
    (c := (-1 : ℝ))).smul ((hcut.comp contMDiff_snd).smul hm))).contMDiffOn.congr fun q hq => ?_
  have hqB : q.2 ∈ B := hmemB (hU'U hq.2.1).2 (hV'V hq.2.2).2
  show (if q.1 = 0 then (0 : Kernel T.bundle 2) else P q.1) q.2 = _
  split_ifs with h0
  · funext α
    simp [h0, hm0, hPrdef, r₀, r, FieldBundle.projectKernel, (hρ1 q.2 hqB).eq_of_nhds,
      Finset.mul_sum, mul_left_comm]
  · rw [hPpt, hmk q.1 hq.1 h0 hq.2]
    rfl

end BVTheory
