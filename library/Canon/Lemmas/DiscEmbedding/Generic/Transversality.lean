import Canon.Lemmas.DiscEmbedding.Generic.Perturbation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Bases

/-!
# General position of a thickened immersed surface in a four-manifold

Let `q` be a local diffeomorphism from an open set of `ℂ × ℂ` to a four-manifold, seen as a
thickened immersed surface, let `χ` be a function on the plane and let `push χ A` be the graph
`z ↦ (z, 0) + χ z • (quadratic in z)` with coefficients `A`.  For almost every `A` the immersed
surface `q ∘ push χ A` is in general position on the part where `χ` is not zero: relative to
itself, including the part left fixed, to given surfaces and to given curves.

## Main definitions and results

* `DiscEmbedding.push χ A`: the pushed graph.
* `DiscEmbedding.ae_transverse_double`, `DiscEmbedding.ae_not_triple`: double and triple points.
* `DiscEmbedding.ae_transverse_surface`, `DiscEmbedding.ae_not_double_on_surface`: given surfaces.
* `DiscEmbedding.ae_ne_of_finrank_lt`: given curves are missed.
-/

open Set Filter MeasureTheory Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The graph of a quadratic perturbation of the plane in `ℂ × ℂ`, cut off by `χ`. -/
def push (χ : ℂ → ℝ) (A : Fin 6 → ℂ × ℂ) : ℂ → ℂ × ℂ :=
  featurePerturb (fun z => (z, (0 : ℂ))) (quadFeatures χ) A

theorem contDiff_push {N : WithTop ℕ∞} {χ : ℂ → ℝ} (hχ : ContDiff ℝ N χ) (A : Fin 6 → ℂ × ℂ) :
    ContDiff ℝ N (push χ A) :=
  contDiff_featurePerturb (contDiff_id.prodMk contDiff_const) (contDiff_quadFeatures hχ) A

theorem quadFeatures_eq_zero_iff {χ : ℂ → ℝ} {z : ℂ} : quadFeatures χ z = 0 ↔ χ z = 0 :=
  ⟨fun h => by simpa [quadFeatures, monomials] using congrFun h 0,
    fun h => by rw [quadFeatures, h, zero_smul]⟩

theorem push_eq_of_eq_zero {χ : ℂ → ℝ} (A : Fin 6 → ℂ × ℂ) {z : ℂ} (h : χ z = 0) :
    push χ A z = (z, 0) := by
  simp [push, featurePerturb, quadFeatures, h]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {q : ℂ × ℂ → M} {N₀ : Set (ℂ × ℂ)} {χ : ℂ → ℝ}

/-- The part of the domain of `q` read in the chart at `y`. -/
def readingDomain (q : ℂ × ℂ → M) (N₀ : Set (ℂ × ℂ)) (y : M) : Set (ℂ × ℂ) :=
  N₀ ∩ q ⁻¹' (chartAt HM y).source

/-- The differential of a map read in a chart. -/
theorem hasFDerivAt_reading [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → M} {v : V} {y : M} (hF : MDifferentiableAt 𝓘(ℝ, V) I F v)
    (hy : F v ∈ (chartAt HM y).source) :
    ∃ L : V →L[ℝ] EM, HasFDerivAt (fun u => extChartAt I y (F u)) L v ∧
      ∀ u, L u = mfderiv I 𝓘(ℝ, EM) (extChartAt I y) (F v) (mfderiv 𝓘(ℝ, V) I F v u) :=
  ⟨_, hasMFDerivAt_iff_hasFDerivAt.1
    ((mdifferentiableAt_extChartAt hy).hasMFDerivAt.comp v hF.hasMFDerivAt), fun _ => rfl⟩

section Reading

variable [IsManifold I ∞ M] (hN₀ : IsOpen N₀)
  (hq : ∀ w ∈ N₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ q w)

include hN₀ hq

omit [IsManifold I ∞ M] in
theorem isOpen_readingDomain (y : M) : IsOpen (readingDomain (HM := HM) q N₀ y) :=
  ContinuousOn.isOpen_inter_preimage
    (fun w hw => (hq w hw).contMDiffAt.continuousAt.continuousWithinAt) hN₀
    (chartAt HM y).open_source

omit hN₀ in
theorem contDiffOn_reading (y : M) :
    ContDiffOn ℝ 1 (fun w => extChartAt I y (q w)) (readingDomain (HM := HM) q N₀ y) :=
  contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (n := 1)).comp
    (fun w hw => ((hq w hw.1).contMDiffAt.of_le (by simp)).contMDiffWithinAt) fun w hw => hw.2

omit hN₀ in
theorem surjective_fderiv_reading (y : M) {w : ℂ × ℂ}
    (hw : w ∈ readingDomain (HM := HM) q N₀ y) :
    Surjective (fderiv ℝ (fun w => extChartAt I y (q w)) w) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_reading ((hq w hw.1).contMDiffAt.mdifferentiableAt (by simp))
    hw.2
  rw [hD.fderiv]
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I)
    (show q w ∈ (extChartAt I y).source by rw [extChartAt_source]; exact hw.2)
  intro e
  obtain ⟨v, hv⟩ := ((hq w hw.1).mfderivToContinuousLinearEquiv (by simp)).surjective (L.symm e)
  refine ⟨v, (hDv v).trans ?_⟩
  rw [← hL]
  exact (congrArg L hv).trans (L.apply_symm_apply e)

omit [IsManifold I ∞ M] in
/-- Countably many charts read the whole domain. -/
theorem exists_countable_readings :
    ∃ C : Set M, C.Countable ∧ N₀ ⊆ ⋃ y ∈ C, readingDomain (HM := HM) q N₀ y := by
  obtain ⟨T, hT, hTe⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun w : N₀ => readingDomain (HM := HM) q N₀ (q w))
    fun w => isOpen_readingDomain hN₀ hq _
  refine ⟨(fun w : N₀ => q w) '' T, hT.image _, fun w hw => ?_⟩
  have h : w ∈ ⋃ i : N₀, readingDomain (HM := HM) q N₀ (q i) :=
    mem_iUnion.2 ⟨⟨w, hw⟩, hw, mem_chart_source HM (q w)⟩
  rw [← hTe] at h
  obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 h
  exact mem_iUnion₂.2 ⟨q i, mem_image_of_mem _ hi, hwi⟩

omit [IsManifold I ∞ M] in
/-- A statement for the parameters in each chart holds for all parameters. -/
theorem ae_of_forall_reading {μ : Measure (Fin 6 → ℂ × ℂ)} {P : M → (Fin 6 → ℂ × ℂ) → Prop}
    {Q : (Fin 6 → ℂ × ℂ) → Prop} (hP : ∀ y, ∀ᵐ A ∂μ, P y A)
    (hPQ : ∀ C : Set M, N₀ ⊆ ⋃ y ∈ C, readingDomain (HM := HM) q N₀ y →
      ∀ A, (∀ y ∈ C, P y A) → Q A) : ∀ᵐ A ∂μ, Q A := by
  obtain ⟨C, hC, hcov⟩ := exists_countable_readings (I := I) (HM := HM) hN₀ hq
  filter_upwards [(ae_ball_iff hC).2 fun y _ => hP y] with A hA using hPQ C hcov A hA

variable [FiniteDimensional ℝ EM] (hM : finrank ℝ EM = 4) (hχ : ContDiff ℝ 1 χ)
  (μ : Measure (Fin 6 → ℂ × ℂ)) [μ.IsAddHaarMeasure]

include hM hχ

omit hM [FiniteDimensional ℝ EM] in
/-- The systems read in the chart at `y`. -/
theorem isRegularSystem_reading {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : M) {n : ℕ} (hn : n ≤ 3) {a : Fin n → X → ℂ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {Ω : Set X} (hΩ : IsOpen Ω)
    (hinj : ∀ x ∈ Ω, ∀ i l, χ (a i x) ≠ 0 → χ (a l x) ≠ 0 → a i x = a l x → i = l)
    {Λ : (Fin n → EM) →L[ℝ] Y}
    (hΛ : ∀ x ∈ Ω, ∀ y', ∃ e, Λ e = y' ∧ ∀ i, χ (a i x) = 0 → e i = 0)
    {c : X → Y} (hc : ContDiffOn ℝ 1 c Ω) :
    IsRegularSystem (fun w => extChartAt I y (q w)) (readingDomain (HM := HM) q N₀ y)
      (fun z : ℂ => (z, (0 : ℂ))) (quadFeatures χ) univ a Ω Λ c where
  isOpen_target := isOpen_readingDomain hN₀ hq y
  contDiffOn_target := contDiffOn_reading hq y
  surjective_fderiv _ hw := surjective_fderiv_reading hq y hw
  contDiffOn_base := (contDiff_id.prodMk contDiff_const).contDiffOn
  contDiffOn_features := (contDiff_quadFeatures hχ).contDiffOn
  isOpen_unknowns := hΩ
  contDiffOn_points i := (ha i).contDiffOn
  mapsTo _ := mapsTo_univ _ _
  linearIndependent x hx := linearIndependent_quadFeatures_ne_zero hn (hinj x hx)
  surjective x hx y' := (hΛ x hx y').imp fun _ he =>
    ⟨he.1, fun i hi => he.2 i (quadFeatures_eq_zero_iff.1 hi)⟩
  contDiffOn_value := hc

/-- **Transverse double points**, also with the fixed part. -/
theorem ae_transverse_double :
    ∀ᵐ A ∂μ, ∀ x y : ℂ, x ≠ y → χ x ≠ 0 → push χ A x ∈ N₀ → push χ A y ∈ N₀ →
      q (push χ A x) = q (push χ A y) → ∀ u w : ℂ,
        (show EM from mfderiv 𝓘(ℝ, ℂ) I (fun z => q (push χ A z)) x u) =
          mfderiv 𝓘(ℝ, ℂ) I (fun z => q (push χ A z)) y w → u = 0 ∧ w = 0 := by
  let a : Fin 2 → ℂ × ℂ → ℂ := ![Prod.fst, Prod.snd]
  let Ω : Set (ℂ × ℂ) := {z | z.1 ≠ z.2 ∧ χ z.1 ≠ 0}
  let Λ : (Fin 2 → EM) →L[ℝ] EM :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => EM) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => EM) 1
  have hS : ∀ y, IsRegularSystem (fun w => extChartAt I y (q w))
      (readingDomain (HM := HM) q N₀ y) (fun z : ℂ => (z, (0 : ℂ))) (quadFeatures χ) univ a Ω Λ
      0 := fun y =>
    isRegularSystem_reading hN₀ hq hχ y (by norm_num)
      (fun i => by fin_cases i <;> [exact contDiff_fst; exact contDiff_snd])
      ((isOpen_ne_fun continuous_fst continuous_snd).inter
        (isOpen_ne_fun (hχ.continuous.comp continuous_fst) continuous_const))
      (fun z hz i l _ _ h => by
        fin_cases i <;> fin_cases l <;> simp_all [a, eq_comm])
      (fun z hz y' => ⟨![y', 0], by simp [Λ], fun i hi => by
        fin_cases i
        · exact absurd hi hz.2
        · rfl⟩) contDiffOn_const
  refine ae_of_forall_reading (I := I) hN₀ hq
    (fun y => ae_injective_fderiv_coincidence μ (hS y) (by simp [hM, Complex.finrank_real_complex]))
    fun C hC A hA x y hxy hx hxN hyN heq u w huw => ?_
  obtain ⟨y₀, hy₀, hxy₀⟩ := mem_iUnion₂.1 (hC hxN)
  have hyy₀ : push χ A y ∈ readingDomain (HM := HM) q N₀ y₀ :=
    ⟨hyN, by rw [mem_preimage, ← heq]; exact hxy₀.2⟩
  have hin : ∀ i, featurePerturb (fun z : ℂ => (z, (0 : ℂ))) (quadFeatures χ) A (a i (x, y)) ∈
      readingDomain (HM := HM) q N₀ y₀ := fun i => by
    fin_cases i
    exacts [hxy₀, hyy₀]
  have h0 : coincidence (fun w => extChartAt I y₀ (q w)) (fun z : ℂ => (z, (0 : ℂ)))
      (quadFeatures χ) a Λ 0 (A, (x, y)) = 0 := by
    simp only [coincidence, Λ, a, sub_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, sub_zero]
    exact sub_eq_zero.2 (congrArg (extChartAt I y₀) heq)
  have hinj := hA y₀ hy₀ (x, y) ⟨hxy, hx⟩ hin h0
  have hd : ∀ z, push χ A z ∈ N₀ →
      MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z => q (push χ A z)) z := fun z hz =>
    ((hq _ hz).contMDiffAt.mdifferentiableAt (by simp)).comp z
      ((contDiff_push hχ A).differentiable one_ne_zero z).mdifferentiableAt
  obtain ⟨Lx, hLx, hLx'⟩ := hasFDerivAt_reading (hd x hxN) hxy₀.2
  obtain ⟨Ly, hLy, hLy'⟩ := hasFDerivAt_reading (hd y hyN) hyy₀.2
  have hD : HasFDerivAt (fun z : ℂ × ℂ => extChartAt I y₀ (q (push χ A z.1)) -
      extChartAt I y₀ (q (push χ A z.2))) _ (x, y) :=
    (hLx.comp (x, y) (hasFDerivAt_fst (𝕜 := ℝ))).sub
      (hLy.comp (x, y) (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [show (fun z => coincidence (fun w => extChartAt I y₀ (q w)) (fun z : ℂ => (z, (0 : ℂ)))
      (quadFeatures χ) a Λ 0 (A, z)) = (fun z : ℂ × ℂ => extChartAt I y₀ (q (push χ A z.1)) -
        extChartAt I y₀ (q (push χ A z.2))) from funext fun z => by
      simp [coincidence, Λ, a, push], hD.fderiv] at hinj
  have h2 := @hinj (u, w) 0 ?_
  · exact Prod.mk_eq_zero.1 h2
  · rw [map_zero]
    show Lx u - Ly w = 0
    rw [sub_eq_zero, hLx', hLy']
    have key : ∀ (p p' : M) (v v' : EM), p = p' → v = v' →
        (mfderiv I 𝓘(ℝ, EM) (extChartAt I y₀) p v : EM) =
          mfderiv I 𝓘(ℝ, EM) (extChartAt I y₀) p' v' := by
      rintro p _ v _ rfl rfl
      rfl
    exact key _ _ _ _ heq huw

/-- **No triple points**, two of the three being moved. -/
theorem ae_not_triple :
    ∀ᵐ A ∂μ, ∀ x y z : ℂ, x ≠ y → x ≠ z → y ≠ z → χ x ≠ 0 → χ y ≠ 0 → push χ A x ∈ N₀ →
      push χ A y ∈ N₀ → push χ A z ∈ N₀ → q (push χ A x) = q (push χ A z) →
        q (push χ A y) ≠ q (push χ A z) := by
  let a : Fin 3 → (ℂ × ℂ) × ℂ → ℂ := ![fun p => p.1.1, fun p => p.1.2, fun p => p.2]
  let Ω : Set ((ℂ × ℂ) × ℂ) :=
    {p | (p.1.1 ≠ p.1.2 ∧ p.1.1 ≠ p.2 ∧ p.1.2 ≠ p.2) ∧ χ p.1.1 ≠ 0 ∧ χ p.1.2 ≠ 0}
  let Λ : (Fin 3 → EM) →L[ℝ] EM × EM :=
    let v : Fin 3 → (Fin 3 → EM) →L[ℝ] EM := fun i => ContinuousLinearMap.proj i
    (v 0 - v 2).prod (v 1 - v 2)
  have hΩ : IsOpen Ω := by
    refine IsOpen.inter (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) (IsOpen.inter ?_ ?_)
    iterate 3 exact isOpen_ne_fun (by fun_prop) (by fun_prop)
    iterate 2 exact isOpen_ne_fun (hχ.continuous.comp (by fun_prop)) continuous_const
  have hS : ∀ y, IsRegularSystem (fun w => extChartAt I y (q w))
      (readingDomain (HM := HM) q N₀ y) (fun z : ℂ => (z, (0 : ℂ))) (quadFeatures χ) univ a Ω Λ
      0 := fun y =>
    isRegularSystem_reading hN₀ hq hχ y le_rfl
      (fun i => by fin_cases i <;> simp [a] <;> fun_prop) hΩ
      (fun p hp i l _ _ h => by
        obtain ⟨⟨h01, h02, h12⟩, -, -⟩ := hp
        fin_cases i <;> fin_cases l <;> simp_all [a, eq_comm])
      (fun p hp y' => ⟨![y'.1, y'.2, 0], by simp [Λ], fun i hi => by
        fin_cases i
        · exact absurd hi hp.2.1
        · exact absurd hi hp.2.2
        · rfl⟩) contDiffOn_const
  refine ae_of_forall_reading (I := I) hN₀ hq
    (fun y => ae_coincidence_ne_zero μ (hS y) (by simp [hM, Complex.finrank_real_complex]))
    fun C hC A hA x y z hxy hxz hyz hx hy hxN hyN hzN hxz' hyz' => ?_
  obtain ⟨y₀, hy₀, hzy₀⟩ := mem_iUnion₂.1 (hC hzN)
  refine hA y₀ hy₀ ((x, y), z) ⟨⟨hxy, hxz, hyz⟩, hx, hy⟩ (fun i => ?_) ?_
  · fin_cases i
    · exact ⟨hxN, show q (push χ A x) ∈ (chartAt HM y₀).source by rw [hxz']; exact hzy₀.2⟩
    · exact ⟨hyN, show q (push χ A y) ∈ (chartAt HM y₀).source by rw [hyz']; exact hzy₀.2⟩
    · exact hzy₀
  · simp only [coincidence, Λ, a, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.proj_apply, Pi.zero_apply, sub_zero]
    exact Prod.ext (sub_eq_zero.2 (congrArg (extChartAt I y₀) hxz'))
      (sub_eq_zero.2 (congrArg (extChartAt I y₀) hyz'))

variable {c : EC → M} {U : Set EC} [FiniteDimensional ℝ EC]

omit hM hq hN₀ hχ [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EC] in
/-- A surface read in the chart at `y`. -/
theorem contDiffOn_surfaceReading (hU : IsOpen U) (hc : ContMDiffOn 𝓘(ℝ, EC) I 1 c U) (y : M) :
    IsOpen (U ∩ c ⁻¹' (chartAt HM y).source) ∧
      ContDiffOn ℝ 1 (fun s => extChartAt I y (c s)) (U ∩ c ⁻¹' (chartAt HM y).source) :=
  ⟨hc.continuousOn.isOpen_inter_preimage hU (chartAt HM y).open_source,
    contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (n := 1)).comp
      (hc.mono inter_subset_left) fun _ hs => hs.2⟩

/-- **A given surface** is met transversally by the moved part. -/
theorem ae_transverse_surface (hU : IsOpen U) (hc : ContMDiffOn 𝓘(ℝ, EC) I 1 c U)
    (hC : finrank ℝ EC = 2) :
    ∀ᵐ A ∂μ, ∀ x : ℂ, χ x ≠ 0 → push χ A x ∈ N₀ → ∀ s ∈ U, q (push χ A x) = c s →
      ∀ (u : ℂ) (w : EC), (show EM from mfderiv 𝓘(ℝ, ℂ) I (fun z => q (push χ A z)) x u) =
          mfderiv 𝓘(ℝ, EC) I c s w → u = 0 ∧ w = 0 := by
  let a : Fin 1 → ℂ × EC → ℂ := fun _ => Prod.fst
  let Λ : (Fin 1 → EM) →L[ℝ] EM := ContinuousLinearMap.proj 0
  have hS : ∀ y, IsRegularSystem (fun w => extChartAt I y (q w))
      (readingDomain (HM := HM) q N₀ y) (fun z : ℂ => (z, (0 : ℂ))) (quadFeatures χ) univ a
      {z | χ z.1 ≠ 0 ∧ z.2 ∈ U ∩ c ⁻¹' (chartAt HM y).source} Λ
      (fun z => extChartAt I y (c z.2)) := fun y => by
    obtain ⟨ho, hcd⟩ := contDiffOn_surfaceReading hU hc y
    exact isRegularSystem_reading hN₀ hq hχ y (by norm_num) (fun _ => contDiff_fst)
      ((isOpen_ne_fun (hχ.continuous.comp continuous_fst) continuous_const).inter
        (ho.preimage continuous_snd))
      (fun _ _ i l _ _ _ => Subsingleton.elim i l)
      (fun z hz y' => ⟨fun _ => y', rfl, fun i hi => absurd hi hz.1⟩)
      (hcd.comp contDiff_snd.contDiffOn fun z hz => hz.2)
  refine ae_of_forall_reading (I := I) hN₀ hq
    (fun y => ae_injective_fderiv_coincidence μ (hS y)
      (by simp [hM, hC, Complex.finrank_real_complex]))
    fun C hCc A hA x hx hxN s hs heq u w huw => ?_
  obtain ⟨y₀, hy₀, hxy₀⟩ := mem_iUnion₂.1 (hCc hxN)
  have hsy₀ : c s ∈ (chartAt HM y₀).source := by rw [← heq]; exact hxy₀.2
  have h0 : coincidence (fun w => extChartAt I y₀ (q w)) (fun z : ℂ => (z, (0 : ℂ)))
      (quadFeatures χ) a Λ (fun z => extChartAt I y₀ (c z.2)) (A, (x, s)) = 0 :=
    sub_eq_zero.2 (congrArg (extChartAt I y₀) heq)
  have hinj := hA y₀ hy₀ (x, s) ⟨hx, hs, hsy₀⟩ (fun _ => hxy₀) h0
  have hdx : MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z => q (push χ A z)) x :=
    ((hq _ hxN).contMDiffAt.mdifferentiableAt (by simp)).comp x
      ((contDiff_push hχ A).differentiable one_ne_zero x).mdifferentiableAt
  have hds : MDifferentiableAt 𝓘(ℝ, EC) I c s :=
    ((hc s hs).contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt one_ne_zero
  obtain ⟨Lx, hLx, hLx'⟩ := hasFDerivAt_reading hdx hxy₀.2
  obtain ⟨Ls, hLs, hLs'⟩ := hasFDerivAt_reading hds hsy₀
  have hD : HasFDerivAt (fun z : ℂ × EC => extChartAt I y₀ (q (push χ A z.1)) -
      extChartAt I y₀ (c z.2)) _ (x, s) :=
    (hLx.comp (x, s) (hasFDerivAt_fst (𝕜 := ℝ))).sub
      (hLs.comp (x, s) (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [show (fun z => coincidence (fun w => extChartAt I y₀ (q w)) (fun z : ℂ => (z, (0 : ℂ)))
      (quadFeatures χ) a Λ (fun z => extChartAt I y₀ (c z.2)) (A, z)) =
      (fun z : ℂ × EC => extChartAt I y₀ (q (push χ A z.1)) - extChartAt I y₀ (c z.2)) from rfl,
    hD.fderiv] at hinj
  have h2 := @hinj (u, w) 0 ?_
  · exact Prod.mk_eq_zero.1 h2
  · rw [map_zero]
    show Lx u - Ls w = 0
    rw [sub_eq_zero, hLx', hLs']
    have hb : q (push χ A x) = c s := heq
    rw [hb]
    exact congrArg _ huw

/-- **No double point of the moved part lies on a given surface.** -/
theorem ae_not_double_on_surface (hU : IsOpen U) (hc : ContMDiffOn 𝓘(ℝ, EC) I 1 c U)
    (hC : finrank ℝ EC ≤ 2) :
    ∀ᵐ A ∂μ, ∀ x y : ℂ, x ≠ y → χ x ≠ 0 → χ y ≠ 0 → push χ A x ∈ N₀ → push χ A y ∈ N₀ →
      ∀ s ∈ U, q (push χ A x) = c s → q (push χ A y) ≠ c s := by
  let a : Fin 2 → (ℂ × ℂ) × EC → ℂ := ![fun p => p.1.1, fun p => p.1.2]
  let Λ : (Fin 2 → EM) →L[ℝ] (Fin 2 → EM) := ContinuousLinearMap.id ℝ _
  have hS : ∀ y, IsRegularSystem (fun w => extChartAt I y (q w))
      (readingDomain (HM := HM) q N₀ y) (fun z : ℂ => (z, (0 : ℂ))) (quadFeatures χ) univ a
      {z | (z.1.1 ≠ z.1.2 ∧ χ z.1.1 ≠ 0 ∧ χ z.1.2 ≠ 0) ∧
        z.2 ∈ U ∩ c ⁻¹' (chartAt HM y).source} Λ
      (fun z _ => extChartAt I y (c z.2)) := fun y => by
    obtain ⟨ho, hcd⟩ := contDiffOn_surfaceReading hU hc y
    refine isRegularSystem_reading hN₀ hq hχ y (by norm_num)
      (fun i => by fin_cases i <;> simp [a] <;> fun_prop) ?_
      (fun p hp i l _ _ h => by
        obtain ⟨⟨h01, -, -⟩, -⟩ := hp
        fin_cases i <;> fin_cases l <;> simp_all [a, eq_comm])
      (fun p hp y' => ⟨y', rfl, fun i hi => ?_⟩)
      (contDiffOn_pi.2 fun _ => hcd.comp contDiff_snd.contDiffOn fun z hz => hz.2)
    · refine IsOpen.inter (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) (ho.preimage continuous_snd)
      · exact isOpen_ne_fun (by fun_prop) (by fun_prop)
      · exact isOpen_ne_fun (hχ.continuous.comp (by fun_prop)) continuous_const
      · exact isOpen_ne_fun (hχ.continuous.comp (by fun_prop)) continuous_const
    · fin_cases i
      · exact absurd hi hp.1.2.1
      · exact absurd hi hp.1.2.2
  refine ae_of_forall_reading (I := I) hN₀ hq
    (fun y => ae_coincidence_ne_zero μ (hS y)
      (by simp [hM, Complex.finrank_real_complex, Module.finrank_pi_fintype]; omega))
    fun C hCc A hA x y hxy hx hy hxN hyN s hs hxs hys => ?_
  obtain ⟨y₀, hy₀, hxy₀⟩ := mem_iUnion₂.1 (hCc hxN)
  have hsy₀ : c s ∈ (chartAt HM y₀).source := by rw [← hxs]; exact hxy₀.2
  refine hA y₀ hy₀ ((x, y), s) ⟨⟨hxy, hx, hy⟩, hs, hsy₀⟩ (fun i => ?_) (sub_eq_zero.2 ?_)
  · fin_cases i
    · exact hxy₀
    · exact ⟨hyN, show q (push χ A y) ∈ (chartAt HM y₀).source by rw [hys]; exact hsy₀⟩
  · funext i
    fin_cases i
    · exact congrArg (extChartAt I y₀) hxs
    · exact congrArg (extChartAt I y₀) hys

/-- **Given curves and points are missed** by the moved part. -/
theorem ae_ne_of_finrank_lt (hU : IsOpen U) (hc : ContMDiffOn 𝓘(ℝ, EC) I 1 c U)
    (hC : finrank ℝ EC < 2) :
    ∀ᵐ A ∂μ, ∀ x : ℂ, χ x ≠ 0 → push χ A x ∈ N₀ → ∀ s ∈ U, q (push χ A x) ≠ c s := by
  let a : Fin 1 → ℂ × EC → ℂ := fun _ => Prod.fst
  let Λ : (Fin 1 → EM) →L[ℝ] EM := ContinuousLinearMap.proj 0
  have hS : ∀ y, IsRegularSystem (fun w => extChartAt I y (q w))
      (readingDomain (HM := HM) q N₀ y) (fun z : ℂ => (z, (0 : ℂ))) (quadFeatures χ) univ a
      {z | χ z.1 ≠ 0 ∧ z.2 ∈ U ∩ c ⁻¹' (chartAt HM y).source} Λ
      (fun z => extChartAt I y (c z.2)) := fun y => by
    obtain ⟨ho, hcd⟩ := contDiffOn_surfaceReading hU hc y
    exact isRegularSystem_reading hN₀ hq hχ y (by norm_num) (fun _ => contDiff_fst)
      ((isOpen_ne_fun (hχ.continuous.comp continuous_fst) continuous_const).inter
        (ho.preimage continuous_snd))
      (fun _ _ i l _ _ _ => Subsingleton.elim i l)
      (fun z hz y' => ⟨fun _ => y', rfl, fun i hi => absurd hi hz.1⟩)
      (hcd.comp contDiff_snd.contDiffOn fun z hz => hz.2)
  refine ae_of_forall_reading (I := I) hN₀ hq
    (fun y => ae_coincidence_ne_zero μ (hS y)
      (by simp [hM, Complex.finrank_real_complex]; omega))
    fun C hCc A hA x hx hxN s hs heq => ?_
  obtain ⟨y₀, hy₀, hxy₀⟩ := mem_iUnion₂.1 (hCc hxN)
  have hsy₀ : c s ∈ (chartAt HM y₀).source := by rw [← heq]; exact hxy₀.2
  exact hA y₀ hy₀ (x, s) ⟨hx, hs, hsy₀⟩ (fun _ => hxy₀)
    (sub_eq_zero.2 (congrArg (extChartAt I y₀) heq))

end Reading

end DiscEmbedding
