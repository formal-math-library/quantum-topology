/-
The sum over the places of the transpose of a generalised Laplacian, in coordinates.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.PowerChart
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.TransposeSymbol

/-!
# The sum over the places in coordinates

In coordinates on a power of the manifold the sum over the places of the transpose of a
generalised Laplacian, less the Laplacian of the coordinates on the complement of the external
power, is an operator of order two whose symbol at the centre is definite.

## Main definitions

* `BVTheory.PowerChart.lift`: an array given in the coordinates.

## Main results

* `BVTheory.IsGeneralisedLaplacian.exists_slotSum_form`: the operator.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set Function EllipticTorus DifferentialOperator

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M} {μ : Measure M} {k : ℕ} {x₀ : Fin k → M}
  {O : Set (Fin k → M)}

namespace PowerChart

variable (C : PowerChart n μ x₀ O)

/-- The coordinates of a point of the power. -/
def point (x : Fin k → M) : Fin k × Fin n → ℝ :=
  fun p => C.coord p.1 (x p.1) p.2

/-- The coordinates are smooth. -/
theorem contMDiff_point : ContMDiff (powModel n k) 𝓘(ℝ, Fin k × Fin n → ℝ) ∞ C.point :=
  contMDiff_pi_space.2 fun p =>
    (contMDiff_pi_space.1 (C.contMDiff_coord p.1) p.2).comp (contMDiff_pow_apply p.1)

/-- An array given in the coordinates, cut off. -/
def lift (g : (Fin k × Fin n → ℝ) → (Fin k → Fin E.size) → ℝ) : Kernel E k :=
  fun x α => C.cutoff x * g (C.point x) α

/-- A lift is a test array. -/
theorem isTestKernel_lift [T2Space M] {g : (Fin k × Fin n → ℝ) → (Fin k → Fin E.size) → ℝ}
    (hg : ContDiff ℝ ∞ g) : IsTestKernel (C.lift g : Kernel E k) :=
  ⟨contMDiff_pi_space.2 fun α =>
      C.contMDiff_cutoff.mul ((contDiff_pi.1 hg α).contMDiff.comp C.contMDiff_point),
    HasCompactSupport.intro C.hasCompactSupport_cutoff fun x hx => funext fun α => by
      simp [lift, image_eq_zero_of_notMem_tsupport hx]⟩

/-- The lift of a map supported in the coordinate domain is supported in the window. -/
theorem tsupport_lift_subset {g : (Fin k × Fin n → ℝ) → (Fin k → Fin E.size) → ℝ}
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ C.domain) [T2Space M] :
    tsupport (C.lift g : Kernel E k) ⊆ C.param '' tsupport g := by
  refine closure_minimal (fun x hx => ?_) (hgc.image C.contMDiff_param.continuous).isClosed
  obtain ⟨α, hα⟩ := Function.ne_iff.1 hx
  have h : C.cutoff x * g (C.point x) α ≠ 0 := hα
  have h1 : C.point x ∈ tsupport g := subset_tsupport _ fun h0 => by simp [h0] at h
  exact ⟨_, h1, C.param_coord x (C.mem_of_cutoff_ne_zero x (left_ne_zero_of_mul h) (hgU h1))⟩

end PowerChart

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

omit [MeasurableSpace M] in
/-- An operator in one place does not enlarge the support. -/
theorem IsFieldOperator.tsupport_applyAt_subset {A : FieldOp E} {d : ℤ}
    (hA : IsFieldOperator d A) (d' : ℤ) (i : Fin k) {s : Kernel E k} (hs : IsSmoothKernel s) :
    tsupport (applyAt d' A i s) ⊆ tsupport s :=
  fun x hx => by_contra fun hn => notMem_tsupport_iff_eventuallyEq.2
    ((hA.applyAt_congr_nhds d' i hs isSmoothKernel_zero
      (notMem_tsupport_iff_eventuallyEq.1 hn)).trans (Eventually.of_forall fun y => by
        simpa using congrFun (hA.applyAt_smul d' i 0 (isSmoothKernel_zero (k := k) (E := E))) y)) hx

omit [MeasurableSpace M] [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- An operator of order two in one place kills at a point a product with three functions that
vanish there. -/
theorem applyAt_prod_smul_eq_zero {A : FieldOp E} (hA : IsDiffOpOfOrder (𝓡 n) 2 A) (i : Fin k)
    {fs : List ((Fin k → M) → ℝ)} (hlen : fs.length = 3)
    (hf : ∀ f ∈ fs, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ f) {x : Fin k → M}
    (hx : ∀ f ∈ fs, f x = 0) {s : Kernel E k} (hs : IsSmoothKernel s) (α : Fin k → Fin E.size) :
    applyAt 0 A i (fs.prod • s) x α = 0 := by
  let F : ((Fin k → M) → ℝ) → M → ℝ := fun f y => f (update x i y)
  have e : slotField i x α (fs.prod • s) = (fs.map F).prod • slotField i x α s := by
    funext y c
    simp [slotField, Pi.list_prod_apply, F, List.map_map, Function.comp_def]
  rw [applyAt_eq, e, hA.apply_prod_smul_eq_zero (by simpa using hlen) (fun f hf' => ?_)
    (fun f hf' => ?_) (hs.contMDiff_slotField i x α)]
  · simp
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf'
    exact (hf f₀ hf₀).comp ((contMDiff_update i).comp (contMDiff_const.prodMk contMDiff_id))
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf'
    simpa [F] using hx f₀ hf₀

variable [BorelSpace M] {D : FieldOp E}

/-- The complement of the external power at a point, as a linear map of arrays. -/
def projectComplement (E : FieldBundle n M) (x : Fin k → M) :
    ((Fin k → Fin E.size) → ℝ) →L[ℝ] ((Fin k → Fin E.size) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v - E.projectKernel (fun _ => v) x
      map_add' := fun v w => funext fun α => by
        simp only [Pi.sub_apply, Pi.add_apply, FieldBundle.projectKernel, mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c v => funext fun α => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, FieldBundle.projectKernel,
          RingHom.id_apply, mul_sub, Finset.mul_sum, mul_left_comm c] }

/-- **The sum over the places in coordinates.**  Less the coordinate Laplacian on the complement
of the external power it is an operator of order two, definite at the centre. -/
theorem IsGeneralisedLaplacian.exists_slotSum_form (hμ : IsSmoothPositiveDensity n μ)
    (hD : IsGeneralisedLaplacian D) (hDf : IsFieldOperator 0 D) (C : PowerChart n μ x₀ O) :
    ∃ c : (Fin k × Fin n → ℕ) → (Fin k × Fin n → ℝ) →
        ((Fin k → Fin E.size) → ℝ) →L[ℝ] ((Fin k → Fin E.size) → ℝ),
      (∀ γ ∈ multiIndices (Fin k × Fin n) 2, ContDiffOn ℝ ∞ (c γ) C.domain) ∧
      (∀ ξ : Fin k × Fin n → ℝ, ξ ≠ 0 → ∀ v : (Fin k → Fin E.size) → ℝ,
        ∑ α, v α * (∑ γ ∈ (multiIndices (Fin k × Fin n) 2).filter (fun γ => degree γ = 2),
          realMonomial γ ξ • c γ (C.point x₀) v) α = 0 → v = 0) ∧
      ∀ g : (Fin k × Fin n → ℝ) → (Fin k → Fin E.size) → ℝ, ContDiff ℝ ∞ g → ∀ z ∈ C.domain,
        ∑ γ ∈ multiIndices (Fin k × Fin n) 2, c γ z (multiPartial γ g z) =
          (∑ i, applyAt 0 (BVTheory.transpose μ D) i (C.lift g) (C.param z)) -
            projectComplement E (C.param z) (∑ p, multiPartial (Pi.single p 2) g z) := by
  classical
  set B := BVTheory.transpose μ D
  have hBf : IsFieldOperator (-0) B := hDf.isFieldOperator_transpose hμ
  have hB : IsDiffOpOfOrder (𝓡 n) 2 B := (hD.isDiffOp.transpose_spec hμ).2.1
  let Λ : (Fin k × Fin n → ℝ) → ((Fin k × Fin n → ℝ) → (Fin k → Fin E.size) → ℝ) →
      (Fin k → Fin E.size) → ℝ :=
    fun z g => ∑ i, applyAt 0 B i (C.lift g) (C.param z)
  have hjet : ∀ z ∈ C.domain, IsJetFunctional ℝ 2 z (Λ z) := by
    intro z hz
    refine ⟨fun f g hf hg => ?_, fun a f hf => ?_, fun γ hγ g hg => ?_⟩
    · have e : C.lift (E := E) (fun y => f y + g y) = C.lift f + C.lift g :=
        funext fun x => funext fun α => mul_add _ _ _
      simp only [Λ, e, hBf.applyAt_add 0 _ (C.isTestKernel_lift hf).1 (C.isTestKernel_lift hg).1,
        Pi.add_apply, Finset.sum_add_distrib]
    · have e : C.lift (E := E) (fun y => a • f y) = a • C.lift f :=
        funext fun x => funext fun α => mul_left_comm _ _ _
      simp only [Λ, e, hBf.applyAt_smul 0 _ a (C.isTestKernel_lift hf).1, Pi.smul_apply,
        Finset.smul_sum]
    · let F : Fin k × Fin n → (Fin k → M) → ℝ := fun p x => C.point x p - z p
      have e : C.lift (E := E) (fun y => coordMonomial γ (y - z) • g y) =
          ((indexList γ).map F).prod • C.lift g := by
        funext x α
        have hp : ((indexList γ).map F).prod x = coordMonomial γ (C.point x - z) := by
          rw [Pi.list_prod_apply, List.map_map, coordMonomial, ← prod_map_indexList]
          simp [Function.comp_def, F, Pi.sub_def]
        simp only [PowerChart.lift, Pi.smul_apply, smul_eq_mul, Pi.smul_apply', hp]
        ring
      refine Finset.sum_eq_zero fun i _ => funext fun α => ?_
      rw [e]
      refine applyAt_prod_smul_eq_zero hB i (by rw [List.length_map, length_indexList]; exact hγ)
        (fun f hf => ?_) (fun f hf => ?_) (C.isTestKernel_lift hg).1 α
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
        exact (contMDiff_pi_space.1 C.contMDiff_point p).sub contMDiff_const
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
        exact sub_eq_zero.2 (congrFun (C.coord_param z hz) p)
  have hsm : ∀ γ ∈ multiIndices (Fin k × Fin n) 2, ∀ v : (Fin k → Fin E.size) → ℝ,
      ContDiffOn ℝ ∞ (fun z => Λ z fun y => coordMonomial γ y • v) C.domain := fun γ _ v => by
    have hm : ContDiff ℝ ∞ fun y : Fin k × Fin n → ℝ => coordMonomial γ y • v := by
      simpa using IsJetFunctional.contDiff_monomial_smul_const γ 0 v
    exact (ContDiff.sum fun i _ => contMDiff_iff_contDiff.1
      ((hBf.isSmoothKernel_applyAt 0 i (C.isTestKernel_lift hm).1).comp
        C.contMDiff_param)).contDiffOn
  obtain ⟨a, ha, hform⟩ := exists_smooth_coefficients hjet hsm
  let Q : (Fin k × Fin n → ℝ) → ((Fin k → Fin E.size) → ℝ) →L[ℝ] ((Fin k → Fin E.size) → ℝ) :=
    fun z => projectComplement E (C.param z)
  have hQ : ContDiffOn ℝ ∞ Q C.domain := contDiffOn_clm_of_apply fun v => by
    have hv : IsSmoothKernel (fun _ => v : Kernel E k) := contMDiff_const
    exact (contMDiff_iff_contDiff.1 ((contMDiff_const.sub hv.projectKernel).comp
      C.contMDiff_param)).contDiffOn
  let T : (Fin k × Fin n → ℕ) → Fin k × Fin n → Prop := fun γ p => γ = Pi.single p 2
  refine ⟨fun γ z => a γ z - ∑ p, if T γ p then Q z else 0, fun γ hγ => ?_, fun ξ hξ v h => ?_,
    fun g hg z hz => ?_⟩
  · refine (ha γ hγ).sub (ContDiffOn.sum fun p _ => ?_)
    split_ifs
    exacts [hQ, contDiffOn_const]
  · set z₀ := C.point x₀
    have hz₀ : z₀ ∈ C.domain := C.mapsTo_window x₀ C.mem_window
    have hx₀ : C.param z₀ = x₀ := C.param_coord x₀ C.mem_window
    -- the symbol of the sum over the places, from its value on the square of a function
    let ℓ : (Fin k × Fin n → ℝ) →L[ℝ] ℝ :=
      ∑ p, ξ p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k × Fin n => ℝ) p
    let hf : Fin k → M → ℝ := fun i y =>
      ∑ l, ξ (i, l) * C.coord i y l + -∑ l, ξ (i, l) * z₀ (i, l)
    have hfs : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (hf i) := fun i =>
      (contMDiff_finsetSum fun l _ =>
        contMDiff_const.mul (contMDiff_pi_space.1 (C.contMDiff_coord i) l)).add contMDiff_const
    have hf0 : ∀ i, hf i (x₀ i) = 0 := fun i => by
      simp [hf, z₀, PowerChart.point]
    choose q hq hqs using fun i => hD.exists_transpose_symbol hμ (x₀ i)
    let G : Fin k → ℝ := fun i => q i (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (hf i) (x₀ i))
    have hslot : ∀ i α, applyAt 0 B i (C.lift fun y => ℓ (y - z₀) ^ 2 • v) x₀ α =
        -2 * G i * E.slotProject x₀ i v α := by
      intro i α
      let w : M → Fin E.size → ℝ := fun y c => C.cutoff (update x₀ i y) * v (update α i c)
      have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w := contMDiff_pi_space.2 fun c =>
        (C.contMDiff_cutoff.comp ((contMDiff_update i).comp
          (contMDiff_const.prodMk contMDiff_id))).mul contMDiff_const
      have hl : ∀ y, ℓ (C.point (update x₀ i y) - z₀) = hf i y := fun y => by
        simp only [ℓ, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
          smul_eq_mul]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => ?_)
          (fun h => absurd (Finset.mem_univ i) h)]
        · simp [hf, PowerChart.point, mul_sub, Finset.sum_sub_distrib, ← sub_eq_add_neg]
        · simp [z₀, PowerChart.point, update_of_ne hj]
      have e : slotField i x₀ α (C.lift fun y => ℓ (y - z₀) ^ 2 • v) = (hf i * hf i) • w := by
        funext y c
        simp only [slotField, PowerChart.lift, Pi.smul_apply, smul_eq_mul, Pi.smul_apply',
          Pi.mul_apply, w, hl]
        ring
      rw [applyAt_eq, zero_mul, zpow_zero, one_mul, e]
      show BVTheory.transpose μ D ((hf i * hf i) • w) (x₀ i) (α i) = _
      rw [hqs i (hf i) (hfs i) (hf0 i) w hw]
      simp [G, w, FieldBundle.slotProject, Matrix.mulVec, dotProduct,
        C.cutoff_eq_one x₀ C.mem_window, mul_assoc]
    have htop : ∑ γ ∈ (multiIndices (Fin k × Fin n) 2).filter (fun γ => degree γ = 2),
        realMonomial γ ξ • a γ z₀ v = fun α => -∑ i, G i * E.slotProject x₀ i v α := by
      have h2 := (hjet z₀ hz₀).apply_linear_pow ℓ v
      have hcoef : ∀ γ ∈ multiIndices (Fin k × Fin n) 2,
          (hjet z₀ hz₀).coefficient γ v = a γ z₀ v := fun γ hγ => by
        rw [(hjet z₀ hz₀).coefficient_eq (a := fun γ => (a γ z₀).toLinearMap)
          (fun u hu => hform z₀ hz₀ u hu) hγ]
        rfl
      have hℓ : ∀ p, ℓ (coordVector p) = ξ p := fun p => by
        simp [ℓ, coordVector, Pi.single_apply]
      funext α
      have h3 := congrFun h2 α
      simp only [Λ, hx₀, Finset.sum_apply, hslot, hℓ] at h3
      rw [Finset.sum_apply, Finset.sum_filter]
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h3
      rw [Finset.sum_congr rfl
          (g := fun γ => 2 * if degree γ = 2 then (realMonomial γ ξ • a γ z₀ v) α else 0)
          fun γ hγ => by
            by_cases e : ∑ p, γ p = 2
            · simp [e, degree, realMonomial, mul_assoc]
              left
              convert congrFun (hcoef γ hγ) α
              exact hx₀.symm
            · simp [e, degree],
        ← Finset.mul_sum] at h3
      have h5 : ∑ i, -2 * G i * E.slotProject x₀ i v α =
          -2 * ∑ i, G i * E.slotProject x₀ i v α := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      linarith
    have hext : ∑ γ ∈ (multiIndices (Fin k × Fin n) 2).filter (fun γ => degree γ = 2),
        realMonomial γ ξ • (∑ p, if T γ p then Q z₀ else 0) v =
          (∑ p, ξ p ^ 2) • (v - E.projectKernel (fun _ => v) x₀) := by
      simp only [sum_apply, Finset.smul_sum]
      rw [Finset.sum_comm, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp : Pi.single p 2 ∈ (multiIndices (Fin k × Fin n) 2).filter fun γ => degree γ = 2 :=
        Finset.mem_filter.2 ⟨mem_multiIndices.2 (by simp), by simp [degree]⟩
      rw [Finset.sum_eq_single_of_mem _ hp fun γ _ hne => by simp [T, hne]]
      have hm : realMonomial (Pi.single p 2) ξ = ξ p ^ 2 := by
        rw [realMonomial, Finset.prod_eq_single p (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          (fun h => absurd (Finset.mem_univ p) h), Pi.single_eq_same]
      simp only [T, if_true, hm, Q, hx₀]
      rfl
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hξ
    have hGp : 0 < G p.1 := hq p.1 _ (C.mfderiv_coord_ne_zero p.1 (fun l => ξ (p.1, l))
      (Function.ne_iff.2 ⟨p.2, hp⟩) _)
    have hG0 : ∀ i, 0 ≤ G i := fun i => (hq i).nonneg _
    have ht : 0 < ∑ p, ξ p ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hp)
      (Finset.single_le_sum (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ p))
    refine eq_zero_of_sum_slotProject_eq_zero x₀ p.1 v hG0 hGp ht ?_
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun α _ => ?_) h
    simp only [sub_apply, smul_sub, Finset.sum_sub_distrib, htop, hext]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hmem : ∀ p : Fin k × Fin n, Pi.single p 2 ∈ multiIndices (Fin k × Fin n) 2 := fun p =>
      mem_multiIndices.2 (by simp)
    simp only [sub_apply, Finset.sum_sub_distrib]
    rw [← hform z hz g hg, map_sum]
    refine congrArg₂ (· - ·) rfl ?_
    simp only [sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single_of_mem _ (hmem p) fun γ _ hne => by simp [T, hne]]
    simp [T, Q]

end BVTheory
