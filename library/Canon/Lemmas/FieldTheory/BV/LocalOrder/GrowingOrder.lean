/-
An interaction on the line whose order grows towards infinity.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Operators
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Coordinates
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Glue
import Canon.Lemmas.FieldTheory.BV.SymplecticLine
import Canon.Lemmas.FurtherTheory.BV.InteractionDifferential

/-!
# An interaction of growing order

Near the natural number `j` the interaction is `3 ∫ b_j f² f^(2j)` for a bump function `b_j`, where
`f` is one of the scalar fields of a free theory on the line.  Over every compact set it is a local
functional, but there is no bound for its order on the whole line.

## Main results

* `BVTheory.SymplecticLine.isClassicalInteraction_growingJet`: it is an interaction.
* `BVTheory.SymplecticLine.not_isLocalFunctional_growingJet`: it is not a local functional.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace BVTheory

section Derivative

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : A → ℝ} {v : A} {c : ℝ} {x : A}

/-- The derivative of order `m` in the direction `v`. -/
def lineDerivIter (v : A) (m : ℕ) : (A → ℝ) → A → ℝ := (fun u y => fderiv ℝ u y v)^[m]

/-- It is a differential operator of that order. -/
theorem isDiffOpOfOrder_lineDerivIter (v : A) :
    ∀ m, IsDiffOpOfOrder 𝓘(ℝ, A) m (lineDerivIter v m)
  | 0 => ⟨fun _ hu => hu, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun fs hl _ u _ => by
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hl
      exact sub_self (f • u)⟩
  | m + 1 => (isDiffOpOfOrder_lineDerivIter v m).comp (isDiffOpOfOrder_fderiv_apply v)

/-- The derivative of order `m` of the product with the power of a function that vanishes at the
point and has constant derivative. -/
theorem lineDerivIter_pow_smul (hg : ContDiff ℝ ∞ g) (hgv : ∀ y, fderiv ℝ g y v = c)
    (hx : g x = 0) : ∀ (m : ℕ) {u : A → ℝ}, ContDiff ℝ ∞ u →
      lineDerivIter v m (g ^ m • u) x = m.factorial * c ^ m * u x
  | 0, u, _ => by simp [lineDerivIter]
  | m + 1, u, hu => by
    have hd : ∀ {w : A → ℝ}, ContDiff ℝ ∞ w → Differentiable ℝ w := fun h =>
      h.differentiable (by simp)
    have e : (fun y => fderiv ℝ (g ^ (m + 1) • u) y v) =
        g ^ m • (((m + 1 : ℝ) * c) • u + g • fun y => fderiv ℝ u y v) := funext fun y => by
      rw [fderiv_smul ((hd hg y).pow _) (hd hu y), fderiv_pow _ (hd hg y)]
      simp [hgv]
      ring
    have hu' : ContDiff ℝ ∞ fun y => fderiv ℝ u y v :=
      (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hw : ContDiff ℝ ∞ (((m + 1 : ℝ) * c) • u + g • fun y => fderiv ℝ u y v) :=
      (hu.const_smul ((m + 1 : ℝ) * c)).add (hg.smul hu')
    show lineDerivIter v m (fun y => fderiv ℝ (g ^ (m + 1) • u) y v) x = _
    rw [e, lineDerivIter_pow_smul hg hgv hx m hw, Nat.factorial_succ]
    simp [hx]
    ring

/-- Derivatives of a function composed with a linear map. -/
theorem lineDerivIter_comp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (L : B →L[ℝ] A)
    (w : B) : ∀ (m : ℕ) {u : A → ℝ}, ContDiff ℝ ∞ u → ∀ y,
      lineDerivIter w m (u ∘ L) y = lineDerivIter (L w) m u (L y)
  | 0, _, _, _ => rfl
  | m + 1, u, hu, y => by
    have e : (fun y => fderiv ℝ (u ∘ L) y w) = (fun z => fderiv ℝ u z (L w)) ∘ L :=
      funext fun y => by
        rw [fderiv_comp _ (hu.differentiable (by simp) _) L.differentiableAt, L.fderiv]
        rfl
    show lineDerivIter w m (fun y => fderiv ℝ (u ∘ L) y w) y = _
    rw [e, lineDerivIter_comp L w m ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)]
    rfl

end Derivative

section Diagonal

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] {E : FieldBundle n M}
  {μ : Measure M} {k r : ℕ}

/-- The integral over the diagonal of a differential operator that sees only the projection is a
linear form on test arrays that takes smooth families to smooth functions. -/
theorem isTestFunctional_integral_diag (hμ : IsSmoothPositiveDensity n μ)
    {D : Kernel E (k + 1) → (Fin (k + 1) → M) → ℝ} (hD : IsDiffOpOfOrder (powModel n (k + 1)) r D)
    (hp : ∀ s, IsTestKernel s → D (E.projectKernel s) = D s) :
    IsTestFunctional fun s => ∫ x, D s (fun _ => x) ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  have := boundaryless_powModel n (k + 1)
  have hδ : ContMDiff (𝓡 n) (powModel n (k + 1)) ∞ fun (x : M) (_ : Fin (k + 1)) => x :=
    contMDiff_pow_iff.2 fun _ => contMDiff_id
  have hi : ∀ {t : Kernel E (k + 1)}, IsTestKernel t → Integrable (fun x => D t fun _ => x) μ :=
    fun ht => ((hD.contMDiff_apply _ ht.1).comp hδ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (ht.2.image (continuous_apply 0)) fun x hx =>
        hD.apply_of_notMem_tsupport ht.1 fun hm => hx ⟨_, hm, rfl⟩)
  refine ⟨fun s t hs ht => ?_, fun c s hs => ?_, fun s hs => by rw [hp s hs], fun m σ hσ hloc => ?_⟩
  · simp only [hD.map_add _ _ hs.1 ht.1, Pi.add_apply, integral_add (hi hs) (hi ht)]
  · simp only [hD.map_smul c _ hs.1, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  · refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
    obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n) hC isOpen_univ (subset_univ _)
    have hσX : ContMDiff ((𝓡 m).prod (powModel n (k + 1))) 𝓘(ℝ, (Fin (k + 1) → Fin E.size) → ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin m) × (Fin (k + 1) → M) => (χ • σ p.1) p.2 :=
      (hχ.comp contMDiff_snd).smul hσ
    have hσA := (hD.contMDiff_apply_family (Φ := fun t => χ • σ t) hσX).comp
      (contMDiff_fst.prodMk (hδ.comp contMDiff_snd) :
        ContMDiff ((𝓡 m).prod (𝓡 n)) ((𝓡 m).prod (powModel n (k + 1))) ∞
          fun p : EuclideanSpace ℝ (Fin m) × M => (p.1, fun _ : Fin (k + 1) => p.2))
    refine (contDiff_integral_of_eq_zero (h := fun t x => D (χ • σ t) fun _ => x) hμ
      (hχc.image (continuous_apply 0)) hσA fun t x hx => hD.apply_of_notMem_tsupport (s := χ • σ t)
        (hσX.comp (contMDiff_const.prodMk contMDiff_id)) fun hm =>
          hx ⟨_, tsupport_smul_subset_left χ (σ t) hm, rfl⟩).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hV] with t ht
    have e : χ • σ t = σ t := by
      funext y α
      by_cases hy : y ∈ tsupport (σ t)
      · simp [(h1 y (hVC t ht hy)).self_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    simp only [e]

end Diagonal

namespace SymplecticLine

/-- The point `j` of the line. -/
def place (j : ℕ) : Line := (j : ℝ) • unit

/-- A bump function near zero. -/
def bump : ContDiffBump (0 : Line) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The operator of order `2 * j` near the point `j`: the sum of the derivatives in the three
places. -/
def growingTerm (j : ℕ) (s : Kernel fields 3) (y : Fin 3 → Line) : ℝ :=
  bump (y 0 - place j) *
    ∑ i : Fin 3, lineDerivIter (Pi.single i unit) (2 * j) (fun z => s z fun _ => (0 : Fin 4)) y

/-- It is a differential operator of that order. -/
theorem isDiffOpOfOrder_growingTerm (j : ℕ) :
    IsDiffOpOfOrder (powModel 1 3) (2 * j) (growingTerm j) := by
  have hb : ContMDiff (powModel 1 3) 𝓘(ℝ, ℝ) ∞ fun y : Fin 3 → Line => bump (y 0 - place j) :=
    contMDiff_pow_iff_contDiff.2 (bump.contDiff.comp ((contDiff_apply ℝ Line 0).sub contDiff_const))
  have hid : ContMDiff 𝓘(ℝ, Fin 3 → Line) (powModel 1 3) ∞ (id : (Fin 3 → Line) → Fin 3 → Line) :=
    contMDiff_pow_iff.2 fun i => (contDiff_apply ℝ Line i).contMDiff
  have h : ∀ i : Fin 3, IsDiffOpOfOrder (powModel 1 3) (2 * j)
      fun (s : Kernel fields 3) (y : Fin 3 → Line) => bump (y 0 - place j) *
        lineDerivIter (Pi.single i unit) (2 * j) (fun z => s z fun _ => (0 : Fin 4)) y := fun i =>
    isDiffOpOfOrder_pullback (isDiffOpOfOrder_lineDerivIter (Pi.single i unit) (2 * j))
      (contMDiff_pow_iff_contDiff.2 contDiff_id) hid hb (fun _ _ => rfl)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 → Fin 4 => ℝ) fun _ => 0)
  have h3 := ((h 0).add (h 1)).add (h 2)
  simp only [max_self] at h3
  convert h3 using 3 with s
  funext y
  simp only [growingTerm, Fin.sum_univ_three, Pi.add_apply]
  ring

/-- The bundle of fields is trivial. -/
theorem projectKernel_eq {k : ℕ} (s : Kernel fields k) : fields.projectKernel s = s := by
  funext x α
  show ∑ β : Fin k → Fin 4, (∏ i, (1 : Matrix (Fin 4) (Fin 4) ℝ) (α i) (β i)) * s x β = s x α
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul]
  · simp

/-- The sum of the first terms. -/
def partialSum (N : ℕ) (s : Kernel fields 3) : (Fin 3 → Line) → ℝ :=
  ∑ j ∈ Finset.range N, growingTerm j s

/-- It is a differential operator. -/
theorem exists_isDiffOpOfOrder_partialSum (N : ℕ) :
    ∃ r, IsDiffOpOfOrder (powModel 1 3) r (partialSum N) := by
  induction N with
  | zero => exact ⟨0, isDiffOpOfOrder_clm 0⟩
  | succ N ih =>
    obtain ⟨r, hr⟩ := ih
    have e : partialSum (N + 1) = fun s => partialSum N s + growingTerm N s :=
      funext fun s => Finset.sum_range_succ _ _
    exact ⟨_, e ▸ hr.add (isDiffOpOfOrder_growingTerm N)⟩

/-- The interaction on test arrays. -/
def growing (s : Kernel fields 3) : ℝ := ∑ᶠ j, ∫ x, growingTerm j s fun _ => x

/-- On the diagonal the terms are integrable. -/
theorem integrable_growingTerm (j : ℕ) {s : Kernel fields 3} (hs : IsTestKernel s) :
    Integrable fun x => growingTerm j s fun _ => x := by
  have h := contMDiff_pow_iff_contDiff.1 ((isDiffOpOfOrder_growingTerm j).contMDiff_apply s hs.1)
  refine (h.continuous.comp (continuous_pi fun _ => continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (hs.2.image (continuous_apply 0)) fun x hx =>
      (isDiffOpOfOrder_growingTerm j).apply_of_notMem_tsupport hs.1 fun hm => hx ⟨_, hm, rfl⟩)

/-- Over a compact set only finitely many terms count. -/
theorem exists_growing_eq {C : Set (Fin 3 → Line)} (hC : IsCompact C) :
    ∃ N, ∀ s, IsTestKernel s → tsupport s ⊆ C →
      growing s = ∫ x, partialSum N s fun _ => x := by
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  refine ⟨⌈R⌉₊ + 1, fun s hs hsC => ?_⟩
  have h0 : ∀ j, j ∉ Finset.range (⌈R⌉₊ + 1) → ∀ x, (growingTerm j s fun _ => x) = 0 :=
    fun j hj x => by
    by_cases hx : (fun _ => x) ∈ tsupport s
    · have h1 : ‖x‖ ≤ R := (norm_le_pi_norm (fun _ : Fin 3 => x) 0).trans (hR _ (hsC hx))
      have h2 : R + 1 ≤ j := by
        have := Nat.le_ceil R
        have h : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ j :=
          Nat.cast_le.2 (not_lt.1 fun h => hj (Finset.mem_range.2 h))
        push_cast at h
        linarith
      have h3 : ‖place j‖ = j := by simp [place, unit, norm_smul]
      have h4 : bump (x - place j) = 0 := bump.zero_of_le_dist (by
        rw [dist_zero_right]
        have := norm_sub_norm_le (place j) x
        rw [norm_sub_rev, h3] at this
        show (1 / 2 : ℝ) ≤ _
        linarith)
      simp [growingTerm, h4]
    · exact (isDiffOpOfOrder_growingTerm j).apply_of_notMem_tsupport hs.1 hx
  rw [growing, finsum_eq_sum_of_support_subset (s := Finset.range (⌈R⌉₊ + 1)) _ fun j hj => ?_,
    ← integral_finsetSum _ fun j _ => integrable_growingTerm j hs]
  · simp [partialSum]
  · by_contra h
    exact hj (by simp [h0 j h])

/-- It is a linear form on test arrays, smooth on smooth families. -/
theorem isTestFunctional_growing : IsTestFunctional growing :=
  isTestFunctional_of_forall_isCompact fun C hC => by
    obtain ⟨N, hN⟩ := exists_growing_eq hC
    obtain ⟨r, hr⟩ := exists_isDiffOpOfOrder_partialSum N
    exact ⟨_, isTestFunctional_integral_diag theory.isSmoothPositiveDensity hr fun s _ => by
      rw [projectKernel_eq], hN⟩

/-- It vanishes on arrays without a component of the first scalar field. -/
theorem growing_eq_zero {s : Kernel fields 3} (h : ∀ y, s y (fun _ => (0 : Fin 4)) = 0) :
    growing s = 0 := by
  have e : ∀ (v : Fin 3 → Line) (m : ℕ),
      lineDerivIter v m (fun z => s z fun _ => (0 : Fin 4)) = 0 := fun v m => by
    rw [show (fun z => s z fun _ => (0 : Fin 4)) = 0 from funext h]
    exact (isDiffOpOfOrder_lineDerivIter v m).map_zero
  simp [growing, growingTerm, e]

/-- The interaction, cubic in the first scalar field. -/
def growingJet : Jet fields
  | 3 => extendTest growing
  | _ => 0

/-- All other coefficients are zero. -/
theorem growingJet_of_ne {k : ℕ} (hk : k ≠ 3) : growingJet k = 0 := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 4, _ => rfl

/-- Its value on test arrays. -/
theorem growingJet_apply {s : Kernel fields 3} (hs : IsTestKernel s) :
    growingJet 3 s = growing s :=
  isTestFunctional_growing.extendTest_apply_testKernel hs

/-- **It is local over every compact set.** -/
theorem isLocalOnCompacts_growingJet : IsLocalOnCompacts volume (growingJet 3) := fun φ hφ hφc => by
  obtain ⟨N, hN⟩ := exists_growing_eq hφc
  obtain ⟨r, hr⟩ := exists_isDiffOpOfOrder_partialSum N
  refine ⟨fun s => partialSum N (φ • s), ⟨r, hr.comp_mul_fun hφ⟩, fun s hs => ?_⟩
  rw [mulFunctional_apply hs.1, growingJet_apply (hs.mul_fun hφ),
    hN _ (hs.mul_fun hφ) (tsupport_smul_subset_left φ s)]

/-- The difference of the coordinates of the first two points. -/
def coordDiff : (Fin 3 → Line) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp (.proj 0 - .proj 1)

/-- The operator near `j` on the product with the power `2 * j` of the difference. -/
theorem growingTerm_pow_smul {j : ℕ} (hj : j ≠ 0) {u : (Fin 3 → Line) → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Line) : growingTerm j (⇑coordDiff ^ (2 * j) • fun y _ => u y) (fun _ => x) =
      2 * (2 * j).factorial * (bump (x - place j) * u fun _ => x) := by
  have h : ∀ i : Fin 3, lineDerivIter (Pi.single i unit) (2 * j) (⇑coordDiff ^ (2 * j) • u)
      (fun _ => x) = (2 * j).factorial * coordDiff (Pi.single i unit) ^ (2 * j) * u fun _ => x :=
    fun i => lineDerivIter_pow_smul coordDiff.contDiff
      (fun y => by rw [ContinuousLinearMap.fderiv]) (by simp [coordDiff]) _ hu
  have e : (fun z => (⇑coordDiff ^ (2 * j) • fun y (_ : Fin 3 → Fin 4) => u y) z fun _ => 0) =
      ⇑coordDiff ^ (2 * j) • u := rfl
  rw [growingTerm, e, Fin.sum_univ_three, h, h, h]
  simp [coordDiff, unit, hj]
  ring

/-- **Its order is not bounded.** -/
theorem not_isLocalFunctional_growingJet : ¬IsLocalFunctional volume (growingJet 3) := by
  rintro ⟨D, ⟨r, hD⟩, hFD⟩
  obtain ⟨j, hj, hr⟩ : ∃ j, j ≠ 0 ∧ 2 * j = 2 * r + 1 + 1 := ⟨r + 1, by omega, by omega⟩
  let B : ContDiffBump fun _ : Fin 3 => place j := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hs : IsTestKernel (fun y _ => B y : Kernel fields 3) :=
    ⟨isSmoothKernel_iff_contDiff.2 (contDiff_pi.2 fun _ => B.contDiff),
      B.hasCompactSupport.mono fun z hz hB => hz (funext fun _ => hB)⟩
  have ht : IsTestKernel (⇑coordDiff ^ (2 * j) • fun y _ => B y : Kernel fields 3) :=
    hs.mul_fun (contMDiff_pow_iff_contDiff.2 (coordDiff.contDiff.pow (2 * j)))
  have h0 : growing (⇑coordDiff ^ (2 * j) • fun y _ => B y) = 0 := by
    rw [← growingJet_apply ht, hFD _ ht]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have h := (hD.mono (show r ≤ 2 * r + 1 by omega)).apply_prod_smul_eq_zero
      (fs := List.replicate (2 * j) coordDiff) (by rw [List.length_replicate, hr])
      (fun f hf => ?_) (x := fun _ => x) (fun f hf => ?_) hs.1
    · rwa [List.prod_replicate] at h
    all_goals obtain rfl := List.eq_of_mem_replicate hf
    · exact contMDiff_pow_iff_contDiff.2 coordDiff.contDiff
    · simp [coordDiff]
  have hz : ∀ i, i ≠ j → ∫ x, growingTerm i (⇑coordDiff ^ (2 * j) • fun y _ => B y) (fun _ => x) =
      0 := fun i hi => integral_eq_zero_of_ae (.of_forall fun x => by
    by_cases hx : (fun _ => x) ∈ tsupport fun (y : Fin 3 → Line) (_ : Fin 3 → Fin 4) => B y
    · have h1 : dist x (place j) ≤ 1 / 4 := by
        have hsub : (Function.support fun (y : Fin 3 → Line) (_ : Fin 3 → Fin 4) => B y) ⊆
          Function.support B := fun y hy h0 => hy (funext fun _ => h0)
        have h : (fun _ => x) ∈ tsupport B := closure_mono hsub hx
        rwa [B.tsupport_eq, Metric.mem_closedBall, dist_pi_const] at h
      have h2 : 1 ≤ dist (place i) (place j) := by
        have e : dist (place i) (place j) = |(i : ℝ) - j| := by
          rw [dist_eq_norm, place, place, ← sub_smul, norm_smul]
          simp [unit]
        rw [e]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hi))
      have h3 : bump (x - place i) = 0 := bump.zero_of_le_dist (by
        have := dist_triangle_left (place i) (place j) x
        rw [dist_zero_right, ← dist_eq_norm]
        show (1 / 2 : ℝ) ≤ _
        linarith)
      simp [growingTerm, h3]
    · exact (isDiffOpOfOrder_growingTerm i).apply_of_notMem_tsupport ht.1 fun h =>
        hx (closure_mono (Function.support_smul_subset_right _ _) h))
  have hb : Continuous fun x => bump (x - place j) :=
    bump.continuous.comp (continuous_id.sub continuous_const)
  have hB : Continuous fun x => B fun _ => x :=
    B.continuous.comp (continuous_pi fun _ => continuous_id)
  rw [growing, finsum_eq_single _ j hz, integral_congr_ae (.of_forall fun x =>
    growingTerm_pow_smul hj B.contDiff x), integral_const_mul, mul_eq_zero,
    or_iff_right (by positivity)] at h0
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := place j) (hb.mul hB) ?_
    (fun x => mul_nonneg bump.nonneg B.nonneg) ?_).ne' h0
  · refine HasCompactSupport.mul_right (HasCompactSupport.intro
      (isCompact_closedBall (place j) (1 / 2)) fun x hx => bump.zero_of_le_dist ?_)
    rw [dist_zero_right, ← dist_eq_norm]
    exact (not_le.1 hx).le
  · refine mul_ne_zero ?_ (B.pos_of_mem_ball (Metric.mem_ball_self B.rOut_pos)).ne'
    beta_reduce
    rw [sub_self]
    exact (bump.pos_of_mem_ball (Metric.mem_ball_self bump.rOut_pos)).ne'

/-- On the diagonal the terms do not see the order of the places. -/
theorem growingTerm_reindex (π : Equiv.Perm (Fin 3)) {s : Kernel fields 3} (hs : IsSmoothKernel s)
    (j : ℕ) (x : Line) : growingTerm j (reindex π s) (fun _ => x) = growingTerm j s fun _ => x := by
  let L : (Fin 3 → Line) →L[ℝ] Fin 3 → Line := .pi fun i => .proj (π i)
  have hL : ∀ i : Fin 3, L (Pi.single i unit) = Pi.single (π⁻¹ i) unit := fun i => by
    funext l
    by_cases h : π l = i
    · simp [L, ← h]
    · show (Pi.single i unit : Fin 3 → Line) (π l) = _
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (by simp [e])]
  have hu : ContDiff ℝ ∞ fun z => s z fun _ => (0 : Fin 4) :=
    contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hs) _
  have e : (fun z => reindex π s z fun _ => (0 : Fin 4)) =
      (fun z => s z fun _ => (0 : Fin 4)) ∘ L := funext fun z => by
    simp [reindex, koszulSign, L, Function.comp_def]
  simp only [growingTerm, e, lineDerivIter_comp L _ _ hu, hL]
  exact congrArg (_ * ·) (Equiv.sum_comp (π⁻¹ : Equiv.Perm (Fin 3)) fun i =>
    lineDerivIter (Pi.single i unit) (2 * j) (fun z => s z fun _ => (0 : Fin 4)) fun _ => x)

/-- It is symmetric. -/
theorem isSymmetric_growingJet (k : ℕ) : IsSymmetric (growingJet k) := fun π s hs => by
  by_cases hk : k = 3
  · subst hk
    have hc : Continuous fun y : Fin 3 → Line => y ∘ (π⁻¹ : Equiv.Perm _) :=
      continuous_pi fun i => continuous_apply _
    have hr : IsTestKernel (reindex π s) := ⟨hs.1.reindex π, (hs.2.image hc).of_isClosed_subset
      (isClosed_tsupport _) fun x hx => ⟨x ∘ π, tsupport_reindex_subset π s hx, by
        funext i; simp⟩⟩
    simp only [growingJet_apply hr, growingJet_apply hs, growing, growingTerm_reindex π hs.1]
  · simp [growingJet_of_ne hk]

/-- It has degree zero. -/
theorem isOfDegree_growingJet (k : ℕ) : IsOfDegree (growingJet k) 0 := fun s hs h => by
  by_cases hk : k = 3
  · subst hk
    rw [growingJet_apply hs]
    exact growing_eq_zero fun y => h y _ (by simp [FieldBundle.wordDegree])
  · simp [growingJet_of_ne hk]

/-- Its coefficients are functionals. -/
theorem isDistribution_growingJet (k : ℕ) : IsDistribution (growingJet k) := by
  by_cases hk : k = 3
  · subst hk
    exact isTestFunctional_growing.extendTest_spec.1
  · rw [growingJet_of_ne hk]
    exact theory.isDistribution_interaction k

/-- It vanishes on arrays without a component of the first scalar field. -/
theorem growingJet_eq_zero {k : ℕ} {s : Kernel fields k} (h : ∀ y, s y (fun _ => (0 : Fin 4)) = 0) :
    growingJet k s = 0 := by
  by_cases hk : k = 3
  · subst hk
    show extendTest growing s = 0
    rw [extendTest]
    split_ifs
    · exact growing_eq_zero fun y => by simp [h]
    · rfl
  · simp [growingJet_of_ne hk]

/-- Its derivative has no component of the antifield of that field. -/
theorem firstDerivative_growingJet (k : ℕ) (x : Line) :
    firstDerivative volume (growingJet (1 + k)) x (2 : Fin 4) = 0 := by
  have hμ := theory.isSmoothPositiveDensity
  have hF := isDistribution_growingJet (1 + k)
  have hl : IsLocalOnCompacts volume (growingJet (1 + k)) := by
    by_cases hk : k = 2
    · subst hk
      exact isLocalOnCompacts_growingJet
    · rw [growingJet_of_ne (by omega)]
      exact (theory.isLocalFunctional_interaction (1 + k)).isLocalOnCompacts
  have hd := hl.isFirstDerivative_firstDerivative hμ hF
  funext w
  refine congrFun ((hd.isDistribution x _).ext_of_testKernel (theory.isDistribution_interaction k)
    fun w hw => ?_) w
  exact eq_zero_of_forall_integral_mul_eq_zero hμ (hd.contMDiff_apply _ w hw) isOpen_univ
    (fun f hf hfc _ => by
      rw [← hd.apply_firstTensor hf hfc _ hw]
      exact growingJet_eq_zero fun y => by simp [firstTensor]) (mem_univ x)

/-- **It is an interaction** for the fields of the free theory. -/
theorem isClassicalInteraction_growingJet : theory.IsClassicalInteraction growingJet where
  eq_zero k hk := growingJet_of_ne (by omega)
  isDistribution := isDistribution_growingJet
  isSymmetric := isSymmetric_growingJet
  isOfDegree := isOfDegree_growingJet
  isLocalOnCompacts k := by
    by_cases hk : k = 3
    · subst hk
      exact isLocalOnCompacts_growingJet
    · rw [growingJet_of_ne hk]
      exact (theory.isLocalFunctional_interaction k).isLocalOnCompacts
  master_equation m w _ := by
    have h1 : opDerivation theory.differential (growingJet m) w = 0 :=
      Finset.sum_eq_zero fun i _ => growingJet_eq_zero fun y => by
        simp [applyAt, differential, derivOp]
    have h2 : bracketId theory.density theory.coevaluation growingJet growingJet m w = 0 := by
      simp only [bracketId, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ =>
        growingJet_eq_zero fun y => ?_
      show ∑ c : Fin 4, _ = _
      simp [Fin.sum_univ_four, firstDerivative_growingJet]
    rw [h1, h2, mul_zero, add_zero]

end SymplecticLine

end BVTheory
