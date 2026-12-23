/-
Local functionals as finite sums of integrals of products of differential operators.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Products
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined

/-!
# Local functionals on products of fields

A functional is determined by its values on products of test fields.  It is local if and only if
these are finite sums of integrals of products of differential operators, one for each field.

## Main results

* `BVTheory.eq_zero_of_forall_prod`: determination by products.
* `BVTheory.isLocalFunctional_iff_exists_sum_integral`: local functionals.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k r : ℕ}

/-- **A form that vanishes on the products of test fields vanishes.** -/
theorem eq_zero_of_forall_prod {C : Set M} (hC : IsCompact C) (k : ℕ) : ∀ {Δ : Functional E k}
    (_ : ∀ s t, IsSmoothKernel s → IsSmoothKernel t → Δ (s + t) = Δ s + Δ t)
    (_ : ∀ (a : ℝ) s, IsSmoothKernel s → Δ (a • s) = a * Δ s)
    (_ : ∀ φ : (Fin k → M) → ℝ, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ →
      (∀ x ∈ univ.pi fun _ => C, φ =ᶠ[𝓝 x] 1) → ∀ s, IsSmoothKernel s → Δ (φ • s) = Δ s)
    (_ : ∀ (m : ℕ) (σ : EuclideanSpace ℝ (Fin m) → Kernel E k),
      ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
          (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ p.1 p.2) →
        ContDiff ℝ ∞ fun t => Δ (σ t))
    (_ : ∀ e : Fin k → M → Fin E.size → ℝ,
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j) ∧ HasCompactSupport (e j)) →
        Δ (fun y α => ∏ j, e j (y j) (α j)) = 0)
    {s : Kernel E k} (_ : IsSmoothKernel s), Δ s = 0 := by
  induction k with
  | zero =>
    intro Δ _ hsmul _ _ h s hs
    have e : s = s default default • fun (_ : Fin 0 → M) (_ : Fin 0 → Fin E.size) => (1 : ℝ) := by
      funext y α
      rw [Subsingleton.elim y default, Subsingleton.elim α default]
      simp
    have h0 := h (fun i => i.elim0) fun i => i.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h0
    rw [e, hsmul _ _ contMDiff_const, h0, mul_zero]
  | succ k ih =>
    rw [Nat.add_comm k 1]
    intro Δ hadd hsmul hloc hfam h s hs
    refine eq_zero_of_forall_firstTensor hC hadd hsmul hloc hfam (fun f c w hf hfc hw => ?_) hs
    refine ih (Δ := fun w => Δ (firstTensor f c w)) (fun v w hv hw => ?_) (fun a w hw => ?_)
      (fun φ hφ h1 w hw => ?_) (fun m σ hσ => ?_) (fun e he => ?_) hw.1
    · rw [← hadd _ _ (isSmoothKernel_firstTensor hf c hv) (isSmoothKernel_firstTensor hf c hw)]
      congr 1
      funext y α
      simp only [firstTensor, Pi.add_apply]
      split_ifs <;> ring
    · rw [← hsmul _ _ (isSmoothKernel_firstTensor hf c hw)]
      congr 1
      funext y α
      simp only [firstTensor, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · rw [← hloc (fun y => φ (y ∘ Fin.natAdd 1)) (hφ.comp (contMDiff_pow_comp _)) (fun x hx => ?_) _
        (isSmoothKernel_firstTensor hf c hw)]
      · congr 1
        funext y α
        simp only [firstTensor, Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      · exact ((contMDiff_pow_comp (n := n) (r := ∞) (Fin.natAdd 1)).continuous.tendsto
          x).eventually (h1 _ fun i _ => hx _ trivial)
    · refine hfam m _ (contMDiff_pi_space.2 fun α => ?_)
      by_cases hα : α (Fin.castAdd k 0) = c
      · simp only [firstTensor, if_pos hα]
        exact (hf.comp ((contMDiff_pow_apply _).comp contMDiff_snd)).mul
          ((contMDiff_pi_space.1 hσ _).comp
            (contMDiff_fst.prodMk ((contMDiff_pow_comp _).comp contMDiff_snd)))
      · simp only [firstTensor, if_neg hα]
        exact contMDiff_const
    · classical
      have h0 := h (Fin.append (fun _ x a => if a = c then f x else 0) e) fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left]
          refine ⟨contMDiff_pi_space.2 fun a => ?_, hfc.mono fun x hx h0 => hx (funext fun a => ?_)⟩
          · by_cases ha : a = c
            · simpa only [if_pos ha] using hf
            · simpa only [if_neg ha] using contMDiff_const
          · simp [h0]
        · rw [Fin.append_right]
          exact he i
      rw [← h0]
      congr 1
      funext y α
      simp [firstTensor, Fin.prod_univ_add]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A product of test fields is a test kernel. -/
theorem isTestKernel_prod {e : Fin (k + 1) → M → Fin E.size → ℝ}
    (he : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j) ∧ HasCompactSupport (e j)) :
    IsTestKernel (E := E) fun y α => ∏ j, e j (y j) (α j) :=
  ⟨contMDiff_pi_space.2 fun α => contMDiff_finsetProd fun j _ =>
      (contMDiff_pi_space.1 (he j).1 (α j)).comp (contMDiff_pow_apply j),
    HasCompactSupport.intro (isCompact_univ_pi fun j => (he j).2) fun y hy => funext fun α => by
      obtain ⟨j, -, hj⟩ : ∃ j, j ∈ univ ∧ y j ∉ tsupport (e j) := by
        simpa [mem_pi] using hy
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (congrFun (image_eq_zero_of_notMem_tsupport hj) (α j))⟩

/-- An operator takes maps with compact support to such maps. -/
theorem IsDiffOpOfOrder.hasCompactSupport_apply {A : (M → Fin E.size → ℝ) → M → ℝ}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (huc : HasCompactSupport u) :
    HasCompactSupport (A u) :=
  HasCompactSupport.intro huc fun x hx => by
    rw [hA.apply_congr_nhds hu (v := 0) contMDiff_const
      (notMem_tsupport_iff_eventuallyEq.1 hx), hA.map_zero]
    rfl

variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Local functionals are finite sums of integrals of products of differential operators**, one
for each of the fields. -/
theorem isLocalFunctional_iff_exists_sum_integral (hμ : IsSmoothPositiveDensity n μ)
    {F : Functional E (k + 1)} (hF : IsDistribution F) :
    IsLocalFunctional μ F ↔
      ∃ (N : ℕ) (D : Fin N → Fin (k + 1) → (M → Fin E.size → ℝ) → M → ℝ),
        (∀ i j, ∃ r, IsDiffOpOfOrder (𝓡 n) r (D i j)) ∧
        ∀ e : Fin (k + 1) → M → Fin E.size → ℝ,
          (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j) ∧ HasCompactSupport (e j)) →
            F (fun y α => ∏ j, e j (y j) (α j)) = ∑ i, ∫ x, ∏ j, D i j (e j) x ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  have hint : ∀ {A : Fin (k + 1) → (M → Fin E.size → ℝ) → M → ℝ},
      (∀ j, ∃ r, IsDiffOpOfOrder (𝓡 n) r (A j)) → ∀ {e : Fin (k + 1) → M → Fin E.size → ℝ},
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j) ∧ HasCompactSupport (e j)) →
        Integrable (fun x => ∏ j, A j (e j) x) μ := fun {A} hA {e} he => by
    choose r hr using hA
    refine (continuous_finsetProd _ fun j _ =>
      ((hr j).contMDiff_apply _ (he j).1).continuous).integrable_of_hasCompactSupport ?_
    exact ((hr 0).hasCompactSupport_apply (he 0).1 (he 0).2).mono fun x hx h0 =>
      hx (Finset.prod_eq_zero (Finset.mem_univ 0) h0)
  constructor
  · rintro ⟨D, ⟨r, hD⟩, hFD⟩
    obtain ⟨κ, _, b, Q, hb, hQ, h⟩ := hD.exists_sum_prod
    let A : κ → Fin (k + 1) → (M → Fin E.size → ℝ) → M → ℝ := fun w =>
      Function.update (Q w) 0 fun u x => b w x * Q w 0 u x
    have hA : ∀ w j, ∃ r, IsDiffOpOfOrder (𝓡 n) r (A w j) := fun w j => by
      rcases eq_or_ne j 0 with rfl | hj
      · obtain ⟨r', hr'⟩ := hQ w 0
        have hm : IsDiffOpOfOrder (𝓡 n) 0 fun (u : M → ℝ) x => b w x * u x :=
          ⟨fun u hu => (hb w).mul hu, fun u v _ _ => funext fun x => mul_add _ _ _,
            fun c u _ => funext fun x => mul_left_comm _ _ _, fun fs hl _ u _ => by
              obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hl
              exact funext fun x => sub_eq_zero.2 (mul_left_comm (b w x) (f x) (u x))⟩
        simp only [A, Function.update_self]
        exact ⟨_, hm.comp hr'⟩
      · simp only [A, Function.update_of_ne hj]
        exact hQ w j
    refine ⟨Fintype.card κ, fun i => A ((Fintype.equivFin κ).symm i), fun i => hA _, fun e he => ?_⟩
    rw [(Fintype.equivFin κ).symm.sum_comp fun w => ∫ x, ∏ j, A w j (e j) x ∂μ,
      hFD _ (isTestKernel_prod he), ← integral_finsetSum _ fun w _ => hint (hA w) he]
    refine integral_congr_ae (.of_forall fun x => (h e (fun j => (he j).1) x).trans
      (Finset.sum_congr rfl fun w _ => ?_))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 0),
      ← Finset.mul_prod_erase _ (fun j => A w j (e j) x) (Finset.mem_univ 0), ← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj => ?_)
    · simp only [A, Function.update_self]
    · simp only [A, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rintro ⟨N, D, hD, h⟩
    choose B hB hBe using fun i => exists_prod_operator (E := E) (hD i)
    have hsum : ∀ t : Finset (Fin N), ∃ r, IsDiffOpOfOrder (powModel n (k + 1)) r
        fun (s : Kernel E (k + 1)) => ∑ i ∈ t, B i s := fun t => by
      classical
      induction t using Finset.induction_on with
      | empty => exact ⟨0, isDiffOpOfOrder_clm 0⟩
      | insert i t hi ih =>
        simp only [Finset.sum_insert hi]
        obtain ⟨r, hr⟩ := hB i
        obtain ⟨r', hr'⟩ := ih
        exact ⟨_, hr.add hr'⟩
    obtain ⟨r, hA⟩ := hsum Finset.univ
    set A : Kernel E (k + 1) → (Fin (k + 1) → M) → ℝ := fun s => ∑ i, B i s
    refine ⟨A, ⟨r, hA⟩, fun s hs => ?_⟩
    have := boundaryless_powModel n (k + 1)
    have hδ : ContMDiff (𝓡 n) (powModel n (k + 1)) ∞ fun (x : M) (_ : Fin (k + 1)) => x :=
      contMDiff_pow_iff.2 fun _ => contMDiff_id
    have h0 : ∀ {t : Kernel E (k + 1)}, IsSmoothKernel t → ∀ x : M, (fun _ => x) ∉ tsupport t →
        A t (fun _ => x) = 0 := fun ht x hx => by
      rw [hA.apply_congr_nhds ht (v := 0) contMDiff_const (notMem_tsupport_iff_eventuallyEq.1 hx),
        hA.map_zero]
      rfl
    have hAi : ∀ {t : Kernel E (k + 1)}, IsTestKernel t → Integrable (fun x => A t fun _ => x) μ :=
      fun ht => ((hA.contMDiff_apply _ ht.1).comp hδ).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (ht.2.image (continuous_apply 0)) fun x hx =>
          h0 ht.1 x fun hm => hx ⟨_, hm, rfl⟩)
    obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff (n := n) (isCompact_iUnion fun j : Fin (k + 1) =>
      hs.2.image (continuous_apply j))
    let X : (Fin (k + 1) → M) → ℝ := fun y => ∏ j, χ (y j)
    have hX : ContMDiff (powModel n (k + 1)) 𝓘(ℝ, ℝ) ∞ X :=
      contMDiff_finsetProd fun j _ => hχ.comp (contMDiff_pow_apply j)
    have hX0 : ∀ y, y ∉ univ.pi (fun _ => tsupport χ) → X y = 0 := fun y hy => by
      obtain ⟨j, -, hj⟩ : ∃ j, j ∈ univ ∧ y j ∉ tsupport χ := by simpa [mem_pi] using hy
      exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)
    have hXc : IsCompact (univ.pi fun _ : Fin (k + 1) => tsupport χ) :=
      isCompact_univ_pi fun _ => hχc
    have hXt : ∀ t : Kernel E (k + 1), tsupport (X • t) ⊆ univ.pi fun _ => tsupport χ := fun t =>
      closure_minimal (fun y hy => by_contra fun hn => hy (by simp [hX0 y hn])) hXc.isClosed
    have hXk : ∀ {t : Kernel E (k + 1)}, IsSmoothKernel t → IsTestKernel (X • t) := fun ht =>
      ⟨ht.mul_fun hX, hXc.of_isClosed_subset (isClosed_tsupport _) (hXt _)⟩
    have hXs : X • s = s := by
      funext y α
      by_cases hy : y ∈ tsupport s
      · have : X y = 1 := Finset.prod_eq_one fun j _ =>
          (h1 _ (mem_iUnion.2 ⟨j, y, hy, rfl⟩)).self_of_nhds
        simp [this]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have key : F (X • s) - ∫ x, A (X • s) (fun _ => x) ∂μ = 0 := by
      refine eq_zero_of_forall_prod (Δ := fun t => F (X • t) - ∫ x, A (X • t) (fun _ => x) ∂μ)
        hχc (k + 1) (fun t t' ht ht' => ?_) (fun a t ht => ?_) (fun φ hφ h1 t ht => ?_)
        (fun m σ hσ => ?_) (fun e he => ?_) hs.1
      · simp only [smul_add, hF.map_add _ _ ((hXk ht).isAdmissible F) ((hXk ht').isAdmissible F),
          hA.map_add _ _ (hXk ht).1 (hXk ht').1, Pi.add_apply,
          integral_add (hAi (hXk ht)) (hAi (hXk ht'))]
        ring
      · simp only [smul_comm X a, hF.map_smul a _ ((hXk ht).isAdmissible F),
          hA.map_smul a _ (hXk ht).1, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_sub]
      · have e : X • φ • t = X • t := by
          funext y α
          by_cases hy : y ∈ univ.pi fun _ => tsupport χ
          · simp [(h1 y hy).self_of_nhds]
          · simp [hX0 y hy]
        simp only [e]
      · have hσX : ContMDiff ((𝓡 m).prod (powModel n (k + 1)))
            𝓘(ℝ, (Fin (k + 1) → Fin E.size) → ℝ) ∞
            fun p : EuclideanSpace ℝ (Fin m) × (Fin (k + 1) → M) => (X • σ p.1) p.2 :=
          (hX.comp contMDiff_snd).smul hσ
        have hσA := (hA.contMDiff_apply_family (Φ := fun t => X • σ t) hσX).comp
          (contMDiff_fst.prodMk (hδ.comp contMDiff_snd) :
            ContMDiff ((𝓡 m).prod (𝓡 n)) ((𝓡 m).prod (powModel n (k + 1))) ∞
              fun p : EuclideanSpace ℝ (Fin m) × M => (p.1, fun _ : Fin (k + 1) => p.2))
        exact (hF.contDiff_family m _ hσX fun t₀ => ⟨univ, Filter.univ_mem, _, hXc, fun t _ =>
          inter_subset_left.trans (hXt _)⟩).sub (contDiff_integral_of_eq_zero hμ hχc hσA
            fun t x hx => h0 (hσX.comp (contMDiff_const.prodMk contMDiff_id)) x fun hm =>
              hx (hXt _ hm 0 trivial))
      · have he' : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (χ • e j) ∧
            HasCompactSupport (χ • e j) := fun j =>
          ⟨hχ.smul (he j).1, (he j).2.smul_left⟩
        have e1 : (X • fun (y : Fin (k + 1) → M) (α : Fin (k + 1) → Fin E.size) =>
            ∏ j, e j (y j) (α j)) = fun y α => ∏ j, (χ • e j) (y j) (α j) := by
          funext y α
          simp [X, Finset.prod_mul_distrib]
        simp only [e1, h _ he', sub_eq_zero]
        rw [← integral_finsetSum _ fun i _ => hint (hD i) he']
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [A, Finset.sum_apply, hBe _ _ (fun j => (he' j).1)]
    rwa [hXs, sub_eq_zero] at key

end BVTheory
