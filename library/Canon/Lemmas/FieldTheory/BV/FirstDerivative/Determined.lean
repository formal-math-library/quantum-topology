/-
Functionals are determined by their values on products with a function of the first point.
-/
import Canon.Lemmas.Analysis.ProductDensity
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Family
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Integral

/-!
# Determination by products

A linear form on smooth arrays on `M^(1+k)` that takes smooth families to smooth functions and
is localised in a compact set vanishes if it vanishes on the products of a test function of the
first point, in one index, with test arrays of the others.  So a smooth family is the first derivative of a functional as
soon as it represents it on these products.

## Main results

* `BVTheory.eq_zero_of_forall_firstTensor`: the vanishing.
* `BVTheory.IsSmoothFamily.isFirstDerivative`: the criterion.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ}

/-- **A form vanishing on products vanishes.** -/
theorem eq_zero_of_forall_firstTensor {Δ : Functional E (1 + k)} {C : Set M} (hC : IsCompact C)
    (hadd : ∀ s t, IsSmoothKernel s → IsSmoothKernel t → Δ (s + t) = Δ s + Δ t)
    (hsmul : ∀ (a : ℝ) s, IsSmoothKernel s → Δ (a • s) = a * Δ s)
    (hloc : ∀ φ : (Fin (1 + k) → M) → ℝ, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ φ →
      (∀ x ∈ univ.pi fun _ => C, φ =ᶠ[𝓝 x] 1) → ∀ s, IsSmoothKernel s → Δ (φ • s) = Δ s)
    (hfam : ∀ (m : ℕ) (σ : EuclideanSpace ℝ (Fin m) → Kernel E (1 + k)),
      ContMDiff ((𝓡 m).prod (powModel n (1 + k))) 𝓘(ℝ, (Fin (1 + k) → Fin E.size) → ℝ) ∞
          (fun p : EuclideanSpace ℝ (Fin m) × (Fin (1 + k) → M) => σ p.1 p.2) →
        ContDiff ℝ ∞ fun t => Δ (σ t))
    (h : ∀ (f : M → ℝ) (c : Fin E.size) (w : Kernel E k), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → IsTestKernel w → Δ (firstTensor f c w) = 0)
    {s : Kernel E (1 + k)} (hs : IsSmoothKernel s) : Δ s = 0 := by
  classical
  let π₀ : (Fin (1 + k) → M) → Fin 1 → M := fun y => y ∘ Fin.castAdd k
  let π₁ : (Fin (1 + k) → M) → Fin k → M := fun y => y ∘ Fin.natAdd 1
  have hπ₀ : ContMDiff (powModel n (1 + k)) (powModel n 1) ∞ π₀ := contMDiff_pow_comp _
  have hπ₁ : ContMDiff (powModel n (1 + k)) (powModel n k) ∞ π₁ := contMDiff_pow_comp _
  have hsum : ∀ {ι : Type u} (t : Finset ι) (f : ι → Kernel E (1 + k)),
      (∀ i ∈ t, IsSmoothKernel (f i) ∧ Δ (f i) = 0) → Δ (∑ i ∈ t, f i) = 0 := by
    intro ι t f hf
    induction t using Finset.induction_on with
    | empty => simpa using hsmul 0 0 isSmoothKernel_zero
    | @insert a t ha ih =>
      have hm : ∀ i ∈ t, IsSmoothKernel (f i) ∧ Δ (f i) = 0 := fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, hadd _ _ (hf a (Finset.mem_insert_self a t)).1
        (isSmoothKernel_sum t fun i hi => (hm i hi).1), (hf a (Finset.mem_insert_self a t)).2,
        ih hm, add_zero]
  choose e₀ g₀ χ₀ he₀ hg₀ hχ₀ hχ₀1 hinv₀ using
    fun z => exists_pow_coordinates n (M := M) (k := 1) z
  choose e₁ g₁ χ₁ he₁ hg₁ hχ₁ hχ₁1 hinv₁ using
    fun z => exists_pow_coordinates n (M := M) (k := k) z
  choose b₀ hb₀ hb₀c hb₀1 using fun z : Fin 1 → M =>
    (exists_pow_bump (n := n) isOpen_univ (mem_univ z)).imp fun b hb =>
      show _ ∧ _ ∧ _ from ⟨hb.1, hb.2.1, hb.2.2.2⟩
  choose b₁ hb₁ hb₁c hb₁1 using fun z : Fin k → M =>
    (exists_pow_bump (n := n) isOpen_univ (mem_univ z)).imp fun b hb =>
      show _ ∧ _ ∧ _ from ⟨hb.1, hb.2.1, hb.2.2.2⟩
  obtain ⟨P, ψ, -, hψ, O₀, hO₀, hC₀, hsum₀⟩ := exists_cutoffs
    (isCompact_univ_pi fun _ : Fin 1 => hC) (fun z => χ₀ z * b₀ z)
    (fun z _ => (hχ₀ z).mul (hb₀ z)) fun z _ => by
      filter_upwards [hχ₀1 z, hb₀1 z] with y h1 h2
      simp [h1, h2]
  obtain ⟨Q, φ, -, hφ, O₁, hO₁, hC₁, hsum₁⟩ := exists_cutoffs
    (isCompact_univ_pi fun _ : Fin k => hC) (fun z => χ₁ z * b₁ z)
    (fun z _ => (hχ₁ z).mul (hb₁ z)) fun z _ => by
      filter_upwards [hχ₁1 z, hb₁1 z] with y h1 h2
      simp [h1, h2]
  let Ψ : (Fin 1 → M) × (Fin k → M) → (Fin (1 + k) → M) → ℝ :=
    fun p y => ψ p.1 (π₀ y) * φ p.2 (π₁ y)
  have hΨ : ∀ p ∈ P ×ˢ Q, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ (Ψ p) := fun p hp =>
    (((hψ p.1 (Finset.mem_product.1 hp).1).1).comp hπ₀).mul
      (((hφ p.2 (Finset.mem_product.1 hp).2).1).comp hπ₁)
  have hone : ∀ x ∈ univ.pi fun _ : Fin (1 + k) => C,
      (fun y => ∑ p ∈ P ×ˢ Q, Ψ p y) =ᶠ[𝓝 x] 1 := fun x hx => by
    filter_upwards [hπ₀.continuous.continuousAt.eventually_mem
      (hO₀.mem_nhds (hC₀ fun i _ => hx (Fin.castAdd k i) trivial)),
      hπ₁.continuous.continuousAt.eventually_mem
      (hO₁.mem_nhds (hC₁ fun i _ => hx (Fin.natAdd 1 i) trivial))] with y h0 h1
    simp [Ψ, Finset.sum_product, ← Finset.mul_sum, hsum₀ _ h0, hsum₁ _ h1]
  rw [← hloc _ (contMDiff_finsetSum hΨ) hone s hs,
    show (fun y => ∑ p ∈ P ×ˢ Q, Ψ p y) • s = ∑ p ∈ P ×ˢ Q, Ψ p • s by
      funext y α; simp [Finset.sum_apply, Finset.sum_mul]]
  refine hsum _ _ fun p hp => ⟨hs.mul_fun (hΨ p hp), ?_⟩
  obtain ⟨hp₀, hp₁⟩ := Finset.mem_product.1 hp
  -- the components as functions of the coordinates
  obtain ⟨L⟩ : Nonempty ((Fin 1 → EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (Fin (Module.finrank ℝ (Fin 1 → EuclideanSpace ℝ (Fin n))) → ℝ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  let A := Fin (Module.finrank ℝ (Fin 1 → EuclideanSpace ℝ (Fin n))) → ℝ
  let B := Fin k → EuclideanSpace ℝ (Fin n)
  let c : (Fin (1 + k) → M) → A × B := fun y => (L (e₀ p.1 (π₀ y)), e₁ p.2 (π₁ y))
  have hc : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, A × B) ∞ c :=
    ((L.contDiff.contMDiff.comp (he₀ p.1)).comp hπ₀).prodMk_space ((he₁ p.2).comp hπ₁)
  let comp : (Fin (1 + k) → Fin E.size) → (A × B → ℝ) → Kernel E (1 + k) :=
    fun γ u y α => if α = γ then Ψ p y * u (c y) else 0
  have hcomp : ∀ γ u, ContDiff ℝ ∞ u → IsSmoothKernel (comp γ u) :=
    fun γ u hu => isSmoothKernel_component (hΨ p hp) hc hu γ
  have hdual : ∀ γ, SmoothFamily.IsSmoothDual fun u => Δ (comp γ u) := fun γ => by
    refine ⟨fun u v hu hv => ?_, fun a u hu => ?_, fun m u hu => hfam m _
      (contMDiff_pi_space.2 fun α => ?_)⟩
    · rw [← hadd _ _ (hcomp γ u hu) (hcomp γ v hv)]
      refine congrArg Δ (funext fun y => funext fun α => ?_)
      by_cases hα : α = γ <;> simp [comp, hα, mul_add]
    · rw [← hsmul a _ (hcomp γ u hu)]
      refine congrArg Δ (funext fun y => funext fun α => ?_)
      by_cases hα : α = γ <;> simp [comp, hα, mul_left_comm]
    · by_cases hα : α = γ
      · simp only [comp, if_pos hα]
        exact ((hΨ p hp).comp contMDiff_snd).mul (hu.contMDiff.comp
          (contMDiff_fst.prodMk_space (hc.comp contMDiff_snd)))
      · simp only [comp, if_neg hα]
        exact contMDiff_const
  have hprod : ∀ γ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Δ (comp γ fun z => f z.1 * g z.2) = 0 := by
    intro γ f g hf hg
    have hι : ContMDiff (𝓡 n) (powModel n 1) ∞ fun x : M => fun _ : Fin 1 => x :=
      contMDiff_pow_iff.2 fun _ => contMDiff_id
    have hc₀ : IsCompact (tsupport (ψ p.1)) := (hb₀c p.1).of_isClosed_subset (isClosed_tsupport _)
      ((hψ p.1 hp₀).2.1.trans tsupport_mul_subset_right)
    have hc₁ : IsCompact (tsupport (φ p.2)) := (hb₁c p.2).of_isClosed_subset (isClosed_tsupport _)
      ((hφ p.2 hp₁).2.1.trans tsupport_mul_subset_right)
    let f' : M → ℝ := fun x => ψ p.1 (fun _ => x) * f (L (e₀ p.1 fun _ => x))
    let w : Kernel E k := fun z β =>
      if β = γ ∘ Fin.natAdd 1 then φ p.2 z * g (e₁ p.2 z) else 0
    have he : comp γ (fun z => f z.1 * g z.2) = firstTensor f' (γ (Fin.castAdd k 0)) w := by
      funext y α
      have hy : (fun _ : Fin 1 => y (Fin.castAdd k 0)) = π₀ y :=
        funext fun i => by rw [Subsingleton.elim i 0]; rfl
      have hα : α = γ ↔ α (Fin.castAdd k 0) = γ (Fin.castAdd k 0) ∧
          α ∘ Fin.natAdd 1 = γ ∘ Fin.natAdd 1 :=
        ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun h => funext fun i => Fin.addCases
          (fun j => by rw [Subsingleton.elim j 0]; exact h.1) (fun j => congrFun h.2 j) i⟩
      simp only [comp, firstTensor, w, f', hy, hα, c, Ψ]
      by_cases h0 : α (Fin.castAdd k 0) = γ (Fin.castAdd k 0) <;>
        by_cases h1 : α ∘ Fin.natAdd 1 = γ ∘ Fin.natAdd 1 <;> simp [h0, h1]
      ring
    rw [he]
    refine h f' _ w ((((hψ p.1 hp₀).1).comp hι).mul
      (hf.contMDiff.comp ((L.contDiff.contMDiff.comp (he₀ p.1)).comp hι))) ?_
      ⟨isSmoothKernel_component (hφ p.2 hp₁).1 (he₁ p.2) hg _,
        HasCompactSupport.intro hc₁ fun z hz => funext fun β => by
          simp [w, image_eq_zero_of_notMem_tsupport hz]⟩
    exact (HasCompactSupport.intro (hc₀.image (continuous_apply 0)) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hm => hx ⟨_, hm, rfl⟩ :
        HasCompactSupport fun x => ψ p.1 fun _ => x).mul_right
  have hK : IsCompact ((fun z => L (e₀ p.1 z)) '' tsupport (ψ p.1)) :=
    ((hb₀c p.1).of_isClosed_subset (isClosed_tsupport _)
      ((hψ p.1 hp₀).2.1.trans tsupport_mul_subset_right)).image
        (L.continuous.comp (he₀ p.1).continuous)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let ρ : ContDiffBump (0 : A) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hρ : ∀ y, Ψ p y ≠ 0 → ρ (c y).1 = 1 := fun y hy => ρ.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall ((le_max_left R 0).trans (by linarith [le_refl R]))
      (hR ⟨π₀ y, subset_tsupport _ (left_ne_zero_of_mul hy), rfl⟩))
  let u : (Fin (1 + k) → Fin E.size) → A × B → ℝ := fun γ z =>
    ρ z.1 * s (Fin.append (g₀ p.1 (L.symm z.1)) (g₁ p.2 z.2)) γ
  have hu : ∀ γ, ContDiff ℝ ∞ (u γ) := fun γ => (ρ.contDiff.comp contDiff_fst).mul
    (contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hs γ).comp (contMDiff_append.comp
      (((hg₀ p.1).comp (L.symm.contDiff.comp contDiff_fst).contMDiff).prodMk
        ((hg₁ p.2).comp contDiff_snd.contMDiff)))))
  have hzero : ∀ γ, Δ (comp γ (u γ)) = 0 := fun γ =>
    (hdual γ).apply_eq_zero_of_forall_mul (hprod γ) (hu γ) ρ.hasCompactSupport fun a b ha => by
      simp [u, image_eq_zero_of_notMem_tsupport ha]
  have hsplit : Ψ p • s = ∑ γ, comp γ (u γ) := by
    funext y α
    simp only [Finset.sum_apply, comp, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
    by_cases hy : Ψ p y = 0
    · simp [hy]
    · simp only [u, c, hρ y hy, one_mul, L.symm_apply_apply]
      rw [hinv₀ p.1 _ (((hψ p.1 hp₀).2.1.trans tsupport_mul_subset_left)
        (subset_tsupport _ (left_ne_zero_of_mul hy))), hinv₁ p.2 _
        (((hφ p.2 hp₁).2.1.trans tsupport_mul_subset_left)
          (subset_tsupport _ (right_ne_zero_of_mul hy))),
        show Fin.append (π₀ y) (π₁ y) = y from Fin.append_castAdd_natAdd]
  rw [hsplit]
  exact (hsum (ι := ULift.{u} (Fin (1 + k) → Fin E.size)) Finset.univ
    (fun γ => comp γ.down (u γ.down)) fun γ _ => ⟨hcomp _ _ (hu _), hzero _⟩).symm.trans
      (congrArg Δ (Equiv.ulift.sum_comp fun γ => comp γ (u γ))) |>.symm

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **A criterion for a first derivative**: a smooth family that represents a functional with
compact support on the products is its first derivative. -/
theorem IsSmoothFamily.isFirstDerivative {F : Functional E (1 + k)}
    {δ : M → Fin E.size → Functional E k} {C : Set M} (hδ : IsSmoothFamily C δ)
    (hC : IsCompact C) (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (hFC : distSupport F ⊆ univ.pi fun _ => C)
    (h : ∀ (f : M → ℝ) (c : Fin E.size) (w : Kernel E k), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → IsTestKernel w →
        F (firstTensor f c w) = ∫ x, f x * δ x c w ∂μ) :
    IsFirstDerivative μ F δ := by
  have := hμ.isLocallyFiniteMeasure
  refine ⟨hδ.isDistribution, hδ.contMDiff_apply, fun s hs => sub_eq_zero.1 ?_⟩
  have hFc : IsCompact (distSupport F) :=
    (isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport _) hFC
  have hint : ∀ {s : Kernel E (1 + k)}, IsSmoothKernel s → ∀ c,
      Integrable (fun x => δ x c (sliceFirst x c s)) μ := fun hs c => by
    simpa using hδ.integrable_apply hC hμ c _ (contMDiff_sliceFirst hs c)
      (continuous_const (y := (1 : ℝ)))
  have hadm : ∀ x c {w : Kernel E k}, IsSmoothKernel w → IsAdmissible (δ x c) w :=
    fun x c _ hw => (isAdmissible_iff (hδ.isCompact_distSupport hC x c)).2 hw
  refine eq_zero_of_forall_firstTensor
    (Δ := fun s => F s - ∫ x, ∑ c, δ x c (sliceFirst x c s) ∂μ) hC (fun s t hs ht => ?_)
    (fun a s hs => ?_) (fun φ hφ h1 s hs => ?_) (fun m σ hσ => ?_) (fun f c w hf hfc hw => ?_) hs.1
  · simp only [hF.map_add _ _ ((isAdmissible_iff hFc).2 hs) ((isAdmissible_iff hFc).2 ht)]
    have e : ∀ x, ∑ c, δ x c (sliceFirst x c (s + t)) =
        (∑ c, δ x c (sliceFirst x c s)) + ∑ c, δ x c (sliceFirst x c t) := fun x => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => (hδ.isDistribution x c).map_add _ _
        (hadm x c (hs.sliceFirst x c)) (hadm x c (ht.sliceFirst x c))
    simp only [e]
    rw [integral_add (integrable_finsetSum _ fun c _ => hint hs c)
      (integrable_finsetSum _ fun c _ => hint ht c)]
    ring
  · simp only [hF.map_smul a _ ((isAdmissible_iff hFc).2 hs), mul_sub, ← integral_const_mul,
      Finset.mul_sum]
    refine congrArg (_ - ·) (integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl
      fun c _ => ?_))
    exact (hδ.isDistribution x c).map_smul a _ (hadm x c (hs.sliceFirst x c))
  · rw [hF.apply_mul_fun hFc hφ (fun x hx => h1 x (hFC hx)) hs]
    refine congrArg (_ - ·) (integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl
      fun c _ => ?_))
    by_cases hx : x ∈ C
    · refine (hδ.isDistribution x c).apply_congr (hδ.isCompact_distSupport hC x c)
        ((hs.mul_fun hφ).sliceFirst x c) (hs.sliceFirst x c) fun z hz => ?_
      have hz' : Fin.append ![x] z ∈ univ.pi fun _ : Fin (1 + k) => C := fun i _ =>
        Fin.addCases (motive := fun i => Fin.append ![x] z i ∈ C)
          (fun j => by rw [Fin.append_left, Subsingleton.elim j 0]; simpa using hx)
          (fun j => by rw [Fin.append_right]; exact hδ.distSupport_subset x c hz j trivial) i
      have ht : Filter.Tendsto (fun w : Fin k → M => Fin.append ![x] w) (𝓝 z)
          (𝓝 (Fin.append ![x] z)) :=
        ((contMDiff_append (n := n)).continuous.comp
          (continuous_const.prodMk continuous_id)).tendsto z
      filter_upwards [ht.eventually (h1 _ hz')] with w hw
      funext β
      simp [sliceFirst, hw]
    · simp [hδ.eq_zero_of_notMem x hx c]
  · have hx : ContMDiff (((𝓡 m).prod (powModel n 1)).prod (powModel n k))
        ((𝓡 m).prod (powModel n (1 + k))) ∞
        fun q : (EuclideanSpace ℝ (Fin m) × (Fin 1 → M)) × (Fin k → M) =>
          (q.1.1, Fin.append ![q.1.2 0] q.2) :=
      (contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_append.comp ((contMDiff_pow_iff.2
        fun r => ((contMDiff_pow_apply (0 : Fin 1)).comp
          (contMDiff_snd.comp contMDiff_fst)).congr fun q => by
            rw [Subsingleton.elim r 0]; rfl).prodMk contMDiff_snd))
    have hh : ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin m) × M =>
          ∑ c, δ q.2 c (sliceFirst q.2 c (σ q.1)) :=
      contMDiff_finsetSum fun c _ => (hδ.contMDiff_apply_family hC c (j := 1) 0
        (fun t y => sliceFirst (y 0) c (σ t)) (contMDiff_pi_space.2 fun β =>
          (contMDiff_pi_space.1 hσ (Fin.append ![c] β)).comp hx)).comp
        (contMDiff_fst.prodMk (contMDiff_pow_iff.2 fun _ => contMDiff_snd))
    exact (hF.contDiff_family m σ hσ fun t₀ =>
      ⟨univ, Filter.univ_mem, _, hFc, fun _ _ => inter_subset_right⟩).sub
      (contDiff_integral_of_eq_zero hμ hC hh fun t x hx => by
        simp [hδ.eq_zero_of_notMem x hx])
  · refine sub_eq_zero.2 ((h f c w hf hfc hw).trans (integral_congr_ae (.of_forall fun x => ?_)))
    simp only [sliceFirst_firstTensor, (hδ.isDistribution x _).map_smul _ _ (hw.isAdmissible _)]
    simp

end BVTheory
