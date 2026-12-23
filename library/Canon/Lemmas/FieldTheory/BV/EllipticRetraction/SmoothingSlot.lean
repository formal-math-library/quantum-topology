/-
Smoothing maps make functionals smooth in a place.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SmoothSlotMap
import Canon.Lemmas.FieldTheory.BV.Fubini

/-!
# Smoothing in one place

A functional with compact support commutes with integrals of smooth families of arrays.  So when
a smoothing map is put in one place of any such functional, the values of the functional on the
columns of the kernel form a smooth derivative in that place.

## Main definitions

* `BVTheory.integralFunctional`: the integral against a function in one index.

## Main results

* `BVTheory.IsDistribution.apply_integral`: functionals commute with integrals.
* `BVTheory.IsSmoothingMap.isSmoothAt_slotMap`: smoothing in one place.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {E : FieldBundle n M}
  {μ : Measure M} {k : ℕ}

/-- The integral of the component `c` of the projection of an array of degree one against a
function. -/
def integralFunctional (μ : Measure M) (f : M → ℝ) (c : Fin E.size) : Functional E 1 :=
  onSmooth fun s => ∫ x, f x * ∑ b, E.proj x c b * s (fun _ => x) (fun _ => b) ∂μ

/-- The integral against a test function is a functional with compact support. -/
theorem integralFunctional_spec (hμ : IsSmoothPositiveDensity n μ) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) (c : Fin E.size) :
    IsDistribution (integralFunctional μ f c) ∧
      IsCompact (distSupport (integralFunctional μ f c)) := by
  have := hμ.isLocallyFiniteMeasure
  have hK : IsCompact (univ.pi fun _ : Fin 1 => tsupport f) := isCompact_univ_pi fun _ => hfc
  have hint : ∀ {s : Kernel E 1}, IsSmoothKernel s →
      Integrable (fun x => f x * ∑ b, E.proj x c b * s (fun _ => x) (fun _ => b)) μ := fun hs =>
    (hf.continuous.mul (continuous_finsetSum _ fun b _ => (E.contMDiff_proj c b).continuous.mul
      ((continuous_apply b).comp hs.contMDiff_toField.continuous))).integrable_of_hasCompactSupport
        hfc.mul_right
  suffices h : IsDistribution (integralFunctional μ f c) ∧
      distSupport (integralFunctional μ f c) ⊆ univ.pi fun _ : Fin 1 => tsupport f from
    ⟨h.1, hK.of_isClosed_subset (isClosed_distSupport _) h.2⟩
  refine isDistribution_of_localised hK (fun s t hs ht => ?_) (fun a s hs => ?_)
    (fun s hs => onSmooth_of_not _ hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · simp only [integralFunctional, onSmooth_apply _ hs, onSmooth_apply _ ht,
      onSmooth_apply _ (hs.add ht)]
    rw [← integral_add (hint hs) (hint ht)]
    exact integral_congr_ae (.of_forall fun x => by simp [mul_add, Finset.sum_add_distrib])
  · simp only [integralFunctional, onSmooth_apply _ hs, onSmooth_apply _ (hs.const_smul a),
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp [mul_left_comm _ a, Finset.mul_sum])
  · simp only [integralFunctional, onSmooth_apply _ hs, onSmooth_apply _ (hs.mul_fun hφ)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : f x = 0
    · simp [hx]
    · simp [(h1 (fun _ => x) fun _ _ => subset_tsupport _ hx).eq_of_nhds]
  · simp only [integralFunctional, onSmooth_apply _ hs, onSmooth_apply _ hs.projectKernel]
    refine integral_congr_ae (.of_forall fun x => congrArg (f x * ·) ?_)
    have hP : ∀ b, E.projectKernel s (fun _ => x) (fun _ => b) =
        (E.proj x).mulVec (fun e => s (fun _ => x) fun _ => e) b := fun b => by
      simp only [FieldBundle.projectKernel, Fin.prod_univ_one, Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin E.size)) _ _ fun β => ?_
      simp only [Equiv.funUnique_apply]
      congr 2
      funext i
      rw [Subsingleton.elim i default]
    simp only [hP]
    show (E.proj x).mulVec ((E.proj x).mulVec fun e => s (fun _ => x) fun _ => e) c =
      (E.proj x).mulVec (fun e => s (fun _ => x) fun _ => e) c
    rw [Matrix.mulVec_mulVec, E.proj_mul_proj]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [integralFunctional, onSmooth_apply _ (hσ' _)]
    exact contDiff_integral_of_eq_zero hμ hfc ((hf.comp contMDiff_snd).mul
      (contMDiff_finsetSum fun b _ => ((E.contMDiff_proj c b).comp contMDiff_snd).mul
        ((contMDiff_pi_space.1 hσ _).comp (contMDiff_fst.prodMk
          (contMDiff_pow_iff.2 fun _ => contMDiff_snd)))))
      fun t x hx => by simp [image_eq_zero_of_notMem_tsupport hx]

/-- **A functional with compact support commutes with the integral of a smooth family** which
sees only the projection in its index. -/
theorem IsDistribution.apply_integral {m : ℕ} {F : Functional E m} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hμ : IsSmoothPositiveDensity n μ)
    (H : M → Fin E.size → Kernel E m)
    (hH : ∀ b, ContMDiff ((𝓡 n).prod (powModel n m)) 𝓘(ℝ, (Fin m → Fin E.size) → ℝ) ∞
      fun q : M × (Fin m → M) => H q.1 b q.2)
    (hP : ∀ x c, ∑ b, E.proj x c b • H x b = H x c) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) (c : Fin E.size) :
    (F fun y α => ∫ x, f x * H x c y α ∂μ) = ∫ x, f x * F (H x c) ∂μ := by
  obtain ⟨hG, hGc⟩ := integralFunctional_spec hμ hf hfc c
  let s : Kernel E (m + 1) := fun z γ =>
    H (z (Fin.natAdd m 0)) (γ (Fin.natAdd m 0)) (z ∘ Fin.castAdd 1) (γ ∘ Fin.castAdd 1)
  have hs : IsSmoothKernel s := contMDiff_pi_space.2 fun γ =>
    (contMDiff_pi_space.1 (hH _) _).comp
      ((contMDiff_pow_apply _).prodMk (contMDiff_pow_comp _))
  have hHx : ∀ x b, IsSmoothKernel (H x b) := fun x b =>
    (hH b).comp (contMDiff_const.prodMk contMDiff_id)
  have hsF : ∀ (y : Fin 1 → M) (β : Fin 1 → Fin E.size),
      (fun x α => s (Fin.append x y) (Fin.append α β) : Kernel E m) = H (y 0) (β 0) := fun y β => by
    funext x α
    simp only [s, Fin.append_right, Function.comp_def, Fin.append_left]
  have hsG : ∀ x α, IsSmoothKernel
      (fun y β => s (Fin.append x y) (Fin.append α β) : Kernel E 1) := fun x α =>
    contMDiff_pi_space.2 fun β => (contMDiff_pi_space.1 hs _).comp
      (contMDiff_append.comp (contMDiff_const.prodMk contMDiff_id))
  have hV : IsSmoothKernel (fun y β => F (H (y 0) (β 0)) : Kernel E 1) := by
    refine contMDiff_pi_space.2 fun β => ?_
    exact (hF.contMDiff_apply_family hFc (m := 0) (fun _ y => H (y 0) (β 0))
      ((hH (β 0)).comp (((contMDiff_pow_apply 0).comp
        (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  have h := hF.apply_comm hFc hG hGc hs
  simp only [hsF, integralFunctional, onSmooth_apply _ (hsG _ _), onSmooth_apply _ hV] at h
  have e1 : ∀ x, ∑ b, E.proj x c b * F (H x b) = F (H x c) := fun x => by
    conv_rhs => rw [← hP x c, hF.map_sum hFc _ fun b _ => (hHx x b).const_smul _]
    exact Finset.sum_congr rfl fun b _ =>
      (hF.map_smul _ _ ((isAdmissible_iff hFc).2 (hHx x b))).symm
  have e2 : ∀ x y α, ∑ b, E.proj x c b * H x b y α = H x c y α := fun x y α => by
    conv_rhs => rw [← hP x c]
    simp [Finset.sum_apply]
  simp only [e1] at h
  rw [← h]
  refine congrArg F (funext fun y => funext fun α => integral_congr_ae (.of_forall fun x => ?_))
  simp only [s, Fin.append_right, Function.comp_def, Fin.append_left, e2]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The projection of a product. -/
theorem projectKernel_slotTensor (i : Fin (1 + k)) (f : M → ℝ) (a : Fin E.size)
    (w : Kernel E k) : E.projectKernel (slotTensor i f a w) =
      ∑ b, slotTensor i (fun z => E.proj z b a * f z) b (E.projectKernel w) := by
  funext y α
  simp only [Finset.sum_apply, slotTensor, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    FieldBundle.projectKernel]
  let e : Fin E.size × (Fin k → Fin E.size) ≃ (Fin (1 + k) → Fin E.size) :=
    ⟨fun p => insertPlace i p.1 p.2, fun β => (β i, β ∘ otherPlaces i),
      fun p => Prod.ext (insertPlace_self i p.1 p.2) (funext fun l => insertPlace_otherPlaces i _ _ l),
      fun β => insertPlace_eq_self i β⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single a (fun b hb => ?_)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [e, Equiv.coe_fn_mk, prod_otherPlaces i, insertPlace_self, if_true,
      insertPlace_otherPlaces, Function.comp_def]
    ring
  · refine Finset.sum_eq_zero fun β _ => ?_
    simp [e, hb]

/-- **A smoothing map in one place of any functional with compact support makes it smooth
there.** -/
theorem IsSmoothingMap.isSmoothAt_slotMap {R : FieldOp E} (hR : IsSmoothingMap μ R)
    (hRp : IsProperFieldMap R) (hμ : IsSmoothPositiveDensity n μ) (d : ℤ) (i : Fin (1 + k))
    {F : Functional E (1 + k)} (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    IsSmoothAt μ i (slotMap d R i F) := by
  obtain ⟨K, hK, ⟨C, hC, hK0⟩, hKP, hRK⟩ := hR
  let D : Set M := ⋃ l, (fun y : Fin (1 + k) → M => y l) '' distSupport F
  have hD : IsCompact D := isCompact_iUnion fun l => hFc.image (continuous_apply l)
  let Φ : M → Fin E.size → Kernel E k → Kernel E (1 + k) := fun x c w y α =>
    K (y i) x (α i) c *
      scaleDegree (placeSign d i) w (y ∘ otherPlaces i) (α ∘ otherPlaces i)
  have hKr : ∀ z x, E.proj z * K z x = K z x ∧ K z x * E.proj x = K z x := fun z x => by
    constructor
    · conv_lhs => rw [← hKP z x]
      rw [← mul_assoc, ← mul_assoc, E.proj_mul_proj, hKP]
    · conv_lhs => rw [← hKP z x]
      rw [mul_assoc, E.proj_mul_proj, hKP]
  have hΦ : ∀ {w : Kernel E k}, IsSmoothKernel w → ∀ c,
      ContMDiff ((𝓡 n).prod (powModel n (1 + k))) 𝓘(ℝ, (Fin (1 + k) → Fin E.size) → ℝ) ∞
        fun q : M × (Fin (1 + k) → M) => Φ q.1 c w q.2 := fun hw c =>
    contMDiff_pi_space.2 fun α => ((hK (α i) c).comp
      (((contMDiff_pow_apply i).comp contMDiff_snd).prodMk contMDiff_fst)).mul
        ((contMDiff_pi_space.1 (hw.scaleDegree _) _).comp
          ((contMDiff_pow_comp _).comp contMDiff_snd))
  have hΦx : ∀ {w : Kernel E k}, IsSmoothKernel w → ∀ x c, IsSmoothKernel (Φ x c w) :=
    fun hw x c => (hΦ hw c).comp (contMDiff_const.prodMk contMDiff_id)
  have hadm : ∀ {w : Kernel E k}, IsSmoothKernel w → ∀ x c, IsAdmissible F (Φ x c w) :=
    fun hw x c => (isAdmissible_iff hFc).2 (hΦx hw x c)
  let δ : M → Fin E.size → Functional E k := fun x c => onSmooth fun w => F (Φ x c w)
  have hδ : ∀ x c, IsDistribution (δ x c) ∧ distSupport (δ x c) ⊆ univ.pi fun _ => D := by
    intro x c
    refine isDistribution_of_localised (isCompact_univ_pi fun _ : Fin k => hD)
      (fun s t hs ht => ?_) (fun a s hs => ?_) (fun s hs => onSmooth_of_not _ hs)
      (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
    · simp only [δ, onSmooth_apply _ hs, onSmooth_apply _ ht, onSmooth_apply _ (hs.add ht)]
      rw [← hF.map_add _ _ (hadm hs x c) (hadm ht x c)]
      exact congrArg F (funext fun y => funext fun α => by simp [Φ, scaleDegree, mul_add])
    · simp only [δ, onSmooth_apply _ hs, onSmooth_apply _ (hs.const_smul a)]
      rw [← hF.map_smul a _ (hadm hs x c)]
      exact congrArg F (funext fun y => funext fun α => by simp [Φ, scaleDegree]; ring)
    · simp only [δ, onSmooth_apply _ hs, onSmooth_apply _ (hs.mul_fun hφ)]
      rw [show Φ x c (φ • s) = (fun y => φ (y ∘ otherPlaces i)) • Φ x c s from
        funext fun y => funext fun α => by simp [Φ, scaleDegree, mul_left_comm]]
      refine hF.apply_mul_fun hFc (hφ.comp (contMDiff_pow_comp _)) (fun y hy => ?_) (hΦx hs x c)
      exact ((continuous_pi fun l => continuous_apply (otherPlaces i l)).tendsto y).eventually
        (h1 (y ∘ otherPlaces i) fun l _ => mem_iUnion.2 ⟨otherPlaces i l, y, hy, rfl⟩)
    · simp only [δ, onSmooth_apply _ hs, onSmooth_apply _ hs.projectKernel]
      have e : ∀ u : Kernel E k, Φ x c u =
          ∑ a, slotTensor i (fun z => K z x a c) a (scaleDegree (placeSign d i) u) := fun u => by
        funext y α
        simp [Φ, Finset.sum_apply, slotTensor]
      have hlin : E.projectKernel (Φ x c s) = Φ x c (E.projectKernel s) := by
        have hsum : E.projectKernel (∑ a, slotTensor i (fun z => K z x a c) a
            (scaleDegree (placeSign d i) s)) = ∑ a, E.projectKernel (slotTensor i
              (fun z => K z x a c) a (scaleDegree (placeSign d i) s)) := by
          funext y α
          simp only [FieldBundle.projectKernel, Finset.sum_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [e, e, hsum]
        simp only [projectKernel_slotTensor, projectKernel_scaleDegree]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        funext y α
        simp only [Finset.sum_apply, slotTensor]
        split_ifs
        · rw [← Finset.sum_mul, ← Matrix.mul_apply, (hKr _ x).1]
        · simp
      rw [← hlin, hF.apply_projectKernel _ (hadm hs x c)]
    · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
        hσ.comp (contMDiff_const.prodMk contMDiff_id)
      simp only [δ, onSmooth_apply _ (hσ' _)]
      exact hF.contDiff_family m (fun t => Φ x c (σ t)) (contMDiff_pi_space.2 fun α =>
        ((hK (α i) c).comp (((contMDiff_pow_apply i).comp contMDiff_snd).prodMk
          contMDiff_const)).mul (contMDiff_const.mul ((contMDiff_pi_space.1 hσ _).comp
            (contMDiff_fst.prodMk ((contMDiff_pow_comp _).comp contMDiff_snd)))))
        fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun t _ => inter_subset_right⟩
  refine ⟨C ∪ D, δ, hC.union hD, ⟨fun x c => (hδ x c).1, fun c w hw => ?_,
    fun x c => (hδ x c).2.trans (pi_mono fun _ _ => subset_union_right), fun x hx c => ?_⟩,
    fun f c w hf hfc hw => ?_⟩
  · simp only [δ, onSmooth_apply _ hw.1]
    exact (hF.contMDiff_apply_family hFc (m := 0) (k := 1) (fun _ y => Φ (y 0) c w)
      ((hΦ hw.1 c).comp (((contMDiff_pow_apply 0).comp
        (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk
        (contMDiff_pow_iff.2 fun _ => contMDiff_id))
  · funext w
    by_cases hw : IsSmoothKernel w
    · have h0 : Φ x c w = 0 := funext fun y => funext fun α => by
        simp [Φ, hK0 (y i) x (.inr fun h => hx (.inl h))]
      simp [δ, onSmooth_apply _ hw, h0, hF.map_zero]
    · simp [δ, onSmooth_of_not _ hw]
  · have hP : ∀ x a, ∑ b, E.proj x a b • Φ x b w = Φ x a w := fun x a => by
      funext y α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Φ, ← mul_assoc, ← Finset.sum_mul]
      refine congrArg (· * _) ?_
      conv_rhs => rw [← (hKr (y i) x).2, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm, show E.proj x b a = E.proj x a b from
        (congrFun (congrFun (E.proj_transpose x) b) a).symm]
    simp only [δ, onSmooth_apply _ hw]
    rw [← hF.apply_integral hFc hμ (fun x b => Φ x b w) (hΦ hw) hP hf hfc c,
      slotMap_apply _ R i F (isSmoothKernel_slotTensor i hf c hw),
      hRp.applyAt_slotTensor_self d i hf c w]
    refine congrArg F (funext fun y => funext fun α => ?_)
    simp only [Finset.sum_apply, slotTensor, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      hRK _ (contMDiff_singleField hf c), ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Φ, singleField, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

end BVTheory
