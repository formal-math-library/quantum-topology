/-
Local parametrices make functionals with smooth derivation smooth in every place.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotAlgebra
import Canon.Lemmas.FieldTheory.BV.SlotPermutation

/-!
# From local parametrices to smooth first derivatives

Let `Q` be a square-zero operator of degree one with a transpose and with local parametrices
around every point of `U`.  If the derivation of a functional with compact support in `U` is
smooth in every place, finitely many steps with parametrices in each place change the functional
by derivations to one that is smooth in every place.  Averaged over the permutations this gives
a symmetric correction.

## Main definitions

* `BVTheory.IsSmoothOver`: smoothness in one place over a set of its points.

## Main results

* `BVTheory.exists_add_opDerivationSmooth_isSmoothAt`: smoothing in all places.
* `BVTheory.exists_sub_opDerivationSmooth_isFirstDerivative`: the symmetric form.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Multiplication of the fields by a function is proper. -/
theorem isProperFieldMap_mulField {θ : M → ℝ} (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ) :
    IsProperFieldMap (mulField E θ) :=
  isProperFieldMap_mul_projectField hθ

/-- Around a compact subset of an open set there is a smooth function with compact support in
the open set that is one near the compact set. -/
theorem exists_compact_cutoff {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  choose! χ hχ hc hsub h1 using fun x (hx : x ∈ K) =>
    exists_bump_eq_one (n := n) hO (finite_singleton x) (singleton_subset_iff.2 (hKO hx))
  obtain ⟨t, ψ, ht, hψ, O', hO', hKO', hsum⟩ :=
    exists_cutoffs hK χ hχ fun x hx => h1 x hx x rfl
  have hts : tsupport (fun x => ∑ p ∈ t, ψ p x) ⊆ ⋃ p ∈ t, tsupport (χ p) := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_biUnion_finset fun p _ => isClosed_tsupport _)
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact mem_iUnion₂.2 ⟨p, hp, (hψ p hp).2.1 (subset_tsupport _ hne)⟩
  exact ⟨_, contMDiff_finsetSum fun p hp => (hψ p hp).1,
    (t.isCompact_biUnion fun p hp => hc p (ht hp)).of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans (iUnion₂_subset fun p hp => hsub p (ht hp)),
    fun x hx => Filter.eventually_of_mem (hO'.mem_nhds (hKO' hx)) hsum⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- Multiplication by a function is its own transpose. -/
theorem isTransposePair_mulField {θ : M → ℝ} (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ) :
    IsTransposePair μ (mulField E θ) (mulField E θ) :=
  ⟨isProperFieldMap_mulField hθ, isProperFieldMap_mulField hθ, fun u v _ _ _ _ =>
    integral_congr_ae (.of_forall fun x => by
      simp only [mulField_apply, Pi.smul_apply, smul_eq_mul, FieldBundle.projectField,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show E.proj x b a = E.proj x a b from
        (congrFun (congrFun (E.proj_transpose x) b) a).symm]
      ring)⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Sums of transposed maps are transposed. -/
theorem IsTransposePair.add (hμ : IsSmoothPositiveDensity n μ) {A A' B B' : FieldOp E}
    (h : IsTransposePair μ A B) (h' : IsTransposePair μ A' B') :
    IsTransposePair μ (A + A') (B + B') := by
  have := hμ.isLocallyFiniteMeasure
  refine ⟨h.left.add h'.left, h.right.add h'.right, fun u v hu huc hv hvc => ?_⟩
  have hi : ∀ {a b : M → Fin E.size → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ a →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ b → (HasCompactSupport a ∨ HasCompactSupport b) →
        Integrable (fun x => ∑ c, a x c * b x c) μ := fun {a b} ha hb hc =>
    integrable_finsetSum _ fun c _ =>
      (((continuous_apply c).comp ha.continuous).mul
        ((continuous_apply c).comp hb.continuous)).integrable_of_hasCompactSupport <| by
        rcases hc with hc | hc
        · exact (hc.comp_left (g := fun p : Fin E.size → ℝ => p c) rfl).mul_right
        · exact (hc.comp_left (g := fun p : Fin E.size → ℝ => p c) rfl).mul_left
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [integral_add (hi (h.left.contMDiff_apply hu) hv (.inr hvc))
      (hi (h'.left.contMDiff_apply hu) hv (.inr hvc)),
    integral_add (hi hu (h.right.contMDiff_apply hv) (.inl huc))
      (hi hu (h'.right.contMDiff_apply hv) (.inl huc)),
    h.integral_eq u v hu huc hv hvc, h'.integral_eq u v hu huc hv hvc]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- Multiples of transposed maps are transposed. -/
theorem IsTransposePair.const_smul {A B : FieldOp E} (h : IsTransposePair μ A B) (c : ℝ) :
    IsTransposePair μ (c • A) (c • B) :=
  ⟨h.left.const_smul c, h.right.const_smul c, fun u v hu huc hv hvc => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ c, ← Finset.mul_sum,
      integral_const_mul, h.integral_eq u v hu huc hv hvc]⟩

/-- A functional is smooth in its `i`-th place over a set of points when its products with test
functions of that point supported in the set are smooth there. -/
def IsSmoothOver (μ : Measure M) (i : Fin (1 + k)) (O : Set M) (F : Functional E (1 + k)) :
    Prop :=
  ∀ θ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
    IsSmoothAt μ i (slotMap 0 (mulField E θ) i F)

variable {i : Fin (1 + k)} {F : Functional E (1 + k)}

omit [BorelSpace M] in
/-- Scaling keeps smoothness in a place. -/
theorem IsSmoothAt.scaleFunctional (h : IsSmoothAt μ i F) (ε : (Fin (1 + k) → ℤ) → ℝ) :
    IsSmoothAt μ i (BVTheory.scaleFunctional ε F) := by
  obtain ⟨C, δ, hC, hδ, e⟩ := h
  let ε' : Fin E.size → (Fin k → ℤ) → ℝ := fun c d => ε (insertPlace i (E.degree c) d)
  refine ⟨C, _, hC, hδ.scaleReindex hC (fun _ => 1) ε', fun f c w hf hfc hw => ?_⟩
  have hst : scaleDegree ε (slotTensor i f c w) = slotTensor i f c (scaleDegree (ε' c) w) := by
    funext y α
    simp only [scaleDegree, slotTensor]
    split_ifs with h
    · simp only [ε', ← h, Function.comp_apply]
      have e' : insertPlace i (E.degree (α i)) (fun l => E.degree (α (otherPlaces i l))) =
          fun j => E.degree (α j) := insertPlace_eq_self i fun j => E.degree (α j)
      rw [e']
      ring
    · rw [mul_zero]
  rw [scaleFunctional_apply _ _ (isSmoothKernel_slotTensor i hf c hw), hst,
    e f c _ hf hfc (hw.scaleDegree _)]
  exact integral_congr_ae (.of_forall fun x => by
    simp [onSmooth_apply _ hw, scaleFunctional_apply _ _ hw, reindex_one])

omit [BorelSpace M] in
/-- A map in another place, as a derivation, keeps smoothness in a place. -/
theorem IsSmoothAt.slotDerivation_of_ne (h : IsSmoothAt μ i F) {A : FieldOp E}
    (hA : IsProperFieldMap A) {j : Fin (1 + k)} (hj : j ≠ i) :
    IsSmoothAt μ i (slotDerivation A j F) := by
  rw [slotDerivation_eq_scaleFunctional]
  exact (h.slotMap_of_ne hA 1 hj).scaleFunctional _

/-- A map with a transpose in any place, as a derivation, keeps smoothness in a place. -/
theorem IsSmoothAt.slotDerivation (hμ : IsSmoothPositiveDensity n μ) (h : IsSmoothAt μ i F)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) {A B : FieldOp E}
    (hp : IsTransposePair μ A B) (j : Fin (1 + k)) :
    IsSmoothAt μ i (BVTheory.slotDerivation A j F) := by
  rcases eq_or_ne j i with rfl | hj
  · rw [slotDerivation_eq_scaleFunctional]
    exact (h.slotMap_self hμ hF hFc hp 1).scaleFunctional _
  · exact h.slotDerivation_of_ne hp.left hj

/-- A map with a transpose in any place keeps smoothness in a place. -/
theorem IsSmoothAt.slotMap (hμ : IsSmoothPositiveDensity n μ) (h : IsSmoothAt μ i F)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) {A B : FieldOp E}
    (hp : IsTransposePair μ A B) (d : ℤ) (j : Fin (1 + k)) :
    IsSmoothAt μ i (BVTheory.slotMap d A j F) := by
  rcases eq_or_ne j i with rfl | hj
  · exact h.slotMap_self hμ hF hFc hp d
  · exact h.slotMap_of_ne hp.left d hj

omit [T2Space M] [BorelSpace M] [MeasurableSpace M] in
/-- The product with a function of one place, through the product with the function. -/
theorem slotMap_mulField_apply {θ : M → ℝ} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    {w : Kernel E (1 + k)} (hw : IsSmoothKernel w) :
    slotMap 0 (mulField E θ) i F w = F ((fun y : Fin (1 + k) → M => θ (y i)) • w) := by
  have hP := isProperFieldMap_projectField (E := E)
  have e : applyAt 0 (mulField E θ) i w = applyAt 0 (E.projectField : FieldOp E) i
      ((fun y : Fin (1 + k) → M => θ (y i)) • w) := by
    funext x α
    simp only [applyAt_eq, mulField_apply, slotField, Pi.smul_apply', Pi.smul_apply, smul_eq_mul,
      FieldBundle.projectField, Matrix.mulVec, dotProduct, Finset.mul_sum, update_self]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [slotMap_apply _ _ i F hw, e]
  exact slotMap_projectField hP i hF hFc
    (hw.mul_fun (hθ.comp (contMDiff_pow_apply i)))

omit [T2Space M] [BorelSpace M] [MeasurableSpace M] in
/-- A function equal to one near the points of a place does nothing. -/
theorem slotMap_mulField_eq_self {θ : M → ℝ} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (h1 : ∀ y ∈ distSupport F, θ =ᶠ[𝓝 (y i)] 1) : slotMap 0 (mulField E θ) i F = F :=
  funext fun w => by
  by_cases hw : IsSmoothKernel w
  · rw [slotMap_mulField_apply hF hFc hθ hw,
      hF.apply_mul_fun (φ := fun y => θ (y i)) hFc (hθ.comp (contMDiff_pow_apply i))
        (fun y hy => ?_) hw]
    exact ((continuous_apply i).tendsto y).eventually (h1 y hy)
  · simp [slotMap, hw, hF.apply_of_not_isAdmissible w fun ha => hw ha.1]

omit [BorelSpace M] in
/-- A functional is smooth in a place over the points off its support. -/
theorem isSmoothOver_compl (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    IsSmoothOver μ i ((fun y : Fin (1 + k) → M => y i) '' distSupport F)ᶜ F := by
  intro θ hθ hθc hsub
  have e : ∀ w, IsSmoothKernel w → slotMap 0 (mulField E θ) i F w = (0 : Functional E (1 + k)) w :=
    fun w hw => by
      rw [slotMap_mulField_apply hF hFc hθ hw, Pi.zero_apply, ← hF.map_zero]
      refine hF.apply_congr hFc (hw.mul_fun (hθ.comp (contMDiff_pow_apply i)))
        isSmoothKernel_zero fun y hy => ?_
      have h0 := ((continuous_apply i).tendsto y).eventually
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hsub h ⟨y, hy, rfl⟩)
      filter_upwards [h0] with z hz
      simp only [Pi.zero_apply] at hz
      funext α
      simp [hz]
  exact isSmoothAt_zero.congr e

omit [BorelSpace M] in
/-- Smoothness over all points is smoothness. -/
theorem IsSmoothOver.isSmoothAt (h : IsSmoothOver μ i univ F) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) : IsSmoothAt μ i F := by
  obtain ⟨θ, hθ, hθc, -, h1⟩ := exists_compact_cutoff (n := n)
    (hFc.image (continuous_apply i)) isOpen_univ (subset_univ _)
  rw [← slotMap_mulField_eq_self (i := i) hF hFc hθ fun y hy => h1 _ ⟨y, hy, rfl⟩]
  exact h θ hθ hθc (subset_univ _)

variable {U : Set M} {q : ℤ} {Q : FieldOp E}

/-- A map with a transpose that is smoothing over `W` and off the diagonal spreads smoothness in
a place from `O` to `O ∪ W`. -/
theorem IsSmoothOver.slotMap_union (hμ : IsSmoothPositiveDensity n μ) {R R' : FieldOp E}
    (hR : IsTransposePair μ R R') {W : Set M} (hW : IsOpen W)
    (hsW : ∀ θ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ → HasCompactSupport θ → tsupport θ ⊆ W →
      IsSmoothingMap μ (R ∘ mulField E θ : FieldOp E))
    (hsd : ∀ θ₁ θ₂ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ₁ → HasCompactSupport θ₁ →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ₂ → HasCompactSupport θ₂ →
        Disjoint (tsupport θ₁) (tsupport θ₂) →
          IsSmoothingMap μ (mulField E θ₁ ∘ R ∘ mulField E θ₂ : FieldOp E))
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) {O : Set M} (hO : IsOpen O)
    (hsO : IsSmoothOver μ i O F) {θ : M → ℝ} (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hθc : HasCompactSupport θ) (hsub : tsupport θ ⊆ O ∪ W) :
    IsSmoothAt μ i (BVTheory.slotMap 0 (R ∘ mulField E θ : FieldOp E) i F) := by
  -- split the function between `O` and `W`
  obtain ⟨χ, hχ, hχc, hχO, hχ1⟩ := exists_compact_cutoff (n := n) (hθc.diff hW) hO
    fun x hx => (hsub hx.1).resolve_right hx.2
  have hθ₁ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => θ x * χ x := hθ.mul hχ
  have hθ₂ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => θ x * (1 - χ x) :=
    hθ.mul (contMDiff_const.sub hχ)
  have hθ₁c : HasCompactSupport fun x => θ x * χ x := hθc.mul_right
  have hθ₂c : HasCompactSupport fun x => θ x * (1 - χ x) := hθc.mul_right
  have hθ₂W : tsupport (fun x => θ x * (1 - χ x)) ⊆ W := fun x hx => by
    by_contra hxW
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [hχ1 x ⟨tsupport_mul_subset_left hx, hxW⟩] with y hy
    simp [hy]
  have hsplit : BVTheory.slotMap 0 (R ∘ mulField E θ : FieldOp E) i F =
      BVTheory.slotMap 0 (R ∘ mulField E (fun x => θ x * χ x) : FieldOp E) i F +
        BVTheory.slotMap 0 (R ∘ mulField E (fun x => θ x * (1 - χ x)) : FieldOp E) i F :=
    funext fun w => by
    by_cases hw : IsSmoothKernel w
    · have h1 :=
        (hR.left.comp (isProperFieldMap_mulField (E := E) hθ₁)).isSmoothKernel_applyAt 0 i hw
      have h2 :=
        (hR.left.comp (isProperFieldMap_mulField (E := E) hθ₂)).isSmoothKernel_applyAt 0 i hw
      rw [Pi.add_apply, slotMap_apply _ _ i F hw, slotMap_apply _ _ i F hw,
        slotMap_apply _ _ i F hw,
        ← hF.map_add _ _ ((isAdmissible_iff hFc).2 h1) ((isAdmissible_iff hFc).2 h2)]
      refine congrArg F (funext fun x => funext fun α => ?_)
      have hu := hw.contMDiff_slotField i x α
      have emul : mulField E θ (slotField i x α w) =
          mulField E (fun x => θ x * χ x) (slotField i x α w) +
            mulField E (fun x => θ x * (1 - χ x)) (slotField i x α w) := funext fun z => by
        simp only [mulField_apply, Pi.add_apply, ← add_smul]
        ring_nf
      simp only [Pi.add_apply, applyAt_eq, Function.comp_apply, emul,
        hR.left.map_add _ _ ((isProperFieldMap_mulField hθ₁).contMDiff_apply hu)
          ((isProperFieldMap_mulField hθ₂).contMDiff_apply hu), mul_add]
    · simp [slotMap, hw]
  rw [hsplit]
  refine IsSmoothAt.add hμ ?_ ((hsW _ hθ₂ hθ₂c hθ₂W).isSmoothAt_slotMap
    (hR.left.comp (isProperFieldMap_mulField hθ₂)) hμ 0 i hF hFc)
  -- over `O`, the part that leaves the support is smoothing
  have hθ₁O : tsupport (fun x => θ x * χ x) ⊆ O := tsupport_mul_subset_right.trans hχO
  obtain ⟨ρ, hρ, hρc, hρO, hρ1⟩ := exists_compact_cutoff (n := n) hθ₁c hO hθ₁O
  obtain ⟨D', hD', hD'out⟩ := hR.left.exists_output _ hθ₁c
  obtain ⟨σ, hσ, hσc, -, hσ1⟩ := exists_compact_cutoff (n := n) hD' isOpen_univ (subset_univ _)
  set θ₁ : M → ℝ := fun x => θ x * χ x
  have hτ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => σ x * (1 - ρ x) :=
    hσ.mul (contMDiff_const.sub hρ)
  have hdisj : Disjoint (tsupport fun x => σ x * (1 - ρ x)) (tsupport θ₁) :=
    disjoint_right.2 fun x hx hxτ => notMem_tsupport_iff_eventuallyEq.2
      ((hρ1 x hx).mono fun y hy => by simp [hy]) hxτ
  have hsm := hsd _ θ₁ hτ hσc.mul_right hθ₁ hθ₁c hdisj
  have hθ₁R := hR.left.comp (isProperFieldMap_mulField (E := E) hθ₁)
  have hρR := (isProperFieldMap_mulField (E := E) hρ).comp hθ₁R
  have hτR := (isProperFieldMap_mulField (E := E) hτ).comp hθ₁R
  have hdec : BVTheory.slotMap 0 (R ∘ mulField E θ₁ : FieldOp E) i F =
      BVTheory.slotMap 0 (mulField E ρ ∘ R ∘ mulField E θ₁ : FieldOp E) i F +
        BVTheory.slotMap 0
          (mulField E (fun x => σ x * (1 - ρ x)) ∘ R ∘ mulField E θ₁ : FieldOp E) i F :=
    funext fun w => by
    by_cases hw : IsSmoothKernel w
    · have h1 := hρR.isSmoothKernel_applyAt 0 i hw
      have h2 := hτR.isSmoothKernel_applyAt 0 i hw
      rw [Pi.add_apply, slotMap_apply _ _ i F hw, slotMap_apply _ _ i F hw,
        slotMap_apply _ _ i F hw,
        ← hF.map_add _ _ ((isAdmissible_iff hFc).2 h1) ((isAdmissible_iff hFc).2 h2)]
      refine congrArg F (funext fun x => funext fun α => ?_)
      have hu := hw.contMDiff_slotField i x α
      have hv := (isProperFieldMap_mulField (E := E) hθ₁).contMDiff_apply hu
      have hvsub : tsupport (mulField E θ₁ (slotField i x α w)) ⊆ tsupport θ₁ :=
        closure_mono fun z hz h0 => hz (by rw [mulField_apply, h0, zero_smul])
      have epr := congrFun (hR.left.projectField_apply _ hv) (x i)
      simp only [Pi.add_apply, applyAt_eq, Function.comp_apply, mulField_apply, Pi.smul_apply,
        smul_eq_mul, ← mul_add, ← add_mul, epr]
      congr 1
      by_cases hx : x i ∈ D'
      · rw [show σ (x i) = 1 from (hσ1 _ hx).eq_of_nhds]
        ring
      · rw [hD'out _ hv hvsub _ hx, Pi.zero_apply, mul_zero]
    · simp [slotMap, hw]
  rw [hdec]
  refine IsSmoothAt.add hμ ?_ (hsm.isSmoothAt_slotMap hτR hμ 0 i hF hFc)
  have eρ : BVTheory.slotMap 0 (mulField E ρ ∘ R ∘ mulField E θ₁ : FieldOp E) i F =
      BVTheory.slotMap 0 (R ∘ mulField E θ₁ : FieldOp E) i
        (BVTheory.slotMap 0 (mulField E ρ) i F) := by
    rw [slotMap_slotMap_self hθ₁R (isProperFieldMap_mulField hρ), zero_add]
  rw [eρ]
  obtain ⟨D₂, hD₂, -, hspec₂⟩ := (isProperFieldMap_mulField (E := E) hρ).exists_slotMap_spec
    (isCompact_iUnion fun l : Fin (1 + k) => hFc.image (continuous_apply l))
  obtain ⟨hρd, hρs⟩ := hspec₂ 0 i hF fun y hy l _ => mem_iUnion.2 ⟨l, y, hy, rfl⟩
  exact (hsO ρ hρ hρc hρO).slotMap hμ hρd
    ((isCompact_univ_pi fun _ => hD₂).of_isClosed_subset (isClosed_distSupport _) hρs)
    (hR.comp (isTransposePair_mulField hθ₁)) 0 i


omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [MeasurableSpace M] in
/-- The remainder of a homotopy as a sum. -/
theorem homotopyRemainder_eq (Q H : FieldOp E) : homotopyRemainder Q H =
    mulField E (fun _ => 1) +
      ((-1 : ℝ) • (Q ∘ H : FieldOp E) + (-1 : ℝ) • (H ∘ Q : FieldOp E)) := by
  funext u x a
  simp only [homotopyRemainder, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    mulField_apply, Function.comp_apply]
  ring

omit [IsManifold (𝓡 n) ∞ M] in
/-- The remainder of a homotopy of transposed maps has a transpose. -/
theorem exists_isTransposePair_homotopyRemainder (hμ : IsSmoothPositiveDensity n μ)
    {Q H : FieldOp E} (hQt : ∃ Q', IsTransposePair μ Q Q') (hHt : ∃ H', IsTransposePair μ H H') :
    ∃ R', IsTransposePair μ (homotopyRemainder Q H) R' := by
  obtain ⟨Q', hQ⟩ := hQt
  obtain ⟨H', hH⟩ := hHt
  exact ⟨_, homotopyRemainder_eq Q H ▸ (isTransposePair_mulField contMDiff_const).add hμ
    (((hQ.comp hH).const_smul _).add hμ ((hH.comp hQ).const_smul _))⟩

/-- **One step with a local parametrix.** -/
theorem exists_step (hμ : IsSmoothPositiveDensity n μ) (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hQt : ∃ Q', IsTransposePair μ Q Q') (hU : IsOpen U) {W : Set M} (hW : IsOpen W)
    {H : FieldOp E} (hH : IsLocalParametrix μ Q U W H)
    (hF : F ∈ slotTerms E (fun _ : Fin (1 + k) => U) q)
    (hQF : ∀ j, IsSmoothAt μ j (opDerivationSmooth Q F)) (i : Fin (1 + k)) :
    ∃ G ∈ slotTerms E (fun _ : Fin (1 + k) => U) (q - 1),
      F + opDerivationSmooth Q G ∈ slotTerms E (fun _ : Fin (1 + k) => U) q ∧
      opDerivationSmooth Q (F + opDerivationSmooth Q G) = opDerivationSmooth Q F ∧
      (∀ j, IsSmoothAt μ j F → IsSmoothAt μ j (F + opDerivationSmooth Q G)) ∧
      ∀ O, IsOpen O → IsSmoothOver μ i O F →
        IsSmoothOver μ i (O ∪ W) (F + opDerivationSmooth Q G) := by
  obtain ⟨H', hHt⟩ := hH.exists_transpose
  obtain ⟨Q', hQt⟩ := hQt
  obtain ⟨C, hCU, hC, hin, hout⟩ := hH.exists_support
  have hHk : KeepsCompactsIn H U := fun D hDU hD =>
    ⟨D ∪ C, union_subset hDU hCU, hD.union hC, fun u hu h0 x _ =>
      congrFun (hin u hu fun y hy => h0 y (.inr hy)) x⟩
  have hmem : ∀ {q : ℤ} {G : Functional E (1 + k)},
      G ∈ slotTerms E (fun _ : Fin (1 + k) => U) (q - 1) →
        opDerivationSmooth Q G ∈ slotTerms E (fun _ : Fin (1 + k) => U) q := fun {q G} hG => by
    rw [opDerivationSmooth_eq_sum_slot]
    exact Submodule.sum_mem _ fun j _ => slotDerivation_mem' hQ.isProperFieldMap
      hQ.isHomogeneousFieldMap hU (hQ.keepsCompactsIn U) j hG (by omega)
  set G := slotDerivation H i F
  have hG : G ∈ slotTerms E (fun _ : Fin (1 + k) => U) (q - 1) :=
    slotDerivation_mem' hHt.left hH.isHomogeneous hU hHk i hF (by omega)
  obtain ⟨R', hR⟩ := exists_isTransposePair_homotopyRemainder hμ ⟨Q', hQt⟩ ⟨H', hHt⟩
  set R := homotopyRemainder Q H
  obtain ⟨D, hD, -, hspec⟩ := hR.left.exists_slotMap_spec
    (isCompact_iUnion fun l : Fin (1 + k) => hF.2.1.image (continuous_apply l))
  obtain ⟨hRd, hRs⟩ := hspec 0 i hF.1 fun y hy l _ => mem_iUnion.2 ⟨l, y, hy, rfl⟩
  have hRc : IsCompact (distSupport (slotMap 0 R i F)) :=
    (isCompact_univ_pi fun _ => hD).of_isClosed_subset (isClosed_distSupport _) hRs
  have hQF' := hmem (q := q + 1) (G := F) (by rwa [add_sub_cancel_right])
  have e : F + opDerivationSmooth Q G =
      slotMap 0 R i F + (-1 : ℝ) • slotDerivation H i (opDerivationSmooth Q F) := by
    rw [neg_one_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact add_slotDerivation_homotopy hQ hHt.left hH.isHomogeneous i hF.1 hF.2.1
  have hh : ∀ j, IsSmoothAt μ j (slotDerivation H i (opDerivationSmooth Q F)) := fun j =>
    (hQF j).slotDerivation hμ hQF'.1 hQF'.2.1 hHt i
  refine ⟨G, hG, Submodule.add_mem _ hF (hmem hG), ?_, fun j hj => ?_, fun O hO hsO => ?_⟩
  · rw [map_add, opDerivationSmooth_opDerivationSmooth hQ hQ2 hG.1 hG.2.1, add_zero]
  · rw [e]
    exact (hj.slotMap hμ hF.1 hF.2.1 hR 0 i).add hμ ((hh j).const_smul _)
  -- smoothness over `O ∪ W`
  intro θ hθ hθc hsub
  rw [e]
  set T := slotDerivation H i (opDerivationSmooth Q F)
  have hT := slotDerivation_mem' (e := q) hHt.left hH.isHomogeneous hU hHk i hQF' (by omega)
  have hlin : slotMap 0 (mulField E θ) i (slotMap 0 R i F + (-1 : ℝ) • T) =
      slotMap 0 (mulField E θ) i (slotMap 0 R i F) +
        (-1 : ℝ) • slotMap 0 (mulField E θ) i T := funext fun w => by
    by_cases hw : IsSmoothKernel w <;> simp [slotMap, hw]
  rw [hlin, slotMap_slotMap_self (isProperFieldMap_mulField hθ) hR.left, zero_add]
  exact (hsO.slotMap_union hμ hR hW hH.isSmoothingMap_mulField hH.isSmoothingMap_of_disjoint
    hF.1 hF.2.1 hO hθ hθc hsub).add hμ
    (((hh i).slotMap hμ hT.1 hT.2.1 (isTransposePair_mulField hθ) 0 i).const_smul _)

/-- **Smoothing in every place** by local parametrices. -/
theorem exists_add_opDerivationSmooth_isSmoothAt (hμ : IsSmoothPositiveDensity n μ)
    (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hQt : ∃ Q', IsTransposePair μ Q Q') (hU : IsOpen U)
    (hpar : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ H, IsLocalParametrix μ Q U W H)
    (hF : F ∈ slotTerms E (fun _ : Fin (1 + k) => U) q)
    (hQF : ∀ j, IsSmoothAt μ j (opDerivationSmooth Q F)) :
    ∃ G ∈ slotTerms E (fun _ : Fin (1 + k) => U) (q - 1),
      ∀ j, IsSmoothAt μ j (F + opDerivationSmooth Q G) := by
  classical
  suffices h : ∀ S : Finset (Fin (1 + k)), ∃ G ∈ slotTerms E (fun _ : Fin (1 + k) => U) (q - 1),
      F + opDerivationSmooth Q G ∈ slotTerms E (fun _ : Fin (1 + k) => U) q ∧
      opDerivationSmooth Q (F + opDerivationSmooth Q G) = opDerivationSmooth Q F ∧
      ∀ j ∈ S, IsSmoothAt μ j (F + opDerivationSmooth Q G) by
    obtain ⟨G, hG, -, -, hs⟩ := h Finset.univ
    exact ⟨G, hG, fun j => hs j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, by simpa using hF, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨G, hG, hF', hQF', hs⟩ := ih
    set F' := F + opDerivationSmooth Q G with hF'def
    let C := (fun y : Fin (1 + k) → M => y i) '' distSupport F'
    have hC : IsCompact C := hF'.2.1.image (continuous_apply i)
    have hCU : C ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact hF'.2.2.1 hy i trivial
    choose! W hW hxW H hH using hpar
    obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover W fun x hx => (hW x (hCU hx)).mem_nhds
      (hxW x (hCU hx))
    -- one patch after the other
    have key : ∀ t' ⊆ t, ∃ G' ∈ slotTerms E (fun _ : Fin (1 + k) => U) (q - 1),
        F' + opDerivationSmooth Q G' ∈ slotTerms E (fun _ : Fin (1 + k) => U) q ∧
        opDerivationSmooth Q (F' + opDerivationSmooth Q G') = opDerivationSmooth Q F' ∧
        (∀ j, IsSmoothAt μ j F' → IsSmoothAt μ j (F' + opDerivationSmooth Q G')) ∧
        IsSmoothOver μ i (Cᶜ ∪ ⋃ x ∈ t', W x) (F' + opDerivationSmooth Q G') := by
      intro t' ht'
      induction t' using Finset.induction_on with
      | empty =>
        refine ⟨0, Submodule.zero_mem _, by simpa using hF', by simp, by simp, ?_⟩
        simpa using isSmoothOver_compl (μ := μ) (i := i) hF'.1 hF'.2.1
      | @insert a t' ha ih' =>
        obtain ⟨G', hG', h1, h2, h3, h4⟩ := ih' ((Finset.subset_insert a t').trans ht')
        have haU : a ∈ U := hCU (ht a (ht' (Finset.mem_insert_self a t')))
        have hQF1 : ∀ j, IsSmoothAt μ j
            (opDerivationSmooth Q (F' + opDerivationSmooth Q G')) := fun j => by
          rw [h2, hQF']
          exact hQF j
        obtain ⟨G'', hG'', e1, e2, e3, e4⟩ :=
          exists_step hμ hQ hQ2 hQt hU (hW a haU) (hH a haU) h1 hQF1 i
        refine ⟨G' + G'', Submodule.add_mem _ hG' hG'', ?_, ?_, fun j hj => ?_, ?_⟩ <;>
          rw [map_add (opDerivationSmooth Q) G' G'', ← add_assoc]
        · exact e1
        · exact e2.trans h2
        · exact e3 j (h3 j hj)
        · have hO : IsOpen (Cᶜ ∪ ⋃ x ∈ t', W x) :=
            hC.isClosed.isOpen_compl.union (isOpen_biUnion fun x hx =>
              hW x (hCU (ht x (ht' (Finset.mem_insert_of_mem hx)))))
          rw [show (Cᶜ ∪ ⋃ x ∈ insert a t', W x) = (Cᶜ ∪ ⋃ x ∈ t', W x) ∪ W a from by
            rw [Finset.set_biUnion_insert, union_comm (W a), union_assoc]]
          exact e4 _ hO h4
    obtain ⟨G', hG', h1, h2, h3, h4⟩ := key t subset_rfl
    refine ⟨G + G', Submodule.add_mem _ hG hG', ?_, ?_, fun j hj => ?_⟩ <;>
      rw [map_add (opDerivationSmooth Q) G G', ← add_assoc, ← hF'def]
    · exact h1
    · exact h2.trans hQF'
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · refine IsSmoothOver.isSmoothAt ?_ h1.1 h1.2.1
        have e : (Cᶜ ∪ ⋃ x ∈ t, W x) = univ := eq_univ_of_forall fun x =>
          (em (x ∈ C)).elim (fun hx => .inr (hcov hx)) .inl
        rwa [e] at h4
      · exact h3 j (hs j hj)

/-- **The symmetric form**: a symmetric functional whose derivation has a smooth first
derivative differs by a derivation from one with a smooth first derivative. -/
theorem exists_sub_opDerivationSmooth_isFirstDerivative (hμ : IsSmoothPositiveDensity n μ)
    (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hQt : ∃ Q', IsTransposePair μ Q Q') (hU : IsOpen U)
    (hpar : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ H, IsLocalParametrix μ Q U W H)
    (hF : F ∈ observableTerms E (1 + k) U q)
    (hQF : opDerivationSmooth Q F ∈ observableTerms E (1 + k) U (q + 1))
    (hQFs : ∃ δ, IsFirstDerivative μ (opDerivationSmooth Q F) δ) :
    ∃ P ∈ observableTerms E (1 + k) U (q - 1),
      F - opDerivationSmooth Q P ∈ observableTerms E (1 + k) U q ∧
      ∃ δ, IsFirstDerivative μ (F - opDerivationSmooth Q P) δ := by
  classical
  have hslot : ∀ {q : ℤ} {G : Functional E (1 + k)}, G ∈ observableTerms E (1 + k) U q →
      G ∈ slotTerms E (fun _ : Fin (1 + k) => U) q := fun {q G} hG => by
    obtain ⟨hd, hU', -, hdeg⟩ := hG
    have hc := hU'.isCompact_distSupport
    obtain ⟨C, hCU, -, hGC⟩ := hU'
    exact ⟨hd, hc, hGC.trans (pi_mono fun _ _ => hCU), hdeg⟩
  obtain ⟨δ, hδ⟩ := hQFs
  have hall : ∀ j, IsSmoothAt μ j (opDerivationSmooth Q F) := fun j => by
    have h0 := hδ.isSmoothAt hμ hQF.1 hQF.2.1.isCompact_distSupport
    refine IsSmoothAt.reindex (Equiv.swap j (Fin.castAdd k 0))
      (F := opDerivationSmooth Q F) (fun s hs => ?_) (by rwa [Equiv.swap_apply_left])
    exact (hQF.2.2.1.apply_reindex hQF.1 hQF.2.1.isCompact_distSupport _ hs).symm
  obtain ⟨G, hG, hs⟩ := exists_add_opDerivationSmooth_isSmoothAt hμ hQ hQ2 hQt hU hpar
    (hslot hF) hall
  -- averaging over the permutations
  let avg : Functional E (1 + k) → Functional E (1 + k) := fun G => onSmooth fun s =>
    ((1 + k).factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin (1 + k)), G (reindex π s)
  have hne : ((1 + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hterm : ∀ {q : ℤ} {G : Functional E (1 + k)},
      G ∈ slotTerms E (fun _ : Fin (1 + k) => U) q → avg G ∈ observableTerms E (1 + k) U q := by
    intro q G hG
    have hπ : ∀ π : Equiv.Perm (Fin (1 + k)),
        (onSmooth fun s => G (reindex π s)) ∈ slotTerms E (fun _ : Fin (1 + k) => U) q :=
      fun π => by
      obtain ⟨h1, h2⟩ := hG.1.reindex_spec hG.2.1 π (H := onSmooth fun s => G (reindex π s))
        (fun s hs => onSmooth_apply _ hs) fun s hs => onSmooth_of_not _ hs
      refine ⟨h1, (hG.2.1.image (continuous_pi fun i => continuous_apply (π i))).of_isClosed_subset
        (isClosed_distSupport _) h2, fun x hx j _ => ?_, fun t ht h0 => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := h2 hx
        exact hG.2.2.1 hy (π j) trivial
      · rw [onSmooth_apply _ ht.1]
        refine hG.2.2.2.apply_eq_zero hG.1 hG.2.1 (ht.1.reindex π) fun x α hα => ?_
        show koszulSign π α * t (x ∘ π) (α ∘ π) = 0
        rw [h0 _ _ (by rw [wordDegree_comp_perm]; exact hα), mul_zero]
    have e : avg G = ((1 + k).factorial : ℝ)⁻¹ •
        ∑ π : Equiv.Perm (Fin (1 + k)), onSmooth fun s => G (reindex π s) := funext fun s => by
      by_cases hs : IsSmoothKernel s
      · simp [avg, onSmooth_apply _ hs, Finset.sum_apply]
      · simp [avg, onSmooth_of_not _ hs, Finset.sum_apply]
    obtain ⟨h1, h2, h3, h4⟩ := e.symm ▸
      Submodule.smul_mem _ ((1 + k).factorial : ℝ)⁻¹ (Submodule.sum_mem _ fun π _ => hπ π)
    refine ⟨h1, ⟨⋃ l, (fun y : Fin (1 + k) → M => y l) '' distSupport (avg G), iUnion_subset
      fun l => by rintro _ ⟨y, hy, rfl⟩; exact h3 hy l trivial,
      isCompact_iUnion fun l => h2.image (continuous_apply l),
      fun y hy l _ => mem_iUnion.2 ⟨l, y, hy, rfl⟩⟩, fun ρ s hs => ?_, h4⟩
    simp only [avg, onSmooth_apply _ hs.1, onSmooth_apply _ (hs.1.reindex ρ), reindex_reindex]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulRight ρ) fun π => G (reindex π s))
  let P : Functional E (1 + k) := (-1 : ℝ) • avg G
  have hP : P ∈ observableTerms E (1 + k) U (q - 1) := Submodule.smul_mem _ _ (hterm hG)
  have hF' : F + opDerivationSmooth Q G ∈ slotTerms E (fun _ : Fin (1 + k) => U) q := by
    refine Submodule.add_mem _ (hslot hF) ?_
    rw [opDerivationSmooth_eq_sum_slot]
    exact Submodule.sum_mem _ fun j _ => slotDerivation_mem' hQ.isProperFieldMap
      hQ.isHomogeneousFieldMap hU (hQ.keepsCompactsIn U) j hG (by omega)
  have e : F - opDerivationSmooth Q P = avg (F + opDerivationSmooth Q G) := funext fun s => by
    by_cases hw : IsSmoothKernel s
    · simp only [P, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, avg,
        onSmooth_apply _ hw, Pi.add_apply, Finset.sum_add_distrib, mul_add,
        hF.2.2.1.apply_reindex hF.1 hF.2.1.isCompact_distSupport _ hw, Finset.sum_const,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [neg_one_mul, sub_neg_eq_add, opDerivationSmooth_apply _ _ hw]
      simp only [opDerivation, onSmooth_apply _
        (hQ.isSmoothKernel_applyAt 1 _ hw.parity)]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg (F s + ·) (congrArg _ (Finset.sum_congr rfl fun π _ => ?_))
      rw [opDerivationSmooth_apply _ _ (hw.reindex π),
        ← (hQ.isOddFieldMap odd_one).opDerivation_reindex G π hw]
      rfl
    · have h1 := ((hterm hF').1).apply_of_not_isAdmissible s fun ha => hw ha.1
      rw [h1, Pi.sub_apply, hF.1.apply_of_not_isAdmissible s fun ha => hw ha.1,
        show opDerivationSmooth Q P s = 0 from if_neg hw, sub_zero]
  have hmem := hterm hF'
  refine ⟨P, hP, e ▸ hmem, ?_⟩
  rw [e]
  refine IsSmoothAt.exists_isFirstDerivative hμ ?_ hmem.1 hmem.2.1.isCompact_distSupport
  -- the average is smooth in the first place
  let parts : Finset (Equiv.Perm (Fin (1 + k))) → Functional E (1 + k) := fun S =>
    onSmooth fun s => ∑ π ∈ S, (F + opDerivationSmooth Q G) (reindex π s)
  have hparts : ∀ S, IsSmoothAt μ (Fin.castAdd k 0) (parts S) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact isSmoothAt_zero.congr fun s hs => by simp [parts, onSmooth_apply _ hs]
    | @insert π S hπ ih =>
      refine ((IsSmoothAt.reindex π
        (H := fun s => (F + opDerivationSmooth Q G) (reindex π s)) (fun s _ => rfl)
          (hs (π (Fin.castAdd k 0)))).add hμ ih).congr fun s hs => ?_
      simp [parts, onSmooth_apply _ hs, Finset.sum_insert hπ]
  exact ((hparts Finset.univ).const_smul ((1 + k).factorial : ℝ)⁻¹).congr fun s hs => by
    simp [avg, parts, onSmooth_apply _ hs]

end BVTheory
