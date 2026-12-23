/-
The space of smooth sections of an external power of a bundle over an open set.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Family
import Canon.Lemmas.FieldTheory.BV.TestSection.Basic
import Canon.Lemmas.Manifold.SmoothFormTopology.SmoothDual

/-!
# Smooth sections over an open set

The smooth sections of `E^{⊠ k}` over an open subset `V` of `M^k` carry the usual topology, uniform
convergence of all derivatives on the compact subsets of `V`.  The restriction of test sections to
`V` and the multiplication with a function with compact support in `V` are continuous.

## Main definitions

* `BVTheory.OpenSection`: the space of smooth sections over `V`.
* `BVTheory.OpenSection.restrict`, `BVTheory.OpenSection.cutoff`: restriction and multiplication.

## Main results

* `BVTheory.OpenSection.tendsto_iff`: convergence.
* `BVTheory.OpenSection.continuous_restrict`, `BVTheory.OpenSection.continuous_cutoff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {ι : Type*} {l : Filter ι}
  {f : ι → X → ℝ} {f₀ : X → ℝ}

/-- Functions converge in the smooth topology if their derivatives converge uniformly on the compact
subsets of the charts. -/
theorem tendsto_functionForm (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i))
    (hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀)
    (h : ∀ (x₀ : X) (j : ℕ) (L : Set E), IsCompact L → L ⊆ (extChartAt I x₀).target →
      ∀ δ > 0, ∀ᶠ i in l, ∀ y ∈ L, ‖iteratedFDerivWithin ℝ j
        ((fun z => f i ((extChartAt I x₀).symm z)) - fun z => f₀ ((extChartAt I x₀).symm z))
          (extChartAt I x₀).target y‖ < δ) :
    Tendsto (fun i => functionForm I (f i)) l
      (@nhds _ (smoothFormTopology I X ℝ 0) (functionForm I f₀)) := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  intro x₀ j
  refine UniformOnFun.tendsto_iff_tendstoUniformlyOn.2 fun L ⟨hL, hLs⟩ =>
    Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
  set T := (extChartAt I x₀).target
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target x₀
  let κ := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)
  have hg {g : X → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (fun z => g ((extChartAt I x₀).symm z)) T :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hj : ((j : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  filter_upwards [h x₀ j L hL hLs δ hδ] with i hi y hy
  rw [dist_comm, dist_eq_norm]
  refine lt_of_eq_of_lt ?_ (hi y hy)
  rw [← κ.norm_iteratedFDerivWithin_comp_left _ hT (hLs hy) j]
  refine congrArg norm (Eq.symm ?_)
  refine Eq.trans ?_ (iteratedFDerivWithin_sub_apply
    ((κ.contDiff.comp_contDiffOn (hg (hf i)) y (hLs hy)).of_le hj)
    ((κ.contDiff.comp_contDiffOn (hg hf₀) y (hLs hy)).of_le hj) hT (hLs hy))
  exact iteratedFDerivWithin_congr (fun z _ => map_sub κ _ _) (hLs hy) j

end Manifold

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {V : Set (Fin k → M)}

/-- The coordinates of the points of `V` in the chart at `x₀`. -/
def chartPart (x₀ : Fin k → M) (V : Set (Fin k → M)) : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  (extChartAt (powModel n k) x₀).target ∩ (extChartAt (powModel n k) x₀).symm ⁻¹' V

/-- They are an open set. -/
theorem isOpen_chartPart (x₀ : Fin k → M) (hV : IsOpen V) :
    IsOpen (chartPart (n := n) x₀ V) := by
  have := boundaryless_powModel n k
  exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hV

variable (E k V) in
/-- The smooth sections of `E^{⊠ k}` over `V`, as arrays that are zero outside `V`. -/
def openSections : Submodule ℝ (Kernel E k) where
  carrier := {s | ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ s V ∧
    (∀ x ∉ V, s x = 0) ∧ E.projectKernel s = s}
  add_mem' hs ht := ⟨hs.1.add ht.1, fun x hx => by simp [hs.2.1 x hx, ht.2.1 x hx],
    by rw [projectKernel_add, hs.2.2, ht.2.2]⟩
  zero_mem' := ⟨contMDiffOn_const, fun _ _ => rfl,
    by simpa using projectKernel_const_smul 0 (0 : Kernel E k)⟩
  smul_mem' c _ hs := ⟨contMDiffOn_pi_space.2 fun α =>
      contMDiffOn_const.mul (contMDiffOn_pi_space.1 hs.1 α), fun x hx => by simp [hs.2.1 x hx],
    by rw [projectKernel_const_smul, hs.2.2]⟩

variable (E k V) in
/-- The space of **smooth sections** of `E^{⊠ k}` over the open set `V`. -/
def OpenSection : Type u :=
  openSections E k V

namespace OpenSection

instance : AddCommGroup (OpenSection E k V) := inferInstanceAs (AddCommGroup (openSections E k V))

instance : Module ℝ (OpenSection E k V) := inferInstanceAs (Module ℝ (openSections E k V))

/-- The array of a section. -/
def toKernel : OpenSection E k V →ₗ[ℝ] Kernel E k := (openSections E k V).subtype

/-- A section is determined by its array. -/
theorem toKernel_injective : Function.Injective (toKernel (E := E) (k := k) (V := V)) :=
  Subtype.val_injective

/-- The array of a section is smooth on `V`. -/
theorem contMDiffOn (s : OpenSection E k V) :
    ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ (toKernel s) V :=
  (s : openSections E k V).2.1

/-- The array of a section is zero outside `V`. -/
theorem toKernel_eq_zero (s : OpenSection E k V) {x : Fin k → M} (hx : x ∉ V) :
    toKernel s x = 0 :=
  (s : openSections E k V).2.2.1 x hx

/-- The array of a section takes its values in `E^{⊠ k}`. -/
theorem projectKernel_toKernel (s : OpenSection E k V) :
    E.projectKernel (toKernel s) = toKernel s :=
  (s : openSections E k V).2.2.2

/-- The usual topology on smooth sections: uniform convergence of all derivatives of the components
on the compact subsets of `V` in charts. -/
instance : TopologicalSpace (OpenSection E k V) :=
  ⨅ (α : Fin k → Fin E.size) (x₀ : Fin k → M) (j : ℕ), .induced
    (fun s => UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ chartPart x₀ V} (iteratedFDerivWithin ℝ j
      (fun y => toKernel s ((extChartAt (powModel n k) x₀).symm y) α) (chartPart x₀ V)))
    inferInstance

variable [IsManifold (𝓡 n) ∞ M]

/-- A component of a section is smooth in the coordinates of a chart. -/
theorem contDiffOn_chart (s : OpenSection E k V) (α : Fin k → Fin E.size) (x₀ : Fin k → M) :
    ContDiffOn ℝ ∞ (fun y => toKernel s ((extChartAt (powModel n k) x₀).symm y) α)
      (chartPart x₀ V) :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_pi_space.1 s.contMDiffOn α).comp
    ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun _ hy => hy.2)

/-- **Convergence of sections** is uniform convergence of all derivatives of the components on the
compact subsets of `V` in charts. -/
theorem tendsto_iff (hV : IsOpen V) {ι : Type*} {l : Filter ι} {f : ι → OpenSection E k V}
    {f₀ : OpenSection E k V} : Tendsto f l (𝓝 f₀) ↔
      ∀ (α : Fin k → Fin E.size) (x₀ : Fin k → M) (j : ℕ) (K : Set _), IsCompact K →
        K ⊆ chartPart x₀ V → ∀ δ > 0, ∀ᶠ i in l, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ j
          ((fun z => toKernel (f i) ((extChartAt (powModel n k) x₀).symm z) α) -
            fun z => toKernel f₀ ((extChartAt (powModel n k) x₀).symm z) α)
              (chartPart x₀ V) y‖ < δ := by
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]
  refine forall_congr' fun α => forall_congr' fun x₀ => forall_congr' fun j => ?_
  rw [Function.comp_def, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  have hj : ((j : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have key (i : ι) {y : Fin k → EuclideanSpace ℝ (Fin n)} (hy : y ∈ chartPart x₀ V) :=
    congrArg norm (iteratedFDerivWithin_sub_apply (((f i).contDiffOn_chart α x₀ y hy).of_le hj)
      ((f₀.contDiffOn_chart α x₀ y hy).of_le hj) (isOpen_chartPart x₀ hV).uniqueDiffOn hy)
  refine ⟨fun h K hK hKV δ hδ => ?_, fun h K hK => Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h K ⟨hK, hKV⟩) δ hδ] with i hi y hy
    rw [key i (hKV hy), ← dist_eq_norm, dist_comm]
    exact hi y hy
  · filter_upwards [h K hK.1 hK.2 δ hδ] with i hi y hy
    rw [dist_comm, dist_eq_norm]
    exact (key i (hK.2 hy)).symm.trans_lt (hi y hy)

variable (V) in
/-- The restriction of a test section to `V`. -/
def restrict : TestSection E k →ₗ[ℝ] OpenSection E k V where
  toFun s := (⟨V.indicator (TestSection.toKernel s),
    s.isTestKernel.1.contMDiffOn.congr fun x hx => indicator_of_mem hx _,
    fun x hx => indicator_of_notMem hx _, by
      refine Eq.trans ?_ (congrArg V.indicator s.projectKernel_toKernel)
      funext x α
      by_cases hx : x ∈ V <;> simp [FieldBundle.projectKernel, hx]⟩ : openSections E k V)
  map_add' s t := toKernel_injective (indicator_add V _ _)
  map_smul' c s := toKernel_injective (indicator_const_smul V c _)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The restriction is the test section on `V`. -/
theorem toKernel_restrict (s : TestSection E k) {x : Fin k → M} (hx : x ∈ V) :
    toKernel (restrict V s) x = TestSection.toKernel s x :=
  indicator_of_mem hx _

omit [IsManifold (𝓡 n) ∞ M] in
/-- Near each subset of `V` the restriction is the test section. -/
theorem eventuallyEq_restrict (hV : IsOpen V) {L : Set (Fin k → M)} (hL : L ⊆ V)
    (s : TestSection E k) : TestSection.toKernel s =ᶠ[𝓝ˢ L] toKernel (restrict V s) := by
  filter_upwards [hV.mem_nhdsSet.2 hL] with y hy using (toKernel_restrict s hy).symm

/-- The restriction of test sections is continuous for uniform convergence of all derivatives. -/
theorem continuous_restrict (hV : IsOpen V) :
    Continuous[TestSection.smoothTopology E k, _] (restrict (E := E) V) := by
  let := TestSection.smoothTopology E k
  refine continuous_iff_continuousAt.2 fun s₀ => (tendsto_iff hV).2 fun α x₀ j K hK hKV δ hδ => ?_
  have h : Tendsto (fun s : TestSection E k =>
      functionForm (powModel n k) fun x => TestSection.toKernel s x α) (𝓝 s₀)
      (@nhds _ (smoothFormTopology (powModel n k) (Fin k → M) ℝ 0)
        (functionForm (powModel n k) fun x => TestSection.toKernel s₀ x α)) := by
    let := smoothFormTopology (powModel n k) (Fin k → M) ℝ 0
    exact (continuous_iInf_dom (i := α) continuous_induced_dom).tendsto s₀
  have hs (s : TestSection E k) := contMDiff_pi_space.1 s.isTestKernel.1 α
  have := boundaryless_powModel n k
  filter_upwards [eventually_norm_iteratedFDerivWithin_sub_lt hs (hs s₀) h x₀ j hK
    (hKV.trans inter_subset_left) hδ] with s hs y hy
  refine lt_of_eq_of_lt (congrArg norm ?_) (hs y hy)
  rw [iteratedFDerivWithin_of_isOpen j (isOpen_extChartAt_target x₀) (hKV hy).1,
    ← iteratedFDerivWithin_of_isOpen j (isOpen_chartPart x₀ hV) (hKV hy)]
  refine iteratedFDerivWithin_congr (fun z hz => ?_) (hKV hy) j
  have hz' : (extChartAt (powModel n k) x₀).symm z ∈ V := hz.2
  rw [Pi.sub_apply, Pi.sub_apply, toKernel_restrict _ hz', toKernel_restrict _ hz']

/-- The product of a section with a smooth function that has compact support in `V`, extended by
zero. -/
def cutoff (hV : IsOpen V) {χ : (Fin k → M) → ℝ}
    (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ) (hc : IsCompact (tsupport χ))
    (hs : tsupport χ ⊆ V) : OpenSection E k V →ₗ[ℝ] TestSection E k where
  toFun s := (⟨χ • toKernel s, ⟨contMDiff_of_tsupport fun x hx =>
      contMDiffAt_pi_space.2 fun α => (hχ x).mul (contMDiffAt_pi_space.1 (s.contMDiffOn.contMDiffAt
        (hV.mem_nhds (hs (tsupport_smul_subset_left χ _ hx)))) α),
    HasCompactSupport.smul_right hc⟩, by
      rw [projectKernel_mul_fun, projectKernel_toKernel]⟩ : testSections E k)
  map_add' s t := TestSection.toKernel_injective (smul_add χ _ _)
  map_smul' c s := TestSection.toKernel_injective (smul_comm χ c _)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The array of the product. -/
theorem toKernel_cutoff (hV : IsOpen V) {χ : (Fin k → M) → ℝ}
    (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ) (hc : IsCompact (tsupport χ))
    (hs : tsupport χ ⊆ V) (s : OpenSection E k V) :
    TestSection.toKernel (cutoff hV hχ hc hs s) = χ • toKernel s :=
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- Near each set near which the function is one, the product is the section. -/
theorem eventuallyEq_cutoff (hV : IsOpen V) {χ : (Fin k → M) → ℝ}
    (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ) (hc : IsCompact (tsupport χ))
    (hs : tsupport χ ⊆ V) {L : Set (Fin k → M)} (h1 : ∀ x ∈ L, χ =ᶠ[𝓝 x] 1)
    (s : OpenSection E k V) :
    TestSection.toKernel (cutoff hV hχ hc hs s) =ᶠ[𝓝ˢ L] toKernel s := by
  filter_upwards [eventually_nhdsSet_iff_forall.2 h1] with y hy
  exact (congrArg (· • toKernel s y) hy).trans (one_smul _ _)

/-- The multiplication is continuous. -/
theorem continuous_cutoff (hV : IsOpen V) {χ : (Fin k → M) → ℝ}
    (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ) (hc : IsCompact (tsupport χ))
    (hs : tsupport χ ⊆ V) :
    Continuous[_, TestSection.smoothTopology E k] (cutoff (E := E) hV hχ hc hs) := by
  have := boundaryless_powModel n k
  refine continuous_iInf_rng.2 fun α => continuous_induced_rng.2 ?_
  let := smoothFormTopology (powModel n k) (Fin k → M) ℝ 0
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  have hsm (s : OpenSection E k V) :=
    contMDiff_pi_space.1 (cutoff hV hχ hc hs s).isTestKernel.1 α
  refine tendsto_functionForm hsm (hsm s₀) fun x₀ j L hL hLs δ hδ => ?_
  set c := (extChartAt (powModel n k) x₀).symm
  have hS : IsOpen (chartPart (n := n) x₀ V) := isOpen_chartPart x₀ hV
  have hL' : IsCompact (L ∩ c ⁻¹' tsupport χ) :=
    hL.of_isClosed_subset
      (((continuousOn_extChartAt_symm x₀).mono hLs).preimage_isClosed_of_isClosed hL.isClosed
        (isClosed_tsupport χ)) inter_subset_left
  have hLS : L ∩ c ⁻¹' tsupport χ ⊆ chartPart x₀ V := fun y hy => ⟨hLs hy.1, hs hy.2⟩
  obtain ⟨C, hC, hb⟩ := FloerAnalysis.PathSpace.exists_bound_iteratedFDerivWithin_clm_comp (G := ℝ)
    (G' := ℝ) hS.uniqueDiffOn hS.uniqueDiffOn (f := id) contDiffOn_id
    (Λ := fun q => χ (c q) • ContinuousLinearMap.id ℝ ℝ) (ContDiffOn.smul
      (contMDiffOn_iff_contDiffOn.1 (hχ.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left))) contDiffOn_const)
    (mapsTo_id _) hL' hLS j
  have hδ' : 0 < δ / (C + 1) := by positivity
  filter_upwards [(Finset.range (j + 1)).eventually_all.2 fun m _ =>
    (tendsto_iff hV).1 tendsto_id α x₀ m _ hL' hLS _ hδ'] with s hs' y hy
  rw [iteratedFDerivWithin_of_isOpen j (isOpen_extChartAt_target x₀) (hLs hy)]
  by_cases hyχ : c y ∈ tsupport χ
  · rw [← iteratedFDerivWithin_of_isOpen j hS (hLS ⟨hy, hyχ⟩)]
    have h := hb _ ((s.contDiffOn_chart α x₀).sub (s₀.contDiffOn_chart α x₀)) y ⟨hy, hyχ⟩ _
      fun m hm => (hs' m (Finset.mem_range.2 (by omega)) y ⟨hy, hyχ⟩).le
    refine (le_of_eq (congrArg norm ?_)).trans_lt (h.trans_lt ?_)
    · exact iteratedFDerivWithin_congr (fun z _ => (mul_sub (χ (c z)) _ _).symm) (hLS ⟨hy, hyχ⟩) j
    · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  · have h0 : ((fun z => TestSection.toKernel (cutoff hV hχ hc hs s) (c z) α) -
        fun z => TestSection.toKernel (cutoff hV hχ hc hs s₀) (c z) α) =ᶠ[𝓝 y] fun _ => 0 := by
      have hcy : ContinuousAt c y := (continuousOn_extChartAt_symm x₀).continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hLs hy))
      filter_upwards [hcy.eventually (notMem_tsupport_iff_eventuallyEq.1 hyχ)] with z hz
      refine (mul_sub (χ (c z)) _ _).symm.trans ?_
      rw [hz]
      exact zero_mul _
    rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds]
    simpa using hδ

end OpenSection

end BVTheory
