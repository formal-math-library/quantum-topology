/-
Surgery realised near a surface is realised near every surface with an atlas of the same shape,
on manifolds with boundary as well.
-/
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Manifold.RightInverseCorners

/-!
# Transport of surgery between atlases of one shape

Two atlases of star charts with the same incidences and twists, in one manifold or in two, with
or without boundary, are compared by a map `J` between the neighbourhoods which they cover, and
conjugation by `J` carries a surgery map supported in the first neighbourhood to one supported
in the second.  With the squeeze of an atlas into a neighbourhood of the surface this shows that
a tame clasper has surgery maps supported arbitrarily close to its surface.

## Main results

* `Clasper.IsAtlas.exists_comparison_of_corners`: the comparison map.
* `Clasper.IsAtlas.exists_isTubeRegluing_conj`: the transport of a surgery map.
* `Clasper.GraphClasper.IsSurgeryMap.exists_isSurgeryMap_subset`: a tame clasper is tame inside
  every neighbourhood of its surface.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {γ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
      [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o' : Manifold.Orientation I' M'} {γ' : Set M'}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {leaf' : Fin nl → Set M'} {diskLeaf' : Fin nd → Set M'}
  {node' : Fin nn → Set M'} {edge' : Fin ne → Set M'}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M'}

omit [CompleteSpace E'] in
/-- Two atlases of one shape, of surfaces in manifolds with or without boundary, are compared by
a map which is injective, smooth and orientation preserving on the neighbourhood covered by the
first, and carries each chart of the first to that of the second. -/
theorem IsAtlas.exists_comparison_of_corners [Nonempty M']
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o' γ' leaf' diskLeaf' node' edge' ends twist χ') :
    ∃ J : M → M', (∀ c, ∀ p ∈ chartDomain c, J (χ c p) = χ' c p) ∧
      InjOn J (⋃ c, χ c '' chartDomain c) ∧
      (∀ y ∈ ⋃ c, χ c '' chartDomain c, ContMDiffAt I I' ∞ J y) ∧
      ∀ y ∈ ⋃ c, χ c '' chartDomain c, o.PreservesAt o' J y := by
  classical
  have key : ∀ c d p q, p ∈ chartDomain c → q ∈ chartDomain d →
      (χ c p = χ d q ↔ χ' c p = χ' d q) := fun c d p q hp hq =>
    (h.2.2.2.2.2.2.1 c d p q hp hq).trans (h'.2.2.2.2.2.2.1 c d p q hp hq).symm
  let J : M → M' := fun y =>
    if hy : ∃ c p, p ∈ chartDomain c ∧ χ c p = y then χ' hy.choose hy.choose_spec.choose
    else Classical.arbitrary M'
  have hJ : ∀ c, ∀ p ∈ chartDomain c, J (χ c p) = χ' c p := by
    intro c p hp
    have hy : ∃ d q, q ∈ chartDomain d ∧ χ d q = χ c p := ⟨c, p, hp, rfl⟩
    have e : J (χ c p) = χ' hy.choose hy.choose_spec.choose := dif_pos hy
    rw [e]
    exact (key _ _ _ _ hy.choose_spec.choose_spec.1 hp).1 hy.choose_spec.choose_spec.2
  have hev : ∀ c, ∀ p ∈ chartDomain c, ∀ᶠ z in 𝓝 p, J (χ c z) = χ' c z := fun c p hp => by
    filter_upwards [(isOpen_chartDomain c).mem_nhds hp] with z hz using hJ c z hz
  have hχ : ∀ c, ∀ p ∈ chartDomain c, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) p :=
    fun c p hp => (h.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)
  have hsm : ∀ y ∈ ⋃ c, χ c '' chartDomain c, ContMDiffAt I I' ∞ J y := by
    intro y hy
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact Manifold.contMDiffAt_of_comp_eventuallyEq_of_corners (by simp) (hχ c p hp)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.1 c p hp).2)
      ((h'.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)) (hev c p hp)
  refine ⟨J, hJ, ?_, hsm, fun y hy => ?_⟩
  · intro y hy z hz e
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨d, q, hq, rfl⟩ := mem_iUnion.1 hz
    rw [hJ c p hp, hJ d q hq] at e
    exact (key c d p q hp hq).2 e
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o' (J ∘ χ c) p :=
      (h'.2.1 c p hp).2.congr_of_eventuallyEq ((hev c p hp).mono fun z hz => hz.symm)
    exact Manifold.Orientation.PreservesAt.of_comp_right (h.2.1 c p hp).2 h1
      ((hsm _ (mem_iUnion.2 ⟨c, p, hp, rfl⟩)).mdifferentiableAt (by simp))
      ((hχ c p hp).mdifferentiableAt (by simp))

/-- **Transport of a surgery map between atlases of one shape.**  If `f` and `ν` reglue the
solid tori of an atlas inside `M` and `f` is the identity outside a compact subset of the
neighbourhood covered by that atlas, then conjugation by the comparison map gives a map and
solid tori that reglue the solid tori of a second atlas of the same shape, supported in a compact
subset of its neighbourhood. -/
theorem IsAtlas.exists_isTubeRegluing_conj [T2Space M] [T2Space M'] [Nonempty M']
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o' γ' leaf' diskLeaf' node' edge' ends twist χ')
    {κ ν : Fin ne × Bool → ℝ × ℂ → M} {f : M → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hex : IsTubeRegluing o κ o f ν) {K : Set M} (hK : IsCompact K)
    (hKN : K ⊆ ⋃ c, χ c '' chartDomain c) (hfK : ∀ p, p ∉ K → f p = p)
    {κ' : Fin ne × Bool → ℝ × ℂ → M'}
    (hκ' : ∀ x t w, ‖w‖ ≤ 1 →
      κ' (ends x) (t, w) = χ' (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    ∃ (f' : M' → M') (ν' : Fin ne × Bool → ℝ × ℂ → M'),
      (∃ K', IsCompact K' ∧ K' ⊆ ⋃ c, χ' c '' chartDomain c ∧ ∀ p, p ∉ K' → f' p = p) ∧
        IsTubeRegluing o' κ' o' f' ν' := by
  classical
  obtain ⟨J, hJ, hJinj, hJsm, hJor⟩ := h.exists_comparison_of_corners h'
  set N : Set M := ⋃ c, χ c '' chartDomain c with hN
  set N' : Set M' := ⋃ c, χ' c '' chartDomain c with hN'
  have hJN : ∀ y ∈ N, J y ∈ N' := fun y hy => by
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    rw [hJ c p hp]
    exact mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩
  let G : GraphClasper o γ :=
    { numLeaves := nl, numDiskLeaves := nd, numNodes := nn, numEdges := ne, leaf := leaf,
      diskLeaf := diskLeaf, node := node, edge := edge,
      exists_atlas' := ⟨ends, twist, χ, h⟩ }
  have hG : G.IsSurgeryTube N κ := ⟨ends, twist, χ, h, rfl, hκ⟩
  set C := GraphClasper.tubeCores κ with hC
  have hCN : C ⊆ N := hG.tubeCores_subset
  have hκN : ∀ z t (w : ℂ), ‖w‖ < 1 → κ z (t, w) ∈ N := fun z t w hw => by
    obtain ⟨x, rfl⟩ := ends.surjective z
    rw [hκ x t w hw.le]
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.le.trans (by norm_num)))⟩
  have hJκ : ∀ z t (w : ℂ), ‖w‖ ≤ 1 → J (κ z (t, w)) = κ' z (t, w) := fun z t w hw => by
    obtain ⟨x, rfl⟩ := ends.surjective z
    rw [hκ x t w hw, hκ' x t w hw]
    exact hJ _ _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans (by norm_num)))
  obtain ⟨hsm, hfinj, hfor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := id hex
  have hνN : ∀ z, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν z q ∈ N := fun z q hq =>
    IsTubeExchange.nu_mem (o := o) hex (fun p hp => hfK p fun hm => hp (hKN hm))
      (fun z t w hw => hκN z t w hw)
      (fun z t w hw hw0 => hG.apply_notMem_tubeCores z t hw0 hw.le) z (mem_ball_zero_iff.1 hq.2)
  have hfN : ∀ p ∈ N, p ∉ C → f p ∈ N := by
    intro p hp hpC
    by_contra hn
    have h1 : f (f p) = f p := hfK _ fun hm => hn (hKN hm)
    have h2 : f p ∉ C := fun hm => hn (hCN hm)
    exact hn ((hfinj h2 hpC h1).symm ▸ hp)
  let f' : M' → M' := fun y =>
    if hy : ∃ q ∈ N, J q = y then J (f hy.choose) else y
  have hf'J : ∀ q ∈ N, f' (J q) = J (f q) := fun q hq => by
    have hy : ∃ q' ∈ N, J q' = J q := ⟨q, hq, rfl⟩
    have e : f' (J q) = J (f hy.choose) := dif_pos hy
    rw [e, hJinj hy.choose_spec.1 hq hy.choose_spec.2]
  have hsurj : ∀ y ∈ N', ∃ q ∈ N, J q = y := fun y hy => by
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact ⟨χ c p, mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩, hJ c p hp⟩
  have hf'out : ∀ y, y ∉ N' → f' y = y := fun y hy =>
    dif_neg fun ⟨q, hq, e⟩ => hy (e ▸ hJN q hq)
  have hcores : GraphClasper.tubeCores κ' = J '' C := by
    ext y
    simp only [hC, GraphClasper.tubeCores, mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨z, t, rfl⟩
      exact ⟨κ z (t, 0), ⟨z, t, rfl⟩, hJκ z t 0 (by simp)⟩
    · rintro ⟨_, ⟨z, t, rfl⟩, rfl⟩
      exact ⟨z, t, (hJκ z t 0 (by simp)).symm⟩
  have hmemC : ∀ q ∈ N, (J q ∈ J '' C ↔ q ∈ C) := fun q hq =>
    ⟨fun ⟨r, hr, e⟩ => hJinj (hCN hr) hq e ▸ hr, mem_image_of_mem J⟩
  have hJc : ContinuousOn J N := fun y hy => (hJsm y hy).continuousAt.continuousWithinAt
  have hK' : IsCompact (J '' K) := hK.image_of_continuousOn (hJc.mono hKN)
  have hid : ∀ y, y ∉ J '' K → f' y = y := fun y hy => by
    by_cases hy' : y ∈ N'
    · obtain ⟨q, hq, rfl⟩ := hsurj y hy'
      rw [hf'J q hq, hfK q fun hm => hy (mem_image_of_mem J hm)]
    · exact hf'out y hy'
  have hKN' : J '' K ⊆ N' := fun y ⟨q, hq, e⟩ => e ▸ hJN q (hKN hq)
  have hnear : ∀ y, y ∉ N' → f' =ᶠ[𝓝 y] id := fun y hy => by
    filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun hm => hy (hKN' hm)] with z hz
    exact hid z hz
  have hCcl : IsClosed C := hG.isCompact_tubeCores.isClosed
  -- the conjugated map in the charts of the second atlas
  have hloc : ∀ c, ∀ p ∈ chartDomain c, χ' c p ∉ J '' C →
      (∀ᶠ z in 𝓝 p, f' (χ' c z) = J (f (χ c z))) ∧
        ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I' ∞ (fun z => J (f (χ c z))) p ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o' (fun z => J (f (χ c z))) p := by
    intro c p hp hpC
    have hq : χ c p ∈ N := mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩
    have hqC : χ c p ∉ C := fun hm => hpC (hJ c p hp ▸ mem_image_of_mem J hm)
    have hfq := hfN _ hq hqC
    have hfsm : ContMDiffAt I I ∞ f (χ c p) :=
      hsm.contMDiffAt (hCcl.isOpen_compl.mem_nhds hqC)
    have hχsm := (h.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)
    refine ⟨?_, (hJsm _ hfq).comp p (hfsm.comp p hχsm), ?_⟩
    · filter_upwards [(isOpen_chartDomain c).mem_nhds hp] with z hz
      rw [← hJ c z hz]
      exact hf'J _ (mem_iUnion.2 ⟨c, mem_image_of_mem _ hz⟩)
    · exact Manifold.Orientation.PreservesAt.comp (hJor _ hfq)
        (Manifold.Orientation.PreservesAt.comp (hfor _ hqC) (h.2.1 c p hp).2
          (hfsm.mdifferentiableAt (by simp)) (hχsm.mdifferentiableAt (by simp)))
        ((hJsm _ hfq).mdifferentiableAt (by simp))
        ((hfsm.comp p hχsm).mdifferentiableAt (by simp))
  have hf'At : ∀ y ∈ (J '' C)ᶜ, ContMDiffAt I' I' ∞ f' y := by
    intro y hy
    by_cases hy' : y ∈ N'
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy'
      obtain ⟨he, hs, -⟩ := hloc c p hp hy
      exact Manifold.contMDiffAt_of_comp_eventuallyEq_of_corners (by simp)
        ((h'.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp))
        (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h'.2.1 c p hp).2) hs he
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnear y hy')
  refine ⟨f', fun z q => J (ν z q), ⟨J '' K, hK', hKN', hid⟩, ?_⟩
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  refine ⟨?_, ?_, ?_, fun z => ?_, fun z q hq => ?_, fun z z' q hq q' hq' => ?_, fun z s => ?_,
    ?_, fun z t φ r hr => ?_⟩
  · rw [hcores]
    exact fun y hy => (hf'At y hy).contMDiffWithinAt
  · rw [hcores]
    intro y hy z hz e
    by_cases hy' : y ∈ N'
    · obtain ⟨q, hq, rfl⟩ := hsurj y hy'
      have hqC : q ∉ C := fun hm => hy ((hmemC q hq).2 hm)
      have hfq := hfN q hq hqC
      by_cases hz' : z ∈ N'
      · obtain ⟨r, hr, rfl⟩ := hsurj z hz'
        have hrC : r ∉ C := fun hm => hz ((hmemC r hr).2 hm)
        rw [hf'J q hq, hf'J r hr] at e
        rw [hfinj hqC hrC (hJinj hfq (hfN r hr hrC) e)]
      · rw [hf'J q hq, hf'out z hz'] at e
        exact absurd (e ▸ hJN _ hfq) hz'
    · by_cases hz' : z ∈ N'
      · obtain ⟨r, hr, rfl⟩ := hsurj z hz'
        rw [hf'J r hr, hf'out y hy'] at e
        exact absurd (e ▸ hJN _ (hfN r hr fun hm => hz ((hmemC r hr).2 hm))) hy'
      · rwa [hf'out y hy', hf'out z hz'] at e
  · rw [hcores]
    intro y hy
    by_cases hy' : y ∈ N'
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy'
      obtain ⟨he, -, ho⟩ := hloc c p hp hy
      exact Manifold.Orientation.PreservesAt.of_comp_right (h'.2.1 c p hp).2
        (ho.congr_of_eventuallyEq (he.mono fun z hz => hz.symm))
        ((hf'At _ hy).mdifferentiableAt (by simp))
        (((h'.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)).mdifferentiableAt (by simp))
    · exact (Manifold.Orientation.preservesAt_id o' y).congr_of_eventuallyEq (hnear y hy').symm
  · exact fun q hq =>
      ((hJsm _ (hνN z q hq)).comp q ((hνs z).contMDiffAt (hball.mem_nhds hq))).contMDiffWithinAt
  · exact Manifold.Orientation.PreservesAt.comp (hJor _ (hνN z q hq)) (hνo z q hq)
      ((hJsm _ (hνN z q hq)).mdifferentiableAt (by simp))
      (((hνs z).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp))
  · exact ⟨fun e => (hνinj z z' q hq q' hq').1 (hJinj (hνN z q hq) (hνN z' q' hq') e),
      fun e => congrArg J ((hνinj z z' q hq q' hq').2 e)⟩
  · rw [hcores]
    rintro ⟨y, hy, e⟩
    have hν := hνN z (s, 0) ⟨mem_univ _, by simp⟩
    by_cases hy' : y ∈ N'
    · obtain ⟨q, hq, rfl⟩ := hsurj y hy'
      have hqC : q ∉ C := fun hm => hy ((hmemC q hq).2 hm)
      rw [hf'J q hq] at e
      exact hcore z s ⟨q, hqC, hJinj (hfN q hq hqC) hν e⟩
    · rw [hf'out y hy'] at e
      exact hy' (e ▸ hJN _ hν)
  · rw [hcores]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy' : y ∈ N'
    · obtain ⟨q, hq, rfl⟩ := hsurj y hy'
      have h1 : q ∈ f '' Cᶜ ∪ ⋃ z, ν z '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
        rw [hcov]
        exact mem_univ q
      rcases h1 with ⟨r, hr, rfl⟩ | h1
      · have hrN : r ∈ N := by
          by_contra hn
          rw [hfK r fun hm => hn (hKN hm)] at hq
          exact hn hq
        exact Or.inl ⟨J r, fun hm => hr ((hmemC r hrN).1 hm), hf'J r hrN⟩
      · obtain ⟨z, p, hp, rfl⟩ := mem_iUnion.1 h1
        exact Or.inr (mem_iUnion.2 ⟨z, p, hp, rfl⟩)
    · exact Or.inl ⟨y, fun ⟨r, hr, e⟩ => hy' (e ▸ hJN r (hCN hr)), hf'out y hy'⟩
  · have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    show f' _ = J (ν z _)
    rw [← hJκ z t _ hn.le, hf'J _ (hκN z t _ hn), hglue z t φ r hr]

namespace GraphClasper

/-- **A tame graph clasper is tame inside every neighbourhood of its surface.**  If some map
realises surgery on `G` and the open set `U` contains the surface of `G`, then some map realises
surgery on `G` and is the identity outside a compact subset of `U`. -/
theorem IsSurgeryMap.exists_isSurgeryMap_subset [T2Space M] {G : GraphClasper o γ} {f : M → M}
    (hf : G.IsSurgeryMap f) {U : Set M} (hU : IsOpen U) (hGU : G.carrier ⊆ U) :
    ∃ (f' : M → M) (K : Set M), G.IsSurgeryMap f' ∧ IsCompact K ∧ K ⊆ U ∧
      ∀ p, p ∉ K → f' p = p := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨f, ∅, hf, isCompact_empty, empty_subset _, fun p => isEmptyElim p⟩
  obtain ⟨N, κ, ν, ⟨ends, twist, χ, hA, rfl, hκ⟩, ⟨K, hK, hKN, hid⟩, hsurg⟩ := hf
  obtain ⟨χ', hA', hsub⟩ := hA.exists_isAtlas_subset hU hGU
  let κ' : Fin G.numEdges × Bool → ℝ × ℂ → M := fun z p =>
    χ' (endConstituent (ends.symm z)) (slotRot (endSlot (ends.symm z)) (stdTube p))
  have hκ' : ∀ x t w, ‖w‖ ≤ 1 →
      κ' (ends x) (t, w) = χ' (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) :=
    fun x t w _ => by simp [κ']
  obtain ⟨f', ν', ⟨K', hK', hKN', hid'⟩, hex⟩ :=
    hA.exists_isTubeRegluing_conj hA' hκ hsurg.2 hK hKN hid hκ'
  have hT : G.IsSurgeryTube (⋃ c, χ' c '' chartDomain c) κ' := ⟨ends, twist, χ', hA', rfl, hκ'⟩
  exact ⟨f', K', ⟨_, κ', ν', hT, ⟨K', hK', hKN', hid'⟩, hT.isFramedTubes, hex⟩, hK',
    hKN'.trans (iUnion_subset fun c => (hsub c).trans inter_subset_left), hid'⟩

end GraphClasper

end Clasper
