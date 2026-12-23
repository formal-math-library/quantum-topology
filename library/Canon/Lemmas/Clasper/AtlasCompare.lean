/-
Two atlases of star charts with the same incidences and twists are compared by a map of the
neighbourhoods they cover; surgery on an edge between two disk-leaves.
-/
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.TurnOver
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.ClaspSurgery
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Clasper.ExchangeCompose
import Canon.Lemmas.Clasper.SurgeryUnique
import Canon.Lemmas.Manifold.LocalRightInverse

/-!
# Comparison of atlases of star charts

The conditions on an atlas of star charts say when two points of chart domains have the same
image, in terms of the incidences and the twists alone.  So two atlases with the same incidences
and twists, of surfaces in two manifolds, are compared by a map between the neighbourhoods that
they cover, which is an orientation-preserving diffeomorphism of these neighbourhoods and
carries the solid tori of one atlas to those of the other.  A surgery that is realised near the
first surface, by a map with compact support in its neighbourhood, is therefore realised near
the second one.

For an edge between two disk-leaves this gives the independence of the surgery of all choices:
every atlas of such a clasper has the incidences and the twist of a standard model in `ℝ × ℂ`,
where the surgery is realised by the map of `Clasper.exists_hopfClasp_surgeryMap`.

## Main results

* `Clasper.IsAtlas.exists_comparison`: the comparison map of two atlases.
* `Clasper.IsAtlas.exists_isTubeExchange_of_isAtlas`: a surgery realised near a surface is
  realised near every surface with an atlas of the same incidences and twists.
* `Clasper.IsTubeExchange.turn`, `Clasper.IsTubeExchange.congr_tube`: a surgery realised inside
  the manifold does not depend on the direction of the solid tori, nor on the solid tori outside
  the unit discs.
* `Clasper.IsTubeSurgery.diffeomorphic_of_isTubeExchange`: a surgery that is realised inside the
  manifold gives the manifold back.
* `Clasper.GraphClasper.IsSurgeryTube.exists_isTubeExchange_of_numEdges_eq_one`: two disk-leaves
  joined by an edge form a tame clasper, in every oriented Hausdorff manifold and for every system
  of solid tori.
* `Clasper.GraphClasper.isSurgeryResult_iff_of_numEdges_eq_one`: the results of surgery on an
  edge between two disk-leaves are the copies of the manifold, for every system of solid tori.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

section Comparison

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace F M₀] [IsManifold 𝓘(ℝ, F) 1 M₀]
  {o₀ : Manifold.Orientation 𝓘(ℝ, F) M₀} {γ₀ : Set M₀}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf₀ : Fin nl → Set M₀} {diskLeaf₀ : Fin nd → Set M₀}
  {node₀ : Fin nn → Set M₀} {edge₀ : Fin ne → Set M₀}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ₀ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M₀} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **Comparison of two atlases with the same incidences and twists.**  Let `χ₀` be an atlas of
star charts of a decomposed surface in a manifold `M₀` without boundary and `χ` an atlas of a
decomposed surface in a manifold `M`, with the same incidences `ends` and the same twists.
Then there is a map `J : M₀ → M` with `J ∘ χ₀ c = χ c` on the domain of every chart; on the
neighbourhood of the first surface covered by the charts `χ₀ c` it is injective, smooth and
orientation preserving. -/
theorem IsAtlas.exists_comparison [Nonempty M]
    (h₀ : IsAtlas o₀ γ₀ leaf₀ diskLeaf₀ node₀ edge₀ ends twist χ₀)
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    ∃ J : M₀ → M, (∀ c, ∀ p ∈ chartDomain c, J (χ₀ c p) = χ c p) ∧
      InjOn J (⋃ c, χ₀ c '' chartDomain c) ∧
      (∀ y ∈ ⋃ c, χ₀ c '' chartDomain c, ContMDiffAt 𝓘(ℝ, F) I ∞ J y) ∧
      ∀ y ∈ ⋃ c, χ₀ c '' chartDomain c, o₀.PreservesAt o J y := by
  classical
  -- two points of chart domains have the same image under one atlas exactly when they have
  -- the same image under the other
  have key : ∀ c c' p p', p ∈ chartDomain c → p' ∈ chartDomain c' →
      (χ₀ c p = χ₀ c' p' ↔ χ c p = χ c' p') := fun c c' p p' hp hp' =>
    (h₀.2.2.2.2.2.2.1 c c' p p' hp hp').trans (h.2.2.2.2.2.2.1 c c' p p' hp hp').symm
  let J : M₀ → M := fun y =>
    if hy : ∃ c p, p ∈ chartDomain c ∧ χ₀ c p = y then χ hy.choose hy.choose_spec.choose
    else Classical.arbitrary M
  have hJ : ∀ c, ∀ p ∈ chartDomain c, J (χ₀ c p) = χ c p := by
    intro c p hp
    have hy : ∃ c' p', p' ∈ chartDomain c' ∧ χ₀ c' p' = χ₀ c p := ⟨c, p, hp, rfl⟩
    have e : J (χ₀ c p) = χ hy.choose hy.choose_spec.choose := dif_pos hy
    rw [e]
    exact (key _ _ _ _ hy.choose_spec.choose_spec.1 hp).1 hy.choose_spec.choose_spec.2
  have hinj : InjOn J (⋃ c, χ₀ c '' chartDomain c) := by
    intro y hy y' hy' e
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨c', p', hp', rfl⟩ := mem_iUnion.1 hy'
    rw [hJ c p hp, hJ c' p' hp'] at e
    exact (key c c' p p' hp hp').2 e
  -- near a point of a chart domain, `J ∘ χ₀ c` is `χ c`
  have hev : ∀ c, ∀ p ∈ chartDomain c, ∀ᶠ z in 𝓝 p, J (χ₀ c z) = χ c z := fun c p hp => by
    filter_upwards [(isOpen_chartDomain c).mem_nhds hp] with z hz using hJ c z hz
  have hχ₀ : ∀ c, ∀ p ∈ chartDomain c, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, F) ∞ (χ₀ c) p :=
    fun c p hp => (h₀.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)
  have hχ : ∀ c, ∀ p ∈ chartDomain c, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) p :=
    fun c p hp => (h.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)
  have hsm : ∀ y ∈ ⋃ c, χ₀ c '' chartDomain c, ContMDiffAt 𝓘(ℝ, F) I ∞ J y := by
    intro y hy
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hχ₀ c p hp)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h₀.2.1 c p hp).2) (hχ c p hp)
      (hev c p hp)
  refine ⟨J, hJ, hinj, hsm, fun y hy => ?_⟩
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (J ∘ χ₀ c) p :=
    (h.2.1 c p hp).2.congr_of_eventuallyEq
      ((hev c p hp).mono fun z hz => hz.symm)
  exact Manifold.Orientation.PreservesAt.of_comp_right (h₀.2.1 c p hp).2 h1
    ((hsm _ (mem_iUnion.2 ⟨c, p, hp, rfl⟩)).mdifferentiableAt (by simp))
    ((hχ₀ c p hp).mdifferentiableAt (by simp))

end Comparison

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A surgery realised inside the manifold depends only on the open solid tori: if the solid
tori `κ' x` agree with the solid tori `κ x` on `‖w‖ < 1`, a map and new solid tori which realise
the surgery along the `κ x` realise the surgery along the `κ' x`. -/
theorem IsTubeExchange.congr_tube {ι : Type*} {κ κ' ν : ι → ℝ × ℂ → M} {f : M → M}
    (h : IsTubeExchange o κ ν f) (hκ : ∀ x t w, ‖w‖ < 1 → κ' x (t, w) = κ x (t, w)) :
    IsTubeExchange o κ' ν f := by
  have hc : GraphClasper.tubeCores κ' = GraphClasper.tubeCores κ := by
    unfold GraphClasper.tubeCores
    exact iUnion_congr fun x => congrArg range (funext fun t => hκ x t 0 (by simp))
  obtain ⟨hsm, hinj, hor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  refine ⟨hc ▸ hsm, hc ▸ hinj, hc ▸ hor, hνs, hνo, hνinj, hc ▸ hcore, hc ▸ hcov,
    fun x t φ r hr => ?_⟩
  rw [hκ x t _ ?_]
  · exact hglue x t φ r hr
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2

end Congr

section Transport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace F M₀]
  [IsManifold 𝓘(ℝ, F) 1 M₀] {o₀ : Manifold.Orientation 𝓘(ℝ, F) M₀} {γ₀ : Set M₀}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf₀ : Fin nl → Set M₀} {diskLeaf₀ : Fin nd → Set M₀}
  {node₀ : Fin nn → Set M₀} {edge₀ : Fin ne → Set M₀}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ₀ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M₀} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **A surgery realised near a surface is realised near every surface of the same shape.**
Let `χ₀` and `χ` be atlases of star charts of decomposed surfaces in `M₀` and in `M`, with the
same incidences and twists, and let `κ₀` and `κ` be their systems of solid tori.  If a map of
`M₀` which is the identity outside a compact subset of the neighbourhood covered by the charts
`χ₀ c` realises the surgery along the solid tori `κ₀ x`, then some map of `M` which is the
identity outside a compact subset of the neighbourhood covered by the charts `χ c` realises the
surgery along the solid tori `κ x`: the map is carried over by the comparison of the two
atlases, so it fixes the image in `M` of every chart point whose image in `M₀` the first map
fixes. -/
theorem IsAtlas.exists_isTubeExchange_of_isAtlas
    (h₀ : IsAtlas o₀ γ₀ leaf₀ diskLeaf₀ node₀ edge₀ ends twist χ₀)
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x₀ : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    {κ₀ ν₀ : Fin ne × Bool → ℝ × ℂ → M₀} {f₀ : M₀ → M₀}
    (hκ₀ : ∀ x t w, ‖w‖ ≤ 1 →
      κ₀ (ends x) (t, w) = χ₀ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hex : IsTubeExchange o₀ κ₀ ν₀ f₀) {K : Set M₀} (hK : IsCompact K)
    (hKN : K ⊆ ⋃ c, χ₀ c '' chartDomain c) (hfK : ∀ p, p ∉ K → f₀ p = p)
    {κ : Fin ne × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    ∃ (f : M → M) (ν : Fin ne × Bool → ℝ × ℂ → M),
      (∃ K', IsCompact K' ∧ K' ⊆ ⋃ c, χ c '' chartDomain c ∧ ∀ p, p ∉ K' → f p = p) ∧
        IsTubeExchange o κ ν f ∧
          ∀ c, ∀ p ∈ chartDomain c, f₀ (χ₀ c p) = χ₀ c p → f (χ c p) = χ c p := by
  -- the model surface as a graph clasper, with its solid tori
  let G₀ : GraphClasper o₀ γ₀ :=
    { numLeaves := nl, numDiskLeaves := nd, numNodes := nn, numEdges := ne, leaf := leaf₀,
      diskLeaf := diskLeaf₀, node := node₀, edge := edge₀,
      exists_atlas' := ⟨ends, twist, χ₀, h₀⟩ }
  have hG₀ : G₀.IsSurgeryTube (⋃ c, χ₀ c '' chartDomain c) κ₀ :=
    ⟨ends, twist, χ₀, h₀, rfl, hκ₀⟩
  have hmem : ∀ x t w, ‖w‖ ≤ 1 → κ₀ (ends x) (t, w) ∈ ⋃ c, χ₀ c '' chartDomain c :=
    fun x t w hw => by
      rw [hκ₀ x t w hw]
      exact mem_iUnion.2 ⟨_, mem_image_of_mem _
        (slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans (by norm_num)))⟩
  have hmem' : ∀ z t w, ‖w‖ ≤ 1 → κ₀ z (t, w) ∈ ⋃ c, χ₀ c '' chartDomain c :=
    fun z t w hw => by
      obtain ⟨x, rfl⟩ := ends.surjective z
      exact hmem x t w hw
  let U : TopologicalSpace.Opens M₀ := ⟨⋃ c, χ₀ c '' chartDomain c, h₀.isOpen_iUnion_image⟩
  have hU : Nonempty U := ⟨⟨_, hmem x₀ 0 0 (by simp)⟩⟩
  have hM : Nonempty M := ⟨χ (endConstituent x₀) 0⟩
  obtain ⟨J, hJ, hJinj, hJsm, hJor⟩ := h₀.exists_comparison h
  have hc : IsClosed (GraphClasper.tubeCores κ₀) := hG₀.isCompact_tubeCores.isClosed
  have hκU : ∀ z t w, ‖w‖ < 1 → κ₀ z (t, w) ∈ U := fun z t w hw => hmem' z t w hw.le
  have hνU : ∀ z, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν₀ z q ∈ U := by
    intro z q hq
    exact hex.nu_mem (S := ⋃ c, χ₀ c '' chartDomain c) (fun p hp => hfK p fun hpK => hp (hKN hpK))
      (fun z t w hw => hmem' z t w hw.le)
      (fun z t w hw hw0 => hG₀.apply_notMem_tubeCores z t hw0 hw.le) z
      (mem_ball_zero_iff.1 hq.2)
  have hexU := hex.restrictOpens (U := U) hc hKN hfK hκU hνU
  -- the comparison map, on the open set
  let j : U → M := fun p => J p
  have hjsm : ContMDiff 𝓘(ℝ, F) I ∞ j := fun p =>
    (hJsm p p.2).comp p (contMDiff_subtype_val p)
  have hjinj : Function.Injective j := fun p q e => Subtype.ext (hJinj p.2 q.2 e)
  have hjor : (o₀.restrictOpens U).Preserves o j := fun p =>
    Manifold.Orientation.PreservesAt.comp (hJor p p.2) (o₀.restrictOpens_preserves U p)
      ((hJsm p p.2).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hcU : IsClosed (GraphClasper.tubeCores fun z => opensLift U (κ₀ z)) := by
    rw [tubeCores_opensLift fun z t => hκU z t 0 (by simp)]
    exact hc.preimage continuous_subtype_val
  have hKU : IsCompact ((Subtype.val : U → M₀) ⁻¹' K) := by
    have himg : (Subtype.val : U → M₀) '' (Subtype.val ⁻¹' K) = K := by
      ext y
      exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp, fun hy => ⟨⟨y, hKN hy⟩, hy, rfl⟩⟩
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
    exact hK
  have hfKU : ∀ p : U, p ∉ (Subtype.val : U → M₀) ⁻¹' K →
      opensLift U (f₀ ∘ Subtype.val) p = p := fun p hp => by
    have e : (f₀ ∘ Subtype.val) p = p := hfK p hp
    exact (opensLift_eq_iff (g := f₀ ∘ Subtype.val) (by rw [e]; exact p.2) p).2 e
  have hexM := hexU.map hcU hKU hfKU hjsm hjinj hjor
  refine ⟨_, _, ⟨j '' ((Subtype.val : U → M₀) ⁻¹' K), hKU.image hjsm.continuous, ?_, ?_⟩,
    hexM.congr_tube fun z t w hw => ?_, fun c p hp hfix => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, q, hq, hqp⟩ := mem_iUnion.1 (hKN hp)
    refine mem_iUnion.2 ⟨c, q, hq, ?_⟩
    show χ c q = J p
    rw [← hqp, hJ c q hq]
  · intro y hy
    by_cases hyr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hyr
      have hq : q ∉ (Subtype.val : U → M₀) ⁻¹' K := fun hq => hy ⟨q, hq, rfl⟩
      rw [hjinj.extend_apply, Function.comp_apply, hfKU q hq]
    · exact Function.extend_apply' _ _ _ hyr
  · obtain ⟨x, rfl⟩ := ends.surjective z
    show κ (ends x) (t, w) = J (opensLift U (κ₀ (ends x)) (t, w))
    rw [coe_opensLift (hκU (ends x) t w hw), hκ₀ x t w hw.le, hκ x t w hw.le]
    exact (hJ _ _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two x t
      (hw.le.trans (by norm_num)))).symm
  · let u : U := ⟨χ₀ c p, mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩⟩
    have hu : opensLift U (f₀ ∘ Subtype.val) u = u :=
      (opensLift_eq_iff (g := f₀ ∘ Subtype.val)
        (show f₀ (χ₀ c p) ∈ U by rw [hfix]; exact u.2) u).2 hfix
    have hju : j u = χ c p := hJ c p hp
    rw [← hju, hjinj.extend_apply, Function.comp_apply, hu]

end Transport

section Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The half turn of a point in polar form: both coordinates are reversed. -/
theorem turnOver_polar (t φ r : ℝ) :
    turnOver (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      (-t, (r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)) := by
  refine Prod.ext rfl ?_
  simp only [turnOver, map_mul, Complex.conj_ofReal]
  rw [← Complex.exp_conj]
  simp

/-- The half turn maps the open solid torus `‖w‖ < 1` to itself. -/
theorem turn_mem_univ_prod_ball (b : Bool) {q : ℝ × ℂ}
    (hq : q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :
    turn b q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 :=
  ⟨mem_univ _, by
    rw [mem_ball_zero_iff, norm_turn_snd]
    exact mem_ball_zero_iff.1 hq.2⟩

/-- **A surgery realised inside the manifold does not depend on the direction of the solid
tori.**  If a map and new solid tori realise the surgery along the solid tori `κ x`, the same
map, with the new solid tori reparametrised in the same way, realises the surgery along the
solid tori `κ x` with both coordinates reversed for the `x` marked by `s`: the cores and the
parallels are the same curves, run through in the opposite direction. -/
theorem IsTubeExchange.turn {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M}
    (h : IsTubeExchange o κ ν f) (s : ι → Bool) :
    IsTubeExchange o (fun x p => κ x (Clasper.turn (s x) p))
      (fun x p => ν x (Clasper.turn (s x) p)) f := by
  obtain ⟨hsm, hinj, hor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  have hzero : ∀ (b : Bool) (t : ℝ), ∃ t' : ℝ, Clasper.turn b (t, (0 : ℂ)) = (t', 0) := by
    intro b t
    cases b
    · exact ⟨t, rfl⟩
    · exact ⟨-t, by simp [Clasper.turn, turnOver]⟩
  have hc : GraphClasper.tubeCores (fun x p => κ x (Clasper.turn (s x) p)) =
      GraphClasper.tubeCores κ := by
    unfold GraphClasper.tubeCores
    refine iUnion_congr fun x => Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht'⟩ := hzero (s x) t
      exact ⟨t', by simp only [ht']⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht'⟩ := hzero (s x) t
      refine ⟨t', ?_⟩
      show κ x (Clasper.turn (s x) (t', 0)) = κ x (t, 0)
      rw [← ht', turn_turn]
  rw [IsTubeExchange, IsTubeRegluing, hc]
  refine ⟨hsm, hinj, hor, fun x => ?_, fun x q hq => ?_, fun x x' q hq q' hq' => ?_,
    fun x t => ?_, ?_, fun x t φ r hr => ?_⟩
  · exact (hνs x).comp (contDiff_turn (s x)).contMDiff.contMDiffOn
      fun q hq => turn_mem_univ_prod_ball (s x) hq
  · have hq' := turn_mem_univ_prod_ball (s x) hq
    have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
      isOpen_univ.prod Metric.isOpen_ball
    exact Manifold.Orientation.PreservesAt.comp (hνo x _ hq') (preservesAt_turn (s x) q)
      (((hνs x).contMDiffAt (hball.mem_nhds hq')).mdifferentiableAt (by simp))
      ((contDiff_turn (s x)).contMDiff.mdifferentiableAt (by simp))
  · refine (hνinj x x' _ (turn_mem_univ_prod_ball (s x) hq) _
      (turn_mem_univ_prod_ball (s x') hq')).trans (and_congr_right fun hx => ?_)
    subst hx
    have e5 : ∀ a : ℝ, Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
        (Complex.exp ((a : ℂ) * Complex.I))⁻¹ := fun a => by
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    cases hs : s x
    · exact Iff.rfl
    · refine and_congr (starRingEnd ℂ).injective.eq_iff ?_
      show Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-q'.1 : ℝ) : ℂ) * Complex.I) ↔ _
      rw [e5, e5, inv_inj]
  · obtain ⟨t', ht'⟩ := hzero (s x) t
    show ν x (Clasper.turn (s x) (t, 0)) ∉ _
    rw [ht']
    exact hcore x t'
  · rw [← hcov]
    congr 1
    refine iUnion_congr fun x => ?_
    have e : (fun p => ν x (Clasper.turn (s x) p)) = ν x ∘ Clasper.turn (s x) := rfl
    rw [e, image_comp, turn_image (fun q hq => turn_mem_univ_prod_ball true hq) (s x)]
  · show f (κ x (Clasper.turn (s x) _)) = ν x (Clasper.turn (s x) _)
    cases hs : s x
    · exact hglue x t φ r hr
    · have e1 : Clasper.turn true (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
          (-t, (r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)) := turnOver_polar t φ r
      have e2 : Clasper.turn true (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
          (-(-φ), (r : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) := turnOver_polar (-φ) t r
      rw [e1, e2]
      exact hglue x (-t) (-φ) r hr

variable {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- An atlas of star charts does not depend on which end of an edge is called the first: the
incidences enter only through the edge at each place. -/
theorem IsAtlas.congr_ends (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (he : ∀ x, (ends' x).1 = (ends x).1) :
    IsAtlas o γ leaf diskLeaf node edge ends' twist χ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun x => ?_, fun c c' p p' hp hp' => ?_, h8, h9, h10⟩
  · rw [he x]
    exact h6 x
  · rw [h7 c c' p p' hp hp']
    simp only [he]

end Turn

/-! ### One edge between two disk-leaves -/

/-- The map `claspSurgery` fixes the vertical lines over the points within `1/2` of the centre
of the first disc: the clasped solid torus there winds around them at a distance of more than
`1/2`. -/
theorem claspSurgery_eq_self_of_norm_lt {q : ℝ × ℂ} (hq : ‖q.2‖ < 1 / 2) :
    claspSurgery q = q := by
  refine claspSurgery_of_re_le ?_ fun t w hw e => ?_
  · linarith [Complex.re_le_norm q.2]
  · have h2 : q.2 = 1 + ((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
      (congrArg Prod.snd e).symm
    have hn : ‖((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ ‖q.2‖ + 1 := by
      calc ‖((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖
          = ‖q.2 - 1‖ := by rw [h2, add_sub_cancel_left]
        _ ≤ ‖q.2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖q.2‖ + 1 := by rw [norm_one]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at hn
    have h1 := (abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)).1
    linarith [le_abs_self (2 + w.re / 20)]

section EdgeModel

/-- **The standard one-edge clasper with prescribed incidences and twist.**  For every numbering
`ends` of the two ends of the edge and every twist `tw` there is an atlas of star charts of two
discs joined by a band in `ℝ × ℂ` with these incidences and this twist, together with its two
solid tori, a map that realises the surgery along them, and a compact subset of the
neighbourhood covered by the atlas outside which the map is the identity.  The charts are those
of `Clasper.exChart`, the second one turned over if the band is twisted; the map is
`Clasper.claspSurgery`, which fixes the vertical
segments through the first disc near its centre. -/
theorem exists_isAtlas_isTubeExchange_edge (tw : Bool)
    (ends : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool) :
    ∃ (leaf₀ : Fin 0 → Set (ℝ × ℂ)) (diskLeaf₀ : Fin 2 → Set (ℝ × ℂ))
      (node₀ : Fin 0 → Set (ℝ × ℂ)) (edge₀ : Fin 1 → Set (ℝ × ℂ))
      (χ₀ : Fin 0 ⊕ Fin 2 ⊕ Fin 0 → ℝ × ℂ → ℝ × ℂ) (κ₀ ν₀ : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ)
      (f₀ : ℝ × ℂ → ℝ × ℂ) (K : Set (ℝ × ℂ)),
      IsAtlas stdOr (∅ : Set (ℝ × ℂ)) leaf₀ diskLeaf₀ node₀ edge₀ ends (fun _ => tw) χ₀ ∧
        (∀ x t w, ‖w‖ ≤ 1 → κ₀ (ends x) (t, w) =
          χ₀ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) ∧
        IsTubeExchange stdOr κ₀ ν₀ f₀ ∧ IsCompact K ∧ K ⊆ ⋃ c, χ₀ c '' chartDomain c ∧
        (∀ p, p ∉ K → f₀ p = p) ∧
          ∀ p : ℝ × ℂ, ‖p.2‖ < 1 / 2 →
            f₀ (χ₀ (Sum.inr (Sum.inl 0)) p) = χ₀ (Sum.inr (Sum.inl 0)) p := by
  have hemp : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ (∅ : Set (ℝ × ℂ)) ↔ p.2 ∈ F :=
    fun _ => ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp⟩
  let S : Fin 0 ⊕ Fin 2 ⊕ Fin 0 → Bool :=
    Sum.elim (fun _ => false) (Sum.elim (fun d => tw && decide (d = 1)) (fun _ => false))
  have hA := (isAtlas_example ∅ hemp).turn S
  have htw : turnTwist exEnds (fun _ => false) S = fun _ => tw := by
    funext e
    fin_cases e
    cases tw <;> rfl
  rw [htw] at hA
  have hA' := hA.congr_ends (ends' := ends) fun x => Subsingleton.elim _ _
  obtain ⟨⟨K, hK, hKN, hfK⟩, hex⟩ := claspSurgery_spec
  have hex' : IsTubeExchange stdOr
      (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube) _ claspSurgery :=
    isTubeRegluing_of_t2 hex
  let σ : Fin 1 × Bool ≃ Fin 1 × Bool := ends.symm.trans exEnds
  let s : Fin 1 × Bool → Bool := fun z => S (endConstituent (ends.symm z))
  refine ⟨_, _, _, _, _, _, _, claspSurgery, K, hA', fun x t w _ => ?_,
    (hex'.reindex σ).turn s, hK, ?_, hfK, fun p hp => ?_⟩
  · show (if (exEnds (ends.symm (ends x))).2 then stdFlip false ∘ stdTube else stdTube)
        (Clasper.turn (S (endConstituent (ends.symm (ends x)))) (t, w)) =
      exChart (endConstituent x)
        (Clasper.turn (S (endConstituent x)) (slotRot (endSlot x) (stdTube (t, w))))
    rw [Equiv.symm_apply_apply]
    rcases x with l | d | ⟨v, k⟩
    · exact l.elim0
    · have h0 : slotRot (endSlot (Sum.inr (Sum.inl d) : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3))
          (stdTube (t, w)) = stdTube (t, w) := slotRot_zero _
      rw [h0, turn_stdTube]
      fin_cases d <;> rfl
    · exact v.elim0
  · refine hKN.trans (Eq.subset ?_)
    rw [← iUnion_exChart_image]
    refine (iUnion_congr fun c => ?_).symm
    rw [image_comp, turn_image_chartDomain]
  · have hS : S (Sum.inr (Sum.inl 0)) = false := by cases tw <;> rfl
    show claspSurgery (exChart (Sum.inr (Sum.inl 0)) (Clasper.turn (S (Sum.inr (Sum.inl 0))) p)) =
      exChart (Sum.inr (Sum.inl 0)) (Clasper.turn (S (Sum.inr (Sum.inl 0))) p)
    rw [hS]
    exact claspSurgery_eq_self_of_norm_lt hp

end EdgeModel

section EdgeExchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **Surgery along any system of solid tori of an edge between two disk-leaves is realised
inside the manifold.**  For every atlas of star charts of two disk-leaves joined by one edge in
an oriented manifold, some map of the manifold, the identity outside a compact subset of the
neighbourhood covered by the atlas, realises the surgery along the two solid tori of the atlas:
the map of the standard model is carried over by the comparison of the atlases. -/
theorem IsAtlas.exists_isTubeExchange_of_edge {leaf : Fin 0 → Set M} {diskLeaf : Fin 2 → Set M}
    {node : Fin 0 → Set M} {edge : Fin 1 → Set M}
    {ends : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool} {twist : Fin 1 → Bool}
    {χ : Fin 0 ⊕ Fin 2 ⊕ Fin 0 → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {κ : Fin 1 × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    ∃ (f : M → M) (ν : Fin 1 × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ ⋃ c, χ c '' chartDomain c ∧ ∀ p, p ∉ K → f p = p) ∧
        IsTubeExchange o κ ν f := by
  obtain ⟨leaf₀, diskLeaf₀, node₀, edge₀, χ₀, κ₀, ν₀, f₀, K, hA₀, hκ₀, hex, hK, hKN, hfK, -⟩ :=
    exists_isAtlas_isTubeExchange_edge (twist 0) ends
  have htw : twist = fun _ => twist 0 := funext fun e => congrArg twist (Subsingleton.elim e 0)
  rw [htw] at h
  obtain ⟨f, ν, h1, h2, -⟩ :=
    hA₀.exists_isTubeExchange_of_isAtlas h (ends.symm (0, false)) hκ₀ hex hK hKN hfK hκ
  exact ⟨f, ν, h1, h2⟩

/-- **Two disk-leaves joined by an edge form a tame clasper, for every system of solid tori.**
Let `G` be a graph clasper without leaves and without nodes which has exactly one edge, and let
`κ` be any system of solid tori of `G`, in the neighbourhood `N` of `G`.  Then some map of the
manifold which is the identity outside a compact subset of `N` realises the surgery along
`κ`. -/
theorem GraphClasper.IsSurgeryTube.exists_isTubeExchange_of_numEdges_eq_one
    {G : GraphClasper o γ} (hl : G.numLeaves = 0) (hn : G.numNodes = 0) (he : G.numEdges = 1)
    {N : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube N κ) :
    ∃ (f : M → M) (ν : Fin G.numEdges × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧ IsTubeExchange o κ ν f := by
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hat⟩ := G
  dsimp only at hl hn he κ hκ ⊢
  subst hl hn he
  have hnd : nd = 2 := by
    obtain ⟨ends, -, -, -⟩ := hat
    have := Fintype.card_congr ends
    simpa using this
  subst hnd
  obtain ⟨ends, twist, χ, hχ, rfl, hκf⟩ := hκ
  exact hχ.exists_isTubeExchange_of_edge hκf

end EdgeExchange

section Edge

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {γ : Set M} {oN : Manifold.Orientation (𝓡 3) N}

/-- A surgery that is realised inside the manifold gives the manifold back: if a map and new
solid tori realise inside `M` the surgery along the solid tori `κ`, every result of the surgery
along `κ` is related to `(M, oM)` by an orientation-preserving diffeomorphism. -/
theorem IsTubeSurgery.diffeomorphic_of_isTubeExchange {ι : Type*} {κ ν : ι → ℝ × ℂ → M}
    {f : M → M} (h : IsTubeSurgery oM κ oN) (hex : IsTubeExchange oM κ ν f) :
    oM.Diffeomorphic oN := by
  obtain ⟨c, e, L, T, hT, hD⟩ := h
  obtain ⟨hsm, hinj, hor, hνs, hνo, -, -, hcov, hglue⟩ := hex
  have hcar : L.carrier = GraphClasper.tubeCores κ := by
    ext y
    simp only [Knot.Link.carrier, GraphClasper.tubeCores, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨e j, t, by rw [← T.core j t, hT j]⟩
    · rintro ⟨x, t, rfl⟩
      refine ⟨e.symm x, t, ?_⟩
      rw [← T.core, hT, Equiv.apply_symm_apply]
  have hself : Manifold3.IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oM := by
    refine TubeSurgery.isOrientedDehnSurgery_of_exchange T hD.2.1 (f := f)
      (ν := fun j => ν (e j)) ?_ ?_ ?_ (fun j => hνs (e j)) (fun j => hνo (e j)) ?_ ?_
    · rw [hcar]
      exact hsm
    · rw [hcar]
      exact hinj
    · rw [hcar]
      exact hor
    · rw [hcar, ← hcov]
      congr 1
      ext y
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩,
        fun ⟨x, hx⟩ => ⟨e.symm x, by rwa [Equiv.apply_symm_apply]⟩⟩
    · intro j t φ r hr
      rw [hT j]
      exact hglue (e j) t φ r hr
  exact IsTubeSurgery.diffeomorphic (κ := κ) ⟨c, e, L, T, hT, hself⟩ ⟨c, e, L, T, hT, hD⟩

/-- **Surgery on an edge between two disk-leaves gives the manifold back, whatever the solid
tori.**  Let `G` be a graph clasper without leaves and without nodes which has exactly one
edge, so that it consists of two disk-leaves joined by the edge.  Then the results of surgery on
`G` are exactly the oriented manifolds related to `(M, oM)` by an orientation-preserving
diffeomorphism: for every system of solid tori of `G`, the surgery along it is realised inside
`M`. -/
theorem GraphClasper.isSurgeryResult_iff_of_numEdges_eq_one (G : GraphClasper oM γ)
    (hl : G.numLeaves = 0) (hn : G.numNodes = 0) (he : G.numEdges = 1) :
    G.IsSurgeryResult oN ↔ oM.Diffeomorphic oN := by
  constructor
  · rintro ⟨U, κ, hκ, hS⟩
    obtain ⟨f, ν, -, hex⟩ := hκ.exists_isTubeExchange_of_numEdges_eq_one hl hn he
    exact hS.diffeomorphic_of_isTubeExchange hex
  · intro hd
    obtain ⟨U, κ, hκ, -⟩ := GraphClasper.exists_isSurgeryTube_tube G
    obtain ⟨f, ν, -, hex⟩ := hκ.exists_isTubeExchange_of_numEdges_eq_one hl hn he
    exact (hκ.isSurgeryResult_of_isTubeExchange hex).congr_right hd

end Edge

end Clasper
