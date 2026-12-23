import Canon.CobordismLow.Structured.Proofs.Tower.Open

/-!
# Colourings constant on linked pairs near one parameter

Let a compact set over a parameter space carry a closed relation between points over the same
parameter.  A locally constant colouring over one parameter, each colour inside an open set, which
is constant on related points, extends to such colourings over the nearby parameters.

## Main results

* `CobordismSingularities.Excision.exists_pairwise_disjoint_nhds`: separating finitely many
  compact sets.
* `CobordismSingularities.Excision.exists_linked_colouring_nhds`.
-/

open Set Filter
open scoped Topology

namespace CobordismSingularities.Excision

variable {X P ι : Type*} [TopologicalSpace X] [T2Space X]

/-- Finitely many pairwise disjoint compact sets have pairwise disjoint open neighbourhoods. -/
theorem exists_pairwise_disjoint_nhds [Finite ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K i) (K j)) :
    ∃ S : ι → Set X, (∀ i, IsOpen (S i)) ∧ (∀ i, K i ⊆ S i) ∧
      Pairwise fun i j ↦ Disjoint (S i) (S j) := by
  have hsep : ∀ i j, i ≠ j → SeparatedNhds (K i) (K j) := fun i j h ↦
    SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hdisj h)
  choose A B hA hB hAK hBK hAB using hsep
  refine ⟨fun i ↦ ⋂ j, ⋂ h : i ≠ j, A i j h ∩ B j i h.symm,
    fun i ↦ isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun h ↦
      (hA i j h).inter (hB j i h.symm),
    fun i ↦ subset_iInter₂ fun j h ↦ subset_inter (hAK i j h) (hBK j i h.symm),
    fun i j h ↦ Disjoint.mono ?_ ?_ (hAB i j h)⟩
  · exact fun z hz ↦ (mem_iInter₂.1 hz j h).1
  · exact fun z hz ↦ (mem_iInter₂.1 hz i h.symm).2

variable [TopologicalSpace P] [T2Space P]

/-- **Linked colourings extend.** A locally constant colouring over one parameter of a compact
set, each colour inside an open set, which is constant on the related pairs of a closed relation,
extends to such colourings over nearby parameters. -/
theorem exists_linked_colouring_nhds [Finite ι] {f : X → P} (hf : Continuous f) {Z : Set X}
    (hZ : IsCompact Z) {Q : Set (↥Z × ↥Z)} (hQ : IsClosed Q) {V : ι → Set X}
    (hV : ∀ i, IsOpen (V i)) {x : P} {c : ↥(Z ∩ f ⁻¹' {x}) → ι} (hc : IsLocallyConstant c)
    (hcV : ∀ z, z.1 ∈ V (c z))
    (hcQ : ∀ z z' : ↥(Z ∩ f ⁻¹' {x}), (⟨z.1, z.2.1⟩, ⟨z'.1, z'.2.1⟩) ∈ Q → c z = c z') :
    ∃ O ∈ 𝓝 x, ∃ d : ↥(Z ∩ f ⁻¹' O) → ι, IsLocallyConstant d ∧ (∀ z, z.1 ∈ V (d z)) ∧
      ∀ z z' : ↥(Z ∩ f ⁻¹' O), f z.1 = f z'.1 → (⟨z.1, z.2.1⟩, ⟨z'.1, z'.2.1⟩) ∈ Q →
        d z = d z' := by
  have : CompactSpace ↥(Z ∩ f ⁻¹' {x}) :=
    isCompact_iff_compactSpace.1 (hZ.inter_right (isClosed_singleton.preimage hf))
  have : CompactSpace ↥Z := isCompact_iff_compactSpace.1 hZ
  obtain ⟨S, hS, hKS, hSd⟩ := exists_pairwise_disjoint_nhds
    (K := fun i ↦ Subtype.val '' (c ⁻¹' {i}))
    (fun i ↦ (hc.isClosed_fiber i).isCompact.image continuous_subtype_val) fun i j hij ↦
      disjoint_left.2 fun _ hi hj ↦ by
        obtain ⟨z, hz, rfl⟩ := hi
        obtain ⟨z', hz', he⟩ := hj
        obtain rfl := Subtype.ext he
        exact hij ((show c z' = i from hz).symm.trans hz')
  let W : ι → Set X := fun i ↦ V i ∩ S i
  have hW : ∀ i, IsOpen (W i) := fun i ↦ (hV i).inter (hS i)
  have hcW : ∀ z, z.1 ∈ W (c z) := fun z ↦ ⟨hcV z, hKS _ ⟨z, rfl, rfl⟩⟩
  have hunique : ∀ {z : X} {i j : ι}, z ∈ W i → z ∈ W j → i = j := fun {z i j} hi hj ↦
    by_contra fun hne ↦ disjoint_left.1 (hSd hne) hi.2 hj.2
  obtain ⟨O, hO, d, hd, hdW⟩ :=
    CobordismLow.Tower.exists_colouring_nhds hf hZ hW hc hcW
  -- related points over nearby parameters lie in neighbourhoods of one colour
  let P' : Set (↥Z × ↥Z) := Q ∩ {w | f w.1.1 = f w.2.1}
  have hP' : IsCompact P' := (hQ.inter (isClosed_eq
    (hf.comp (continuous_subtype_val.comp continuous_fst))
    (hf.comp (continuous_subtype_val.comp continuous_snd)))).isCompact
  have hev : ∀ᶠ p in 𝓝 x, ∀ w ∈ P', f w.1.1 = p → ∀ i, w.1.1 ∈ W i → ∀ j, w.2.1 ∈ W j → i = j := by
    refine CobordismLow.Tower.eventually_forall_fibre
      (hf.comp (continuous_subtype_val.comp continuous_fst)) hP' fun w hw hwx ↦ ?_
    let z : ↥(Z ∩ f ⁻¹' {x}) := ⟨w.1.1, w.1.2, hwx⟩
    let z' : ↥(Z ∩ f ⁻¹' {x}) := ⟨w.2.1, w.2.2, hw.2.symm.trans hwx⟩
    have heq : c z = c z' := hcQ z z' hw.1
    filter_upwards [(((hW (c z)).preimage (continuous_subtype_val.comp continuous_fst)).inter
      ((hW (c z)).preimage (continuous_subtype_val.comp continuous_snd))).mem_nhds
        ⟨hcW z, heq ▸ hcW z'⟩] with y hy _ i hi j hj
    exact (hunique hi hy.1).trans (hunique hj hy.2).symm
  refine ⟨O ∩ {p | ∀ w ∈ P', f w.1.1 = p → ∀ i, w.1.1 ∈ W i → ∀ j, w.2.1 ∈ W j → i = j},
    inter_mem hO hev, fun z ↦ d ⟨z.1, z.2.1, z.2.2.1⟩,
    hd.comp_continuous (continuous_subtype_val.subtype_mk _), fun z ↦ (hdW _).1,
    fun z z' hzz' hQzz' ↦ ?_⟩
  exact z.2.2.2 (⟨z.1, z.2.1⟩, ⟨z'.1, z'.2.1⟩) ⟨hQzz', hzz'⟩ rfl _ (hdW _) _ (hdW _)

end CobordismSingularities.Excision
