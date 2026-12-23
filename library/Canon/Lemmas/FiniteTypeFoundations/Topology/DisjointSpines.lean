/-
Two claspers squeezed to their spines and pushed off one another.
-/
import Canon.Lemmas.Clasper.AtlasIsotopy
import Canon.Lemmas.FiniteTypeFoundations.Topology.TrackExtension

/-!
# Disjoint neighbourhoods for two claspers

A compact part of the neighbourhood of a graph clasper is squeezed towards its spine by a
homeomorphism of the manifold.  The spines are finite unions of arcs and circles, so one of them
is pushed off the other: two claspers of one 3-manifold are carried into disjoint open sets.

## Main results

* `FiniteTypeFoundations.exists_homeomorph_squeeze`.
* `FiniteTypeFoundations.exists_disjoint_squeezes`.
-/

open Set Filter Function Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M} {γ γ' : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The spine map at the parameter zero lands in a piece of the spine. -/
theorem exists_mem_spinePiece {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) : ∃ i, constituentSpineMap c 0 p ∈ spinePiece i := by
  obtain ⟨h1, h2⟩ := spineMap_zero_mem (coreRadius_mem c) (constituentSlots_nonempty c)
    (mem_chartDomain_iff.1 hp).2
  rcases h2 with ⟨k, -, s, hs, he⟩ | ⟨-, hn⟩
  · refine ⟨some k, h1, ?_, ?_⟩ <;>
      rw [show (constituentSpineMap c 0 p).2 = s • slotDir k from he, map_smul, smul_eq_mul]
    · rw [show slotY k (slotDir k) = 0 by simpa using slotY_slotDir_mul k 1, mul_zero]
    · rw [show slotX k (slotDir k) = 1 by simpa using slotX_slotDir_mul k 1, mul_one]
      exact hs
  · exact ⟨none, h1, hn⟩

/-- **Squeezing by a homeomorphism.**  Near a compact part of the neighbourhood of a clasper the
spine map of a positive parameter is a compactly supported homeomorphism of the manifold. -/
theorem exists_homeomorph_squeeze (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {S : ℝ → M → M} (hS : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ c, ∀ p ∈ chartDomain c,
      S lam (χ c p) = χ c (constituentSpineMap c lam p))
    {C : Set M} (hC : IsCompact C) (hCN : C ⊆ ⋃ c, χ c '' chartDomain c) {l : ℝ}
    (hl : l ∈ Ioc (0 : ℝ) 1) :
    ∃ ψ : M ≃ₜ M, (∃ K, IsCompact K ∧ ∀ x ∉ K, ψ x = x) ∧ ∃ D, IsOpen D ∧ C ⊆ D ∧
      ∀ z ∈ D, ψ z = S l z ∧ IsLocalDiffeomorphAt I I ∞ ψ z := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨C₂, hC₂, hCC₂, hC₂N⟩ := exists_compact_between hC h.isOpen_iUnion_image hCN
  let lam : ℝ → ℝ := fun t => 1 - (1 - l) * Real.smoothTransition t
  have hlam : ContDiff ℝ ∞ lam :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hlm : ∀ t, lam t ∈ Ioc (0 : ℝ) 1 := fun t => by
    have h3 := Real.smoothTransition.nonneg t
    have h4 := Real.smoothTransition.le_one t
    constructor <;> simp only [lam] <;> nlinarith [hl.1, hl.2]
  obtain ⟨ψ, hK, hψ⟩ := exists_homeomorph_eqOn_track h.isOpen_iUnion_image hC₂ hC₂N
    (S := fun t => S (lam t)) (fun t z hz => (h.isLocalDiffeomorphAt_spineTrack hS hlam hlm t hz).1)
    (fun t => h.injOn_spineFamily hS (hlm t))
  have h0 : lam 0 = 1 := by simp [lam, Real.smoothTransition.zero]
  have h1 : lam 1 = l := by simp [lam, Real.smoothTransition.one]
  have hval : ∀ z ∈ C₂, ψ z = S l z := fun z hz => by
    have e := hψ z hz
    rw [h0, h1] at e
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (hC₂N hz)
    rwa [hS 1 ⟨zero_le_one, le_rfl⟩ c p hp,
      show constituentSpineMap c 1 p = p by rw [constituentSpineMap, spineMap_one]] at e
  refine ⟨ψ, hK, interior C₂, isOpen_interior, hCC₂, fun z hz =>
    ⟨hval z (interior_subset hz), ?_⟩⟩
  refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := id) (w := z)
    ((Diffeomorph.refl I M ∞).isLocalDiffeomorph z)
    (h1 ▸ (h.isLocalDiffeomorphAt_spineTrack hS hlam hlm 1 (hC₂N (interior_subset hz))).2 :) ?_
  filter_upwards [isOpen_interior.mem_nhds hz] with w hw
  exact hval w (interior_subset hw)

omit [T2Space M] [SigmaCompactSpace M] in
/-- A set which a continuous family leaves at the parameter zero it leaves for small ones. -/
theorem exists_small_parameter {S : ℝ → M → M} {A C : Set M} (hC : IsCompact C)
    (hS : ContinuousOn (fun q : ℝ × M => S q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ C)) {O : Set M}
    (hO : IsOpen O) (hA : A = S 0 '' C) (h0 : A ⊆ O) :
    ∃ l ∈ Ioc (0 : ℝ) 1, ∀ z ∈ C, S l z ∈ O := by
  subst hA
  have hbad : IsCompact
      (Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ C) ∩ (fun q : ℝ × M => S q.1 q.2) ⁻¹' Oᶜ)) := by
    refine IsCompact.image ?_ continuous_fst
    obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hS Oᶜ hO.isClosed_compl
    rw [inter_comm, hue, inter_comm]
    exact (isCompact_Icc.prod hC).inter_right hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hbad.isClosed.isOpen_compl 0 (by
    rintro ⟨⟨l, z⟩, ⟨⟨-, hz⟩, hzO⟩, rfl⟩
    exact hzO (h0 (mem_image_of_mem _ hz)))
  have hl : min 1 (ε / 2) ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (half_pos hε), min_le_left _ _⟩
  refine ⟨_, hl, fun z hz => by_contra fun hzO => hball ?_
    ⟨(_, z), ⟨⟨Ioc_subset_Icc_self hl, hz⟩, hzO⟩, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hl.1]
  linarith [min_le_right (1 : ℝ) (ε / 2)]

variable {nl' nd' nn' ne' : ℕ} {leaf' : Fin nl' → Set M} {diskLeaf' : Fin nd' → Set M}
  {node' : Fin nn' → Set M} {edge' : Fin ne' → Set M}
  {ends' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 ≃ Fin ne' × Bool}
  {twist' : Fin ne' → Bool} {χ' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' → ℝ × ℂ → M}

/-- **General position of two claspers.**  Compact parts of the neighbourhoods of two claspers
are carried into disjoint open sets by two compactly supported homeomorphisms which are local
diffeomorphisms near them. -/
theorem exists_disjoint_squeezes (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf' diskLeaf' node' edge' ends' twist' χ') {C C' : Set M}
    (hC : IsCompact C) (hCN : C ⊆ ⋃ c, χ c '' chartDomain c) (hC' : IsCompact C')
    (hCN' : C' ⊆ ⋃ c, χ' c '' chartDomain c) :
    ∃ F F' : M ≃ₜ M, ∃ O O' : Set M, IsOpen O ∧ IsOpen O' ∧ Disjoint O O' ∧
      ((∃ K, IsCompact K ∧ ∀ x ∉ K, F x = x) ∧ F '' C ⊆ O ∧
        ∃ D, IsOpen D ∧ C ⊆ D ∧ ∀ z ∈ D, IsLocalDiffeomorphAt I I ∞ F z) ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, F' x = x) ∧ F' '' C' ⊆ O' ∧
        ∃ D, IsOpen D ∧ C' ⊆ D ∧ ∀ z ∈ D, IsLocalDiffeomorphAt I I ∞ F' z := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨S, hS⟩ := h.exists_spineFamily
  obtain ⟨S', hS'⟩ := h'.exists_spineFamily
  have hc₀ := (h.continuousOn_spineFamily hS).mono (prod_mono_right hCN)
  have hc₀' := (h'.continuousOn_spineFamily hS').mono (prod_mono_right hCN')
  have him : ∀ {U : ℝ → M → M} {B : Set M}, IsCompact B →
      ContinuousOn (fun q : ℝ × M => U q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ B) → IsCompact (U 0 '' B) :=
    fun hB hU => hB.image_of_continuousOn (hU.comp (continuousOn_const.prodMk continuousOn_id)
      fun z hz => ⟨⟨le_rfl, zero_le_one⟩, hz⟩)
  -- room for the push
  obtain ⟨K₀, hK₀, hAK₀, -⟩ := exists_compact_between (him hC hc₀) isOpen_univ (subset_univ _)
  obtain ⟨L, hLc, hLd, hCL⟩ := h.exists_compact_pieces hC hCN
  let J := (Fin nl ⊕ Fin nd ⊕ Fin nn) × Option (Fin 3)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let X : J → Set (ℝ × ℂ) := fun j =>
    (constituentSpineMap j.1 0 '' (L j.1 ∩ χ j.1 ⁻¹' C)) ∩ spinePiece j.2
  let W : J → Set (ℝ × ℂ) := fun j =>
    slotPart (chartDomain j.1) (j.2.getD 0) ∩ χ j.1 ⁻¹' interior K₀
  have hd : ∀ c, ContinuousOn (χ c) (chartDomain c) := fun c => (h.1 c).continuousOn
  have hXc : ∀ j, IsCompact (X j) := fun j => by
    refine IsCompact.inter_right ?_ (isClosed_spinePiece j.2)
    refine IsCompact.image_of_continuousOn ?_ fun p hp => ?_
    · exact (hLc j.1).of_isClosed_subset
        (((hd j.1).mono (hLd j.1)).preimage_isClosed_of_isClosed (hLc j.1).isClosed
          hC.isClosed) inter_subset_left
    · refine (ContinuousAt.comp (g := fun q : ℝ × (ℝ × ℂ) => constituentSpineMap j.1 q.1 q.2)
        (f := fun p => ((0 : ℝ), p)) ?_
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      exact (contDiffAt_spineMap (coreRadius_mem j.1) ⟨le_rfl, zero_le_one⟩
        (mem_chartDomain_iff.1 (hLd j.1 hp.1)).2).continuousAt
  have hWo : ∀ j, IsOpen (W j) := fun j =>
    ((hd j.1).mono fun p hp => hp.1).isOpen_inter_preimage
      (isOpen_slotPart (isOpen_chartDomain _) _) isOpen_interior
  have hXW : ∀ j, X j ⊆ W j := by
    rintro ⟨c, i⟩ q ⟨⟨p, hp, rfl⟩, hq⟩
    refine ⟨⟨constituentSpineMap_mem c ⟨le_rfl, zero_le_one⟩ (hLd c hp.1),
      fun k hk => spinePiece_notMem_bandZone hq hk⟩, hAK₀ ⟨χ c p, hp.2, ?_⟩⟩
    exact hS 0 ⟨le_rfl, zero_le_one⟩ c p (hLd c hp.1)
  -- the second spine lies on curves
  have hcover : S' 0 '' C' ∩ interior K₀ ⊆ ⋃ i : (Fin nl' ⊕ Fin nd' ⊕ Fin nn') × Option (Fin 3),
      (χ' i.1 ∘ spineCurve i.2) '' (spineCurve i.2 ⁻¹' chartDomain i.1) := by
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (hCN' hz)
    obtain ⟨i, hi⟩ := exists_mem_spinePiece hp
    obtain ⟨s, hs⟩ := spinePiece_subset_range i hi
    refine mem_iUnion.2 ⟨(c, i), s, ?_, ?_⟩
    · rw [mem_preimage, hs]
      exact constituentSpineMap_mem c ⟨le_rfl, zero_le_one⟩ hp
    · rw [comp_apply, hs, hS' 0 ⟨le_rfl, zero_le_one⟩ c p hp]
  obtain ⟨T, -, -, hTN, hTL⟩ := Manifold.exists_isotopy_avoid (I := I) (N := interior K₀)
    (by rw [finrank_real_prod_complex]; norm_num) (n := Fintype.card J)
    (q := fun j => χ (e j).1) (W := fun j => W (e j)) (L := fun j => X (e j))
    (σ := fun j => spineCurve (e j).2) (fun j => hWo _)
    (fun j z hz => h.isLocalDiffeomorphAt hz.1.1)
    (fun j => (h.injOn_slotPart _ _).mono inter_subset_left)
    (fun j => image_subset_iff.2 fun z hz => hz.2)
    (fun j => hXc _) (fun j => hXW _) (fun j => contDiff_spineCurve _)
    (fun j => inter_subset_right.trans (spinePiece_subset_range _)) (him hC' hc₀').isClosed
    (c := fun i : (Fin nl' ⊕ Fin nd' ⊕ Fin nn') × Option (Fin 3) => χ' i.1 ∘ spineCurve i.2)
    (fun i => (isOpen_chartDomain i.1).preimage (contDiff_spineCurve i.2).continuous)
    (fun i => (h'.1 i.1).comp (contDiff_spineCurve i.2).contMDiff.contMDiffOn Subset.rfl) hcover
  have hsep : Disjoint (T 1 '' (S 0 '' C)) (S' 0 '' C') := by
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hzΓ
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (hCL hz)
    obtain ⟨i, hi⟩ := exists_mem_spinePiece (hLd c hp)
    have hm : constituentSpineMap c 0 p ∈ X (e (e.symm (c, i))) := by
      rw [e.apply_symm_apply]
      exact ⟨mem_image_of_mem _ ⟨hp, hz⟩, hi⟩
    have hq := hTL (e.symm (c, i)) _ hm
    simp only [e.apply_symm_apply] at hq
    exact hq (hS 0 ⟨le_rfl, zero_le_one⟩ c p (hLd c hp) ▸ hzΓ)
  obtain ⟨O, O', hO, hO', hAO, hAO', hOO'⟩ := SeparatedNhds.of_isCompact_isCompact
    ((him hC hc₀).image (T 1).continuous) (him hC' hc₀') hsep
  obtain ⟨l, hl, hlO⟩ := exists_small_parameter hC hc₀ (hO.preimage (T 1).continuous) rfl
    fun x hx => hAO (mem_image_of_mem _ hx)
  obtain ⟨l', hl', hlO'⟩ := exists_small_parameter hC' hc₀' hO' rfl hAO'
  obtain ⟨ψ, ⟨K, hK, hψK⟩, D, hD, hCD, hψD⟩ := exists_homeomorph_squeeze h hS hC hCN hl
  obtain ⟨ψ', hK', D', hD', hCD', hψD'⟩ := exists_homeomorph_squeeze h' hS' hC' hCN' hl'
  refine ⟨ψ.trans (T 1).toHomeomorph, ψ', O, O', hO, hO', hOO',
    ⟨⟨K ∪ K₀, hK.union hK₀, fun x hx => ?_⟩, ?_, D, hD, hCD,
      fun z hz => (hψD z hz).2.comp (K := I) (P := M) ((T 1).isLocalDiffeomorph _)⟩,
    hK', ?_, D', hD', hCD', fun z hz => (hψD' z hz).2⟩
  · simp only [mem_union, not_or] at hx
    show T 1 (ψ x) = x
    rw [hψK x hx.1, hTN x (fun hm => hx.2 (interior_subset hm)) 1]
  · rintro _ ⟨z, hz, rfl⟩
    show T 1 (ψ z) ∈ O
    rw [(hψD z (hCD hz)).1]
    exact hlO z hz
  · rintro _ ⟨z, hz, rfl⟩
    rw [(hψD' z (hCD' hz)).1]
    exact hlO' z hz

end FiniteTypeFoundations
