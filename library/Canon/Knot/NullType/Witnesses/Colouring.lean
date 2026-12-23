/-
Metabelian colourability of knot complements and of 3-manifolds under surgery on null claspers.
-/
import Canon.Knot.NullType.Witnesses.Metabelian
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.StatementNotions.NullType.Colouring

/-!
# Colourability under surgery on null claspers

Surgery on a null clasper of any shape for a knot changes neither whether the complement of the
knot, nor whether the manifold has a homomorphism to a given metabelian group with non-commutative
image.

## Main results

* `StatementNotions.NullType.exists_ends_node_of_isAllowable`: the edge of a leaf of an allowable
  clasper ends at a node.
* `StatementNotions.NullType.isColourable_iff_of_isNullClasper`: surgery on a null clasper and the
  manifold.
* `StatementNotions.NullType.isColourable_complement_iff`: surgery on a null clasper and the knots of
  the 3-sphere.
-/

open Set Metric Clasper FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

/-- The edge of a leaf of an allowable clasper has its other end at a node. -/
theorem exists_ends_node_of_isAllowable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
    {C : GraphClasper o γ} (hC : C.IsAllowable)
    {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
    {twist : Fin C.numEdges → Bool}
    {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ C.leaf C.diskLeaf C.node C.edge ends twist χ) (l : Fin C.numLeaves) :
    ∃ v k, ends (Sum.inr (Sum.inr (v, k))) =
      ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2) := by
  rcases hy : ends.symm ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2) with l' | d | ⟨v, k⟩
  · exfalso
    have hy' : ends (Sum.inl l') = ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2) := by
      rw [← hy, ends.apply_symm_apply]
    have hne : (Sum.inl l : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3) ≠
        Sum.inl l' := fun e => by simp [← e, Prod.ext_iff] at hy'
    -- the charts of the two leaves of the edge do not meet the other charts
    let P : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → Prop :=
      fun c => c = Sum.inl l ∨ c = Sum.inl l'
    have hP : ∀ x y, (ends x).1 = (ends y).1 → P (endConstituent x) → P (endConstituent y) := by
      intro x y hxy hx
      have hx' : (ends x).1 = (ends (Sum.inl l)).1 := by
        rcases hx with hx | hx <;> rw [endConstituent_eq_inl_iff.1 hx]
        rw [hy']
      rcases eq_or_eq_of_ends_fst_eq hne (by rw [hy']) (hxy.symm.trans hx') with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    have hU : Disjoint (⋃ c ∈ {c | P c}, χ c '' chartDomain c)
        (⋃ c ∈ {c | ¬P c}, χ c '' chartDomain c) := by
      refine disjoint_left.2 fun z h₁ h₂ => ?_
      obtain ⟨c, hc, p, hp, rfl⟩ := mem_iUnion₂.1 h₁
      obtain ⟨c', hc', p', hp', e⟩ := mem_iUnion₂.1 h₂
      rcases (h.2.2.2.2.2.2.1 c' c p' p hp' hp).1 e with ⟨rfl, -⟩ | ⟨x, y, -, hxy, rfl, rfl, -⟩
      exacts [hc' hc, hc' (hP y x hxy.symm hc)]
    have hopen : ∀ S : Set (Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes),
        IsOpen (⋃ c ∈ S, χ c '' chartDomain c) := fun S =>
      isOpen_biUnion fun c _ => h.isOpen_image c (isOpen_chartDomain c) subset_rfl
    have hpiece : ∀ c, Sum.elim C.leaf (Sum.elim C.diskLeaf C.node) c ⊆ χ c '' chartDomain c :=
      fun c => (h.constituent_eq c).trans_subset (image_mono (stdPiece_subset_chartDomain c))
    obtain ⟨x, hx⟩ := C.leaf_nonempty l
    obtain ⟨i, hi⟩ := hC.2 x (C.leaf_subset_carrier l hx)
    obtain ⟨z, hz⟩ := C.node_nonempty i
    have hsub := isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen _) (hopen _)
      hU ((connectedComponentIn_subset C.carrier x).trans (h.iUnion_image_stdStar.symm.trans_subset
        (iUnion_subset fun c => (image_mono (stdStar_subset_chartDomain c)).trans fun z hz => by
          by_cases hc : P c
          exacts [Or.inl (mem_iUnion₂.2 ⟨c, hc, hz⟩), Or.inr (mem_iUnion₂.2 ⟨c, hc, hz⟩)])))
      ⟨x, mem_connectedComponentIn (C.leaf_subset_carrier l hx),
        mem_iUnion₂.2 ⟨Sum.inl l, Or.inl rfl, hpiece (Sum.inl l) hx⟩⟩
    exact disjoint_left.1 hU (hsub (hi hz)) (mem_iUnion₂.2 ⟨Sum.inr (Sum.inr i),
      fun h => h.elim Sum.inr_ne_inl Sum.inr_ne_inl, hpiece (Sum.inr (Sum.inr i)) hz⟩)
  · exact (hC.1 ▸ d).elim0
  · exact ⟨v, k, by rw [← hy, ends.apply_symm_apply]⟩

variable {G : Type*} [Group G] {B : Subgroup G} [B.Normal] {M : Type} {N : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}

/-- **Surgery on a clasper with null leaves keeps metabelian colourability.** -/
theorem isColourable_iff_of_forall_isAtlas [PathConnectedSpace M] {γ : Set M} {C : GraphClasper o γ}
    (hd : C.numDiskLeaves = 0)
    (hl : ∀ ends twist χ, IsAtlas o γ C.leaf C.diskLeaf C.node C.edge ends twist χ →
      HasNullLeaves χ ∧ ∀ l, ∃ v k, ends (Sum.inr (Sum.inr (v, k))) =
        ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2))
    (hr : C.IsSurgeryResult oN) (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hGB : ∀ a b : G ⧸ B, a * b = b * a) : IsColourable G M ↔ IsColourable G N := by
  obtain ⟨U, κ, ⟨ends, twist, χ, hat, -, hκ⟩, c, e, L, T, hTκ, hs⟩ := hr
  obtain ⟨hχ, hleaf⟩ := hl _ _ _ hat
  refine isColourable_iff_of_hasNullLeaves hat T e (fun j x t w hj hw => ?_) hd hleaf hχ hB hGB hs
  rw [hTκ j, hj]
  exact hκ x t w hw

variable {K : Knot.Link (𝓡 3) M 1} {C : GraphClasper o K.carrier} {K' : Knot.Link (𝓡 3) N 1}

/-- **Surgery on a null clasper keeps metabelian colourability of the manifold.** -/
theorem isColourable_iff_of_isNullClasper [PathConnectedSpace M] (hC : C.IsNullClasper K)
    (h : IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ oN K')
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hGB : ∀ a b : G ⧸ B, a * b = b * a) :
    IsColourable G M ↔ IsColourable G N := by
  obtain ⟨U, κ, f, ν, K₁, hU, -, hF, -⟩ := exists_of_isNullSurgeryResult h
  have := hF.t2Space
  exact isColourable_iff_of_forall_isAtlas hC.1.1 (fun ends twist χ hχ =>
    ⟨fun l ℓ hℓ x g hg => mem_commutator_of_isNullClasper hC hχ l
      ⟨Subtype.val, continuous_subtype_val⟩ (fun t y hy => (hℓ t).trans hy.symm) hg,
      exists_ends_node_of_isAllowable hC.1 hχ⟩) (hU.isSurgeryResult_of_isTubeRegluing hF.2) hB hGB

/-- **Surgery on a null clasper keeps metabelian colourability of the knot.**  The complement of the
new knot, up to isotopy, is colourable exactly when that of the knot is. -/
theorem exists_isColourable_complement_iff_of_isNullClasper [T2Space N]
    [PathConnectedSpace K.complement] (hC : C.IsNullClasper K)
    (h : IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ oN K')
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hGB : ∀ a b : G ⧸ B, a * b = b * a) :
    ∃ K₁ : Knot.Link (𝓡 3) N 1, K₁.IsotopicB K' ∧
      (IsColourable G K.complement ↔ IsColourable G K₁.complement) := by
  obtain ⟨U, κ, f, ν, K₁, hU, hKU, hF, hK₁, hiso⟩ := exists_of_isNullSurgeryResult h
  refine ⟨K₁, hiso, ?_⟩
  have hUK : U ⊆ K.complement := fun x hx => (K.mem_complement x).2 fun i t e => by
    obtain rfl := Subsingleton.elim i 0
    exact hKU t (e ▸ hx)
  have hκK : ∀ x s t (w : ℂ), ‖w‖ ≤ 1 → κ x (s, w) ≠ K 0 t := fun x s t w hw e =>
    hKU t (e ▸ hU.apply_mem x s hw)
  let x₀ : Fin C.numEdges × Bool := (⟨0, C.numEdges_pos_of_numNodes_pos hC.2.1⟩, false)
  have : Nonempty K₁.complement := by
    refine ⟨⟨f (κ x₀ (0, 1)), (K₁.mem_complement _).2 fun i t e => ?_⟩⟩
    obtain rfl := Subsingleton.elim i 0
    rw [hK₁] at e
    refine hκK x₀ 0 t 1 (by simp) (hF.2.2.1 (fun ht => ?_)
      (hF.1.notMem_tubeCores x₀ 0 one_ne_zero (by simp)) e).symm
    obtain ⟨x, s, hx⟩ := mem_iUnion.1 ht
    exact hκK x s t 0 (by simp) hx
  have hR := isFramedSurgery_complement hF hκK hK₁
  have hr := (hU.restrictOpens hUK).isSurgeryResult_of_isTubeRegluing hR.2
  have himage : ∀ s ⊆ C.carrier, Subtype.val '' (Subtype.val ⁻¹' s : Set K.complement) = s :=
    fun s hs => image_preimage_eq_of_subset fun y hy =>
      ⟨⟨y, hUK (hU.carrier_subset_tube (hs hy))⟩, rfl⟩
  refine isColourable_iff_of_forall_isAtlas hC.1.1 (fun ends twist χ hχ => ?_) hr hB hGB
  have h1 := hχ.map (o' := o) (γ' := K.carrier) (contMDiff_subtype_val (n := ∞))
    Subtype.val_injective (o.restrictOpens_preserves K.complement)
    (fun _ => BoundarylessManifold.isInteriorPoint) fun _ => Iff.rfl
  have h2 : IsAtlas o K.carrier C.leaf C.diskLeaf C.node C.edge ends twist
      fun c => Subtype.val ∘ χ c := by
    rw [← funext fun l => himage _ (C.leaf_subset_carrier l),
      ← funext fun d => himage _ (C.diskLeaf_subset_carrier d),
      ← funext fun v => himage _ (C.node_subset_carrier v),
      ← funext fun e => himage _ (subset_union_of_subset_right (subset_iUnion C.edge e) _)]
    exact h1
  exact ⟨fun l ℓ hℓ x g hg => mem_commutator_of_isNullClasper hC h2 l (ContinuousMap.id _)
    (fun t y hy => Subtype.ext ((congrArg Subtype.val (hℓ t)).trans hy.symm)) hg,
    exists_ends_node_of_isAllowable hC.1 h2⟩

open scoped EuclideanSpace in
/-- **Surgery on a null clasper keeps metabelian colourability of the knots of the 3-sphere.** -/
theorem isColourable_complement_iff
    {K K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : GraphClasper (Manifold.sphereOrientation 3) K.carrier} (hC : C.IsNullClasper K)
    (h₀ : IsNullSurgeryResult K (fun _ : Fin 1 => C) ∅ (Manifold.sphereOrientation 3) K₀)
    (h₁ : IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ (Manifold.sphereOrientation 3) K₁)
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hGB : ∀ a b : G ⧸ B, a * b = b * a) :
    IsColourable G K₁.complement ↔ IsColourable G K₀.complement := by
  have hiso : ∀ {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      L.IsotopicB L' → (IsColourable G L.complement ↔ IsColourable G L'.complement) := fun h => by
    obtain ⟨φ, hφ⟩ := h.exists_homeomorph_sphere
    exact isColourable_complement_iff_of_homeomorph φ fun t => (hφ 0 t).symm
  have := Knot.Link.pathConnectedSpace_complement_knot K
  obtain ⟨φ, K₂, hK₂, h₂⟩ := exists_homeomorph_of_isNullSurgeryResult_empty h₀
  obtain ⟨K₃, h₃, h₄⟩ := exists_isColourable_complement_iff_of_isNullClasper hC h₁ hB hGB
  rw [← hiso h₂, ← hiso h₃, ← h₄]
  exact isColourable_complement_iff_of_homeomorph φ hK₂

end StatementNotions.NullType

end
