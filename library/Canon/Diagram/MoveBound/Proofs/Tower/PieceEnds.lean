/-
The ends of the interior of a compact manifold, from one collar.
-/
import Canon.Manifold3.GromovNorm.Proofs.Ends.BoundaryEnd

/-!
# All ends at once

One collar of the boundary of a compact three-manifold gives, for every component of the boundary,
an end of the interior; the ends are disjoint, what lies below their upper parts is compact, and
each level of an end is homotopic in the manifold to the component.

## Main results

* `LowDimensionalTopology.Tower.exists_ends`
-/

noncomputable section

open Set Topology TopManifold Manifold3
open scoped unitInterval

namespace LowDimensionalTopology.Tower

variable {M : Type*} [TopologicalSpace M]

/-- A component of the boundary of a manifold. -/
abbrev BoundaryPart (c : ConnectedComponents ↥(boundary 3 M)) : Type _ :=
  ↥(ConnectedComponents.mk ⁻¹' {c} : Set ↥(boundary 3 M))

/-- A component of the boundary as a map to the manifold. -/
def boundaryPartIncl (c : ConnectedComponents ↥(boundary 3 M)) : C(BoundaryPart c, M) :=
  ⟨fun a => a.1.1, by fun_prop⟩

/-- Components of the boundary are connected. -/
instance (c : ConnectedComponents ↥(boundary 3 M)) : ConnectedSpace (BoundaryPart c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  refine isConnected_iff_connectedSpace.1 ?_
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

/-- **All ends of the interior.** -/
theorem exists_ends [CompactSpace M] (hM : IsTopologicalManifold 3 M) :
    Finite (ConnectedComponents ↥(boundary 3 M)) ∧ (∀ c, CompactSpace (BoundaryPart (M := M) c)) ∧
    ∃ e : ∀ c, BoundaryPart (M := M) c × ℝ → ↥(univ \ boundary 3 M : Set M),
      (∀ c, IsOpenEmbedding (e c)) ∧ (∀ c, ∀ t : ℝ, IsClosed (e c '' {p | t ≤ p.2})) ∧
      (Pairwise fun c c' => Disjoint (range (e c)) (range (e c'))) ∧
      IsCompact (⋃ c, e c '' {p | 0 < p.2})ᶜ ∧
      ∀ c (t : ℝ), ∃ f : C(BoundaryPart c, M), (∀ a, f a = (e c (a, t)).1) ∧
        (boundaryPartIncl c).Homotopic f := by
  have := hM.t2Space
  obtain ⟨-, -, ⟨cs⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1
    (IsTopologicalManifold.isTopologicalManifold_boundary (n := 2) hM)
  have : LocallyConnectedSpace ↥(boundary 3 M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hBc : IsClosed (boundary 3 M) :=
    isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart
  have : CompactSpace ↥(boundary 3 M) := isCompact_iff_compactSpace.1 hBc.isCompact
  have hopen : ∀ c : ConnectedComponents ↥(boundary 3 M),
      IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set ↥(boundary 3 M)) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  have hcpt : ∀ c, CompactSpace (BoundaryPart (M := M) c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine isCompact_iff_compactSpace.1 ?_
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent.isCompact
  have : DiscreteTopology (ConnectedComponents ↥(boundary 3 M)) :=
    discreteTopology_iff_isOpen_singleton.2 fun c =>
      ConnectedComponents.isQuotientMap_coe.isOpen_preimage.1 (hopen c)
  refine ⟨finite_of_compact_of_discrete, hcpt, ?_⟩
  obtain ⟨k, hk, hk0, hkb, hko⟩ := exists_boundaryCollar hM
  let ι : Ico (0 : ℝ) 1 → I := inclusion Ico_subset_Icc_self
  let col : ↥(boundary 3 M) × Ico (0 : ℝ) 1 → M := fun p => k (p.1, ι p.2)
  have hcol : IsOpenEmbedding col := by
    refine ⟨hk.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion _)), ?_⟩
    convert hko using 1
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, p.2.2.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, p.2.2.1, hp⟩), rfl⟩
  have hmem : ∀ (b : ↥(boundary 3 M)) (t : ℝ),
      col (b, collarHeight t) ∈ univ \ boundary 3 M := fun b t =>
    ⟨mem_univ _, fun hb => (collarHeight_pos t).ne' (congrArg Subtype.val (hkb _ _ hb))⟩
  let e : ∀ c, BoundaryPart (M := M) c × ℝ → ↥(univ \ boundary 3 M : Set M) :=
    fun c p => ⟨col (p.1.1, collarHeight p.2), hmem _ _⟩
  have hX : IsOpen (univ \ boundary 3 M : Set M) := isOpen_univ.sdiff hBc
  have hinj : ∀ {b b' : ↥(boundary 3 M)} {r r' : Ico (0 : ℝ) 1}, col (b, r) = col (b', r') →
      b = b' ∧ r = r' := fun h => Prod.mk_inj.1 (hcol.injective h)
  have hsurj : ∀ (b : ↥(boundary 3 M)) (r : I) (hr : (r : ℝ) < 1) (hr0 : 0 < (r : ℝ)),
      col (b, collarHeight (Real.log ((r : ℝ)⁻¹ - 1))) = k (b, r) := fun b r hr hr0 => by
    show k (b, ι (collarHeight (Real.log ((r : ℝ)⁻¹ - 1)))) = _
    rw [show ((r : ℝ)⁻¹ - 1) = (((⟨r, r.2.1, hr⟩ : Ico (0 : ℝ) 1) : ℝ)⁻¹ - 1) from rfl,
      collarHeight_log (r := ⟨r, r.2.1, hr⟩) hr0]
  refine ⟨e, fun c => ?_, fun c t => ?_, fun c c' hcc => ?_, ?_, fun c t => ?_⟩
  · exact IsOpenEmbedding.of_comp _ hX.isOpenEmbedding_subtypeVal
      (hcol.comp ((hopen c).isOpenEmbedding_subtypeVal.prodMap isOpenEmbedding_collarHeight))
  · have hC : IsCompact (k '' ((ConnectedComponents.mk ⁻¹' {c}) ×ˢ
        {r : I | (r : ℝ) ≤ collarHeight t})) :=
      ((isClosed_singleton.preimage ConnectedComponents.continuous_coe).isCompact.prod
        (isClosed_le continuous_subtype_val continuous_const).isCompact).image k.continuous
    convert hC.isClosed.preimage continuous_subtype_val using 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, ι (collarHeight p.2)), ⟨p.1.2, collarHeight_le_iff.2 hp⟩, rfl⟩
    · rintro ⟨⟨b, r⟩, ⟨hb, hr⟩, hz⟩
      have hr0 : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 fun h => z.2.2 <| by
        rw [← hz, show r = 0 from Subtype.ext h.symm, hk0]
        exact b.2
      have hr1 : (r : ℝ) < 1 :=
        (show (r : ℝ) ≤ collarHeight t from hr).trans_lt (collarHeight t).2.2
      refine ⟨(⟨b, hb⟩, Real.log ((r : ℝ)⁻¹ - 1)), collarHeight_le_iff.1 ?_,
        Subtype.ext ((hsurj b r hr1 hr0).trans hz)⟩
      rw [show ((r : ℝ)⁻¹ - 1) = (((⟨r, r.2.1, hr1⟩ : Ico (0 : ℝ) 1) : ℝ)⁻¹ - 1) from rfl,
        collarHeight_log (r := ⟨r, r.2.1, hr1⟩) hr0]
      exact hr
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    obtain ⟨hb, -⟩ := hinj (congrArg Subtype.val hp')
    exact hcc (p.1.2.symm.trans ((congrArg ConnectedComponents.mk hb.symm).trans p'.1.2))
  · have hlow : IsOpen (col '' {p | (p.2 : ℝ) < collarHeight 0}) :=
      hcol.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    have heq : (⋃ c, e c '' {p | 0 < p.2})ᶜ =
        Subtype.val ⁻¹' (col '' {p | (p.2 : ℝ) < collarHeight 0})ᶜ := by
      ext z
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, not_iff_not]
      constructor
      · rintro ⟨c, p, hp, rfl⟩
        exact ⟨(p.1.1, collarHeight p.2),
          not_le.1 fun h => absurd (collarHeight_le_iff.1 h) (not_le.2 hp), rfl⟩
      · rintro ⟨⟨b, r⟩, hr, hz⟩
        have hr0 : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 fun h => z.2.2 <| by
          rw [← hz]
          show k (b, ι r) ∈ _
          rw [show ι r = 0 from Subtype.ext h.symm, hk0]
          exact b.2
        refine ⟨ConnectedComponents.mk b, (⟨b, rfl⟩, Real.log ((r : ℝ)⁻¹ - 1)), ?_, Subtype.ext ?_⟩
        · refine not_le.1 fun h => absurd (collarHeight_le_iff.2 h) (not_le.2 ?_)
          rw [collarHeight_log hr0]
          exact hr
        · show col (b, collarHeight (Real.log ((r : ℝ)⁻¹ - 1))) = z
          rw [collarHeight_log hr0, hz]
    rw [heq]
    refine IsInducing.subtypeVal.isCompact_preimage' hlow.isClosed_compl.isCompact ?_
    rintro y hy
    rw [Subtype.range_coe]
    refine ⟨mem_univ _, fun hb => hy ⟨(⟨y, hb⟩, ⟨0, le_rfl, one_pos⟩), collarHeight_pos 0, ?_⟩⟩
    exact hk0 ⟨y, hb⟩
  · refine ⟨⟨fun a => (e c (a, t)).1, by
      exact hcol.continuous.comp
        (continuous_subtype_val.prodMk (continuous_const (y := collarHeight t)))⟩, fun a => rfl,
      ⟨?_⟩⟩
    refine
      { toFun := fun z => k (z.2.1, ⟨z.1 * collarHeight t, mul_nonneg z.1.2.1 (collarHeight t).2.1,
          mul_le_one₀ z.1.2.2 (collarHeight t).2.1 (collarHeight t).2.2.le⟩)
        continuous_toFun := by fun_prop
        map_zero_left := fun a => ?_
        map_one_left := fun a => ?_ }
    · exact (congrArg (fun r : I => k (a.1, r)) (Subtype.ext (zero_mul _) :
        (⟨((0 : I) : ℝ) * collarHeight t, _⟩ : I) = 0)).trans (hk0 a.1)
    · exact congrArg (fun r : I => k (a.1, r)) (Subtype.ext (one_mul _))

end LowDimensionalTopology.Tower

end
