/-
Spaces that are half spaces along the sides of a closed subset, cut open to manifolds.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.CutOpen
import Canon.Lemmas.TopManifold.Boundary
import Canon.TopManifold.Basic

/-!
# Sides that are half spaces

Let the closed subset `A` of a compact space `X` be the union of strata, and let `X` be a manifold
off `A`.  If near each point of `A` finitely many half spaces fill the complement of `A`, each glued
to `A` along its bounding hyperplane by a map that is a local homeomorphism over each stratum, then
`X` cut open along `A` is a compact manifold with boundary.

## Main definitions

* `CutOpen.IsSide A S D q`: the map `q` attaches the model `H` with wall `D` to `A`.
* `CutOpen.HasSides A S D`: near each point of `A` finitely many sides fill the complement.

## Main results

* `CutOpen.HasSides.exists_isSideFamily`: finitely many sides suffice.
* `CutOpen.HasSides.exists_manifold`: the space cut open is a manifold with boundary.
-/

open Set Filter Topology
open scoped Manifold

namespace CutOpen

universe u v

variable {X : Type u} {H σ : Type*} [TopologicalSpace X] [TopologicalSpace H]

/-- The map `q` attaches the model `H` to `A` along its wall `D`: it sends the wall, and no more, to
`A`, with finite fibres and as a local homeomorphism over each of the strata `S i` of `A`, and
embeds the rest as an open set. -/
structure IsSide (A : Set X) (S : σ → Set X) (D : Set H) (q : H → X) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous q
  /-- The wall is what lies over `A`. -/
  mem_iff (h : H) : q h ∈ A ↔ h ∈ D
  /-- The rest is an open set. -/
  isOpenEmbedding : IsOpenEmbedding (Dᶜ.domRestrict q)
  /-- The fibres over `A` are finite. -/
  finite_fibre : ∀ x ∈ A, (q ⁻¹' {x}).Finite
  /-- Over each stratum the map is a local homeomorphism. -/
  isLocalHomeomorph (i : σ) : IsLocalHomeomorph ((S i).restrictPreimage q)

/-- Near each point of `A` compact parts of finitely many sides fill the complement of `A`. -/
def HasSides (A : Set X) (S : σ → Set X) (D : Set H) : Prop :=
  ∀ x ∈ A, ∃ (m : ℕ) (q : Fin m → H → X) (K : Set H), IsCompact K ∧ (∀ k, IsSide A S D (q k)) ∧
    ∀ᶠ y in 𝓝 x, y ∉ A → ∃ k, ∃ h ∈ K, q k h = y

variable {A : Set X} {S : σ → Set X} {D : Set H}

/-- In a compact space finitely many sides suffice. -/
theorem HasSides.exists_isSideFamily [CompactSpace X] (h : HasSides A S D) (hA : IsClosed A) :
    ∃ (m : ℕ) (q : Fin m → H → X), IsSideFamily A D q ∧ ∀ k, IsSide A S D (q k) := by
  choose m q K hK hq hU using h
  obtain ⟨t, ht⟩ := hA.isCompact.elim_nhds_subcover'
    (fun x hx => interior {y | y ∉ A → ∃ k, ∃ h ∈ K x hx, q x hx k h = y})
    fun x hx => interior_mem_nhds.2 (hU x hx)
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ x : t, Fin (m x.1 x.1.2))
  have hside (k : Fin M) : IsSide A S D (q (e.symm k).1.1 (e.symm k).1.1.2 (e.symm k).2) := hq _ _ _
  refine ⟨M, fun k => q (e.symm k).1.1 (e.symm k).1.1.2 (e.symm k).2,
    ⟨fun k => (hside k).continuous, fun k => (hside k).mem_iff, fun k => (hside k).isOpenEmbedding,
      fun k => (hside k).finite_fibre, fun x hx => ?_⟩, hside⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  refine ⟨K y y.2, hK y y.2, mem_of_superset (mem_interior_iff_mem_nhds.1 hxy) fun z hz hzA => ?_⟩
  obtain ⟨k, h, hh, hkh⟩ := hz hzA
  refine ⟨e ⟨⟨y, hy⟩, k⟩, h, hh, ?_⟩
  rw [e.symm_apply_apply]
  exact hkh

section HalfSpace

variable {d : ℕ} [NeZero d]

/-- The points of a half space off its bounding hyperplane are dense. -/
theorem dense_compl_hyperplane : Dense {h : EuclideanHalfSpace d | h.1 0 = 0}ᶜ := by
  refine Subtype.dense_iff.2 fun x hx => ?_
  have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  have hcont : Continuous fun t : ℝ => x + t • EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by
    fun_prop
  have := map_mem_closure hcont h0 (t := Subtype.val '' {h : EuclideanHalfSpace d | h.1 0 = 0}ᶜ)
    fun t ht => by
      have hpos : 0 < (x + t • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) 0 := by
        simpa using add_pos_of_nonneg_of_pos hx ht
      exact ⟨⟨_, hpos.le⟩, hpos.ne', rfl⟩
  rw [zero_smul, add_zero] at this
  exact this

/-- Near a point of its bounding hyperplane a half space is connected off the hyperplane. -/
theorem exists_isPreconnected_diff_hyperplane (h : EuclideanHalfSpace d)
    {U : Set (EuclideanHalfSpace d)} (hU : U ∈ 𝓝 h) :
    ∃ V ∈ 𝓝 h, V ⊆ U ∧ IsPreconnected (V \ {h : EuclideanHalfSpace d | h.1 0 = 0}) := by
  obtain ⟨W, hW, hWU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨Subtype.val ⁻¹' Metric.ball h.1 ε, continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hε), (preimage_mono hball).trans hWU, ?_⟩
  have hval : IsInducing fun h : EuclideanHalfSpace d => h.1 := ⟨rfl⟩
  rw [← hval.isPreconnected_image]
  have : (fun h : EuclideanHalfSpace d => h.1) ''
      (Subtype.val ⁻¹' Metric.ball h.1 ε \ {h | h.1 0 = 0}) =
        Metric.ball h.1 ε ∩ {x | 0 < x 0} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      exact ⟨hy, y.2.lt_of_ne' hy0⟩
    · exact fun hx => ⟨⟨x, hx.2.le⟩, ⟨hx.1, hx.2.ne'⟩, rfl⟩
  rw [this]
  refine ((convex_ball _ _).inter ?_).isPreconnected
  exact convex_halfSpace_gt (f := fun x : EuclideanSpace ℝ (Fin d) => x 0)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

/-- **Cutting open to a manifold.** A compact space that is a manifold off `A` and has half spaces
as sides is the image of a compact manifold with boundary, under a finite-to-one map that is one to
one off `A`, has the boundary over `A`, and is a local homeomorphism over each stratum of `A`. -/
theorem HasSides.exists_manifold [CompactSpace X] [T2Space X]
    (h : HasSides A S {h : EuclideanHalfSpace d | h.1 0 = 0}) (hA : IsClosed A) (hSA : ∀ i, S i ⊆ A)
    (hX : ∀ x ∉ A, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)), x ∈ Φ.source) :
    ∃ (R : Type u) (_ : TopologicalSpace R) (π : R → X), CompactSpace R ∧
      TopManifold.IsTopologicalManifold d R ∧ TopManifold.boundary d R = π ⁻¹' A ∧ Continuous π ∧
      range π = closure Aᶜ ∧ (∀ r r', π r = π r' → π r ∉ A → r = r') ∧
      (∀ x, (π ⁻¹' {x}).Finite) ∧ ∀ i, IsLocalHomeomorph ((S i).restrictPreimage π) := by
  have : LocallyCompactSpace (EuclideanHalfSpace d) := (𝓡∂ d).locallyCompactSpace
  have : T2Space (EuclideanHalfSpace d) := (𝓡∂ d).isClosedEmbedding.isEmbedding.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace d) :=
    (𝓡∂ d).isClosedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨m, q, hq, hside⟩ := h.exists_isSideFamily hA
  obtain ⟨R, σ, ι, hR, hsurj, hσ, hσx, hσr, hι, hιq, hιr⟩ := hq.exists_cutOpen hA
    dense_compl_hyperplane fun h _ U hU => exists_isPreconnected_diff_hyperplane h hU
  let π (r : R) : X := r.1.1
  have hcont : Continuous π := continuous_fst.comp continuous_subtype_val
  have hqι (k) : q k = π ∘ ι k := funext fun h => (hιq k h).symm
  have hoff {r : R} (hr : π r ∉ A) : r = σ ⟨π r, hr⟩ := by
    obtain ⟨x, rfl⟩ := hσr r hr
    exact congrArg σ (Subtype.ext (hσx x).symm)
  have hR' : CompactSpace R := isCompact_iff_compactSpace.1 hR
  have hbd {r : R} (hr : π r ∈ A) : ∃ Φ : OpenPartialHomeomorph R (EuclideanHalfSpace d),
      r ∈ Φ.source ∧ (Φ r).1 0 = 0 := by
    obtain ⟨k, y, rfl⟩ := hιr r hr
    have : Nonempty (EuclideanHalfSpace d) := ⟨y⟩
    refine ⟨((hι k).toOpenPartialHomeomorph (ι k)).symm, ⟨y, trivial, rfl⟩, ?_⟩
    rw [(hι k).toOpenPartialHomeomorph_left_inv]
    exact ((hside k).mem_iff y).1 ((hιq k y) ▸ hr)
  have hint {r : R} (hr : π r ∉ A) : ∃ Φ : OpenPartialHomeomorph R (EuclideanSpace ℝ (Fin d)),
      r ∈ Φ.source := by
    obtain ⟨Φ, hΦ⟩ := hX _ hr
    have : Nonempty ↥Aᶜ := ⟨⟨_, hr⟩⟩
    have hemb := hA.isOpen_compl.isOpenEmbedding_subtypeVal
    refine ⟨((hσ.toOpenPartialHomeomorph σ).symm.trans
      (hemb.toOpenPartialHomeomorph _)).trans Φ, ?_⟩
    rw [hoff hr]
    simpa [hσ.toOpenPartialHomeomorph_left_inv σ] using hΦ
  have hrange : range π = closure Aᶜ := by
    refine Subset.antisymm ?_ fun x hx => hsurj x hx
    rintro _ ⟨r, rfl⟩
    by_cases hr : π r ∈ A
    · obtain ⟨k, y, rfl⟩ := hιr r hr
      exact mem_of_eq_of_mem (hιq k y) (map_mem_closure (hq.continuous k)
        (dense_compl_hyperplane y) fun z hz hzA => hz ((hq.mem_iff k z).1 hzA))
    · exact subset_closure hr
  refine ⟨R, inferInstance, π, hR', ⟨?_, inferInstance, fun r => ?_⟩, ?_, hcont, hrange,
    fun r r' h hr => ?_, fun x => ?_, fun i => ?_⟩
  · have hU (r : R) : ∃ U : Set R, IsOpen U ∧ r ∈ U ∧ SecondCountableTopology U := by
      by_cases hr : π r ∈ A
      · obtain ⟨Φ, hΦ, -⟩ := hbd hr
        exact ⟨Φ.source, Φ.open_source, hΦ, Φ.secondCountableTopology_source⟩
      · obtain ⟨Φ, hΦ⟩ := hint hr
        exact ⟨Φ.source, Φ.open_source, hΦ, Φ.secondCountableTopology_source⟩
    choose U hUo hrU hU2 using hU
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun r _ => mem_iUnion.2 ⟨r, hrU r⟩
    refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun r : t => U r)
      (fun r => hUo r) (eq_univ_of_univ_subset fun r hr => ?_)
    obtain ⟨r', hr', h⟩ := mem_iUnion₂.1 (ht hr)
    exact mem_iUnion.2 ⟨⟨r', hr'⟩, h⟩
  · by_cases hr : π r ∈ A
    · exact Or.inr ⟨inferInstance, hbd hr⟩
    · exact Or.inl (hint hr)
  · ext r
    refine ⟨fun hr => by_contra fun hrA => ?_, fun hr => hbd hr⟩
    obtain ⟨Φ, hΦ⟩ := hint hrA
    exact TopManifold.notMem_boundary_of_mem_source Φ hΦ hr
  · exact (hoff hr).trans ((congrArg σ (Subtype.ext h)).trans (hoff (h ▸ hr)).symm)
  · by_cases hx : x ∈ A
    · refine (finite_iUnion fun k => (hq.finite_fibre k x hx).image (ι k)).subset fun r hr => ?_
      obtain ⟨k, y, rfl⟩ := hιr r (mem_of_eq_of_mem hr hx)
      exact mem_iUnion.2 ⟨k, y, (hιq k y).symm.trans hr, rfl⟩
    · refine Set.Subsingleton.finite fun r hr r' hr' => ?_
      exact (hoff fun h => hx (hr ▸ h)).trans ((congrArg σ (Subtype.ext (hr.trans hr'.symm))).trans
        (hoff fun h => hx (hr' ▸ h)).symm)
  · intro r
    obtain ⟨k, y, hy⟩ := hιr r (hSA i r.2)
    have hf : IsLocalHomeomorph ((π ⁻¹' S i).restrictPreimage (ι k)) :=
      ((hι k).restrictPreimage _).isLocalHomeomorph
    have hgf : IsLocalHomeomorph
        ((S i).restrictPreimage π ∘ (π ⁻¹' S i).restrictPreimage (ι k)) := by
      have := (hside k).isLocalHomeomorph i
      rwa [hqι k] at this
    exact (hgf.isLocalHomeomorphOn (s := univ)).of_comp_right hf.isLocalHomeomorphOn r
      ⟨⟨y, mem_preimage.2 (mem_of_eq_of_mem hy r.2)⟩, trivial, Subtype.ext hy⟩

end HalfSpace

end CutOpen
