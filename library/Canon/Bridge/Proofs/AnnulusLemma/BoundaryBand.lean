/-
Bands of the boundary around the trace of a surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Bands around the trace

A compact smooth two-sided surface meets the boundary in circles, and each of them has a band in
the boundary that the surface meets in its core only.

## Main results

* `AnnulusLemma.exists_level_band`: a smooth level band at a point of the trace.
* `AnnulusLemma.exists_boundary_band`: a band through a point of the trace.
* `AnnulusLemma.exists_band_subset`: a band may be shrunk into a neighbourhood of its core.
-/

open Set Function Topology
open Canon (IsSmoothTwoSidedSurface manifoldBoundary)
open scoped Manifold ContDiff

noncomputable section

namespace AnnulusLemma

variable {X : Type} [TopologicalSpace X]

/-- The line shrinks into a neighbourhood of zero, keeping zero and the order. -/
theorem exists_shrink {v : Set ℝ} (hv : v ∈ 𝓝 (0 : ℝ)) :
    ∃ j : ℝ → ℝ, IsOpenEmbedding j ∧ StrictMono j ∧ j 0 = 0 ∧ ∀ r, j r ∈ v := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hv
  let θ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  refine ⟨fun r => δ * (θ r : ℝ), ((Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding).comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp θ.isOpenEmbedding),
    fun r r' h => mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono h) hδ,
    by simp [θ, orderIsoIooNegOneOne, Set.codRestrict], fun r => hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ]
      exact mul_lt_of_lt_one_right hδ (abs_lt.2 (θ r).2)⟩

/-- A band of a closed set may be shrunk into a neighbourhood of its core. -/
theorem exists_band_subset {B : Set X} (b : C(Circle × ℝ, X)) (hb : IsEmbedding b)
    (hbB : range b ⊆ B) (hbo : IsOpen (Subtype.val ⁻¹' range b : Set B)) {O : Set X}
    (hO : IsOpen (Subtype.val ⁻¹' O : Set B)) (hcore : ∀ z, b (z, 0) ∈ O) :
    ∃ b' : C(Circle × ℝ, X), IsEmbedding b' ∧ range b' ⊆ range b ∧ range b' ⊆ O ∧
      IsOpen (Subtype.val ⁻¹' range b' : Set B) ∧ (∀ z, b' (z, 0) = b (z, 0)) ∧
      ∀ z s, ∃ s', (s' = 0 ↔ s = 0) ∧ b' (z, s) = b (z, s') := by
  obtain ⟨O', hO', hOO'⟩ := isOpen_induced_iff.1 hO
  have hmem : ∀ z, b z ∈ O' ↔ b z ∈ O := fun z =>
    Set.ext_iff.1 hOO' ⟨b z, hbB (mem_range_self z)⟩
  obtain ⟨u, v, hu, hv, hcu, hcv, huv⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (hO'.preimage b.continuous)
    (s := (univ : Set Circle)) (t := ({0} : Set ℝ)) fun z hz => (hmem z).2 (by
      obtain ⟨z, r⟩ := z
      obtain rfl : r = 0 := hz.2
      exact hcore z)
  obtain ⟨j, hj, -, hj0, hjv⟩ := exists_shrink (hv.mem_nhds (hcv rfl))
  let J : Circle × ℝ → Circle × ℝ := Prod.map id j
  have hJ : IsOpenEmbedding J := IsOpenEmbedding.id.prodMap hj
  refine ⟨b.comp ⟨J, hJ.continuous⟩, hb.comp hJ.isEmbedding, range_comp_subset_range J b,
    range_subset_iff.2 fun z => (hmem _).1 (huv ⟨hcu (mem_univ _), hjv _⟩), ?_,
    fun z => congrArg b (Prod.ext rfl hj0), fun z s => ⟨j s, ?_, rfl⟩⟩
  · obtain ⟨O₁, hO₁, hO₁'⟩ := isOpen_induced_iff.1 hbo
    obtain ⟨O₂, hO₂, hO₂'⟩ := hb.isInducing.isOpen_iff.1 hJ.isOpen_range
    refine isOpen_induced_iff.2 ⟨O₁ ∩ O₂, hO₁.inter hO₂, ?_⟩
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ := (Set.ext_iff.1 hO₁' ⟨x, hx⟩).1 h1
      obtain ⟨w, rfl⟩ := (Set.ext_iff.1 hO₂' z).1 h2
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(Set.ext_iff.1 hO₁' ⟨b (J w), hx⟩).2 (mem_range_self (J w)),
        (Set.ext_iff.1 hO₂' (J w)).2 (mem_range_self w)⟩
  · rw [← hj0]
    exact hj.injective.eq_iff.trans (by rw [hj0])

variable [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] {S : Set X}

/-- **A smooth level band at a point of the trace**: an embedded product of the circle, a collar
parameter and a height, with a smooth function of the height alone. -/
theorem exists_level_band (hS : IsSmoothTwoSidedSurface S) {y : X} (hy : y ∈ S)
    (hyB : y ∈ manifoldBoundary 3 X) :
    ∃ (Φ : C(Circle × (Ico (0 : ℝ) 1 × ℝ), X)) (σ : X → ℝ) (φ : ℝ → ℝ), IsOpenEmbedding Φ ∧
      Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ σ (range Φ) ∧
      (∀ p, σ (Φ p) = φ p.2.2 ∧ φ p.2.2 ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ p, Φ p ∈ manifoldBoundary 3 X ↔ (p.2.1 : ℝ) = 0) ∧ (∀ p, Φ p ∈ S ↔ p.2.2 = 0) ∧
      Φ (1, (⟨0, le_rfl, one_pos⟩, 0)) = y := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS.1.isCompact
  obtain ⟨κ, _, ⟨C⟩⟩ := hS.isTopologicalManifoldWithBoundary.nonempty_circleBoundary
  obtain ⟨i, z₀, hz₀⟩ : ∃ i, (⟨y, hy⟩ : S) ∈ range (C.circle i) :=
    mem_iUnion.1 (C.iUnion_circle.ge ((hS.mem_boundary_iff ⟨y, hy⟩).2 hyB))
  obtain ⟨hScl, U, f, hU, hf, hSf, hreg⟩ := id hS
  obtain ⟨ε, r, c, hε, hc, hcU, -, -, hrc, hc0, hcb⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood_of_isCompact hScl.isCompact hU hf hSf hreg
  let θ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hθ0 : θ 0 = ⟨0, by simp⟩ :=
    Subtype.ext (by simp [θ, orderIsoIooNegOneOne, Set.codRestrict])
  let g : C(Circle, S) := (C.circle i).comp ⟨fun z => z₀ * z, by fun_prop⟩
  have hgi : Injective g := fun a b h => mul_left_cancel (C.circle_injective i h)
  have hgr : range g = range (C.circle i) := by
    refine Subset.antisymm (range_subset_iff.2 fun z => mem_range_self _) ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z₀⁻¹ * z, congrArg (C.circle i) (mul_inv_cancel_left z₀ z)⟩
  have hgB : ∀ z, g z ∈ manifoldBoundary 2 S := fun z =>
    C.iUnion_circle.le (mem_iUnion.2 ⟨i, hgr.le (mem_range_self z)⟩)
  -- the collar of the circle in the surface
  obtain ⟨W, k, -, hgW, hk, hk0, hkB, -⟩ := hS.isTopologicalManifoldWithBoundary.exists_collar
    (isCompact_range g.continuous)
  let j : Circle → W := fun z => ⟨⟨g z, hgB z⟩, hgW _ (mem_range_self z)⟩
  have hjc : Continuous j := by fun_prop
  have hj : IsOpenEmbedding j := by
    refine ⟨(hjc.isClosedEmbedding fun a b h =>
      hgi (congrArg (fun w : W => (w.1 : S)) h)).isEmbedding, ?_⟩
    -- the other circles are closed
    let O : Set S := (⋃ l ∈ Finset.univ.erase i, range (C.circle l))ᶜ
    have hO : IsOpen O := (isClosed_biUnion_finset fun l _ =>
      (isCompact_range (C.circle l).continuous).isClosed).isOpen_compl
    convert hO.preimage (continuous_subtype_val.comp continuous_subtype_val)
    ext w
    constructor
    · rintro ⟨z, rfl⟩ h
      obtain ⟨l, hl, hgl⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (C.disjoint_circle (Finset.mem_erase.1 hl).1) hgl
        (hgr.le (mem_range_self z))
    · intro hw
      obtain ⟨l, hl⟩ := mem_iUnion.1 (C.iUnion_circle.ge w.1.2)
      obtain rfl : l = i := by_contra fun hne =>
        hw (mem_iUnion₂.2 ⟨l, Finset.mem_erase.2 ⟨hne, Finset.mem_univ l⟩, hl⟩)
      obtain ⟨z, hz⟩ := hgr.ge hl
      exact ⟨z, Subtype.ext (Subtype.ext hz)⟩
  let Ψ : Circle × (Ico (0 : ℝ) 1 × ℝ) → S × Ioo (-1 : ℝ) 1 :=
    Prod.map (fun q : Circle × Ico (0 : ℝ) 1 => k (j q.1, q.2)) θ ∘
      (Homeomorph.prodAssoc _ _ _).symm
  have hΨ : IsOpenEmbedding Ψ :=
    ((hk.comp (hj.prodMap IsOpenEmbedding.id)).prodMap θ.isOpenEmbedding).comp
      (Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding
  have hft : ∀ s t, f (c (s, t)) = ε * t := fun s t => (hrc s t).2
  refine ⟨⟨c ∘ Ψ, hc.continuous.comp hΨ.continuous⟩, fun x => f x / ε, fun t => θ t,
    hc.comp hΨ, by fun_prop, fun a b h => (orderIsoIooNegOneOne ℝ).strictMono h,
    congrArg Subtype.val hθ0, ?_, fun p => ⟨?_, (θ p.2.2).2⟩, fun p => ?_, fun p => ?_, ?_⟩
  · refine ((hf.mono ((range_comp_subset_range Ψ c).trans hcU)).smul
      (contMDiffOn_const (c := ε⁻¹))).congr fun x _ => ?_
    simp [div_eq_mul_inv]
  · show f (c (Ψ p)) / ε = _
    rw [show c (Ψ p) = c ((Ψ p).1, (Ψ p).2) from rfl, hft, mul_div_cancel_left₀ _ hε.ne']
    rfl
  · show c ((Ψ p).1, (Ψ p).2) ∈ _ ↔ _
    rw [Canon.manifoldBoundary_eq_boundary, hcb, ← Canon.manifoldBoundary_eq_boundary,
      ← hS.mem_boundary_iff]
    exact ⟨fun h => hkB _ h, fun h => by
      show k (j p.1, p.2.1) ∈ _
      rw [show p.2.1 = ⟨0, le_rfl, one_pos⟩ from Subtype.ext h, hk0]
      exact hgB p.1⟩
  · show c ((Ψ p).1, (Ψ p).2) ∈ S ↔ _
    constructor
    · intro h
      have h0 : f (c ((Ψ p).1, (Ψ p).2)) = 0 := (hSf.le h).2
      rw [hft, mul_eq_zero, or_iff_right hε.ne'] at h0
      exact θ.injective (Subtype.ext (h0.trans (congrArg Subtype.val hθ0).symm))
    · intro h
      rw [show (Ψ p).2 = θ p.2.2 from rfl, h, hθ0, hc0]
      exact (Ψ p).1.2
  · show c (k (j 1, (⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1)), θ 0) = y
    rw [hθ0, hc0, hk0]
    show ((C.circle i (z₀ * 1)) : X) = y
    rw [mul_one, hz₀]

/-- **A band through a point of the trace**, which the surface meets in the core only. -/
theorem exists_boundary_band (hS : IsSmoothTwoSidedSurface S) {y : X} (hy : y ∈ S)
    (hyB : y ∈ manifoldBoundary 3 X) :
    ∃ b : C(Circle × ℝ, X), IsEmbedding b ∧ range b ⊆ manifoldBoundary 3 X ∧
      IsOpen (Subtype.val ⁻¹' range b : Set (manifoldBoundary 3 X)) ∧ b (1, 0) = y ∧
      ∀ z, b z ∈ S ↔ z.2 = 0 := by
  obtain ⟨Φ, σ, φ, hΦ, -, -, -, -, -, hB, hS', hy'⟩ := exists_level_band hS hy hyB
  let ι : Circle × ℝ → Circle × (Ico (0 : ℝ) 1 × ℝ) := fun z => (z.1, (⟨0, le_rfl, one_pos⟩, z.2))
  have hι : IsEmbedding ι := .of_leftInverse (f := fun p => (p.1, p.2.2)) (fun _ => rfl)
    (by fun_prop) (by fun_prop)
  refine ⟨Φ.comp ⟨ι, hι.continuous⟩, hΦ.isEmbedding.comp hι,
    range_subset_iff.2 fun z => (hB _).2 rfl, ?_, hy', fun z => hS' (ι z)⟩
  convert hΦ.isOpen_range.preimage continuous_subtype_val using 1
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨z, rfl⟩
    exact mem_range_self _
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, p.2.2), congrArg Φ (Prod.ext rfl (Prod.ext (Subtype.ext ((hB p).1 hx).symm) rfl))⟩

end AnnulusLemma
