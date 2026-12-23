/-
The sutured manifold of a decomposition does not depend on the band.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Decomposition
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BandUniqueness.Bands
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.Transfer

/-!
# Uniqueness of decompositions

Two decompositions of a sutured manifold without tori along one decomposing surface are
identified with the same cut.  An isotopy of the boundary of the cut carries the rings of the one
onto those of the other and keeps the two parts; inserted into a collar, it corrects the
identification to a homeomorphism that carries annuli, `R₊` and `R₋` onto the same parts and is
still an orientation preserving local diffeomorphism somewhere in every component.

## Main results

* `Sutured.DecomposingSurface.exists_homeomorph_of_isDecomposition`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open BandUniqueness

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}

namespace BandUniqueness

variable {S : DecomposingSurface γ} {γ' : SuturedManifold o'}

omit [CompactSpace M] [T2Space M] [CompactSpace M'] [T2Space M'] in
/-- Off the boundary the map of a decomposition is an orientation preserving local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_and_preservesAt {h : M' → M}
    (hs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ h ((𝓡∂ 3).interior M'))
    (hpos : ∀ q ∈ (𝓡∂ 3).interior M', ∀ v, IsPositiveFrame o' q v →
      IsPositiveFrame o (h q) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) h q (v k))
    {q : M'} (hq : (𝓡∂ 3).IsInteriorPoint q) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ h q ∧ o'.PreservesAt o h q := by
  have ho := preservesAt_of_isPositiveFrame (hpos q hq)
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hq ?_ ?_, ho⟩
  · filter_upwards [((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hq] with y hy
    exact hs.contMDiffAt (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hy)
  · obtain ⟨A, hA, -⟩ := ho
    exact (funext hA : ⇑A = _) ▸ A.bijective

namespace Picture

variable (p : Picture S γ')

theorem signPart_diff_rings {R : Rings (Subtype.val ⁻¹' S.bandCore : Set S.cutBoundary) S.signPart}
    (hR : Subtype.val '' R.rings = S.bandCore ∪ range p.band) (σ : ℤˣ) :
    S.signPart σ \ R.rings = Subtype.val ⁻¹' (S.part σ \ (S.bandCore ∪ range p.band)) := by
  rw [← hR]
  ext y
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨h.1, fun h' => hy (Subtype.val_injective.mem_set_image.1 h')⟩
  · rintro ⟨h, hy⟩
    refine ⟨⟨h, fun h' => hy (hR.superset (Or.inl h'))⟩, fun h' => hy (mem_image_of_mem _ h')⟩

theorem preimage_image_sideR (hT : γ.tori = ∅)
    {R : Rings (Subtype.val ⁻¹' S.bandCore : Set S.cutBoundary) S.signPart}
    (hR : Subtype.val '' R.rings = S.bandCore ∪ range p.band) (σ : ℤˣ) :
    (Subtype.val ⁻¹' (p.toFun '' γ'.sideR σ) : Set S.cutBoundary) =
      closure (S.signPart σ \ R.rings) := by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, p.image_sideR hT,
    p.signPart_diff_rings hR, image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_left.2 (sdiff_subset.trans (S.part_subset_cutBoundary σ))]

end Picture

end BandUniqueness

namespace DecomposingSurface

variable {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₂]
  [IsManifold (𝓡∂ 3) ∞ M₂] [CompactSpace M₂] [T2Space M₂]
  {o₂ : Manifold.Orientation (𝓡∂ 3) M₂} {γ' : SuturedManifold o'} {γ₂ : SuturedManifold o₂}

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- **The sutured manifold of a decomposition does not depend on the band.**  Two decompositions
along one surface are homeomorphic by a map that carries annuli, `R₊` and `R₋` onto the same parts
and is an orientation preserving local diffeomorphism at a point of every component. -/
theorem exists_homeomorph_of_isDecomposition (S : DecomposingSurface γ) (hT : γ.tori = ∅)
    (h : S.IsDecomposition γ') (h₂ : S.IsDecomposition γ₂) :
    ∃ F : M' ≃ₜ M₂, F '' γ'.annuli = γ₂.annuli ∧ F '' γ'.rPlus = γ₂.rPlus ∧
      F '' γ'.rMinus = γ₂.rMinus ∧
      ∀ x : M', ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y ∧
        IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F y ∧ o'.PreservesAt o₂ F y := by
  obtain ⟨p, hps, hpp⟩ := exists_picture h
  obtain ⟨q, hqs, hqp⟩ := exists_picture h₂
  obtain ⟨R, hR⟩ := p.exists_rings hT
  obtain ⟨R', hR'⟩ := q.exists_rings hT
  have hbp := image_boundary_eq p.isEmbedding p.range_eq
  have hbq := image_boundary_eq q.isEmbedding q.range_eq
  have : CompactSpace ((𝓡∂ 3).boundary M') := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M') (n := ∞) (by simp)).isCompact
  have : CompactSpace ((𝓡∂ 3).boundary M₂) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M₂) (n := ∞) (by simp)).isCompact
  have : CompactSpace S.cutBoundary := p.boundaryHomeomorph.compactSpace
  have : LocallyConnectedSpace M' := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M'
  -- the isotopy of the boundary of the cut
  obtain ⟨G, hGc, hG0, hG1, hGσ⟩ := R.exists_isotopy
    (S.isCompact_bandCore.isClosed.preimage continuous_subtype_val) Picture.disjoint_signPart R'
  have hside : ∀ σ, G 1 '' (S.signPart σ \ R.rings) = S.signPart σ \ R'.rings := by
    intro σ
    refine subset_antisymm (image_subset_iff.2 fun y hy => ⟨hGσ σ y hy.1 hy.2, fun hy' => ?_⟩)
      fun z hz => ?_
    · obtain ⟨w, hw, hwy⟩ := hG1.superset hy'
      exact hy.2 ((G 1).injective hwy ▸ hw)
    · obtain ⟨y, rfl⟩ := (G 1).surjective z
      have hyR : y ∉ R.rings := fun hy => hz.2 (hG1.subset (mem_image_of_mem _ hy))
      have hyZ : (y : M) ∉ S.bandCore := fun hy => hyR (R.cover hy)
      obtain ⟨τ, hτ⟩ := (S.cutBoundary_cover hT y.2).resolve_left hyZ
      by_cases hτσ : τ = σ
      · exact ⟨y, ⟨⟨hτσ ▸ hτ, hyZ⟩, hyR⟩, rfl⟩
      · refine absurd hz.1 fun hzσ => ?_
        have hm := hGσ τ y ⟨hτ, hyZ⟩ hyR
        rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
        exacts [hτσ rfl, disjoint_left.1 Picture.disjoint_signPart hzσ hm,
          disjoint_left.1 Picture.disjoint_signPart hm hzσ, hτσ rfl]
  -- the identification with the same cut
  let F₀ : M' ≃ₜ M₂ := (p.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (p.range_eq.trans q.range_eq.symm))).trans
      q.isEmbedding.toHomeomorph.symm
  have hF₀ : ∀ x, q.toFun (F₀ x) = p.toFun x := fun x =>
    congrArg Subtype.val (q.isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr (p.range_eq.trans q.range_eq.symm) (p.isEmbedding.toHomeomorph x)))
  have hF₀b : ∀ x, F₀ x ∈ (𝓡∂ 3).boundary M₂ ↔ x ∈ (𝓡∂ 3).boundary M' := fun x => by
    rw [← q.isEmbedding.injective.mem_set_image, hbq, hF₀, ← hbp,
      p.isEmbedding.injective.mem_set_image]
  let G' : unitInterval → (𝓡∂ 3).boundary M' → (𝓡∂ 3).boundary M₂ := fun s b =>
    q.boundaryHomeomorph.symm (G s (p.boundaryHomeomorph b))
  have hG' : ∀ s b, q.toFun (G' s b) = G s (p.boundaryHomeomorph b) := fun s b =>
    congrArg Subtype.val (q.boundaryHomeomorph.apply_symm_apply (G s (p.boundaryHomeomorph b)))
  obtain ⟨c, hc, hc0⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M' → M',
      IsOpenEmbedding c ∧ ∀ b, c (halfLineMk 0, b) = b := by
    obtain ⟨c, -, h₁, h₂, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M')
    exact ⟨c, h₁, h₂⟩
  obtain ⟨c', hc', hc0'⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M₂ → M₂,
      IsOpenEmbedding c ∧ ∀ b, c (halfLineMk 0, b) = b := by
    obtain ⟨c, -, h₁, h₂, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M₂)
    exact ⟨c, h₁, h₂⟩
  -- a point to be kept in every component
  have hpt : ∀ x : M', ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y := fun x => by
    obtain ⟨y, hyi, hy⟩ := (ModelWithCorners.dense_interior (I := 𝓡∂ 3) (M := M')).exists_mem_open
      isOpen_connectedComponent ⟨x, mem_connectedComponent⟩
    exact ⟨y, hy, hyi⟩
  choose y hyc hyi using hpt
  obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover (fun x : M' => connectedComponent x)
    (fun x => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  have hnb : ∀ x, y x ∉ (𝓡∂ 3).boundary M' := fun x h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (y x)).1 (hyi x) h
  set K : Set M' := y '' ↑T
  have hK : IsCompact K := (T.finite_toSet.image y).isCompact
  obtain ⟨δ, hδ, hKδ⟩ := Manifold.exists_pos_disjoint_image_halfLineCoord_le hc.continuous
    hc.injective hK fun b ⟨x, _, he⟩ => hnb x (by rw [he, hc0]; exact b.2)
  obtain ⟨δ', hδ', hKδ'⟩ := Manifold.exists_pos_disjoint_image_halfLineCoord_le hc'.continuous
    hc'.injective (hK.image F₀.continuous) fun b ⟨_, ⟨x, _, rfl⟩, he⟩ =>
      hnb x ((hF₀b _).1 (by rw [he, hc0']; exact b.2))
  set ε : ℝ := min δ δ' / 3
  have hε : 0 < ε := div_pos (lt_min hδ hδ') (by norm_num)
  have hεd : 3 * ε ≤ δ ∧ 3 * ε ≤ δ' := by
    constructor <;> linarith [min_le_left δ δ', min_le_right δ δ',
      show 3 * ε = min δ δ' by simp only [ε]; ring]
  obtain ⟨F, hFc, hFout⟩ := Manifold.exists_homeomorph_collarInsertion hc hc' F₀ G'
    (q.boundaryHomeomorph.symm.continuous.comp
      (hGc.comp (continuous_fst.prodMk (p.boundaryHomeomorph.continuous.comp continuous_snd))))
    (fun s => q.boundaryHomeomorph.symm.bijective.comp
      ((G s).bijective.comp p.boundaryHomeomorph.bijective))
    (fun b => q.isEmbedding.injective (by
      rw [hF₀, hc0, hc0', hG', hG0]
      rfl)) hε
  have hF : ∀ b : (𝓡∂ 3).boundary M', F b = G' 1 b := fun b => by
    have hb := hFc (halfLineMk 0, b) (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith)
    rwa [hc0 b, hc0' (G' 1 b)] at hb
  -- parts of the boundary are carried as the isotopy carries their images
  have himg : ∀ {A : Set M'} {A' : Set M₂}, A ⊆ (𝓡∂ 3).boundary M' → A' ⊆ (𝓡∂ 3).boundary M₂ →
      G 1 '' (Subtype.val ⁻¹' (p.toFun '' A)) = Subtype.val ⁻¹' (q.toFun '' A') →
      F '' A = A' := by
    intro A A' hA hA' he
    refine subset_antisymm (image_subset_iff.2 fun a ha => ?_) fun z hz => ?_
    · rw [mem_preimage, ← q.isEmbedding.injective.mem_set_image, hF ⟨a, hA ha⟩, hG']
      exact he.subset (mem_image_of_mem _ (mem_image_of_mem p.toFun ha))
    · obtain ⟨v, ⟨a, ha, hav⟩, hv⟩ := he.superset
        (show q.boundaryHomeomorph ⟨z, hA' hz⟩ ∈ Subtype.val ⁻¹' (q.toFun '' A') from
          mem_image_of_mem q.toFun hz)
      refine ⟨a, ha, q.isEmbedding.injective ?_⟩
      rw [hF ⟨a, hA ha⟩, hG',
        show p.boundaryHomeomorph ⟨a, hA ha⟩ = v from Subtype.ext hav, hv]
      rfl
  have hRσ : ∀ σ, F '' γ'.sideR σ = γ₂.sideR σ := fun σ =>
    himg (γ'.sideR_subset_boundary σ) (γ₂.sideR_subset_boundary σ) <| by
      rw [p.preimage_image_sideR hT hR, q.preimage_image_sideR hT hR', (G 1).image_closure, hside]
  have hA : F '' γ'.annuli = γ₂.annuli := by
    refine himg SuturedManifold.annuli_subset_boundary SuturedManifold.annuli_subset_boundary ?_
    have hp : p.toFun '' γ'.annuli = Subtype.val '' R.rings := by
      rw [hR, ← p.image_annuli hT, p.tori_eq_empty hT, union_empty]
    have hq : q.toFun '' γ₂.annuli = Subtype.val '' R'.rings := by
      rw [hR', ← q.image_annuli hT, q.tori_eq_empty hT, union_empty]
    rw [hp, hq, preimage_image_eq _ Subtype.val_injective,
      preimage_image_eq _ Subtype.val_injective, hG1]
  refine ⟨F, hA, by simpa only [SuturedManifold.sideR_one] using hRσ 1,
    by simpa only [SuturedManifold.sideR_neg_one] using hRσ (-1), fun x => ?_⟩
  obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (hTcov (mem_univ x))
  refine ⟨y x₀, connectedComponent_eq hx ▸ hyc x₀, hyi x₀, ?_⟩
  -- near the kept point nothing has moved
  have hev : F =ᶠ[𝓝 (y x₀)] F₀ := by
    have hy : y x₀ ∈ K := mem_image_of_mem y hx₀
    have h1 : y x₀ ∉ c '' {r | halfLineCoord r.1 ≤ 3 * ε} := fun ⟨r, hr, he⟩ =>
      disjoint_left.1 hKδ hy ⟨r, le_trans (show halfLineCoord r.1 ≤ _ from hr) hεd.1, he⟩
    have h2 : F₀ (y x₀) ∉ c' '' {r | halfLineCoord r.1 ≤ 3 * ε} := fun ⟨r, hr, he⟩ =>
      disjoint_left.1 hKδ' (mem_image_of_mem F₀ hy)
        ⟨r, le_trans (show halfLineCoord r.1 ≤ _ from hr) hεd.2, he⟩
    filter_upwards [(isClosed_image_halfLineCoord_le hc.continuous _).isOpen_compl.mem_nhds h1,
      ((isClosed_image_halfLineCoord_le hc'.continuous _).preimage
        F₀.continuous).isOpen_compl.mem_nhds h2] with z hz1 hz2
    exact hFout z hz1 hz2
  have hi₂ : (𝓡∂ 3).IsInteriorPoint (F₀ (y x₀)) :=
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => hnb x₀ ((hF₀b _).1 h)
  obtain ⟨hdp, hop⟩ := isLocalDiffeomorphAt_and_preservesAt hps hpp (hyi x₀)
  obtain ⟨hdq, hoq⟩ := isLocalDiffeomorphAt_and_preservesAt hqs hqp hi₂
  have hcomp : q.toFun ∘ F₀ = p.toFun := funext hF₀
  have hd₀ : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F₀ (y x₀) :=
    Manifold.isLocalDiffeomorphAt_of_comp_left q.isEmbedding.injective hdq (hcomp.symm ▸ hdp)
  exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd₀ hev.symm,
    (Manifold.Orientation.PreservesAt.of_comp_left hoq (hcomp.symm ▸ hop)
      (hdq.mdifferentiableAt (by simp)) (hd₀.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        hev.symm⟩

end DecomposingSurface

end Sutured
