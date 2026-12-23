/-
Manifolds cut along finitely many bands of injective tori.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Hyperbolic
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.TorusSeparation
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Family
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOrientable

/-!
# Bands of injective tori

Finitely many disjoint bicollars of tori that are injective on fundamental groups cut a manifold
along their open bands of heights in `(-1, 1)`.  No smoothness is asked, so that the picture
passes to the sides of the tori.  The bands together are one collar, and the lemmas on the pieces
beside a collar give that the components of the cut manifold are orientable, irreducible
manifolds bounded by the ends of the bands and the boundary of the whole.

## Main definitions

* `Manifold3.CyclicSurgery.bandTorus`, `Manifold3.CyclicSurgery.IsTorusBands`,
  `Manifold3.CyclicSurgery.bandCut`

## Main results

* `Manifold3.CyclicSurgery.IsTorusBands.isIrreducible_piece`,
  `Manifold3.CyclicSurgery.IsTorusBands.exists_orientedStructure_piece`
* `Manifold3.CyclicSurgery.isToralPiece_of_boundaryTori`
* `Manifold3.CyclicSurgery.exists_isTorusBands_isGeomAtoroidal`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff
open NormalSurfaces NormalSurfaces.TorusUniqueness

namespace Manifold3.CyclicSurgery

variable {M : Type} [TopologicalSpace M]

/-- A level of a collar of a torus. -/
def bandTorus {e : (Circle × Circle) × ℝ → M} (he : IsOpenEmbedding e) (t : ℝ) :
    C(Circle × Circle, M) :=
  ⟨fun x => e (x, t), he.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- All levels of a collar are injective on fundamental groups when one is. -/
theorem injective_map_bandTorus {e : (Circle × Circle) × ℝ → M} (he : IsOpenEmbedding e) {s : ℝ}
    (h : ∀ x, Injective (FundamentalGroup.map (bandTorus he s) x)) (t : ℝ) (x : Circle × Circle) :
    Injective (FundamentalGroup.map (bandTorus he t) x) :=
  Canon.fundamentalGroup_map_injective_of_homotopic
    ⟨{ toFun := fun q => e (q.2, (1 - (q.1 : ℝ)) * s + (q.1 : ℝ) * t)
       continuous_toFun := he.continuous.comp (by fun_prop)
       map_zero_left := fun y => by simp [bandTorus]
       map_one_left := fun y => by simp [bandTorus] }⟩ (h x)

/-- Disjoint bicollars of tori, the middles injective on fundamental groups. -/
structure IsTorusBands {ι : Type} (b : ι → (Circle × Circle) × ℝ → M) : Prop where
  isOpenEmbedding : ∀ i, IsOpenEmbedding (b i)
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (b i)) (range (b j))
  injective : ∀ i x, Injective (FundamentalGroup.map (bandTorus (isOpenEmbedding i) 0) x)

/-- The space cut along the open bands of heights in `(-1, 1)`. -/
def bandCut {ι : Type} (b : ι → (Circle × Circle) × ℝ → M) : Set M :=
  (⋃ i, b i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ

/-- The two ends of all bands. -/
def bandEnds {ι : Type} (b : ι → (Circle × Circle) × ℝ → M) : Set M :=
  ⋃ i, b i '' {p | p.2 = 1 ∨ p.2 = -1}

namespace IsTorusBands

variable {ι : Type} {b : ι → (Circle × Circle) × ℝ → M} (hb : IsTorusBands b)

include hb

/-- A point of two bands is the same point of the same band. -/
theorem eq_of_apply_eq {i j : ι} {p q : (Circle × Circle) × ℝ} (h : b i p = b j q) :
    i = j ∧ p = q := by
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (hb.pairwise_disjoint hij) ⟨p, rfl⟩ ⟨q, h.symm⟩
  exact ⟨rfl, (hb.isOpenEmbedding i).injective h⟩

/-- The points of a band in the cut space are those off the open band. -/
theorem apply_mem_bandCut_iff {i : ι} {p : (Circle × Circle) × ℝ} :
    b i p ∈ bandCut b ↔ p.2 ∉ Ioo (-1 : ℝ) 1 := by
  simp only [bandCut, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and, mem_ofPred_eq]
  refine ⟨fun h hp => h i p hp rfl, fun h j q hq hqp => ?_⟩
  exact h ((hb.eq_of_apply_eq hqp).2 ▸ hq)

/-- The bands are one collar of the union of the middles. -/
theorem exists_collar [Finite ι] [T2Space M] : ∃ (S : Set M) (c : ↥S × ℝ → M), IsCompact S ∧
    Canon.manifoldInterior 2 S = univ ∧ IsOpenEmbedding c ∧
    (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = bandCut b ∧
      c '' {p | p.2 = 1 ∨ p.2 = -1} = bandEnds b := by
  let S : Set M := ⋃ i, range fun k => b i (k, 0)
  let f : (Σ _ : ι, Circle × Circle) → S := fun a =>
    ⟨b a.1 (a.2, 0), mem_iUnion.2 ⟨a.1, mem_range_self a.2⟩⟩
  have hfi : Injective f := fun a a' h => by
    obtain ⟨h1, h2⟩ := hb.eq_of_apply_eq (congrArg Subtype.val h)
    exact Sigma.ext h1 (heq_of_eq (congrArg Prod.fst h2))
  have hfs : Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨i, k, rfl⟩ := mem_iUnion.1 hy
    exact ⟨⟨i, k⟩, rfl⟩
  have hfc : Continuous f := (continuous_sigma fun i => (hb.isOpenEmbedding i).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  let φ : (Σ _ : ι, Circle × Circle) ≃ₜ S :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  let g : (Σ _ : ι, (Circle × Circle) × ℝ) → M := fun a => b a.1 a.2
  have hg : IsOpenEmbedding g := .of_continuous_injective_isOpenMap
    (continuous_sigma fun i => (hb.isOpenEmbedding i).continuous)
    (fun x y h => by
      obtain ⟨h1, h2⟩ := hb.eq_of_apply_eq (i := x.1) (j := y.1) h
      exact Sigma.ext h1 (heq_of_eq h2))
    (isOpenMap_sigma.2 fun i => (hb.isOpenEmbedding i).isOpenMap)
  let c : ↥S × ℝ → M :=
    g ∘ ((φ.symm.prodCongr (Homeomorph.refl ℝ)).trans Homeomorph.sigmaProdDistrib)
  have hcd : ∀ (i : ι) k t, c (φ ⟨i, k⟩, t) = b i (k, t) := fun i k t => by
    simp [c, g, Homeomorph.sigmaProdDistrib]
  have himg : ∀ A : Set ℝ, c '' {p | p.2 ∈ A} = ⋃ i, b i '' {p | p.2 ∈ A} := fun A => by
    ext y
    simp only [mem_image, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective x
      exact ⟨i, (k, t), ht, (hcd i k t).symm⟩
    · rintro ⟨i, ⟨k, t⟩, ht, rfl⟩
      exact ⟨(φ ⟨i, k⟩, t), ht, hcd i k t⟩
  refine ⟨S, c, ?_, ?_, hg.comp (Homeomorph.isOpenEmbedding _),
    congrArg compl (himg (Ioo (-1) 1)), himg {1, -1}⟩
  · exact isCompact_iUnion fun i => isCompact_range
      ((hb.isOpenEmbedding i).continuous.comp (continuous_id.prodMk continuous_const))
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective y
    have hj : IsOpenEmbedding fun k => φ ⟨i, k⟩ :=
      φ.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
    obtain ⟨ψ, hψ⟩ := TopManifold.exists_chart_circle_prod_circle k
    refine ⟨(hj.toOpenPartialHomeomorph _).symm.trans ψ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    show (hj.toOpenPartialHomeomorph _).symm (φ ⟨i, k⟩) ∈ ψ.source
    rw [hj.toOpenPartialHomeomorph_left_inv]
    exact hψ

variable [Finite ι] [T2Space M]

/-- A piece is closed. -/
theorem isClosed_piece {x : M} (hx : x ∈ bandCut b) :
    IsClosed (connectedComponentIn (bandCut b) x) := by
  obtain ⟨S, c, -, -, hc, hcut, -⟩ := hb.exists_collar
  rw [← hcut] at hx ⊢
  exact TorusUniqueness.isClosed_piece hc hx

variable [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Off the ends a piece is a neighbourhood. -/
theorem mem_nhds_piece {x z : M} (hx : x ∈ bandCut b)
    (hz : z ∈ connectedComponentIn (bandCut b) x) (hze : z ∉ bandEnds b) :
    connectedComponentIn (bandCut b) x ∈ 𝓝 z := by
  obtain ⟨S, c, hS, -, hc, hcut, hends⟩ := hb.exists_collar
  rw [← hcut] at hx hz ⊢
  exact TorusUniqueness.mem_nhds_piece hS hc hx hz (hends.symm ▸ hze)

/-- **The boundary of a piece** consists of the ends and the boundary of the whole in it. -/
theorem boundary_piece {x : M} (hx : x ∈ bandCut b) :
    Canon.manifoldBoundary 3 ↥(connectedComponentIn (bandCut b) x) =
      Subtype.val ⁻¹' (bandEnds b ∪ (𝓡∂ 3).boundary M) := by
  obtain ⟨S, c, hS, -, hc, hcut, hends⟩ := hb.exists_collar
  rw [← hcut] at hx
  have h := TorusUniqueness.manifoldBoundary_piece hS hc hx
  rw [hcut, hends] at h
  exact h

/-- **Pieces are irreducible** with the manifold: the ends lie in no balls, being injective. -/
theorem isIrreducible_piece (hirr : Canon.IsIrreducible M) {x : M} (hx : x ∈ bandCut b) :
    Canon.IsIrreducible ↥(connectedComponentIn (bandCut b) x) := by
  obtain ⟨S, c, hS, hsurf, hc, hcut, hends⟩ := hb.exists_collar
  rw [← hcut] at hx ⊢
  refine TorusUniqueness.isIrreducible_piece hS hc hx hsurf hirr fun z hz f hf hsub => ?_
  rw [hends] at hz hsub
  obtain ⟨i, ⟨k, σ⟩, hσ, rfl⟩ := mem_iUnion.1 hz
  refine not_range_subset_ball (injective_map_bandTorus _ (hb.injective i) σ) hf
    ((isPreconnected_range (bandTorus (hb.isOpenEmbedding i) σ).continuous
      ).subset_connectedComponentIn ⟨k, rfl⟩ ?_ |>.trans hsub)
  rintro _ ⟨k', rfl⟩
  exact mem_iUnion.2 ⟨i, (k', σ), hσ, rfl⟩

/-- **Pieces are oriented manifolds**: a piece has a smooth structure in which it is orientable
when the manifold is. -/
theorem exists_orientedStructure_piece [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) {x : M} (hx : x ∈ bandCut b) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥(connectedComponentIn (bandCut b) x))
      (_ : IsManifold (𝓡∂ 3) ∞ ↥(connectedComponentIn (bandCut b) x)),
      Manifold.IsOrientableB (𝓡∂ 3) ↥(connectedComponentIn (bandCut b) x) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨S, c, hS, hsurf, hc, hcut, -⟩ := hb.exists_collar
  rw [← hcut] at hx ⊢
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.ofOther
      (isTopologicalManifoldWithBoundary_piece hS hc hx hsurf))
  let := cs
  have : IsManifold (𝓡∂ 3) 1 ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) :=
    IsManifold.of_le (n := ∞) (by simp)
  exact ⟨cs, hsm, (manifold3IsOrientable_piece hS hc hx hsurf
    (IsOrientableManifold.of_isOrientable hor)).isOrientable⟩

end IsTorusBands

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M]

/-- An irreducible manifold bounded by injective tori is a toral piece. -/
theorem isToralPiece_of_boundaryTori (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) {k : ℕ} [NeZero k] (T : BoundaryTori M k)
    (hinj : ∀ l x, Injective
      (FundamentalGroup.map ⟨T.torus l, (T.isEmbedding l).continuous⟩ x)) :
    IsToralPiece M := by
  have hbd : TopManifold.boundary 3 M = ⋃ l, range (T.torus l) := by
    rw [TopManifold.boundary_eq_modelBoundary, T.iUnion_range]
  refine isToralPiece_of_hasToroidalBoundary hor hirr (hasToroidalBoundary_of_forall_component
      TopManifold.IsTopologicalManifold.of_chartedSpace
      fun y hy => nonempty_component_homeomorph_torus T hy)
    ⟨T.torus 0 (1, 1), hbd.superset (mem_iUnion.2 ⟨0, mem_range_self _⟩)⟩ ?_
  refine isPi1Injective_of_forall_isClopen fun y hy => ?_
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hbd.subset hy)
  refine ⟨range (T.torus l), (subset_iUnion (fun l => range (T.torus l)) l).trans hbd.superset,
    ⟨(isCompact_range (T.isEmbedding l).continuous).isClosed.preimage continuous_subtype_val, ?_⟩,
    hl, Canon.isPi1Injective_range (T.isEmbedding l) fun a γ hγ => Path.Homotopic.Quotient.eq.1
      ((Canon.fundamentalGroup_map_injective_iff ⟨T.torus l, (T.isEmbedding l).continuous⟩ a).1
        (hinj l a) _ (Path.Homotopic.Quotient.eq.2 hγ))⟩
  convert ((toFinite {l' | l' ≠ l}).isClosed_biUnion fun l' _ =>
    (isCompact_range (T.isEmbedding l').continuous).isClosed).isOpen_compl.preimage
      (continuous_subtype_val (p := (· ∈ TopManifold.boundary 3 M))) using 1
  ext ⟨z, hz⟩
  simp only [mem_preimage, mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists,
    not_and]
  refine ⟨fun h l' hl' h' => disjoint_left.1 (T.disjoint hl') h' h, fun h => ?_⟩
  obtain ⟨l', hl'⟩ := mem_iUnion.1 (hbd.subset hz)
  by_contra hne
  exact h l' (fun e => hne (e ▸ hl')) hl'

/-- **Bands with geometrically atoroidal pieces.** -/
theorem exists_isTorusBands_isGeomAtoroidal (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) {k : ℕ} (TM : BoundaryTori M k) :
    ∃ (ι : Type) (_ : Finite ι) (b : ι → (Circle × Circle) × ℝ → M), IsTorusBands b ∧
      ∀ x ∈ bandCut b, IsGeomAtoroidal ↥(connectedComponentIn (bandCut b) x) := by
  obtain ⟨𝒯, c, hfin, hd, hinc, hc, h0, -, hat⟩ :=
    exists_family_isGeomAtoroidal hor hirr fun y hy => by
      rw [← TopManifold.boundary_eq_modelBoundary] at hy ⊢
      exact nonempty_component_homeomorph_torus TM hy
  choose j hje hjr hji using fun T : 𝒯 => exists_map_of_isIncompressibleTorus (hinc T T.2)
  let a : ∀ T : 𝒯, Circle × Circle → ↥(⋃₀ 𝒯) := fun T x =>
    ⟨j T x, T, T.2, (hjr T).subset (mem_range_self x)⟩
  have ha : ∀ T, IsOpenEmbedding (a T) := fun T => by
    refine ⟨.of_comp ((j T).continuous.subtype_mk _) continuous_subtype_val (hje T), ?_⟩
    convert TorusFamily.isOpen_preimage_of_mem hfin hd hinc T.2 using 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (hjr T).subset (mem_range_self x)
    · intro hy
      obtain ⟨x, hx⟩ := (hjr T).superset hy
      exact ⟨x, Subtype.ext hx⟩
  let b : 𝒯 → (Circle × Circle) × ℝ → M := fun T p => c (a T p.1, p.2)
  have hb : IsTorusBands b :=
    { isOpenEmbedding := fun T => hc.comp ((ha T).prodMap IsOpenEmbedding.id)
      pairwise_disjoint := fun T T' hne => disjoint_left.2 <| by
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        have h : j T' q.1 = j T p.1 := congrArg Subtype.val (Prod.ext_iff.1 (hc.injective hq)).1
        exact disjoint_left.1 (hd T.2 T'.2 (Subtype.coe_ne_coe.2 hne))
          ((hjr T).subset (mem_range_self p.1)) (h ▸ (hjr T').subset (mem_range_self q.1))
      injective := fun T x => by
        have e : bandTorus (hc.comp ((ha T).prodMap IsOpenEmbedding.id)) 0 = j T :=
          ContinuousMap.ext fun y => h0 (a T y)
        exact e.symm ▸ hji T x }
  have : Finite 𝒯 := hfin.to_subtype
  refine ⟨𝒯, inferInstance, b, hb, fun x hx => ?_⟩
  have hcut : bandCut b = cutSet c := by
    refine congrArg compl (Set.ext fun y => ?_)
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨T, p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
    · rintro ⟨⟨⟨s, T, hT, hs⟩, t⟩, ht, rfl⟩
      obtain ⟨x, hx⟩ := (hjr ⟨T, hT⟩).superset hs
      exact ⟨⟨T, hT⟩, (x, t), ht, congrArg (fun u => c (u, t)) (Subtype.ext hx)⟩
  rw [hcut] at hx ⊢
  exact hat x hx

end Manifold3.CyclicSurgery

end
