/-
The product of a segment and a manifold with its corners straightened.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Bordism.SignatureSum
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Transitions
import Canon.Lemmas.BordismPresentation.Signature.Product.BoundaryMap
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# The straightened product of a segment and a manifold with boundary

For a manifold `F` with boundary `Y` the space `[0, 1] × F` is, away from its two edges
`{0, 1} × Y`, an oriented manifold with boundary.  A closed manifold `K` made of the two ends and
of the side (`BordismPresentation.Signature.IsProductBoundary`) gives it a collar, bent at the
edges, and with it the structure of a manifold with boundary `K`: the straightened product.
Its orientation is opposite to the product orientation, so that the bottom is `F` and the top is
`F` reversed when the boundary is oriented by the outward normal.

## Main results

* `IsProductBoundary.exists_straightened`: the straightened product, as a bordism with corners
  from the empty manifold to `K`.
-/

open Set Function Filter Topology BordismB
open Manifold (halfLineMk halfLineCoord halfLineMap)
open BordismB.ClosedOrientedManifold (empty)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]

/-- A local diffeomorphism carries neighbourhoods onto neighbourhoods. -/
theorem map_nhds_of_isLocalDiffeomorphAt {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I I' ∞ f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨Φ, hx, he⟩ := hf
  have hev : f =ᶠ[𝓝 x] Φ.toOpenPartialHomeomorph :=
    Filter.eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy => he hy
  rw [map_congr hev, Φ.toOpenPartialHomeomorph.map_nhds_eq hx]
  exact congrArg 𝓝 hev.self_of_nhds.symm

variable {m : ℕ} {Y : ClosedOrientedManifold m} (F : BordismB (empty m) Y)

/-- The boundary of a manifold with empty incoming end is its outgoing end. -/
theorem boundary_eq_range_outEnd :
    (𝓡∂ (m + 1)).boundary F.carrier = range F.outEnd := by
  rw [F.boundary_eq, Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _), Set.empty_union,
    BordismB.image_outCollar_zero]
  rfl

/-- The bent collar of the bottom crease is an open embedding. -/
theorem isOpenEmbedding_inCorner : IsOpenEmbedding (inCorner F) :=
  ((isLocalDiffeomorph_cylinderInCollar (I := 𝓡∂ (m + 1))
    (X := F.carrier)).isLocalHomeomorph.isOpenEmbedding_of_injective
      injective_cylinderInCollar).comp
    ((IsOpenEmbedding.id.prodMap F.isOpenEmbedding_outCollar).comp
      (cornerHomeomorph Y.carrier).isOpenEmbedding)

/-- The bent collar of the top crease is an open embedding. -/
theorem isOpenEmbedding_outCorner : IsOpenEmbedding (outCorner F) :=
  ((isLocalDiffeomorph_cylinderOutCollar (I := 𝓡∂ (m + 1))
    (X := F.carrier)).isLocalHomeomorph.isOpenEmbedding_of_injective
      injective_cylinderOutCollar).comp
    ((IsOpenEmbedding.id.prodMap F.isOpenEmbedding_outCollar).comp
      (cornerHomeomorph Y.carrier).isOpenEmbedding)

/-- Away from the crease the bent collar of the bottom crease is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inCorner {p : EuclideanHalfSpace 1 × (ℝ × Y.carrier)}
    (hp : ¬(halfLineCoord p.1 = 0 ∧ p.2.1 = 0)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (inCorner F) p :=
  ((isLocalDiffeomorphAt_cornerHomeomorph hp).comp ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    (EuclideanHalfSpace 1 × F.carrier)
    (IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _)
      (F.isLocalDiffeomorph_outCollar _))).comp _ _ (isLocalDiffeomorph_cylinderInCollar _)

/-- Away from the crease the bent collar of the top crease is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_outCorner {p : EuclideanHalfSpace 1 × (ℝ × Y.carrier)}
    (hp : ¬(halfLineCoord p.1 = 0 ∧ p.2.1 = 0)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (outCorner F) p :=
  ((isLocalDiffeomorphAt_cornerHomeomorph hp).comp ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    (EuclideanHalfSpace 1 × F.carrier)
    (IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _)
      (F.isLocalDiffeomorph_outCollar _))).comp _ _ (isLocalDiffeomorph_cylinderOutCollar _)

/-- The collar of the side is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sideBend (p : EuclideanHalfSpace 1 × (Icc (0 : ℝ) 1 × Y.carrier)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (sideBend F) p := by
  have hswap : IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m)))
      ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))) ∞
      (fun q : EuclideanHalfSpace 1 × (Icc (0 : ℝ) 1 × Y.carrier) =>
        (q.2.1, (q.1, q.2.2))) p := by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (Manifold.isRealCoord_halfLine.isLocalDiffeomorphAt_plane (I := 𝓡 m) (N := Y.carrier)
        (Manifold.isRealCoord_Icc (a := 0) (b := 1)) (Manifold.isRealCoord_Icc (a := 0) (b := 1))
        Manifold.isRealCoord_halfLine isOpen_univ isOpen_univ (φ := Prod.swap) (ψ := Prod.swap)
        (contDiff_snd.prodMk contDiff_fst).contDiffOn (contDiff_snd.prodMk contDiff_fst).contDiffOn
        (fun z _ hz => ⟨mem_univ _, hz.2, hz.1⟩) (fun z _ hz => ⟨mem_univ _, hz.2, hz.1⟩)
        (fun z _ _ => z.swap_swap) (fun z _ _ => z.swap_swap) (p := p) (mem_univ _))
      (Eventually.of_forall fun q => ?_)
    simp [Manifold.halfLineMk_coord]
  exact hswap.comp _ _ (IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph _)
    (F.isLocalDiffeomorph_outCollar _))

namespace IsProductBoundary

variable {F} {K : BordismB (empty m) (empty m)} {ιin ιtop : F.carrier → K.carrier}
  {ιside : Icc (0 : ℝ) 1 × Y.carrier → K.carrier} {β₀ β₁ : ℝ × Y.carrier → K.carrier}
  (h : IsProductBoundary F K ιin ιtop ιside β₀ β₁)
  {G : EuclideanHalfSpace 1 × K.carrier → Icc (0 : ℝ) 1 × F.carrier}
  (h₀ : ∀ t q, G (t, β₀ q) = inCorner F (t, q))
  (h₁ : ∀ t q, G (t, β₁ q) = outCorner F (t, q))
  (hside : ∀ t (u : Icc (0 : ℝ) 1) y, halfLineCoord t < 1 / 4 → 1 / 3 < (u : ℝ) → (u : ℝ) < 2 / 3 →
    G (t, ιside (u, y)) = sideBend F (t, (u, y)))
  (hin : ∀ t p, halfLineCoord t < 1 / 4 → p ∉ F.outCollar '' {q | halfLineCoord q.1 < 1} →
    G (t, ιin p) = cylinderInCollar F.carrier (t, p))
  (htop : ∀ t p, halfLineCoord t < 1 / 4 → p ∉ F.outCollar '' {q | halfLineCoord q.1 < 1} →
    G (t, ιtop p) = cylinderOutCollar F.carrier (t, p))

omit h in
/-- Near a point outside the collar the manifold stays outside the collar of height one. -/
theorem eventually_notMem_collar {p : F.carrier} (hp : p ∉ range F.outCollar) :
    ∀ᶠ z in 𝓝 p, z ∉ F.outCollar '' {q | halfLineCoord q.1 < 1} := by
  set c : Icc (0 : ℝ) 1 × Y.carrier → F.carrier := fun q => F.outCollar (halfLineMk q.1, q.2)
  have hc : IsClosed (range c) :=
    (isCompact_range (F.continuous_outCollar.comp ((Manifold.continuous_halfLineMk.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds (show p ∈ (range c)ᶜ from
    fun ⟨q, hq⟩ => hp ⟨_, hq⟩)] with z hz
  rintro ⟨⟨t, y⟩, ht, rfl⟩
  exact hz ⟨(⟨halfLineCoord t, Manifold.halfLineCoord_nonneg t, le_of_lt ht⟩, y), by
    simp [c, Manifold.halfLineMk_coord]⟩

omit h in
/-- A point of the collar at height `a > 0` is not an end point. -/
theorem outCollar_notMem_range_outEnd {a : ℝ} (ha : 0 < a) (y : Y.carrier) :
    F.outCollar (halfLineMk a, y) ∉ range F.outEnd := by
  rintro ⟨y', hy'⟩
  have h1 := congrArg halfLineCoord (Prod.mk.inj (F.injective_outCollar hy')).1
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, Manifold.halfLineCoord_mk_of_nonneg ha.le] at h1
  exact ha.ne h1

/-- A point outside the collar is not an end point. -/
theorem notMem_range_outEnd {p : F.carrier} (hp : p ∉ range F.outCollar) :
    p ∉ range F.outEnd := fun ⟨_, hy⟩ => hp ⟨_, hy⟩

include h h₀ h₁ hside hin htop in
/-- At every point below the height `1 / 4` the bent collar carries neighbourhoods onto
neighbourhoods, and away from the two creases it is a local diffeomorphism. -/
theorem map_nhds_boundaryMap {t : EuclideanHalfSpace 1} (k : K.carrier)
    (ht : halfLineCoord t < 1 / 4) :
    map G (𝓝 (t, k)) = 𝓝 (G (t, k)) ∧
      (¬(halfLineCoord t = 0 ∧ ∃ y, k = β₀ (0, y) ∨ k = β₁ (0, y)) →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ G (t, k)) := by
  have hlt : ∀ᶠ z in 𝓝 t, halfLineCoord z < 1 / 4 :=
    (isOpen_lt Manifold.continuous_halfLineCoord continuous_const).mem_nhds ht
  have seam : ∀ (β : ℝ × Y.carrier → K.carrier)
      (f : EuclideanHalfSpace 1 × (ℝ × Y.carrier) → Icc (0 : ℝ) 1 × F.carrier),
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β → IsOpenEmbedding f →
      (∀ q, ¬(halfLineCoord q.1 = 0 ∧ q.2.1 = 0) →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f q) →
      (∀ t q, G (t, β q) = f (t, q)) → ∀ q : ℝ × Y.carrier,
      map G (𝓝 (t, β q)) = 𝓝 (G (t, β q)) ∧ (¬(halfLineCoord t = 0 ∧ q.1 = 0) →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ G
          (t, β q)) := by
    intro β f hβ hf hfd hG q
    have hj : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
        ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (Prod.map id β) (t, q) :=
      IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _) (hβ q)
    have hcomp : G ∘ Prod.map id β = f := funext fun z => hG z.1 z.2
    refine ⟨?_, fun hq => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id β) (w := (t, q)) (ψ := G) hj
      (hfd (t, q) hq) (Eventually.of_forall fun z => hG z.1 z.2)⟩
    rw [show ((t, β q) : EuclideanHalfSpace 1 × K.carrier) = Prod.map id β (t, q) from rfl,
      ← map_nhds_of_isLocalDiffeomorphAt hj, Filter.map_map, hcomp, hf.map_nhds_eq]
    exact congrArg 𝓝 (hG t q).symm
  rcases h.point_cases k with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨hm, hd⟩ := seam β₀ (inCorner F) h.isLocalDiffeomorph_inSeam (isOpenEmbedding_inCorner F)
      (fun _ => isLocalDiffeomorphAt_inCorner F) h₀ q
    exact ⟨hm, fun hn => hd fun hq => hn ⟨hq.1, q.2, Or.inl (by rw [← hq.2])⟩⟩
  · obtain ⟨hm, hd⟩ := seam β₁ (outCorner F) h.isLocalDiffeomorph_outSeam
      (isOpenEmbedding_outCorner F) (fun _ => isLocalDiffeomorphAt_outCorner F) h₁ q
    exact ⟨hm, fun hn => hd fun hq => hn ⟨hq.1, q.2, Or.inr (by rw [← hq.2])⟩⟩
  · have hd := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)
        (h.isLocalDiffeomorphAt_side (midPoint, y) (by norm_num [midPoint, Subtype.ext_iff])
          (by norm_num [midPoint, Subtype.ext_iff])))
      (isLocalDiffeomorphAt_sideBend F (t, (midPoint, y))) (ψ := G) (by
        have hu : ∀ᶠ u : Icc (0 : ℝ) 1 in 𝓝 midPoint, 1 / 3 < (u : ℝ) ∧ (u : ℝ) < 2 / 3 :=
          ((isOpen_lt continuous_const continuous_subtype_val).inter
            (isOpen_lt continuous_subtype_val continuous_const)).mem_nhds
              (show (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 / 3 by norm_num)
        filter_upwards [hlt.prod_nhds (hu.prod_inl_nhds y)] with z hz
        exact hside z.1 z.2.1 z.2.2 hz.1 hz.2.1 hz.2.2)
    exact ⟨map_nhds_of_isLocalDiffeomorphAt hd, fun _ => hd⟩
  · have hd := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)
        (h.isLocalDiffeomorphAt_in p (notMem_range_outEnd hp)))
      (isLocalDiffeomorph_cylinderInCollar (t, p)) (ψ := G) (by
        filter_upwards [hlt.prod_nhds (eventually_notMem_collar hp)] with z hz
        exact hin z.1 z.2 hz.1 hz.2)
    exact ⟨map_nhds_of_isLocalDiffeomorphAt hd, fun _ => hd⟩
  · have hd := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)
        (h.isLocalDiffeomorphAt_top p (notMem_range_outEnd hp)))
      (isLocalDiffeomorph_cylinderOutCollar (t, p)) (ψ := G) (by
        filter_upwards [hlt.prod_nhds (eventually_notMem_collar hp)] with z hz
        exact htop z.1 z.2 hz.1 hz.2)
    exact ⟨map_nhds_of_isLocalDiffeomorphAt hd, fun _ => hd⟩

include h h₀ h₁ hside hin htop in
/-- The bent collar preserves orientation, from the product orientation to that of the product of
the segment and the manifold, away from the creases. -/
theorem preservesAt_boundaryMap {t : EuclideanHalfSpace 1} {k : K.carrier}
    (ht : halfLineCoord t < 1 / 4)
    (hc : ¬(halfLineCoord t = 0 ∧ ∃ y, k = β₀ (0, y) ∨ k = β₁ (0, y))) :
    (halfLine.prod K.orientation).PreservesAt ((Manifold.Orientation.icc 0 1).prod F.orientation)
      G (t, k) := by
  set o := halfLine.prod K.orientation
  set o' := (Manifold.Orientation.icc 0 1).prod F.orientation
  -- on the bottom and on the top it is the collar of an end
  have hends : ∀ (ι : F.carrier → K.carrier)
      (f : EuclideanHalfSpace 1 × F.carrier → Icc (0 : ℝ) 1 × F.carrier)
      (oK : Manifold.Orientation (𝓡∂ (m + 1)) K.carrier)
      (oX : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (Icc (0 : ℝ) 1 × F.carrier)),
      (halfLine.prod F.orientation).Preserves oX f →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f →
      (∀ p ∉ range F.outEnd, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ι p) →
      (∀ p ∉ range F.outEnd, F.orientation.PreservesAt oK ι p) →
      ∀ (t : EuclideanHalfSpace 1) (p : F.carrier), p ∉ range F.outEnd →
      (∀ᶠ z in 𝓝 (t, p), G (z.1, ι z.2) = f z) →
      (halfLine.prod oK).PreservesAt oX G (t, ι p) := by
    intro ι f oK oX hf hfd hι hιo t p hp hev
    have hj : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (Prod.map id ι) (t, p) := IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _) (hι p hp)
    have hG := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hj (hfd (t, p)) hev
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id ι) (ψ := G) (w := (t, p))
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id halfLine t)
        (hιo p hp) mdifferentiableAt_id ((hι p hp).mdifferentiableAt (by simp)))
      ((hf (t, p)).congr_of_eventuallyEq (hev.mono fun z hz => hz.symm))
      (hG.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hbot : ∀ t p, halfLineCoord t < 1 / 4 → p ∉ range F.outEnd →
      (∀ᶠ z in 𝓝 p, z ∉ F.outCollar '' {q | halfLineCoord q.1 < 1}) →
      o.PreservesAt o' G (t, ιin p) := fun t p ht hp hev => by
    refine hends ιin _ K.orientation o' (preserves_cylinderInCollar F.orientation)
      isLocalDiffeomorph_cylinderInCollar h.isLocalDiffeomorphAt_in h.preservesAt_in t p hp ?_
    filter_upwards [((isOpen_lt Manifold.continuous_halfLineCoord continuous_const).eventually_mem
      ht).prod_nhds hev] with z hz
    exact hin z.1 z.2 hz.1 hz.2
  have hupper : ∀ t p, halfLineCoord t < 1 / 4 → p ∉ range F.outEnd →
      (∀ᶠ z in 𝓝 p, z ∉ F.outCollar '' {q | halfLineCoord q.1 < 1}) →
      o.PreservesAt o' G (t, ιtop p) := fun t p ht hp hev => by
    have h' := hends ιtop _ (-K.orientation) (-o') (reverses_cylinderOutCollar F.orientation)
      isLocalDiffeomorph_cylinderOutCollar h.isLocalDiffeomorphAt_top h.reversesAt_top t p hp (by
        filter_upwards [((isOpen_lt Manifold.continuous_halfLineCoord
          continuous_const).eventually_mem ht).prod_nhds hev] with z hz
        exact htop z.1 z.2 hz.1 hz.2)
    rw [Manifold.Orientation.prod_neg] at h'
    have h'' := h'.neg_neg
    rwa [Manifold.Orientation.neg_neg, Manifold.Orientation.neg_neg] at h''
  have hfar : ∀ y, ∀ᶠ z in 𝓝 (F.outCollar (halfLineMk 2, y)),
      z ∉ F.outCollar '' {q | halfLineCoord q.1 < 1} := fun y => by
    have hopen : IsOpen (F.outCollar '' {q | 1 < halfLineCoord q.1}) :=
      F.isOpenEmbedding_outCollar.isOpenMap _
        (isOpen_lt continuous_const (Manifold.continuous_halfLineCoord.comp continuous_fst))
    filter_upwards [hopen.mem_nhds ⟨(halfLineMk 2, y), by simp, rfl⟩] with z hz
    obtain ⟨q, hq, rfl⟩ := hz
    rintro ⟨q', hq', he⟩
    rw [F.injective_outCollar he] at hq'
    linarith [show (1 : ℝ) < halfLineCoord q.1 from hq, show halfLineCoord q.1 < 1 from hq']
  -- above height zero: along each seam, and along the side
  have hpos : ∀ t k, halfLineCoord t < 1 / 4 → 0 < halfLineCoord t → o.PreservesAt o' G (t, k) := by
    intro t k ht ht0
    have hld : ∀ k, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
        ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ G (t, k) := fun k =>
      (h.map_nhds_boundaryMap h₀ h₁ hside hin htop k ht).2 fun hn => ht0.ne' hn.1
    have hseam : ∀ (β : ℝ × Y.carrier → K.carrier), Continuous β →
        (∀ y, o.PreservesAt o' G (t, β (-2, y))) → ∀ q, o.PreservesAt o' G (t, β q) :=
      fun β hβ hβo q => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) (isPreconnected_univ.image (fun a : ℝ => (t, β (a, q.2)))
          (continuous_const.prodMk (hβ.comp
            (continuous_id.prodMk continuous_const))).continuousOn)
        (fun x hx => by obtain ⟨a, -, rfl⟩ := hx; exact hld _)
        ⟨-2, mem_univ _, rfl⟩ (hβo q.2) ⟨q.1, mem_univ _, rfl⟩
    have hs₀ : ∀ q, o.PreservesAt o' G (t, β₀ q) := hseam β₀
      h.isLocalDiffeomorph_inSeam.contMDiff.continuous fun y => by
        have e : β₀ (-2, y) = ιin (F.outCollar (halfLineMk 2, y)) := by
          rw [← h.inSeam_neg, Manifold.halfLineCoord_mk_of_nonneg (by norm_num)]
        rw [e]
        exact hbot t _ ht (outCollar_notMem_range_outEnd two_pos y) (hfar y)
    have hs₁ : ∀ q, o.PreservesAt o' G (t, β₁ q) := hseam β₁
      h.isLocalDiffeomorph_outSeam.contMDiff.continuous fun y => by
        have e : β₁ (-2, y) = ιtop (F.outCollar (halfLineMk 2, y)) := by
          rw [← h.outSeam_neg, Manifold.halfLineCoord_mk_of_nonneg (by norm_num)]
        rw [e]
        exact hupper t _ ht (outCollar_notMem_range_outEnd two_pos y) (hfar y)
    rcases h.point_cases k with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hs₀ q
    · exact hs₁ q
    · have hc : ContinuousOn (fun u : ℝ => (t, ιside (projIcc 0 1 zero_le_one u, y)))
          (Ioo 0 1) := by
        intro u hu
        have hne : (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u := by
          simp [projIcc_of_mem _ (Ioo_subset_Icc_self hu)]
        refine (ContinuousAt.prodMk continuousAt_const ?_).continuousWithinAt
        refine ContinuousAt.comp (g := ιside) ((h.isLocalDiffeomorphAt_side
          (projIcc 0 1 zero_le_one u, y) (fun e => ?_) (fun e => ?_)).contMDiffAt.continuousAt)
          (continuous_projIcc.prodMk continuous_const).continuousAt
        · rw [show projIcc (0 : ℝ) 1 zero_le_one u = 0 from e, Set.Icc.coe_zero] at hne
          exact hu.1.ne hne
        · rw [show projIcc (0 : ℝ) 1 zero_le_one u = 1 from e, Set.Icc.coe_one] at hne
          exact hu.2.ne' hne
      have hbase : o.PreservesAt o' G
          (t, ιside (projIcc 0 1 zero_le_one (1 / 4 : ℝ), y)) := by
        obtain ⟨q, hq⟩ := (h.side_mem_inSeam_iff (projIcc 0 1 zero_le_one (1 / 4 : ℝ)) y).2
          (by rw [projIcc_of_mem _ (by norm_num)]; norm_num)
        exact hq ▸ hs₀ q
      exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) (isPreconnected_Ioo.image _ hc)
        (fun x hx => by obtain ⟨u, -, rfl⟩ := hx; exact hld _)
        ⟨1 / 4, by norm_num, rfl⟩ hbase
        ⟨1 / 2, by norm_num, by
          show (t, ιside (projIcc 0 1 zero_le_one (1 / 2 : ℝ), y)) = _
          rw [projIcc_of_mem _ (by norm_num)]; rfl⟩
    · exact hbot t p ht (notMem_range_outEnd hp) (eventually_notMem_collar hp)
    · exact hupper t p ht (notMem_range_outEnd hp) (eventually_notMem_collar hp)
  rcases (Manifold.halfLineCoord_nonneg t).eq_or_lt with ht0 | ht0
  · refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) ((h.map_nhds_boundaryMap h₀ h₁ hside hin htop k ht).2 hc) ?_
    obtain rfl : t = halfLineMk 0 := by rw [ht0, Manifold.halfLineMk_coord]
    have hlim : Tendsto (fun s : ℝ => ((halfLineMk s, k) : EuclideanHalfSpace 1 × K.carrier))
        (𝓝[>] 0) (𝓝 (halfLineMk 0, k)) :=
      ((Manifold.continuous_halfLineMk.prodMk continuous_const).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
    exact hpos _ _ (by rw [Manifold.halfLineCoord_mk_of_nonneg hs.1.le]; exact hs.2)
      (by rw [Manifold.halfLineCoord_mk_of_nonneg hs.1.le]; exact hs.1)
  · exact hpos t k ht ht0

include h h₀ h₁ hside hin htop in
/-- At height zero the bent collar is the boundary: the point of the bottom, of the top and of
the side. -/
theorem boundaryMap_zero :
    (∀ p, G (halfLineMk 0, ιin p) = (0, p)) ∧ (∀ p, G (halfLineMk 0, ιtop p) = (1, p)) ∧
      ∀ u y, G (halfLineMk 0, ιside (u, y)) = (u, F.outEnd y) := by
  have h0 : halfLineCoord (halfLineMk (0 : ℝ)) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hlt : halfLineCoord (halfLineMk (0 : ℝ)) < 1 / 4 := by rw [h0]; norm_num
  have einl : ∀ p, cylinderInCollar F.carrier (halfLineMk 0, p) = (0, p) := fun p =>
    Prod.ext (Subtype.ext (((cylinderInCollar_fst_eq_zero_iff _).2 h0).trans Set.Icc.coe_zero.symm))
      rfl
  have eout : ∀ p, cylinderOutCollar F.carrier (halfLineMk 0, p) = (1, p) := fun p =>
    Prod.ext (Subtype.ext (((cylinderOutCollar_fst_eq_one_iff _).2 h0).trans Set.Icc.coe_one.symm))
      rfl
  refine ⟨fun p => ?_, fun p => ?_, fun u y => ?_⟩
  · by_cases hp : p ∈ range F.outCollar
    · obtain ⟨⟨s, y⟩, rfl⟩ := hp
      rw [← h.inSeam_neg, h₀, inCorner_of_le_neg
        (by rw [h0]; linarith [Manifold.halfLineCoord_nonneg s]), neg_neg,
        Manifold.halfLineMk_coord, einl]
    · rw [hin _ _ hlt fun ⟨q, _, hq⟩ => hp ⟨q, hq⟩, einl]
  · by_cases hp : p ∈ range F.outCollar
    · obtain ⟨⟨s, y⟩, rfl⟩ := hp
      rw [← h.outSeam_neg, h₁, outCorner_of_le_neg
        (by rw [h0]; linarith [Manifold.halfLineCoord_nonneg s]), neg_neg,
        Manifold.halfLineMk_coord, eout]
    · rw [htop _ _ hlt fun ⟨q, _, hq⟩ => hp ⟨q, hq⟩, eout]
  · rcases lt_trichotomy (u : ℝ) (1 / 2) with hu | hu | hu
    · obtain ⟨⟨s, z⟩, hz⟩ : (u, y) ∈ range (cylinderInCollar Y.carrier) := by
        rw [range_cylinderInCollar]; exact hu
      rw [← hz, ← h.inSeam_pos, h₀, inCorner_of_le
        (by rw [h0]; linarith [Manifold.halfLineCoord_nonneg s]), Manifold.halfLineMk_coord, hz]
      rfl
    · rw [hside _ u y hlt (by linarith) (by linarith)]
      rfl
    · obtain ⟨⟨s, z⟩, hz⟩ : (u, y) ∈ range (cylinderOutCollar Y.carrier) := by
        rw [range_cylinderOutCollar]; exact hu
      rw [← hz, ← h.outSeam_pos, h₁, outCorner_of_le
        (by rw [h0]; linarith [Manifold.halfLineCoord_nonneg s]), Manifold.halfLineMk_coord, hz]
      rfl

include h in
/-- **The straightened product.**  The product `[0, 1] × F` is a 3-manifold with boundary `K`,
through a homeomorphism `e` which is a local diffeomorphism away from the two edges, reversing
the product orientation.  Its collar is, at heights below `1 / 16`, the bent collar on the seams
and the product collar on the middle third of the side and on the bottom and the top outside the
collar of height one. -/
theorem exists_straightened :
    ∃ (V : TwoBordism (emptyBordism (empty m) (empty m)) K)
      (e : Icc (0 : ℝ) 1 × F.carrier ≃ₜ V.carrier),
      (∀ q, (q.1 ≠ 0 ∧ q.1 ≠ 1) ∨ q.2 ∉ range F.outEnd →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ e q ∧
        (-((Manifold.Orientation.icc 0 1).prod F.orientation)).PreservesAt V.orientation e q) ∧
      (∀ p, e (0, p) = V.targetCollar (halfLineMk 0, ιin p)) ∧
        (∀ p, e (1, p) = V.targetCollar (halfLineMk 0, ιtop p)) ∧
        ∀ u y, e (u, F.outEnd y) = V.targetCollar (halfLineMk 0, ιside (u, y)) := by
  obtain ⟨G, h₀, h₁, hside, hin, htop, hinj⟩ := h.exists_boundaryMap
  have hδ : (0 : ℝ) < 1 / 4 := by norm_num
  -- the collar: the bent collar cut down to the height `1 / 4`
  set S : EuclideanHalfSpace 1 × K.carrier → EuclideanHalfSpace 1 × K.carrier :=
    Manifold.shrunkCollar id (1 / 4)
  have hSd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ S :=
    Manifold.isLocalDiffeomorph_shrunkCollar (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph hδ
  have hSo : (halfLine.prod K.orientation).Preserves (halfLine.prod K.orientation) S :=
    Manifold.Orientation.Preserves.shrunkCollar (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
      (fun p => Manifold.Orientation.preservesAt_id _ p) hδ
  have hSlt : ∀ z, halfLineCoord (S z).1 < 1 / 4 := fun z =>
    Manifold.halfLineCoord_halfLineMap_shrink_lt hδ z.1
  have hSfix : ∀ z : EuclideanHalfSpace 1 × K.carrier, halfLineCoord z.1 < 1 / 16 → S z = z :=
    fun z hz => Manifold.shrunkCollar_of_lt hδ (by
      show halfLineCoord z.1 < 1 / 4 / 4
      linarith)
  set C : EuclideanHalfSpace 1 × K.carrier → Icc (0 : ℝ) 1 × F.carrier := G ∘ S
  have hCnhds : ∀ z, map C (𝓝 z) = 𝓝 (C z) := fun z => by
    rw [show C = G ∘ S from rfl, ← Filter.map_map, map_nhds_of_isLocalDiffeomorphAt (hSd z)]
    exact (h.map_nhds_boundaryMap h₀ h₁ hside hin htop (S z).2 (hSlt z)).1
  have hCemb : IsOpenEmbedding C :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun z => (hCnhds z).le)
      (hinj.comp (Manifold.injective_shrunkCollar injective_id hδ))
      (IsOpenMap.of_nhds_le fun z => (hCnhds z).ge)
  -- the product away from the edges
  let O : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × F.carrier) :=
    ⟨{q | (q.1 ≠ 0 ∧ q.1 ≠ 1) ∨ q.2 ∉ range F.outEnd},
      ((isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_fst)).union
        ((isCompact_range F.outEnd.continuous).isClosed.isOpen_compl.preimage continuous_snd)⟩
  have hcrease : ∀ z, C z ∈ O →
      ¬(halfLineCoord (S z).1 = 0 ∧ ∃ y, (S z).2 = β₀ (0, y) ∨ (S z).2 = β₁ (0, y)) := by
    rintro z hz ⟨ht, y, hy | hy⟩
    · have hC : C z = (0, F.outEnd y) := by
        show G ((S z).1, (S z).2) = _
        rw [hy, h₀, inCorner_of_le_neg (by rw [ht]; norm_num), neg_zero]
        exact Prod.ext (Subtype.ext (((cylinderInCollar_fst_eq_zero_iff _).2 ht).trans
          Set.Icc.coe_zero.symm)) rfl
      rw [hC] at hz
      rcases hz with ⟨h0, -⟩ | h0
      · exact h0 rfl
      · exact h0 ⟨y, rfl⟩
    · have hC : C z = (1, F.outEnd y) := by
        show G ((S z).1, (S z).2) = _
        rw [hy, h₁, outCorner_of_le_neg (by rw [ht]; norm_num), neg_zero]
        exact Prod.ext (Subtype.ext (((cylinderOutCollar_fst_eq_one_iff _).2 ht).trans
          Set.Icc.coe_one.symm)) rfl
      rw [hC] at hz
      rcases hz with ⟨-, h0⟩ | h0
      · exact h0 rfl
      · exact h0 ⟨y, rfl⟩
  have hCd : ∀ z, C z ∈ O →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ C z ∧
        (-(halfLine.prod K.orientation)).PreservesAt
          (-((Manifold.Orientation.icc 0 1).prod F.orientation)) C z := fun z hz => by
    have hG := (h.map_nhds_boundaryMap h₀ h₁ hside hin htop (S z).2 (hSlt z)).2 (hcrease z hz)
    exact ⟨(hSd z).comp _ _ hG,
      (Manifold.Orientation.PreservesAt.comp (f := S) (g := G)
        (h.preservesAt_boundaryMap h₀ h₁ hside hin htop (hSlt z) (hcrease z hz)) (hSo z)
        (hG.mdifferentiableAt (by simp)) ((hSd z).mdifferentiableAt (by simp))).neg_neg⟩
  let e : Icc (0 : ℝ) 1 × F.carrier ≃ₜ ULift.{0} (Icc (0 : ℝ) 1 × F.carrier) :=
    Homeomorph.ulift.symm
  set oO := (-((Manifold.Orientation.icc 0 1).prod F.orientation)).restrictOpens O
  set oC := -(halfLine.prod K.orientation)
  have hpart : HasOrientedTransitions oO (fun x : O => e x.1) := fun x y hxy =>
    ⟨id, contMDiffAt_id, Manifold.Orientation.preservesAt_id _ _,
      Subtype.ext (e.injective hxy), Eventually.of_forall fun _ => rfl⟩
  have htr := hpart.sumElim (o' := oC) (G := e ∘ C) (e.injective.comp hCemb.injective) (by
    rintro z ⟨x, hx⟩
    have hxz : C z = x.1 := (e.injective hx).symm
    have hzO : C z ∈ O := hxz ▸ x.2
    obtain ⟨hd, ho⟩ := hCd z hzO
    set w : O := ⟨C z, hzO⟩
    have hv : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (Subtype.val : O → _) w := Manifold.isLocalDiffeomorph_subtype_val O w
    have hi : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        hv.localInverse (C z) := hv.localInverse_isLocalDiffeomorphAt
    refine ⟨hv.localInverse ∘ C, hd.comp _ _ hi,
      Manifold.Orientation.PreservesAt.comp (f := C) (g := hv.localInverse)
        (preservesAt_localInverse hv
          ((-((Manifold.Orientation.icc 0 1).prod F.orientation)).restrictOpens_preserves O w))
        ho (hi.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp)), ?_⟩
    filter_upwards [hd.contMDiffAt.continuousAt.eventually hv.localInverse_eventuallyEq_right]
      with u hu
    exact congrArg e hu.symm)
  have hsurj : Surjective (Sum.elim (fun x : O => e x.1) (e ∘ C)) := by
    intro x
    obtain ⟨⟨u, p⟩, rfl⟩ := e.surjective x
    by_cases hx : (u, p) ∈ O
    · exact ⟨Sum.inl ⟨_, hx⟩, rfl⟩
    · have hx' : ¬((u ≠ 0 ∧ u ≠ 1) ∨ p ∉ range F.outEnd) := hx
      push Not at hx'
      obtain ⟨hu, y, rfl⟩ := hx'
      refine ⟨Sum.inr (halfLineMk 0, ιside (u, y)), ?_⟩
      show e (G (S _)) = _
      rw [hSfix _ (by simp), (h.boundaryMap_zero h₀ h₁ hside hin htop).2.2 u y]
  obtain ⟨cs, hX, oX, hd, ho⟩ := htr.exists_manifold
    (Manifold.isLocalHomeomorph_sumElim
      ((e.isOpenEmbedding.comp O.isOpenEmbedding').isLocalHomeomorph)
      ((e.isOpenEmbedding.comp hCemb).isLocalHomeomorph)) hsurj
  have hcol : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (e ∘ C) := fun z => isLocalDiffeomorphAt_comp_inr_iff.2 (hd (Sum.inr z))
  have hcolo : (halfLine.prod K.orientation).Reverses oX (e ∘ C) := fun z =>
    ((Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).2 (ho (Sum.inr z))).of_neg_left
  have hsmooth : ∀ q ∈ O,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ e q ∧
        (-((Manifold.Orientation.icc 0 1).prod F.orientation)).PreservesAt oX e q := by
    intro q hq
    have hv : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (Subtype.val : O → _) ⟨q, hq⟩ := Manifold.isLocalDiffeomorph_subtype_val O ⟨q, hq⟩
    have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (e ∘ Subtype.val) (⟨q, hq⟩ : O) :=
      isLocalDiffeomorphAt_comp_inl_iff.2 (hd (Sum.inl ⟨q, hq⟩))
    have h3 := Manifold.isLocalDiffeomorphAt_of_comp_right hv h2
    exact ⟨h3, Manifold.Orientation.PreservesAt.of_comp_right
      (Manifold.Orientation.restrictOpens_preserves _ O ⟨q, hq⟩)
      ((Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).2 (ho (Sum.inl ⟨q, hq⟩)))
      (h3.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))⟩
  obtain ⟨z₀, z₁, z₂⟩ := h.boundaryMap_zero h₀ h₁ hside hin htop
  have hC0 : ∀ k, C (halfLineMk 0, k) = G (halfLineMk 0, k) := fun k =>
    congrArg G (hSfix _ (by simp))
  -- the boundary of the product lies in the collar at height zero
  have hbdX : ∀ q ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (Icc (0 : ℝ) 1 × F.carrier),
      ∃ k, C (halfLineMk 0, k) = q := by
    intro q hq
    rw [ModelWithCorners.boundary_prod, boundary_eq_range_outEnd, boundary_Icc] at hq
    obtain ⟨u, p⟩ := q
    rcases hq with ⟨-, y, rfl⟩ | ⟨hu, -⟩
    · exact ⟨ιside (u, y), by rw [hC0, z₂]⟩
    · rcases hu with rfl | rfl
      · exact ⟨ιin p, by rw [hC0, z₀]; rfl⟩
      · exact ⟨ιtop p, by rw [hC0, z₁]; rfl⟩
  have hzero : ∀ p : EuclideanHalfSpace 1 × K.carrier,
      p ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (EuclideanHalfSpace 1 × K.carrier) ↔
        p.1.1 0 = 0 := fun p => by
    rw [Manifold.mem_boundary_halfLine_prod_iff,
      ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp
  have hbd : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (ULift.{0} (Icc (0 : ℝ) 1 × F.carrier)) =
      (e ∘ C) '' {p | p.1.1 0 = 0} := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨z, rfl⟩ := hsurj x
      rw [← mem_preimage, hd.preimage_boundary (by simp),
        ModelWithCorners.boundary_disjointUnion] at hx
      rcases hx with ⟨w, hw, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [← (Manifold.isLocalDiffeomorph_subtype_val (I := (𝓡∂ 1).prod (𝓡∂ (m + 1))) (n := ∞)
          O).preimage_boundary (by simp), mem_preimage] at hw
        obtain ⟨k, hk⟩ := hbdX _ hw
        exact ⟨(halfLineMk 0, k), (halfLine_coord_eq_zero_iff _).2 rfl, congrArg e hk⟩
      · exact ⟨p, (hzero p).1 hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hp' := (hzero p).2 hp
      rwa [← hcol.preimage_boundary (by simp)] at hp'
  have := isEmpty_cylinder_empty m
  refine ⟨{ carrier := ULift.{0} (Icc (0 : ℝ) 1 × F.carrier)
            chartedSpace := cs
            isManifold := hX
            orientation := oX
            sourceCollar := fun p => isEmptyElim p.2
            targetCollar := e ∘ C
            inCollar := fun p => isEmptyElim p.2
            outCollar := fun p => isEmptyElim p.2
            isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
            injective_sourceCollar := fun p => isEmptyElim p.2
            preserves_sourceCollar := fun p => isEmptyElim p.2
            isLocalDiffeomorph_targetCollar := hcol
            injective_targetCollar := e.injective.comp hCemb.injective
            reverses_targetCollar := hcolo
            isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
            injective_inCollar := fun p => isEmptyElim p.2
            isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
            injective_outCollar := fun p => isEmptyElim p.2
            disjoint_range_sourceCollar_targetCollar :=
              Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.2
            disjoint_range_inCollar_outCollar :=
              Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.2
            exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
            exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
            exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
            exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
            boundary_eq := ?_ }, e, fun q hq => hsmooth q hq,
    fun p => congrArg e ((hC0 _).trans (z₀ p)).symm,
    fun p => congrArg e ((hC0 _).trans (z₁ p)).symm,
    fun u y => congrArg e ((hC0 _).trans (z₂ u y)).symm⟩
  have h1 : (fun p : EuclideanHalfSpace 1 × (emptyBordism (empty m) (empty m)).carrier =>
      (isEmptyElim p.2 : ULift.{0} (Icc (0 : ℝ) 1 × F.carrier))) '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  have h2 : (fun p : EuclideanHalfSpace 1 × (BordismB.cylinder (empty m)).carrier =>
      (isEmptyElim p.2 : ULift.{0} (Icc (0 : ℝ) 1 × F.carrier))) '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  rw [h1, h2, empty_union, union_empty, union_empty]
  exact hbd

end IsProductBoundary

end BordismPresentation.Signature

end
