/-
A two-sided surface whose push-offs carry the group of its complement is a fibre.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Knot.AdaptedExterior
import Canon.Knot.StateSurface.Proofs.SurfaceModel
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.SkeinStructure.StateSurface.CollarCut
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.MappingTorus.Cylinder
import Canon.Manifold3.Fibration.Proofs.BandModel
import Canon.Manifold3.Fibration.Proofs.ClosedProduct
import Canon.Manifold3.Fibration.Proofs.Product
import Canon.Manifold3.Fibration.Proofs.Side
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup

/-!
# Recognition of a fibre

A proper two-sided connected surface with boundary in a compact 3-manifold, with connected
irreducible complement into which both push-offs are bijective on fundamental groups, is a fibre
of a bundle over the circle.  For an exterior of a link adapted to a surface the irreducibility
of the complement of the surface follows from that of 3-space.

Route: the manifold cut open along a collar is irreducible with both ends carrying its group, so
it is a product by the recognition of a product between bordered surfaces, and gluing the product
to the collar presents the manifold as a mapping torus.  No orientability is used.  The ends and
the side of the cut manifold are read in a half-space model as in the proof of
`Circle.exists_band_product`, with the collar in place of a circle-valued map.

## Main results

* `SkeinStructure.Fibre.exists_fibration_of_collar`
* `SkeinStructure.Fibre.exists_fibration_of_adapted`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold unitInterval ContDiff

namespace SkeinStructure.Fibre

/-- The product of the sphere and the line is punctured space. -/
private def sphereLine : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ≃ₜ
    ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
  ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
    (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm

/-- The product of the sphere and the line has no boundary. -/
private theorem notMem_boundary_sphereLine (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    u ∉ TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := by
  intro hu
  have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp sphereLine.isOpenEmbedding) u).2 hu
  rw [TopManifold.boundary_euclideanSpace] at h
  exact h

/-- A continuous injection of the product of the sphere and the line in the 3-sphere is open. -/
private theorem isOpenMap_of_injective_sphereLine
    {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Continuous g) (hi : Injective g) : IsOpenMap g := by
  intro O hO
  classical
  let f : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v =>
    if h : v ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) then g (sphereLine.symm ⟨v, h⟩)
      else ⟨EuclideanSpace.single 0 1, by simp⟩
  set U : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' (sphereLine '' O)
  have hU : IsOpen U := isOpen_compl_singleton.isOpenMap_subtype_val _ (sphereLine.isOpenMap _ hO)
  have hsub : U ⊆ {0}ᶜ := by rintro _ ⟨z, -, rfl⟩; exact z.2
  have hf : ∀ z : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), f z = g (sphereLine.symm z) :=
    fun z => dif_pos z.2
  have heq : g '' O = f '' U := by
    simp only [U, ← image_comp]
    exact image_congr fun u _ => by simp [hf]
  rw [heq]
  refine Canon.isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp) hU ?_ ?_
  · refine ContinuousOn.mono ?_ hsub
    exact continuousOn_iff_continuous_domRestrict.2
      ((hc.comp sphereLine.symm.continuous).congr fun z => (hf z).symm)
  · intro a ha b hb hab
    rw [hf ⟨a, hsub ha⟩, hf ⟨b, hsub hb⟩] at hab
    exact congrArg Subtype.val (sphereLine.symm.injective (hi hab))

/-- A connected set that misses the sphere of a ball and is not inside the ball misses the
ball. -/
private theorem disjoint_of_isPreconnected {X : Type*} [TopologicalSpace X] {B B' Q T : Set X}
    (hT : IsPreconnected T) (hB : IsClosed B) (hB' : IsOpen B') (hsub : B ⊆ B' ∪ Q)
    (hsub' : B' ⊆ B) (hd : Disjoint T Q) (hne : ∃ x ∈ T, x ∉ B) : Disjoint T B := by
  obtain ⟨x, hxT, hxB⟩ := hne
  rcases hT.subset_or_subset hB' hB.isOpen_compl
    (disjoint_compl_right.mono_left hsub') (fun y hy => by
      by_cases hyB : y ∈ B
      · exact Or.inl ((hsub hyB).resolve_right (disjoint_left.1 hd hy))
      · exact Or.inr hyB) with h | h
  · exact absurd (hsub' (h hxT)) hxB
  · exact disjoint_left.2 h

/-- The complement of the surface in an adapted exterior is irreducible. -/
private theorem isIrreducible_compl_surface {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : L.IsExteriorAdaptedTo F E)
    {S : Set E} (hSF : S = Subtype.val ⁻¹' F) (hconn : IsConnected S)
    (hbd : (TopManifold.boundary 3 E).Nonempty) :
    Manifold3.IsIrreducible ↥Sᶜ := by
  obtain ⟨ν, hν, -, hdis, hF, hE⟩ := h
  intro c hc
  -- a point of the core of a tube
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun hn => ?_
    subst hn
    obtain ⟨y, hy⟩ := hbd
    have huniv : E = univ := by simp [hE]
    have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
      (huniv ▸ isOpen_univ : IsOpen E).isOpenEmbedding_subtypeVal y).2 hy
    rw [TopManifold.boundary_eq_empty_of_chartedSpace] at this
    exact this
  have hcore : ∀ i z, ν i (z, 0) ∈ F := fun i z => by
    obtain ⟨τ, hτ⟩ := hF i
    exact (hτ z 0 (by simp)).2 (by simp)
  have hout : ∀ i p, ‖p.2‖ < 1 → ν i p ∉ E := fun i p hp h => by
    rw [hE] at h
    exact h (mem_iUnion.2 ⟨i, p, hp, rfl⟩)
  have hin : ∀ y, y ∉ E → ∃ i p, ‖p.2‖ < 1 ∧ ν i p = y := fun y hy => by
    rw [hE, mem_compl_iff, not_not, mem_iUnion] at hy
    obtain ⟨i, p, hp, e⟩ := hy
    exact ⟨i, p, hp, e⟩
  have hedge : ∀ i p, ‖p.2‖ = 1 → ν i p ∈ E := fun i p hp => by_contra fun h => by
    obtain ⟨j, q, hq, e⟩ := hin _ h
    obtain rfl : j = i := by_contra fun hne =>
      disjoint_left.1 (hdis hne) ⟨q, rfl⟩ ⟨p, e.symm⟩
    rw [(hν j).injective e] at hq
    exact (lt_irrefl (1 : ℝ)) (hp ▸ hq)
  set x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ν ⟨0, hn⟩ (1, 0) with hx
  have hxF : x ∈ F := hcore _ _
  have hxE : x ∉ E := hout _ _ (by simp)
  -- the sphere in space and its ball
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun u => ((c u : E) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hgc : Continuous g := by fun_prop
  have hgi : Injective g := fun u v e => hc.injective (Subtype.ext (Subtype.ext e))
  have hgE : ∀ u, g u ∈ E := fun u => (c u : E).2
  have hgF : ∀ u, g u ∉ F := fun u hu => (c u).2 (hSF ▸ hu)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let st := stereographic' (n := 3) x
  have hσs : st.source = {x}ᶜ := stereographic'_source x
  have hσt : st.target = univ := stereographic'_target x
  let Φ : ↥({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (Homeomorph.setCongr hσs.symm).trans (st.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr hσt).trans (Homeomorph.Set.univ _)))
  have hgx : ∀ u, g u ∈ ({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    fun u e => hxE (e ▸ hgE u)
  have hg' : IsOpenEmbedding fun u => Φ ⟨g u, hgx u⟩ :=
    Φ.isOpenEmbedding.comp (IsOpenEmbedding.of_comp _
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (IsOpenEmbedding.of_continuous_injective_isOpenMap hgc hgi
        (isOpenMap_of_injective_sphereLine hgc hgi)))
  obtain ⟨f₀, hf₀, hf₀o, hf₀s⟩ := Canon.isIrreducible_euclideanSpace.toManifold3 _ hg'
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun v => Φ.symm (f₀ v)
  have hfe : IsEmbedding f := IsEmbedding.subtypeVal.comp (Φ.symm.isEmbedding.comp hf₀)
  have hfs : f '' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun u => g (u, 0) := by
    show (Subtype.val ∘ Φ.symm ∘ f₀) '' _ = _
    rw [image_comp, image_comp, hf₀s, ← range_comp, ← range_comp]
    exact congrArg range (funext fun u => by simp)
  have hfo : IsOpen (f '' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
    show IsOpen ((Subtype.val ∘ Φ.symm ∘ f₀) '' _)
    rw [image_comp, image_comp]
    exact isOpen_compl_singleton.isOpenMap_subtype_val _ (Φ.symm.isOpenMap _ hf₀o)
  have hfx : x ∉ range f := fun ⟨v, hv⟩ => (Φ.symm (f₀ v)).2 hv
  -- the ball misses the surface and the open tubes
  have hB : IsClosed (range f) := (isCompact_range hfe.continuous).isClosed
  have hcov : range f ⊆ f '' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1} ∪
      range fun u => g (u, 0) := by
    rintro _ ⟨v, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 v.2) with h | h
    · exact Or.inl (mem_image_of_mem f h)
    · exact Or.inr (hfs ▸ mem_image_of_mem f h)
  have hdisc : ∀ {T : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}, IsPreconnected T →
      (∀ u, g u ∉ T) → (∃ y ∈ T, y ∉ range f) → Disjoint T (range f) := fun hT hg hne =>
    disjoint_of_isPreconnected hT hB hfo hcov (image_subset_range _ _)
      (disjoint_left.2 fun y hy ⟨u, hu⟩ => hg _ (hu ▸ hy)) hne
  have hFconn : IsPreconnected F := by
    obtain ⟨s, hs⟩ := hconn.nonempty
    have hval : IsPreconnected (Subtype.val '' S) :=
      hconn.isPreconnected.image _ continuous_subtype_val.continuousOn
    refine isPreconnected_of_forall s.1 fun y hy => ?_
    by_cases hyE : y ∈ E
    · exact ⟨Subtype.val '' S, (by rintro _ ⟨z, hz, rfl⟩; exact (hSF.subset hz :)), ⟨s, hs, rfl⟩,
        ⟨⟨y, hyE⟩, hSF ▸ hy, rfl⟩, hval⟩
    · obtain ⟨i, ⟨z, w⟩, hw, rfl⟩ := hin _ hyE
      obtain ⟨τ, hτ⟩ := hF i
      let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        range fun u : Circle × I => ν i (u.1, ((u.2 : ℝ) : ℂ) * (τ u.1 : ℂ))
      have hA : IsPreconnected A := isPreconnected_range (by fun_prop)
      have hnorm : ∀ u : Circle × I, ‖((u.2 : ℝ) : ℂ) * (τ u.1 : ℂ)‖ = (u.2 : ℝ) := fun u => by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg u.2.2.1]
      have hAF : A ⊆ F := by
        rintro _ ⟨u, rfl⟩
        exact (hτ u.1 _ ((hnorm u).trans_le u.2.2.2)).2 (by rw [hnorm u])
      have hp : ν i (z, (τ z : ℂ)) ∈ Subtype.val '' S :=
        ⟨⟨_, hedge i _ (Circle.norm_coe _)⟩, hSF ▸ hAF ⟨(z, 1), by simp⟩, rfl⟩
      refine ⟨Subtype.val '' S ∪ A,
        union_subset (by rintro _ ⟨q, hq, rfl⟩; exact (hSF.subset hq :)) hAF,
        Or.inl ⟨s, hs, rfl⟩, Or.inr ⟨(z, ⟨‖w‖, norm_nonneg w, le_of_lt hw⟩), ?_⟩,
        hval.union (ν i (z, (τ z : ℂ))) hp ⟨(z, 1), by simp⟩ hA⟩
      exact congrArg (fun v => ν i (z, v)) ((hτ z w (le_of_lt hw)).1 hy).symm
  have hballF : Disjoint F (range f) := hdisc hFconn hgF ⟨x, hxF, hfx⟩
  have hballE : range f ⊆ E := fun y hy => by
    by_contra hyE
    obtain ⟨i, ⟨z, w⟩, hw, rfl⟩ := hin _ hyE
    refine disjoint_left.1 (hdisc ((isPreconnected_univ.prod
      (convex_ball (0 : ℂ) 1).isPreconnected).image _ (hν i).continuous.continuousOn)
      (fun u hu => ?_) ⟨ν i (z, 0), ⟨(z, 0), by simp, rfl⟩, disjoint_left.1 hballF (hcore i z)⟩)
      ⟨(z, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩ hy
    obtain ⟨q, hq, e⟩ := hu
    exact hout i q (mem_ball_zero_iff.1 hq.2) (e ▸ hgE u)
  -- back in the complement of the surface
  refine ⟨fun v => ⟨⟨f v, hballE ⟨v, rfl⟩⟩, fun hS => disjoint_left.1 hballF (hSF.subset hS)
    ⟨v, rfl⟩⟩, ?_, ?_, ?_⟩
  · exact IsEmbedding.of_comp (by fun_prop) (by fun_prop :
      Continuous fun y : ↥Sᶜ => ((y : E) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) hfe
  · convert hfo.preimage (by fun_prop :
      Continuous fun y : ↥Sᶜ => ((y : E) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) using 1
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_image_of_mem f hv
    · rintro ⟨v, hv, e⟩
      exact ⟨v, hv, Subtype.ext (Subtype.ext e)⟩
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu⟩ := hfs.subset (mem_image_of_mem f hv)
      exact ⟨u, Subtype.ext (Subtype.ext hu)⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv, e⟩ := hfs.superset ⟨u, rfl⟩
      exact ⟨v, hv, Subtype.ext (Subtype.ext e)⟩

section Collar

variable {M : Type} [TopologicalSpace M] {S : Set M} {c : ↥S × ℝ → M}

omit [TopologicalSpace M] in
/-- The middle of the collar is the surface. -/
private theorem image_middle (hc0 : ∀ x : ↥S, c (x, 0) = x) : c '' (univ ×ˢ {0}) = S := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
    rw [hc0]
    exact x.2
  · exact fun hy => ⟨(⟨y, hy⟩, 0), ⟨mem_univ _, rfl⟩, hc0 _⟩

/-- A point of the collar is on the boundary exactly when it is over the boundary of the
surface. -/
private theorem mem_boundary_collar_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hc : IsOpenEmbedding c) (q : ↥S × ℝ) :
    c q ∈ TopManifold.boundary 3 M ↔ q.1 ∈ TopManifold.boundary 2 ↥S :=
  (TopManifold.mem_boundary_iff_of_isOpenEmbedding hc q).trans
    (TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := q.1) (x := q.2)
      ((hS.isTopologicalManifold hM).exists_halfSpace_chart _)
      ⟨(EuclideanSpace.equiv (Fin 1) ℝ |>.toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, trivial⟩)

/-- The manifold cut open along the collar is connected, and the push-offs are bijective on its
fundamental groups. -/
private theorem bijective_pushOff_cut [CompactSpace ↥S] [T2Space M] (hc : IsOpenEmbedding c)
    (hc0 : ∀ x : ↥S, c (x, 0) = x) (hcompl : IsConnected Sᶜ) :
    IsConnected (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∧
      ∀ (e : C(↥S, ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)) (j : C(↥S, ↥Sᶜ)),
        (∀ x, (j x : M) = e x) → (∀ x, Bijective (FundamentalGroup.map j x)) →
          ∀ x, Bijective (FundamentalGroup.map e x) := by
  have hmid := image_middle hc0
  obtain ⟨G, h0, h1, hfix⟩ := CollarCut.exists_slide hc
  have hWS : (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ⊆ (c '' (univ ×ˢ {0}))ᶜ :=
    compl_subset_compl.2 (image_mono (prod_mono le_rfl (by simp)))
  let e₀ : ↥(c '' (univ ×ˢ {0}))ᶜ ≃ₜ ↥Sᶜ := Homeomorph.setCongr (congrArg compl hmid)
  let i₀ : C(↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ, ↥(c '' (univ ×ˢ {0}))ᶜ) :=
    ContinuousMap.inclusion hWS
  let r : C(↥(c '' (univ ×ˢ {0}))ᶜ, ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) :=
    ⟨fun y => ⟨G (1, y), h1 y⟩, by fun_prop⟩
  have hri : r.comp i₀ = ContinuousMap.id _ := ContinuousMap.ext fun y =>
    Subtype.ext (congrArg (fun z : ↥(c '' (univ ×ˢ {0}))ᶜ => (z : M)) (hfix 1 (i₀ y) y.2))
  have hir : (i₀.comp r).Homotopic (ContinuousMap.id _) :=
    ContinuousMap.Homotopic.symm ⟨⟨G, h0, fun y => rfl⟩⟩
  refine ⟨?_, fun e j hje hj x => ?_⟩
  · have hrs : Surjective r := fun y => ⟨i₀ y, congrFun (congrArg DFunLike.coe hri) y⟩
    have : ConnectedSpace ↥(c '' (univ ×ˢ {0}))ᶜ :=
      isConnected_iff_connectedSpace.1 (hmid.symm ▸ hcompl)
    exact isConnected_iff_connectedSpace.2 (hrs.connectedSpace r.continuous)
  let k : C(↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ, ↥Sᶜ) :=
    ((e₀ : C(↥(c '' (univ ×ˢ {0}))ᶜ, ↥Sᶜ))).comp i₀
  obtain rfl : j = k.comp e := ContinuousMap.ext fun y => Subtype.ext (hje y)
  have hk : Bijective (FundamentalGroup.map k (e x)) := by
    rw [funext fun g =>
      FundamentalGroup.map_comp_apply (e₀ : C(↥(c '' (univ ×ˢ {0}))ᶜ, ↥Sᶜ)) i₀ (e x) g]
    refine (FundamentalGroup.map_homeomorph_bijective e₀ _).comp ?_
    have key : ∀ f : C(↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ, ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ),
        f = ContinuousMap.id _ → ∀ y, Bijective (FundamentalGroup.map f y) := by
      rintro f rfl y
      rw [show ⇑(FundamentalGroup.map (ContinuousMap.id _) y) = id from
        funext fun g => FundamentalGroup.map_id_apply y g]
      exact bijective_id
    refine (Bijective.of_comp_iff' ⟨FundamentalGroup.map_injective_of_homotopic_id hir (i₀ (e x)),
      FundamentalGroup.map_surjective_of_comp_eq_id r i₀ hri (e x)⟩ _).1 ?_
    rw [show ⇑(FundamentalGroup.map r (i₀ (e x))) ∘ ⇑(FundamentalGroup.map i₀ (e x)) =
      ⇑(FundamentalGroup.map (r.comp i₀) (e x)) from
        funext fun g => (FundamentalGroup.map_comp_apply r i₀ (e x) g).symm]
    exact key _ hri _
  have hcomp : ⇑(FundamentalGroup.map (k.comp e) x) =
      FundamentalGroup.map k (e x) ∘ FundamentalGroup.map e x :=
    funext fun g => FundamentalGroup.map_comp_apply k e x g
  refine (Bijective.of_comp_iff' hk _).1 ?_
  rw [← hcomp]
  exact hj x

/-- The manifold cut open along the collar is irreducible. -/
private theorem isIrreducible_cut [CompactSpace ↥S] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsTopologicalManifold 2 ↥S) (hirr : Manifold3.IsIrreducible ↥Sᶜ)
    (hc : IsOpenEmbedding c) (hc0 : ∀ x : ↥S, c (x, 0) = x) :
    Manifold3.IsIrreducible ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := by
  have := hM.t2Space
  intro g hg
  set Bb := c '' (univ ×ˢ Icc (-1 : ℝ) 1) with hBb
  have hcl : IsClosed Bb := ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hoff : ∀ u, (g u : M) ∉ Bb := by
    rintro u ⟨⟨p, t⟩, ⟨-, ht⟩, hu⟩
    have hint : t ∉ Ioo (-1 : ℝ) 1 := fun h => (g u).2 ⟨(p, t), ⟨mem_univ _, h⟩, hu⟩
    refine notMem_boundary_sphereLine u
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hg u).1 ?_)
    refine (CollarCut.mem_boundary_compl_band_iff hM hS hc (g u)).2
      (Or.inr ⟨(p, t), ⟨mem_univ _, ?_⟩, hu⟩)
    simp only [mem_Ioo, not_and_or, not_lt] at hint
    rcases hint with h | h
    · exact Or.inr (le_antisymm h ht.1)
    · exact Or.inl (le_antisymm ht.2 h)
  have hSB : S ⊆ Bb := fun y hy => ⟨(⟨y, hy⟩, 0), ⟨mem_univ _, by norm_num⟩, hc0 _⟩
  let g' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ↥Sᶜ :=
    fun u => ⟨g u, fun h => hoff u (hSB h)⟩
  have hg' : IsOpenEmbedding g' := by
    refine ⟨(IsEmbedding.subtypeVal.comp hg.isEmbedding).codRestrict _ fun u => (g' u).2, ?_⟩
    obtain ⟨O, hO, hOr⟩ := isOpen_induced_iff.1 hg.isOpen_range
    have : range g' = Subtype.val ⁻¹' (O ∩ Bbᶜ) := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨(hOr.symm.subset (mem_range_self u) : (g u : M) ∈ O), hoff u⟩
      · rintro ⟨hyO, hyB⟩
        obtain ⟨u, hu⟩ := hOr.subset (show (⟨(y : M), fun h => hyB (image_mono
          (prod_mono le_rfl Ioo_subset_Icc_self) h)⟩ :
            ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) ∈ Subtype.val ⁻¹' O from hyO)
        exact ⟨u, Subtype.ext (congrArg Subtype.val hu :)⟩
    rw [this]
    exact (hO.inter hcl.isOpen_compl).preimage continuous_subtype_val
  obtain ⟨f, hf, hfo, hfs⟩ := hirr g' hg'
  set U' := {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1}
  set B := range fun v => (f v : M) with hBdef
  have hBcl : IsClosed B :=
    (isCompact_range (continuous_subtype_val.comp hf.continuous)).isClosed
  have hSo : IsOpen (Sᶜ : Set M) := (isCompact_iff_compactSpace.2 ‹_›).isClosed.isOpen_compl
  have hBo : IsOpen ((fun v => (f v : M)) '' U') := by
    rw [show (fun v => (f v : M)) = Subtype.val ∘ f from rfl, image_comp]
    exact hSo.isOpenMap_subtype_val _ hfo
  have hcov : B ⊆ (fun v => (f v : M)) '' U' ∪ range fun u => (g (u, 0) : M) := by
    rintro _ ⟨v, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 v.2) with h | h
    · exact Or.inl ⟨v, h, rfl⟩
    · obtain ⟨u, hu⟩ := hfs.subset (mem_image_of_mem f h)
      exact Or.inr ⟨u, (congrArg Subtype.val hu :)⟩
  have hband : ∀ v, (f v : M) ∉ Bb := by
    rintro v ⟨⟨p, t⟩, ⟨-, ht⟩, hp⟩
    refine disjoint_left.1 (disjoint_of_isPreconnected
      (isPreconnected_Icc.image (fun s => c (p, s)) (hc.continuous.comp (by fun_prop)).continuousOn)
      hBcl hBo hcov (image_subset_range _ _) ?_ ⟨c (p, 0), ⟨0, by norm_num, rfl⟩, ?_⟩)
      (mem_image_of_mem (fun s => c (p, s)) ht) ⟨v, hp.symm⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨u, hu⟩
      exact hoff (u, 0) ⟨(p, s), ⟨mem_univ _, hs⟩, hu.symm⟩
    · rintro ⟨w, hw : (f w : M) = c (p, 0)⟩
      exact (f w).2 (hw ▸ hc0 p ▸ p.2)
  have hfW : ∀ v, (f v : M) ∈ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ :=
    fun v h => hband v (image_mono (prod_mono le_rfl Ioo_subset_Icc_self) h)
  refine ⟨fun v => ⟨f v, hfW v⟩, (IsEmbedding.subtypeVal.comp hf).codRestrict _ hfW, ?_, ?_⟩
  · convert hBo.preimage (continuous_subtype_val
      (p := (· ∈ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ))) using 1
    ext y
    exact ⟨fun ⟨v, hv, e⟩ => ⟨v, hv, congrArg Subtype.val e⟩,
      fun ⟨v, hv, e⟩ => ⟨v, hv, Subtype.ext e⟩⟩
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu⟩ := hfs.subset (mem_image_of_mem f hv)
      exact ⟨u, Subtype.ext (congrArg Subtype.val hu :)⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv, e⟩ := hfs.superset ⟨u, rfl⟩
      exact ⟨v, hv, Subtype.ext (congrArg Subtype.val e :)⟩

/-- The part of the boundary of the manifold in the manifold cut open is a surface whose boundary
lies on the two ends. -/
private theorem side_cut [CompactSpace ↥S] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hc : IsOpenEmbedding c) :
    TopManifold.IsTopologicalManifold 2
        ↥(TopManifold.boundary 3 M ∩ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) ∧
      ∀ y : ↥(TopManifold.boundary 3 M ∩ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ),
        y ∈ TopManifold.boundary 2 ↥(TopManifold.boundary 3 M ∩ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) ↔
          (y : M) ∈ c '' (univ ×ˢ {1, -1}) := by
  have hS2 := hS.isTopologicalManifold hM
  obtain ⟨hN, hN0⟩ := TopManifold.IsTopologicalManifold.boundary (n := 2) hM
  have hP : TopManifold.IsTopologicalManifold 1 ↥(TopManifold.boundary 2 ↥S) :=
    (TopManifold.IsTopologicalManifold.boundary (n := 1) hS2).1
  have : CompactSpace ↥(TopManifold.boundary 2 ↥S) := isCompact_iff_compactSpace.1
    (hS2.boundary_eq_other ▸ Canon.isClosed_manifoldBoundary).isCompact
  let cb : ↥(TopManifold.boundary 2 ↥S) × ℝ → ↥(TopManifold.boundary 3 M) := fun q =>
    ⟨c (q.1.1, q.2), (mem_boundary_collar_iff hM hS hc (q.1.1, q.2)).2 q.1.2⟩
  have key : ∀ (T : Set ℝ) (z : ↥(TopManifold.boundary 3 M)),
      z ∈ cb '' (univ ×ˢ T) ↔ (z : M) ∈ c '' (univ ×ˢ T) := by
    intro T z
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨(q.1.1, q.2), ⟨mem_univ _, hq⟩, rfl⟩
    · rintro ⟨q, ⟨-, hq⟩, e⟩
      exact ⟨(⟨q.1, (mem_boundary_collar_iff hM hS hc q).1 (e ▸ z.2)⟩, q.2), ⟨mem_univ _, hq⟩,
        Subtype.ext e⟩
  have hcb : IsOpenEmbedding cb := by
    refine ⟨(hc.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).codRestrict _
      fun q => (cb q).2, ?_⟩
    have : range cb = Subtype.val ⁻¹' range c := by
      ext z
      rw [← image_univ, ← univ_prod_univ, key, univ_prod_univ, image_univ]
      rfl
    exact this ▸ hc.isOpen_range.preimage continuous_subtype_val
  let h : ↥(cb '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ≃ₜ
      ↥(TopManifold.boundary 3 M ∩ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) :=
    { toFun := fun z => ⟨z.1.1, z.1.2, fun hz => z.2 ((key _ _).2 hz)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, fun hy => y.2.2 ((key _ _).1 hy)⟩
      left_inv := fun z => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨(CollarCut.isTopologicalManifold_compl_band hN hP hcb).of_homeomorph h, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := h.surjective y
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding,
    CollarCut.mem_boundary_compl_band_iff hN hP hcb, hN0, key]
  simp only [mem_empty_iff_false, false_or]
  rfl

/-- The manifold cut open along the collar is a product from the upper end to the lower one. -/
private theorem exists_cylinder [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hconn : IsConnected S)
    (hbd : (S ∩ TopManifold.boundary 3 M).Nonempty)
    (hcompl : IsConnected Sᶜ) (hirr : Manifold3.IsIrreducible ↥Sᶜ)
    (hc : IsOpenEmbedding c) (hc0 : ∀ x : ↥S, c (x, 0) = x)
    (hπ : ∀ t : ℝ, t = 1 ∨ t = -1 → ∀ j : C(↥S, ↥Sᶜ), (∀ x, (j x : M) = c (x, t)) →
      ∀ x, Bijective (FundamentalGroup.map j x)) :
    ∃ (φ : ↥S ≃ₜ ↥S) (H : C(↥S × I, M)), Injective H ∧
      range H = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∧ (∀ x, H (x, 0) = c (x, 1)) ∧
      ∀ x, H (x, 1) = c (φ x, -1) := by
  have := hM.t2Space
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS.2.1.isCompact
  have : ConnectedSpace ↥S := isConnected_iff_connectedSpace.1 hconn
  have hS2 := hS.isTopologicalManifold hM
  have hW := CollarCut.isTopologicalManifold_compl_band hM hS2 hc
  obtain ⟨hWconn, hWπ⟩ := bijective_pushOff_cut hc hc0 hcompl
  obtain ⟨hR2, hRb⟩ := side_cut hM hS hc
  have hirrW := (isIrreducible_cut hM hS2 hirr hc hc0).toOther hW
  have hbdW := CollarCut.mem_boundary_compl_band_iff hM hS2 hc
  set W : Set M := (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1
    (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl.isCompact
  have : ConnectedSpace ↥W := isConnected_iff_connectedSpace.1 hWconn
  obtain ⟨X, _, _, _, _, _, ⟨κ⟩⟩ := hW.toOther.exists_halfSpaceModel
  have : ConnectedSpace X := κ.surjective.connectedSpace κ.continuous
  obtain ⟨P, _, _, _, _, _, ⟨g⟩⟩ := exists_halfPlaneModel hS2.toOther
  have : ConnectedSpace P := g.symm.surjective.connectedSpace g.symm.continuous
  have hcW : ∀ t : ℝ, t = 1 ∨ t = -1 → ∀ x, c (x, t) ∈ W := fun t ht x hx => by
    obtain ⟨q, ⟨-, hq⟩, e⟩ := hx
    rw [hc.injective e] at hq
    rcases ht with rfl | rfl <;> simp [mem_Ioo] at hq
  let push : ∀ t : ℝ, (t = 1 ∨ t = -1) → C(P, X) := fun t ht => (κ : C(↥W, X)).comp
    ((⟨fun x => ⟨c (x, t), hcW t ht x⟩, by fun_prop⟩ : C(↥S, ↥W)).comp (g : C(P, ↥S)))
  have hpush : ∀ t ht p, Bijective (FundamentalGroup.map (push t ht) p) := fun t ht p => by
    let e : C(↥S, ↥W) := ⟨fun x => ⟨c (x, t), hcW t ht x⟩, by fun_prop⟩
    have hmem : ∀ x, c (x, t) ∈ Sᶜ := fun x hx => by
      have h0 : t = 0 := congrArg Prod.snd (hc.injective (hc0 ⟨_, hx⟩)).symm
      rcases ht with rfl | rfl <;> norm_num at h0
    have he : ∀ x, Bijective (FundamentalGroup.map e x) :=
      hWπ e ⟨fun x => ⟨c (x, t), hmem x⟩, by fun_prop⟩ (fun x => rfl) (hπ t ht _ fun x => rfl)
    rw [funext fun v => FundamentalGroup.map_comp_apply (κ : C(↥W, X))
      (e.comp (g : C(P, ↥S))) p v]
    refine (FundamentalGroup.map_homeomorph_bijective κ _).comp ?_
    rw [funext fun v => FundamentalGroup.map_comp_apply e (g : C(P, ↥S)) p v]
    exact (he _).comp (FundamentalGroup.map_homeomorph_bijective g p)
  have hemb : ∀ t ht, IsEmbedding (push t ht) := fun t ht => κ.isEmbedding.comp
    (((hc.isEmbedding.comp (isEmbedding_prodMkLeft t)).codRestrict W (hcW t ht)).comp g.isEmbedding)
  let i₀ := push 1 (.inl rfl)
  let i₁ := push (-1) (.inr rfl)
  have hi₀ : IsEmbedding i₀ := hemb 1 (.inl rfl)
  have hi₁ : IsEmbedding i₁ := hemb (-1) (.inr rfl)
  have hd : Disjoint (range i₀) (range i₁) := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => by
    have := congrArg Prod.snd (hc.injective
      (congrArg Subtype.val (κ.injective (hp.trans hq.symm)) :
        c (g p, (1 : ℝ)) = c (g q, (-1 : ℝ))))
    norm_num at this
  have hv : ∀ t ht y, κ y ∈ range (push t ht) ↔ ∃ x, c (x, t) = y := fun t ht y =>
    ⟨fun ⟨p, hp⟩ => ⟨g p, congrArg Subtype.val (κ.injective hp)⟩,
      fun ⟨x, hx⟩ => ⟨g.symm x, congrArg κ (Subtype.ext (by simpa using hx))⟩⟩
  have hends : ∀ y : ↥W, (y : M) ∈ c '' (univ ×ˢ {1, -1}) ↔
      κ y ∈ range i₀ ∨ κ y ∈ range i₁ := by
    intro y
    rw [show κ y ∈ range i₀ ↔ _ from hv 1 (.inl rfl) y,
      show κ y ∈ range i₁ ↔ _ from hv (-1) (.inr rfl) y]
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, rfl | rfl⟩, e⟩
      exacts [Or.inl ⟨x, e⟩, Or.inr ⟨x, e⟩]
    · rintro (⟨x, e⟩ | ⟨x, e⟩)
      exacts [⟨(x, 1), ⟨mem_univ _, Or.inl rfl⟩, e⟩, ⟨(x, -1), ⟨mem_univ _, Or.inr rfl⟩, e⟩]
  set T : Set M := TopManifold.boundary 3 M ∩ W
  have : CompactSpace ↥T := isCompact_iff_compactSpace.1
    ((hM.boundary_eq_other ▸ Canon.isClosed_manifoldBoundary :
      IsClosed (TopManifold.boundary 3 M)).inter
        (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl).isCompact
  let r : C(↥T, X) := (κ : C(↥W, X)).comp (ContinuousMap.inclusion inter_subset_right)
  have hr : IsEmbedding r := κ.isEmbedding.comp (IsEmbedding.inclusion inter_subset_right)
  have hrv : ∀ y : ↥W, κ y ∈ range r ↔ (y : M) ∈ TopManifold.boundary 3 M := fun y =>
    ⟨fun ⟨u, hu⟩ => κ.injective hu ▸ u.2.1, fun h => ⟨⟨y, h, y.2⟩, rfl⟩⟩
  have hbX : (𝓡∂ 3).boundary X = range i₀ ∪ range r ∪ range i₁ := by
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.image_boundary κ]
    ext z
    obtain ⟨y, rfl⟩ := κ.surjective z
    rw [κ.injective.mem_set_image, hbdW, hends, mem_union, mem_union, hrv]
    tauto
  have hPb : ∀ (t : ℝ) (ht : t = 1 ∨ t = -1) (p : P),
      p ∈ (𝓡∂ 2).boundary P ↔ push t ht p ∈ range r := fun t ht p => by
    rw [← TopManifold.boundary_eq_modelBoundary,
      ← TopManifold.mem_boundary_iff_of_isOpenEmbedding g.isOpenEmbedding p]
    exact ((hrv ⟨c (g p, t), hcW t ht (g p)⟩).trans (mem_boundary_collar_iff hM hS hc _)).symm
  have hbi : ∀ (t : ℝ) (ht : t = 1 ∨ t = -1),
      Canon.manifoldBoundary 2 ↥(range (push t ht)) = Subtype.val ⁻¹' range r := by
    intro t ht
    rw [← Canon.image_manifoldBoundary (hemb t ht).toHomeomorph]
    ext z
    obtain ⟨p, rfl⟩ := (hemb t ht).toHomeomorph.surjective z
    rw [(hemb t ht).toHomeomorph.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary]
    exact hPb t ht p
  have hbr : Canon.manifoldBoundary 2 ↥(range r) = Subtype.val ⁻¹' (range i₀ ∪ range i₁) := by
    rw [← Canon.image_manifoldBoundary hr.toHomeomorph]
    ext z
    obtain ⟨u, rfl⟩ := hr.toHomeomorph.surjective z
    rw [hr.toHomeomorph.injective.mem_set_image, ← hR2.boundary_eq_other, hRb]
    exact hends ⟨u, u.2.2⟩
  have hne : ((𝓡∂ 2).boundary P).Nonempty := by
    obtain ⟨y, hyS, hyb⟩ := hbd
    refine ⟨g.symm ⟨y, hyS⟩, ?_⟩
    rw [← TopManifold.boundary_eq_modelBoundary,
      ← TopManifold.mem_boundary_iff_of_isOpenEmbedding g.isOpenEmbedding, g.apply_symm_apply]
    exact (hS.mem_boundary_subtype_iff _).2 hyb
  have hP2 : Canon.IsTopologicalManifoldWithBoundary 2 P := hS2.toOther.of_homeomorph g.symm
  have hX : Manifold3.IsIrreducible X := (hirrW.of_homeomorph κ).toManifold3
  obtain ⟨side, hsi, hs0, hsr, hs1⟩ := Manifold3.exists_side hX hbX
    (isCompact_range i₀.continuous).isClosed (isCompact_range i₁.continuous).isClosed
    (isCompact_range r.continuous).isClosed hd (hP2.of_homeomorph hi₀.toHomeomorph)
    (hP2.of_homeomorph hi₁.toHomeomorph) (hR2.toOther.of_homeomorph hr.toHomeomorph)
    (hbi 1 (.inl rfl)) (hbi (-1) (.inr rfl)) hbr
    (isConnected_range i₀.continuous) (isConnected_range i₁.continuous)
    (Manifold3.bijective_map_val_range hi₀ (hpush 1 (.inl rfl)))
    (Manifold3.bijective_map_val_range hi₁ (hpush (-1) (.inr rfl))) fun x => ⟨fun e => by
      have hb : (Canon.manifoldBoundary 2 ↥(range i₀)).Nonempty := by
        obtain ⟨p, hp⟩ := hne
        exact ⟨⟨i₀ p, p, rfl⟩, (hbi 1 (.inl rfl)).symm.subset ((hPb 1 (.inl rfl) p).1 hp)⟩
      have : ConnectedSpace ↥(range i₀) := isConnected_iff_connectedSpace.1
        (isConnected_range i₀.continuous)
      have : CompactSpace ↥(range i₀) :=
        isCompact_iff_compactSpace.1 (isCompact_range i₀.continuous)
      have := (hP2.of_homeomorph hi₀.toHomeomorph).isFreeGroup_of_manifoldBoundary_nonempty hb x
      have := Canon.isMulTorsionFree_of_isFreeGroup (G := FundamentalGroup ↥(range i₀) x)
      have h1 : e.symm (Multiplicative.ofAdd 1) ^ 2 = 1 := by
        rw [← map_pow, show Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1 from rfl, map_one]
      have h2 := pow_left_injective two_ne_zero (h1.trans (one_pow 2).symm)
      exact absurd ((e.symm.map_eq_one_iff).1 h2) (by decide)⟩
  -- the side over the boundary of the model
  have hq : ∀ p : ↥((𝓡∂ 2).boundary P), i₀ p ∈ range i₀ ∩ range r := fun p =>
    ⟨mem_range_self _, (hPb 1 (.inl rfl) p).1 p.2⟩
  let q : C(↥((𝓡∂ 2).boundary P), ↥(range i₀ ∩ range r)) :=
    ⟨fun p => ⟨i₀ p, hq p⟩, by fun_prop⟩
  have hqs : Surjective q := by
    rintro ⟨_, ⟨p, rfl⟩, hp⟩
    exact ⟨⟨p, (hPb 1 (.inl rfl) p).2 hp⟩, rfl⟩
  let sd : C(↥((𝓡∂ 2).boundary P) × I, X) := side.comp (q.prodMap (ContinuousMap.id I))
  have hsd : ∀ u, sd u ∈ range r := fun u => hsr.subset (mem_range_self _)
  have hrange : range sd = range r := by
    rw [← hsr]
    exact (hqs.prodMap surjective_id).range_comp side
  obtain ⟨H, hH0, -, hH1⟩ := Manifold3.exists_homeomorph_prod_of_boundary hX hne i₀ i₁ hi₀ hi₁ hd
    sd (fun u v h => by
      have h' := Prod.ext_iff.1 (hsi h)
      exact Prod.ext (Subtype.ext (hi₀.injective (congrArg Subtype.val h'.1))) h'.2)
    (fun p => hs0 (q p)) (by
      rw [show (fun p => sd (p, 1)) = (fun x => side (x, 1)) ∘ q from rfl, hqs.range_comp, hs1]
      ext z
      exact ⟨fun ⟨⟨p, hp⟩, hz⟩ => ⟨p, (hPb (-1) (.inr rfl) p).2 (hp ▸ hz :), hp⟩,
        fun ⟨p, hp, hz⟩ => hz ▸ ⟨mem_range_self p, (hPb (-1) (.inr rfl) p).1 hp⟩⟩)
    (fun u hu => (Prod.ext_iff.1 (hsi ((hs0 ⟨sd u, hu, hsd u⟩).trans rfl) :
      ((⟨sd u, hu, hsd u⟩ : ↥(range i₀ ∩ range r)), (0 : I)) = (q u.1, u.2))).2.symm)
    (fun u hu => by
      obtain ⟨x, hx⟩ := hs1.superset ⟨hu, hsd u⟩
      exact (Prod.ext_iff.1 (hsi hx : ((x, (1 : I)) = (q u.1, u.2)))).2.symm)
    (hrange ▸ hbX) (hpush 1 (.inl rfl)) (hpush (-1) (.inr rfl))
  -- the monodromy and the cylinder in the manifold
  let h : P ≃ₜ P := ((H.isEmbedding.comp (isEmbedding_prodMkLeft (1 : I))).toHomeomorph.trans
    (Homeomorph.setCongr hH1)).trans hi₁.toHomeomorph.symm
  have hh : ∀ p, i₁ (h p) = H (p, 1) := fun p =>
    congrArg Subtype.val (hi₁.toHomeomorph.apply_symm_apply _)
  let G : C(↥S × I, M) := ⟨fun v => ((κ.symm (H (g.symm v.1, v.2))) : M), by fun_prop⟩
  refine ⟨(g.symm.trans h).trans g, G, fun u v e => ?_, ?_, fun x => ?_, fun x => ?_⟩
  · have := Prod.ext_iff.1 (H.injective (κ.symm.injective (Subtype.ext e)))
    exact Prod.ext (g.symm.injective this.1) this.2
  · refine Subset.antisymm (range_subset_iff.2 fun v => (κ.symm _).2) fun y hy => ?_
    refine ⟨(g (H.symm (κ ⟨y, hy⟩)).1, (H.symm (κ ⟨y, hy⟩)).2), ?_⟩
    show ((κ.symm (H (g.symm _, _))) : M) = y
    rw [g.symm_apply_apply, H.apply_symm_apply, κ.symm_apply_apply]
  · show ((κ.symm (H (g.symm x, 0))) : M) = _
    rw [hH0]
    refine (congrArg Subtype.val (κ.symm_apply_apply _)).trans ?_
    show c (g (g.symm x), (1 : ℝ)) = _
    rw [g.apply_symm_apply]
  · show ((κ.symm (H (g.symm x, 1))) : M) = _
    rw [← hh]
    exact congrArg Subtype.val (κ.symm_apply_apply _)

end Collar

variable {M : Type} [TopologicalSpace M] [T2Space M] {X : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X]

/-- A collar and a cylinder between its ends glue to a bundle with the middle as a fibre. -/
private theorem exists_fibration_of_cylinder {c : X × ℝ → M} (hc : IsOpenEmbedding c)
    (φ : X ≃ₜ X) (H : C(X × I, M)) (hH : Injective H)
    (hrange : range H = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)
    (h0 : ∀ x, H (x, 0) = c (x, 1)) (h1 : ∀ x, H (x, 1) = c (φ x, -1)) :
    ∃ p : C(M, Circle), (∀ z, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
      p ⁻¹' {1} = range fun x => c (x, 0) := by
  let ga : X × I → M := fun v => c (v.1, 4 * (v.2 : ℝ))
  let gb : X × I → M := fun v => H (v.1, projIcc 0 1 zero_le_one (2 * (v.2 : ℝ) - 1 / 2))
  let gd : X × I → M := fun v => c (φ v.1, 4 * (v.2 : ℝ) - 4)
  have hga : Continuous ga := hc.continuous.comp (by fun_prop)
  have hgb : Continuous gb := by fun_prop
  have hgd : Continuous gd := hc.continuous.comp (by fun_prop)
  have hhi : Continuous fun v : X × I => if (v.2 : ℝ) ≤ 3 / 4 then gb v else gd v := by
    refine Continuous.if_le hgb hgd (by fun_prop) continuous_const fun v hv => ?_
    simp only [gb, gd, hv]
    rw [show (2 * (3 / 4 : ℝ) - 1 / 2) = 1 by norm_num, projIcc_right,
      show (4 * (3 / 4 : ℝ) - 4) = -1 by norm_num]
    exact h1 _
  let G : C(X × I, M) :=
    ⟨fun v => if (v.2 : ℝ) ≤ 1 / 4 then ga v else if (v.2 : ℝ) ≤ 3 / 4 then gb v else gd v, by
      refine Continuous.if_le hga hhi (by fun_prop) continuous_const fun v hv => ?_
      rw [if_pos (by rw [hv]; norm_num)]
      simp only [ga, gb, hv]
      rw [show (2 * (1 / 4 : ℝ) - 1 / 2) = 0 by norm_num, projIcc_left,
        show (4 * (1 / 4 : ℝ)) = 1 by norm_num]
      exact (h0 _).symm⟩
  have hband : ∀ x (s : ℝ), -1 < s → s < 1 → c (x, s) ∉ range H := fun x s hs hs' h =>
    (hrange.subset h) ⟨(x, s), ⟨mem_univ _, hs, hs'⟩, rfl⟩
  -- the values at the three parts of the interval
  have hGa : ∀ v : X × I, (v.2 : ℝ) < 1 / 4 → G v = ga v ∧ G v ∉ range H := fun v hv => by
    have e : G v = ga v := if_pos hv.le
    exact ⟨e, e ▸ hband _ _ (by linarith [v.2.2.1]) (by linarith)⟩
  have hGb : ∀ v : X × I, 1 / 4 ≤ (v.2 : ℝ) → (v.2 : ℝ) ≤ 3 / 4 → G v = gb v ∧ G v ∈ range H := by
    intro v hv hv'
    have e : G v = gb v := by
      show (if _ then _ else _) = _
      split_ifs with hle
      · obtain he : (v.2 : ℝ) = 1 / 4 := le_antisymm hle hv
        simp only [gb, he]
        rw [show (2 * (1 / 4 : ℝ) - 1 / 2) = 0 by norm_num, projIcc_left,
          show (4 * (1 / 4 : ℝ)) = 1 by norm_num]
        exact (h0 _).symm
      · rfl
    exact ⟨e, e ▸ mem_range_self _⟩
  have hGd : ∀ v : X × I, 3 / 4 < (v.2 : ℝ) → G v = gd v ∧ G v ∉ range H := fun v hv => by
    have e : G v = gd v := (if_neg (by linarith)).trans (if_neg (not_le.2 hv))
    exact ⟨e, e ▸ hband _ _ (by linarith) (by linarith [v.2.2.2])⟩
  have hs : Surjective G := by
    intro y
    by_cases hy : y ∈ range H
    · obtain ⟨⟨x, t⟩, rfl⟩ := hy
      have ht : (t : ℝ) / 2 + 1 / 4 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      refine ⟨(x, ⟨_, ht⟩), ?_⟩
      rw [(hGb _ (by dsimp; linarith [t.2.1]) (by dsimp; linarith [t.2.2])).1]
      simp only [gb]
      rw [show (2 * ((t : ℝ) / 2 + 1 / 4) - 1 / 2) = t by ring, projIcc_val]
    · rw [hrange] at hy
      obtain ⟨⟨x, s⟩, ⟨-, hs1, hs2⟩, rfl⟩ := not_not.1 hy
      by_cases hs0 : 0 ≤ s
      · refine ⟨(x, ⟨s / 4, by constructor <;> linarith⟩), ?_⟩
        rw [(hGa _ (by dsimp; linarith)).1]
        simp only [ga]
        rw [show 4 * (s / 4) = s by ring]
      · refine ⟨(φ.symm x, ⟨1 + s / 4, by constructor <;> linarith⟩), ?_⟩
        rw [(hGd _ (by dsimp; linarith)).1]
        simp only [gd, φ.apply_symm_apply]
        rw [show 4 * (1 + s / 4) - 4 = s by ring]
  have hwrap : ∀ y, G (φ y, 0) = G (y, 1) := fun y => by
    rw [(hGa (φ y, 0) (by norm_num)).1, (hGd (y, 1) (by norm_num)).1]
    simp [ga, gd]
  have hG : ∀ a b : X × I, G a = G b ↔
      MappingTorusB.SameOrbit φ.symm (a.1, (a.2 : ℝ)) (b.1, (b.2 : ℝ)) := by
    rintro ⟨x, t⟩ ⟨y, u⟩
    rw [MappingTorusB.sameOrbit_iff_of_mem_Icc φ.symm t.2 u.2]
    constructor
    · intro he
      have hiff : G (x, t) ∈ range H ↔ G (y, u) ∈ range H := he ▸ Iff.rfl
      rcases lt_or_ge (t : ℝ) (1 / 4) with ht | ht
      · obtain ⟨et, nt⟩ := hGa (x, t) ht
        rcases lt_or_ge (u : ℝ) (1 / 4) with hu | hu
        · rw [et, (hGa (y, u) hu).1] at he
          obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hc.injective he)
          exact Or.inl ⟨e1, by simpa using e2⟩
        rcases le_or_gt (u : ℝ) (3 / 4) with hu' | hu'
        · exact absurd (hiff.2 (hGb (y, u) hu hu').2) nt
        rw [et, (hGd (y, u) hu').1] at he
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hc.injective he)
        dsimp at e1 e2
        refine Or.inr (Or.inl ⟨by linarith [t.2.1, u.2.2], by linarith [t.2.1, u.2.2], ?_⟩)
        rw [e1, φ.symm_apply_apply]
      rcases le_or_gt (t : ℝ) (3 / 4) with ht' | ht'
      · obtain ⟨et, nt⟩ := hGb (x, t) ht ht'
        rcases lt_or_ge (u : ℝ) (1 / 4) with hu | hu
        · exact absurd (hiff.1 nt) (hGa (y, u) hu).2
        rcases le_or_gt (u : ℝ) (3 / 4) with hu' | hu'
        · rw [et, (hGb (y, u) hu hu').1] at he
          obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hH he)
          refine Or.inl ⟨e1, ?_⟩
          have e3 := congrArg Subtype.val e2
          simp only [projIcc_of_mem zero_le_one
            (show 2 * (t : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩),
            projIcc_of_mem zero_le_one
            (show 2 * (u : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)] at e3
          linarith
        · exact absurd (hiff.1 nt) (hGd (y, u) hu').2
      · obtain ⟨et, nt⟩ := hGd (x, t) ht'
        rcases lt_or_ge (u : ℝ) (1 / 4) with hu | hu
        · rw [et, (hGa (y, u) hu).1] at he
          obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hc.injective he)
          dsimp at e1 e2
          refine Or.inr (Or.inr ⟨by linarith [t.2.2, u.2.1], by linarith [t.2.2, u.2.1], ?_⟩)
          rw [← e1, φ.symm_apply_apply]
        rcases le_or_gt (u : ℝ) (3 / 4) with hu' | hu'
        · exact absurd (hiff.2 (hGb (y, u) hu hu').2) nt
        rw [et, (hGd (y, u) hu').1] at he
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hc.injective he)
        exact Or.inl ⟨φ.injective e1, by simpa using e2⟩
    · rintro (⟨rfl, htu⟩ | ⟨ht, hu, rfl⟩ | ⟨ht, hu, rfl⟩)
      · rw [Subtype.ext htu]
      · rw [show t = 0 from Subtype.ext ht, show u = 1 from Subtype.ext hu, ← hwrap,
          φ.apply_symm_apply]
      · rw [show t = 1 from Subtype.ext ht, show u = 0 from Subtype.ext hu, ← hwrap,
          φ.apply_symm_apply]
  obtain ⟨q, hq, hqG⟩ := MappingTorusB.exists_isPresentation_of_cylinder G hs hG
  let p : M → Circle := fun y =>
    Circle.exp (2 * Real.pi * (hq.rep 0 y).2)
  have hp : ∀ a : X × ℝ, p (q a) = Circle.exp (2 * Real.pi * a.2) := fun a => by
    obtain ⟨n, hn⟩ := hq.apply_eq_iff.1 (hq.apply_rep 0 (q a)).symm
    exact (MappingTorusB.exp_two_pi_mul_eq_iff.2 ⟨n, congrArg Prod.snd hn⟩).symm
  refine ⟨⟨p, hq.continuous_circle hp⟩, fun z => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hq.exists_trivialization hp z
    have hfib : range (fun x => q (x, MappingTorusB.circleTurn 0 z)) = p ⁻¹' {z} := by
      rw [← hq.preimage_singleton_exp hp, MappingTorusB.exp_circleTurn]
    exact ⟨e.transFiberHomeomorph
      ((hq.isEmbedding_slice (MappingTorusB.circleTurn 0 z)).toHomeomorph.trans
        (Homeomorph.setCongr hfib)), he⟩
  · show p ⁻¹' {1} = _
    rw [show (1 : Circle) = Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) by simp,
      hq.preimage_singleton_exp hp]
    refine congrArg range (funext fun x => ?_)
    rw [hqG (x, 0), (hGa (x, 0) (by norm_num)).1]
    simp [ga]

/-- **Recognition of a fibre.**  In a compact 3-manifold a connected proper surface that meets
the boundary, has a two-sided collar and a connected irreducible complement, and both whose
push-offs carry the fundamental group of the complement, is a fibre of a bundle over the
circle. -/
theorem exists_fibration_of_collar {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hconn : IsConnected S)
    (hbd : (S ∩ TopManifold.boundary 3 M).Nonempty)
    (hcompl : IsConnected Sᶜ) (hirr : Manifold3.IsIrreducible ↥Sᶜ)
    {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c) (hc0 : ∀ x : ↥S, c (x, 0) = x)
    (hπ : ∀ t : ℝ, t = 1 ∨ t = -1 → ∀ j : C(↥S, ↥Sᶜ), (∀ x, (j x : M) = c (x, t)) →
      ∀ x, Bijective (FundamentalGroup.map j x)) :
    ∃ p : C(M, Circle), (∀ z, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
      p ⁻¹' {1} = S := by
  have := hM.t2Space
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS.2.1.isCompact
  obtain ⟨φ, H, hH, hrange, h0, h1⟩ :=
    exists_cylinder hM hS hconn hbd hcompl hirr hc hc0 hπ
  obtain ⟨p, hp, hp1⟩ := exists_fibration_of_cylinder hc φ H hH hrange h0 h1
  refine ⟨p, hp, hp1.trans ?_⟩
  rw [funext fun x => hc0 x]
  exact Subtype.range_coe

/-- **The recognition in an exterior adapted to a surface.**  If the part of the surface in an
adapted exterior of a link is a connected proper surface with a two-sided collar and connected
complement, both push-offs into which are bijective on fundamental groups, then it is a fibre of
a bundle over the circle. -/
theorem exists_fibration_of_adapted {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : L.IsExteriorAdaptedTo F E)
    (hM : TopManifold.IsTopologicalManifold 3 E) {S : Set E} (hSF : S = Subtype.val ⁻¹' F)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hconn : IsConnected S)
    (hbd : (S ∩ TopManifold.boundary 3 E).Nonempty) (hcompl : IsConnected Sᶜ)
    {c : ↥S × ℝ → E} (hc : IsOpenEmbedding c) (hc0 : ∀ x : ↥S, c (x, 0) = x)
    (hπ : ∀ t : ℝ, t = 1 ∨ t = -1 → ∀ j : C(↥S, ↥Sᶜ), (∀ x, (j x : E) = c (x, t)) →
      ∀ x, Bijective (FundamentalGroup.map j x)) :
    ∃ p : C(E, Circle), (∀ z, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
      p ⁻¹' {1} = S := by
  have : CompactSpace E := compactSpace_exterior h
  exact exists_fibration_of_collar hM hS hconn hbd hcompl
    (isIrreducible_compl_surface h hSF hconn (hbd.mono inter_subset_right)) hc hc0 hπ

end SkeinStructure.Fibre
