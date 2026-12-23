/-
Two-sided and properly embedded surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Two-sided and properly embedded surfaces in the two parts of the library

A bicollar over `[-1, 1]` that respects the boundary restricts to an open bicollar over `(-1, 1)`
by invariance of domain, and an open bicollar contains such a closed one.  A closed surface with
open local bicollars is a proper submanifold, with the charts that the bicollars give.

## Main results

* `Manifold3.isTwoSided_iff_other`: the two notions of two-sidedness agree for surfaces.
* `Canon.IsProperlyEmbeddedSurface.isProperSubmanifold`: a properly embedded surface of the other
  part of the library is a proper submanifold.
* `TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface`: a two-sided proper submanifold is a
  properly embedded surface of the other part of the library.
-/

open Set Topology TopManifold

noncomputable section

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A two-sided subset of the other part of the library is two-sided in this one. -/
theorem IsTwoSided.toManifold3 (h : IsTwoSided S) : Manifold3.IsTwoSided S := by
  obtain ⟨c, hc, hc₀⟩ := h
  let z : ℝ := (orderIsoIooNegOneOne ℝ).toHomeomorph.symm ⟨0, by simp⟩
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    (Homeomorph.addRight z).trans (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hφ : φ 0 = ⟨0, by simp⟩ := by simp [φ, z]
  have h2 := Manifold3.isTwoSided_range_of_isOpenEmbedding_real
    (hc.comp ((Homeomorph.refl S).prodCongr φ).isOpenEmbedding)
  convert h2 using 1
  ext x
  simp [hφ, hc₀]

/-- A chart adapted to `T` is, near a point of an open set on which `T` and `S` agree, a chart
adapted to `S`. -/
theorem exists_chart_of_inter_eq {H : Type*} [TopologicalSpace H] {T W : Set M} {P : Set H}
    {Φ : OpenPartialHomeomorph M H} {x : M} (hx : x ∈ Φ.source)
    (hΦ : Φ '' (Φ.source ∩ T) = Φ.target ∩ P) (hW : IsOpen W) (hxW : x ∈ W)
    (hST : S ∩ W = T ∩ W) :
    ∃ Φ' : OpenPartialHomeomorph M H, x ∈ Φ'.source ∧ Φ' x = Φ x ∧
      Φ' '' (Φ'.source ∩ S) = Φ'.target ∩ P := by
  refine ⟨Φ.restrOpen W hW, ⟨hx, hxW⟩, rfl, ?_⟩
  ext v
  constructor
  · rintro ⟨y, ⟨⟨hy, hyW⟩, hyS⟩, rfl⟩
    refine ⟨(Φ.restrOpen W hW).map_source ⟨hy, hyW⟩, ?_⟩
    exact ((hΦ.subset ⟨y, ⟨hy, (hST.subset ⟨hyS, hyW⟩).1⟩, rfl⟩)).2
  · rintro ⟨⟨hv, hvW⟩, hvP⟩
    obtain ⟨y, ⟨hy, hyT⟩, rfl⟩ := hΦ.superset ⟨hv, hvP⟩
    have hyW : y ∈ W := by simpa [Φ.left_inv hy] using hvW
    exact ⟨y, ⟨⟨hy, hyW⟩, (hST.superset ⟨hyT, hyW⟩).1⟩, rfl⟩

/-- The middle level of the product of a surface with the line has a boundary chart at each
boundary point. -/
theorem hasBoundaryChartAt_prod_zero {Y : Type*} [TopologicalSpace Y]
    {e : OpenPartialHomeomorph Y (EuclideanHalfSpace 2)} {y : Y} (hy : y ∈ e.source)
    (h0 : (e y).val 0 = 0) :
    TopManifold.HasBoundaryChartAt 3 2 (univ ×ˢ {(0 : ℝ)} : Set (Y × ℝ)) (y, 0) := by
  refine ⟨two_pos, prodLineChart e, by simp [hy], ?_, ?_⟩
  · exact (prodLineChart_apply_zero e (y, 0)).trans h0
  have key : ∀ p : Y × ℝ,
      (prodLineChart e p).val ∈ TopManifold.coordPlane 3 2 ↔ p.2 = 0 := fun p => by
    have hlast : (prodLineChart e p).val (Fin.last 2) = p.2 := by
      change Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (e p.1).val) p.2 (Fin.last 2) = p.2
      simp only [Fin.snoc_last]
    rw [← hlast]
    refine ⟨fun h => h _ (by simp), fun h i hi => ?_⟩
    rwa [show i = Fin.last 2 from le_antisymm (Fin.le_last i) (Fin.le_def.2 (by simpa using hi))]
  ext v
  constructor
  · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩
    exact ⟨(prodLineChart e).map_source hp, (key p).2 (by simpa using hpS)⟩
  · rintro ⟨hv, hvP⟩
    refine ⟨(prodLineChart e).symm v, ⟨(prodLineChart e).map_target hv, ?_⟩,
      (prodLineChart e).right_inv hv⟩
    refine ⟨mem_univ _, (key _).1 ?_⟩
    rwa [(prodLineChart e).right_inv hv]

/-- A properly embedded surface of the other part of the library is a proper submanifold. -/
theorem IsProperlyEmbeddedSurface.isProperSubmanifold (h : IsProperlyEmbeddedSurface S) :
    TopManifold.IsProperSubmanifold 3 2 S := by
  refine ⟨by norm_num, h.isClosed, fun x hx => ?_⟩
  obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := h.isLocallyBicollared ⟨x, hx⟩
  let z : ℝ := (orderIsoIooNegOneOne ℝ).toHomeomorph.symm ⟨0, by simp⟩
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    (Homeomorph.addRight z).trans (orderIsoIooNegOneOne ℝ).toHomeomorph
  let g : U × ℝ → M := fun p => c (p.1, φ p.2)
  have hg : IsOpenEmbedding g := hc.comp ((Homeomorph.refl U).prodCongr φ).isOpenEmbedding
  have hg₀ : ∀ u : U, g (u, 0) = u.1 := fun u => by
    have hφ : φ 0 = ⟨0, by simp⟩ := by simp [φ, z]
    simp only [g, hφ, hc₀]
  have hpre : g ⁻¹' (Subtype.val '' U) = univ ×ˢ {(0 : ℝ)} := by
    ext ⟨u, t⟩
    simp only [mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and]
    refine ⟨fun ⟨s, hs, hst⟩ => ?_, fun ht => ⟨u.1, u.2, by rw [ht, hg₀]⟩⟩
    have : g (u, t) = g (⟨s, hs⟩, 0) := by rw [hg₀, hst]
    exact (Prod.ext_iff.1 (hg.injective this)).2
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU
  have hxW : x ∈ W := hWU.superset hxU
  have hST : S ∩ W = Subtype.val '' U ∩ W := by
    ext y
    constructor
    · rintro ⟨hy, hyW⟩
      exact ⟨⟨⟨y, hy⟩, hWU.subset hyW, rfl⟩, hyW⟩
    · rintro ⟨⟨s, -, rfl⟩, hsW⟩
      exact ⟨s.2, hsW⟩
  obtain ⟨e, he⟩ := h.isSurface.exists_chart ⟨x, hx⟩
  let V : TopologicalSpace.Opens S := ⟨U, hU⟩
  have hne : Nonempty V := ⟨⟨⟨x, hx⟩, hxU⟩⟩
  let e' : OpenPartialHomeomorph U (EuclideanHalfSpace 2) :=
    (V.openPartialHomeomorphSubtypeCoe hne).trans e
  have he' : (⟨⟨x, hx⟩, hxU⟩ : U) ∈ e'.source := ⟨mem_univ _, he⟩
  by_cases h0 : (e' ⟨⟨x, hx⟩, hxU⟩).val 0 = 0
  · right
    have hb := hasBoundaryChartAt_prod_zero (Y := U) he' h0
    rw [← hpre] at hb
    obtain ⟨hk, Φ, hxΦ, hΦ0, hΦ⟩ := hb.of_isOpenEmbedding hg
    rw [hg₀] at hxΦ hΦ0
    obtain ⟨Φ', hx', hval, hΦ'⟩ := exists_chart_of_inter_eq hxΦ hΦ hW hxW hST
    exact ⟨hk, Φ', hx', by rw [hval]; exact hΦ0, hΦ'⟩
  · left
    obtain ⟨ψ, hψ⟩ := (OpenPartialHomeomorph.mem_manifoldInterior_iff e' he').2
      (mem_manifoldInterior_of_pos (lt_of_le_of_ne (e' _).2 (Ne.symm h0)))
    have hb := TopManifold.hasFlatChartAt_prod_singleton ψ
      TopManifold.realEuclidean.toOpenPartialHomeomorph hψ (p := (0 : ℝ)) (by simp)
      TopManifold.realEuclidean_zero
    rw [← hpre] at hb
    obtain ⟨Φ, hxΦ, hΦ⟩ := hb.of_isOpenEmbedding hg
    rw [hg₀] at hxΦ
    obtain ⟨Φ', hx', -, hΦ'⟩ := exists_chart_of_inter_eq hxΦ hΦ hW hxW hST
    exact ⟨Φ', hx', hΦ'⟩

end Canon

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A two-sided surface in a 3-manifold is two-sided in the sense of the other part of the library: the open
part of its bicollar is open in the manifold, by invariance of domain. -/
theorem IsTwoSided.toOther (h : IsTwoSided S) (hM : IsTopologicalManifold 3 M)
    (hS : IsTopologicalManifold 2 S) : Canon.IsTwoSided S := by
  obtain ⟨b, hb, h0, hn, himg⟩ := isTwoSided_iff.1 h
  let c : S × Ioo (-1 : ℝ) 1 → M := fun p => b (p.1, inclusion Ioo_subset_Icc_self p.2)
  let φ : S × ℝ ≃ₜ S × Ioo (-1 : ℝ) 1 :=
    (Homeomorph.refl S).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hc : Continuous c := hb.continuous.comp
    (continuous_fst.prodMk
      ((continuous_inclusion Ioo_subset_Icc_self).comp continuous_snd))
  have hci : Function.Injective c := fun p q hpq => by
    have := hb.injective hpq
    exact Prod.ext (Prod.ext_iff.1 this).1
      (inclusion_injective Ioo_subset_Icc_self (Prod.ext_iff.1 this).2)
  have hopen : IsOpenMap (c ∘ φ) := by
    refine Canon.isOpenMap_of_injective_boundary (X := S × ℝ) hS.toOther.prod_real hM.toOther
      (hc.comp φ.continuous) (hci.comp φ.injective) fun p hp => ?_
    rw [← hM.boundary_eq_other]
    refine (himg p.1 _).2 ((h.mem_boundary_iff p.1 (hS.exists_halfSpace_chart p.1)).2 ?_)
    rw [hS.boundary_eq_other]
    exact hS.toOther.mem_manifoldBoundary_prod_real_iff.1 hp
  have hopen' : IsOpenMap c := by
    have := hopen.comp φ.symm.isOpenMap
    simpa [Function.comp_def] using this
  exact ⟨c, .of_continuous_injective_isOpenMap hc hci hopen', fun x => h0 x _ rfl⟩

/-- For surfaces in 3-manifolds the two notions of two-sidedness agree. -/
theorem isTwoSided_iff_other (hM : IsTopologicalManifold 3 M) (hS : IsTopologicalManifold 2 S) :
    IsTwoSided S ↔ Canon.IsTwoSided S :=
  ⟨fun h => h.toOther hM hS, fun h => h.toManifold3⟩

/-- A closed two-sided surface in a 3-manifold is properly embedded in the sense of the other
part of the library. -/
theorem IsTwoSided.isProperlyEmbeddedSurface (h : IsTwoSided S) (hM : IsTopologicalManifold 3 M)
    (hS : IsTopologicalManifold 2 S) (hc : IsClosed S) : Canon.IsProperlyEmbeddedSurface S :=
  have h2 := (h.toOther hM hS).isLocallyBicollared
  ⟨hc, hS.toOther, h2.image_manifoldBoundary_eq hS.toOther, h2⟩

/-- A two-sided proper submanifold of a 3-manifold is a properly embedded surface in the sense of
the other part of the library. -/
theorem _root_.TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface
    (h : TopManifold.IsProperSubmanifold 3 2 S) (h2 : IsTwoSided S)
    (hM : IsTopologicalManifold 3 M) : Canon.IsProperlyEmbeddedSurface S :=
  h2.isProperlyEmbeddedSurface hM (h.isTopologicalManifold hM) h.2.1

end Manifold3
