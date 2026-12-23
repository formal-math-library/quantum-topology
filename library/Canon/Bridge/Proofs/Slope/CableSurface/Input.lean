/-
Essential surfaces of a knot as two-sided injective surfaces, with the same ratio.
-/
import Canon.Bridge.Proofs.Manifold3.DoubleCount
import Canon.Bridge.Proofs.Manifold3.DoubleSheets
import Canon.Bridge.Proofs.Slope.OrientableSlope
import Canon.Bridge.Proofs.Slope.SurfaceRatio
import Canon.Bridge.Proofs.Topology.SurfaceDoubleCover
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio

/-!
# Two-sided surfaces of the ratio of an essential surface

An essential surface of slope `r` in the exterior of a tube of a knot, or the double of it when it
is one-sided, is a two-sided injective and boundary injective surface with the same ratio
`χ / (|∂S| b)`: the double has twice the Euler characteristic and twice as many boundary circles.
It has no spherical component when the surface has none.

## Main results

* `Manifold3.IsEssentialSurface.exists_twoSided_injective`
* `Knot.Tube.exists_twoSided_injective`
-/

noncomputable section

open Set Function Topology
open scoped Manifold

namespace Manifold3

variable {A : Set Canon.SphereThree} {S : Set A}

/-- An essential surface with boundary circles of one slope on the boundary torus of a part of the
sphere, or its double, is two-sided and injective, with the same ratio. -/
theorem IsEssentialSurface.exists_twoSided_injective [CompactSpace A] (hS : IsEssentialSurface S)
    {T : Canon.Torus → A} (hT : IsEmbedding T) (hTr : range T = TopManifold.boundary 3 A) {r : ℚ}
    (hne : (T ⁻¹' S).Nonempty)
    (hrep : ∀ a ∈ T ⁻¹' S, (Canon.Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
      (connectedComponentIn (T ⁻¹' S) a)) :
    ∃ D : Set A, Canon.IsProperlyEmbeddedSurface D ∧ Canon.IsTwoSided D ∧
      Canon.IsPi1Injective D ∧ Canon.IsBoundaryPi1Injective D ∧ (T ⁻¹' D).Nonempty ∧
      (∀ a ∈ T ⁻¹' D, (Canon.Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
        (connectedComponentIn (T ⁻¹' D) a)) ∧
      ((∀ y : S, IsEmpty
          (connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
        ∀ y : D, IsEmpty
          (connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∃ χ : ℤ, Canon.HasEulerChar D χ ∧
        (χ : ℚ) / ((Nat.card (ConnectedComponents (T ⁻¹' D)) : ℚ) * r.den) =
          eulerSlopeRatio S r.den := by
  obtain ⟨hSp, -, htwo, hone, hM⟩ := hS
  have hS2 := TopManifold.IsProperSubmanifold.isTopologicalManifold hSp hM
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSp.2.1.isCompact
  have hfst : IsLocalHomeomorph (Prod.fst : S × Bool → S) :=
    isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => by
      have hU : IsOpen ((univ : Set S) ×ˢ ({z.2} : Set Bool)) :=
        isOpen_univ.prod (isOpen_discrete _)
      refine ⟨_, hU.mem_nhds ⟨trivial, rfl⟩, .of_continuous_injective_isOpenMap
        (continuous_fst.comp continuous_subtype_val) (fun a b e => ?_)
        (isOpenMap_fst.comp hU.isOpenMap_subtype_val)⟩
      exact Subtype.ext (Prod.ext e (a.2.2.trans b.2.2.symm))
  obtain ⟨χ, hχ, -⟩ := Canon.exists_hasEulerChar_of_two_sheeted (E := S × Bool) hS2.toOther
    (p := Prod.fst) (isLocalHomeomorph_iff_isCoveringMap.1 hfst) fun x => by
      rw [Nat.card_congr
        { toFun := fun z => z.1.2
          invFun := fun b => ⟨(x, b), rfl⟩
          left_inv := fun z => Subtype.ext (Prod.ext z.2.symm rfl)
          right_inv := fun _ => rfl }]
      simp
  have hratio : eulerSlopeRatio S r.den =
      (χ : ℚ) / ((Nat.card (ConnectedComponents (T ⁻¹' S)) : ℚ) * r.den) := by
    rw [eulerSlopeRatio, AlgebraicTopology.eulerCharacteristic_eq_other,
      hχ.eulerCharacteristic_eq, numBoundaryComponents_eq_natCard hSp hT hTr, Int.cast_natCast]
  -- the surface and its double
  obtain ⟨D, hDp, h2, hlD, hbD, hneD, hrepD, hsph, χD, hχD, hr⟩ :
      ∃ D : Set A, TopManifold.IsProperSubmanifold 3 2 D ∧ Canon.IsTwoSided D ∧
        IsLoopIncompressible D ∧ IsBoundaryIncompressible D ∧
        (T ⁻¹' D).Nonempty ∧
        (∀ a ∈ T ⁻¹' D, (Canon.Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
          (connectedComponentIn (T ⁻¹' D) a)) ∧
        ((∀ y : S, IsEmpty
            (connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
          ∀ y : D, IsEmpty
            (connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
        ∃ χ : ℤ, Canon.HasEulerChar D χ ∧
          (χ : ℚ) / ((Nat.card (ConnectedComponents (T ⁻¹' D)) : ℚ) * r.den) =
            eulerSlopeRatio S r.den := by
    by_cases h : IsTwoSided S
    · exact ⟨S, hSp, h.toOther hM hS2, (htwo h).1, (htwo h).2, hne, hrep, id, χ, hχ, hratio.symm⟩
    obtain ⟨D, hSD, hDp, hl, hb⟩ := hone h
    have h2 := hSD.isTwoSided_other hM.toOther hDp
    obtain ⟨hneD, hrepD⟩ := hSD.isRepresentedBy hM hSp hDp hT hTr hne hrep
    obtain ⟨τ, g, hτ, hfix, hg, hcl, h1, hinj, hgS, hfr, -⟩ := hSD
    have : CompactSpace D := isCompact_iff_compactSpace.1 hDp.2.1.isCompact
    refine ⟨D, hDp, h2, hl, hb, hneD, hrepD,
      TubularBoundary.isEmpty_component_homeomorph_sphere hM hSp hDp hτ hfix hg hcl h1 hinj hgS
        hfr, 2 * χ, ?_, ?_⟩
    · refine hχ.of_isLocalHomeomorph_two hS2.toOther
        (TubularBoundary.isLocalHomeomorph_proj hτ hfix hg hcl hinj hgS) fun s => ?_
      obtain ⟨d, hd⟩ := TubularBoundary.surjective_proj (h := g) hgS s
      have hfib : TubularBoundary.proj g hgS ⁻¹' {s} = {d, τ d} := by
        ext d'
        rw [mem_preimage, mem_singleton_iff, ← hd, mem_insert_iff, mem_singleton_iff]
        constructor
        · exact fun e' => (TubularBoundary.proj_eq_proj_iff hinj hgS).1 e'.symm
        · rintro (rfl | rfl)
          · rfl
          · exact TubularBoundary.proj_tau hinj hgS d
      rw [hfib, Nat.card_coe_set_eq, ncard_pair (hfix d).symm]
    · rw [TubularBoundary.natCard_boundaryCircles hM hSp hDp hτ hfix hg hcl h1 hinj hgS hfr hT hTr
        hrep hrepD, hratio]
      push_cast
      rw [mul_assoc, mul_div_mul_left _ _ (two_ne_zero (α := ℚ))]
  have hP := TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface hDp h2.toManifold3 hM
  have hinj := (isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther hP h2).1 hlD
  obtain ⟨o⟩ := nonempty_orientation_of_sphere hM
  have hbR := hbD.rel_of_isRepresentedBy hM o hDp h2 hinj hT hTr hrepD
  refine ⟨D, hP, h2, hinj, ?_, hneD, hrepD, hsph, χD, hχD, hr⟩
  have hbM := hM.boundary_eq_other
  have hbD' : ∀ z : D, z ∈ Canon.manifoldBoundary 2 D ↔ (z : A) ∈ TopManifold.boundary 3 A :=
    fun z => by
      rw [← (hDp.isTopologicalManifold hM).boundary_eq_other]
      exact hDp.mem_boundary_subtype_iff z
  rintro x y hx hy α ⟨β, hβ, hαβ⟩
  obtain ⟨β', hβ', hh⟩ := hbR x y α ((hbD' x).1 hx) ((hbD' y).1 hy)
    ⟨β, range_subset_iff.2 fun t => hbM.symm ▸ hβ t, hαβ⟩
  exact ⟨β', fun t => (hbD' _).2 (hβ' t), hh⟩

end Manifold3

namespace Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- An essential surface of slope `p / q` in the exterior of a tube of a knot gives a two-sided
injective surface of that slope and of the same ratio in the exterior of its solid torus. -/
theorem Tube.exists_twoSided_injective (T : Tube K) {S : Set ↥T.exterior}
    (hS : Manifold3.IsEssentialSurface S) {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (hcurves : T.HasSlopeCurves (Subtype.val '' S) p q) {r : ℚ} (hr : r = p / q) :
    ∃ D : Set (Canon.knotExterior T.solidTorus), Canon.IsProperlyEmbeddedSurface D ∧
      Canon.IsTwoSided D ∧ Canon.IsPi1Injective D ∧ Canon.IsBoundaryPi1Injective D ∧
      (T.isTube_solidTorus.isTubeFamily.boundaryTorus () ⁻¹' D).Nonempty ∧
      (∀ a ∈ T.isTube_solidTorus.isTubeFamily.boundaryTorus () ⁻¹' D,
        (Canon.Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
          (connectedComponentIn (T.isTube_solidTorus.isTubeFamily.boundaryTorus () ⁻¹' D) a)) ∧
      ((∀ y : S, IsEmpty
          (connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
        ∀ y : D, IsEmpty
          (connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∃ χ : ℤ, Canon.HasEulerChar D χ ∧
        (χ : ℚ) / ((Canon.numBoundaryCircles T.isTube_solidTorus D : ℚ) * r.den) =
          eulerSlopeRatio S r.den := by
  have hτ := T.isTube_solidTorus
  have := hτ.compactSpace_knotExterior
  set b := T.isTube_solidTorus.isTubeFamily.boundaryTorus ()
  have hbe : IsEmbedding b := Canon.StateSurface.isEmbedding_boundaryTorus hτ
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior Canon.manifoldInterior_sphereThree)
  have hbr : range b = TopManifold.boundary 3 (Canon.knotExterior T.solidTorus) := by
    rw [hM.boundary_eq_other,
      hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree]
  let e : Canon.knotExterior T.solidTorus ≃ₜ ↥T.exterior :=
    Homeomorph.setCongr T.knotExterior_solidTorus
  have hpre : b ⁻¹' (e.symm '' S) = T.boundaryParam 0 1 ⁻¹' (Subtype.val '' S) := by
    have hval : ∀ t, ((e (b t) : ↥T.exterior) : Metric.sphere _ _) = T.boundaryParam 0 1 t :=
      fun t => (T.solidTorus_boundaryMap t).trans (by simp [Tube.boundaryParam, Tube.circleTube])
    ext t
    constructor
    · rintro ⟨y, hy, hyt⟩
      exact ⟨y, hy, by rw [← hval, ← hyt, e.apply_symm_apply]⟩
    · rintro ⟨y, hy, hyt⟩
      exact ⟨y, hy, e.injective ((e.apply_symm_apply y).trans
        (Subtype.ext (hyt.trans (hval t).symm)))⟩
  have hrep : ∀ t ∈ b ⁻¹' (e.symm '' S), (Canon.Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
      (connectedComponentIn (b ⁻¹' (e.symm '' S)) t) := fun t ht => by
    rw [hpre] at ht ⊢
    rw [hr, Canon.ofRat_div_eq_ofCoprime hpq hq]
    exact T.isRepresentedBy_preimage_torusMap hpq hcurves ht
  have hne : (b ⁻¹' (e.symm '' S)).Nonempty := by
    rw [hpre]
    obtain ⟨_, hy, hyT⟩ := hcurves.1
    obtain ⟨t, rfl⟩ := (T.range_boundaryParam 0 (Or.inl rfl)).superset hyT
    exact ⟨t, hy⟩
  obtain ⟨D, hP, h2, hi, hb, hn, hrepD, hsph, χ, hχ, hratio⟩ :=
    (hS.image e.symm).exists_twoSided_injective hbe hbr hne hrep
  refine ⟨D, hP, h2, hi, hb, hn, hrepD, fun h => hsph fun y => ⟨fun g => ?_⟩, χ, hχ, ?_⟩
  · obtain ⟨_, x, hx, rfl⟩ := y
    let i : S ≃ₜ ↥(e.symm '' S) := e.symm.image S
    have hi : i '' connectedComponent (⟨x, hx⟩ : S) =
        connectedComponent (⟨e.symm x, x, hx, rfl⟩ : ↥(e.symm '' S)) := by
      rw [← connectedComponentIn_univ, i.image_connectedComponentIn (mem_univ _), image_univ,
        i.surjective.range_eq, connectedComponentIn_univ]
      rfl
    exact (h ⟨x, hx⟩).false ((i.image _).trans ((Homeomorph.setCongr hi).trans g))
  · refine hratio.trans ?_
    have hex : AlgebraicTopology.eulerCharacteristic ↥(e.symm '' S) =
        AlgebraicTopology.eulerCharacteristic ↥S :=
      AlgebraicTopology.eulerCharacteristic_congr (e.symm.image S).symm
    have hnum : Surface.numBoundaryComponents ↥(e.symm '' S) = Surface.numBoundaryComponents ↥S :=
      Surface.numBoundaryComponents_congr (e.symm.image S).symm
    rw [eulerSlopeRatio, eulerSlopeRatio, hex, hnum]

end Knot

end
