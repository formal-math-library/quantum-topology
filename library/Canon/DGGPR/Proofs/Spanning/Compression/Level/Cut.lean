/-
The surgered cylinder cut at its middle level.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LineOrientation
import Canon.DGGPR.Proofs.Spanning.Compression.Level.BareSurgery
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Bicollar
import Canon.Lemmas.Bordism.CutBoth

/-!
# The two halves of the surgered cylinder

The cylinder over a decorated surface surgered along a band is cut at its middle level into a
lower and an upper bordism, with the cut and capped surface between them.  Their collars at the
cut are the halves of a bicollar which is the product with time away from the centres of the caps
and the product with the new core near them.

## Main definitions

* `DGGPR.Spanning.cutSurface`: the cut and capped surface in this library.
* `DGGPR.Spanning.BandSurgery.LevelCut`: the two halves with their inclusions.

## Main results

* `DGGPR.Spanning.BandSurgery.nonempty_levelCut`.
-/

open scoped Manifold ContDiff Real
open Set Function Filter Topology BordismB

noncomputable section

universe u

namespace DGGPR.Spanning

variable {C : Type u} {S : DecoratedSurface C}
  {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier}

/-- The cut and capped surface, oriented as a surface of this library. -/
abbrev cutSurface (c : γ.CutAndCap) : ClosedOrientedManifold 2 :=
  ClosedOrientedManifold.ofOther c.surface

/-- A component is not contained in a band. -/
theorem not_connectedComponent_subset_band {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {e : ℝ × ℝ → M} (he : Canon.IsAnnularBand (𝓡 2) e) (x : M) :
    ¬ connectedComponent x ⊆ range e := fun h => by
  have hx : range e = connectedComponent x :=
    ((isPreconnected_range he.contMDiff.continuous).subset_connectedComponent
      (h mem_connectedComponent)).antisymm h
  have hc : IsCompact (range e) := hx ▸ isClosed_connectedComponent.isCompact
  obtain ⟨n, hn⟩ := hc.elim_directed_cover (fun n : ℕ => e '' (univ ×ˢ Ioo (-(n : ℝ)) n))
    (fun n => (Canon.IsAnnularBand.isLocalDiffeomorph he).isLocalHomeomorph.isOpenMap _
      (isOpen_univ.prod isOpen_Ioo))
    (by
      rintro _ ⟨q, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt |q.2|
      exact mem_iUnion.2 ⟨n, q, ⟨mem_univ _, abs_lt.1 hn⟩, rfl⟩)
    (directed_of_isDirected_le fun m n hmn => image_mono (prod_mono subset_rfl
      (Ioo_subset_Ioo (neg_le_neg (Nat.cast_le.2 hmn)) (Nat.cast_le.2 hmn))))
  obtain ⟨q, ⟨-, hq⟩, hqe⟩ := hn (mem_range_self (f := e) ((0 : ℝ), (n : ℝ)))
  exact hq.2.ne (he.injective_mod q (0, (n : ℝ)) hqe).1

namespace BandSurgery

open Canon.DecoratedSurface.BandSurgery (capTurn)
open Canon.SimpleClosedCurve.CutAndCap (capMap)

/-- **The surgered cylinder cut at its middle level**: the halves below and above, glued along the
cut and capped surface, with a bicollar of the cut. -/
structure LevelCut (B : BandSurgery S) (c : γ.CutAndCap) where
  /-- The half below. -/
  lower : BordismB S.surface (cutSurface c)
  /-- The half above. -/
  upper : BordismB (cutSurface c) S.surface
  /-- The inclusion of the half below. -/
  lowerMap : lower.carrier → B.manifold.carrier
  /-- The inclusion of the half above. -/
  upperMap : upper.carrier → B.manifold.carrier
  isGluing : IsGluing lower upper B.manifold lowerMap upperMap
  contMDiff_lowerMap : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ lowerMap
  contMDiff_upperMap : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ upperMap
  /-- The width of the bicollar. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 8
  /-- The bicollar. -/
  bicollar : ℝ × (cutSurface c).carrier → B.manifold.carrier
  isLocalDiffeomorphAt_bicollar : ∀ p : ℝ × (cutSurface c).carrier, |p.1| < width →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ bicollar p
  injOn_bicollar : InjOn bicollar {p | |p.1| < width}
  preservesAt_bicollar : ∀ p : ℝ × (cutSurface c).carrier, |p.1| < width →
    (Manifold.lineOrientation.prod (cutSurface c).orientation).PreservesAt B.manifold.orientation
      bicollar p
  /-- Off the discs of radius `1 / 4` about the centres the bicollar is the product with time. -/
  bicollar_flat : ∀ y, (∀ b, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 1 / 4 →
      capMap c (b, v) ≠ y) → ∀ t : Icc (0 : ℝ) 1, |(t : ℝ) - 1 / 2| < width →
        bicollar ((t : ℝ) - 1 / 2, y) = B.carry (cylinderSwap S.surface (c.invFun y, t))
  /-- Near the centres the bicollar is the product with the new core. -/
  bicollar_cap : ∀ b, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 / 8 → ∀ u : ℝ, |u| < width →
    bicollar (u, capMap c (b, v)) = B.coreTube
      (Circle.exp (capTurn b + ((B.sign : ℤ) : ℝ) * Real.cos (capTurn b) * Real.arcsin u),
        Complex.orthonormalBasisOneI.repr.symm v)
  lowerMap_outCollar : ∃ ε > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × (cutSurface c).carrier,
    p.1.1 0 < ε → lowerMap (lower.outCollar p) = bicollar (-(p.1.1 0), p.2)
  upperMap_inCollar : ∃ ε > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × (cutSurface c).carrier,
    p.1.1 0 < ε → upperMap (upper.inCollar p) = bicollar (p.1.1 0, p.2)
  /-- The half below holds the cylinder up to time `1 / 2`. -/
  carry_mem_range_lowerMap_iff : ∀ p : S.surface.carrier × Icc (0 : ℝ) 1,
    cylinderSwap S.surface p ∈ B.exterior →
      (B.carry (cylinderSwap S.surface p) ∈ range lowerMap ↔ (p.2 : ℝ) ≤ 1 / 2)
  /-- The half above holds the cylinder from time `1 / 2`. -/
  carry_mem_range_upperMap_iff : ∀ p : S.surface.carrier × Icc (0 : ℝ) 1,
    cylinderSwap S.surface p ∈ B.exterior →
      (B.carry (cylinderSwap S.surface p) ∈ range upperMap ↔ 1 / 2 ≤ (p.2 : ℝ))
  /-- The half below holds the new tube where the signed sine of the angle is not positive. -/
  coreTube_mem_range_lowerMap_iff : ∀ q : Circle × ℂ,
    B.coreTube q ∈ range lowerMap ↔ ((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im ≤ 0
  /-- The half above holds the new tube where the signed sine of the angle is not negative. -/
  coreTube_mem_range_upperMap_iff : ∀ q : Circle × ℂ,
    B.coreTube q ∈ range upperMap ↔ 0 ≤ ((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im

theorem carry_cylinderSwap (B : BandSurgery S) (p : S.surface.carrier × Icc (0 : ℝ) 1) :
    B.carry (cylinderSwap S.surface p) = ofOtherDiffeomorph B.surgered (B.glue p) := by
  rw [carry, Diffeomorph.symm_apply_apply]

/-- A bicollar in the model of the other part of the library preserves orientation in this one. -/
theorem preservesAt_ofOtherDiffeomorph_comp {B : BandSurgery S} {c : γ.CutAndCap}
    {β : ℝ × c.surface.carrier → B.surgered.carrier} {p : ℝ × (cutSurface c).carrier}
    (hβ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (Canon.collarModel 2) ∞ β p)
    (h : Canon.PreservesOrientationAt
      (c.surface.orientation.prod Canon.ManifoldOrientation.real) B.surgered.orientation
      (fun q : c.surface.carrier × ℝ => β (q.2, q.1)) (p.2, p.1)) :
    (Manifold.lineOrientation.prod (cutSurface c).orientation).PreservesAt B.manifold.orientation
      (ofOtherDiffeomorph B.surgered ∘ β) p := by
  have hsw : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 2) ∞
      (β ∘ Prod.swap) (p.2, p.1) :=
    ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) c.surface.carrier ℝ ∞).isLocalDiffeomorph (p.2, p.1)).comp
      _ _ hβ
  have h₁ : ((cutSurface c).orientation.prod Manifold.lineOrientation).PreservesAt
      (Manifold.Orientation.ofOther B.surgered.orientation) (β ∘ Prod.swap) (p.2, p.1) := by
    rw [Manifold.Orientation.preservesAt_iff_other]
    rw [← GilmerMasbaum.toOther_lineOrientation, ← Manifold.Orientation.toOther_ofOther
      c.surface.orientation, ← Manifold.Orientation.toOther_prod] at h
    exact h
  have h₂ : (Manifold.lineOrientation.prod (cutSurface c).orientation).PreservesAt
      (Manifold.Orientation.ofOther B.surgered.orientation) β p :=
    Manifold.Orientation.PreservesAt.comp (g := β ∘ Prod.swap) (f := Prod.swap) h₁
      (Manifold.lineOrientation.preserves_prod_swap_of_even (cutSurface c).orientation (by simp) p)
      (hsw.mdifferentiableAt (by simp))
      ((contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp))
  exact ((Manifold.ModelChange.preserves_equiv
      (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
      (Manifold.Orientation.ofOther B.surgered.orientation)) _).comp h₂
    ((ofOtherDiffeomorph B.surgered).mdifferentiable (by simp) _)
    (hβ.mdifferentiableAt (by simp))

variable (B : BandSurgery S) {c : γ.CutAndCap}

/-- A point of the tube has time strictly inside the middle half. -/
theorem notMem_range_tube {p : S.surface.carrier × Icc (0 : ℝ) 1}
    (hp : (p.2 : ℝ) ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : p ∉ range B.tube := by
  rintro ⟨q, rfl⟩
  obtain ⟨x, rfl⟩ := Canon.Link.surjective_tubeCover q
  rw [B.tube_apply] at hp
  exact hp (Canon.middleTime_mem_Ioo _)

/-- **The surgered cylinder can be cut at its middle level.** -/
theorem nonempty_levelCut (hc : c.band = B.band) : Nonempty (LevelCut B c) := by
  obtain ⟨n, b, hb, hoff⟩ := exists_bareSurface S.surface
    (not_connectedComponent_subset_band (M := S.surface.carrier) B.isAnnularBand)
  let B' := B.bare b hb hoff
  obtain ⟨δ, β, hβ⟩ := Canon.DecoratedSurface.BandSurgery.exists_isLevelBicollar (B := B') hc
  set D := ofOtherDiffeomorph B.surgered
  let g : B.manifold.carrier → ℝ := B'.levelHeight ∘ D.symm
  have hg : ∀ x, g (D x) = B'.levelHeight x := fun x =>
    congrArg B'.levelHeight (D.symm_apply_apply x)
  have hsmall : ∀ z : EuclideanHalfSpace 1,
      Canon.Manifold.halfLineCoord (Canon.Manifold.shrinkCoord B.shrink z) ≤ 1 / 16 := fun z =>
    (Canon.Manifold.halfLineCoord_shrinkCoord_lt B.shrink_pos z).le.trans B.shrink_le
  have hin : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier,
      g (B.manifold.inCollar p) ≤ -δ := fun p => by
    show g (D (B.surgered.inCollar p.swap)) ≤ -δ
    have ht : ((Canon.Manifold.intervalCollar
        (Canon.Manifold.shrinkCoord B.shrink p.1) : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 16 := by
      rw [Canon.Manifold.coe_intervalCollar, Canon.Manifold.collarProfile_of_le (hsmall _)]
      exact hsmall _
    rw [hg, B.inCollar_eq]
    show B'.levelHeight (B.glue (p.2, Canon.Manifold.intervalCollar
      (Canon.Manifold.shrinkCoord B.shrink p.1))) ≤ -δ
    rw [B'.levelHeight_glue (B.notMem_range_tube fun h => absurd h.1 (not_lt.2 (by
      linarith [ht])))]
    linarith [hβ.le]
  have hout : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier,
      δ ≤ g (B.manifold.outCollar p) := fun p => by
    show δ ≤ g (D (B.surgered.outCollar p.swap))
    have ht : ((Canon.Manifold.intervalCollar
        (Canon.Manifold.shrinkCoord B.shrink p.1) : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 16 := by
      rw [Canon.Manifold.coe_intervalCollar, Canon.Manifold.collarProfile_of_le (hsmall _)]
      exact hsmall _
    rw [hg, B.outCollar_eq]
    show δ ≤ B'.levelHeight (B.glue (p.2, Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar
      (Canon.Manifold.shrinkCoord B.shrink p.1))))
    rw [B'.levelHeight_glue (B.notMem_range_tube fun h => absurd h.2 (not_lt.2 (by
      rw [Canon.Manifold.coe_intervalFlip_apply]; linarith [ht])))]
    rw [Canon.Manifold.coe_intervalFlip_apply]
    linarith [hβ.le]
  obtain ⟨W₁, W₂, j₁, j₂, hgl, hj₁, hj₂, hr₁, hr₂, h₁, h₂⟩ :=
    BordismB.exists_isGluing_both_of_bicollar (L := cutSurface c) B.manifold (D ∘ β) g hβ.pos
      (B'.contMDiff_levelHeight.continuous.comp D.symm.continuous)
      (fun p hp => (hβ.isLocalDiffeomorphAt p hp).comp _ _ (D.isLocalDiffeomorph _))
      (fun p hp q hq h => hβ.injOn hp hq (D.injective h))
      (fun p hp => preservesAt_ofOtherDiffeomorph_comp (hβ.isLocalDiffeomorphAt p hp)
        (hβ.preservesOrientationAt (p.2, p.1) hp))
      (fun p hp => (hg _).trans (hβ.height_eq p hp))
      (fun x hx => by
        obtain ⟨p, hp, hpx⟩ := hβ.exists_eq (D.symm x) hx
        exact ⟨p, hp, by rw [comp_apply, hpx, D.apply_symm_apply]⟩)
      ⟨1, one_pos, fun p _ => hin p⟩ ⟨1, one_pos, fun p _ => hout p⟩
  have hext : ∀ p : S.surface.carrier × Icc (0 : ℝ) 1,
      cylinderSwap S.surface p ∈ B.exterior → p ∈ B'.exterior := fun p hp => by
    have h := B.swap_symm_mem_iff.2 hp
    rwa [Diffeomorph.symm_apply_apply, iUnion_const] at h
  refine ⟨⟨W₁, W₂, j₁, j₂, hgl, hj₁, hj₂, δ, hβ.pos, hβ.le, D ∘ β,
    fun p hp => (hβ.isLocalDiffeomorphAt p hp).comp _ _ (D.isLocalDiffeomorph _),
    fun p hp q hq h => hβ.injOn hp hq (D.injective h),
    fun p hp => preservesAt_ofOtherDiffeomorph_comp (hβ.isLocalDiffeomorphAt p hp)
      (hβ.preservesOrientationAt (p.2, p.1) hp), fun y hy t ht => ?_, fun d v hv u hu => ?_,
    h₁, h₂, fun p hp => ?_, fun p hp => ?_, fun q => ?_, fun q => ?_⟩⟩
  · exact (congrArg D (hβ.apply_flat y hy t ht)).trans (B.carry_cylinderSwap _).symm
  · exact congrArg D (hβ.apply_cap d v hv u hu)
  · rw [hr₁, mem_ofPred_eq, carry_cylinderSwap, hg]
    exact (B'.levelHeight_nonpos_iff _).trans (B'.height_glue_nonpos_iff (hext p hp))
  · rw [hr₂, mem_ofPred_eq, carry_cylinderSwap, hg, B'.levelHeight_nonneg_iff]
    obtain ⟨k, hk, hk'⟩ := B'.exists_height_glue_eq (hext p hp)
    rw [show B'.height (B.glue p) = _ from hk', mul_nonneg_iff_of_pos_left hk, sub_nonneg]
  · rw [hr₁, mem_ofPred_eq, coreTube, hg, B'.levelHeight_nonpos_iff,
      show B'.height (B.newTube 0 q) = _ from B'.height_newTube q]
    obtain ⟨k, hk, hk'⟩ := Canon.DecoratedSurface.BandSurgery.exists_tubeHeight_eq B.sign q
    rw [hk']
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hk, mul_nonpos_of_nonneg_of_nonpos hk.le⟩
  · rw [hr₂, mem_ofPred_eq, coreTube, hg, B'.levelHeight_nonneg_iff,
      show B'.height (B.newTube 0 q) = _ from B'.height_newTube q]
    obtain ⟨k, hk, hk'⟩ := Canon.DecoratedSurface.BandSurgery.exists_tubeHeight_eq B.sign q
    rw [hk', mul_nonneg_iff_of_pos_left hk]

end BandSurgery

end DGGPR.Spanning

end
