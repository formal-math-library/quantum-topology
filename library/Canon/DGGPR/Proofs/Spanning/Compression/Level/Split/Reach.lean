/-
The two halves of the surgered cylinder reach their incoming ends.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.CarriedGraph
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Marks
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Sides

/-!
# The halves reach their incoming ends

From every point of the half below a path leads down in time to the bottom, and from every point
of the half above down to the middle level.  So both halves are admissible with every graph.

## Main results

* `DGGPR.Spanning.BandSurgery.LevelCut.isAdmissible_lower`.
* `DGGPR.Spanning.BandSurgery.LevelCut.isAdmissible_upper`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter BordismB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- Near the bottom the incoming collar is the carried cylinder at the same time. -/
theorem exists_inCollar_eq_time {u : EuclideanHalfSpace 1}
    (hu : Manifold.halfLineCoord u ≤ B.shrink / 8) (x : S.surface.carrier) :
    ∃ t : Icc (0 : ℝ) 1, (t : ℝ) = Manifold.halfLineCoord u ∧
      B.manifold.inCollar (u, x) = B.carry (cylinderSwap S.surface (x, t)) := by
  have h16 : Manifold.halfLineCoord u ≤ 1 / 16 :=
    hu.trans (by linarith [B.shrink_le, B.shrink_pos])
  obtain ⟨t, -, e, e'⟩ := cylinder_inCollar_eq_swap S.surface h16 x
  refine ⟨t, ?_, (B.inCollar_eq_carry hu x).1.trans (congrArg B.carry e')⟩
  rw [show t = ((productCylinder S.surface).inCollar (x, u)).2 from (congrArg Prod.snd e).symm]
  show (Canon.Manifold.intervalCollar u : ℝ) = _
  rw [Canon.Manifold.coe_intervalCollar,
    Canon.Manifold.collarProfile_of_le (s := Canon.Manifold.halfLineCoord u) h16]
  rfl

/-- Near the top the outgoing collar is the carried cylinder at the flipped time. -/
theorem exists_outCollar_eq_time {u : EuclideanHalfSpace 1}
    (hu : Manifold.halfLineCoord u ≤ B.shrink / 8) (x : S.surface.carrier) :
    ∃ t : Icc (0 : ℝ) 1, (t : ℝ) = 1 - Manifold.halfLineCoord u ∧
      B.manifold.outCollar (u, x) = B.carry (cylinderSwap S.surface (x, t)) := by
  have h16 : Manifold.halfLineCoord u ≤ 1 / 16 :=
    hu.trans (by linarith [B.shrink_le, B.shrink_pos])
  obtain ⟨t, -, e, e'⟩ := cylinder_outCollar_eq_swap S.surface h16 x
  refine ⟨t, ?_, (B.outCollar_eq_carry hu x).1.trans (congrArg B.carry e')⟩
  rw [show t = ((productCylinder S.surface).outCollar (x, u)).2 from (congrArg Prod.snd e).symm]
  show (Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar u) : ℝ) = _
  rw [Canon.Manifold.coe_intervalFlip_apply, Canon.Manifold.coe_intervalCollar,
    Canon.Manifold.collarProfile_of_le (s := Canon.Manifold.halfLineCoord u) h16]
  rfl

/-- A carried path. -/
theorem isPreconnected_image_carry {A : Set (S.surface.carrier × Icc (0 : ℝ) 1)}
    (hA : IsPreconnected A) (h : ∀ p ∈ A, cylinderSwap S.surface p ∈ B.exterior) :
    IsPreconnected ((fun p => B.carry (cylinderSwap S.surface p)) '' A) :=
  hA.image _ fun p hp => ((B.isLocalDiffeomorphAt_carry (h p hp)).contMDiffAt.continuousAt.comp
    (cylinderSwap S.surface).continuous.continuousAt).continuousWithinAt

/-- Every point is a carried one or on the new core. -/
theorem exists_eq_carry_or_core (x : B.manifold.carrier) :
    (∃ p, cylinderSwap S.surface p ∈ B.exterior ∧ B.carry (cylinderSwap S.surface p) = x) ∨
      ∃ z : Circle, B.coreTube (z, 0) = x := by
  by_cases h : x ∈ range fun z : Circle => B.coreTube (z, 0)
  · exact Or.inr h
  obtain ⟨y, hy, rfl⟩ := B.image_carry.ge h
  exact Or.inl ⟨(cylinderSwap S.surface).symm y,
    by rwa [Diffeomorph.apply_symm_apply], by rw [Diffeomorph.apply_symm_apply]⟩

theorem continuous_coreTube : Continuous B.coreTube :=
  (ofOtherDiffeomorph B.surgered).continuous.comp
    (B.isSurgery.gluing.newTube_isOpenEmbedding 0).continuous

/-- The segment from a point of the core to the one at distance one. -/
theorem exists_segment_core (z : Circle) :
    ∃ A : Set B.manifold.carrier, IsPreconnected A ∧ B.coreTube (z, 0) ∈ A ∧
      B.coreTube (z, 1) ∈ A ∧ A ⊆ range fun w => B.coreTube (z, w) := by
  refine ⟨(fun s : ℝ => B.coreTube (z, (s : ℂ))) '' univ, isPreconnected_univ.image _
    (B.continuous_coreTube.comp (continuous_const.prodMk Complex.continuous_ofReal)).continuousOn,
    ⟨0, trivial, by simp⟩, ⟨1, trivial, by simp⟩, ?_⟩
  rintro _ ⟨s, -, rfl⟩
  exact ⟨s, rfl⟩

/-- The point at distance one from the core is carried. -/
theorem exists_carry_eq_coreTube_one (z : Circle) :
    ∃ p, cylinderSwap S.surface p ∈ B.exterior ∧
      B.carry (cylinderSwap S.surface p) = B.coreTube (z, 1) := by
  refine (B.exists_eq_carry_or_core _).resolve_right fun ⟨z', h⟩ => ?_
  have h' := (Prod.mk.inj ((B.isSurgery.gluing.newTube_isOpenEmbedding 0).injective
    ((ofOtherDiffeomorph B.surgered).injective h))).2
  exact one_ne_zero h'.symm

namespace LevelCut

variable {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {B : BandSurgery S}
  {c : γ.CutAndCap} (K : LevelCut B c)

/-- A point joined within the half below to another is in its component. -/
theorem mem_connectedComponent_lower {A : Set B.manifold.carrier} (hA : IsPreconnected A)
    (hsub : A ⊆ range K.lowerMap) {w e : K.lower.carrier} (hw : K.lowerMap w ∈ A)
    (he : K.lowerMap e ∈ A) : e ∈ connectedComponent w := by
  have hemb := (K.isGluing.continuous_left.isClosedEmbedding K.isGluing.injective_left).isInducing
  have hp : IsPreconnected (K.lowerMap ⁻¹' A) := by
    rw [← hemb.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact hA
  exact hp.subset_connectedComponent hw he

/-- A point joined within the half above to another is in its component. -/
theorem mem_connectedComponent_upper {A : Set B.manifold.carrier} (hA : IsPreconnected A)
    (hsub : A ⊆ range K.upperMap) {w e : K.upper.carrier} (hw : K.upperMap w ∈ A)
    (he : K.upperMap e ∈ A) : e ∈ connectedComponent w := by
  have hemb :=
    (K.isGluing.continuous_right.isClosedEmbedding K.isGluing.injective_right).isInducing
  have hp : IsPreconnected (K.upperMap ⁻¹' A) := by
    rw [← hemb.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact hA
  exact hp.subset_connectedComponent hw he

/-- A carried point of the half below lies in the component of a point of the bottom. -/
theorem exists_inEnd_mem_lower {p : S.surface.carrier × Icc (0 : ℝ) 1}
    (hp : cylinderSwap S.surface p ∈ B.exterior) {w : K.lower.carrier}
    (hw : K.lowerMap w = B.carry (cylinderSwap S.surface p)) :
    ∃ y, K.lower.inEnd y ∈ connectedComponent w := by
  obtain ⟨x, t⟩ := p
  have ht : (t : ℝ) ≤ 1 / 2 := (K.carry_mem_range_lowerMap_iff _ hp).1 ⟨w, hw⟩
  set t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hA : IsPreconnected (({x} : Set S.surface.carrier) ×ˢ Icc t₀ t) :=
    isPreconnected_singleton.prod isPreconnected_Icc
  have hext : ∀ q ∈ ({x} : Set S.surface.carrier) ×ˢ Icc t₀ t,
      cylinderSwap S.surface q ∈ B.exterior := by
    rintro ⟨y, s⟩ ⟨rfl, -, hs⟩
    by_cases h : s = Canon.middleTime 0
    · have h1 : (s : ℝ) = 1 / 2 := by simp [h, Canon.coe_middleTime]
      have h2 : (s : ℝ) ≤ (t : ℝ) := hs
      rwa [show s = t from Subtype.ext (le_antisymm h2 (by linarith))]
    · exact B.mem_exterior_of_ne h
  have hsub : (fun q => B.carry (cylinderSwap S.surface q)) ''
      (({x} : Set S.surface.carrier) ×ˢ Icc t₀ t) ⊆ range K.lowerMap := by
    rintro _ ⟨q, hq, rfl⟩
    exact (K.carry_mem_range_lowerMap_iff q (hext q hq)).2
      ((show (q.2 : ℝ) ≤ (t : ℝ) from hq.2.2).trans ht)
  refine ⟨x, K.mem_connectedComponent_lower (B.isPreconnected_image_carry hA hext) hsub
    ⟨(x, t), ⟨rfl, t.2.1, le_rfl⟩, hw.symm⟩
    ⟨(x, t₀), ⟨rfl, le_rfl, t.2.1⟩, ?_⟩⟩
  obtain ⟨s, hs, e⟩ := B.exists_inCollar_eq_time (u := Manifold.halfLineMk 0)
    (by rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; linarith [B.shrink_pos]) x
  rw [show t₀ = s from Subtype.ext
    (by rw [hs, Manifold.halfLineCoord_mk_of_nonneg le_rfl])]
  exact e.symm.trans (K.isGluing.apply_inEnd x).symm

/-- A carried point of the half above lies in the component of a point of the level. -/
theorem exists_inEnd_mem_upper {p : S.surface.carrier × Icc (0 : ℝ) 1}
    (hp : cylinderSwap S.surface p ∈ B.exterior) {w : K.upper.carrier}
    (hw : K.upperMap w = B.carry (cylinderSwap S.surface p)) :
    ∃ y, K.upper.inEnd y ∈ connectedComponent w := by
  obtain ⟨x, t⟩ := p
  have ht : 1 / 2 ≤ (t : ℝ) := (K.carry_mem_range_upperMap_iff _ hp).1 ⟨w, hw⟩
  set th : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have down : ∀ {x : S.surface.carrier} {w : K.upper.carrier}, (∀ u : ℝ, x ≠ B.band (u, 0)) →
      K.upperMap w = B.carry (cylinderSwap S.surface (x, t)) →
        ∃ y, K.upper.inEnd y ∈ connectedComponent w := by
    intro x w hx hw
    have hext : ∀ q ∈ ({x} : Set S.surface.carrier) ×ˢ Icc th t,
        cylinderSwap S.surface q ∈ B.exterior := by
      rintro ⟨y, s⟩ ⟨rfl, -⟩
      exact B.mem_exterior hx
    have hsub : (fun q => B.carry (cylinderSwap S.surface q)) ''
        (({x} : Set S.surface.carrier) ×ˢ Icc th t) ⊆ range K.upperMap := by
      rintro _ ⟨q, hq, rfl⟩
      exact (K.carry_mem_range_upperMap_iff q (hext q hq)).2 hq.2.1
    obtain ⟨y, hy⟩ : B.carry (cylinderSwap S.surface (x, th)) ∈
        range (K.lowerMap ∘ K.lower.outEnd) := (K.mem_range_inter_iff _).1
      ⟨(K.carry_mem_range_lowerMap_iff _ (hext (x, th) ⟨rfl, le_rfl, ht⟩)).2 le_rfl,
        (K.carry_mem_range_upperMap_iff _ (hext (x, th) ⟨rfl, le_rfl, ht⟩)).2 le_rfl⟩
    exact ⟨y, K.mem_connectedComponent_upper
      (B.isPreconnected_image_carry (isPreconnected_singleton.prod isPreconnected_Icc) hext)
      hsub ⟨(x, t), ⟨rfl, ht, le_rfl⟩, hw.symm⟩
      ⟨(x, th), ⟨rfl, le_rfl, ht⟩, hy.symm.trans (K.lowerMap_outEnd y)⟩⟩
  by_cases hx : ∀ u : ℝ, x ≠ B.band (u, 0)
  · exact down hx hw
  obtain ⟨θ, rfl⟩ : ∃ θ, x = B.band (θ, 0) := by
    simpa only [ne_eq, not_forall, not_not] using hx
  have ht' : t ≠ Canon.middleTime 0 := fun h => hp
    ⟨Circle.exp (2 * π * θ), by rw [h]; exact B.knotTube_core θ⟩
  set A := (fun s : ℝ => (B.band (θ, s), t)) '' univ
  have hA : IsPreconnected A := isPreconnected_univ.image _
    ((B.isAnnularBand.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
      continuous_const).continuousOn
  have hext : ∀ q ∈ A, cylinderSwap S.surface q ∈ B.exterior := by
    rintro _ ⟨s, -, rfl⟩
    exact B.mem_exterior_of_ne ht'
  have hsub : (fun q => B.carry (cylinderSwap S.surface q)) '' A ⊆ range K.upperMap := by
    rintro _ ⟨q, hq, rfl⟩
    refine (K.carry_mem_range_upperMap_iff q (hext q hq)).2 ?_
    obtain ⟨s, -, rfl⟩ := hq
    exact ht
  have h1 : (B.band (θ, 1), t) ∈ A := ⟨1, trivial, rfl⟩
  obtain ⟨w', hw'⟩ := hsub (mem_image_of_mem _ h1)
  obtain ⟨y, hy⟩ := down (fun u => B.band_ne_core one_ne_zero u) hw'
  exact ⟨y, connectedComponent_eq (K.mem_connectedComponent_upper
    (B.isPreconnected_image_carry hA hext) hsub ⟨(B.band (θ, 0), t), ⟨0, trivial, rfl⟩, hw.symm⟩
    ⟨_, h1, hw'.symm⟩) ▸ hy⟩

/-- Every component of the half below reaches the bottom. -/
theorem exists_inEnd_lower (w : K.lower.carrier) :
    ∃ y, K.lower.inEnd y ∈ connectedComponent w := by
  rcases B.exists_eq_carry_or_core (K.lowerMap w) with ⟨p, hp, e⟩ | ⟨z, e⟩
  · exact K.exists_inEnd_mem_lower hp e.symm
  obtain ⟨A, hA, h0, h1, hsub⟩ := B.exists_segment_core z
  have hsub' : A ⊆ range K.lowerMap := fun x hx => by
    obtain ⟨v, rfl⟩ := hsub hx
    have h := (K.coreTube_mem_range_lowerMap_iff (z, 0)).1 ⟨w, e.symm⟩
    exact (K.coreTube_mem_range_lowerMap_iff (z, v)).2 h
  obtain ⟨w', hw'⟩ := hsub' h1
  obtain ⟨p, hp, hpe⟩ := B.exists_carry_eq_coreTube_one z
  obtain ⟨y, hy⟩ := K.exists_inEnd_mem_lower hp (hw'.trans hpe.symm)
  exact ⟨y, connectedComponent_eq (K.mem_connectedComponent_lower hA hsub' (e ▸ h0)
    (hw'.symm ▸ h1)) ▸ hy⟩

/-- Every component of the half above reaches the level. -/
theorem exists_inEnd_upper (w : K.upper.carrier) :
    ∃ y, K.upper.inEnd y ∈ connectedComponent w := by
  rcases B.exists_eq_carry_or_core (K.upperMap w) with ⟨p, hp, e⟩ | ⟨z, e⟩
  · exact K.exists_inEnd_mem_upper hp e.symm
  obtain ⟨A, hA, h0, h1, hsub⟩ := B.exists_segment_core z
  have hsub' : A ⊆ range K.upperMap := fun x hx => by
    obtain ⟨v, rfl⟩ := hsub hx
    have h := (K.coreTube_mem_range_upperMap_iff (z, 0)).1 ⟨w, e.symm⟩
    exact (K.coreTube_mem_range_upperMap_iff (z, v)).2 h
  obtain ⟨w', hw'⟩ := hsub' h1
  obtain ⟨p, hp, hpe⟩ := B.exists_carry_eq_coreTube_one z
  obtain ⟨y, hy⟩ := K.exists_inEnd_mem_upper hp (hw'.trans hpe.symm)
  exact ⟨y, connectedComponent_eq (K.mem_connectedComponent_upper hA hsub' (e ▸ h0)
    (hw'.symm ▸ h1)) ▸ hy⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The half below is admissible with every graph.** -/
theorem isAdmissible_lower (hc : c.band = B.band) (G : C)
    (T : CobordismGraph (S := S) (S' := K.middle hc G) K.lower) (n : ℤ) :
    DecoratedCobordism.IsAdmissible
      (⟨K.lower, T, n⟩ : DecoratedCobordism S (K.middle hc G)) := fun w hw =>
  let ⟨y, hy⟩ := K.exists_inEnd_lower w
  absurd (⟨y, rfl⟩ : K.lower.inEnd y ∈ range K.lower.inEnd) (Set.disjoint_left.1 hw hy)

/-- **The half above is admissible with every graph.** -/
theorem isAdmissible_upper (hc : c.band = B.band) (G : C)
    (T : CobordismGraph (S := K.middle hc G) (S' := S) K.upper) (n : ℤ) :
    DecoratedCobordism.IsAdmissible
      (⟨K.upper, T, n⟩ : DecoratedCobordism (K.middle hc G) S) := fun w hw =>
  let ⟨y, hy⟩ := K.exists_inEnd_upper w
  absurd (⟨y, rfl⟩ : K.upper.inEnd y ∈ range K.upper.inEnd) (Set.disjoint_left.1 hw hy)

end LevelCut

end DGGPR.Spanning.BandSurgery

end
