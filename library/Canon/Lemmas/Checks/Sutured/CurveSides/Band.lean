/-
Classes of a compact surface relative to a band whose sides all reach the boundary.
-/
import Canon.Lemmas.Checks.Sutured.CurveSides.Local
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.TopManifold.CollarInterior
import Mathlib.Analysis.Complex.Circle

/-!
# Bands whose sides reach the boundary

A band in a compact surface is an open embedding of the product of a circle and a line.  If every
point off its middle circle can be joined to the boundary without crossing the middle circle, the
surface has no classes in degree two relative to the band, so the middle circle does not bound.

## Main results

* `Checks.CurveSides.relativeClass_eq_zero`
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

namespace Checks.CurveSides

section
variable (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y]

/-- The points at height less than `a` on either side of the middle of a band. -/
def band (u : Circle × ℝ → Y) (a : ℝ) : Set Y :=
  u '' {p | |p.2| < a}

/-- The middle circle of a band. -/
def middle {u : Circle × ℝ → Y} (hu : Continuous u) {a : ℝ} (ha : 0 < a) : C(Circle, band u a) :=
  ⟨fun z => ⟨u (z, 0), (z, 0), by simpa using ha, rfl⟩, by fun_prop⟩

/-- The middle circle has the homology of the band. -/
theorem quasiIso_middle {u : Circle × ℝ → Y} (hu : IsEmbedding u) {a : ℝ} (ha : 0 < a) :
    QuasiIso (singularChainMap R (middle hu.continuous ha)) := by
  let i : C(Circle, {p : Circle × ℝ | |p.2| < a}) :=
    ⟨fun z => ⟨(z, 0), by simpa using ha⟩, by fun_prop⟩
  let r : C({p : Circle × ℝ | |p.2| < a}, Circle) := ⟨fun p => p.1.1, by fun_prop⟩
  let H : ContinuousMap.Homotopy (i.comp r) (ContinuousMap.id _) :=
    { toFun := fun p => ⟨(p.2.1.1, p.1 * p.2.1.2), by
        have h : |p.2.1.2| < a := p.2.2
        show |(p.1 : ℝ) * p.2.1.2| < a
        rw [abs_mul, abs_of_nonneg p.1.2.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) p.1.2.2) h⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Subtype.ext (Prod.ext rfl (zero_mul p.1.2))
      map_one_left := fun p => Subtype.ext (Prod.ext rfl (one_mul p.1.2)) }
  let e : ContinuousMap.HomotopyEquiv Circle {p : Circle × ℝ | |p.2| < a} :=
    { toFun := i, invFun := r, left_inv := ContinuousMap.Homotopic.refl _, right_inv := ⟨H⟩ }
  exact quasiIso_singularChainMap_of_homotopyEquiv R _
    (e.trans (hu.homeomorphImage _).toHomotopyEquiv) fun q => rfl

omit [TopologicalSpace Y] in
/-- The points of smaller height lie in the band of larger width. -/
theorem band_mono (u : Circle × ℝ → Y) {a b : ℝ} (h : a ≤ b) : band u a ⊆ band u b :=
  image_mono fun _ hp => lt_of_lt_of_le hp h

/-- Two bands around the same circle have the same homology. -/
theorem quasiIso_band {u : Circle × ℝ → Y} (hu : IsEmbedding u) {a b : ℝ} (ha : 0 < a)
    (hm : MapsTo (ContinuousMap.id Y) (band u a) (band u b)) :
    QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id Y) hm)) := by
  have hb : 0 < b := by
    obtain ⟨p, hp, -⟩ := hm (⟨(1, 0), by simpa using ha, rfl⟩ : u (1, 0) ∈ band u a)
    exact (abs_nonneg _).trans_lt hp
  have e : singularChainMap R (middle hu.continuous ha) ≫
      singularChainMap R (restrictPair (ContinuousMap.id Y) hm) =
        singularChainMap R (middle hu.continuous hb) := by
    rw [← singularChainMap_comp]
    rfl
  have h1 := quasiIso_middle R hu ha
  have h2 := quasiIso_middle R hu hb
  rw [← e] at h2
  exact quasiIso_of_comp_left (singularChainMap R (middle hu.continuous ha)) _

/-- The points of height less than `a` form an open set. -/
theorem isOpen_band {u : Circle × ℝ → Y} (hu : IsOpenEmbedding u) (a : ℝ) : IsOpen (band u a) :=
  hu.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

/-- A compact set that misses the middle of a band misses the points of small height. -/
theorem exists_subset_interior_compl_band [T2Space Y] {u : Circle × ℝ → Y} (hu : Continuous u)
    {P : Set Y} (hP : IsClosed P) (h : ∀ z, u (z, 0) ∉ P) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ P ⊆ interior (band u a)ᶜ := by
  set Q : Set (Circle × ℝ) := (univ ×ˢ Icc (-1 : ℝ) 1) ∩ u ⁻¹' P
  have hQ : IsCompact Q := (isCompact_univ.prod isCompact_Icc).inter_right (hP.preimage hu)
  obtain ⟨δ, hδ, hδQ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Q, δ ≤ |p.2| := by
    rcases Q.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun p hp => by simp [h0] at hp⟩
    · obtain ⟨p, hp, hmin⟩ := hQ.exists_isMinOn hne (f := fun p : Circle × ℝ => |p.2|)
        (by fun_prop)
      refine ⟨|p.2|, abs_pos.2 fun h0 => h p.1 ?_, fun q hq => hmin hq⟩
      have h2 : u p ∈ P := hp.2
      rwa [show p = (p.1, 0) from Prod.ext rfl h0] at h2
  refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), min_le_left _ _, fun y hy => ?_⟩
  have hc : IsClosed (u '' (univ ×ˢ Icc (-min 1 (δ / 2)) (min 1 (δ / 2)))) :=
    ((isCompact_univ.prod isCompact_Icc).image hu).isClosed
  refine interior_maximal (compl_subset_compl.2 ?_) hc.isOpen_compl ?_
  · exact image_mono fun p hp => ⟨trivial, abs_le.1 (le_of_lt hp)⟩
  rintro ⟨p, ⟨-, hp⟩, rfl⟩
  have h1 : |p.2| ≤ min 1 (δ / 2) := abs_le.2 hp
  have h2 := hδQ p ⟨⟨trivial, abs_le.1 (h1.trans (min_le_left _ _))⟩, hy⟩
  linarith [h1.trans (min_le_right _ _)]

end

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

/-- If every point off the middle of a band is joined off it to a boundary point, there are no
classes relative to the band. -/
theorem relativeClass_eq_zero (hY : IsTopologicalManifold 2 Y) {u : Circle × ℝ → Y}
    (hu : IsOpenEmbedding u)
    (h : ∀ w, (∀ z, u (z, 0) ≠ w) → ∃ b ∈ boundary 2 Y, JoinedIn {y | ∀ z, u (z, 0) ≠ y} w b)
    (z : relativeHomology ℤ univ (band u 1) (subset_univ _) 2) : z = 0 := by
  have := hY.t2Space
  refine relativeHomology.eq_zero_of_homologyAlong_compl ℤ (fun α => ?_) z
  refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ
    (exists_halfSpace_embedding hY) (isOpen_band hu 1).isClosed_compl.isCompact).2 α fun x hx => ?_
  obtain ⟨b, hb, hj⟩ := h x fun z hz => hx ⟨(z, 0), by simp, hz⟩
  have hPm : ∀ z, u (z, 0) ∉ range hj.somePath := by
    rintro z ⟨t, ht⟩
    exact hj.somePath_mem t z ht.symm
  obtain ⟨a, ha, ha1, hPa⟩ := exists_subset_interior_compl_band hu.continuous
    (isCompact_range hj.somePath.continuous).isClosed hPm
  -- the class extends over the points of height at least `a`
  have hsub : (band u 1)ᶜ ⊆ (band u a)ᶜ := compl_subset_compl.2 (band_mono u ha1)
  have hiso : IsIso (homologyAlong.restrict ℤ hsub 2) := by
    refine relativeHomology.isIso_map_of_quasiIso ℤ _ _ _ _ _
      (quasiIso_singularChainMap_restrictPair_id_self ℤ _) ?_ 2
    have conv : ∀ {S T : Set Y} (_ : S = band u a) (_ : T = band u 1)
        (hm : MapsTo (ContinuousMap.id Y) S T),
        QuasiIso (singularChainMap ℤ (restrictPair (ContinuousMap.id Y) hm)) := by
      rintro _ _ rfl rfl hm
      exact quasiIso_band ℤ hu.isEmbedding ha hm
    exact conv (compl_compl _) (compl_compl _) _
  obtain ⟨α', rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (homologyAlong.restrict ℤ hsub 2)).2 α
  rw [homologyAlong.restrict_restrict]
  have hx' : x ∈ range hj.somePath := ⟨0, hj.somePath.source⟩
  have hb' : b ∈ range hj.somePath := ⟨1, hj.somePath.target⟩
  refine restrict_eq_zero_of_isPreconnected ℤ (exists_halfSpace_embedding hY)
    (isPreconnected_range hj.somePath.continuous) hPa α' hb' hx' ?_
  obtain ⟨Φ, hΦ, h0⟩ := hb
  have := ModuleCat.isZero_iff_subsingleton.1 (relativeHomology.isZero_compl_singleton_of_boundary
    ℤ Φ.open_source (Φ.source.domRestrict Φ) Φ.isOpenEmbedding_restrict ⟨b, hΦ⟩ h0 2)
  exact Subsingleton.elim _ _

end Checks.CurveSides
