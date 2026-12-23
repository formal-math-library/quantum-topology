/-
The combinatorial type of a closed smooth disoriented surface.
-/
import Canon.ClarkMorrisonWalker.Surface
import Canon.Lemmas.FurtherTheory.Disorientation.Components
import Canon.Lemmas.FurtherTheory.Disorientation.Descent
import Canon.Lemmas.Surface.DiscType
import Canon.Surface.Basic

/-!
# The type of a smooth disoriented surface

A disorientation of a closed surface cuts it along its seams into oriented regions.  Its type keeps
the seams, the regions on the two sides of each of them, and the genus of each region.

## Main definition

* `ClarkMorrisonWalker.SmoothSurface.HasType`: the disoriented surface has this type.

## Main result

* `ClarkMorrisonWalker.SmoothSurface.hasType_descend`: the type of a quotient, read upstairs.
-/

open Set Topology Module Manifold Filter Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The combinatorial type of a closed surface with a disorientation** `d`: the seams are the
components of the seam of `d`, and the regions those of what is left; close to a point of a seam,
the side to which the fringe points, on which a function with this fringe is positive, lies in the
region at the side `true` of the seam, and the rest in the region at its side `false`; a region is a
closed surface of some genus without some points, as many as it has ends, and carries no dots. -/
def HasType (d : Khovanov.DisorientedManifold I M)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) : Prop :=
  ∃ (s : ConnectedComponents d.seam ≃ Y.Seam)
    (r : ConnectedComponents (d.seamᶜ : Set M) ≃ Y.Region),
    (∀ x : d.seam, ∃ φ : M → ℝ, φ x = 0 ∧ MDifferentiableAt I 𝓘(ℝ, ℝ) φ x ∧
      d.fringe x x.2 = {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) φ x v)} ∧
      ∀ᶠ y in 𝓝 (x : M), ∀ hy : y ∈ d.seamᶜ,
        r (.mk ⟨y, hy⟩) = Y.regionOf (inr (inr (s (.mk x), decide (0 < φ y))))) ∧
    ∀ R, Y.dots R = 0 ∧ ∃ g n : ℕ,
      Surface.IsOfType {y : (d.seamᶜ : Set M) // r (.mk y) = R} g 0 n ∧ Y.euler R = 2 - 2 * g - n

open FurtherTheory.Disorientation

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] [IsManifold J ∞ P] {d : Khovanov.DisorientedManifold J P} {π : P → M}
  {hπ : IsLocalDiffeomorph J I ∞ π} {hsurj : Function.Surjective π}
  {hseam : ∀ p q, π p = π q → p ∈ d.seam → q ∈ d.seam}
  {horient : ∀ p q, π p = π q → ∀ hp hq,
    Orientation.congr (V := E') (W := E) (diffEquiv hπ p).toLinearEquiv (d.orient p hp) =
      Orientation.congr (V := E') (W := E) (diffEquiv hπ q).toLinearEquiv (d.orient q hq)}
  {hfringe : ∀ p q, π p = π q → ∀ hp hq,
    (diffEquiv hπ p).symm ⁻¹' d.fringe p hp = (diffEquiv hπ q).symm ⁻¹' d.fringe q hq}

/-- **The type of a quotient**: a disorientation that descends along a local diffeomorphism `π` has
the type `Y` below if the seams and regions upstairs are named by those of `Y`, in a way that `π`
respects, so that the sides fit and the images of equally named points are connected. -/
theorem hasType_descend
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (s : P → Y.Seam) (r : P → Y.Region)
    (hs : ∀ p q, π p = π q → p ∈ d.seam → s p = s q)
    (hr : ∀ p q, π p = π q → p ∉ d.seam → r p = r q)
    (hsl : ∀ p ∈ d.seam, ∀ᶠ q in 𝓝 p, q ∈ d.seam → s q = s p)
    (hrl : ∀ p, p ∉ d.seam → ∀ᶠ q in 𝓝 p, r q = r p)
    (hsc : ∀ z, IsConnected (π '' {p | p ∈ d.seam ∧ s p = z}))
    (hrc : ∀ R, IsConnected (π '' {p | p ∉ d.seam ∧ r p = R}))
    (hside : ∀ p (hp : p ∈ d.seam), ∃ φ : P → ℝ, φ p = 0 ∧ MDifferentiableAt J 𝓘(ℝ, ℝ) φ p ∧
      d.fringe p hp = {v | @LT.lt ℝ _ 0 (mfderiv J 𝓘(ℝ, ℝ) φ p v)} ∧
      ∀ᶠ q in 𝓝 p, q ∉ d.seam → r q = Y.regionOf (inr (inr (s p, decide (0 < φ q)))))
    (hg : ∀ R, Y.dots R = 0 ∧ ∃ g n : ℕ,
      Surface.IsOfType ↥(π '' {p | p ∉ d.seam ∧ r p = R}) g 0 n ∧ Y.euler R = 2 - 2 * g - n) :
    HasType (descend d hπ hsurj hseam horient hfringe) Y := by
  let D := descend d hπ hsurj hseam horient hfringe
  let u := Function.surjInv hsurj
  have hu : ∀ x, π (u x) = x := Function.surjInv_eq hsurj
  have hm : ∀ p, π p ∈ D.seam ↔ p ∈ d.seam := fun p => mem_seam_descend_iff p
  have hn : ∀ p, map π (𝓝 p) = 𝓝 (π p) := fun p =>
    hπ.isLocalHomeomorph.map_nhds_eq p
  let s' : D.seam → Y.Seam := fun x => s (u x)
  let r' : (D.seamᶜ : Set M) → Y.Region := fun x => r (u x)
  have hs' : ∀ p (hp : π p ∈ D.seam), s' ⟨π p, hp⟩ = s p := fun p hp =>
    (hs _ _ (hu _).symm ((hm p).1 hp)).symm
  have hr' : ∀ p (hp : π p ∈ D.seamᶜ), r' ⟨π p, hp⟩ = r p := fun p hp =>
    (hr _ _ (hu _).symm fun h => hp ((hm p).2 h)).symm
  have hsl' : IsLocallyConstant s' := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := hsurj x
    rw [nhds_subtype_eq_comap, ← hn, eventually_comap, eventually_map]
    filter_upwards [hsl p ((hm p).1 hx)] with q hq
    rintro ⟨y, hy⟩ (rfl : y = π q)
    rw [hs', hs']
    exact hq ((hm q).1 hy)
  have hrl' : IsLocallyConstant r' := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := hsurj x
    rw [nhds_subtype_eq_comap, ← hn, eventually_comap, eventually_map]
    filter_upwards [hrl p fun h => hx ((hm p).2 h)] with q hq
    rintro ⟨y, hy⟩ (rfl : y = π q)
    rw [hr', hr']
    exact hq
  have hval : ∀ z, (Subtype.val '' (s' ⁻¹' {z}) : Set M) = π '' {p | p ∈ d.seam ∧ s p = z} := by
    intro z
    ext x
    constructor
    · rintro ⟨⟨x, hx⟩, rfl, rfl⟩
      exact ⟨u x, ⟨hx, rfl⟩, hu x⟩
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
      exact ⟨⟨π p, (hm p).2 hp⟩, hs' p _, rfl⟩
  have hval' : ∀ R, (Subtype.val '' (r' ⁻¹' {R}) : Set M) = π '' {p | p ∉ d.seam ∧ r p = R} := by
    intro R
    ext x
    constructor
    · rintro ⟨⟨x, hx⟩, rfl, rfl⟩
      exact ⟨u x, ⟨hx, rfl⟩, hu x⟩
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
      exact ⟨⟨π p, fun h => hp ((hm p).1 h)⟩, hr' p _, rfl⟩
  have hcs : ∀ z, IsConnected (s' ⁻¹' {z}) := fun z => by
    have h := hsc z
    rw [← hval] at h
    exact ⟨h.1.of_image, IsInducing.subtypeVal.isPreconnected_image.1 h.2⟩
  have hcr : ∀ R, IsConnected (r' ⁻¹' {R}) := fun R => by
    have h := hrc R
    rw [← hval'] at h
    exact ⟨h.1.of_image, IsInducing.subtypeVal.isPreconnected_image.1 h.2⟩
  refine ⟨componentsEquiv s' hsl' hcs, componentsEquiv r' hrl' hcr, ?_, fun R => ⟨(hg R).1, ?_⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨φ, h0, hφ, hfr, hφr⟩ := hside p ((hm p).1 hx)
    obtain ⟨ψ, hψ, hψφ, hψd⟩ := exists_function_descend hπ p hφ
    refine ⟨ψ, hψφ.self_of_nhds.trans h0, hψ, ?_, ?_⟩
    · refine (fringe_descend p ((hm p).1 hx) hx).trans ?_
      rw [hfr]
      ext w
      show (0 : ℝ) < _ ↔ (0 : ℝ) < _
      rw [hψd]
    · rw [← hn, eventually_map]
      filter_upwards [hφr, hψφ] with q hq hq' hy
      rw [componentsEquiv_mk, componentsEquiv_mk, hr', hs', hq', hq fun h => hy ((hm q).2 h)]
  · obtain ⟨g, n, h, he⟩ := (hg R).2
    have hemb : IsEmbedding fun y : {y : (D.seamᶜ : Set M) //
        componentsEquiv r' hrl' hcr (.mk y) = R} => (y : M) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    refine ⟨g, n, h.of_homeomorph ((Homeomorph.setCongr ?_).trans hemb.toHomeomorph.symm), he⟩
    rw [← hval' R]
    ext x
    simp only [componentsEquiv_mk, mem_image, mem_preimage, mem_singleton_iff, mem_range,
      Subtype.exists, exists_prop]

end ClarkMorrisonWalker.SmoothSurface
