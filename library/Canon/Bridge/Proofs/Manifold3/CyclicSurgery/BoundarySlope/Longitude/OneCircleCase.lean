/-
The distance bound for a doubled split with one pair of circles.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Export
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.BandPreimage
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSetting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfIncompressible
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.OneCircle
import Canon.Manifold3.CyclicSurgery.Proofs.Reduction.BoundaryTorus

/-!
# One circle on a surface that does not separate

When the doubled split has one pair of circles, its surface is two injective halves, the levels
`±1` pulled back, each with the group of the band between them.  The class is constant on each
and does not vanish on the torus, so the halves are boundary incompressible, and two cyclic
fillings, one along the circles, are at distance at most one.

## Main results

* `CyclicSurgery.Split.IsDoubled.exists_circleHalves`
* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_oneCircle`
-/

open Set Function Topology
open scoped Manifold ContDiff
open Manifold3.CyclicSurgery (slopeClass)
open Manifold3 (slopeDistance)

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {τ : C(Circle × Circle, M)} {r : ℤ × ℤ}
  {φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ} {E : Canon.TwoSidedCut M}
  {f : C(M, Circle)} {R : C(M, M)} {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}

/-- With one pair of circles the surface of a doubled split is two pulled back levels with a
circle in each. -/
theorem Split.IsDoubled.exists_circleHalves [T2Space M] (hP : P.IsDoubled τ r φ E f R Ψ)
    (hn : P.num = 1) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      P.CircleHalves (R ⁻¹' collarBand E {c}) (R ⁻¹' collarBand E {-c}) 1 2 := by
  obtain ⟨sg, hsg, hcirc⟩ := hP.circle_mem
  refine ⟨-sg, ?_, ⟨.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, hP.isPathConnected_half _,
    hP.isPathConnected_half _, fun u => ?_, fun u => ?_⟩, hn⟩
  · rcases hsg with rfl | rfl <;> norm_num
  · rw [hP.surface_eq, ← preimage_union]
    congr 1
    rw [collarBand, collarBand, collarBand, ← image_union, ← prod_union, singleton_union]
    rcases hsg with rfl | rfl <;> norm_num [pair_comm]
  · refine Disjoint.preimage R (disjoint_left.2 ?_)
    rintro _ ⟨⟨s, t⟩, ⟨-, rfl⟩, rfl⟩ h
    have := (collar_mem_collarBand E).1 h
    rw [mem_singleton_iff] at this
    rcases hsg with rfl | rfl <;> norm_num at this
  · exact (isClosed_collarBand E isCompact_singleton).preimage R.continuous
  · exact (isClosed_collarBand E isCompact_singleton).preimage R.continuous
  · simpa using hcirc 1 u
  · simpa using hcirc 2 u

/-- The class does not lift on the torus, read after the retraction. -/
theorem Split.IsDoubled.not_exists_lift (hP : P.IsDoubled τ r φ E f R Ψ)
    (hr : IsCoprime r.1 r.2) :
    ¬ ∃ θ : C(Circle × Circle, ℝ), ∀ q, Circle.exp (θ q) = f.comp R (P.torus q) := by
  rintro ⟨θ, hθ⟩
  let θ' : C(Circle × Circle, ℝ) := θ.comp Ψ.symm
  have hθ' : ∀ q, Circle.exp (θ' q) = f.comp τ q := fun q => by
    refine (hθ (Ψ.symm q)).trans ?_
    rw [ContinuousMap.comp_apply, hP.torus_eq, Homeomorph.apply_symm_apply, hP.apply_torus]
    rfl
  obtain ⟨u, v, huv⟩ := hr
  have ht : slopeDistance r (-v, u) = 1 := by
    rw [slopeDistance, show r.1 * u - r.2 * -v = 1 by linarith]
    rfl
  have h := hP.natAbs_slopeClass (-v, u)
  rw [← hP.windingHom_eq, ← Canon.windingHom_map,
    Canon.windingHom_eq_one_of_lift _ θ' hθ', ht, one_mul] at h
  simp only [MonoidHom.one_apply, toAdd_one, Int.natAbs_zero] at h
  exact P.num_pos.ne h

end CyclicSurgery

namespace Manifold3.CyclicSurgery

open _root_.CyclicSurgery (Split collarBand)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **One circle.** Two cyclic fillings, one along the slope of a doubled split with one pair of
circles, are at distance at most one. -/
theorem slopeDistance_le_one_of_oneCircle (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} {E : Canon.TwoSidedCut M}
    {f : C(M, Circle)} {R : C(M, M)} {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}
    (hP : P.IsDoubled ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ r₁ φ E f R Ψ) (hn : P.num = 1) :
    slopeDistance r₁ r₂ ≤ 1 := by
  let τ : C(Circle × Circle, M) := ⟨T.torus 0, (T.isEmbedding 0).continuous⟩
  have hrng : range (T.torus 0) = range P.torus := by
    rw [show (P.torus : Circle × Circle → M) = T.torus 0 ∘ Ψ from funext hP.torus_eq,
      EquivLike.range_comp]
  obtain ⟨a, b, hab, hb, hfill₁, hfill₂⟩ :=
    exists_fillings_of_coordinates P (τ := T.torus 0) hP.torus_eq h₁ h₂ hP.coordinates hW₁ hW₂
  rw [← hb]
  obtain ⟨c, hc, h⟩ := hP.exists_circleHalves hn
  have hc' : c ∈ Icc (-1 : ℝ) 1 ∧ -c ∈ Icc (-1 : ℝ) 1 := by
    rcases hc with rfl | rfl <;> norm_num
  have hR : R.Homotopic (ContinuousMap.id M) := hP.homotopicRel.homotopic
  obtain ⟨e, he⟩ := hP.exists_section
  have hlevel : ∀ d, Manifold3.IsPi1Injective (R ⁻¹' collarBand E {d}) := fun d =>
    hP.isPi1Injective_preimage _ (_root_.CyclicSurgery.isPi1Injective_collarBand E
      hP.isPi1Injective d)
  have hbij : ∀ {F : Set M} {d : ℝ}, F = R ⁻¹' collarBand E {d} → d ∈ Icc (-1 : ℝ) 1 →
      ∀ (hs : F ⊆ P.pieceTwo) (y : F), Bijective (FundamentalGroup.map
        (⟨Set.inclusion hs, continuous_inclusion hs⟩ : C(F, P.pieceTwo)) y) :=
    fun hF hd hs y => _root_.CyclicSurgery.bijective_map_preimage_level E hR he hP.isPi1Injective
      hP.isPi1Injective_preimage (convex_Icc _ _) hd (hP.isPathConnected_half _)
      (hP.pieceTwo_eq ▸ hP.isPathConnected_pieceTwo) hF hP.pieceTwo_eq hs y
  have hconst : ∀ d ∈ Icc (-1 : ℝ) 1, ∀ y ∈ R ⁻¹' collarBand E {d},
      f.comp R y = Circle.exp (Real.pi * d) := fun d hd y hy => by
    obtain ⟨⟨s, t⟩, ⟨-, rfl⟩, hst⟩ := hy
    rw [ContinuousMap.comp_apply, ← hst, hP.collar_eq s t hd]
  have hT : ∀ q, Injective (FundamentalGroup.map P.torus q) := by
    rw [show P.torus = τ.comp (Ψ : C(_, _)) from ContinuousMap.ext hP.torus_eq]
    intro q x y hxy
    simp only [FundamentalGroup.map_comp_apply] at hxy
    exact (Canon.fundamentalGroup_map_bijective_of_homeomorph Ψ q).1
      (T.injective_map_torus hirr hsf 0 _ hxy)
  exact h.natAbs_le_one (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM)
    hP.range_torus hP.flat hP.isPathConnected_pieceOne hP.isPathConnected_pieceTwo hT
    (hlevel c) (hlevel (-c)) (hbij rfl hc'.1 _) (hbij rfl hc'.2 _)
    (h.isBoundaryIncompressibleRel_of_constant (hlevel c) (hlevel (-c)) (f.comp R)
      (hconst c hc'.1) (hconst (-c) hc'.2) (hP.not_exists_lift h₁))
    hab hfill₁ hfill₂
    (isCyclic_filling (hrng ▸ range_nonempty _) hfill₁ x₁)
    (isCyclic_filling (hrng ▸ range_nonempty _) hfill₂ x₂)

end Manifold3.CyclicSurgery

end
