/-
Dual surfaces are those whose class is Poincaré–Lefschetz dual to the given class.
-/
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.FundamentalChain
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Parts
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.SurfaceSides
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle

/-!
# Dual surfaces and Poincaré–Lefschetz duality

A properly embedded surface `S` in a compact oriented 3-manifold `N`, with or without boundary, is
dual to a class `φ` of `H¹(N; ℤ)` when the class of `S` in `H₂(N, ∂N; ℤ)` is `φ ∩ [N, ∂N]`.  These
are the surfaces that are fibres, over a point near which the map is a product, of a map to the
circle that induces `φ` (`Manifold3.IsDualSurface`), so the Thurston norm can be defined with
either.  It is enough that the images in `H₂(N, ∂N; ℝ)` are equal, where the dual of `φ` is
`Manifold3.IsRealLefschetzDual`.

## Main definition

* `Checks.HomologicalDual.IsHomologicalDual o φ S`: duality by homology.

## Main results

* `Checks.HomologicalDual.isDualSurface_iff_isHomologicalDual`: the agreement.
* `Checks.HomologicalDual.isDualSurface_iff_isRealLefschetzDual`: the same with real coefficients.
* `Checks.HomologicalDual.thurstonNormOfHom_eq_iInf_isHomologicalDual`: the Thurston norm.
-/

open AlgebraicTopology Set Topology TopManifold Manifold3 Checks.DualSurface Checks.SurfaceDuality
open scoped Manifold ContDiff

noncomputable section

namespace Checks.HomologicalDual

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {S : Set N}

/-- The subset `S` of a 3-manifold `N` is **dual to `φ` in homology**: it is a properly embedded
surface, and for some orientation of the surface the image of its fundamental class in
`H₂(N, ∂N; ℤ)` is the Poincaré–Lefschetz dual of `φ`. -/
def IsHomologicalDual (o : Manifold.Orientation (𝓡∂ 3) N) {x₀ : N}
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (S : Set N) : Prop :=
  IsProperSubmanifold 3 2 S ∧
    ∃ (hS : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (manifoldBoundary 2 ↥S)
        ((𝓡∂ 3).boundary N))
      (ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 ↥S)ᶜ)
      (ζ : relativeHomology ℤ (univ : Set ↥S) (manifoldBoundary 2 ↥S) (subset_univ _) 2),
      IsRelativeFundamentalClass ν ζ ∧ IsIntegralLefschetzDual o φ ((relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (subset_univ _)
        (subset_univ ((𝓡∂ 3).boundary N)) (mapsTo_univ _ _) hS 2).hom ζ)

variable {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {k : ℕ}

/-- A dual surface is dual in homology. -/
theorem isHomologicalDual_of_isDualSurface (o : Manifold.Orientation (𝓡∂ 3) N)
    (hk : Surface.HasChiMinus S k) (h : IsDualSurface φ S) : IsHomologicalDual o φ S := by
  have hSc : IsCompact S := isCompact_iff_compactSpace.2 hk.compactSpace
  have : CompactSpace ↥S := hk.compactSpace
  have hS := FurtherTheorems.DualSurface.exists_halfPlane_chart hk
  have hB := isClosed_boundary_of_forall_exists_chart hS
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 2) o
  obtain ⟨c, hc, hcf⟩ := exists_isTwoSidedCollar_of_isDualSurface hSc.isClosed h
  have hBN : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (manifoldBoundary 2 ↥S)
      ((𝓡∂ 3).boundary N) := fun s hs => by
    have h1 := (apply_mem_boundary_iff hc hS s 0).2 hs
    rwa [hc.apply_zero] at h1
  obtain ⟨z, hz, hgen⟩ := exists_chain_span_relChainClass hk
  obtain ⟨P⟩ := nonempty_parts hk hc hμ Subset.rfl (by simp) (fun _ => id)
    (Submodule.mem_sup_left hμ.2.1) hz hgen
  have hz' : singularChainBoundary S 2 (∑ j, (P.sign j : ℤ) • P.chain j) ∈
      singularChainsIn S (boundary 2 ↥S) 1 := by
    rw [map_sum]
    exact sum_mem fun j _ => by
      rw [map_zsmul]
      exact zsmul_mem (P.boundary_mem j) _
  obtain ⟨ν, hν⟩ := exists_isRelativeFundamentalClass_relChainClass hB hz' fun s hs =>
    P.span_relChainClass P.sign hs (hgen s hs)
  refine ⟨FurtherTheorems.DualSurface.isProperSubmanifold_of_isDualSurface h hk, hBN, ν, _, hν, ?_⟩
  rw [map_relChainClass (n := 2) ⟨Subtype.val, continuous_subtype_val⟩ hBN hz']
  have h1 := P.isIntegralLefschetzDual hμ 1 x₀
  simp only [Pi.one_apply, one_mul, Units.val_one, zpow_one] at h1
  have h2 : windingHom (∏ j, P.pass j) x₀ = φ :=
    MonoidHom.ext (hcf _ (IsPassage.prod P.isPassage hc P.disjoint P.cover))
  rwa [h2] at h1

/-- A properly embedded surface whose class is dual to `φ` with real coefficients is a dual
surface. -/
theorem isDualSurface_of_isRealLefschetzDual {o : Manifold.Orientation (𝓡∂ 3) N}
    (hk : Surface.HasChiMinus S k) (hSp : IsProperSubmanifold 3 2 S)
    (hBN : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (manifoldBoundary 2 ↥S)
      ((𝓡∂ 3).boundary N)) {ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 ↥S)ᶜ}
    {ζ : relativeHomology ℤ (univ : Set ↥S) (manifoldBoundary 2 ↥S) (subset_univ _) 2}
    (hν : IsRelativeFundamentalClass ν ζ)
    (h : IsRealLefschetzDual o (realClass φ) (relativeHomology.changeCoeff (Int.castRingHom ℝ) univ
      ((𝓡∂ 3).boundary N) (subset_univ _) 2 ((relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (subset_univ _)
        (subset_univ ((𝓡∂ 3).boundary N)) (mapsTo_univ _ _) hBN 2).hom ζ))) :
    IsDualSurface φ S := by
  have hSc : IsCompact S := isCompact_iff_compactSpace.2 hk.compactSpace
  have hS := FurtherTheorems.DualSurface.exists_halfPlane_chart hk
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 2) o
  obtain ⟨c, hc⟩ := exists_isTwoSidedCollar o hSp hk
  obtain ⟨z, hz, rfl, hgen⟩ := exists_relChainClass_eq_of_isRelativeFundamentalClass
    (isClosed_boundary_of_forall_exists_chart hS) hν
  obtain ⟨P⟩ := nonempty_parts hk hc hμ Subset.rfl (by simp) (fun _ => id)
    (Submodule.mem_sup_left hμ.2.1) hz hgen
  obtain ⟨c', hc', -, hF⟩ := P.exists_isPassage hc P.sign
  have h1 := P.isIntegralLefschetzDual hμ P.sign x₀
  simp only [Int.units_mul_self, Units.val_one, one_zsmul, P.sum_chain] at h1
  rw [map_relChainClass (n := 2) ⟨Subtype.val, continuous_subtype_val⟩ hBN hz] at h
  have h2 := eq_of_isRealLefschetzDual h h1.isRealLefschetzDual
  exact hF.isDualSurface hSc hc' fun γ => (DFunLike.congr_fun h2 γ).symm

/-- **Dual surfaces and Poincaré–Lefschetz duality.**  A compact orientable surface in a compact
connected oriented 3-manifold `N`, with or without boundary, is dual to a class `φ` of `H¹(N; ℤ)` as
a fibre of a map to the circle exactly when it is properly embedded and, for some orientation, its
class in `H₂(N, ∂N; ℤ)` is the Poincaré–Lefschetz dual of `φ`. -/
theorem isDualSurface_iff_isHomologicalDual (o : Manifold.Orientation (𝓡∂ 3) N)
    (hk : Surface.HasChiMinus S k) : IsDualSurface φ S ↔ IsHomologicalDual o φ S :=
  ⟨isHomologicalDual_of_isDualSurface o hk, fun ⟨hSp, hBN, _, _, hν, h⟩ =>
    isDualSurface_of_isRealLefschetzDual hk hSp hBN hν h.isRealLefschetzDual⟩

/-- **Dual surfaces and real Poincaré–Lefschetz duality.**  A compact orientable surface in a
compact connected oriented 3-manifold `N`, with or without boundary, is dual to `φ` exactly when it
is properly embedded and, for some orientation, the image in `H₂(N, ∂N; ℝ)` of its integral class is
the Poincaré–Lefschetz dual of the real class of `φ`. -/
theorem isDualSurface_iff_isRealLefschetzDual (o : Manifold.Orientation (𝓡∂ 3) N)
    (hk : Surface.HasChiMinus S k) :
    IsDualSurface φ S ↔ IsProperSubmanifold 3 2 S ∧
      ∃ (hS : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (manifoldBoundary 2 ↥S)
          ((𝓡∂ 3).boundary N))
        (ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 ↥S)ᶜ)
        (ζ : relativeHomology ℤ (univ : Set ↥S) (manifoldBoundary 2 ↥S) (subset_univ _) 2),
        IsRelativeFundamentalClass ν ζ ∧ IsRealLefschetzDual o (realClass φ)
          (relativeHomology.changeCoeff (Int.castRingHom ℝ) univ ((𝓡∂ 3).boundary N)
            (subset_univ _) 2 ((relativeHomology.map ℤ
              (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (subset_univ _)
              (subset_univ ((𝓡∂ 3).boundary N)) (mapsTo_univ _ _) hS 2).hom ζ)) := by
  refine ⟨fun h => ?_, fun ⟨hSp, hBN, _, _, hν, h⟩ =>
    isDualSurface_of_isRealLefschetzDual hk hSp hBN hν h⟩
  obtain ⟨hSp, hBN, ν, ζ, hν, h⟩ := isHomologicalDual_of_isDualSurface o hk h
  exact ⟨hSp, hBN, ν, ζ, hν, h.isRealLefschetzDual⟩

/-- **The Thurston norm by homology.**  The Thurston norm of a class `φ` of `H¹(N; ℤ)` is the least
complexity of a properly embedded surface whose class in `H₂(N, ∂N; ℤ)` is the Poincaré–Lefschetz
dual of `φ`. -/
theorem thurstonNormOfHom_eq_iInf_isHomologicalDual (o : Manifold.Orientation (𝓡∂ 3) N) :
    thurstonNormOfHom φ = ⨅ (S : Set N) (k : ℕ) (_ : IsHomologicalDual o φ S)
      (_ : Surface.HasChiMinus S k), (k : ℕ∞) := by
  refine iInf_congr fun S => iInf_congr fun k => ?_
  by_cases hk : Surface.HasChiMinus S k
  · rw [isDualSurface_iff_isHomologicalDual o hk]
  · simp [hk]

end Checks.HomologicalDual
