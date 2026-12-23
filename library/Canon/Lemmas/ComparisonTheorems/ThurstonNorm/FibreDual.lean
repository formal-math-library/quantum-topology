/-
The fundamental class of a fibre of a map to the circle is a Poincaré–Lefschetz dual.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.SmoothOrientation
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Agreement
import Canon.Lemmas.Manifold.Orientation.InteriorClass
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.FurtherTheorems.DualSurface.ProjectionClass
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Manifold.Orientation.Prod
import Canon.Manifold3.IntegralFirstCohomology
import Canon.Manifold3.ThurstonSeminorm.RelativeCapProduct
import Canon.Surface.Torus

/-!
# Fibres of circle maps and the cap product

Let `M` be a compact connected 3-manifold with a smooth structure, with or without boundary, and
let `S` be a compact surface that is a fibre of a map to the circle inducing the class `φ` of degree
one.  Then the image of a fundamental class of `S` is the cap product of `φ` with the fundamental
class of `M`.  For instance `S` is a slice of the product of the circle and a surface.

## Main definition

* `ComparisonTheorems.ThurstonNorm.projectionClass x₀`: the class of the projection `S¹ × D → S¹`.

## Main results

* `ComparisonTheorems.ThurstonNorm.exists_isRelativeCapProduct_of_isDualSurface`: fibres of circle maps.
* `ComparisonTheorems.ThurstonNorm.exists_smoothStructure_circle_prod`: products with the circle.
-/

open AlgebraicTopology Manifold3 Set TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.ThurstonNorm

variable {M : Type} [TopologicalSpace M] {x₀ : M} {S : Set M}

/-- A class given by a cap product on front faces is a cap product on back faces, whichever way the
boundary is written. -/
theorem isRelativeCapProduct_of_frontCapChain {B B' : Set M} (hB : B = B')
    (hS : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (boundary 2 ↥S) B)
    {ζ : relativeHomology ℤ (univ : Set ↥S) (boundary 2 ↥S) (subset_univ _) 2}
    {z : singularChain M 3} {α : singularCochain M ℤ 1}
    (hz : singularChainBoundary M 3 z ∈ singularChainsIn M B 2)
    (hα : singularCoboundary ℤ M ℤ 1 α = 0)
    (h : relChainClass B' 2 (frontCapChain 1 2 3 α z) = (relativeHomology.map ℤ
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (subset_univ _)
      (subset_univ B') (mapsTo_univ _ _) (hB ▸ hS) 2).hom ζ) :
    IsRelativeCapProduct (p := 2) (q := 1) (Submodule.Quotient.mk ⟨α, hα⟩) (relChainClass B 3 z)
      ((relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (subset_univ _)
        (subset_univ B) (mapsTo_univ _ _) hS 2).hom ζ) := by
  subst hB
  refine ⟨⟨α, hα⟩, z, rfl, hz, rfl, ?_⟩
  have h1 := homologousRel_capChain_frontCapChain hα (n := 2) hz
  rw [neg_one_sq, one_smul] at h1
  exact (relChainClass_eq_of_homologousRel (n := 2)
    (singularChainBoundary_frontCapChain_mem (n := 1) hα hz) h1.symm).symm.trans h

/-- If there is a cap product with a relative class, then `0` is its cap product with `0`. -/
theorem IsRelativeCapProduct.zero {A : Set M} {γ : singularCohomologyB ℤ M ℤ 1}
    {w : relativeHomology ℤ (univ : Set M) A (subset_univ _) 3}
    {y : relativeHomology ℤ (univ : Set M) A (subset_univ _) 2}
    (h : IsRelativeCapProduct (p := 2) (q := 1) γ w y) :
    IsRelativeCapProduct (p := 2) (q := 1) (Submodule.Quotient.mk 0) w 0 := by
  obtain ⟨-, z, -, hz, hw, -⟩ := h
  refine ⟨0, z, rfl, hz, hw, ?_⟩
  rw [Submodule.coe_zero, capChain_zero_left, relChainClass_zero]

/-- **Fibres of circle maps are Poincaré–Lefschetz dual.**  A compact surface that is a fibre of a
circle map inducing `φ` has an orientation for which the image of its fundamental class is the cap
product of `φ` with the fundamental class of `M`. -/
theorem exists_isRelativeCapProduct_of_isDualSurface [T2Space M] [CompactSpace M]
    [ConnectedSpace M]
    (hM : ∃ _ : ChartedSpace (EuclideanHalfSpace 3) M, IsManifold (𝓡∂ 3) ∞ M)
    (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ) {φ : IntegralFirstCohomology M x₀} {c : ℕ}
    (hc : Surface.HasChiMinus S c) (h : IsDualSurface φ S) :
    IsCompact S ∧ IsProperSubmanifold 3 2 S ∧ ∃ (ν : ROrientation ℤ 2 ↥(boundary 2 ↥S)ᶜ)
      (hS : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (boundary 2 ↥S)
        (boundary 3 M))
      (ζ : relativeHomology ℤ (univ : Set ↥S) (boundary 2 ↥S) (subset_univ _) 2)
      (α : singularCocyclesB ℤ M ℤ 1)
      (w : relativeHomology ℤ (univ : Set M) (boundary 3 M) (subset_univ _) 3),
      IsRelativeFundamentalClass ν ζ ∧ IsRelativeFundamentalClass μ w ∧
      (∀ γ : Path x₀ x₀, (α : singularCochain M ℤ 1) (SingularSimplex.ofPath γ) =
        (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd) ∧
      IsRelativeCapProduct (Submodule.Quotient.mk α) w ((relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (subset_univ _)
        (subset_univ (boundary 3 M)) (mapsTo_univ _ _) hS 2).hom ζ) := by
  obtain ⟨_, _⟩ := hM
  have hB : boundary 3 M = (𝓡∂ 3).boundary M := boundary_eq_modelBoundary
  obtain ⟨o, ho⟩ := exists_orientation_isFundamentalCycle_iff μ
  obtain ⟨hSp, hS, ν, ζ, hζ, z, α, hz, hα, hφ, h⟩ :=
    Checks.HomologicalDual.isHomologicalDual_of_isDualSurface o hc h
  obtain ⟨hz, hw⟩ := (ho z).1 hz
  exact ⟨isCompact_iff_compactSpace.2 hc.compactSpace, hSp, ν, hB ▸ hS, ζ, ⟨α, hα⟩,
    relChainClass (boundary 3 M) 3 z, hζ, hw, hφ,
    isRelativeCapProduct_of_frontCapChain hB _ hz hα h⟩

/-- The class in `H¹(S¹ × D; ℤ)` of the projection of the product to the circle. -/
abbrev projectionClass {D : Type} [TopologicalSpace D] (x₀ : Circle × D) :
    IntegralFirstCohomology (Circle × D) x₀ :=
  (Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)

/-- The class of the projection is not trivial. -/
theorem projectionClass_ne_one {D : Type} [TopologicalSpace D] (x₀ : Circle × D) :
    projectionClass x₀ ≠ 1 := fun h => by
  obtain ⟨γ, hγ⟩ := FurtherTheorems.DualSurface.exists_windingNumber_map_fst_eq x₀ (.ofAdd 1)
  have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 := hγ.symm.trans (DFunLike.congr_fun h γ)
  have h2 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1
  exact one_ne_zero h2

/-- The coordinates of `ℝ × ℝ²` as those of `ℝ³`, the circle coordinate last. -/
def productCoord : Fin 1 ⊕ Fin 2 ≃ Fin 3 := (Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv

/-- The first coordinate of the surface is the first one of the half-space. -/
theorem productCoord_inr_zero : productCoord (Sum.inr 0) = 0 := rfl

section Product

variable (D : Type) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]

/-- The product of the circle and a surface with boundary has a smooth structure. -/
theorem exists_smoothStructure_circle_prod [IsManifold (𝓡∂ 2) ∞ D] :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) (Circle × D), IsManifold (𝓡∂ 3) ∞ (Circle × D) :=
  ⟨inferInstanceAs (ChartedSpace _
      (Manifold.EuclideanProdOverHalfSpace productCoord productCoord_inr_zero _)),
    inferInstanceAs (IsManifold (𝓡∂ 3) ∞
      (Manifold.EuclideanProdOverHalfSpace productCoord productCoord_inr_zero (Circle × D)))⟩

/-- The interior of the product of the circle and an oriented surface has an orientation in local
homology. -/
theorem nonempty_rOrientation_circle_prod [T2Space D] [IsManifold (𝓡∂ 2) 1 D]
    (o : Manifold.Orientation (𝓡∂ 2) D) :
    Nonempty (ROrientation ℤ 3 ↥(boundary 3 (Circle × D))ᶜ) := by
  let P := Manifold.EuclideanProdOverHalfSpace productCoord productCoord_inr_zero (Circle × D)
  have : T2Space P := inferInstanceAs (T2Space (Circle × D))
  exact nonempty_rOrientation_compl_boundary (N := P)
    ⟨Manifold.EuclideanProdOverHalfSpace.orientation productCoord productCoord_inr_zero
      (Surface.circleOrientation.prod o)⟩

end Product

/-- The product of the circle and a closed surface has a smooth structure. -/
theorem exists_smoothStructure_circle_prod_standard (g : ℕ) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) (Circle × Surface.standard g),
      IsManifold (𝓡∂ 3) ∞ (Circle × Surface.standard g) :=
  exists_smoothStructure_circle_prod (Manifold.OverHalfSpace 2 (Surface.standard g))

/-- The product of the circle and a closed oriented surface has an orientation in local homology. -/
theorem nonempty_rOrientation_circle_prod_standard (g : ℕ) :
    Nonempty (ROrientation ℤ 3 ↥(boundary 3 (Circle × Surface.standard g))ᶜ) :=
  nonempty_rOrientation_circle_prod (Manifold.OverHalfSpace 2 (Surface.standard g))
    (Manifold.OverHalfSpace.orientation 2 (Surface.standardOrientation g))

/-- The closed surface of genus `g` is compact and path connected, and a slice of its product with
the circle has a complexity. -/
theorem exists_hasChiMinus_slice (g : ℕ) (p : Circle) : CompactSpace (Surface.standard g) ∧
    PathConnectedSpace (Surface.standard g) ∧
      ∃ c, Surface.HasChiMinus ↥{q : Circle × Surface.standard g | q.1 = p} c := by
  have h : Surface.IsOfType ↥(univ : Set (Surface.standard g)) g 0 0 :=
    ⟨fun j => j.elim0, ∅, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, rfl,
      ⟨Homeomorph.setCongr (by simp)⟩⟩
  have hc := Surface.hasChiMinus_of_fintype (ι := Unit) (fun _ => univ) (fun _ => g) (fun _ => 0)
    (fun _ => isOpen_univ) (fun i j hij => (hij (Subsingleton.elim i j)).elim) (iUnion_const _)
    fun _ => h
  exact ⟨hc.compactSpace, isPathConnected_iff_pathConnectedSpace.1
    (Surface.StandardModel.isPathConnected_carrier g), _, hc.of_homeomorph
    { toFun := fun y => ⟨(p, y), rfl⟩
      invFun := fun q => q.1.2
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl) }⟩

end ComparisonTheorems.ThurstonNorm
