/-
A smooth fibration over the circle: the three-torus.
-/
import Canon.Topology.FibersOverCircle
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# A smooth fibration over the circle: the three-torus

The three-torus `S¹ × (S¹ × S¹)`, charted over the half-space of dimension three, is a compact
oriented smooth 3-manifold, and its projection to the first circle is a smooth fibration: one
trivialisation over the whole circle, with fibre the torus charted over the half-plane, is smooth
in both directions.  The class that the projection induces on the fundamental group is not
trivial.
-/

open scoped Manifold ContDiff
open Bundle

noncomputable section

namespace Manifold

/-- The bijection of coordinates `(t; x, y) ↦ (x, y, t)` used to chart the three-torus
`S¹ × (S¹ × S¹)` over the half-space. -/
def threeTorusCoord : Fin 1 ⊕ Fin 2 ≃ Fin 3 :=
  (Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv

/-- The coordinate `0` of the torus factor is the coordinate `0` of the three-torus. -/
theorem threeTorusCoord_inr_zero : threeTorusCoord (Sum.inr 0) = 0 := rfl

/-- The three-torus `S¹ × (S¹ × S¹)`, charted over the half-space of dimension three: a closed
3-manifold. -/
abbrev ThreeTorusOverHalfSpace : Type :=
  EuclideanProdOverHalfSpace threeTorusCoord threeTorusCoord_inr_zero (Circle × TorusOverHalfSpace)

namespace ThreeTorusOverHalfSpace

/-- The identity map from the product of the circle and the torus, with its product smooth
structure, onto the three-torus charted over the half-space, as a diffeomorphism. -/
def ofProd :
    (Circle × TorusOverHalfSpace) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 2), 𝓡∂ 3⟯ ThreeTorusOverHalfSpace :=
  EuclideanProdOverHalfSpace.diffeomorph threeTorusCoord threeTorusCoord_inr_zero
    (Circle × TorusOverHalfSpace) ∞

/-- The standard orientation of the three-torus charted over the half-space: the product of the
counterclockwise orientation of the circle and the standard orientation of the torus. -/
def orientation : Orientation (𝓡∂ 3) ThreeTorusOverHalfSpace :=
  EuclideanProdOverHalfSpace.orientation threeTorusCoord threeTorusCoord_inr_zero
    (Surface.circleOrientation.prod TorusOverHalfSpace.orientation)

/-- The projection of the three-torus to its first circle. -/
def proj : C(ThreeTorusOverHalfSpace, Circle) :=
  ⟨fun x => (ofProd.symm x).1, continuous_fst.comp ofProd.symm.continuous⟩

/-- The trivialisation of the projection of the three-torus over the whole circle, with fibre
the torus: the identity map to the product. -/
def trivialization : Trivialization TorusOverHalfSpace proj where
  toOpenPartialHomeomorph := ofProd.symm.toHomeomorph.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The trivialisation of the projection of the three-torus is smooth in both directions. -/
theorem contMDiffOn_trivialization :
    ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ trivialization trivialization.source ∧
      ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ trivialization.toOpenPartialHomeomorph.symm
        trivialization.target :=
  ⟨ofProd.symm.contMDiff.contMDiffOn, ofProd.contMDiff.contMDiffOn⟩

/-- The circle `z ↦ (z, t)` of the three-torus, for a point `t` of the torus. -/
def incl (t : TorusOverHalfSpace) : C(Circle, ThreeTorusOverHalfSpace) :=
  ⟨fun z => ofProd (z, t), ofProd.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The class that the projection of the three-torus to its first circle induces on the
fundamental group is not trivial: the circle through the base point in the direction of the
first factor is mapped identically onto the circle. -/
theorem windingNumber_comp_map_proj_ne_one (x₀ : ThreeTorusOverHalfSpace) :
    (Circle.windingNumber (proj x₀)).comp (FundamentalGroup.map proj x₀) ≠ 1 := by
  intro h
  have hw : ⇑(Circle.windingNumber (proj x₀)) = ⇑(Circle.fundamentalGroupEquiv (proj x₀)) :=
    funext (Circle.ofAdd_round_monodromy_exp _)
  obtain ⟨γ, hγ⟩ : ∃ γ, Circle.windingNumber (proj x₀) γ = Multiplicative.ofAdd 1 := by
    rw [hw]
    exact (Circle.fundamentalGroupEquiv _).surjective _
  have key : FundamentalGroup.map proj x₀
      (FundamentalGroup.map (incl (ofProd.symm x₀).2) (proj x₀) γ) = γ :=
    (FundamentalGroup.map_comp_apply proj (incl (ofProd.symm x₀).2) (proj x₀) γ).symm.trans
      (FundamentalGroup.map_id_apply (proj x₀) γ)
  have h1 : Circle.windingNumber (proj x₀) (FundamentalGroup.map proj x₀
      (FundamentalGroup.map (incl (ofProd.symm x₀).2) (proj x₀) γ)) = 1 :=
    DFunLike.congr_fun h (FundamentalGroup.map (incl (ofProd.symm x₀).2) (proj x₀) γ)
  rw [key, hγ] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- The three-torus charted over the half-space is homeomorphic to the product of three
circles. -/
def homeomorphProd : ThreeTorusOverHalfSpace ≃ₜ Circle × (Circle × Circle) :=
  ofProd.symm.toHomeomorph.trans
    ((Homeomorph.refl Circle).prodCongr TorusOverHalfSpace.ofProd.symm.toHomeomorph)

end ThreeTorusOverHalfSpace

end Manifold

namespace Manifold3

open Manifold

/-- **A smooth fibration over the circle exists.**  There is a compact Hausdorff oriented smooth
3-manifold `M`, charted over the half-space, with a map `f : M → S¹` such that every point of
the circle lies in the base set of a local trivialisation `f⁻¹(U) ≅ U × F` of `f` that is smooth
in both directions and whose fibre `F` is a smooth surface with boundary, and such that the class
that `f` induces on the fundamental group is not trivial.  Such an `M` is the three-torus
`S¹ × S¹ × S¹` with the projection to the first circle, whose fibre is the torus. -/
theorem exists_smooth_bundle_threeTorus :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : T2Space M) (_ : CompactSpace M) (_ : IsManifold (𝓡∂ 3) ∞ M)
      (_ : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) (f : C(M, Circle)),
      (∀ b : Circle, ∃ (F : Type) (_ : TopologicalSpace F)
        (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
        (e : Trivialization F f), b ∈ e.baseSet ∧
        ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source ∧
        ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target) ∧
      (Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀) ≠ 1 ∧
      Nonempty (M ≃ₜ Circle × (Circle × Circle)) :=
  ⟨ThreeTorusOverHalfSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ThreeTorusOverHalfSpace.orientation,
    ThreeTorusOverHalfSpace.ofProd (1, TorusOverHalfSpace.mk 1 1), ThreeTorusOverHalfSpace.proj,
    fun b => ⟨TorusOverHalfSpace, inferInstance, inferInstance, inferInstance,
      ThreeTorusOverHalfSpace.trivialization, Set.mem_univ b,
      ThreeTorusOverHalfSpace.contMDiffOn_trivialization⟩,
    ThreeTorusOverHalfSpace.windingNumber_comp_map_proj_ne_one _,
    ⟨ThreeTorusOverHalfSpace.homeomorphProd⟩⟩

end Manifold3
