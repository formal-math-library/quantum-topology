import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

universe u u₂ v₂

open CategoryTheory MonoidalCategory Simplicial

namespace AlgebraicGeometry

variable (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V]

/-- The coordinate ring `Sym(V^*)` of the vector space `V` regarded as a `k`-scheme.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
abbrev vectorSpaceScheme.coordinateRing : Type u := SymmetricAlgebra k (Module.Dual k V)

/-- The vector space `V` as the `k`-scheme `Spec Sym(V^*) → Spec k`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
noncomputable def vectorSpaceScheme : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (vectorSpaceScheme.coordinateRing k V))))

/-- The `k`-point of `V` at the vector `v`: `Spec k → Spec Sym(V^*)`, the coordinate `φ`
taking the value `φ v`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
noncomputable def vectorSpaceScheme.point (v : V) :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ vectorSpaceScheme k V :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (SymmetricAlgebra.lift (Module.Dual.eval k V v) : coordinateRing k V →ₐ[k] k).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      convert Spec.map_id (CommRingCat.of k)
      ext x
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap_of_tower,
        Algebra.algebraMap_self, CommRingCat.ofHom_id, CommRingCat.hom_id, RingHom.id_apply])

/-- The origin `pt → V`, the `k`-point of the zero vector.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
noncomputable def vectorSpaceScheme.origin :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ vectorSpaceScheme k V :=
  vectorSpaceScheme.point k V 0

variable {k}

/-- A presentation of the DG scheme `Z` (affine: its classical truncation is affine) as a global
complete intersection: a Cartesian square `Z → U ← pt`-over-`V`, i.e. a smooth `k`-scheme `U`, a
finite-dimensional vector space `V`, a map `s : U → V` and an equivalence `Z ≃ U ×^L_V pt` with the
derived fibre of `s` over the origin; `ι : Z → U` is the first projection.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.1.1, unnumbered.
Catalogue: rt-con-presentation-affine-dg-scheme-global-complete-intersection. -/
structure DerivedGeometry.GlobalCompleteIntersection
    (G : DerivedGeometry.{u, u + 1, v₂, u₂} (Over (Spec (CommRingCat.of k))))
    (z : G.DSch _⦋0⦌) where
  /-- `Z` is affine: its classical truncation is an affine scheme. -/
  isAffine : IsAffine (nerveEquiv (G.trunc.app _ z)).left
  /-- The smooth ambient scheme `U`. -/
  U : Over (Spec (CommRingCat.of k))
  smooth : Smooth U.hom
  /-- The vector space `V`. -/
  V : ModuleCat.{u} k
  [finite : Module.Finite k V]
  /-- The map `s : U → V`. -/
  s : U ⟶ vectorSpaceScheme k V
  /-- `Z ≃ U ×^L_V pt`. -/
  equiv : G.hoObj z ≅ G.hoObj (G.derivedFiberProduct s (vectorSpaceScheme.origin k V))

attribute [instance] DerivedGeometry.GlobalCompleteIntersection.finite

end AlgebraicGeometry
