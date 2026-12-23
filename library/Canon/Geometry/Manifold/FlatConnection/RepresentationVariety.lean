import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Topology.Knot.Braid.PureBraid
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.GroupTheory.GroupExtension.Defs

open CategoryTheory Opposite

universe u

noncomputable section

namespace FlatConnection

variable {α ι G : Type*} [Group G]

/-- The relator map `p : G^n → G^l`, `ρ ↦ (rⱼ(ρ(g₁), …, ρ(gₙ)))ⱼ`, for `⟨α | r⟩`.
Wider than the source: `α`, `ι` are arbitrary and `G` is any group; the source has a finite
presentation of `π₁ M` and a Lie group `G`.
See more: thurston-gt3m-notes, §5.2, unnumbered.
Catalogue: qt-con-representation-variety. -/
def relatorMap (r : ι → FreeGroup α) (ρ : α → G) : ι → G := fun j => FreeGroup.lift ρ (r j)

/-- Thurston's representation variety `D = p⁻¹(1, …, 1) ⊂ G^n` of `⟨α | r⟩`: the tuples
satisfying every relator (product topology when `G` is a topological group).
Wider than the source: `r` is any family of relators over arbitrary `α`, `ι`, with no tie to a
manifold, and `G` is any group; the source has a finite presentation of `π₁ M` and a Lie group.
See more: thurston-gt3m-notes, §5.2, unnumbered.
Catalogue: qt-con-representation-variety. -/
def representationVariety (r : ι → FreeGroup α) : Set (α → G) := relatorMap r ⁻¹' {1}

end FlatConnection

namespace AlgebraicGeometry

/-- `R_G(S)`, the representation variety of `π₁(S, x)` in a group scheme `G` over `B`, as its
functor of points `T ↦ Hom(π₁(S, x), G(T))` on `B`-schemes (`G`-local systems framed at `x`).
See more: bzbj-integrating-quantum-groups, §1.3.3, unnumbered.
See more: cooke-excision-skein-categories, Definition 3.1.
See more: ganev-jordan-safronov, §1.1, unnumbered.
Catalogue: qt-def-representation-variety-of-a-surface. -/
def representationVarietyFunctor (S : Type u) [TopologicalSpace S] (x : S) {B : Scheme.{u}}
    (G : Over B) [GrpObj G] : (Over B)ᵒᵖ ⥤ Type u :=
  yonedaGrpObj G ⋙ coyoneda.obj (op (GrpCat.of (FundamentalGroup S x)))

end AlgebraicGeometry

section PuncturedTangent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The punctured tangent bundle `T'S`: tangent vectors `(y, v)` with `v ≠ 0`.
Wider than the source: any C¹ manifold; the page has surfaces (`dim E = 2`).
See more: fock-goncharov-moduli-local-systems, §2.4, prose, unnumbered (mid-page, at (2.7)).
Catalogue: qt-con-the-quotient-1-s-y-by-the-subgroup-2z. -/
abbrev PuncturedTangentBundle : Type _ := {v : TangentBundle I M // v.2 ≠ 0}

namespace PuncturedTangentBundle

variable {I M}
/-- The inclusion `T_yS ∖ 0 ↪ T'S` of the punctured fibre at `y`.
The domain is written `E ∖ 0`, since `TangentSpace I y` is `E` by definition.
Wider than the source: any C¹ manifold; the page has surfaces.
See more: fock-goncharov-moduli-local-systems, §2.4, prose, unnumbered (mid-page, at (2.7)).
Catalogue: qt-con-the-quotient-1-s-y-by-the-subgroup-2z. -/
def fibreInclusion (y : M) : C({v : E // v ≠ 0}, PuncturedTangentBundle I M) where
  toFun v := ⟨⟨y, v.1⟩, v.2⟩
  continuous_toFun := ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I) y).comp
    continuous_subtype_val).subtype_mk _

/-- The projection `T'S → S`, `(y, v) ↦ y`.
The source prints this map only through the arrow π₁(T'S,x) → π₁(S,y) of (2.7).
Wider than the source: any C¹ manifold; the page has surfaces.
See more: fock-goncharov-moduli-local-systems, §2.4, prose, unnumbered (mid-page, at (2.7)).
Catalogue: qt-con-the-quotient-1-s-y-by-the-subgroup-2z. -/
def proj : C(PuncturedTangentBundle I M, M) :=
  ⟨fun v => v.1.proj, (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val⟩

/-- The subgroup of `π₁(T'S, x)` of fibre loops: the image of `π₁(T_yS ∖ 0, v)`, `x = (y, v)`.
See more: fock-goncharov-moduli-local-systems, §2.4, prose, unnumbered (mid-page, at (2.7)).
Catalogue: qt-con-the-quotient-1-s-y-by-the-subgroup-2z. -/
def fibreLoops (x : PuncturedTangentBundle I M) :
    Subgroup (FundamentalGroup (PuncturedTangentBundle I M) x) :=
  (FundamentalGroup.map (fibreInclusion (I := I) x.1.1) (⟨x.1.2, x.2⟩ : {v : E // v ≠ 0})).range

end PuncturedTangentBundle

end PuncturedTangent
