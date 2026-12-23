import Canon.AlgebraicGeometry.Group.Torsor.Connection.Degree
import Canon.Lemmas.ComplementaryLemmas.ConstantGroup.Section
import Canon.Lemmas.ComplementaryLemmas.ConstantGroup.TorusDegree

/-!
# Tests for the degree of a principal bundle

A family of bundles over a base that is not empty has at most one degree, and exactly one if it is a
family on a curve and the base is connected. Families that map to each other have the same degree.
The trivial bundle on a curve has degree zero, and the bundles under the multiplicative group on a
curve take every degree.
-/

namespace AlgebraicGeometry.Bun

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

attribute [local instance] ComplementaryLemmas.ConstantGroup.grpObjSpec Over.grpObjMkPullbackSnd

variable {X : Scheme.{u}} {k H : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)} [CommRing H]
  [HopfAlgebra k H]

/-- A family that maps to a family of degree `u`, such as a base change of it or an isomorphic
family, has degree `u`.
Catalogue: rt-def-degree-functional-p-bundle. -/
theorem HasDegree.of_hom {F F' : BunG q (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))}
    (h : F ⟶ F') {u : Additive (GroupLike k H) →+ ℤ} (hF' : F'.HasDegree u) : F.HasDegree u :=
  fun φ => by
    let m := ((ComplementaryLemmas.ConstantGroup.toBun q _).map h).map
    have := LanglandsSpectral.isIso_pullbackComparison m (ComplementaryLemmas.TorsorDegree.characterLine φ)
    exact ((hF' φ).pullback _).of_iso (asIso (LanglandsSpectral.pullbackComparison m _))

/-- A family over a base that is not empty has at most one degree.
Catalogue: rt-def-degree-functional-p-bundle. -/
theorem HasDegree.unique {F : BunG q (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))}
    (t : F.base.left) {u v : Additive (GroupLike k H) →+ ℤ} (hu : F.HasDegree u)
    (hv : F.HasDegree v) : u = v :=
  AddMonoidHom.ext fun φ => HasFibreDegree.eq (ComplementaryLemmas.TorsorDegree.isInvertible_line _ _) t
    (hu φ.toMul) (hv φ.toMul)

/-- A family of bundles on a curve with a section, such as the trivial bundle, has degree `0`.
Catalogue: rt-def-degree-functional-p-bundle. -/
theorem hasDegree_zero_of_section [IsAlgClosed k] [IsSmoothProjectiveCurve q]
    [Algebra.FiniteType k H] {F : BunG q (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))}
    {s : (Over.pullback q).obj F.base ⟶ F.torsor.tot} (hs : s ≫ F.torsor.proj = 𝟙 _) :
    F.HasDegree 0 := fun φ => by
  obtain ⟨t, ht⟩ := ComplementaryLemmas.ConstantGroup.exists_section_toBun F hs
  exact ComplementaryLemmas.ConstantGroup.hasFibreDegree_line_of_section ht φ

/-- A family of bundles on a curve over a connected base has exactly one degree.
Catalogue: rt-def-degree-functional-p-bundle. -/
theorem existsUnique_hasDegree [IsAlgClosed k] [IsSmoothProjectiveCurve q]
    (F : BunG q (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))) [ConnectedSpace F.base.left] :
    ∃! u, F.HasDegree u :=
  ComplementaryLemmas.ConstantGroup.existsUnique_hasDegree F

/-- The bundles under the multiplicative group `𝔾_m = Spec k[T, T⁻¹]` on a curve take every degree.
Catalogue: rt-def-degree-functional-p-bundle. -/
theorem exists_hasDegree_laurentPolynomial [IsAlgClosed k] [IsSmoothProjectiveCurve q]
    (u : Additive (GroupLike k (LaurentPolynomial k)) →+ ℤ) :
    ∃ F : BunG q (Spec (CommRingCat.of (LaurentPolynomial k)) ↘ Spec (CommRingCat.of k)),
      F.base = Over.mk (𝟙 _) ∧ F.HasDegree u :=
  ComplementaryLemmas.ConstantGroup.exists_hasDegree_torus q (BialgEquiv.refl k _) _ u

end AlgebraicGeometry.Bun
