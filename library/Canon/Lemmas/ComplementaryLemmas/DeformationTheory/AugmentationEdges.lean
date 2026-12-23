import Canon.AlgebraicGeometry.Prestack.DeformationTheory.SplitExtension
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroModuleProjection
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnitalLifts.Invertible

/-!
# The edges of a split square-zero extension

The triangle `B ⟶ B ⊕ M ⟶ B` of a module consists of its zero section, its augmentation and the
identity of `B`.  If the module is zero, then the zero section and the augmentation are invertible.

## Main definitions and results

* `ComplementaryLemmas.DeformationTheory.splitTriangle`: the triangle of a module.
* `ComplementaryLemmas.DeformationTheory.isInvertibleEdge_augmentation`: the augmentation of a zero module.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable {k : Type u} [CommRing k]

/-- The triangle `B ⟶ B ⊕ M ⟶ B` of a module, in the animated algebras. -/
def splitTriangle (M : (animatedModules k) _⦋0⦌) : (animatedAlgebras k) _⦋2⦌ :=
  SSet.yonedaEquiv (homOfVertex ((splitExtension k).app _ M))

/-- The edges of the triangle of a module. -/
theorem yonedaEquiv_symm_δ_splitTriangle (M : (animatedModules k) _⦋0⦌) (i : Fin 3) :
    SSet.yonedaEquiv.symm ((animatedAlgebras k).δ i (splitTriangle M)) =
      homOfVertex ((splitExtension k ≫ (pre (stdSimplex.δ i)).app _).app _ M) :=
  (Equiv.symm_apply_eq _).2 ((yonedaEquiv_δ_comp i _).symm.trans
    (congrArg SSet.yonedaEquiv (homOfVertex_pre_app_vertex _ _).symm))

/-- The composite of the triangle is the identity. -/
theorem δ_one_splitTriangle {B : (animatedAlgebras k) _⦋0⦌}
    (I : (modulesOver B : SSet.{u + 1}) _⦋0⦌) :
    (animatedAlgebras k).δ 1 (splitTriangle I.1) = (animatedAlgebras k).σ 0 B := by
  refine SSet.yonedaEquiv.symm.injective ((yonedaEquiv_symm_δ_splitTriangle I.1 1).trans ?_)
  rw [splitExtension_edge, NatTrans.comp_app_apply]
  have hB : (animatedModules.toAlgebra k).app _ I.1 = B :=
    (InfinityCat.vertex_mem_fibre_iff _ _ _).1 I.2
  rw [hB, Equiv.eq_symm_apply, ← SSet.yonedaEquiv_const_one]
  refine congrArg SSet.yonedaEquiv ?_
  rw [homOfVertex, SSet.yonedaEquiv_symm_zero, ← const_comp, uncurry_natural_left, uncurry_curry]
  simp

/-- A zero object among the modules over an algebra is a zero module. -/
theorem isZero_of_isZeroVertex {B : (animatedAlgebras k) _⦋0⦌}
    {Z : (modulesOver B : SSet.{u + 1}) _⦋0⦌}
    (hZ : IsZeroVertex (modulesOver B : SSet.{u + 1}) Z) : animatedModules.IsZero Z.1 := by
  obtain ⟨X, hX⟩ := Z
  obtain rfl := (vertex_mem_fibre_iff _ _ _).1 hX
  exact hZ

/-- The augmentation of a zero module is invertible. -/
theorem isInvertibleEdge_augmentation {M : (animatedModules k) _⦋0⦌}
    (hM : animatedModules.IsZero M) : (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge
      (SSet.yonedaEquiv (homOfVertex ((augmentation k).app _ M))) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  refine isInvertibleEdge_restrict (cast (congrArg (algebraPresheaves k).IsInvertibleEdge ?_)
    (isInvertibleEdge_squareZeroTriangle_projection hM))
  refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv (homOfVertex_augmentation M)).symm.trans
    (SSet.yonedaEquiv_comp _ _))
  rw [SSet.yonedaEquiv_comp]
  refine congrArg ((homOfVertex ((squareZeroTriangle k).app _ M)).app _) ?_
  exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- A section of an invertible map is invertible. -/
theorem isInvertibleEdge_of_comp_eq_identity {X : SSet.{u}} [Quasicategory X] {B : X _⦋0⦌}
    {d : X _⦋2⦌} (h₀ : X.IsInvertibleEdge (X.δ 0 d)) (h₁ : X.δ 1 d = X.σ 0 B) :
    X.IsInvertibleEdge (X.δ 2 d) := by
  refine (isInvertibleEdge_iff_edge (Edge.mk' _)).1
    (CoreKan.isInvertibleEdge_face d 2 fun j hj => (isInvertibleEdge_iff_edge _).2 ?_)
  obtain rfl | rfl : j = 0 ∨ j = 1 := by
    revert j
    decide
  · exact h₀
  · exact h₁ ▸ ⟨(Edge.InvStruct.invStructId B).ofEq rfl⟩

/-- The zero section of a zero module is invertible. -/
theorem isInvertibleEdge_zeroSection {M : (animatedModules k) _⦋0⦌}
    (hM : animatedModules.IsZero M) : (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge
      (SSet.yonedaEquiv (homOfVertex ((zeroSection k).app _ M))) := by
  have := animatedAlgebras.quasicategory k
  have h := fun i => (Equiv.symm_apply_eq _).1 (yonedaEquiv_symm_δ_splitTriangle M i)
  exact h 2 ▸ isInvertibleEdge_of_comp_eq_identity ((h 0).symm ▸ isInvertibleEdge_augmentation hM)
    (δ_one_splitTriangle (animatedModules.overSelf M))

end ComplementaryLemmas.DeformationTheory

end
