import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.PairIndex
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Algebras as pairs with the zero module

Restriction along the functor that forgets the module sends an animated algebra `B` to the pair
`(B, 0)`.  This is a section of the projection from pairs to their algebras.

## Main definitions and results

* `DerivedGeometry.Cotangent.zeroSection`, with `DerivedGeometry.Cotangent.zeroSection_toAlgebra`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

variable (k : Type u) [CommRing k]

/-- Forgetting the module respects coproducts. -/
theorem isProductPreservingModule_algebraPart
    {p : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hp : IsProductPreservingAlgebra k p) :
    IsProductPreservingModule k (opIndexMap (algebraPart k) ≫ p) :=
  ⟨takesToPoint_comp (algebraPart k) p rfl hp.1, fun P Q =>
    takesToProduct_comp (algebraPart k) p rfl (Category.comp_id _) (Category.comp_id _)
      (hp.2 P.algebra Q.algebra)⟩

/-- The zero section: an algebra with the zero module. -/
def zeroSection : animatedAlgebras k ⟶ animatedModules k :=
  SSet.Subcomplex.lift
    (animatedAlgebras.ι k ≫ (pre (opIndexMap (algebraPart k))).app SSet.infinityCategoryOfSpaces.{u})
    (InfinityCat.range_le_fullSubcomplex _ fun X => by
      change IsProductPreservingModule k (SSet.homOfVertex _)
      rw [NatTrans.comp_app_apply, SSet.homOfVertex_pre_app_vertex]
      exact isProductPreservingModule_algebraPart k
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 X.2))

theorem zeroSection_ι : zeroSection k ≫ animatedModules.ι k =
    animatedAlgebras.ι k ≫
      (pre (opIndexMap (algebraPart k))).app SSet.infinityCategoryOfSpaces.{u} :=
  SSet.Subcomplex.lift_ι _ _

theorem toAlgebra_ι : animatedModules.toAlgebra k ≫ animatedAlgebras.ι k =
    animatedModules.ι k ≫
      (pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app SSet.infinityCategoryOfSpaces.{u} :=
  SSet.Subcomplex.lift_ι _ _

/-- The algebra of the zero section. -/
theorem zeroSection_toAlgebra :
    zeroSection k ≫ animatedModules.toAlgebra k = 𝟙 _ := by
  rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
  refine (Category.assoc _ _ _).trans ((congrArg (zeroSection k ≫ ·) (toAlgebra_ι k)).trans ?_)
  rw [reassoc_of% zeroSection_ι, ← NatTrans.comp_app, ← pre_map, zeroModule_comp_algebraPart,
    pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  rfl

end DerivedGeometry.Cotangent
