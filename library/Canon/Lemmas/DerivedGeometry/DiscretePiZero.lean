import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartEquivalence

/-!
# The components of discrete animated algebras

The algebra `π₀` of the discrete animated algebra of an algebra is that algebra, naturally.

## Main definitions and results

* `DerivedGeometry.discretePiZero`, with `DerivedGeometry.discretePiZeroIso`.
* `DerivedGeometry.ofAlgebraFunctor_piZero_eq`, `DerivedGeometry.piZeroOfAlgebraIso`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An algebra as a vertex of the nerve of algebras. -/
abbrev algebraNerveVertex (R : CommAlgCat.{u} k) :
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ :=
  ComposableArrows.mk₀ R

/-- The algebra `π₀` of an animated algebra, as an object. -/
@[reducible] def piZeroObj (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.piZero k).app _ A : ComposableArrows (CommAlgCat.{u} k) 0).obj 0

variable (k) in
/-- The functor that the components of discrete animated algebras give on algebras. -/
def discretePiZero : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  (AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
      (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙ AlgebraPresheaf.toAlgebra k

variable (k) in
/-- It is isomorphic to the identity. -/
def discretePiZeroIso : discretePiZero k ≅ 𝟭 _ :=
  Functor.isoWhiskerRight
      (NatIso.ofComponents
        (fun A => (AlgebraPresheaf.IsProductPreserving k).isoMk
          ((animatedAlgebras.componentsPointsIso k).app A))
        fun g => ObjectProperty.hom_ext _
          ((animatedAlgebras.componentsPointsIso k).hom.naturality g) :
        (AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
            (animatedAlgebras.isProductPreserving_componentsPoints k) ≅
          AlgebraPresheaf.toPresheaves k) _ ≪≫
    AlgebraPresheaf.toAlgebraPointsIso k

variable (k) in
/-- `π₀` of discrete animated algebras is the nerve of that functor. -/
theorem ofAlgebraFunctor_piZero_eq :
    animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k =
      nerveMap (discretePiZero k) := by
  have h : animatedAlgebras.ofAlgebraFunctor k ≫ (componentsModel k).hom =
      nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k)) :=
    (lift_comp_lift_fullToNerve (componentsValues_mem k) (animatedAlgebras.ofAlgebraFunctor k)
      (animatedAlgebras.range_ofAlgebraFunctor_le k) _).symm.trans
        (animatedAlgebras.ofAlgebraToDiscrete_discreteToPresheaves k)
  exact (congrArg (animatedAlgebras.ofAlgebraFunctor k ≫ ·) (piZero_eq k)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k)) h).trans rfl))

/-- `π₀` of the discrete animated algebra of an algebra is the algebra. -/
def piZeroOfAlgebraIso (R : CommAlgCat.{u} k) :
    piZeroObj ((animatedAlgebras.ofAlgebraFunctor k).app _ (algebraNerveVertex R)) ≅ R :=
  eqToIso (congrArg
      (fun m => (m.app _ (algebraNerveVertex R) : ComposableArrows (CommAlgCat.{u} k) 0).obj 0)
      (ofAlgebraFunctor_piZero_eq k)) ≪≫ (discretePiZeroIso k).app R

/-- An edge between animated algebras gives a map of their algebras of components. -/
theorem nonempty_hom_piZero {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    Nonempty (piZeroObj A ⟶ piZeroObj B) := by
  let c : ComposableArrows (CommAlgCat.{u} k) 1 := (e.map (animatedAlgebras.piZero k)).edge
  have h₀ : piZeroObj A = c.obj 0 :=
    congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0)
      (e.map (animatedAlgebras.piZero k)).src_eq.symm
  have h₁ : c.obj 1 = piZeroObj B :=
    congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0)
      (e.map (animatedAlgebras.piZero k)).tgt_eq
  exact ⟨eqToHom h₀ ≫ c.map' 0 1 ≫ eqToHom h₁⟩

end DerivedGeometry

end
