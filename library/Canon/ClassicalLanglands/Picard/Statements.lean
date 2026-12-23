import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.ClassicalLanglands.CoherentCohomology
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.IndScheme
import Canon.ClassicalLanglands.Picard.Degree
import Canon.ClassicalLanglands.Picard.IdealModule
import Canon.ClassicalLanglands.Picard.Stack
import Mathlib.Topology.KrullDimension

/-!
# The Picard stack and the Jacobian of a curve
-/

universe w₁ w₂ u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace AlgebraicGeometry

/-- Let `X` be a smooth projective connected curve over an algebraically closed field `k` of
characteristic zero, `x` a rational point and `g = dim H¹(X, 𝒪_X)`. Each functor `Pic^d` is
represented by a smooth, projective, connected scheme `P d`, with universal bundle `U d`; the
scheme `P 0`, with the tensor product as addition, is an abelian variety of dimension `g`; the
stack of line bundles on `X` is equivalent to the product of `∐ P d` and `B𝔾_m`; and for the one
morphism `f : X ⟶ P 0` sending a rational point `y` to `𝒪(y - x)`, inverse image along `f` gives
an isomorphism from the dual abelian variety of `P 0` to `P 0`.
Catalogue: qt-thm-w-gl-picard-stack-and-jacobian
First proved or stated (we believe): Weil (1948), Variétés abéliennes et courbes algébriques (Jacobian); Grothendieck (1962), Fondements de la géométrie algébrique (Picard functor).
Original citation: Milne (2008), Abelian Varieties, p.92.
See more: Stacks Project, Proposition 44.6.6 and Lemma 44.6.7; Kleiman, The Picard scheme,
arXiv:math/0504020, Definition 4.1; Edixhoven, van der Geer and Moonen, Abelian Varieties -/
theorem picardStack_jacobian {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    [HasDerivedCategory.{w₁} X.left.Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))] :
    ∃ (P : ℤ → Over (Spec (CommRingCat.of k))) (U : ∀ d, RigidifiedLineBundle x (P d)),
      (∀ d, (∃ r : (picardDegreeFunctor x d).RepresentableBy (P d),
          (r.homEquiv (𝟙 (P d))).1 = Quotient.mk'' (U d)) ∧
        Smooth (P d).hom ∧ IsProjectiveOver (toUnit (P d)) ∧ ConnectedSpace (P d).left) ∧
      (picardStack X).IsEquivalentTo
        (Pseudofunctor.discreteProd (yoneda.obj (∐ P)) (classifyingStackGm _)) ∧
      ∃ (_ : GrpObj (P 0)) (_ : IsAbelianVariety (P 0)),
        (∀ (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ P 0),
          Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj (U 0).bundle.1 ≅
            Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj (U 0).bundle.1)
              ((Scheme.Modules.pullback (X ◁ b).left).obj (U 0).bundle.1))) ∧
        topologicalKrullDim (P 0).left =
          (Module.finrank (CommRingCat.of k)
            (Scheme.Modules.cohomologyModule X.hom (SheafOfModules.unit X.left.ringCatSheaf) 1) : ℕ) ∧
        ∃ f : X ⟶ P 0,
          (∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
            Nonempty (Scheme.Modules.tensorObj
                ((Scheme.Modules.pullback (X ◁ (y ≫ f)).left).obj (U 0).bundle.1)
                (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
              Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left)) ∧
          (∀ f' : X ⟶ P 0,
            (∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
              Nonempty (Scheme.Modules.tensorObj
                ((Scheme.Modules.pullback (X ◁ (y ≫ f')).left).obj (U 0).bundle.1)
                  (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
                Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left)) → f' = f) ∧
          ∃ (D : Over (Spec (CommRingCat.of k))) (_ : GrpObj D)
            (Q : RigidifiedLineBundle η[P 0] D),
            IsDualAbelianVariety (P 0) D Q ∧ Q.IsTensorLaw ∧ IsAbelianVariety D ∧
              ∃ φ : D ≅ P 0, IsMonHom φ.hom ∧
                ∀ (S : Over (Spec (CommRingCat.of k))) (a : S ⟶ D),
                  Nonempty ((Scheme.Modules.pullback (X ◁ (a ≫ φ.hom)).left).obj (U 0).bundle.1 ≅
                    (Scheme.Modules.pullback (f ▷ S).left).obj
                      ((Scheme.Modules.pullback (P 0 ◁ a).left).obj Q.bundle.1)) := sorry

end AlgebraicGeometry
