import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.ToDeRham

/-!
# Points of the de Rham prestack of a functor of points

Over an animated algebra `A` the points of the de Rham prestack of a functor of points `F` are
the values of `F` at `(π₀ A)_red`; over the discrete algebra of `R` these are the values at the
reduced quotient of `R`.

## Main results

* `DerivedGeometry.nonempty_fibre_ofFunctor_equiv`
* `DerivedGeometry.nonempty_fibre_deRham_ofFunctor_equiv`
* `DerivedGeometry.nonempty_reducedPiZero_ofAlgebraFunctor_iso`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Over a vertex `b` with a map `g` to algebras, the elements of `F` over the algebra are the
values of `F` at it. -/
theorem nonempty_fibre_ofFunctor_equiv (F : CommAlgCat.{u} k ⥤ Type u) {B : SSet.{u + 1}}
    (g : B ⟶ nerve (CommAlgCat.{u} k)) (b : B _⦋0⦌) :
    Nonempty ({P : (fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection g :
        SSet.{u + 1}) _⦋0⦌ // P.1.2 = b} ≃
      F.obj ((g.app _ b : ComposableArrows (CommAlgCat.{u} k) 0).obj 0)) := by
  have base (P : {P : (fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection g :
      SSet.{u + 1}) _⦋0⦌ // P.1.2 = b}) :
      (P.1.1.1.obj 0).1 = (g.app _ b : ComposableArrows (CommAlgCat.{u} k) 0).obj 0 :=
    (congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) P.1.2).trans
      (congrArg (fun b => (g.app _ b : ComposableArrows (CommAlgCat.{u} k) 0).obj 0) P.2)
  have cast_mk (s : F.Elements) {R : CommAlgCat.{u} k} (h : s.1 = R) :
      (⟨R, cast (congrArg F.obj h) s.2⟩ : F.Elements) = s := by
    subst h; rfl
  refine ⟨{
    toFun P := cast (congrArg F.obj (base P)) (P.1.1.1.obj 0).2
    invFun t := ⟨⟨(ComposableArrows.mk₀
      (⟨_, t⟩ : F.Elements), b), ComposableArrows.ext₀ rfl⟩, rfl⟩
    left_inv P := Subtype.ext (Subtype.ext (Prod.ext
      (ComposableArrows.ext₀ (cast_mk _ (base P))) P.2.symm))
    right_inv t := rfl }⟩

/-- Over `A` the points of the de Rham prestack of `F` are the values of `F` at `(π₀ A)_red`. -/
theorem nonempty_fibre_deRham_ofFunctor_equiv (F : CommAlgCat.{u} k ⥤ Type u)
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ({P : (ClassicalPrestack.ofFunctor F).deRham.points _⦋0⦌ //
        (ClassicalPrestack.ofFunctor F).deRham.proj.app _ P = A} ≃
      F.obj (((animatedAlgebras.reducedPiZero k).app _ A).obj 0)) :=
  nonempty_fibre_ofFunctor_equiv F (animatedAlgebras.reducedPiZero k) A

variable (k) in
/-- The reduced quotient of `π₀` of the discrete animated algebra of `R` is that of `R`. -/
theorem nonempty_reducedPiZero_ofAlgebraFunctor_iso (R : CommAlgCat.{u} k) :
    Nonempty (((animatedAlgebras.reducedPiZero k).app _
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R))).obj 0 ≅
      (CommAlgCat.nilradicalReduction k).obj R) := by
  obtain ⟨Φ, ⟨e⟩, h⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have h' := congrArg (fun g => (g.app (op ⦋0⦌) (ComposableArrows.mk₀ R)).obj 0) h
  exact ⟨(CommAlgCat.nilradicalReduction k).mapIso (eqToIso h' ≪≫ e.app R)⟩

end DerivedGeometry

end
