/-
The universal map from the points over discrete algebras of a corepresented prestack to the affine
prestack.
-/
import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.Descent
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Points of a corepresented prestack over discrete algebras

If the category of points of a prestack in groupoids has an initial point over `B`, the map of its
points over animated algebras to `Spec B` that sends this point to the identity is universal among
maps to left fibrations: the prestack `Spec B` is the left Kan extension of its points over
ordinary algebras. The reason is that both simplicial sets of points have a vertex whose inclusion
is left anodyne.

## Main results

* `SSet.isLocalAlong_of_comp_leftAnodyne`
* `DerivedGeometry.ClassicalPrestack.exists_isUniversalMapTo_spec`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace SSet

variable {S : SSet.{u}} {P X Y W : Over S}

/-- Restriction to a composite is the composite of the restrictions. -/
theorem overSHomPrecomp_comp (i : P ⟶ X) (j : X ⟶ Y) (W : Over S) :
    overSHomPrecomp (i ≫ j) W = overSHomPrecomp j W ≫ overSHomPrecomp i W := by
  ext n σ
  rfl

/-- A map that carries a left anodyne map to a left anodyne map induces equivalences on maps into
left fibrations. -/
theorem isLocalAlong_of_comp_leftAnodyne (i : P ⟶ X) (j : X ⟶ Y) (hi : leftAnodyne i.left)
    (hij : leftAnodyne (i ≫ j).left) (hW : leftFibrations W.hom) : IsLocalAlong j W := by
  have h := isLocalAlong_of_leftAnodyne (i ≫ j) hij hW
  rw [IsLocalAlong, overSHomPrecomp_comp] at h
  exact InfinityCat.IsEquivalence.of_comp_right (isLocalAlong_of_leftAnodyne i hi hW) h

end SSet

namespace CategoryTheory

open Limits

/-- The vertex of an initial object is left anodyne in the nerve. -/
theorem leftAnodyne_const_of_isInitial {C : Type (u + 1)} [Category.{u} C] {z : C}
    (hz : IsInitial z) :
    SSet.leftAnodyne (SSet.const (ComposableArrows.mk₀ z) : Δ[0] ⟶ nerve C) := by
  let E := AsSmall.{u + 1} C
  let I := AsSmall.{u + 1} (Discrete PUnit.{1})
  let T : I ⥤ E := (Functor.const I).obj ((AsSmall.up : C ⥤ E).obj z)
  let R : E ⥤ I := (Functor.const E).obj (AsSmall.up.obj ⟨PUnit.unit⟩)
  have h : T ⋙ R = 𝟭 I :=
    Functor.ext (fun i => ULift.ext _ _ (Subsingleton.elim _ _))
      fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
  let ε : R ⋙ T ⟶ 𝟭 E :=
    { app := fun e => ⟨hz.to ((AsSmall.down : E ⥤ C).obj e)⟩
      naturality := fun _ _ _ => ULift.ext _ _ (hz.hom_ext _ _) }
  have hT : SSet.leftAnodyne (nerveMap T) :=
    InfinityCat.leftAnodyne_nerveMap_of_coreflection h ε fun _ => ULift.ext _ _ (hz.hom_ext _ _)
  have hsub : ∀ n, Subsingleton ((nerve I).obj n) := fun n =>
    ⟨fun a b => Functor.ext (fun i => ULift.ext _ _ (Subsingleton.elim _ _))
      fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  have : IsIso (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj ⟨PUnit.unit⟩)) :
      Δ[0] ⟶ nerve I) := by
    have : ∀ n, IsIso ((SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj ⟨PUnit.unit⟩)) :
        Δ[0] ⟶ nerve I).app n) := fun n => (isIso_iff_bijective _).2
      ⟨fun a b _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _),
        fun y => ⟨stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
          (hsub n).elim _ _⟩⟩
    exact NatIso.isIso_of_isIso_app _
  let d : nerve E ≅ nerve C := NatIso.ofComponents
    (fun n => Equiv.toIso
      { toFun := fun x : ComposableArrows E n.unop.len => x ⋙ AsSmall.down
        invFun := fun x : ComposableArrows C n.unop.len => x ⋙ AsSmall.up
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) fun _ => rfl
  have e : (SSet.const (ComposableArrows.mk₀ z) : Δ[0] ⟶ nerve C) =
      (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj ⟨PUnit.unit⟩)) : Δ[0] ⟶ nerve I) ≫
        nerveMap T ≫ d.hom := by
    ext n a
    rfl
  rw [e]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.leftAnodyne _ _).2
    ((MorphismProperty.cancel_right_of_respectsIso SSet.leftAnodyne _ _).2 hT)

end CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- **Affine prestacks are extended from ordinary algebras.** If the points of a prestack in
groupoids have an initial one, a map from them to the affine prestack of its algebra is universal
among maps to left fibrations. -/
theorem exists_isUniversalMapTo_spec {a : X.obj} (ha : Limits.IsInitial a)
    (P : ObjectProperty (Over (animatedAlgebras k)))
    (hP : P (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (X.p.obj a)))).obj) :
    ∃ η : X.animatedPoints ⟶ (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (X.p.obj a)))).obj,
      η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a) = Prestack.Spec.identityPoint _ ∧
        SSet.IsUniversalMapTo P η := by
  set A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (X.p.obj a))
  have := animatedAlgebras.quasicategory k
  let v : Δ[0] ⟶ X.animatedPoints.left := SSet.const (ComposableArrows.mk₀ a)
  let w : Δ[0] ⟶ (Prestack.Spec A).points := SSet.const (Prestack.Spec.identityPoint A)
  have hv : SSet.leftAnodyne v := leftAnodyne_const_of_isInitial ha
  have hvA : v ≫ X.animatedPoints.hom = SSet.const A := by
    change SSet.const (ComposableArrows.mk₀ a) ≫ X.animatedPoints.hom = _
    refine (SSet.const_comp _ _).trans ?_
    congr 1
    change (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) _ = _
    congr 1
    exact ComposableArrows.ext₀ rfl
  have hwA : w ≫ (Prestack.Spec A).proj = SSet.const A := by
    change SSet.const (Prestack.Spec.identityPoint A) ≫ _ = _
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (Prestack.Spec.proj_identityPoint A))
  have := hv _ (Prestack.Spec A).property
  have sq : CommSq w v (Prestack.Spec A).proj X.animatedPoints.hom := ⟨hwA.trans hvA.symm⟩
  let η : X.animatedPoints ⟶ (Prestack.Spec A).obj := Over.homMk sq.lift sq.fac_right
  let i : Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k) ⟶ X.animatedPoints := Over.homMk v hvA
  have hw : SSet.leftAnodyne (i ≫ η).left := by
    change SSet.leftAnodyne (v ≫ sq.lift)
    rw [sq.fac_left]
    have h := (InfinityCat.HomInitial.isStronglyInitial_identity A).leftAnodyne
    rw [SSet.yonedaEquiv_symm_zero] at h
    exact h
  refine ⟨η, ?_, (Prestack.Spec A).property, hP, fun W hW _ =>
    SSet.isLocalAlong_of_comp_leftAnodyne i η hv hw hW⟩
  have h := congrArg (fun g : Δ[0] ⟶ (Prestack.Spec A).points =>
    g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) sq.fac_left
  exact h

end DerivedGeometry.ClassicalPrestack

end
