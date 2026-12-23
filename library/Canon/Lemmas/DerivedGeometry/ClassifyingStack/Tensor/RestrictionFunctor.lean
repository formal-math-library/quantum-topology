import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.InvertsQuasiIso
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Restriction

/-!
# Restriction of representations is symmetric monoidal and keeps quasi-isomorphisms

Along a map of bialgebras the nerve of the change of the bialgebra is a symmetric monoidal functor
of tuples of complexes of comodules that carries quasi-isomorphisms to quasi-isomorphisms.

## Main results

* `DerivedGeometry.ComoduleTuple.isSymMonFunctor_restrict`;
* `DerivedGeometry.ComoduleTuple.isQuasiIso_restrict_map`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H'] (h : H →ₐc[k] H')

/-- Change of the bialgebra keeps the quasi-isomorphisms of tuples. -/
theorem isQuasiIso_restrict_map {X Y : ComoduleTuple k H} (f : X ⟶ Y)
    (hf : comoduleTupleQuasiIsos k H f) : comoduleTupleQuasiIsos k H' ((restrict h).map f) :=
  hf

/-- Change of the bialgebra keeps strongly cocartesian maps. -/
theorem isStronglyCocartesian_restrict_map {X Y : ComoduleTuple k H} (φ : X ⟶ Y)
    [(toFinPtd k H).IsStronglyCocartesian ((toFinPtd k H).map φ) φ] :
    (toFinPtd k H').IsStronglyCocartesian ((toFinPtd k H).map φ) ((restrict h).map φ) := by
  let f := (toFinPtd k H).map φ
  let P := toFinPtd k H
  have hl := isStronglyCocartesian_liftHom (X := X) f
  let v := Functor.IsStronglyCocartesian.map P f (liftHom X f) (g := 𝟙 _) (Category.comp_id f).symm φ
  have hv : liftHom X f ≫ v = φ :=
    Functor.IsStronglyCocartesian.fac P f (liftHom X f) (Category.comp_id f).symm φ
  have hvl : P.IsHomLift (𝟙 (P.obj Y)) v :=
    Functor.IsStronglyCocartesian.map_isHomLift P f (liftHom X f) (Category.comp_id f).symm φ
  have : P.IsStronglyCocartesian (f ≫ 𝟙 _) (liftHom X f ≫ v) := by
    rw [Category.comp_id, hv]
    infer_instance
  have : P.IsStronglyCocartesian (𝟙 (P.obj Y)) v :=
    Functor.IsStronglyCocartesian.of_comp (p := P) (f := f) (φ := liftHom X f)
  have : IsIso v := Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (P.obj Y)) v
  have hlr := isStronglyCocartesian_restrict_liftHom h (X := X) f
  have : (toFinPtd k H').IsHomLift (𝟙 (P.obj Y)) ((restrict h).map v) := by
    refine IsHomLift.of_fac' (toFinPtd k H') _ _ ?_ ?_ ?_
    · exact @IsHomLift.domain_eq _ _ _ _ P _ _ (liftObj X f) Y (𝟙 (P.obj Y)) v hvl
    · exact IsHomLift.codomain_eq P (𝟙 (P.obj Y)) v
    · exact IsHomLift.fac' P (𝟙 (P.obj Y)) v
  have : (toFinPtd k H').IsStronglyCocartesian (𝟙 (P.obj Y)) ((restrict h).map v) :=
    Functor.IsStronglyCocartesian.of_isIso _ _ _
  have key : (toFinPtd k H').IsStronglyCocartesian (f ≫ 𝟙 _)
      ((restrict h).map (liftHom X f) ≫ (restrict h).map v) :=
    inferInstance
  rw [Category.comp_id, ← (restrict h).map_comp, hv] at key
  exact key

/-- A functor over the pointed finite sets gives a map of nerves over their nerve. -/
private theorem nerveMap_comp_eq {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {R : C ⥤ D} {p : C ⥤ FinPtd.{u + 1}} {q : D ⥤ FinPtd.{u + 1}} (hR : R ⋙ q = p)
    {α : nerve C ⟶ NFin.{u + 1}} {β : nerve D ⟶ NFin.{u + 1}}
    (hα : ∀ n, α.app n = ↾fun F => F ⋙ p) (hβ : ∀ n, β.app n = ↾fun F => F ⋙ q) :
    nerveMap R ≫ β = α := by
  subst hR
  ext n F
  rw [hα, NatTrans.comp_app, hβ]
  rfl

/-- **Change of the bialgebra is a symmetric monoidal functor of tuples of complexes.** -/
theorem isSymMonFunctor_restrict :
    IsSymMonFunctor (proj k H) (proj k H') (nerveMap (restrict h)) := by
  refine ⟨nerveMap_comp_eq (p := toFinPtd k H) (q := toFinPtd k H') rfl (fun _ => rfl)
    (fun _ => rfl), fun e he => ?_⟩
  obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective (C := ComoduleTuple k H) e
  have : (toFinPtd k H).IsStronglyCocartesian ((toFinPtd k H).map φ) φ :=
    RelativeLocalization.isStronglyCocartesian_of_isCoCartesianEdge (P := toFinPtd k H) φ he
  rw [nerveMap_app_mk₁]
  exact isCoCartesianEdge_proj_mk₁ (X := (restrict h).obj X) ((toFinPtd k H).map φ)
    ((restrict h).map φ) (h := isStronglyCocartesian_restrict_map h φ)

end DerivedGeometry.ComoduleTuple
