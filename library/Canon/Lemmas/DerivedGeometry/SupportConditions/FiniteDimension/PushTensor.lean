/-
Cartesian modules tensored with the functions pushed forward from a finite set of points.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Cartesian

/-!
# Projection formula for the push forward of functions

Let `M` be a cartesian module over a groupoid nerve and `T` a finite set. The tensor product of `M`
with the functions pushed forward from `T` has the value `U (S ⊕ T) ⊗[U S] M S` at `S`; at a
nonempty `S` it is the value of `M` at `S ⊕ T`. So, if `T` has a point, its cochains have no
cohomology in positive degree and their zeroth cohomology is the value of `M` at `T`.

This is the second half of step N5 of the route for support conditions on complete intersection
stacks, where this tensor product is the colimit of the functor of the first half.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} (M : NerveModule U) (T : FintypeCat.{0})

/-- The transition map of the tensor product with the functions pushed forward from `T`. -/
noncomputable def pushTensorMap {S S' : FintypeCat.{0}} (f : S ⟶ S') :
    Extend (inlHom S T) ((eval U S).obj M) →+ Extend (inlHom S' T) ((eval U S').obj M) :=
  pushHom f ((appendRight T).map f) (FintypeCat.hom_ext _ _ fun _ ↦ rfl) ((restriction U f).app M)

/-- The transition map on a pure tensor. -/
theorem pushTensorMap_tmul {S S' : FintypeCat.{0}} (f : S ⟶ S')
    (a : U.obj ((appendRight T).obj S)) (m : (eval U S).obj M) :
    pushTensorMap M T f (a ⊗ₜ[U.obj S,(U.map (inlHom S T)).hom] m) =
      (U.map ((appendRight T).map f) a) ⊗ₜ[U.obj S',(U.map (inlHom S' T)).hom]
        (transition M f m) :=
  pushHom_tmul f ((appendRight T).map f) _ _ a m

/-- The tensor product of a module with the functions pushed forward from `T`, as a functor of
finite sets to abelian groups. -/
noncomputable def pushTensor : FintypeCat.{0} ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (Extend (inlHom S T) ((eval U S).obj M))
  map f := AddCommGrpCat.ofHom (pushTensorMap M T f)
  map_id S := AddCommGrpCat.hom_ext (extendScalars_addHom_ext fun a m ↦ by
    refine (pushTensorMap_tmul M T (𝟙 S) a m).trans ?_
    refine congrArg₂ (fun (c : U.obj ((appendRight T).obj S)) (x : (eval U S).obj M) ↦
      c ⊗ₜ[U.obj S,(U.map (inlHom S T)).hom] x) ?_ ?_
    · rw [(appendRight T).map_id, U.map_id]
      rfl
    · exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (M.presheaf.map_id (op (op S)))) m)
  map_comp {S S' S''} f g := AddCommGrpCat.hom_ext (extendScalars_addHom_ext fun a m ↦ by
    refine (pushTensorMap_tmul M T (f ≫ g) a m).trans (Eq.trans ?_
      ((pushTensorMap_tmul M T g (U.map ((appendRight T).map f) a) (transition M f m)).symm.trans
        (congrArg (pushTensorMap M T g) (pushTensorMap_tmul M T f a m).symm)))
    refine congrArg₂ (fun (c : U.obj ((appendRight T).obj S'')) (x : (eval U S'').obj M) ↦
      c ⊗ₜ[U.obj S'',(U.map (inlHom S'' T)).hom] x) ?_ ?_
    · rw [(appendRight T).map_comp, U.map_comp]
      rfl
    · exact DFunLike.congr_fun
        (congrArg AddCommGrpCat.Hom.hom (M.presheaf.map_comp f.op.op g.op.op)) m)

/-- The values of a module at sets with `T` added, as a functor of sets under `T`. -/
noncomputable abbrev valueUnder : Under T ⥤ AddCommGrpCat.{u} :=
  Under.forget T ⋙ (underlying U).obj M

/-- The tensor product maps to the values at the sets with `T` added. -/
noncomputable def pushTensorToValue : pushTensor M T ⟶ appendUnder T ⋙ valueUnder M T where
  app S := AddCommGrpCat.ofHom (liftAddHom ((restriction U (inlHom S T)).app M))
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    liftAddHom_pushHom M f ((appendRight T).map f) (FintypeCat.hom_ext _ _ fun _ ↦ rfl) z)

variable {M}

/-- At a nonempty set the tensor product is the value at the set with `T` added. -/
theorem IsCartesian.bijective_pushTensorToValue (hM : IsCartesian M) {S : FintypeCat.{0}} (s : S) :
    Function.Bijective ((pushTensorToValue M T).app S) :=
  hM.bijective_liftAddHom (inlHom S T) s

/-- The cochains of the tensor product are those of the values at sets with `T` added. -/
noncomputable def IsCartesian.cochainsPushTensorIso (hM : IsCartesian M) :
    FintypeCat.cochains.obj (pushTensor M T) ≅
      FintypeCat.cochains.obj (appendUnder T ⋙ valueUnder M T) :=
  have : IsIso (Functor.whiskerLeft ofSimplex (pushTensorToValue M T)) :=
    have : ∀ n, IsIso ((Functor.whiskerLeft ofSimplex (pushTensorToValue M T)).app n) := fun n ↦
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (hM.bijective_pushTensorToValue T (S := ofSimplex.obj n) (0 : Fin (n.len + 1)))
    NatIso.isIso_of_isIso_app _
  (AlgebraicTopology.alternatingCofaceMapComplex _).mapIso
    (@asIso _ _ _ _ (Functor.whiskerLeft ofSimplex (pushTensorToValue M T)) this)

variable {T}

/-- The tensor product of a cartesian module with the functions pushed forward from a set with a
point has no cohomology in positive degree. -/
theorem IsCartesian.isZero_homology_cochains_pushTensor (hM : IsCartesian M) (t : T) {n : ℕ}
    (hn : 1 ≤ n) : IsZero ((FintypeCat.cochains.obj (pushTensor M T)).homology n) :=
  (isZero_homology_cochains_appendRight t (valueUnder M T) hn).of_iso
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} _ n).mapIso
      (hM.cochainsPushTensorIso T))

/-- The zeroth cohomology of the tensor product of a cartesian module with the functions pushed
forward from a set with a point is the value of the module at this set. -/
noncomputable def IsCartesian.homologyZeroPushTensorIso (hM : IsCartesian M) (t : T) :
    ((underlying U).obj M).obj T ≅ (FintypeCat.cochains.obj (pushTensor M T)).homology 0 :=
  homologyZeroIso t (valueUnder M T) ≪≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} _ 0).mapIso
      (hM.cochainsPushTensorIso T).symm

end DerivedGeometry.SupportConditions.NerveModule
