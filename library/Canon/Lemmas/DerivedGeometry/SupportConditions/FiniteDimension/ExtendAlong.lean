/-
Modules over a nerve extended along a map of nerves.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Cartesian
import Canon.Lemmas.ModuleCat.ExtendScalarsStages
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings

/-!
# Extension along a map of nerves

A map of functors of rings `p : U ⟶ V` sends a module over `U` to its valuewise extension of
scalars, a module over `V`. It preserves cartesian modules. Restriction of scalars goes back and
does not change the underlying functor.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U V : FintypeCat.{0} ⥤ CommRingCat.{u}} (p : U ⟶ V) (M : NerveModule U)

/-- The value of an extension along a map of nerves. -/
noncomputable abbrev extendAlongObj (T : FintypeCat.{0}) : ModuleCat.{u} (V.obj T) :=
  (extendScalars (p.app T).hom).obj ((eval U T).obj M)

/-- The transition map of an extension along a map of nerves. -/
noncomputable def extendAlongMap {T T' : FintypeCat.{0}} (f : T ⟶ T') :
    extendAlongObj p M T →+ extendAlongObj p M T' :=
  extendSquareAddHom (p.naturality f).symm ((restriction U f).app M)

/-- The transition map of an extension on a pure tensor. -/
theorem extendAlongMap_tmul {T T' : FintypeCat.{0}} (f : T ⟶ T') (a : V.obj T)
    (m : (eval U T).obj M) :
    extendAlongMap p M f (a ⊗ₜ[U.obj T,(p.app T).hom] m) =
      (V.map f a) ⊗ₜ[U.obj T',(p.app T').hom] transition M f m :=
  extendSquareAddHom_tmul _ _ a m

/-- The values of an extension as a functor. -/
noncomputable def extendAlongFunctor : FintypeCat.{0} ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (extendAlongObj p M T)
  map f := AddCommGrpCat.ofHom (extendAlongMap p M f)
  map_id T := AddCommGrpCat.hom_ext <| extendScalars_addHom_ext fun a m ↦ by
    refine (extendAlongMap_tmul p M (𝟙 T) a m).trans (congrArg₂
      (fun (c : V.obj T) (x : (eval U T).obj M) ↦ c ⊗ₜ[U.obj T,(p.app T).hom] x) ?_ ?_)
    · exact congr($(V.map_id T) a)
    · exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (M.presheaf.map_id (op (op T)))) m
  map_comp {T T' T''} f g := AddCommGrpCat.hom_ext <| extendScalars_addHom_ext fun a m ↦ by
    refine (extendAlongMap_tmul p M (f ≫ g) a m).trans (Eq.trans ?_
      ((extendAlongMap_tmul p M g (V.map f a) (transition M f m)).symm.trans
        (congrArg (extendAlongMap p M g) (extendAlongMap_tmul p M f a m).symm)))
    refine congrArg₂ (fun (c : V.obj T'') (x : (eval U T'').obj M) ↦
      c ⊗ₜ[U.obj T'',(p.app T'').hom] x) ?_ ?_
    · exact congr($(V.map_comp f g) a)
    · exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (M.presheaf.map_comp f.op.op g.op.op)) m

/-- The extension of a module along a map of nerves. -/
noncomputable def extendAlong : NerveModule V :=
  @PresheafOfModules.ofPresheaf FintypeCat.{0}ᵒᵖ _ (ringPresheaf V ⋙ forget₂ CommRingCat RingCat)
    (unopUnop _ ⋙ extendAlongFunctor p M) (fun X ↦ (extendAlongObj p M X.unop.unop).isModule)
    (fun _ _ f r z ↦ extendSquareAddHom_smul _ ((restriction U f.unop.unop).app M) r z)

/-- The unit, as a map semilinear along `p`. -/
noncomputable def extendAlongUnit (T : FintypeCat.{0}) :
    (eval U T).obj M →+ (eval V T).obj (extendAlong p M) :=
  extendUnitAddHom (p.app T) ((eval U T).obj M)

/-- The unit commutes with the transition maps. -/
theorem extendAlongUnit_transition {T T' : FintypeCat.{0}} (f : T ⟶ T')
    (m : (eval U T).obj M) :
    transition (extendAlong p M) f (extendAlongUnit p M T m) =
      extendAlongUnit p M T' (transition M f m) := by
  refine (extendAlongMap_tmul p M f 1 m).trans ?_
  exact congrArg (fun c : V.obj T' ↦ c ⊗ₜ[U.obj T',(p.app T').hom] transition M f m)
    (map_one (V.map f).hom)

/-- The unit is semilinear. -/
theorem extendAlongUnit_smul (T : FintypeCat.{0}) (r : U.obj T) (m : (eval U T).obj M) :
    extendAlongUnit p M T (r • m) =
      (show V.obj T from p.app T r) • extendAlongUnit p M T m :=
  extendUnitAddHom_smul (p.app T) _ r m

variable {M}

/-- Extensions of cartesian modules are cartesian. -/
theorem IsCartesian.extendAlong (hM : IsCartesian M) :
    IsCartesian (NerveModule.extendAlong p M) := fun S s ↦ by
  rw [ConcreteCategory.isIso_iff_bijective]
  let v := vertex s
  let χ : (eval U point).obj M ⟶ (restrictScalars (U.map v ≫ p.app S).hom).obj
      ((eval V S).obj (NerveModule.extendAlong p M)) :=
    ofSemilinearAddHom ((extendAlongUnit p M S).comp (transition M v)) fun r m ↦
      (congrArg (extendAlongUnit p M S)
        (toSemilinearAddHom_smul ((restriction U v).app M) r m)).trans
        (extendAlongUnit_smul p M S (U.map v r) _)
  have hχ : Function.Bijective (liftAddHom χ) :=
    bijective_liftAddHom_trans rfl ((restriction U v).app M)
      ((extendRestrictScalarsAdj (p.app S).hom).unit.app ((eval U S).obj M)) χ (fun _ ↦ rfl)
      (hM.bijective_liftAddHom v PUnit.unit) (bijective_liftAddHom_unit _ _)
  exact bijective_liftAddHom_of_comp (p.naturality v).symm
    ((extendRestrictScalarsAdj (p.app point).hom).unit.app ((eval U point).obj M))
    ((restriction V v).app (NerveModule.extendAlong p M)) χ
    (extendAlongUnit_transition p M v) (bijective_liftAddHom_unit _ _).surjective hχ

/-- Restriction of scalars along a map of nerves. -/
noncomputable abbrev restrictAlong : NerveModule V ⥤ NerveModule U :=
  PresheafOfModules.restrictScalars
    (Functor.whiskerRight (Functor.whiskerLeft (unopUnop _) p) (forget₂ CommRingCat RingCat))

/-- Restriction of scalars does not change cochains. -/
theorem cochains_restrictAlong (Q : NerveModule V) :
    (cochains U).obj ((restrictAlong p).obj Q) = (cochains V).obj Q :=
  rfl

end DerivedGeometry.SupportConditions.NerveModule
