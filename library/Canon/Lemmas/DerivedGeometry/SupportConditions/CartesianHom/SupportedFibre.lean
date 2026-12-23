import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The fibres of the family of supported modules

The fibre of the family of supported coherent modules at an affine smooth over `Y` is the full
subcategory of the modules over its algebra on the modules coherent with support there.

## Main definitions and results

* `DerivedGeometry.Prestack.supportedFibreMap Y N y`, with `isIso_supportedFibreMap`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k) [Algebra ℚ k] (N : SupportCondition Y)
  (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)

/-- The modules over the algebra of a point that are coherent with support there. -/
abbrev supportedModuleObjects :
    Set ((moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y))) _⦋0⦌) :=
  {v | IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
    ((moduleCategoryIncl _).app _ v)}

/-- A module over the algebra of a point, with the point. -/
noncomputable def modulesAtPoint :
    moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y)) ⟶
      (modulesOverPoints Y : SSet.{u + 1}) :=
  Subcomplex.lift (lift (SSet.const y.1) (moduleCategoryIncl _)) (by
    rintro d _ ⟨x, rfl⟩
    refine ⟨?_, x.2⟩
    refine ((mem_ofSimplex_vertex_iff (algebraVertex _) _).1 x.1.2).trans ?_ |>.symm
    rw [algebraVertex_algebraOf]
    exact NatTrans.naturality_apply (smoothPoints.algebra Y) _ y)

omit [Algebra ℚ k] in
/-- The range of the supported modules at a point lies in the supported family. -/
theorem range_modulesAtPoint_le :
    Subcomplex.range ((InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y)).ι ≫
        modulesAtPoint Y y) ≤
      supportedModules Y N := by
  refine le_inf ?_ (InfinityCat.range_le_fullSubcomplex _ fun x ↦ ?_)
  · rintro d _ ⟨x, rfl⟩
    exact (smoothPoints Y).map _ y.2
  · have key : ∀ (q : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (_ : q = y.1)
        (hq : q ∈ (smoothPoints Y).obj (op ⦋0⦌)) (m : (moduleFamily k) _⦋0⦌),
        IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y) m →
          IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨q, hq⟩))
            (N ⟨q, hq⟩) m := by
      rintro _ rfl hq m h
      exact h
    have hx : (modulesOverPoints.proj Y).app _
        (((InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y)).ι ≫
          modulesAtPoint Y y).app _ x) =
          y.1 :=
      InfinityCat.const_app_vertex y.1 x
    exact ⟨hx.symm ▸ y.2, key _ hx _ _ ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2)⟩

/-- **The supported modules over the algebra of a point, as the fibre there.** -/
noncomputable def supportedFibreMap :
    (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) ⟶
      (fibre (supportedModulesProj Y N) y : SSet.{u + 1}) :=
  Subcomplex.lift (Subcomplex.lift _ (range_modulesAtPoint_le Y N y)) (range_le_fibre _ _ _ (by
    rw [← cancel_mono (smoothPoints Y).ι]
    rfl))

/-- **The fibre of the supported family is the full subcategory of supported modules.** -/
theorem isIso_supportedFibreMap : IsIso (supportedFibreMap Y N y) := by
  suffices hT : ∀ d, Function.Bijective ((supportedFibreMap Y N y).app d) by
    have : ∀ d, IsIso ((supportedFibreMap Y N y).app d) := fun d ↦
      (isIso_iff_bijective _).2 (hT d)
    exact NatIso.isIso_of_isIso_app _
  refine fun d ↦ ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.ext
    (congrArg (fun z : (fibre (supportedModulesProj Y N) y : SSet.{u + 1}).obj d ↦ z.1.1.1.2)
      h))), fun z ↦ ?_⟩
  obtain ⟨⟨⟨⟨p, m⟩, hpm⟩, hz⟩, hzy⟩ := z
  have hp : p = (dgPoints Y : SSet.{u + 1}).map (d.unop.const ⦋0⦌ 0).op y.1 :=
    congrArg Subtype.val ((mem_ofSimplex_vertex_iff y _).1 hzy)
  subst hp
  have hm : m ∈ (Mod (algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y)))).obj d := by
    refine (mem_ofSimplex_vertex_iff (algebraVertex _) _).2 (hpm.1.symm.trans ?_)
    rw [algebraVertex_algebraOf]
    exact NatTrans.naturality_apply (smoothPoints.algebra Y) _ y
  refine ⟨⟨⟨⟨m, hm⟩, hpm.2⟩, fun i ↦ ?_⟩, rfl⟩
  obtain ⟨hy, h⟩ := hz.2 i
  have key : ∀ (q : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (_ : q = y.1)
      (hq : q ∈ (smoothPoints Y).obj (op ⦋0⦌)) (m : (moduleFamily k) _⦋0⦌),
      IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨q, hq⟩)) (N ⟨q, hq⟩) m →
        IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y) m := by
    rintro _ rfl hq m h
    exact h
  have e : ((dgPoints Y : SSet.{u + 1}).map i.op
      ((dgPoints Y : SSet.{u + 1}).map (d.unop.const ⦋0⦌ 0).op y.1)) = y.1 := by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact (congrArg (fun a ↦ (dgPoints Y : SSet.{u + 1}).map a y.1)
      (congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ (𝟙 ⦋0⦌)
        (OrderHom.ext _ _ (funext fun j ↦ Subsingleton.elim (α := Fin 1) _ _))))).trans
      ((dgPoints Y : SSet.{u + 1}).map_id_apply _ y.1)
  exact key _ e hy _ h

end DerivedGeometry.Prestack
