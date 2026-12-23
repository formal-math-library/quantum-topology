import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Lemmas.HigherCat.FibreComponentsTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda

/-!
# Maps into fibrant diagrams with a prescribed value

A map out of any diagram of simplicial sets into an injectively fibrant one can be moved along a
homotopy to a map with a prescribed value at a point over an index with at most one map to every
other index, as long as the prescribed value lies in the component of the old one: the point is a
subdiagram, so restriction to it is a Kan fibration of mapping spaces, along which the path from
the old value to the prescribed one lifts.

## Main results

* `HigherBord.exists_hom_value_eq`
* `HigherBord.exists_map_with_unit`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open Canon (mapSpace)
open HigherCat.NUpleSimplicialSpace (objMap)
open scoped SSet.modelCategoryQuillen

namespace HigherBord

/-- A map into an injectively fibrant diagram can be moved along a homotopy so that a point over
an index with at most one map to every index has a prescribed value in the component of the old
one. -/
theorem exists_hom_value_eq {J : Type} [SmallCategory J] {B T : J ⥤ SSet.{u}}
    (hT : Canon.IsInjectivelyFibrant T) (j : J) (hj : ∀ k, Subsingleton (j ⟶ k)) (Z : B ⟶ T)
    (b : (B.obj j) _⦋0⦌) (d : (T.obj j) _⦋0⦌)
    (h : SSet.π₀.mk ((Z.app j).app _ b) = SSet.π₀.mk d) :
    ∃ Z' : B ⟶ T, (Z'.app j).app _ b = d ∧
      SSet.π₀.mk (mapSpace.ofHom Z') = SSet.π₀.mk (mapSpace.ofHom Z) := by
  obtain ⟨β, hβ⟩ := mapSpace.ofHom_surjective ((mapSpace.evalUliftCorep j B).inv.app _ b)
  have hb : (mapSpace.evalUliftCorep j B).hom.app _ (mapSpace.ofHom β) = b := by
    rw [hβ]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (mapSpace.evalUliftCorep j B).inv_hom_id (op ⦋0⦌)) b
  have : Mono β := by
    have : ∀ k, Mono (β.app k) := fun k => by
      have : ∀ l, Mono ((β.app k).app l) := fun l =>
        (mono_iff_injective _).2 fun x y _ => ULift.ext _ _ ((hj k).elim x.down y.down)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have := mapSpace.fibration_precomp β hT
  let p : mapSpace B T ⟶ T.obj j := mapSpace.precomp β T ≫ (mapSpace.evalUliftCorep j T).hom
  have hp : ∀ Y : B ⟶ T, p.app _ (mapSpace.ofHom Y) = (Y.app j).app _ b := fun Y =>
    (congrArg ((mapSpace.evalUliftCorep j T).hom.app _) (mapSpace.precomp_ofHom β Y)).trans
      (congrArg ((Y.app j).app (op ⦋0⦌)) hb)
  have : SSet.KanComplex (T.obj j) := hT.kanComplex_obj j
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq (T.obj j) h.symm
  obtain ⟨a, ha, hpa⟩ := exists_edge_lift_of_target p e.edge (mapSpace.ofHom Z)
    ((hp Z).trans e.tgt_eq.symm)
  obtain ⟨Z', hZ'⟩ := mapSpace.ofHom_surjective ((mapSpace B T).δ 1 a)
  refine ⟨Z', ?_, SSet.π₀.sound (SSet.Edge.mk a hZ'.symm ha)⟩
  rw [← hp, hZ', SSet.δ_naturality_apply, hpa]
  exact e.src_eq

/-- A map out of a functor on Segal's category into a fibrant one can be moved along a homotopy so
that an object over `⟨0⟩` has a prescribed value in the component of the old one. -/
theorem exists_map_with_unit {n : ℕ} {B T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hT : Canon.IsInjectivelyFibrant (toGammaSpace T)) (Z : B ⟶ T) (b : (B.obj (0 : ℕ)).Obj)
    (d : (T.obj (0 : ℕ)).Obj)
    (h : SSet.π₀.mk (objMap (Z.app (0 : ℕ)) b) = SSet.π₀.mk d) :
    ∃ Z' : B ⟶ T, objMap (Z'.app (0 : ℕ)) b = d ∧
      ∀ m K (x : ((B.obj m).obj K) _⦋0⦌),
        SSet.π₀.mk (((Z'.app m).app K).app _ x) = SSet.π₀.mk (((Z.app m).app K).app _ x) := by
  let j : Canon.SegalGamma × (Canon.MultiSimplex n)ᵒᵖ := (Canon.SegalGamma.mk 0, op fun _ => ⦋0⦌)
  have hj : ∀ k, Subsingleton (j ⟶ k) := fun k => ⟨fun f g => Prod.ext
    (Canon.SegalGamma.Hom.ext (funext fun i => i.elim0))
    (Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _))⟩
  obtain ⟨g, hg, hgZ⟩ := exists_hom_value_eq hT j hj (toGammaSpaceMap Z) b d h
  obtain ⟨Z', rfl⟩ := exists_toGammaSpaceMap_eq g
  exact ⟨Z', hg, fun m K x =>
    (mapSpace.isHomotopic_app_of_π₀_eq hT hgZ (Canon.SegalGamma.mk m, K)).π₀_mk_eq x⟩

end HigherBord
