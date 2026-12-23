/-
Component inclusions on spaces of arrows.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Part
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion

/-!
# Component inclusions on spaces of arrows

An inclusion of components is one on spaces of arrows. If it contains the arrows between its
1-morphisms, it is an isomorphism on the spaces of 2-morphisms. The inclusion of the part of a
functor on a set of classes of 1-morphisms is an example.

## Main results

* `FusionFieldTheory.isComponentInclusion_homSpaceMapOfEq`: spaces of arrows.
* `FusionFieldTheory.isIso_homSpaceMapOfEq_homSpaceMapOfEq`: spaces of 2-morphisms.
* `FusionFieldTheory.isIso_twoHom_part`: the part on a set of classes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory

universe u

/-- A point of a homotopy fibre product over component inclusions with its first projection in
the components is one of the fibre product of the components. -/
theorem mem_range_hoPullback_map {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {iX : X' ⟶ X} {iY : Y' ⟶ Y} {iZ : Z' ⟶ Z}
    (hX : IsComponentInclusion iX) (hY : IsComponentInclusion iY) (hZ : IsComponentInclusion iZ)
    (ef : f' ≫ iZ = iX ≫ f) (eg : g' ≫ iZ = iY ≫ g) (s : (hoPullback f g) _⦋0⦌)
    (h₁ : (hoPullback.fst f g).app (op ⦋0⦌) s ∈ Set.range (iX.app (op ⦋0⦌)))
    (h₂ : (hoPullback.snd f g).app (op ⦋0⦌) s ∈ Set.range (iY.app (op ⦋0⦌))) :
    s ∈ Set.range ((hoPullback.map iX iY iZ ef eg).app (op ⦋0⦌)) := by
  have hs : ∀ {W : SSet.{u}} (k : hoPullback f g ⟶ W),
      SSet.yonedaEquiv.symm s ≫ k = SSet.const (k.app (op ⦋0⦌) s) := fun k => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨ψ, hψ⟩ := hX.exists_lift_hoPullback hY hZ ef eg (SSet.yonedaEquiv.symm s)
    (fun t => by rw [hs, const_app_vertex]; exact h₁)
    (fun t => by rw [hs, const_app_vertex]; exact h₂)
  refine ⟨SSet.yonedaEquiv ψ, ?_⟩
  have h := congrArg SSet.yonedaEquiv hψ
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  exact h

variable {n : ℕ}

section Hom

variable {X' X : NUpleSimplicialSpace.{u} (n + 1)} {f : X' ⟶ X}
  (hf : ∀ K, IsComponentInclusion (f.app K)) {x y : X'.Obj} {x' y' : X.Obj}
  (hx : objMap f x = x') (hy : objMap f y = y')

include hf in
/-- An inclusion of components is one on spaces of arrows. -/
theorem isComponentInclusion_homSpaceMapOfEq (K) :
    IsComponentInclusion ((homSpaceMapOfEq f hx hy).app K) := by
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  exact IsComponentInclusion.hoPullback_map (hf _) (IsComponentInclusion.of_isIso (𝟙 _))
    ((hf _).tensorHom (hf _)) _ _

include hf in
/-- An arrow with its point in the components is an arrow of the components. -/
theorem mem_range_homSpaceMapOfEq (K) (s : ((X.homSpace x' y').obj K) _⦋0⦌)
    (hs : ((hoPullbackFunctor.fst _ _).app K).app (op ⦋0⦌) s ∈
      Set.range ((((curryMap f).app (op ⦋1⦌)).app K).app (op ⦋0⦌))) :
    s ∈ Set.range (((homSpaceMapOfEq f hx hy).app K).app (op ⦋0⦌)) := by
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  exact mem_range_hoPullback_map (hf _) (IsComponentInclusion.of_isIso (𝟙 _))
    ((hf _).tensorHom (hf _)) _ _ s hs ⟨_, rfl⟩

end Hom

section Twice

variable {X' X : NUpleSimplicialSpace.{u} (n + 2)} {f : X' ⟶ X}
  (hf : ∀ K, IsComponentInclusion (f.app K))
  (hcart : ∀ (K : (Fin n → SimplexCategory)ᵒᵖ)
    (z : (((X.curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌)).obj K) _⦋0⦌),
    (∀ r : Fin 2, (((X.curry.obj (op ⦋1⦌)).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app K).app (op ⦋0⦌) z ∈
      Set.range ((((curryMap ((curryMap f).app (op ⦋1⦌))).app (op ⦋0⦌)).app K).app (op ⦋0⦌))) →
    z ∈ Set.range ((((curryMap ((curryMap f).app (op ⦋1⦌))).app (op ⦋1⦌)).app K).app (op ⦋0⦌)))
  {x y : X'.Obj} {x' y' : X.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
  {u v : (X'.homSpace x y).Obj} {u' v' : (X.homSpace x' y').Obj}
  (hu : objMap (homSpaceMapOfEq f hx hy) u = u') (hv : objMap (homSpaceMapOfEq f hx hy) v = v')

include hf hcart in
/-- An inclusion of components which contains the arrows between its 1-morphisms is an
isomorphism on spaces of 2-morphisms. -/
theorem isIso_homSpaceMapOfEq_homSpaceMapOfEq :
    IsIso (homSpaceMapOfEq (homSpaceMapOfEq f hx hy) hu hv) := by
  have hψ := isComponentInclusion_homSpaceMapOfEq hf hx hy
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => ?_
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  refine IsComponentInclusion.isIso_hoPullback_map (hψ _) (IsComponentInclusion.of_isIso (𝟙 _))
    ((hψ _).tensorHom (hψ _)) _ _ (fun z => ⟨z, rfl⟩) fun s hs => ?_
  refine mem_range_homSpaceMapOfEq hf hx hy _ s (hcart K _ fun r => ?_)
  obtain ⟨⟨a, b⟩, hab⟩ := hs
  let K' := fun m : SimplexCategory =>
    (consFunctor n).op.obj ((prodOpEquiv SimplexCategory).inverse.obj (op m, K))
  have key : ∀ c : ((X'.homSpace x y).obj (K' ⦋0⦌)) _⦋0⦌,
      ((homSpaceMapOfEq f hx hy).app (K' ⦋0⦌)).app (op ⦋0⦌) c =
        (((X.homSpace x' y').curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app K).app
          (op ⦋0⦌) s →
      (((X.curry.obj (op ⦋1⦌)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app K).app (op ⦋0⦌)
        (((hoPullbackFunctor.fst _ _).app (K' ⦋1⦌)).app (op ⦋0⦌) s) ∈
      Set.range ((((curryMap ((curryMap f).app (op ⦋1⦌))).app (op ⦋0⦌)).app K).app (op ⦋0⦌)) :=
    fun c hc => by
    have e₁ : (homSpaceMapOfEq f hx hy).app (K' ⦋0⦌) ≫ (hoPullbackFunctor.fst _ _).app (K' ⦋0⦌) =
        (hoPullbackFunctor.fst _ _).app (K' ⦋0⦌) ≫
          ((curryMap f).app (op ⦋1⦌)).app (K' ⦋0⦌) := by
      dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map, hoPullbackFunctor.fst]
      exact hoPullback.map_fst _ _ _ _ _
    refine ⟨((hoPullbackFunctor.fst _ _).app (K' ⦋0⦌)).app (op ⦋0⦌) c, ?_⟩
    refine (congrArg (fun t => t.app (op ⦋0⦌) c) e₁).symm.trans ?_
    refine (congrArg (((hoPullbackFunctor.fst _ _).app (K' ⦋0⦌)).app (op ⦋0⦌)) hc).trans ?_
    let φ : K' ⦋1⦌ ⟶ K' ⦋0⦌ := (consFunctor n).op.map ((prodOpEquiv SimplexCategory).inverse.map
      (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op (𝟙 K)))
    have e₂ := (hoPullbackFunctor.fst
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift (X.objPoint x') (X.objPoint y'))).naturality φ
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
      ((congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) s) e₂).trans
        (NatTrans.comp_app_apply _ _ _ _))
  fin_cases r
  · exact key a (congrArg Prod.fst hab)
  · exact key b (congrArg Prod.snd hab)

end Twice

section Part

open Dualizable
open CobordismLow.DualLink

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)

include hι in
/-- The inclusion of the part is an isomorphism on the spaces of 2-morphisms. -/
theorem isIso_twoHom_part {x y : (D.obj (1 : ℕ)).Obj} {x' y' : (A.obj (1 : ℕ)).Obj}
    (hx : objMap (ι.app (1 : ℕ)) x = x') (hy : objMap (ι.app (1 : ℕ)) y = y')
    {u v : ((D.obj (1 : ℕ)).homSpace x y).Obj} {u' v' : ((A.obj (1 : ℕ)).homSpace x' y').Obj}
    (hu : objMap (homSpaceMapOfEq (ι.app (1 : ℕ)) hx hy) u = u')
    (hv : objMap (homSpaceMapOfEq (ι.app (1 : ℕ)) hx hy) v = v') :
    IsIso (homSpaceMapOfEq (homSpaceMapOfEq (ι.app (1 : ℕ)) hx hy) hu hv) := by
  refine isIso_homSpaceMapOfEq_homSpaceMapOfEq (fun K => (hι _ K).1) (fun K z hz => ?_) hx hy hu hv
  refine ((hι _ _).2 z).2 (hasEdgesIn_of_cover z fun e => ?_)
  let w : ⦋0⦌ ⟶ ⦋1⦌ := e 1
  have hw : ∀ r : Fin 2, _ := fun r => ((hι _ _).2 _).1 (hz r)
  exact ⟨_, _, hw (w.toOrderHom 0), exists_edge_factor _ e fun j => match j with
    | ⟨0, _⟩ => ⟨e 0, Category.comp_id (e 0)⟩
    | ⟨1, _⟩ => ⟨𝟙 _, (Category.id_comp _).trans (SimplexCategory.eq_const_of_zero w).symm⟩
    | ⟨2, _⟩ => ⟨e 2, Category.comp_id (e 2)⟩⟩

end Part

end FusionFieldTheory

end
