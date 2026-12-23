/-
Right exact displayed functors that are equivalences over the points.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EquivRex
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexExtension
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexTransformations

/-!
# Right exact displayed functors that are equivalences over the points

A right exact displayed functor is an equivalence if its functors over the points of `⟨m⟩` are.

## Main results

* `FurtherProofs.CatC.Displayed.IsRexFamily.nonempty_iso`: right exact displayed functors are
  isomorphic if they are over the points.
* `FurtherProofs.CatC.Displayed.isEquiv_of_iso`: functors with an inverse up to isomorphism.
* `FurtherProofs.CatC.Displayed.IsRexFamily.isEquiv`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

section General

variable {m : SegalGamma} {P : Type} [Preorder P] {V V' : Displayed m P}

/-- The components of an isomorphism of right exact displayed functors. -/
private def isoApp {F G : RexHom V V'} (e : F ≅ G) {i : P} {k : SegalGamma} {r : m ⟶ k}
    (x : V.Fib i r) : (Map.fib F.map i r).obj x ≅ (Map.fib G.map i r).obj x :=
  ((RexHom.fib i r).mapIso e).app x

/-- Composition with a component is bijective. -/
private theorem isoApp_comp_bijective {F G : RexHom V V'} (e : F ≅ G) {i j : P} (h : i ≤ j)
    {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l) (x : V.Ob i r) (z : V'.Ob j (r ≫ g)) :
    Function.Bijective fun a : V'.Hom h g (G.map.obj x) z =>
      (V'.comp (isoApp e x).hom a : V'.Hom h g (F.map.obj x) z) :=
  isPush_of_inverse (isoApp e x).hom_inv_id (isoApp e x).inv_hom_id h g z

/-- A functor with a left inverse up to isomorphism is injective on morphisms. -/
private theorem map_injective_of_iso {F : RexHom V V'} {G : RexHom V' V}
    (s : (RexHom.trans.obj F).obj G ≅ RexHom.refl V) {i j : P} {h : i ≤ j} {k l : SegalGamma}
    {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob i r} {y : V.Ob j (r ≫ g)} {a b : V.Hom h g x y}
    (hab : F.map.map a = F.map.map b) : a = b := by
  refine (isoApp_comp_bijective s h g x y).1 ((s.hom.naturality a).trans (Eq.trans ?_
    (s.hom.naturality b).symm))
  exact congrArg (fun c => (V.comp (G.map.map c) (s.hom.app (r := r ≫ g) y) : V.Hom h g _ y)) hab

/-- A functor with an inverse up to isomorphism is an equivalence. -/
theorem isEquiv_of_iso {F : RexHom V V'} {G : RexHom V' V}
    (s : (RexHom.trans.obj F).obj G ≅ RexHom.refl V)
    (t : (RexHom.trans.obj G).obj F ≅ RexHom.refl V') : IsEquiv F.map where
  bijective {i j h k l r g x y} := by
    refine ⟨fun a b hab => map_injective_of_iso s hab, fun b => ?_⟩
    obtain ⟨a, ha⟩ := (isoApp_comp_bijective s h g x y).2 (V.comp (G.map.map b)
      (s.hom.app (r := r ≫ g) y) : V.Hom h g (G.map.obj (F.map.obj x)) y)
    refine ⟨a, map_injective_of_iso t ((bijective_comp_iso (isoApp s (r := r ≫ g) y)).1 ?_)⟩
    exact (s.hom.naturality a).symm.trans ha
  exists_iso y := ⟨G.map.obj y, ⟨isoApp t y⟩⟩
  map_scal x z := F.isRexMap.map_scal x z

end General

variable {m : ℕ} {V V' : Displayed m (Fin 1)}

/-- Transformations of right exact displayed functors are equal if they are over the points. -/
theorem IsRexFamily.hom_ext (hV : V.IsRexFamily) (hV' : V'.IsRexFamily) {F G : RexHom V V'}
    {s t : F ⟶ G} (h : ∀ (j : Fin m) (x : V.Fib 0 (SegalGamma.segalMorphism m j)),
      s.app x = t.app x) : s = t :=
  (hV.existsUnique_trans hV' F.isRexMap G.isRexMap
    fun j => (RexHom.fib 0 (SegalGamma.segalMorphism m j)).map t).unique h fun _ _ => rfl

/-- Right exact displayed functors are isomorphic if they are over the points. -/
theorem IsRexFamily.nonempty_iso (hV : V.IsRexFamily) (hV' : V'.IsRexFamily) {F G : RexHom V V'}
    (e : ∀ j : Fin m, Map.fib F.map 0 (SegalGamma.segalMorphism m j) ≅
      Map.fib G.map 0 (SegalGamma.segalMorphism m j)) : Nonempty (F ≅ G) := by
  obtain ⟨s, hs, -⟩ := hV.existsUnique_trans hV' F.isRexMap G.isRexMap fun j => (e j).hom
  obtain ⟨t, ht, -⟩ := hV.existsUnique_trans hV' G.isRexMap F.isRexMap fun j => (e j).inv
  refine ⟨⟨s, t, hV.hom_ext hV' fun j x => ?_, hV.hom_ext hV' fun j x => ?_⟩⟩
  · refine Eq.trans ?_ ((e j).hom_inv_id_app x)
    exact congrArg₂ (fun a b => V'.comp a b) (hs j x) (ht j x)
  · refine Eq.trans ?_ ((e j).inv_hom_id_app x)
    exact congrArg₂ (fun a b => V'.comp a b) (ht j x) (hs j x)

/-- A right exact displayed functor is an equivalence if its functors over the points are. -/
theorem IsRexFamily.isEquiv (hV : V.IsRexFamily) (hV' : V'.IsRexFamily) {F : V ⟶ V'}
    (hF : IsRexMap F)
    (h : ∀ j : Fin m, (Map.fib F 0 (SegalGamma.segalMorphism m j)).IsEquivalence) :
    IsEquiv F := by
  obtain ⟨G, hG, e⟩ := hV'.exists_map hV
    (fun j => (Map.fib F 0 (SegalGamma.segalMorphism m j)).inv) (fun j => inferInstance)
    fun j x z => by
      set e := (Map.fib F 0 (SegalGamma.segalMorphism m j)).asEquivalence
      refine (Map.fib F 0 (SegalGamma.segalMorphism m j)).map_injective
        ((e.fun_inv_map x x (V'.scal x z)).trans (Eq.trans ?_ (hF.map_scal _ z).symm))
      exact (Category.assoc _ _ _).symm.trans
        ((Iso.comp_inv_eq (e.counitIso.app x)).2 (hV'.scal_comp (e.counit.app x) z).symm)
  replace e := fun j => (e j).some
  obtain ⟨s⟩ := hV.nonempty_iso hV (F := (RexHom.trans.obj ⟨F, hF⟩).obj ⟨G, hG⟩)
    (G := RexHom.refl V) fun j => Functor.isoWhiskerLeft
      (Map.fib F 0 (SegalGamma.segalMorphism m j)) (e j) ≪≫
      (Map.fib F 0 (SegalGamma.segalMorphism m j)).asEquivalence.unitIso.symm
  obtain ⟨t⟩ := hV'.nonempty_iso hV' (F := (RexHom.trans.obj ⟨G, hG⟩).obj ⟨F, hF⟩)
    (G := RexHom.refl V') fun j => Functor.isoWhiskerRight (e j)
      (Map.fib F 0 (SegalGamma.segalMorphism m j)) ≪≫
      (Map.fib F 0 (SegalGamma.segalMorphism m j)).asEquivalence.counitIso
  exact isEquiv_of_iso s t

end FurtherProofs.CatC.Displayed
