/-
The categories of strings of 1-morphisms between objects of a 2-category.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiscreteBase
import Canon.HigherCat.ComponentCategory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StrictPart
import Canon.Lemmas.HigherCat.ConstDiscreteHom
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.VertexFibre
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.DiscreteSegal

/-!
# The categories of strings form a column of strings

The strings of length zero between objects are the objects: their homotopy category is discrete.
Over it the strings of length n + 1 are the pairs of a string of length n and of one of length 1,
so the homotopy categories of strings of all lengths are a simplicial category of strings.

## Main results

* `FurtherProofs.CatC.isDiscrete_stringCats`
* `FurtherProofs.CatC.isStringColumn_stringCats`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  CartesianMonoidalCategory
  BraidedDualizability.BrTensModel.Universe

universe u

noncomputable section

namespace FurtherProofs.CatC

variable {n : ℕ}

/-- The homotopy category of a constant discrete space is discrete. -/
theorem isDiscrete_hoCat_const (S : Type u) :
    IsDiscrete (hoCat (NUpleSimplicialSpace.const (n + 1) (discrete.obj S))) := by
  have key : ∀ {x y : (NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).Obj}
      (f : hoCat.mk x ⟶ hoCat.mk y), ∃ h : x = y, f = eqToHom (congrArg hoCat.mk h) := fun f => by
    refine hoCat.hom_induction
      (P := fun {x y} f => ∃ h : x = y, f = eqToHom (congrArg hoCat.mk h)) ?_ ?_ f
    · exact fun x => ⟨rfl, rfl⟩
    · rintro x y z f a ⟨rfl, rfl⟩
      obtain rfl := eq_of_homSpace_const_discrete a
      refine ⟨rfl, (Category.id_comp _).trans ?_⟩
      refine Eq.trans (hoCat.homMk_congr (congrArg _ ?_)) (hoCat.homMk_idHom x)
      let e := homSpaceConstDiscreteIso n S x x
      have he := congrArg (fun t => t.app (op (zeroIndex n))) e.hom_inv_id
      have h (a) : (e.inv.app _).app (op ⦋0⦌) ((e.hom.app (op (zeroIndex n))).app (op ⦋0⦌) a) = a :=
        congrArg (fun t => t.app (op ⦋0⦌) a) he
      rw [← h a, ← h (NUpleSimplicialSpace.idHom _ x)]
      have hs (t : discreteFibre (lift (𝟙 (discrete.obj S)) (𝟙 (discrete.obj S)))
          (lift (SSet.const x : Δ[0] ⟶ discrete.obj S) (SSet.const x : Δ[0] ⟶ discrete.obj S))) :
          t.1 = x := congrArg Prod.fst t.2
      exact congrArg _ (Subtype.ext ((hs _).trans (hs _).symm))
  refine ⟨fun x y => ⟨fun f g => ?_⟩, fun {x y} f => ?_⟩
  · obtain ⟨h, hf⟩ := key f
    obtain ⟨h', hg⟩ := key g
    exact hf.trans hg.symm
  · obtain ⟨h, -⟩ := key f
    exact congrArg hoCat.mk h

/-- The space of strings of length zero between objects is the constant discrete one. -/
theorem nonempty_iso_strictPart_zero (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Nonempty ((strictPart.obj X).curry.obj (op ⦋0⦌) ≅
      NUpleSimplicialSpace.const n (discrete.obj X.Obj)) := by
  obtain ⟨ψ, h⟩ := exists_comp_eq_of_injective (g := objectsMap X)
    (φ := (curryMap (strictPartι.app X)).app (op ⦋0⦌))
    (fun k l => constSimplex_injective _ l) fun k l y => by
      obtain ⟨x, hx⟩ := exists_eq_constSimplex y
      exact ⟨x, hx.symm⟩
  have h' (k l s) : constSimplex X _ l ((ψ.app k).app l s) = s.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h k) l) s
  have h₁ (k) : IsIso (ψ.app k) := by
    have h₂ (l) : IsIso ((ψ.app k).app l) := by
      refine (isIso_iff_bijective _).2 ⟨fun s t e => ?_, fun x => ?_⟩
      · exact Subtype.ext ((h' k l s).symm.trans ((congrArg _ e).trans (h' k l t)))
      · refine ⟨⟨constSimplex X _ l x, fun v => ⟨x, map_constSimplex X _ l x⟩⟩, ?_⟩
        exact constSimplex_injective _ l (h' k l _)
    exact NatIso.isIso_of_isIso_app _
  have : IsIso ψ := NatIso.isIso_of_isIso_app _
  exact ⟨asIso ψ⟩

/-- The homotopy category of the strings of length zero between objects is discrete. -/
theorem isDiscrete_hoCat_strictPart (X : NUpleSimplicialSpace.{u} (n + 1 + 1)) :
    IsDiscrete (hoCat ((strictPart.obj X).curry.obj (op ⦋0⦌))) := by
  obtain ⟨e⟩ := nonempty_iso_strictPart_zero X
  let e' := (hoCatFunctor n).mapIso e
  have : IsDiscrete ((hoCatFunctor n).obj
    (NUpleSimplicialSpace.const (n + 1) (discrete.obj X.Obj))) := isDiscrete_hoCat_const X.Obj
  have h (x) : e'.inv.toFunctor.obj (e'.hom.toFunctor.obj x) = x :=
    congrArg (fun t => t.toFunctor.obj x) e'.hom_inv_id
  refine ⟨fun x y => ⟨fun f g => ?_⟩, fun {x y} f => ?_⟩
  · exact (Cat.equivOfIso e').functor.map_injective (Subsingleton.elim _ _)
  · have hf := obj_ext_of_isDiscrete (e'.hom.toFunctor.map f)
    exact (h x).symm.trans ((congrArg _ hf).trans (h y))

/-- The category of strings of length zero is discrete. -/
theorem isDiscrete_stringCats (L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) (m : SegalGamma) :
    IsDiscrete ((stringCats L).obj (m, op ⦋0⦌)) :=
  isDiscrete_hoCat_strictPart (L.obj m)

/-- On classes of arrows a map of spaces acts as its map of levels `(m, 0, …, 0)`. -/
theorem exists_mapπ₀_homSpaceMap_eq {A B : NUpleSimplicialSpace.{u} (n + 1)} (φ : A ⟶ B)
    (s t : A.Obj) : ∃ e : SSet.π₀ (mapSpace B.zeroSlice _ _) ≃
      SSet.π₀ ((B.homSpace (objMap φ s) (objMap φ t)).obj (op (zeroIndex n))),
        ∀ c, SSet.mapπ₀ ((homSpaceMap φ s t).app (op (zeroIndex n))) c =
          e (SSet.mapπ₀ (mapSpace.map (zeroSliceHom φ) (A.objZero s) (A.objZero t)) c) := by
  have key {P Q C P' Q' C' : SSet.{u}} {f : P ⟶ C} {g : Q ⟶ C} {f' : P' ⟶ C'} {g₁ g₂ : Q' ⟶ C'}
      (α : P ⟶ P') (β : Q ⟶ Q') (γ : C ⟶ C') (hf : f ≫ γ = α ≫ f') (h₁ : g ≫ γ = β ≫ g₁)
      (h₂ : g ≫ γ = β ≫ g₂) (h : g₁ = g₂) :
      ∃ e : SSet.π₀ (hoPullback f' g₁) ≃ SSet.π₀ (hoPullback f' g₂),
        ∀ c, SSet.mapπ₀ (hoPullback.map α β γ hf h₂) c =
          e (SSet.mapπ₀ (hoPullback.map α β γ hf h₁) c) := by
    subst h
    exact ⟨Equiv.refl _, fun _ => rfl⟩
  dsimp only [homSpaceMap, hoPullbackFunctor.map, mapSpace.map]
  refine key _ _ _ _ _ _ ?_
  rw [zeroSliceHom_objZero, zeroSliceHom_objZero]
  rfl

/-- A homotopy pull-back has a point over two points with the same image. -/
theorem exists_π₀_mk_eq_of_isHomotopyPullback {W X Y Z : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsHomotopyPullback a b f g) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (e : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) :
    ∃ w : W _⦋0⦌, SSet.π₀.mk (a.app (op ⦋0⦌) w) = SSet.π₀.mk x ∧
      SSet.π₀.mk (b.app (op ⦋0⦌) w) = SSet.π₀.mk y := by
  have w₀ : (SSet.const x : Δ[0] ⟶ X) ≫ f = SSet.const y ≫ g := by
    rw [SSet.const_comp, SSet.const_comp, e]
  obtain ⟨c, hc⟩ := h.isWeakEquivalence_lift.bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift w₀)))
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  have key {V : SSet.{u}} (q : hoPullback f g ⟶ V) {p : W ⟶ V} {v : V _⦋0⦌}
      (hp : hoPullback.lift h.w ≫ q = p) (hv : hoPullback.lift w₀ ≫ q = SSet.const v) :
      SSet.π₀.mk (p.app (op ⦋0⦌) w) = SSet.π₀.mk v := by
    subst hp
    refine (congrArg (SSet.mapπ₀ q) hc).trans (congrArg SSet.π₀.mk ?_)
    rw [← SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const]
  exact ⟨w, key _ (hoPullback.lift_fst _) (hoPullback.lift_fst _),
    key _ (hoPullback.lift_snd _) (hoPullback.lift_snd _)⟩

section Column

variable {X : NUpleSimplicialSpace.{u} 2} (h : IsNFoldSegal (strictPart.obj X))

include h

/-- The levels of strings are Segal spaces. -/
theorem isSegalSpace_zeroSlice_strictRow (a : SimplexCategory) :
    IsSegalSpace ((strictPart.obj X).curry.obj (op a)).zeroSlice :=
  (h.curry_obj a).isSegalSpace_curry_comp_evaluation (op (zeroIndex 0))

/-- Classes of arrows of strings are pairs of classes of arrows of their parts. -/
theorem bijective_mapπ₀_strictRow (n : ℕ)
    (s t : ((strictPart.obj X).curry.obj (op ⦋n + 1⦌)).Obj) :
    Function.Bijective fun c =>
      (SSet.mapπ₀ ((homSpaceMap ((strictPart.obj X).curry.map
          (Canon.SimplicialSpace.frontIncl n 1).op) s t).app (op (zeroIndex 0))) c,
        SSet.mapπ₀ ((homSpaceMap ((strictPart.obj X).curry.map
          (Canon.SimplicialSpace.backIncl n 1).op) s t).app (op (zeroIndex 0))) c) := by
  obtain ⟨e⟩ := nonempty_iso_strictPart_zero X
  have hs := isSegalSpace_zeroSlice_strictRow h
  obtain ⟨e₁, h₁⟩ := exists_mapπ₀_homSpaceMap_eq
    ((strictPart.obj X).curry.map (Canon.SimplicialSpace.frontIncl n 1).op) s t
  obtain ⟨e₂, h₂⟩ := exists_mapπ₀_homSpaceMap_eq
    ((strictPart.obj X).curry.map (Canon.SimplicialSpace.backIncl n 1).op) s t
  have hb := Bridge.bijective_mapπ₀_pair (S := X.Obj)
    (a := zeroSliceHom ((strictPart.obj X).curry.map (Canon.SimplicialSpace.frontIncl n 1).op))
    (b := zeroSliceHom ((strictPart.obj X).curry.map (Canon.SimplicialSpace.backIncl n 1).op))
    (f := zeroSliceHom ((strictPart.obj X).curry.map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op))
    (g := zeroSliceHom ((strictPart.obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))
    (zeroSliceHom e.hom) (hs _) (hs _) (hs _) (hs _) (fun b => ?_) (fun b => ?_)
    (objZero _ s) (objZero _ t)
  · simp only [h₁, h₂]
    exact (e₁.prodCongr e₂).bijective.comp hb
  · exact @isWeakEquivalence_of_isIso _ _ _ (NatIso.isIso_app_of_isIso e.hom _)
  · have := (h.isSegalSpace_curry_comp_evaluation
      (op ((consFunctor 0).obj (b.unop, zeroIndex 0)))).2 n 1
    rw [frontIncl_eq, backIncl_eq]
    exact this

/-- The categories of strings between objects form a simplicial category of strings. -/
theorem isStringColumn_strictPart :
    IsStringColumn ((strictPart.obj X).curry ⋙ hoCatFunctor 0) := by
  have hd : IsDiscrete (((strictPart.obj X).curry ⋙ hoCatFunctor 0).obj (op ⦋0⦌)) :=
    isDiscrete_hoCat_strictPart X
  have hs := isSegalSpace_zeroSlice_strictRow h
  refine ⟨fun _ _ => inferInstance, ⟨fun f => inferInstance⟩,
    fun i x y e => ⟨x, ⟨Iso.refl x⟩, obj_ext_of_isDiscrete e.hom⟩,
    fun {n p q} u v h₁ h₂ => ?_, fun {n p q} u v => ?_, fun {n} p q e => ?_⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (hs _) u
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (hs _) v
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
      ((bijective_mapπ₀_strictRow h n x y).1 (Prod.ext ?_ ?_)))
    · exact (SSet.mapπ₀_mk _ _).trans ((hoCat.π₀_mk_eq_of_homMk_eq (hs _)
        ((hoCat.map_map_homMk _ a).symm.trans (h₁.trans (hoCat.map_map_homMk _ b)))).trans
          (SSet.mapπ₀_mk _ _).symm)
    · exact (SSet.mapπ₀_mk _ _).trans ((hoCat.π₀_mk_eq_of_homMk_eq (hs _)
        ((hoCat.map_map_homMk _ a).symm.trans (h₂.trans (hoCat.map_map_homMk _ b)))).trans
          (SSet.mapπ₀_mk _ _).symm)
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (hs _) u
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (hs _) v
    obtain ⟨c, hc⟩ := (bijective_mapπ₀_strictRow h n x y).2 (SSet.π₀.mk a, SSet.π₀.mk b)
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨hoCat.homMk c, (hoCat.map_map_homMk _ c).trans (hoCat.homMk_congr
      (hoCat.class_eq_of_π₀_mk_eq ((SSet.mapπ₀_mk _ _).symm.trans (congrArg Prod.fst hc)))),
        (hoCat.map_map_homMk _ c).trans (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
          ((SSet.mapπ₀_mk _ _).symm.trans (congrArg Prod.snd hc))))⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    have hk := h.isSegalSpace_curry_comp_evaluation (op (zeroIndex 1))
    have := hk.1 0
    have := hk.1 1
    have := hk.1 n
    have hp := hk.2 n 1
    rw [← frontIncl_eq, ← backIncl_eq] at hp
    obtain ⟨w, h₁, h₂⟩ := exists_π₀_mk_eq_of_isHomotopyPullback hp (x := x) (y := y)
      (hoCat.mk_bijective.1 e)
    obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq _ h₁
    obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq _ h₂
    exact ⟨hoCat.mk w, hoCat.nonempty_iso_of_edge e₁, hoCat.nonempty_iso_of_edge e₂⟩

end Column

/-- The categories of strings of an object of `Γ` form a simplicial category of strings. -/
theorem isStringColumn_stringCats {L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {m : SegalGamma}
    (hf : HasVertexFibrations (L.obj m)) (hL : IsNFoldSegal (L.obj m)) :
    IsStringColumn ((Functor.curry.obj (stringCats L)).obj m) := by
  have e : (Functor.curry.obj (stringCats L)).obj m =
      (strictPart.obj (L.obj m)).curry ⋙ hoCatFunctor 0 :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun a b φ => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact congrArg (hoCatFunctor 0).map (stringRows_map_id m φ)
  exact e ▸ isStringColumn_strictPart (isNFoldSegal_strictPart hf hL)

end FurtherProofs.CatC
