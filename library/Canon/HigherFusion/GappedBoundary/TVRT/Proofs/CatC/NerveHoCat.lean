/-
The homotopy category of the space of a category.
-/
import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Nerve
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.InfinityCat.SiftedConnected
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.GroupoidFibres
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence

/-!
# The homotopy category of the nerve of a category

In the 1-uple simplicial space of a category, at `[c]` the nerve of the groupoid of chains of
length `c`, the ends of arrows form a Kan fibration whose fibres are the discrete sets of morphisms.
So its homotopy category is the category.

## Main definitions

* `FurtherProofs.CatC.toHoCat`: the functor to the homotopy category.

## Main results

* `FurtherProofs.CatC.chainVertex_surjective`, `FurtherProofs.CatC.bijective_homMk_chainArrow`.
* `FurtherProofs.CatC.toHoCat_comp_map`: the homotopy category is strictly natural.
* `FurtherProofs.CatC.isEquivalentObj_chainVertex_iff`.
* `FurtherProofs.CatC.isHomotopyDiscrete_core_homSpace_chainVertex`.
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe
  HigherCat.NUpleSimplicialSpace MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen

universe w

noncomputable section

namespace FurtherProofs.CatC

variable {A B : Cat.{w, w}}

/-- Every object of the nerve is that of an object of the category. -/
theorem chainVertex_surjective (x : (chainNerve.obj A).Obj) : ∃ a : A, chainVertex a = x := by
  let y : ComposableArrows (Core (ComposableArrows A 0)) 0 := x
  refine ⟨(y.obj 0).of.obj (0 : Fin 1), ?_⟩
  refine ComposableArrows.ext₀ (F := (show ComposableArrows (Core (ComposableArrows A 0)) 0 from _))
    (G := y) ?_
  exact congrArg Core.mk (ComposableArrows.ext₀ rfl)

/-- The functor of an end of the arrows of a category. -/
def chainEnd (A : Cat.{w, w}) (i : Fin 2) :
    Core (ComposableArrows A 1) ⥤ Core (ComposableArrows A 0) :=
  (restrictChains A (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).core

/-- Isomorphisms of the ends of an arrow lift. -/
theorem exists_chainEnd_lift (x : Core (ComposableArrows A 1))
    (y : Fin 2 → Core (ComposableArrows A 0)) (e : ∀ j, (chainEnd A j).obj x ≅ y j) :
    ∃ (x' : Core (ComposableArrows A 1)) (u : x ≅ x'),
      ∀ j, ∃ h : (chainEnd A j).obj x' = y j, (chainEnd A j).map u.hom ≫ eqToHom h = (e j).hom := by
  let s : ∀ j : Fin 2, x.of.obj j ≅ (y j).of.obj (0 : Fin 1) := fun j =>
    (e j).hom.iso.app (0 : Fin 1)
  let f := (s 0).inv ≫ classifyingArrow x ≫ (s 1).hom
  let u : x.of ≅ ComposableArrows.mk₁ f :=
    ComposableArrows.isoMk₁ (s 0) (s 1) ((s 0).hom_inv_id_assoc _).symm
  refine ⟨⟨ComposableArrows.mk₁ f⟩, Core.isoMk (x := x) u, fun j => ?_⟩
  have h : (chainEnd A j).obj ⟨ComposableArrows.mk₁ f⟩ = y j :=
    congrArg Core.mk (ComposableArrows.ext₀ (by fin_cases j <;> rfl))
  refine ⟨h, Core.hom_ext (NatTrans.ext (funext fun i => ?_))⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have h' : (eqToHom h).iso.hom.app (0 : Fin 1) = eqToHom (by rw [h]) := by
    rw [IsCategoricalPullback.core_hom_eqToHom, eqToHom_app]
  refine (congrArg (u.hom.app j ≫ ·) h').trans ?_
  fin_cases j <;> exact Category.comp_id _

/-- The ends of arrows are a Kan fibration. -/
theorem fibration_ends (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    Fibration ((lift ((chainNerve.obj A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((chainNerve.obj A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K) := by
  have : SSet.KanComplex (nerve (Core (ComposableArrows A 1))) := kanComplex_nerve _
  have key := fibration_lift_of_isos (S := nerve (Core (ComposableArrows A 1)))
    (T := nerve (Core (ComposableArrows A 0))) (𝟙 _) (𝟙 _) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun i => nerveMap (chainEnd A i)) (chainEnd A) (fun _ => rfl) (fun _ => True) (fun _ => True)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ σ _ _ => ⟨σ, rfl⟩) fun s y e _ => by
      obtain ⟨x', u, h⟩ := exists_chainEnd_lift _ y e
      exact ⟨x', u, trivial, h⟩
  exact key

/-- The arrows between two objects in the space of all arrows. -/
def arrowsIncl (a b : A) : ((SimplicialObject.const (Type w)).obj (a ⟶ b) : SSet.{w}) ⟶
    nerve (Core (ComposableArrows A 1)) where
  app l := ↾fun f => (nerve (Core (ComposableArrows A 1))).map
    (SimplexCategory.const l.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ ⟨ComposableArrows.mk₁ f⟩)
  naturality _ _ _ := rfl

/-- A simplex of arrows whose ends are constant is constant. -/
theorem exists_arrowsIncl_eq {a b : A} {l : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows (Core (ComposableArrows A 1)) l.unop.len)
    (h : ∀ i : Fin 2, σ ⋙ chainEnd A i = (nerve (Core (ComposableArrows A 0))).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op (chainVertex (![a, b] i))) :
    ∃ f : a ⟶ b, (arrowsIncl a b).app l f = σ := by
  have hσ : ∀ {p q : Fin (l.unop.len + 1)} (hpq : p ≤ q), IsEqToHom (σ.map (homOfLE hpq)) := by
    intro p q hpq
    refine isEqToHom_core_iff.2 (IsEqToHom.of_app fun i => ?_)
    have hi : IsEqToHom ((σ ⋙ chainEnd A i).map (homOfLE hpq)) := by
      rw [h i]
      exact ⟨rfl, (show ComposableArrows (Core (ComposableArrows A 0)) 0 from
        chainVertex (![a, b] i)).map_id (0 : Fin 1)⟩
    exact (isEqToHom_core_iff.1 hi).app (0 : Fin 1)
  have ho (i : Fin 2) : (σ.obj 0).of.obj i = ![a, b] i :=
    congrArg (fun F : ComposableArrows (Core (ComposableArrows A 0)) l.unop.len =>
      (F.obj 0).of.obj (0 : Fin 1)) (h i)
  refine ⟨eqToHom (ho 0).symm ≫ classifyingArrow (σ.obj 0) ≫ eqToHom (ho 1), ?_⟩
  refine Eq.trans (congrArg ((nerve (Core (ComposableArrows A 1))).map
    (SimplexCategory.const l.unop ⦋0⦌ 0).op) (ComposableArrows.ext₀ (congrArg Core.mk ?_)))
    (GroupoidNerve.eq_const_of_edges σ hσ)
  exact ComposableArrows.ext₁ (ho 0).symm (ho 1).symm rfl

/-- The arrows with given ends are the morphisms between them. -/
theorem isPullback_arrowsIncl (a b : A) (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    IsPullback (arrowsIncl a b) (SSet.stdSimplex.isTerminalObj₀.from _)
      ((lift ((chainNerve.obj A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((chainNerve.obj A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K)
      ((lift ((chainNerve.obj A).objPoint (chainVertex a))
        ((chainNerve.obj A).objPoint (chainVertex b))).app K) := by
  refine isPullback_of_forall_app ?_ ?_ ?_
  · ext l f
    have key (i : Fin 2) : (nerve (Core (ComposableArrows A 0))).map
        (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (ComposableArrows.mk₀ (⟨ComposableArrows.mk₁ f⟩ : Core (ComposableArrows A 1)) ⋙
            chainEnd A i) =
        (nerve (Core (ComposableArrows A 0))).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (chainVertex (![a, b] i)) :=
      congrArg _ (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀
        (by fin_cases i <;> rfl))))
    exact Prod.ext (key 0) (key 1)
  · intro l f g h _
    have h' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := congrArg
      (fun F : ComposableArrows (Core (ComposableArrows A 1)) l.unop.len => (F.obj 0).of) h
    exact (Functor.congr_hom h' (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
      ((Category.id_comp _).trans (Category.comp_id g))
  · intro l σ y h
    have h' := Prod.ext_iff.1 h
    obtain ⟨f, hf⟩ := exists_arrowsIncl_eq (a := a) (b := b) σ (by
      refine (Fin.forall_fin_two).2 ⟨?_, ?_⟩
      · exact h'.1
      · exact h'.2)
    exact ⟨f, hf, SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- The morphisms between two objects as the space of arrows between them. -/
def arrowsMap (a b : A) : ((SimplicialObject.const (Type w)).obj (a ⟶ b) : SSet.{w}) ⟶
    ((chainNerve.obj A).homSpace (chainVertex a) (chainVertex b)).core :=
  hoPullback.lift (isPullback_arrowsIncl a b _).w

/-- The space of arrows is the set of morphisms. -/
theorem isWeakEquivalence_arrowsMap (a b : A) : IsWeakEquivalence (arrowsMap a b) :=
  @isWeakEquivalence_hoPullback_lift_of_fibration_fst _ _ _ _ _ _ _ _
    (fibration_ends (A := A) (op (zeroIndex 0))) (isPullback_arrowsIncl a b _)

/-- A morphism as an arrow with constant paths. -/
theorem arrowsMap_app {a b : A} (f : a ⟶ b) : (arrowsMap a b).app (op ⦋0⦌) f = chainArrow f := by
  refine (congrArg ((arrowsMap a b).app (op ⦋0⦌)) (SSet.yonedaEquiv.apply_symm_apply
    (f : ((SimplicialObject.const (Type w)).obj (a ⟶ b) : SSet.{w}) _⦋0⦌)).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
  refine (hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ ?_ ?_)
  · refine SSet.yonedaEquiv.injective (((SSet.yonedaEquiv_comp _ _).trans (congrArg _
      (SSet.yonedaEquiv.apply_symm_apply _))).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm))
    exact ComposableArrows.ext₀ rfl
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The nerve is a Segal space. -/
theorem isSegalSpace_zeroSlice_chainNerve (A : Cat.{w, w}) :
    IsSegalSpace (chainNerve.obj A).zeroSlice :=
  Bridge.isSegalSpace_of_canon (isSegalSpace_classifyingSpace A)

/-- Every arrow of the homotopy category is the class of one morphism. -/
theorem bijective_homMk_chainArrow (a b : A) :
    Function.Bijective fun f : a ⟶ b => hoCat.homMk (chainArrow f) := by
  have h := (isWeakEquivalence_arrowsMap a b).bijective_mapπ₀
  refine ⟨fun f g e => InfinityCat.π₀_mk_const_injective _ (h.1 ?_), fun φ => ?_⟩
  · have := hoCat.π₀_mk_eq_of_homMk_eq (isSegalSpace_zeroSlice_chainNerve A) e
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, arrowsMap_app, arrowsMap_app]
    exact this
  · obtain ⟨α, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice_chainNerve A) φ
    obtain ⟨c, hc⟩ := h.2 (SSet.π₀.mk α)
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk, arrowsMap_app] at hc
    exact ⟨f, hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hc)⟩

/-- The class of an edge is that of its morphism. -/
theorem homOfEdge_eq {a b : A} {e : ((chainNerve.obj A).zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource (chainNerve.obj A).zeroSlice e = (chainNerve.obj A).objZero (chainVertex a))
    (ht : edgeTarget (chainNerve.obj A).zeroSlice e = (chainNerve.obj A).objZero (chainVertex b))
    {f : a ⟶ b} (h : e = (ComposableArrows.mk₀ ⟨ComposableArrows.mk₁ f⟩ :
      ComposableArrows (Core (ComposableArrows A 1)) 0)) :
    hoCat.homOfEdge e hs ht = hoCat.homMk (chainArrow f) :=
  hoCat.homOfEdge_congr _ h _ _ (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- A category is the homotopy category of its nerve. -/
def toHoCat (A : Cat.{w, w}) : A ⥤ hoCat (chainNerve.obj A) where
  obj a := hoCat.mk (chainVertex a)
  map f := hoCat.homMk (chainArrow f)
  map_id a := by
    let X := chainNerve.obj A
    let p := X.objZero (chainVertex a)
    refine (homOfEdge_eq (mapSpace.edgeSource_σ X.zeroSlice p) (mapSpace.edgeTarget_σ X.zeroSlice p)
      (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ rfl rfl ?_)))).symm.trans
        (hoCat.homOfEdge_σ X _ p _ _)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_comp {a b c} f g := by
    let X := chainNerve.obj A
    let t : (X.zeroSlice _⦋2⦌) _⦋0⦌ := ComposableArrows.mk₀
      (⟨ComposableArrows.mk₂ f g⟩ : Core (ComposableArrows A 2))
    have hv (i : Fin 3) : triangleVertex X.zeroSlice t i = X.objZero (chainVertex (![a, b, c] i)) :=
      ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ (by fin_cases i <;> rfl)))
    have key := hoCat.homOfEdge_comp_of_triangle X (x := chainVertex a)
      (y := chainVertex b) (z := chainVertex c) t (hv 0) (hv 1) (hv 2)
    have h₂ : (X.zeroSlice.δ 2).app (op ⦋0⦌) t =
        (ComposableArrows.mk₀ ⟨ComposableArrows.mk₁ f⟩ :
          ComposableArrows (Core (ComposableArrows A 1)) 0) :=
      ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
    have h₁ : (X.zeroSlice.δ 1).app (op ⦋0⦌) t =
        (ComposableArrows.mk₀ ⟨ComposableArrows.mk₁ (f ≫ g)⟩ :
          ComposableArrows (Core (ComposableArrows A 1)) 0) :=
      ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
    have h₀ : (X.zeroSlice.δ 0).app (op ⦋0⦌) t =
        (ComposableArrows.mk₀ ⟨ComposableArrows.mk₁ g⟩ :
          ComposableArrows (Core (ComposableArrows A 1)) 0) :=
      ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
    rw [homOfEdge_eq _ _ h₂, homOfEdge_eq _ _ h₁, homOfEdge_eq _ _ h₀] at key
    exact key.symm

/-- Functors act on objects of nerves. -/
theorem objMap_chainVertex (F : A ⟶ B) (a : A) :
    objMap (chainNerve.map F) (chainVertex a) = chainVertex (F.toFunctor.obj a) :=
  ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

/-- Maps act on classes of edges. -/
theorem map_homOfEdge {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)} (F : X ⟶ Y) {x y : X.Obj}
    (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice e = X.objZero x)
    (ht : edgeTarget X.zeroSlice e = X.objZero y)
    (hs' : edgeSource Y.zeroSlice ((((curryMap F).app (op ⦋1⦌)).app (op (zeroIndex n))).app
      (op ⦋0⦌) e) = Y.objZero (objMap F x))
    (ht' : edgeTarget Y.zeroSlice ((((curryMap F).app (op ⦋1⦌)).app (op (zeroIndex n))).app
      (op ⦋0⦌) e) = Y.objZero (objMap F y)) :
    (hoCat.map F).map (hoCat.homOfEdge e hs ht) = hoCat.homOfEdge ((((curryMap F).app
      (op ⦋1⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) e) hs' ht' := by
  refine (hoCat.map_map_homMk _ _).trans (congrArg (fun t => hoCat.homMk (x := objMap F x)
    (y := objMap F y) t) ?_)
  dsimp only [objMap, homSpaceMap, hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

/-- Functors act on classes of morphisms. -/
theorem map_homMk_chainArrow (F : A ⟶ B) {a b : A} (f : a ⟶ b) :
    (hoCat.map (chainNerve.map F)).map (hoCat.homMk (chainArrow f)) =
      eqToHom (congrArg hoCat.mk (objMap_chainVertex F a)) ≫
        hoCat.homMk (chainArrow (F.toFunctor.map f)) ≫
          eqToHom (congrArg hoCat.mk (objMap_chainVertex F b)).symm := by
  let Y := chainNerve.obj B
  let e : (Y.zeroSlice _⦋1⦌) _⦋0⦌ := (((curryMap (chainNerve.map F)).app (op ⦋1⦌)).app
    (op (zeroIndex 0))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (⟨ComposableArrows.mk₁ f⟩ : Core (ComposableArrows A 1)))
  have he : e = (ComposableArrows.mk₀ ⟨ComposableArrows.mk₁ (F.toFunctor.map f)⟩ :
      ComposableArrows (Core (ComposableArrows B 1)) 0) :=
    ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have hs : edgeSource Y.zeroSlice e = Y.objZero (objMap (chainNerve.map F) (chainVertex a)) :=
    ComposableArrows.ext₀ rfl
  have ht : edgeTarget Y.zeroSlice e = Y.objZero (objMap (chainNerve.map F) (chainVertex b)) :=
    ComposableArrows.ext₀ rfl
  have hs' : edgeSource Y.zeroSlice e = Y.objZero (chainVertex (F.toFunctor.obj a)) :=
    hs.trans (congrArg Y.objZero (objMap_chainVertex F a))
  have ht' : edgeTarget Y.zeroSlice e = Y.objZero (chainVertex (F.toFunctor.obj b)) :=
    ht.trans (congrArg Y.objZero (objMap_chainVertex F b))
  rw [← homOfEdge_eq hs' ht' he]
  exact (map_homOfEdge (chainNerve.map F) _ (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    hs ht).trans (hoCat.homOfEdge_eq_eqToHom_comp Y (objMap_chainVertex F a)
      (objMap_chainVertex F b) e hs ht hs' ht')

/-- The homotopy category of the nerve is strictly natural in the category. -/
theorem toHoCat_comp_map (F : A ⟶ B) :
    toHoCat A ⋙ hoCat.map (chainNerve.map F) = F.toFunctor ⋙ toHoCat B :=
  CategoryTheory.Functor.ext (fun a => congrArg hoCat.mk (objMap_chainVertex F a))
    fun _ _ f => map_homMk_chainArrow F f

instance (A : Cat.{w, w}) : (toHoCat A).Faithful where
  map_injective {a b} _ _ h := (bijective_homMk_chainArrow a b).1 h

instance (A : Cat.{w, w}) : (toHoCat A).Full where
  map_surjective {a b} φ := (bijective_homMk_chainArrow a b).2 φ

/-- Objects of the nerve are equivalent exactly when they are isomorphic. -/
theorem isEquivalentObj_chainVertex_iff {a b : A} :
    IsEquivalentObj (chainNerve.obj A) (chainVertex a) (chainVertex b) ↔ Nonempty (a ≅ b) := by
  refine ⟨fun h => (hoCat.nonempty_iso_of_isEquivalentObj h).map (toHoCat A).preimageIso,
    fun ⟨i⟩ => isEquivalentObj_of_nonempty_edge _ ⟨?_⟩⟩
  exact SSet.Edge.mk (X := nerve (Core (ComposableArrows A 0))) (ComposableArrows.mk₁
    (Core.isoMk (x := ⟨ComposableArrows.mk₀ a⟩) (y := ⟨ComposableArrows.mk₀ b⟩)
      (ComposableArrows.isoMk₀ i)).hom) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- The space of arrows between two objects of the nerve is homotopy discrete. -/
theorem isHomotopyDiscrete_core_homSpace_chainVertex (a b : A) :
    TensorCat.IsHomotopyDiscrete
      ((chainNerve.obj A).homSpace (chainVertex a) (chainVertex b)).core :=
  BraidedDualizability.Transport.isHomotopyDiscrete_of_source (isWeakEquivalence_arrowsMap a b)
    ⟨a ⟶ b, 𝟙 _, isWeakEquivalence_of_isIso _⟩

end FurtherProofs.CatC

end
