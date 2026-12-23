import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Tensor
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# The functors of maps of labels between given objects

A map of labels gives functors between the categories of 1-morphisms, with given names for the
images of the objects.  These functors compose as the maps do and commute with composition of
1-morphisms; over the empty set of labels any two 1-morphisms are uniquely isomorphic.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.labelHom`, `labelHomComp`, `labelHomCompNat`
* `CategoryTheory.Bicategory.compFunctor`
* `CobordismLow.DimensionTwo.DualPart.unique_cell_gammaZero`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace CategoryTheory

/-- Composition of 1-morphisms as a functor of two variables. -/
def Bicategory.compFunctor {B : Type*} [Bicategory B] (a b c : B) :
    (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) :=
  Functor.uncurry.obj (Bicategory.precomposing a b c)

/-- A pseudofunctor commutes with composition of 1-morphisms, naturally in both. -/
def Pseudofunctor.mapCompNatIso {B D : Type*} [Bicategory B] [Bicategory D]
    (F : Pseudofunctor B D) (x y z : B) :
    Bicategory.compFunctor x y z ⋙ F.mapFunctor x z ≅
      (F.mapFunctor x y).prod (F.mapFunctor y z) ⋙
        Bicategory.compFunctor (F.obj x) (F.obj y) (F.obj z) :=
  NatIso.ofComponents (fun p => F.mapComp p.1 p.2) fun {p q} φ => by
    show F.map₂ (φ.1 ▷ p.2 ≫ q.1 ◁ φ.2) ≫ (F.mapComp q.1 q.2).hom =
      (F.mapComp p.1 p.2).hom ≫ F.map₂ φ.1 ▷ _ ≫ F.map q.1 ◁ F.map₂ φ.2
    rw [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
      Pseudofunctor.map₂_whisker_right]
    simp

end CategoryTheory

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- The functor of a map of labels, between named images of the objects. -/
def labelHom {k k' : SegalGamma} (g : k ⟶ k') {x y : LabelBicat hC k} {a b : LabelBicat hC k'}
    (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b) : (x ⟶ y) ⥤ (a ⟶ b) := by
  subst hx hy
  exact (labelMap hC g).mapFunctor x y

/-- The images of objects compose as the maps do. -/
theorem labelMap_obj_comp {k k' k'' : SegalGamma} {g : k ⟶ k'} {g' : k' ⟶ k''} {h : k ⟶ k''}
    (e : g ≫ g' = h) (x : LabelBicat hC k) :
    (labelMap hC h).obj x = (labelMap hC g').obj ((labelMap hC g).obj x) := by
  subst e
  refine congrArg MarkedBicat.mk ?_
  show mapPoint (cellsMap 1 (C.map (g ≫ g'))) x.mark = _
  rw [C.map_comp]
  rfl

/-- Equal maps of marked spaces have the same images of edges and cells. -/
theorem pinnedMap_cellsMap_comp {k k' k'' : SegalGamma} {g : k ⟶ k'} {g' : k' ⟶ k''}
    {h : k ⟶ k''} (e : g ≫ g' = h) :
    pinnedMap (cellsMap 1 (C.map h)) =
      pinnedMap (cellsMap 1 (C.map g)) ≫ pinnedMap (cellsMap 1 (C.map g')) := by
  rw [Bridge.pinnedMap_comp, ← e, C.map_comp]
  rfl

/-- Marked arrows are their edges. -/
theorem MarkedArr.ext' {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
    {f f' : MarkedArr h a b} (e : f.edge = f'.edge) : f = f' := by
  cases f
  cases f'
  subst e
  rfl

/-- The arrow of a cell between 1-morphisms. -/
abbrev cellArrowOf {k : SegalGamma} {x y : LabelBicat hC k} {f f' : x ⟶ y} (η : f ⟶ f') :
    HoArrow ((pinned ((C.obj k).cells 1)).obj (op ⦋1⦌)) :=
  HoPoint.arrow (hZ := (isMarked_label hC k).isPinned.segal 1)
    (η : MarkedArr.point f ⟶ MarkedArr.point f')

/-- The edge of an image is the image of the edge. -/
theorem edge_labelHom {k k' : SegalGamma} (g : k ⟶ k') {x y : LabelBicat hC k}
    {a b : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    (f : x ⟶ y) : ((labelHom hC g hx hy).obj f).edge =
      mapPoint (pinnedMap (cellsMap 1 (C.map g))) f.edge := by
  subst hx hy
  rfl

/-- The arrow of an image is the image of the arrow. -/
theorem cellArrowOf_labelHom {k k' : SegalGamma} (g : k ⟶ k') {x y : LabelBicat hC k}
    {a b : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    {f f' : x ⟶ y} (η : f ⟶ f') : cellArrowOf hC ((labelHom hC g hx hy).map η) =
      (cellArrowOf hC η).map ((pinnedMap (cellsMap 1 (C.map g))).app (op ⦋1⦌)) := by
  subst hx hy
  exact IsPinned.arrow_mapCell (isMarked_label hC k).isPinned (isMarked_label hC k').isPinned
    (pinnedMap (cellsMap 1 (C.map g))) (hx := rfl) (hy := rfl) η

/-- Cells with the same arrow are equal. -/
theorem heq_of_cellArrowOf_eq {k : SegalGamma} {x y : LabelBicat hC k} {A B A' B' : x ⟶ y}
    (s : A ⟶ B) (t : A' ⟶ B') (hA : A = A') (hB : B = B')
    (h : cellArrowOf hC s = cellArrowOf hC t) : HEq s t := by
  subst hA hB
  exact heq_of_eq (HoPoint.arrow_injective h)

/-- The functors of maps of labels compose as the maps do. -/
def labelHomComp {k k' k'' : SegalGamma} {g : k ⟶ k'} {g' : k' ⟶ k''} {h : k ⟶ k''}
    (e : g ≫ g' = h) {x y : LabelBicat hC k} {a b : LabelBicat hC k'}
    {c d : LabelBicat hC k''} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    (ha : (labelMap hC g').obj a = c) (hb : (labelMap hC g').obj b = d)
    (hxc : (labelMap hC h).obj x = c) (hyd : (labelMap hC h).obj y = d) :
    labelHom hC g hx hy ⋙ labelHom hC g' ha hb ≅ labelHom hC h hxc hyd :=
  eqToIso <| by
    have hobj : ∀ f : x ⟶ y, ((labelHom hC g hx hy ⋙ labelHom hC g' ha hb).obj f) =
        (labelHom hC h hxc hyd).obj f := fun f => MarkedArr.ext' <| by
      rw [Functor.comp_obj, edge_labelHom, edge_labelHom, edge_labelHom,
        pinnedMap_cellsMap_comp (C := C) e]
      rfl
    refine Functor.hext hobj fun f f' η => heq_of_cellArrowOf_eq hC _ _ (hobj f) (hobj f') ?_
    rw [Functor.comp_map, cellArrowOf_labelHom, cellArrowOf_labelHom, cellArrowOf_labelHom,
      pinnedMap_cellsMap_comp (C := C) e, NatTrans.comp_app, ← HoArrow.map_map]

/-- The functors of a map of labels commute with composition of 1-morphisms. -/
def labelHomCompNat {k k' : SegalGamma} (g : k ⟶ k') {x y z : LabelBicat hC k}
    {a b c : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a)
    (hy : (labelMap hC g).obj y = b) (hz : (labelMap hC g).obj z = c) :
    Bicategory.compFunctor x y z ⋙ labelHom hC g hx hz ≅
      (labelHom hC g hx hy).prod (labelHom hC g hy hz) ⋙ Bicategory.compFunctor a b c :=
  by
    subst hx hy hz
    exact (labelMap hC g).mapCompNatIso x y z

/-- The functor of a map of labels on an identity. -/
def labelHomId {k k' : SegalGamma} (g : k ⟶ k') {x : LabelBicat hC k} {a : LabelBicat hC k'}
    (hx : (labelMap hC g).obj x = a) : (labelHom hC g hx hx).obj (𝟙 x) ≅ 𝟙 a := by
  subst hx
  exact (labelMap hC g).mapId x

/-- No labels. -/
abbrev noLabel : SegalGamma := (0 : ℕ)

include hC in
/-- The cells over no labels are levelwise the pairs of such. -/
theorem isWeakEquivalence_lift_gammaZero (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (lift (((cellsMap 1 (C.map (𝟙 noLabel))).app a).app b)
      (((cellsMap 1 (C.map (𝟙 noLabel))).app a).app b)) := by
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 2).obj (a.unop, b.unop))
  let A := (C.obj (0 : ℕ)).obj K
  have h₀ := hC.1.2 0 K
  let e : (∏ᶜ fun _ : Fin 0 => (C.obj (1 : ℕ)).obj K) ≅ (Δ[0] : SSet.{u}) :=
    { hom := SSet.stdSimplex.isTerminalObj₀.from _
      inv := Limits.Pi.lift fun i => i.elim0
      hom_inv_id := Limits.Pi.hom_ext _ _ fun i => i.elim0
      inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hA : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from A) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from A)
      (Limits.Pi.lift (fun β : Fin 0 => (C.map (SegalGamma.segalMorphism 0 β)).app K) ≫ e.hom)]
    have : IsIso e.hom := Iso.isIso_hom e
    exact h₀.comp (isWeakEquivalence_of_isIso e.hom)
  have hfst : IsWeakEquivalence (fst A A) := by
    have hu : IsIso (fst A (Δ[0] : SSet.{u})) :=
      ⟨lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A), by
        ext : 1
        · simp
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by simp⟩
    have h := (IsWeakEquivalence.tensor_left A hA).comp
        (isWeakEquivalence_of_isIso (fst A (Δ[0] : SSet.{u})))
    rwa [whiskerLeft_fst] at h
  refine IsWeakEquivalence.of_comp_right hfst ?_
  rw [show cellsMap 1 (C.map (𝟙 noLabel)) = 𝟙 _ by rw [C.map_id]; rfl]
  show IsWeakEquivalence (lift (𝟙 A) (𝟙 A) ≫ fst A A)
  rw [lift_fst]
  exact isWeakEquivalence_id A

include hC in
/-- Over no labels two parallel 1-morphisms have exactly one cell between them. -/
theorem unique_cell_gammaZero {x y : LabelBicat hC noLabel} (f f' : x ⟶ y) :
    Nonempty (f ≅ f') ∧ Subsingleton (f ⟶ f') := by
  let P := (labelMap hC (𝟙 noLabel)).mapFunctor x y
  let E := P.prod' P
  have : E.IsEquivalence := isEquivalence_mapFunctor_pairing hC _ _
    (isWeakEquivalence_lift_gammaZero hC) x y
  have hf : P.Faithful := ⟨fun {u v a b} e => E.map_injective (Prod.ext e e)⟩
  have hP : ∀ {u v : x ⟶ y}, Function.Surjective fun a : u ⟶ v => P.map a := fun {u v} a =>
    let ⟨c, hc⟩ := E.map_surjective (X := u) (Y := v) ((a, a) : E.obj u ⟶ E.obj v)
    ⟨c, congrArg Prod.fst hc⟩
  have : P.Full := ⟨fun a => hP a⟩
  obtain ⟨g, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := E) (P.obj f, P.obj f')
  refine ⟨⟨(P.preimageIso ((CategoryTheory.Prod.fst _ _).mapIso j)).symm ≪≫
    P.preimageIso ((CategoryTheory.Prod.snd _ _).mapIso j)⟩, ⟨fun a b => ?_⟩⟩
  obtain ⟨c, hc⟩ := E.map_surjective (X := f) (Y := f') ((P.map a, P.map b) : E.obj f ⟶ E.obj f')
  have ha : P.map c = P.map a := congrArg Prod.fst hc
  have hb : P.map c = P.map b := congrArg Prod.snd hc
  exact (P.map_injective ha).symm.trans (P.map_injective hb)

end CobordismLow.DimensionTwo.DualPart
