/-
The vectors of moved cut surfaces, read.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedCut

/-!
# Vectors of moved cut surfaces

Let a map of marked spaces carry the objects of a cell with a last edge to those at which a
reading of a slab is given.  The reading after the map reads the long side of the cell with its
last edge as the long side, naturally, so it gives vectors of cells as a reading gives.  The cell
moved to another row is read as the same vector followed by the cell which moves the long side.

## Main definitions

* `FusionFieldTheory.CosliceTwo.SimplexFamily.homMap`: arrows carried between given objects.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.mappedRead`: long sides with last edges, read.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.read_movedPart`: **the vector of a moved cell.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart TensorCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

open Handles

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {a d o : MarkedBicat h}

section Maps

variable {a' d' o' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
  (hd : F.pseudofunctor.obj d = d') (ho : F.pseudofunctor.obj o = o')

/-- Arrows carried along a map, between given objects. -/
def homMap : (a ⟶ d) ⥤ (a' ⟶ d') := by
  subst ha hd
  exact F.pseudofunctor.toPrelaxFunctor.mapFunctor a d

/-- An arrow carried between given objects has the edge of its image. -/
theorem homMap_obj_edge (t : a ⟶ d) : ((homMap F ha hd).obj t).edge = (F.arr t).edge := by
  subst ha hd
  rfl

variable {P : Type} [Preorder P] (G : SimplexFamily W P) {p q : P}

/-- The cell which moves an edge to another row, between given objects. -/
def movedLong {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G') {f : a ⟶ d}
    {f' : a' ⟶ d'} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point) :
    (homMap F ha hd).obj f ⟶ f' := by
  subst ha hd
  exact G.movedSide F m hpq α α'

variable {c₃ : d ⟶ o} {c₃' : d' ⟶ o'}

/-- The image of a composite with a last edge is the composite of the images. -/
def homMapComp (hc₃ : c₃'.edge = (F.arr c₃).edge) (t : a ⟶ d) :
    (homMap F ha ho).obj (t ≫ c₃) ⟶ (homMap F ha hd).obj t ≫ c₃' := by
  subst ha hd ho
  obtain rfl : c₃' = F.pseudofunctor.map c₃ := MarkedArr.ext' hc₃
  exact (F.pseudofunctor.mapComp t c₃).hom

/-- The comparison of composites with a last edge is natural. -/
theorem map_whiskerRight_homMapComp (hc₃ : c₃'.edge = (F.arr c₃).edge) {t t' : a ⟶ d}
    (η : t ⟶ t') :
    (homMap F ha ho).map (η ▷ c₃) ≫ homMapComp F ha hd ho hc₃ t' =
      homMapComp F ha hd ho hc₃ t ≫ (homMap F ha hd).map η ▷ c₃' := by
  subst ha hd ho
  obtain rfl : c₃' = F.pseudofunctor.map c₃ := MarkedArr.ext' hc₃
  change F.pseudofunctor.map₂ (η ▷ c₃) ≫ (F.pseudofunctor.mapComp t' c₃).hom =
    (F.pseudofunctor.mapComp t c₃).hom ≫ F.pseudofunctor.map₂ η ▷ F.pseudofunctor.map c₃
  rw [F.pseudofunctor.map₂_whisker_right, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- A moved part is the image of the part followed by the cell which moves its edge. -/
theorem movedPart_eq {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    {x : a ⟶ o} {x' : a' ⟶ o'} (hx : x'.edge = (F.arr x).edge)
    (hc₃ : c₃'.edge = (F.arr c₃).edge) {f : a ⟶ d} {f' : a' ⟶ d'} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point) (z : x ⟶ f ≫ c₃) :
    G.movedPart F m ha hd ho hx hc₃ hpq α α' z =
      eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge F ha ho x).symm)) ≫
        (homMap F ha ho).map z ≫ homMapComp F ha hd ho hc₃ f ≫
          movedLong F ha hd G m hpq α α' ▷ c₃' := by
  subst ha hd ho
  obtain rfl : c₃' = F.pseudofunctor.map c₃ := MarkedArr.ext' hc₃
  obtain rfl : x' = F.pseudofunctor.map x := MarkedArr.ext' hx
  exact (Category.assoc _ _ _).trans (Category.id_comp _).symm

end Maps

section Reading

/-- The long side with the last edge, carried and read, is natural in the long side. -/
theorem map_homMapComp_legIso {T ι : Type*} [Bicategory T] {M : ι → MarkedBicat h'} {c : ι → T}
    (R : HomReading M c) {i m n : ι} (ha : F.pseudofunctor.obj a = M i)
    (hd : F.pseudofunctor.obj d = M m) (ho : F.pseudofunctor.obj o = M n) {c₃ : d ⟶ o}
    {c₃' : M m ⟶ M n} (hc₃ : c₃'.edge = (F.arr c₃).edge) {r : c m ⟶ c n}
    (u₃ : (R.hom m n).obj c₃' ≅ r) {t t' : a ⟶ d} (η : t ⟶ t') :
    (R.hom i n).map ((homMap F ha ho).map (η ▷ c₃)) ≫
        (R.hom i n).map (homMapComp F ha hd ho hc₃ t') ≫ (R.legIso u₃ _).hom =
      (R.hom i n).map (homMapComp F ha hd ho hc₃ t) ≫ (R.legIso u₃ _).hom ≫
        (R.hom i m).map ((homMap F ha hd).map η) ▷ r := by
  rw [← Functor.map_comp_assoc, map_whiskerRight_homMapComp F ha hd ho hc₃ η,
    Functor.map_comp_assoc, R.legIso_natural u₃ ((homMap F ha hd).map η)]

/-- A moved part with the last edge, read, is the part, carried and read, followed by the cell
which moves its edge. -/
theorem map_movedPart_legIso {T ι : Type*} [Bicategory T] {M : ι → MarkedBicat h'} {c : ι → T}
    (R : HomReading M c) {i m₀ n : ι} (ha : F.pseudofunctor.obj a = M i)
    (hd : F.pseudofunctor.obj d = M m₀) (ho : F.pseudofunctor.obj o = M n) {c₃ : d ⟶ o}
    {c₃' : M m₀ ⟶ M n} (hc₃ : c₃'.edge = (F.arr c₃).edge) {r : c m₀ ⟶ c n}
    (u₃ : (R.hom m₀ n).obj c₃' ≅ r) {P : Type} [Preorder P] (G : SimplexFamily W P) {p q : P}
    {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    {x : a ⟶ o} {x' : M i ⟶ M n} (hx : x'.edge = (F.arr x).edge) {t : a ⟶ d}
    {t' : M i ⟶ M m₀} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ t'.point) (z : x ⟶ t ≫ c₃) :
    (R.hom i n).map (G.movedPart F m ha hd ho hx hc₃ hpq α α' z) ≫ (R.legIso u₃ t').hom =
      (R.hom i n).map
          (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge F ha ho x).symm))) ≫
        (R.hom i n).map ((homMap F ha ho).map z) ≫
          ((R.hom i n).map (homMapComp F ha hd ho hc₃ t) ≫ (R.legIso u₃ _).hom) ≫
            (R.hom i m₀).map (movedLong F ha hd G m hpq α α') ▷ r := by
  rw [movedPart_eq F ha hd ho G m hx hc₃ hpq α α' z]
  simp only [Functor.map_comp, Category.assoc, R.legIso_natural]

/-- A side carried further after a last edge. -/
theorem comp_rightUnitor {T : Type*} [Bicategory T] {x y : T} {p q : x ⟶ y} (η : p ⟶ q)
    {l : x ⟶ y} {A : l ⟶ p ≫ 𝟙 y} {B : l ⟶ q ≫ 𝟙 y} (h : A ≫ η ▷ 𝟙 y = B) :
    B ≫ (ρ_ q).hom = (A ≫ (ρ_ p).hom) ≫ η := by
  rw [← h, Category.assoc, rightUnitor_naturality, Category.assoc]

/-- The last unit moves past the cell which moves a long side. -/
theorem paste_rightUnitor {T : Type*} [Bicategory T] {x y : T} {l₀ l₁ l₂ l p q w : x ⟶ y}
    (u : l₀ ⟶ l₁) (e : l₁ ⟶ l₂) (z : l₂ ⟶ l) (A : l ⟶ p ≫ 𝟙 y) (η : p ⟶ q) (κ : q ⟶ w) :
    ((u ≫ e ≫ z ≫ A ≫ η ▷ 𝟙 y) ≫ (ρ_ q).hom) ≫ κ = (u ≫ e) ≫ z ≫ (A ≫ (ρ_ p).hom) ≫ η ≫ κ := by
  simp

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {b Q : FinBimodCat k C D}
  {M : Option (Fin 4) → MarkedBicat h'} (R : HomReading M (slabCats b Q))
  (ha : F.pseudofunctor.obj a = M (some 0)) (hd : F.pseudofunctor.obj d = M (some 3))
  (ho : F.pseudofunctor.obj o = M none) {c₃ : d ⟶ o} {c₃' : M (some 3) ⟶ M none}
  (hc₃ : c₃'.edge = (F.arr c₃).edge) (u₃ : (R.hom (some 3) none).obj c₃' ≅ 𝟙 b)

/-- **Long sides with the last edge, carried and read**, as the long sides alone. -/
def mappedRead :
    postcomp a c₃ ⋙ homMap F ha ho ⋙ R.hom (some 0) none ⟶
      homMap F ha hd ⋙ R.hom (some 0) (some 3) where
  app t := ((R.hom (some 0) none).map (homMapComp F ha hd ho hc₃ t) ≫
    (R.legIso (y := some 0) u₃ _).hom) ≫ (ρ_ _).hom
  naturality t t' η := by
    refine (Category.assoc _ _ _).symm.trans (comp_rightUnitor (T := FinBimodCat k C D)
      ((R.hom (some 0) (some 3)).map ((homMap F ha hd).map η)) ?_)
    exact (Category.assoc _ _ _).trans
      (map_homMapComp_legIso F R (i := some 0) ha hd ho hc₃ u₃ η).symm

variable {P : Type} [Preorder P] (G : SimplexFamily W P) {p q : P}

/-- **The vector of a moved cell.** It is the vector of the cell, carried and read, followed by
the cell which moves the long side, read. -/
theorem read_movedPart {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    {x : a ⟶ o} {x' : M (some 0) ⟶ M none} (hx : x'.edge = (F.arr x).edge) {t : a ⟶ d}
    {t' : M (some 0) ⟶ M (some 3)} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ t'.point) (z : x ⟶ t ≫ c₃)
    (u₀ : 𝟙 b ⟶ (R.hom (some 0) none).obj x') {y : slabCats b Q (some 0) ⟶ slabCats b Q (some 3)}
    (κ : (R.hom (some 0) (some 3)).obj t' ⟶ y) :
    ((u₀ ≫ (R.hom (some 0) none).map (G.movedPart F m ha hd ho hx hc₃ hpq α α' z) ≫
          (R.legIso (y := some 0) u₃ t').hom) ≫ (ρ_ _).hom) ≫ κ =
      (u₀ ≫ (R.hom (some 0) none).map
          (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge F ha ho x).symm)))) ≫
        (homMap F ha ho ⋙ R.hom (some 0) none).map z ≫
          (mappedRead F R ha hd ho hc₃ u₃).app t ≫
            (R.hom (some 0) (some 3)).map (movedLong F ha hd G m hpq α α') ≫ κ := by
  refine (congrArg (fun t => ((u₀ ≫ t) ≫ (ρ_ _).hom) ≫ κ)
    (map_movedPart_legIso F R (i := some 0) ha hd ho hc₃ u₃ G m hx hpq α α' z)).trans ?_
  exact paste_rightUnitor (T := FinBimodCat k C D) u₀ _ _ _ _ κ

end Reading

end FusionFieldTheory.CosliceTwo.SimplexFamily
