import Canon.CategoryTheory.Enriched.FreeCocompletion
import Canon.Lemmas.ComplementaryLemmas.PlanarCoherence

/-!
# The monoidal category of simplices of a simplicial monoidal category

Let `C` be a simplicial category with a weakly compatible monoidal structure. The objects of `C`,
with the `n`-simplices of the mapping spaces as morphisms, form a monoidal category `LevelCat h n`;
the morphisms of `C` are the degenerate ones among them (`LevelCat.ofCategory`), and the operators
of the simplicial structure are strict monoidal functors that are the identity on objects.

An ordered tensor product of simplices (`LevelCat.listMap`) is natural for the associators and
unitors of `C`, and for the braiding if `C` is symmetric.
-/

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Opposite

noncomputable section

namespace ComplementaryLemmas

open PlanarCoherence SymmetricCoherence

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [MonoidalCategory C]

/-- The objects of a simplicial monoidal category, with the `n`-simplices of the mapping spaces as
morphisms. -/
structure LevelCat (h : WeaklyCompatibleMonoidal C) (n : SimplexCategoryᵒᵖ) : Type u where
  /-- An object of `C` as an object of the category of `n`-simplices. -/
  of ::
  /-- The object of `C`. -/
  as : C

namespace LevelCat

variable {h : WeaklyCompatibleMonoidal C} {n : SimplexCategoryᵒᵖ}

/-- Equal maps of simplicial sets agree on every simplex. -/
theorem app_eq {X Y : SSet.{v}} {f g : X ⟶ Y} (e : f = g) (x : X.obj n) :
    f.app n x = g.app n x := by
  rw [e]

instance : Category.{v} (LevelCat h n) where
  Hom X Y := (sHom X.as Y.as).obj n
  id X := (eId SSet.{v} X.as).app n PUnit.unit
  comp {X Y Z} f g := (eComp SSet.{v} X.as Y.as Z.as).app n (f, g)
  id_comp {X Y} f := app_eq (e_id_comp SSet.{v} X.as Y.as) f
  comp_id {X Y} f := app_eq (e_comp_id SSet.{v} X.as Y.as) f
  assoc {W X Y Z} f g k := by exact app_eq (e_assoc SSet.{v} W.as X.as Y.as Z.as) (f, (g, k))

variable (h n) in
/-- The morphisms of a simplicial category are the degenerate simplices over its vertices. -/
def ofCategory : C ⥤ LevelCat h n where
  obj X := of X
  map f := (eHomEquiv SSet.{v} f).app n PUnit.unit
  map_id X := app_eq (eHomEquiv_id SSet.{v} X) PUnit.unit
  map_comp f g := app_eq (eHomEquiv_comp SSet.{v} f g) PUnit.unit

instance : MonoidalCategoryStruct (LevelCat h n) where
  tensorObj X Y := of (X.as ⊗ Y.as)
  tensorUnit := of (𝟙_ C)
  tensorHom {X X' Y Y'} f g := (h.tensorHom X.as X'.as Y.as Y'.as).app n (f, g)
  whiskerLeft X Y Y' g := (h.tensorHom X.as X.as Y.as Y'.as).app n (𝟙 X, g)
  whiskerRight {X X'} f Y := (h.tensorHom X.as X'.as Y.as Y.as).app n (f, 𝟙 Y)
  associator X Y Z := (ofCategory h n).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (ofCategory h n).mapIso (λ_ X.as)
  rightUnitor X := (ofCategory h n).mapIso (ρ_ X.as)

/-- Degenerate simplices are multiplied like morphisms. -/
theorem ofCategory_map_tensorHom {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (ofCategory h n).map (f ⊗ₘ g) = (ofCategory h n).map f ⊗ₘ (ofCategory h n).map g :=
  app_eq (h.eHomEquiv_tensorHom f g) PUnit.unit

section Axioms

variable {X X' X'' Y Y' Y'' Z Z' : LevelCat h n}

theorem comp_tensorHom_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (f ≫ f') ⊗ₘ (g ≫ g') = (f ⊗ₘ g) ≫ (f' ⊗ₘ g') := by
  exact app_eq (h.tensorHom_comp X.as X'.as X''.as Y.as Y'.as Y''.as) ((f, f'), (g, g'))

theorem associator_nat (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ k) ≫ (MonoidalCategoryStruct.associator X' Y' Z').hom =
      (MonoidalCategoryStruct.associator X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ k)) := by
  exact app_eq (h.associator_naturality X.as X'.as Y.as Y'.as Z.as Z'.as) ((f, g), k)

theorem leftUnitor_nat (f : X ⟶ X') :
    (𝟙 (MonoidalCategoryStruct.tensorUnit (LevelCat h n)) ⊗ₘ f) ≫
      (MonoidalCategoryStruct.leftUnitor X').hom = (MonoidalCategoryStruct.leftUnitor X).hom ≫ f :=
  app_eq (h.leftUnitor_naturality X.as X'.as) f

theorem rightUnitor_nat (f : X ⟶ X') :
    (f ⊗ₘ 𝟙 (MonoidalCategoryStruct.tensorUnit (LevelCat h n))) ≫
      (MonoidalCategoryStruct.rightUnitor X').hom =
        (MonoidalCategoryStruct.rightUnitor X).hom ≫ f :=
  app_eq (h.rightUnitor_naturality X.as X'.as) f

theorem id_tensorHom_id_aux (X Y : LevelCat h n) :
    (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 (MonoidalCategoryStruct.tensorObj X Y) := by
  have e := ofCategory_map_tensorHom (h := h) (n := n) (𝟙 X.as) (𝟙 Y.as)
  rw [id_tensorHom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at e
  exact e.symm

theorem pentagon_aux (W X Y Z : LevelCat h n) :
    ((MonoidalCategoryStruct.associator W X Y).hom ⊗ₘ 𝟙 Z) ≫
      (MonoidalCategoryStruct.associator W (MonoidalCategoryStruct.tensorObj X Y) Z).hom ≫
      (𝟙 W ⊗ₘ (MonoidalCategoryStruct.associator X Y Z).hom) =
      (MonoidalCategoryStruct.associator (MonoidalCategoryStruct.tensorObj W X) Y Z).hom ≫
      (MonoidalCategoryStruct.associator W X (MonoidalCategoryStruct.tensorObj Y Z)).hom := by
  have e := congrArg (ofCategory h n).map (MonoidalCategory.pentagon W.as X.as Y.as Z.as)
  rw [← tensorHom_id, ← id_tensorHom, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    ofCategory_map_tensorHom, ofCategory_map_tensorHom, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at e
  exact e

theorem triangle_aux (X Y : LevelCat h n) :
    (MonoidalCategoryStruct.associator X (MonoidalCategoryStruct.tensorUnit (LevelCat h n)) Y).hom ≫
      (𝟙 X ⊗ₘ (MonoidalCategoryStruct.leftUnitor Y).hom) =
      (MonoidalCategoryStruct.rightUnitor X).hom ⊗ₘ 𝟙 Y := by
  have e := congrArg (ofCategory h n).map (MonoidalCategory.triangle X.as Y.as)
  rw [← tensorHom_id, ← id_tensorHom, Functor.map_comp,
    ofCategory_map_tensorHom, ofCategory_map_tensorHom, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at e
  exact e

end Axioms

instance : MonoidalCategory (LevelCat h n) :=
  .ofTensorHom
    (id_tensorHom_id := id_tensorHom_id_aux)
    (tensorHom_comp_tensorHom := fun f g f' g' => (comp_tensorHom_comp f f' g g').symm)
    (associator_naturality := associator_nat)
    (leftUnitor_naturality := leftUnitor_nat)
    (rightUnitor_naturality := rightUnitor_nat)
    (pentagon := pentagon_aux)
    (triangle := triangle_aux)

/-- Degenerate simplices are multiplied with identities like morphisms. -/
theorem ofCategory_map_whiskerLeft (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (ofCategory h n).map (X ◁ g) = of X ◁ (ofCategory h n).map g := by
  rw [← id_tensorHom, ofCategory_map_tensorHom, CategoryTheory.Functor.map_id]
  exact id_tensorHom _ _

/-- Degenerate simplices are multiplied with identities like morphisms. -/
theorem ofCategory_map_whiskerRight {X X' : C} (f : X ⟶ X') (Y : C) :
    (ofCategory h n).map (f ▷ Y) = (ofCategory h n).map f ▷ of Y := by
  rw [← tensorHom_id, ofCategory_map_tensorHom, CategoryTheory.Functor.map_id]
  exact tensorHom_id _ _

section Lists

variable {ι κ : Type*} {X Y Z : ι → C}

/-- The ordered tensor product of a family of simplices of mapping spaces. -/
def listMap (φ : ∀ i, (of (X i) : LevelCat h n) ⟶ of (Y i)) :
    ∀ l : List ι, (of (listTensor X l) : LevelCat h n) ⟶ of (listTensor Y l)
  | [] => 𝟙 (𝟙_ (LevelCat h n))
  | i :: l => φ i ⊗ₘ listMap φ l

/-- The ordered tensor product of composites is the composite of the ordered tensor products. -/
theorem listMap_comp (φ : ∀ i, (of (X i) : LevelCat h n) ⟶ of (Y i))
    (ψ : ∀ i, (of (Y i) : LevelCat h n) ⟶ of (Z i)) (l : List ι) :
    listMap (fun i => φ i ≫ ψ i) l = listMap φ l ≫ listMap ψ l := by
  induction l with
  | nil => exact (Category.comp_id _).symm
  | cons i l ih =>
    exact (congrArg ((φ i ≫ ψ i) ⊗ₘ ·) ih).trans (comp_tensorHom_comp _ _ _ _)

/-- Degenerate simplices are multiplied like morphisms. -/
theorem ofCategory_map_listTensorMap (φ : ∀ i, X i ⟶ Y i) (l : List ι) :
    (ofCategory h n).map (listTensorMap φ l) = listMap (fun i => (ofCategory h n).map (φ i)) l := by
  induction l with
  | nil => exact (ofCategory h n).map_id (𝟙_ C)
  | cons i l ih =>
    exact (ofCategory_map_tensorHom (φ i) (listTensorMap φ l)).trans (congrArg (_ ⊗ₘ ·) ih)

/-- The comparison with a concatenation is natural for simplices. -/
theorem listMap_appendIso (φ : ∀ i, (of (X i) : LevelCat h n) ⟶ of (Y i)) (l m : List ι) :
    (listMap φ l ⊗ₘ listMap φ m) ≫ (ofCategory h n).map (appendIso Y l m).hom =
      (ofCategory h n).map (appendIso X l m).hom ≫ listMap φ (l ++ m) := by
  induction l with
  | nil =>
    have h {A B : LevelCat h n} (f : A ⟶ B) :
        (𝟙 (𝟙_ (LevelCat h n)) ⊗ₘ f) ≫ (λ_ B).hom = (λ_ A).hom ≫ f := by simp
    exact h _
  | cons i l ih =>
    have h' {A A' L L' M M' N N' : LevelCat h n} (f : A ⟶ A') {g : L ⟶ L'} {k : M ⟶ M'}
        {q : L' ⊗ M' ⟶ N'} {p : L ⊗ M ⟶ N} {r : N ⟶ N'} (h : (g ⊗ₘ k) ≫ q = p ≫ r) :
        ((f ⊗ₘ g) ⊗ₘ k) ≫ (α_ A' L' M').hom ≫ A' ◁ q =
          ((α_ A L M).hom ≫ A ◁ p) ≫ (f ⊗ₘ r) := by
      rw [associator_naturality_assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, h,
        Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have e (X : ι → C) : (ofCategory h n).map (appendIso X (i :: l) m).hom =
        (α_ (of (X i)) (of (listTensor X l)) (of (listTensor X m))).hom ≫
          of (X i) ◁ (ofCategory h n).map (appendIso X l m).hom :=
      ((ofCategory h n).map_comp _ _).trans (congrArg (_ ≫ ·) (ofCategory_map_whiskerLeft _ _))
    exact (congrArg (_ ≫ ·) (e Y)).trans ((h' (φ i) ih).trans (congrArg (· ≫ _) (e X).symm))

/-- The comparison with a concatenation of many lists is natural for simplices. -/
theorem listMap_listPres (φ : ∀ i, (of (X i) : LevelCat h n) ⟶ of (Y i)) (L : κ → List ι)
    (m : List κ) :
    listMap (fun j => listMap φ (L j)) m ≫
        (ofCategory h n).map (listPres (fun j => Iso.refl (listTensor Y (L j))) m).hom =
      (ofCategory h n).map (listPres (fun j => Iso.refl (listTensor X (L j))) m).hom ≫
        listMap φ (m.flatMap L) := by
  induction m with
  | nil => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | cons j m ih =>
    have h' {A A' B B' D D' N N' : LevelCat h n} {f : A ⟶ A'} {g : B ⟶ B'} {p : B ⟶ D}
        {p' : B' ⟶ D'} {k : D ⟶ D'} {q : A ⊗ D ⟶ N} {q' : A' ⊗ D' ⟶ N'} {r : N ⟶ N'}
        (h : g ≫ p' = p ≫ k) (h' : (f ⊗ₘ k) ≫ q' = q ≫ r) :
        (f ⊗ₘ g) ≫ (𝟙 A' ⊗ₘ p') ≫ q' = ((𝟙 A ⊗ₘ p) ≫ q) ≫ r := by
      rw [tensorHom_comp_tensorHom_assoc, h, Category.assoc, ← h', tensorHom_comp_tensorHom_assoc,
        Category.id_comp, Category.comp_id]
    have e (X : ι → C) :
        (ofCategory h n).map (listPres (fun j => Iso.refl (listTensor X (L j))) (j :: m)).hom =
          (𝟙 (of (listTensor X (L j))) ⊗ₘ
            (ofCategory h n).map (listPres (fun j => Iso.refl (listTensor X (L j))) m).hom) ≫
          (ofCategory h n).map (appendIso X (L j) (m.flatMap L)).hom := by
      refine ((ofCategory h n).map_comp _ _).trans (congrArg (· ≫ _) ?_)
      exact (ofCategory_map_tensorHom _ _).trans (congrArg (· ⊗ₘ _) ((ofCategory h n).map_id _))
    exact (congrArg (_ ≫ ·) (e Y)).trans
      ((h' ih (listMap_appendIso φ _ _)).trans (congrArg (· ≫ _) (e X).symm))

/-- Regrouping is natural for simplices. -/
theorem listMap_regroup (φ : ∀ i, (of (X i) : LevelCat h n) ⟶ of (Y i)) (L : κ → List ι)
    (m : List κ) :
    listMap φ (m.flatMap L) ≫ (ofCategory h n).map (PlanarCoherence.regroup Y L m).hom =
      (ofCategory h n).map (PlanarCoherence.regroup X L m).hom ≫
        listMap (fun j => listMap φ (L j)) m := by
  have h' {A B A' B' : LevelCat h n} (i : A ≅ B) (i' : A' ≅ B') {f : A ⟶ A'} {g : B ⟶ B'}
      (h : g ≫ i'.inv = i.inv ≫ f) : f ≫ i'.hom = i.hom ≫ g := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h' ((ofCategory h n).mapIso (PlanarCoherence.regroup X L m))
    ((ofCategory h n).mapIso (PlanarCoherence.regroup Y L m)) (listMap_listPres φ L m)

/-- Naming the factors in another way is natural for simplices. -/
theorem listMap_mapIso (φ : ∀ i, (of (X i) : LevelCat h n) ⟶ of (Y i)) (g : κ → ι) (l : List κ) :
    listMap φ (l.map g) ≫ (ofCategory h n).map (mapIso Y g l).hom =
      (ofCategory h n).map (mapIso X g l).hom ≫ listMap (fun j => φ (g j)) l := by
  induction l with
  | nil => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | cons j l ih =>
    have h' {A A' L L' M M' : LevelCat h n} (f : A ⟶ A') {p : L ⟶ L'} {q : M ⟶ M'} {g : L ⟶ M}
        {g' : L' ⟶ M'} (h : g ≫ q = p ≫ g') : (f ⊗ₘ g) ≫ A' ◁ q = A ◁ p ≫ (f ⊗ₘ g') := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
        Category.id_comp, Category.comp_id]
    exact (congrArg (_ ≫ ·) (ofCategory_map_whiskerLeft _ _)).trans
      ((h' _ ih).trans (congrArg (· ≫ _) (ofCategory_map_whiskerLeft _ _).symm))

end Lists

section Operators

variable {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)

/-- An operator of the simplicial structure, on the simplices of a mapping space. -/
def restrict {X Y : C} (f : (of X : LevelCat h n) ⟶ of Y) : (of X : LevelCat h m) ⟶ of Y :=
  (sHom X Y).map θ f

/-- The operators of the simplicial structure keep composites. -/
theorem restrict_comp {X Y Z : C} (f : (of X : LevelCat h n) ⟶ of Y)
    (g : (of Y : LevelCat h n) ⟶ of Z) : restrict θ (f ≫ g) = restrict θ f ≫ restrict θ g :=
  ((eComp SSet.{v} X Y Z).naturality_apply θ _).symm

/-- The operators of the simplicial structure keep tensor products. -/
theorem restrict_tensorHom {X X' Y Y' : C} (f : (of X : LevelCat h n) ⟶ of X')
    (g : (of Y : LevelCat h n) ⟶ of Y') :
    restrict θ (X := X ⊗ Y) (Y := X' ⊗ Y') (f ⊗ₘ g) = restrict θ f ⊗ₘ restrict θ g :=
  ((h.tensorHom X X' Y Y').naturality_apply θ _).symm

/-- The operators of the simplicial structure keep degenerate simplices. -/
theorem restrict_ofCategory_map {X Y : C} (f : X ⟶ Y) :
    restrict θ ((ofCategory h n).map f) = (ofCategory h m).map f :=
  ((eHomEquiv SSet.{v} f).naturality_apply θ PUnit.unit).symm

/-- The operators of the simplicial structure keep ordered tensor products. -/
theorem restrict_listMap {ι : Type*} {X Y : ι → C} (φ : ∀ i, (of (X i) : LevelCat h n) ⟶ of (Y i))
    (l : List ι) : restrict θ (listMap φ l) = listMap (fun i => restrict θ (φ i)) l := by
  induction l with
  | nil => exact ((congrArg (restrict θ) ((ofCategory h n).map_id (𝟙_ C)).symm).trans
      (restrict_ofCategory_map θ (𝟙 (𝟙_ C)))).trans ((ofCategory h m).map_id (𝟙_ C))
  | cons i l ih => exact (restrict_tensorHom θ _ _).trans (congrArg (_ ⊗ₘ ·) ih)

end Operators

end LevelCat

end ComplementaryLemmas
