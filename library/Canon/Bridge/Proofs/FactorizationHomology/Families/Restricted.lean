/-
Coherent morphisms of families on a class of morphisms of families of objects and their paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Shrink
import Canon.Bridge.Proofs.FactorizationHomology.Families.Wide

/-!
# Coherent data on a class of morphisms of families

For marked surfaces only the morphisms that cover the marked points have values.  Coherent data
on such a class of morphisms still give a functor on disk families and a map to presentable
linear categories, on the simplicial sets all of whose edges are in the class.

* `FamPseudoOn`: coherent data on the morphisms of a class.
* `FamPseudoOn.diskFunctor`: the functor on the families.
* `FamPseudoOn.toMap`: the map to presentable linear categories.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable (k : Type w) [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- All members of the family have the property. -/
abbrev FamClass.HasMembers (Q : FamClass U hC) (P : C → Prop) (X : Q.Wide) : Prop :=
  ∀ i, P (X.fam.2 i)

/-- The families all of whose members have the property, with the morphisms of the class. -/
abbrev FamClass.In (Q : FamClass U hC) (P : C → Prop) : Type (w + 2) :=
  {X : Q.Wide // Q.HasMembers P X}

set_option linter.checkUnivs false in
/-- Presentable linear categories for the objects with a property, morphisms of their families
for the morphisms of a class and their classes of paths, with coherent comparisons. -/
structure FamPseudoOn (Q : FamClass U hC) (P : C → Prop) where
  /-- The category of an object. -/
  value : ∀ M : C, P M → Pr.{w, w, w+1} k
  /-- The morphisms and the isomorphisms of classes of paths. -/
  val : ∀ X Y : Q.In P, FundamentalGroupoid (X.1 ⟶ Y.1) ⥤
    ((PrOp.Fam.of fun i => value (X.1.fam.2 i) (X.2 i)) ⟶
      (PrOp.Fam.of fun i => value (Y.1.fam.2 i) (Y.2 i)))
  index_val : ∀ {X Y : Q.In P} (f : X.1 ⟶ Y.1),
    PrOp.Fam.Hom.index ((val X Y).obj ⟨f⟩) = OperadicNerve.Fam.Hom.index f.1
  val_id : ∀ X : Q.In P, (val X X).obj ⟨𝟙 X.1⟩ = 𝟙 _
  /-- The comparison for a composite. -/
  comp : ∀ {X Y Z : Q.In P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1),
    (val X Z).obj ⟨f ≫ g⟩ ⟶ (val X Y).obj ⟨f⟩ ≫ (val Y Z).obj ⟨g⟩
  comp_natural : ∀ {X Y Z : Q.In P} {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g')
    (x : (PrOp.Fam.of fun i => value (X.1.fam.2 i) (X.2 i)).total),
    cellApp ((val X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g'⟩)
        (homClassComp Q.continuous_comp α β)) x ≫ cellApp (comp f' g') x =
      cellApp (comp f g) x ≫
        (PrOp.Fam.Hom.functor ((val Y Z).obj ⟨g⟩)).map
          (cellApp ((val X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) α) x) ≫
        cellApp ((val Y Z).map (X := ⟨g⟩) (Y := ⟨g'⟩) β)
          ((PrOp.Fam.Hom.functor ((val X Y).obj ⟨f'⟩)).obj x)
  comp_assoc : ∀ {X Y Z T : Q.In P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (h : Z.1 ⟶ T.1)
    (x : (PrOp.Fam.of fun i => value (X.1.fam.2 i) (X.2 i)).total),
    cellApp (comp (f ≫ g) h) x ≫
        (PrOp.Fam.Hom.functor ((val Z T).obj ⟨h⟩)).map (cellApp (comp f g) x) =
      eqToHom (by rw [Category.assoc]) ≫ cellApp (comp f (g ≫ h)) x ≫
        cellApp (comp g h) ((PrOp.Fam.Hom.functor ((val X Y).obj ⟨f⟩)).obj x)
  comp_id_left : ∀ {X Y : Q.In P} (g : X.1 ⟶ Y.1),
    comp (𝟙 X.1) g = eqToHom (by rw [val_id, Category.id_comp, Category.id_comp])
  comp_id_right : ∀ {X Y : Q.In P} (f : X.1 ⟶ Y.1),
    comp f (𝟙 Y.1) = eqToHom (by rw [val_id, Category.comp_id, Category.comp_id])

variable {k} {Q : FamClass U hC} {P : C → Prop} (V : FamPseudoOn k Q P)

namespace FamPseudoOn

/-- The family of categories of a family of objects. -/
abbrev obj (X : Q.In P) : PrOp.Fam.{w} k :=
  PrOp.Fam.of fun i => V.value (X.1.fam.2 i) (X.2 i)

theorem val_congr {X Y : Q.In P} {f g : X.1 ⟶ Y.1} (h : f = g) :
    (V.val X Y).obj ⟨f⟩ = (V.val X Y).obj ⟨g⟩ :=
  h ▸ rfl

theorem val_map_cast {X Y : Q.In P} {f g f' g' : X.1 ⟶ Y.1}
    (c : Path.Homotopic.Quotient f g) (hf : f' = f) (hg : g' = g) :
    (V.val X Y).map (X := ⟨f'⟩) (Y := ⟨g'⟩) (c.cast hf hg) =
      eqToHom (by rw [hf]) ≫ (V.val X Y).map (X := ⟨f⟩) (Y := ⟨g⟩) c ≫ eqToHom (by rw [hg]) := by
  subst hf hg
  simp

theorem val_map_refl {X Y : Q.In P} (f : X.1 ⟶ Y.1) :
    (V.val X Y).map (X := ⟨f⟩) (Y := ⟨f⟩) (Path.Homotopic.Quotient.refl f) = 𝟙 _ :=
  (V.val X Y).map_id ⟨f⟩

theorem val_map_trans {X Y : Q.In P} {f g h : X.1 ⟶ Y.1}
    (α : Path.Homotopic.Quotient f g) (β : Path.Homotopic.Quotient g h) :
    (V.val X Y).map (X := ⟨f⟩) (Y := ⟨h⟩) (α.trans β) =
      (V.val X Y).map (X := ⟨f⟩) (Y := ⟨g⟩) α ≫ (V.val X Y).map (X := ⟨g⟩) (Y := ⟨h⟩) β :=
  (V.val X Y).map_comp (X := ⟨f⟩) (Y := ⟨g⟩) (Z := ⟨h⟩) α β

theorem comp_natural_left {X Y Z : Q.In P} {f f' : X.1 ⟶ Y.1}
    (α : Path.Homotopic.Quotient f f') (g : Y.1 ⟶ Z.1) (x : (V.obj X).total) :
    cellApp ((V.val X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g⟩)
        (homClassComp Q.continuous_comp α (.refl g))) x ≫ cellApp (V.comp f' g) x =
      cellApp (V.comp f g) x ≫ (PrOp.Fam.Hom.functor ((V.val Y Z).obj ⟨g⟩)).map
        (cellApp ((V.val X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) α) x) := by
  have key := V.comp_natural α (.refl g) x
  rw [val_map_refl, cellApp_id] at key
  exact key.trans (congrArg (_ ≫ ·) (Category.comp_id _))

theorem comp_natural_right {X Y Z : Q.In P} (f : X.1 ⟶ Y.1) {g g' : Y.1 ⟶ Z.1}
    (β : Path.Homotopic.Quotient g g') (x : (V.obj X).total) :
    cellApp ((V.val X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f ≫ g'⟩)
        (homClassComp Q.continuous_comp (.refl f) β)) x ≫ cellApp (V.comp f g') x =
      cellApp (V.comp f g) x ≫ cellApp ((V.val Y Z).map (X := ⟨g⟩) (Y := ⟨g'⟩) β)
        ((PrOp.Fam.Hom.functor ((V.val X Y).obj ⟨f⟩)).obj x) := by
  have key := V.comp_natural (.refl f) β x
  rw [val_map_refl, cellApp_id] at key
  exact key.trans (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) ((PrOp.Fam.Hom.functor _).map_id _)).trans (Category.id_comp _)))

theorem comp_id_left_app {X Y : Q.In P} (g : X.1 ⟶ Y.1) (x : (V.obj X).total) :
    cellApp (V.comp (𝟙 X.1) g) x = eqToHom (by rw [V.val_id, Category.id_comp, Category.id_comp]) := by
  rw [V.comp_id_left, cellApp_eqToHom]

theorem comp_id_right_app {X Y : Q.In P} (f : X.1 ⟶ Y.1) (x : (V.obj X).total) :
    cellApp (V.comp f (𝟙 Y.1)) x = eqToHom (by rw [V.val_id, Category.comp_id, Category.comp_id]) := by
  rw [V.comp_id_right, cellApp_eqToHom]

/-- The data as a functor on the families of objects with the property. -/
def diskFunctor : DiskFunctor.{w, w + 1} (C := Q.Wide) Q.continuous_comp (Q.HasMembers P) where
  obj X := Cat.of (V.obj X).total
  map X Y := V.val X Y ⋙ FamPseudo.toFunctors _ _
  mapId X := eqToIso (congrArg PrOp.Fam.Hom.functor (V.val_id X))
  mapComp f g h w := eqToIso (congrArg PrOp.Fam.Hom.functor (V.val_congr w.symm)) ≪≫
    (V.comp f g).1
  mapComp_left {X Y Z f f'} α g {h h'} w w' x := by
    subst w w'
    exact FamPseudo.comp_conj _ (V.comp_natural_left (Path.Homotopic.Quotient.mk α) g x)
  mapComp_right {X Y Z} f {g g'} β {h h'} w w' x := by
    subst w w'
    exact FamPseudo.comp_conj _ (V.comp_natural_right f (Path.Homotopic.Quotient.mk β) x)
  mapComp_assoc {X Y Z T} f g h fg gh e h₁ h₂ h₃ h₄ x := by
    subst h₁ h₂ h₃
    exact FamPseudo.assoc_conj (PrOp.Fam.Hom.functor ((V.val Z T).obj ⟨h⟩))
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_congr h₄.symm)) x)
      (V.comp_assoc f g h x)
  mapId_comp {X Y} g x :=
    FamPseudo.unit_conj (PrOp.Fam.Hom.functor ((V.val X Y).obj ⟨g⟩))
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_congr (Category.id_comp g).symm)) x)
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_id X)) x)
      (V.comp_id_left_app g x)
  mapComp_id {X Y} f x :=
    FamPseudo.unit_conj'
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_congr (Category.comp_id f).symm)) x)
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_id Y)) _) (V.comp_id_right_app f x)

/-! ### Triangles -/

/-- The isomorphism of a triangle of morphisms and a class of paths. -/
def triangleCell {X Y Z : Q.In P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1}
    (c : Path.Homotopic.Quotient e (f ≫ g)) :
    (V.val X Z).obj ⟨e⟩ ⟶ (V.val X Y).obj ⟨f⟩ ≫ (V.val Y Z).obj ⟨g⟩ :=
  (V.val X Z).map (X := ⟨e⟩) (Y := ⟨f ≫ g⟩) c ≫ V.comp f g

theorem triangleCell_unit_left {X Z : Q.In P} {f : X.1 ⟶ X.1} (hf : f = 𝟙 X.1)
    {g e : X.1 ⟶ Z.1} {c : Path.Homotopic.Quotient e (f ≫ g)} (he : e = f ≫ g)
    (hc : c = (Path.Homotopic.Quotient.refl (f ≫ g)).cast he rfl)
    (h' : (V.val X Z).obj ⟨e⟩ = (V.val X X).obj ⟨f⟩ ≫ (V.val X Z).obj ⟨g⟩) :
    V.triangleCell c = eqToHom h' := by
  subst hf hc
  rw [triangleCell, V.val_map_cast, V.val_map_refl, V.comp_id_left]
  simp

theorem triangleCell_unit_right {X Y : Q.In P} {f e : X.1 ⟶ Y.1} {g : Y.1 ⟶ Y.1}
    (hg : g = 𝟙 Y.1) {c : Path.Homotopic.Quotient e (f ≫ g)} (he : e = f ≫ g)
    (hc : c = (Path.Homotopic.Quotient.refl (f ≫ g)).cast he rfl)
    (h' : (V.val X Y).obj ⟨e⟩ = (V.val X Y).obj ⟨f⟩ ≫ (V.val Y Y).obj ⟨g⟩) :
    V.triangleCell c = eqToHom h' := by
  subst hg hc
  rw [triangleCell, V.val_map_cast, V.val_map_refl, V.comp_id_right]
  simp

/-- The equation of four vertices. -/
theorem triangleCell_cocycle {X Y Z T : Q.In P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1}
    {l : Z.1 ⟶ T.1} {fg : X.1 ⟶ Z.1} {gl : Y.1 ⟶ T.1} {e : X.1 ⟶ T.1}
    (c₃ : Path.Homotopic.Quotient fg (f ≫ g)) (c₀ : Path.Homotopic.Quotient gl (g ≫ l))
    (c₁ : Path.Homotopic.Quotient e (fg ≫ l)) (c₂ : Path.Homotopic.Quotient e (f ≫ gl))
    (hc : c₁.trans (homClassComp Q.continuous_comp c₃ (.refl l)) =
      (c₂.trans (homClassComp Q.continuous_comp (.refl f) c₀)).cast rfl (Category.assoc f g l))
    (x : (V.obj X).total) :
    cellApp (V.triangleCell c₁) x ≫
        (PrOp.Fam.Hom.functor ((V.val Z T).obj ⟨l⟩)).map (cellApp (V.triangleCell c₃) x) =
      cellApp (V.triangleCell c₂) x ≫
        cellApp (V.triangleCell c₀) ((PrOp.Fam.Hom.functor ((V.val X Y).obj ⟨f⟩)).obj x) := by
  have h₁ := V.comp_natural c₃ (.refl l) x
  have h₂ := V.comp_natural (.refl f) c₀ x
  rw [val_map_refl, cellApp_id] at h₁ h₂
  replace h₁ := h₁.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  replace h₂ := h₂.trans (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) ((PrOp.Fam.Hom.functor _).map_id _)).trans (Category.id_comp _)))
  have hq := congrArg (fun q => cellApp ((V.val X T).map (X := ⟨e⟩) q) x) hc
  simp only [val_map_trans, val_map_cast, cellApp_comp, cellApp_eqToHom, eqToHom_refl,
    Category.id_comp] at hq
  exact FamPseudo.cocycle_square (PrOp.Fam.Hom.functor ((V.val Z T).obj ⟨l⟩)) h₁ h₂ hq
    (V.comp_assoc f g l x)

theorem tri_congr {X Y Z : Q.In P} {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1}
    {e e' : X.1 ⟶ Z.1} (hf : f = f') (hg : g = g') (he : e = e')
    {c : Path.Homotopic.Quotient e (f ≫ g)} {c' : Path.Homotopic.Quotient e' (f' ≫ g')}
    (hc : c = c'.cast he (congrArg₂ (· ≫ ·) hf hg)) :
    (⟨_, _, _, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨e⟩,
        V.triangleCell c⟩ : Tri k) =
      ⟨_, _, _, (V.val X Y).obj ⟨f'⟩, (V.val Y Z).obj ⟨g'⟩, (V.val X Z).obj ⟨e'⟩,
        V.triangleCell c'⟩ := by
  subst hf hg he
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hc
  subst hc
  rfl

/-! ### Simplices -/

open FamClass

variable {J : Type (w + 1)} [LinearOrder J]
  (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam U hC))
  (hS : ∀ i l, P ((S.obj i).2 l))
  (hE : ∀ {i j : J} (h : i ≤ j), Q.mem (pointHom S (CoherentNerve.edgePath i j h)))

include hS in
/-- The family of a vertex, with the property. -/
abbrev vertexFam (i : J) : Q.In P :=
  ⟨⟨S.obj ⟨i⟩⟩, hS ⟨i⟩⟩

include hE in
/-- The morphism of an edge, in the class. -/
abbrev edgeHom {i j : J} (h : i ≤ j) : (vertexFam (Q := Q) S hS i).1 ⟶ (vertexFam S hS j).1 :=
  ⟨pointHom S (CoherentNerve.edgePath i j h), hE h⟩

theorem edgeHom_refl (i : J) : edgeHom S hS hE (le_refl i) = 𝟙 (vertexFam S hS i).1 :=
  wide_ext (FamPseudo.pointHom_edgePath_self S i)

/-- The class of paths of a triangle, in the class of morphisms. -/
def triangleClass {i j l : J} (h : i ≤ j) (h' : j ≤ l) :
    Path.Homotopic.Quotient (edgeHom S hS hE (h.trans h'))
      (edgeHom S hS hE h ≫ edgeHom S hS hE h') :=
  liftClass (FamPseudo.triangleClass S h h')

theorem triangleClass_of_eq {i j l : J} (h : i ≤ j) (h' : j ≤ l)
    (e : CoherentNerve.edgePath i l (h.trans h') =
      CoherentNerve.edgePath i j h ≫ CoherentNerve.edgePath j l h')
    (e' : edgeHom S hS hE (h.trans h') = edgeHom S hS hE h ≫ edgeHom S hS hE h') :
    triangleClass S hS hE h h' = (Path.Homotopic.Quotient.refl _).cast e' rfl :=
  class_ext ((valClass_liftClass _).trans ((FamPseudo.triangleClass_of_eq S h h' e
    (congrArg Subtype.val e')).trans (by rw [valClass_cast, valClass_refl]; rfl)))

theorem triangleClass_cocycle {i j l m : J} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) :
    (triangleClass S hS hE (h₁.trans h₂) h₃).trans
        (homClassComp Q.continuous_comp (triangleClass S hS hE h₁ h₂) (.refl _)) =
      ((triangleClass S hS hE h₁ (h₂.trans h₃)).trans
        (homClassComp Q.continuous_comp (.refl _) (triangleClass S hS hE h₂ h₃))).cast rfl
          (Category.assoc _ _ _) := by
  refine class_ext ?_
  simp only [valClass_trans, valClass_homClassComp, valClass_cast, valClass_refl, triangleClass,
    valClass_liftClass]
  exact FamPseudo.triangleClass_cocycle S h₁ h₂ h₃

/-- The diagram of a simplex of families with the property whose edges are in the class. -/
@[implicit_reducible] def orderData : OrderData k J where
  obj i := V.obj (vertexFam S hS i)
  map {i j} h := (V.val (vertexFam S hS i) (vertexFam S hS j)).obj ⟨edgeHom S hS hE h⟩
  cell {i j l} h h' := V.triangleCell (Y := vertexFam S hS j) (triangleClass S hS hE h h')
  map_refl i := (congrArg (fun f => (V.val (vertexFam S hS i) (vertexFam S hS i)).obj ⟨f⟩)
    (edgeHom_refl S hS hE i)).trans (V.val_id _)
  cell_refl_left {i j} h := by
    have hp : CoherentNerve.edgePath i j h =
        CoherentNerve.edgePath i i le_rfl ≫ CoherentNerve.edgePath i j h := by
      rw [CoherentNerve.edgePath_self, Category.id_comp]
    have he : edgeHom S hS hE h = edgeHom S hS hE (le_refl i) ≫ edgeHom S hS hE h := by
      rw [edgeHom_refl, Category.id_comp]
    exact V.triangleCell_unit_left (X := vertexFam S hS i) (edgeHom_refl S hS hE i) he
      (triangleClass_of_eq S hS hE (le_refl i) h hp he) _
  cell_refl_right {i j} h := by
    have hp : CoherentNerve.edgePath i j h =
        CoherentNerve.edgePath i j h ≫ CoherentNerve.edgePath j j le_rfl := by
      rw [CoherentNerve.edgePath_self, Category.comp_id]
    have he : edgeHom S hS hE h = edgeHom S hS hE h ≫ edgeHom S hS hE (le_refl j) := by
      rw [edgeHom_refl, Category.comp_id]
    exact V.triangleCell_unit_right (Y := vertexFam S hS j) (edgeHom_refl S hS hE j) he
      (triangleClass_of_eq S hS hE h (le_refl j) hp he) _
  cocycle {i j l m} h₁ h₂ h₃ x :=
    V.triangleCell_cocycle (Y := vertexFam S hS j) (Z := vertexFam S hS l)
      (T := vertexFam S hS m) (triangleClass S hS hE h₁ h₂) (triangleClass S hS hE h₂ h₃)
      (triangleClass S hS hE (h₁.trans h₂) h₃) (triangleClass S hS hE h₁ (h₂.trans h₃))
      (triangleClass_cocycle S hS hE h₁ h₂ h₃) x

/-- The diagrams of equal functors are equal. -/
theorem orderData_congr {S' : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J)
    (OperadicNerve.Fam U hC)} (hS' : ∀ i l, P ((S'.obj i).2 l))
    (hE' : ∀ {i j : J} (h : i ≤ j), Q.mem (pointHom S' (CoherentNerve.edgePath i j h)))
    (h : S = S') : V.orderData S hS hE = V.orderData S' hS' hE' := by
  subst h
  rfl

variable {J' : Type (w + 1)} [LinearOrder J'] (f : J' →o J)

include hE in
theorem mem_edge_comap {i j : J'} (h : i ≤ j) :
    Q.mem (pointHom ((SimplicialThickening.functor f).comp SSet S)
      (CoherentNerve.edgePath i j h)) :=
  (FamPseudo.pointHom_edgePath_comap S f h).symm ▸ hE (f.monotone h)

/-- The diagrams are compatible with monotone maps. -/
theorem orderData_comap :
    V.orderData ((SimplicialThickening.functor f).comp SSet S) (fun i l => hS ⟨f i.as⟩ l)
        (mem_edge_comap S hE f) = (V.orderData S hS hE).comap f :=
  OrderData.ext_of_tri fun i j l h h' =>
    V.tri_congr (X := vertexFam S hS (f i)) (Y := vertexFam S hS (f j))
      (Z := vertexFam S hS (f l)) (wide_ext (FamPseudo.pointHom_edgePath_comap S f h))
      (wide_ext (FamPseudo.pointHom_edgePath_comap S f h'))
      (wide_ext (FamPseudo.pointHom_edgePath_comap S f (h.trans h')))
      (class_ext (by
        refine Eq.trans ?_ (valClass_cast (X := (vertexFam S hS (f i)).1)
          (Y := (vertexFam S hS (f l)).1)
          (triangleClass S hS hE (f.monotone h) (f.monotone h'))
          (wide_ext (FamPseudo.pointHom_edgePath_comap S f (h.trans h')))
          (congrArg₂ (· ≫ ·) (wide_ext (FamPseudo.pointHom_edgePath_comap S f h))
            (wide_ext (FamPseudo.pointHom_edgePath_comap S f h')))).symm
        refine (valClass_liftClass _).trans ((FamPseudo.triangleClass_comap S f h h').trans ?_)
        congr 1))

/-! ### The map -/

variable {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P ((OperadicNerve.family (j.app _ v)).2 l))
  (hjE : ∀ e : K _⦋1⦌, Q.mem ((CoherentNerve.underlying (j.app _ e)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))

include hjE in
theorem mem_edge_simplex {n : ℕ} (σ : K _⦋n⦌) {a b : ULift.{w + 1} (Fin (n + 1))} (h : a ≤ b) :
    Q.mem (pointHom (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin (n + 1)))) (OperadicNerve.Fam U hC) from
        j.app _ σ) (CoherentNerve.edgePath a b h)) := by
  let S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin (n + 1))))
    (OperadicNerve.Fam U hC) := j.app _ σ
  let g : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe a.down b.down h
  have hg : ∀ T, T = (SimplicialThickening.functor g.toOrderHom.uliftMap).comp SSet S →
      Q.mem (pointHom T (CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 2)) ⟨1⟩
        (Fin.zero_le (1 : Fin 2)))) → Q.mem (pointHom S (CoherentNerve.edgePath a b h)) := by
    rintro T rfl hT
    exact (FamPseudo.pointHom_edgePath_comap S g.toOrderHom.uliftMap
      (Fin.zero_le (1 : Fin 2) : (⟨0⟩ : ULift.{w + 1} (Fin 2)) ≤ ⟨1⟩)) ▸ hT
  exact hg _ (NatTrans.naturality_apply j g.op σ) (hjE (K.map g.op σ))

/-- The diagram of a simplex of the simplicial set. -/
@[implicit_reducible] def simplexData {n : ℕ} (σ : K _⦋n⦌) :
    OrderData k (ULift.{w + 1} (Fin (n + 1))) :=
  V.orderData (j.app _ σ) (FamPseudo.mem_simplex j hj σ) (mem_edge_simplex j hjE σ)

theorem simplexData_map {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) :
    V.simplexData j hj hjE (K.map g.op σ) =
      (V.simplexData j hj hjE σ).comap g.toOrderHom.uliftMap :=
  (V.orderData_congr _ _ _ _ _ (NatTrans.naturality_apply j g.op σ)).trans
    (V.orderData_comap (j.app _ σ) (FamPseudo.mem_simplex j hj σ) (mem_edge_simplex j hjE σ)
      g.toOrderHom.uliftMap)

/-- The map to presentable linear categories. -/
def toMap : K ⟶ PrOp.{w} k where
  app d := ↾fun σ => OrderData.toFunctor (V.simplexData j hj hjE (n := d.unop.len) σ)
  naturality d d' g := by
    ext σ
    exact (congrArg OrderData.toFunctor (V.simplexData_map j hj hjE g.unop σ)).trans
      (OrderData.toFunctor_comap _ _)

/-- The map is over pointed finite sets. -/
theorem toMap_proj : V.toMap j hj hjE ≫ PrOp.proj k = j ≫ OperadicNerve.proj U hC := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i i' f => ?_
  refine Eq.trans ?_ (Eq.trans (Category.id_comp _) (Category.comp_id _)).symm
  exact (congrArg (PrOp.Fam.indexFunctor k).map (CellMap.underlying_toFunctor_map
    (V.simplexData j hj hjE (n := d.unop.len) σ) (i := ULift.up i) (j := ULift.up i')
      (show i ≤ i' from leOfHom f))).trans (funext fun x => congrFun (V.index_val _) x)

end FamPseudoOn

end FactorizationHomology.Bridge

end
