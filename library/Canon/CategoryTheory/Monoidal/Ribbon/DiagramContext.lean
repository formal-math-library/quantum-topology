/-
Strands beside a diagram cut into layers.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.GraphicalCalculus

/-!
# Strands beside a diagram cut into layers

A diagram cut into layers may be placed beside parallel strands, on its left or on its right:
every layer gets the strands on that side.  The value of the diagram so obtained is the tensor
product of the value of the diagram with the identity of the strands.

## Main definitions

* `CategoryTheory.StringDiagram.leftStrands`: the strands `p` on the left of a diagram.
* `CategoryTheory.StringDiagram.rightStrands`: the strands `q` on the right of a diagram.

## Main results

* `CategoryTheory.StringDiagram.rowAppend_assoc`: the isomorphisms between the object of two
  rows side by side and the tensor product of their objects are associative.
* `CategoryTheory.StringDiagram.value_map_leftStrands`,
  `CategoryTheory.StringDiagram.value_map_rightStrands`: the value of a diagram beside strands.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v u

namespace StringDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P : Type w} {dom cod : P → List C}

/-- The layer `(p', x, q')` with the strands `p` on its left is the layer `(p ++ p', x, q')`. -/
def leftStrandsHom (p : List C) {a b : List C} (l : @Quiver.Hom (Rows dom cod) _ a b) :
    @Quiver.Hom (Rows dom cod) _ (p ++ a) (p ++ b) :=
  ⟨(p ++ l.1.1, l.1.2.1, l.1.2.2),
    by rw [List.append_assoc]; exact congrArg (p ++ ·) l.2.1,
    by rw [List.append_assoc]; exact congrArg (p ++ ·) l.2.2⟩

/-- The layer `(p', x, q')` with the strands `q` on its right is the layer `(p', x, q' ++ q)`. -/
def rightStrandsHom (q : List C) {a b : List C} (l : @Quiver.Hom (Rows dom cod) _ a b) :
    @Quiver.Hom (Rows dom cod) _ (a ++ q) (b ++ q) :=
  ⟨(l.1.1, l.1.2.1, l.1.2.2 ++ q),
    by rw [← List.append_assoc, ← List.append_assoc, List.append_assoc l.1.1]
       exact congrArg (· ++ q) l.2.1,
    by rw [← List.append_assoc, ← List.append_assoc, List.append_assoc l.1.1]
       exact congrArg (· ++ q) l.2.2⟩

/-- The functor that places the parallel strands `p` on the left of a diagram cut into layers:
it sends the row `a` to the row `p ++ a`, and a layer `(p', x, q')` to the layer
`(p ++ p', x, q')`. -/
def leftStrands (p : List C) : Paths (Rows dom cod) ⥤ Paths (Rows dom cod) :=
  Paths.lift
    { obj := fun (a : List C) => (p ++ a : List C)
      map := fun {a b} l => Quiver.Hom.toPath (leftStrandsHom p (a := a) (b := b) l) }

/-- The functor that places the parallel strands `q` on the right of a diagram cut into layers:
it sends the row `a` to the row `a ++ q`, and a layer `(p', x, q')` to the layer
`(p', x, q' ++ q)`. -/
def rightStrands (q : List C) : Paths (Rows dom cod) ⥤ Paths (Rows dom cod) :=
  Paths.lift
    { obj := fun (a : List C) => (a ++ q : List C)
      map := fun {a b} l => Quiver.Hom.toPath (rightStrandsHom q (a := a) (b := b) l) }

/-! ### The object of rows side by side -/

/-- The isomorphism for a row that begins with `X` and a second row, in terms of the
isomorphism for the rest of the row. -/
theorem rowAppend_cons_hom (X : C) (a b : List C) :
    (rowAppend (X :: a) b).hom ≫ (rowAppend [X] a).hom ▷ rowObj b =
      (rowAppend [X] (a ++ b)).hom ≫ X ◁ (rowAppend a b).hom ≫
        (α_ X (rowObj a) (rowObj b)).inv := by
  cases a with
  | nil => simp [rowAppend]
  | cons Y a' => simp [rowAppend]

private theorem nil_assoc {A B D : C} (f : A ⟶ B ⊗ D) :
    f ≫ (λ_ B).inv ▷ D = 𝟙 A ≫ (λ_ A).inv ≫ 𝟙_ C ◁ f ≫ (α_ (𝟙_ C) B D).inv := by
  simp

private theorem assoc_step (X : C) {R B D BD S S' T : C} (u : S ⟶ T ⊗ D) (v : T ⟶ R ⊗ B)
    (e : S ⟶ S') (w : S' ⟶ R ⊗ BD) (z : BD ⟶ B ⊗ D)
    (ih : u ≫ v ▷ D = e ≫ w ≫ R ◁ z ≫ (α_ R B D).inv) :
    (X ◁ u ≫ (α_ X T D).inv) ≫ (X ◁ v ≫ (α_ X R B).inv) ▷ D =
      X ◁ e ≫ (X ◁ w ≫ (α_ X R BD).inv) ≫ (X ⊗ R) ◁ z ≫ (α_ (X ⊗ R) B D).inv := by
  have h := congrArg (fun t => X ◁ t) ih
  simp only [MonoidalCategory.whiskerLeft_comp] at h
  simp only [Category.assoc, comp_whiskerRight, whisker_assoc, Iso.inv_hom_id_assoc,
    tensor_whiskerLeft]
  rw [reassoc_of% h]
  simp

private theorem whiskerLeft_eqToHom_rowObj (X Y : C) {l₁ l₂ : List C} (h : Y :: l₁ = Y :: l₂) :
    X ◁ eqToHom (congrArg rowObj h) = eqToHom (congrArg (fun m => rowObj (X :: m)) h) := by
  cases h
  simp

/-- The isomorphisms between the object of two rows side by side and the tensor product of
their objects are associative. -/
theorem rowAppend_assoc (a b c : List C) :
    (rowAppend (a ++ b) c).hom ≫ (rowAppend a b).hom ▷ rowObj c =
      eqToHom (congrArg rowObj (List.append_assoc a b c)) ≫ (rowAppend a (b ++ c)).hom ≫
        rowObj a ◁ (rowAppend b c).hom ≫ (α_ (rowObj a) (rowObj b) (rowObj c)).inv := by
  induction a with
  | nil => exact nil_assoc _
  | cons X a ih =>
    cases a with
    | nil => exact (rowAppend_cons_hom X b c).trans (Category.id_comp _).symm
    | cons Y a' =>
      refine (assoc_step X _ _ _ _ _ ih).trans ?_
      exact congrArg (· ≫ _) (whiskerLeft_eqToHom_rowObj X Y (List.append_assoc (Y :: a') b c))

/-! ### The value of a diagram beside strands -/

omit [MonoidalCategory C] in
private theorem id_comp_id {Y Z : C} (f : Y ⟶ Z) : 𝟙 Y ≫ f ≫ 𝟙 Z = f := by
  simp

private theorem unit_conj {Y Z : C} (f : Y ⟶ Z) :
    f = (λ_ Y).inv ≫ 𝟙_ C ◁ f ≫ (λ_ Z).hom := by
  simp

private theorem assoc_conj (X : C) {R S T U V : C} (A : S ⟶ R ⊗ T) (g : T ⟶ U)
    (B : R ⊗ U ⟶ V) :
    𝟙 _ ≫ X ◁ (A ≫ R ◁ g ≫ B) ≫ 𝟙 _ =
      X ◁ A ≫ (α_ X R T).inv ≫ (X ⊗ R) ◁ g ≫ (α_ X R U).hom ≫ X ◁ B := by
  simp

private theorem left_conj_id {A B : C} (X : C) (e : A ≅ X ⊗ B) :
    𝟙 A = e.hom ≫ X ◁ 𝟙 B ≫ e.inv := by
  simp

private theorem left_conj_comp {A A' A'' B B' B'' : C} (X : C) (e : A ≅ X ⊗ B)
    (e' : A' ≅ X ⊗ B') (e'' : A'' ≅ X ⊗ B'') (f : B ⟶ B') (g : B' ⟶ B'') :
    (e.hom ≫ X ◁ f ≫ e'.inv) ≫ e'.hom ≫ X ◁ g ≫ e''.inv =
      e.hom ≫ X ◁ (f ≫ g) ≫ e''.inv := by
  simp

private theorem right_conj_id {A B : C} (X : C) (e : A ≅ B ⊗ X) :
    𝟙 A = e.hom ≫ 𝟙 B ▷ X ≫ e.inv := by
  simp

private theorem right_conj_comp {A A' A'' B B' B'' : C} (X : C) (e : A ≅ B ⊗ X)
    (e' : A' ≅ B' ⊗ X) (e'' : A'' ≅ B'' ⊗ X) (f : B ⟶ B') (g : B' ⟶ B'') :
    (e.hom ≫ f ▷ X ≫ e'.inv) ≫ e'.hom ≫ g ▷ X ≫ e''.inv =
      e.hom ≫ (f ≫ g) ▷ X ≫ e''.inv := by
  simp

private theorem right_step (X Q : C) {A B XA XB XAQ XBQ AQ BQ : C} (k : XAQ ≅ XA ⊗ Q)
    (j : XA ≅ X ⊗ A) (m : XAQ ≅ X ⊗ AQ) (n : AQ ≅ A ⊗ Q) (k' : XBQ ≅ XB ⊗ Q)
    (j' : XB ≅ X ⊗ B) (m' : XBQ ≅ X ⊗ BQ) (n' : BQ ≅ B ⊗ Q) (f : A ⟶ B)
    (hk : k.hom ≫ j.hom ▷ Q = m.hom ≫ X ◁ n.hom ≫ (α_ X A Q).inv)
    (hk' : k'.hom ≫ j'.hom ▷ Q = m'.hom ≫ X ◁ n'.hom ≫ (α_ X B Q).inv) :
    m.hom ≫ X ◁ (n.hom ≫ f ▷ Q ≫ n'.inv) ≫ m'.inv =
      k.hom ≫ (j.hom ≫ X ◁ f ≫ j'.inv) ▷ Q ≫ k'.inv := by
  have h1 : (m.hom ≫ X ◁ (n.hom ≫ f ▷ Q ≫ n'.inv) ≫ m'.inv) ≫ (k'.hom ≫ j'.hom ▷ Q) =
      m.hom ≫ X ◁ n.hom ≫ X ◁ f ▷ Q ≫ (α_ X B Q).inv := by
    rw [hk']; simp
  have h2 : (k.hom ≫ (j.hom ≫ X ◁ f ≫ j'.inv) ▷ Q ≫ k'.inv) ≫ (k'.hom ≫ j'.hom ▷ Q) =
      k.hom ≫ j.hom ▷ Q ≫ (X ◁ f) ▷ Q := by
    simp
  rw [← cancel_mono (k'.hom ≫ j'.hom ▷ Q), h1, h2, reassoc_of% hk]
  simp

private theorem right_base (Q : C) {D D' R RQ DR D'R DRQ D'RQ S S' : C} (v : D ⟶ D')
    (i₁ : S ≅ D ⊗ RQ) (i₁' : S' ≅ D' ⊗ RQ) (i₂ : DRQ ≅ DR ⊗ Q) (i₂' : D'RQ ≅ D'R ⊗ Q)
    (i₃ : DR ≅ D ⊗ R) (i₃' : D'R ≅ D' ⊗ R) (z : RQ ≅ R ⊗ Q) (e : DRQ ≅ S) (e' : D'RQ ≅ S')
    (hA : i₂.hom ≫ i₃.hom ▷ Q = e.hom ≫ i₁.hom ≫ D ◁ z.hom ≫ (α_ D R Q).inv)
    (hA' : i₂'.hom ≫ i₃'.hom ▷ Q = e'.hom ≫ i₁'.hom ≫ D' ◁ z.hom ≫ (α_ D' R Q).inv) :
    e.hom ≫ ((λ_ S).inv ≫ 𝟙_ C ◁ (i₁.hom ≫ v ▷ RQ ≫ i₁'.inv) ≫ (λ_ S').hom) ≫ e'.inv =
      i₂.hom ≫ ((λ_ DR).inv ≫ 𝟙_ C ◁ (i₃.hom ≫ v ▷ R ≫ i₃'.inv) ≫ (λ_ D'R).hom) ▷ Q ≫
        i₂'.inv := by
  have h1 : (e.hom ≫ ((λ_ S).inv ≫ 𝟙_ C ◁ (i₁.hom ≫ v ▷ RQ ≫ i₁'.inv) ≫ (λ_ S').hom) ≫
      e'.inv) ≫ (i₂'.hom ≫ i₃'.hom ▷ Q) =
        e.hom ≫ i₁.hom ≫ v ▷ RQ ≫ D' ◁ z.hom ≫ (α_ D' R Q).inv := by
    rw [hA']; simp
  have h2 : (i₂.hom ≫ ((λ_ DR).inv ≫ 𝟙_ C ◁ (i₃.hom ≫ v ▷ R ≫ i₃'.inv) ≫ (λ_ D'R).hom) ▷ Q ≫
      i₂'.inv) ≫ (i₂'.hom ≫ i₃'.hom ▷ Q) = i₂.hom ≫ i₃.hom ▷ Q ≫ (v ▷ R) ▷ Q := by
    simp
  rw [← cancel_mono (i₂'.hom ≫ i₃'.hom ▷ Q), h1, h2, reassoc_of% hA]
  simp only [Iso.cancel_iso_hom_left]
  rw [← whisker_exchange_assoc]
  simp

variable (val : ∀ x : P, rowObj (dom x) ⟶ rowObj (cod x))

/-- The value of a diagram of one layer. -/
theorem value_map_toPath {a b : List C} (l : @Quiver.Hom (Rows dom cod) _ a b) :
    (value val).map (Quiver.Hom.toPath l) =
      eqToHom (congrArg rowObj l.2.1.symm) ≫ layerValue val l.1 ≫
        eqToHom (congrArg rowObj l.2.2) :=
  Paths.lift_toPath _ _

/-- The value of a layer with one more strand on its left. -/
theorem layerValue_cons (X : C) (p : List C) (x : P) (q : List C) :
    layerValue val (X :: p, x, q) =
      (rowAppend [X] (p ++ (dom x ++ q))).hom ≫ X ◁ layerValue val (p, x, q) ≫
        (rowAppend [X] (p ++ (cod x ++ q))).inv := by
  cases p <;> simp [layerValue, rowAppend]

private theorem value_map_leftStrandsHom_singleton (X : C) {a b : List C}
    (l : @Quiver.Hom (Rows dom cod) _ a b) :
    (value val).map (Quiver.Hom.toPath (leftStrandsHom [X] l)) =
      (rowAppend [X] a).hom ≫ X ◁ (value val).map (Quiver.Hom.toPath l) ≫
        (rowAppend [X] b).inv := by
  obtain ⟨⟨p, x, q⟩, ha, hb⟩ := l
  subst ha hb
  rw [value_map_toPath, value_map_toPath]
  refine (id_comp_id _).trans ((layerValue_cons val X p x q).trans ?_)
  rw [show (eqToHom _ ≫ layerValue val (p, x, q) ≫ eqToHom _ : rowObj _ ⟶ rowObj _) =
    layerValue val (p, x, q) from id_comp_id _]
  rfl

/-- The value of a diagram of one layer with the strands `p` on its left. -/
theorem value_map_leftStrandsHom (p : List C) {a b : List C}
    (l : @Quiver.Hom (Rows dom cod) _ a b) :
    (value val).map (Quiver.Hom.toPath (leftStrandsHom p l)) =
      (rowAppend p a).hom ≫ rowObj p ◁ (value val).map (Quiver.Hom.toPath l) ≫
        (rowAppend p b).inv := by
  induction p with
  | nil =>
    obtain ⟨⟨p, x, q⟩, ha, hb⟩ := l
    subst ha hb
    rw [value_map_toPath, value_map_toPath]
    refine (id_comp_id _).trans ?_
    rw [show (eqToHom _ ≫ layerValue val (p, x, q) ≫ eqToHom _ : rowObj _ ⟶ rowObj _) =
      layerValue val (p, x, q) from id_comp_id _]
    exact unit_conj _
  | cons X p ih =>
    have h := value_map_leftStrandsHom_singleton val X (leftStrandsHom p l)
    rw [ih] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · cases p with
      | nil =>
        exact congrArg (fun t => (rowAppend [X] a).hom ≫ X ◁ t ≫ (rowAppend [X] b).inv)
          (unit_conj ((value val).map (Quiver.Hom.toPath l))).symm
      | cons Y p' =>
        simp only [rowAppend, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
        exact assoc_conj X _ _ _

/-- The value of a diagram with the strands `p` on its left is the tensor product of the
identity of the strands with the value of the diagram. -/
theorem value_map_leftStrands (p : List C) {a b : Paths (Rows dom cod)} (d : a ⟶ b) :
    (value val).map ((leftStrands p).map d) =
      (rowAppend p a).hom ≫ rowObj p ◁ (value val).map d ≫ (rowAppend p b).inv := by
  induction d using Paths.induction with
  | id =>
    rw [Functor.map_id, Functor.map_id, Functor.map_id]
    exact left_conj_id (rowObj p) (rowAppend p _)
  | comp d l ih =>
    simp only [Functor.map_comp]
    rw [ih,
      show (value val).map ((leftStrands p).map ((Paths.of (Rows dom cod)).map l)) = _ from
        value_map_leftStrandsHom val p l]
    exact left_conj_comp (rowObj p) (rowAppend p _) (rowAppend p _) (rowAppend p _) _ _

/-- The value of a diagram of one layer with the strands `q` on its right. -/
theorem value_map_rightStrandsHom (q : List C) {a b : List C}
    (l : @Quiver.Hom (Rows dom cod) _ a b) :
    (value val).map (Quiver.Hom.toPath (rightStrandsHom q l)) =
      (rowAppend a q).hom ≫ (value val).map (Quiver.Hom.toPath l) ▷ rowObj q ≫
        (rowAppend b q).inv := by
  obtain ⟨⟨p, x, r⟩, ha, hb⟩ := l
  subst ha hb
  induction p with
  | nil =>
    rw [value_map_toPath, value_map_toPath]
    rw [show (eqToHom _ ≫ layerValue val ([], x, r) ≫ eqToHom _ : rowObj _ ⟶ rowObj _) =
      layerValue val ([], x, r) from id_comp_id _]
    exact right_base (rowObj q) (val x) (rowAppend (dom x) (r ++ q))
      (rowAppend (cod x) (r ++ q)) (rowAppend (dom x ++ r) q) (rowAppend (cod x ++ r) q)
      (rowAppend (dom x) r) (rowAppend (cod x) r) (rowAppend r q)
      (eqToIso (congrArg rowObj (List.append_assoc (dom x) r q)))
      (eqToIso (congrArg rowObj (List.append_assoc (cod x) r q)))
      (rowAppend_assoc _ _ _) (rowAppend_assoc _ _ _)
  | cons X p ih =>
    have hL := value_map_leftStrandsHom_singleton val X
      (rightStrandsHom q (⟨(p, x, r), rfl, rfl⟩ : @Quiver.Hom (Rows dom cod) _ _ _))
    rw [ih] at hL
    refine Eq.trans ?_ (hL.trans ?_)
    · rfl
    · rw [show (value val).map (Quiver.Hom.toPath
          (⟨(X :: p, x, r), rfl, rfl⟩ : @Quiver.Hom (Rows dom cod) _ _ _)) = _ from
        value_map_leftStrandsHom_singleton val X
          (⟨(p, x, r), rfl, rfl⟩ : @Quiver.Hom (Rows dom cod) _ _ _)]
      exact right_step X (rowObj q) (rowAppend (X :: (p ++ (dom x ++ r))) q)
        (rowAppend [X] (p ++ (dom x ++ r))) (rowAppend [X] (p ++ (dom x ++ r) ++ q))
        (rowAppend (p ++ (dom x ++ r)) q) (rowAppend (X :: (p ++ (cod x ++ r))) q)
        (rowAppend [X] (p ++ (cod x ++ r))) (rowAppend [X] (p ++ (cod x ++ r) ++ q))
        (rowAppend (p ++ (cod x ++ r)) q) _
        (rowAppend_cons_hom X _ q) (rowAppend_cons_hom X _ q)

/-- The value of a diagram with the strands `q` on its right is the tensor product of the
value of the diagram with the identity of the strands. -/
theorem value_map_rightStrands (q : List C) {a b : Paths (Rows dom cod)} (d : a ⟶ b) :
    (value val).map ((rightStrands q).map d) =
      (rowAppend a q).hom ≫ (value val).map d ▷ rowObj q ≫ (rowAppend b q).inv := by
  induction d using Paths.induction with
  | id =>
    rw [Functor.map_id, Functor.map_id, Functor.map_id]
    exact right_conj_id (rowObj q) (rowAppend _ q)
  | comp d l ih =>
    simp only [Functor.map_comp]
    rw [ih,
      show (value val).map ((rightStrands q).map ((Paths.of (Rows dom cod)).map l)) = _ from
        value_map_rightStrandsHom val q l]
    exact right_conj_comp (rowObj q) (rowAppend _ q) (rowAppend _ q) (rowAppend _ q) _ _

end StringDiagram

end CategoryTheory
