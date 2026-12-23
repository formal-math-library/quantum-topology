import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DiscreteCells

/-!
# The homotopy 2-category of a twofold bar construction

The twofold bar construction of an abelian group `A` has one object and one 1-morphism, and its
2-morphisms are the elements of `A`, composed by addition. Whiskering does not change the element
of a 2-morphism and that of every associator is zero. So a pseudofunctor to this 2-category makes
the elements of the images of the associators a coboundary.

## Main definitions and results

* `Supplements.barLabel`: the element of `A` of a 2-morphism.
* `Supplements.barLabel_bijective`, `barLabel_id`, `barLabel_comp`, `barLabel_whiskerLeft`,
  `barLabel_whiskerRight`, `barLabel_associator`.
* `Supplements.barLabel_map₂_associator`: the associators under a pseudofunctor.
* `Supplements.eq_zero_of_coboundary`: a 3-cocycle that is not a coboundary.
-/

universe u

namespace Supplements

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat NUpleSimplicialSpace
  CobordismLurie LabelledSimplex

section Grid

variable {x y y' : SimplexCategory}

/-- The vertex of a grid with two sides that has given coordinates. -/
def gridVertex (i : Fin (x.len + 1)) (j : Fin (y.len + 1)) : GridVertex (gridIndex x y) :=
  Fin.cases i (Fin.cases j fun k => k.elim0)

/-- Each vertex is given by its coordinates. -/
theorem gridVertex_eq (p : GridVertex (gridIndex x y)) : gridVertex (p 0) (p 1) = p := by
  funext k
  induction k using Fin.cases with
  | zero => rfl
  | succ k => induction k using Fin.cases with
    | zero => rfl
    | succ k => exact k.elim0

/-- A map of the second side moves the second coordinate. -/
theorem map_gridVertex_second (g : y ⟶ y') (i : Fin (x.len + 1)) (j : Fin (y.len + 1)) :
    GridVertex.map (gridMapSecond x g) (gridVertex i j) = gridVertex i (g.toOrderHom j) :=
  (gridVertex_eq _).symm

variable {A : Type u} [AddCommMonoid A] (c : (barSet (0 + 2) A).obj (op (gridIndex x y)))

/-- The label of a box, between two places of each side. -/
def boxLabel (i i' : Fin (x.len + 1)) (j j' : Fin (y.len + 1)) : A :=
  c.1 (gridVertex i j) (gridVertex i' j')

/-- A box without extent in the second direction has the label zero. -/
theorem boxLabel_self_second (i i' : Fin (x.len + 1)) (j : Fin (y.len + 1)) :
    boxLabel c i i' j j = 0 :=
  c.2.1 _ _ ⟨1, le_rfl⟩

/-- Labels add up in the second direction. -/
theorem boxLabel_add_second (i i' : Fin (x.len + 1)) {j k j' : Fin (y.len + 1)} (h : j ≤ k)
    (h' : k ≤ j') :
    boxLabel c i i' j j' = boxLabel c i i' j k + boxLabel c i i' k j' := by
  refine (c.2.2 1 (gridVertex i j) (gridVertex i' j') k h h').trans ?_
  rw [← gridVertex_eq (Function.update (gridVertex i' j') 1 k),
    ← gridVertex_eq (Function.update (gridVertex i j) 1 k)]
  rfl

/-- The labels of a restriction in the second direction. -/
theorem boxLabel_map_second (c : (barSet (0 + 2) A).obj (op (gridIndex x y'))) (g : y ⟶ y')
    (i i' : Fin (x.len + 1)) (j j' : Fin (y.len + 1)) :
    boxLabel ((barSet (0 + 2) A).map (gridMapSecond x g).op c) i i' j j' =
      boxLabel c i i' (g.toOrderHom j) (g.toOrderHom j') :=
  congrArg₂ c.1 (map_gridVertex_second g i j) (map_gridVertex_second g i' j')

end Grid

/-- A labelling of a single cell is its label. -/
theorem boxLabel_bijective (A : Type u) [AddCommMonoid A] :
    Function.Bijective fun c : (barSet (0 + 2) A).obj (op (gridIndex ⦋1⦌ ⦋1⦌)) =>
      boxLabel c 0 1 0 1 := by
  have h : ∀ m : Fin (0 + 2) → SimplexCategory, m = (fun _ => ⦋1⦌) →
      Function.Bijective fun c : (barSet (0 + 2) A).obj (op m) =>
        c.1 (fun _ => 0) fun _ => Fin.last _ := by
    rintro _ rfl
    exact (barSet.cubeEquiv (k := 0 + 2) A).bijective
  have e : gridIndex ⦋1⦌ ⦋1⦌ = fun _ => ⦋1⦌ := funext fun i => by fin_cases i <;> rfl
  refine (congrArg Function.Bijective (funext fun c => ?_)).mp (h _ e)
  exact congrArg₂ c.1 (gridVertex_eq _).symm (gridVertex_eq _).symm

section Simplex

variable {A : Type u} [AddCommMonoid A]
  {hX : IsNFoldSegal (n := 0 + 2) (barSet (0 + 2) A ⋙ discrete)}
  {s : LabelledSimplex (NUpleSimplicialSpace.Obj (n := 0 + 2) (barSet (0 + 2) A ⋙ discrete))}

/-- The element of `A` of a 2-morphism between two simplices. -/
noncomputable def cellLabel {p q : level (simplexDiagram (n := 0) hX).toFunctor s} (u : p ⟶ q) :
    A :=
  boxLabel (discreteCell u) 0 (Fin.last s.len) 0 1

/-- An identity has the label zero. -/
theorem cellLabel_id (p : level (simplexDiagram (n := 0) hX).toFunctor s) :
    cellLabel (𝟙 p) = 0 := by
  obtain ⟨c, hc⟩ := discreteCell_id p
  rw [cellLabel, hc, boxLabel_map_second]
  exact boxLabel_self_second _ _ _ _

/-- Labels add up under vertical composition. -/
theorem cellLabel_comp {p q r : level (simplexDiagram (n := 0) hX).toFunctor s}
    (u : p ⟶ q) (v : q ⟶ r) : cellLabel (u ≫ v) = cellLabel u + cellLabel v := by
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_discreteCell_comp u v
  rw [cellLabel, cellLabel, cellLabel, ← h₁, ← h₂, ← h₃, boxLabel_map_second, boxLabel_map_second,
    boxLabel_map_second]
  exact boxLabel_add_second c _ _ (j := 0) (k := 1) (j' := 2) (by decide) (by decide)

end Simplex

/-- A grid with a side `0` has one labelling. -/
theorem subsingleton_barSet_obj (A : Type u) [AddCommMonoid A] {k : ℕ}
    {m : Fin k → SimplexCategory} {i : Fin k} (h : (m i).len = 0) :
    Subsingleton ((barSet k A).obj (op m)) :=
  ⟨fun c d => (barSet.eq_zero_of_len_eq_zero h c).trans (barSet.eq_zero_of_len_eq_zero h d).symm⟩

section Group

variable {A : Type u} [AddCommGroup A] {hX : IsNFoldSegal (bar (0 + 2) A)}

/-- The twofold bar construction has one object. -/
instance subsingleton_homotopyBicategory_bar :
    Subsingleton (HomotopyBicategory (n := 0) (bar (0 + 2) A) hX) :=
  subsingleton_homotopyBicategory_of_discrete (S := barSet (0 + 2) A)
    fun _ => subsingleton_barSet_obj A (i := 0) rfl

/-- The twofold bar construction has one 1-morphism. -/
instance subsingleton_hom_bar (a b : HomotopyBicategory (n := 0) (bar (0 + 2) A) hX) :
    Subsingleton (a ⟶ b) :=
  subsingleton_hom_of_discrete (S := barSet (0 + 2) A)
    (fun _ => subsingleton_barSet_obj A (i := 0) rfl)
    (fun _ => subsingleton_barSet_obj A (i := 1) rfl) a b

variable {a b c d : HomotopyBicategory (n := 0) (bar (0 + 2) A) hX}

/-- The element of `A` of a 2-morphism. -/
noncomputable def barLabel {f g : a ⟶ b} (u : f ⟶ g) : A :=
  cellLabel (A := A) (hX := hX) (s := pair a.obj b.obj) (p := f) (q := g) u

/-- The 2-morphisms between two 1-morphisms are the elements of `A`. -/
theorem barLabel_bijective (f g : a ⟶ b) : Function.Bijective (barLabel : (f ⟶ g) → A) :=
  (boxLabel_bijective A).comp (discreteCell_bijective (S := barSet (0 + 2) A) (hX := hX)
    (fun _ => subsingleton_barSet_obj A (i := 0) rfl) a.obj b.obj
    (fun _ => subsingleton_barSet_obj A (i := 1) rfl) f g)

/-- An identity has the element zero. -/
@[simp]
theorem barLabel_id (f : a ⟶ b) : barLabel (𝟙 f) = 0 :=
  cellLabel_id (A := A) (hX := hX) (s := pair a.obj b.obj) f

/-- Vertical composition adds elements. -/
@[simp]
theorem barLabel_comp {f g h : a ⟶ b} (u : f ⟶ g) (v : g ⟶ h) :
    barLabel (u ≫ v) = barLabel u + barLabel v :=
  cellLabel_comp (A := A) (hX := hX) (s := pair a.obj b.obj) (p := f) (q := g) (r := h) u v

/-- The inverse of a 2-morphism has the opposite element. -/
@[simp]
theorem barLabel_inv {f g : a ⟶ b} (u : f ≅ g) : barLabel u.inv = -barLabel u.hom :=
  (neg_eq_of_add_eq_zero_right ((barLabel_comp u.hom u.inv).symm.trans
    ((congrArg barLabel u.hom_inv_id).trans (barLabel_id f)))).symm

/-- Whiskering on the left keeps the element. -/
@[simp]
theorem barLabel_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (u : g ⟶ h) :
    barLabel (Bicategory.whiskerLeft f u) = barLabel u := by
  obtain rfl := Subsingleton.elim a b
  obtain rfl := Subsingleton.elim f (𝟙 a)
  obtain rfl := Subsingleton.elim g h
  rw [Bicategory.id_whiskerLeft, barLabel_comp, barLabel_comp, barLabel_inv]
  abel

/-- Whiskering on the right keeps the element. -/
@[simp]
theorem barLabel_whiskerRight {f g : a ⟶ b} (u : f ⟶ g) (h : b ⟶ c) :
    barLabel (Bicategory.whiskerRight u h) = barLabel u := by
  obtain rfl := Subsingleton.elim b c
  obtain rfl := Subsingleton.elim h (𝟙 b)
  obtain rfl := Subsingleton.elim f g
  rw [Bicategory.whiskerRight_id, barLabel_comp, barLabel_comp, barLabel_inv]
  abel

/-- Every associator has the element zero. -/
@[simp]
theorem barLabel_associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    barLabel (Bicategory.associator f g h).hom = 0 := by
  obtain rfl := Subsingleton.elim a b
  obtain rfl := Subsingleton.elim a c
  obtain rfl := Subsingleton.elim a d
  have key : ∀ f' g' h' : a ⟶ a, barLabel (Bicategory.associator f' g' h').hom =
      barLabel (Bicategory.associator f g h).hom := fun f' g' h' => by
    rw [Subsingleton.elim f' f, Subsingleton.elim g' g, Subsingleton.elim h' h]
  have e := congrArg barLabel (Bicategory.pentagon f f f f)
  simp only [barLabel_comp, barLabel_whiskerLeft, barLabel_whiskerRight, key] at e
  exact add_eq_right.1 e

open Bicategory in
/-- Under a pseudofunctor the elements of the associators are the coboundary of the elements of
the comparisons of composites. -/
theorem barLabel_map₂_associator {B : Type*} [Bicategory B]
    (F : B ⥤ᵖ HomotopyBicategory (n := 0) (bar (0 + 2) A) hX) {x y z w : B} (f : x ⟶ y)
    (g : y ⟶ z) (h : z ⟶ w) :
    barLabel (F.map₂ (α_ f g h).hom) =
      barLabel (F.mapComp (f ≫ g) h).hom + barLabel (F.mapComp f g).hom -
        (barLabel (F.mapComp g h).hom + barLabel (F.mapComp f (g ≫ h)).hom) := by
  rw [F.map₂_associator]
  simp only [barLabel_comp, barLabel_whiskerLeft, barLabel_whiskerRight, barLabel_associator,
    barLabel_inv]
  abel

end Group

/-- The 3-cocycle on the group with two elements whose value at three non-trivial elements is
`a` and zero elsewhere is not a coboundary, unless `a` is zero. -/
theorem eq_zero_of_coboundary {A : Type*} [AddCommGroup A] {a : A} {m : ZMod 2 → ZMod 2 → A}
    (hm : ∀ f g h, (if f = 1 ∧ g = 1 ∧ h = 1 then a else 0) =
      m (f + g) h + m f g - (m g h + m f (g + h))) : a = 0 := by
  have h₁ : a = m 0 1 + m 1 1 - (m 1 1 + m 1 0) := hm 1 1 1
  have h₂ : 0 = m 0 1 + m 0 0 - (m 0 1 + m 0 1) := hm 0 0 1
  have h₃ : 0 = m 1 0 + m 1 0 - (m 0 0 + m 1 0) := hm 1 0 0
  calc
    a = -(m 0 1 + m 0 0 - (m 0 1 + m 0 1)) - (m 1 0 + m 1 0 - (m 0 0 + m 1 0)) := by rw [h₁]; abel
    _ = 0 := by rw [← h₂, ← h₃, neg_zero, sub_zero]

end Supplements
