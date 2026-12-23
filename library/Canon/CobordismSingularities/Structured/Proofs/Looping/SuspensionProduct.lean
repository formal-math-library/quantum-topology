import Canon.CobordismSingularities.Proofs.Looping.SuspensionCells
import Canon.CobordismSingularities.Structured.Suspension

/-!
# One more direction of a product with a pointed cell

The product of a pointed cell with a diagram, suspended, is the product of the pointed cell of
the extended part with the diagram read without the first entry.  So the iterated suspension of a
diagram `F` is the product of the pointed cell of the tower with `F` read in the last directions,
and this is the suspension of `F`.

## Main definitions

* `CobordismSingularities.Looping.restrictIndex σ`: the indices read along `σ`.
* `CobordismSingularities.Looping.pointedProductIso u e`: the change of names.
* `CobordismSingularities.Looping.extendProductIso B F`: one step.
* `CobordismSingularities.Looping.iterSuspProductIso F i`: the iterated suspension.
* `CobordismSingularities.Looping.suspensionIso h A`: the suspension is the iterated one.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Looping

variable {N : ℕ} {c c' : Fin N → SimplexCategory} {B : UnitPart c} {B' : UnitPart c'}

/-- The zero map of the labels is the zero morphism. -/
theorem zeroMap_app_eq (Y : Local.Index N) :
    (zeroMap N).app Y = Prod.mkHom (toBasePoint Y.1) (𝟙 Y.2) := by
  refine Prod.ext (SegalGamma.hom_ext fun t => ?_) (Category.comp_id _)
  exact (zeroMap_app_toFun Y _).trans (toBasePoint_toFun Y.1 _).symm

/-! ### Changes of names -/

variable (F : Local.Diagram N)

/-- The map of products given by a map of multi-indices. -/
def pointedProductCellMap (u : c ⟶ c')
    (hu : ∀ ⦃l : Fin N → SimplexCategory⦄ (φ : l ⟶ c), B'.Mem (φ ≫ u) ↔ B.Mem φ) :
    pointedProduct B F ⟶ pointedProduct B' F where
  app X :=
    { app := fun L => ↾fun p : (pointedProductObj B F X).obj L =>
        (⟨(p.1.1 ≫ u, p.1.2), fun h => p.2 ((hu _).1 h)⟩ : (pointedProductObj B' F X).obj L)
      naturality := fun _ _ _ => rfl }
  naturality X Y f := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
    fun p : (pointedProductObj B F X).obj L => by
    refine Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_)
    classical
    exact if_congr ((hu _).symm.trans
      (iff_of_eq (congrArg (fun t => B'.Mem t) (Category.assoc _ _ _)))) rfl rfl

variable {F} {F' : Local.Diagram N}

/-- An isomorphism of multi-indices under which the parts correspond and an isomorphism of
diagrams give an isomorphism of products. -/
def pointedProductIso (u : c ≅ c')
    (hu : ∀ ⦃l : Fin N → SimplexCategory⦄ (φ : l ⟶ c), B'.Mem (φ ≫ u.hom) ↔ B.Mem φ)
    (e : F ≅ F') : pointedProduct B F ≅ pointedProduct B' F' where
  hom := pointedProductCellMap F u.hom hu ≫ pointedProductMap B' e.hom
  inv := pointedProductMap B' e.inv ≫ pointedProductCellMap F u.inv fun l φ => by
    refine (hu (φ ≫ u.inv)).symm.trans ?_
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  hom_inv_id := NatTrans.ext (funext fun X => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
    fun p : (pointedProductObj B F X).obj L => by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show (p.1.1 ≫ u.hom) ≫ u.inv = p.1.1
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id X) L) p.1.2)
  inv_hom_id := NatTrans.ext (funext fun X => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
    fun p : (pointedProductObj B' F' X).obj L => by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show (p.1.1 ≫ u.inv) ≫ u.hom = p.1.1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app e.inv_hom_id X) L) p.1.2)

/-! ### One step -/

variable (B) (F)

/-- A pair of the product is fixed under a constant head when its value comes from `⟨0⟩`. -/
theorem fixHead_pointedProduct {Y : Local.Index N} {e : SimplexCategory} (φ : e ⟶ ⦋1⦌)
    {L : SimplexCategoryᵒᵖ} (q : (pointedProductObj B F Y).obj L) :
    fixHead (pointedProduct B F) φ q = q ↔
      (IsConstHead φ → (unitPoint F Y).app L q.1.2 = q.1.2) := by
  classical
  by_cases h : IsConstHead φ
  · have hi : (unitPoint F Y).app L ((unitPoint F Y).app L q.1.2) = (unitPoint F Y).app L q.1.2 :=
      unitPoint_idem F Y L q.1.2
    have e1 : (show (pointedProductObj B F Y).obj L from
        ((pointedProduct B F).map ((zeroMap N).app Y)).app L q).1.2 =
          (unitPoint F Y).app L q.1.2 := by
      show pointedProductStep B F ((zeroMap N).app Y) q.1.1 L q.1.2 = _
      rw [zeroMap_app_eq, pointedProductStep]
      split
      · exact hi
      · rfl
    have e2 := fixHead_of_isConstHead (A := pointedProduct B F) h q
    refine ⟨fun hq _ => e1.symm.trans (congrArg
      (fun t : (pointedProductObj B F Y).obj L => t.1.2) (e2.symm.trans hq)),
      fun h0 => e2.trans (Subtype.ext (Prod.ext ?_ (e1.trans (h0 h))))⟩
    exact Category.id_comp _
  · exact ⟨fun _ h' => absurd h' h, fun _ => fixHead_of_not (A := pointedProduct B F) h q⟩

/-- The elements of one step. -/
def extendProductEquiv (X : Local.Index (N + 1)) (L : SimplexCategoryᵒᵖ) :
    (pointedProductObj (extendPart B) (tailIndex N ⋙ F) X).obj L ≃
      HeadPair (pointedProduct B F) X L where
  toFun z := ⟨(z.1.1 0, ⟨(tailHom z.1.1, z.1.2), fun h => z.2 (Or.inr h)⟩),
    (fixHead_pointedProduct B F _ _).2 fun h => z.2 (Or.inl h)⟩
  invFun p := ⟨(headTail p.1.1 p.1.2.1.1, p.1.2.1.2), fun h =>
    h.elim (fun h => (fixHead_pointedProduct B F p.1.1 p.1.2).1 p.2 h) fun h => p.1.2.2 h⟩
  left_inv z := Subtype.ext (Prod.ext (headTail_eta z.1.1) rfl)
  right_inv _ := rfl

/-- **One step**: the suspension of the product is the product of the extended part. -/
def extendProductIso : pointedProduct (extendPart B) (tailIndex N ⋙ F) ≅
    (arrowSusp N).obj (pointedProduct B F) :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun L => (extendProductEquiv B F X L).toIso) fun _ => rfl)
    fun {X X'} f => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
      fun z : (pointedProductObj (extendPart B) (tailIndex N ⋙ F) X).obj L => by
      classical
      refine Subtype.ext (Prod.ext rfl ?_)
      show _ = fixHead (pointedProduct B F) ((f.2.unop ≫ z.1.1) 0) _
      let a := (F.map ((tailIndex N).map f)).app L z.1.2
      have hi : (unitPoint F _).app L ((unitPoint F _).app L a) =
          (unitPoint F ((tailIndex N).obj X')).app L a :=
        unitPoint_idem F _ L a
      by_cases h : IsConstHead ((f.2.unop ≫ z.1.1) 0)
      · rw [fixHead_of_isConstHead h]
        refine Subtype.ext (Prod.ext (Category.id_comp _).symm ?_)
        show pointedProductStep (extendPart B) (tailIndex N ⋙ F) f z.1.1 L z.1.2 =
          pointedProductStep B F ((zeroMap N).app _) _ L
            (pointedProductStep B F ((tailIndex N).map f) (tailHom z.1.1) L z.1.2)
        rw [zeroMap_app_eq]
        simp only [pointedProductStep]
        refine (if_pos (Or.inl h)).trans ?_
        show (unitPoint F _).app L a = _
        split <;> split <;>
          first
          | exact hi.symm
          | exact ((congrArg _ hi).trans hi).symm
          | rfl
      · rw [fixHead_of_not h]
        refine Subtype.ext (Prod.ext rfl ?_)
        exact if_congr ⟨fun h' => h'.resolve_left h, Or.inr⟩ rfl rfl

variable {B F}

/-- One step is natural in the diagram. -/
theorem extendProductIso_inv_naturality (α : F ⟶ F') :
    (arrowSusp N).map (pointedProductMap B α) ≫ (extendProductIso B F').inv =
      (extendProductIso B F).inv ≫
        pointedProductMap (extendPart B) (Functor.whiskerLeft (tailIndex N) α) := by
  refine NatTrans.ext (funext fun X => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
    fun p => ?_)
  exact Subtype.ext (Prod.ext rfl rfl)

/-! ### The iterated suspension -/

/-- The indices read along a map of directions. -/
abbrev restrictIndex {d M : ℕ} (σ : Fin d → Fin M) : Local.Index M ⥤ Local.Index d :=
  Functor.prod (𝟭 SegalGamma) (Pi.comap (fun _ : Fin M => SimplexCategory) σ).op

/-- The place of the `j`-th direction after `i` new first ones. -/
def shiftPlace (d i : ℕ) : Fin d → Fin (d + i) :=
  match i with
  | 0 => id
  | i + 1 => Fin.succ ∘ shiftPlace d i

/-- The `j`-th direction stands at the place `i + j`. -/
theorem shiftPlace_val (d i : ℕ) (j : Fin d) : (shiftPlace d i j : ℕ) = i + j := by
  induction i with
  | zero => exact (Nat.zero_add _).symm
  | succ i ih => exact (congrArg (· + 1) ih).trans (Nat.add_right_comm _ _ _)

/-- The part of the objects with no looped direction. -/
abbrev objectPart (d : ℕ) : UnitPart (morphismIndex d 0) :=
  UnitPart.looped 0 (morphismIndex d 0)

/-- There is one morphism into the multi-index of the objects. -/
theorem hom_morphismIndex_zero_ext {d : ℕ} {l : Fin d → SimplexCategory}
    (φ ψ : l ⟶ morphismIndex d 0) : φ = ψ := by
  refine funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x =>
    Fin.ext ?_))
  have h : (morphismIndex d 0 j).len = 0 :=
    congrArg SimplexCategory.len (morphismIndex_of_le (Nat.zero_le _))
  have := ((φ j).toOrderHom x).isLt
  have := ((ψ j).toOrderHom x).isLt
  omega

/-- The morphism into the multi-index of the objects. -/
def toObjectIndex {d : ℕ} (l : Fin d → SimplexCategory) : l ⟶ morphismIndex d 0 :=
  fun _ => SimplexCategory.const _ _ 0

variable {d : ℕ}

/-- The product with the cell of the objects is the diagram. -/
def objectProductIso (F : Local.Diagram d) :
    F ≅ pointedProduct (objectPart d) F :=
  NatIso.ofComponents
    (fun X =>
      { hom :=
          { app := fun L => ↾fun a => (⟨(toObjectIndex X.2.unop, a),
              fun h => absurd h (not_looped_zero _)⟩ :
                (pointedProductObj (objectPart d) F X).obj L)
            naturality := fun _ _ _ => rfl }
        inv :=
          { app := fun L => ↾fun p : (pointedProductObj (objectPart d) F X).obj L => p.1.2
            naturality := fun _ _ _ => rfl }
        hom_inv_id := rfl
        inv_hom_id := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
          fun p : (pointedProductObj (objectPart d) F X).obj L => by
          exact Subtype.ext (Prod.ext (hom_morphismIndex_zero_ext _ _) rfl) })
    fun {X Y} f => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun a => by
      refine Subtype.ext (Prod.ext (hom_morphismIndex_zero_ext _ _) ?_)
      classical
      exact (if_neg (not_looped_zero _)).symm

/-- **The iterated suspension is the product with the pointed cell of the tower.** -/
def iterSuspProductIso (F : Local.Diagram d) (i : ℕ) : (iterSusp i).obj F ≅
      pointedProduct (towerPart (objectPart d) i) (restrictIndex (shiftPlace d i) ⋙ F) :=
  match i with
  | 0 => objectProductIso F
  | i + 1 => (arrowSusp (d + i)).mapIso (iterSuspProductIso F i) ≪≫
      (extendProductIso (towerPart (objectPart d) i)
        (restrictIndex (shiftPlace d i) ⋙ F)).symm

/-- The isomorphism is natural in the diagram. -/
theorem iterSuspProductIso_naturality {F F' : Local.Diagram d} (α : F ⟶ F') (i : ℕ) :
    (iterSusp i).map α ≫ (iterSuspProductIso F' i).hom =
      (iterSuspProductIso F i).hom ≫
        pointedProductMap _ (Functor.whiskerLeft (restrictIndex (shiftPlace d i)) α) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show (arrowSusp (d + i)).map ((iterSusp i).map α) ≫
        (arrowSusp (d + i)).map (iterSuspProductIso F' i).hom ≫ (extendProductIso _ _).inv =
      ((arrowSusp (d + i)).map (iterSuspProductIso F i).hom ≫ (extendProductIso _ _).inv) ≫ _
    rw [← Category.assoc, ← Functor.map_comp, ih, Functor.map_comp, Category.assoc,
      extendProductIso_inv_naturality]
    exact (Category.assoc _ _ _).symm

/-! ### The suspension -/

variable {k : ℕ}

/-- The index of the tower over the objects is that of the looped objects. -/
theorem towerIndex_morphismIndex_zero (d k : ℕ) :
    towerIndex (morphismIndex d 0) k = morphismIndex (d + k) k :=
  (morphismIndex_looped_eq d k).symm

/-- The part of the tower over the objects is the boundary of the looped objects. -/
theorem mem_looped_towerIndex (d k : ℕ) ⦃l : Fin (d + k) → SimplexCategory⦄
    (φ : l ⟶ towerIndex (morphismIndex d 0) k) :
    (UnitPart.looped k (morphismIndex (d + k) k)).Mem
        (φ ≫ (eqToIso (towerIndex_morphismIndex_zero d k)).hom) ↔
      (towerPart (objectPart d) k).Mem φ := by
  rw [eqToIso.hom, towerPart_looped]
  have key : ∀ {K} (e : towerIndex (morphismIndex d 0) k = K),
      (UnitPart.looped k K).Mem (φ ≫ eqToHom e) ↔
        (UnitPart.looped k (towerIndex (morphismIndex d 0) k)).Mem φ := by
    rintro K rfl
    rw [eqToHom_refl, Category.comp_id]
  exact key _

/-- The last directions are the shifted ones. -/
theorem shiftPlace_eq_lastDirection (h : k + d = d + k) : shiftPlace d k = lastDirection h :=
  funext fun j => Fin.ext (shiftPlace_val d k j)

variable (h : k + d = d + k) {A A' : Local.Diagram d}

/-- The two readings of a diagram in the last directions. -/
theorem restrictIndex_shiftPlace_comp (A : Local.Diagram d) :
    restrictIndex (shiftPlace d k) ⋙ A = inLastDirections h A := by
  rw [shiftPlace_eq_lastDirection h]
  rfl

/-- **The suspension is the iterated suspension.** -/
def suspensionIso (A : Local.Diagram d) :
    (iterSusp k).obj A ≅ cubeProductUnitOnBoundary h A :=
  iterSuspProductIso A k ≪≫
    pointedProductIso (eqToIso (towerIndex_morphismIndex_zero d k)) (mem_looped_towerIndex d k)
      (eqToIso (restrictIndex_shiftPlace_comp h A))

/-- The suspension is the iterated one naturally in the diagram. -/
theorem suspensionIso_naturality (α : A ⟶ A') :
    (iterSusp k).map α ≫ (suspensionIso h A').hom =
      (suspensionIso h A).hom ≫ cubeProductMap h α := by
  have key : ∀ (σ : Fin d → Fin (d + k)) (e : shiftPlace d k = σ),
      Functor.whiskerLeft (restrictIndex (shiftPlace d k)) α ≫
          eqToHom (congrArg (fun t => restrictIndex t ⋙ A') e) =
        eqToHom (congrArg (fun t => restrictIndex t ⋙ A) e) ≫
          Functor.whiskerLeft (restrictIndex σ) α := by
    rintro σ rfl
    simp
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (iterSuspProductIso_naturality α k))).trans
    ((Category.assoc _ _ _).trans ((congrArg
      ((iterSuspProductIso A k).hom ≫ ·) ?_).trans
        (Category.assoc _ _ _).symm))
  refine NatTrans.ext (funext fun X => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
    fun p => ?_)
  refine Subtype.ext (Prod.ext rfl ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (key _ (shiftPlace_eq_lastDirection h)) X) L) _

/-! ### The cells -/

/-- The last entries of the index of a tower are those at its bottom. -/
theorem towerIndex_shiftPlace (c₀ : Fin d → SimplexCategory) (i : ℕ) :
    (fun j => towerIndex c₀ i (shiftPlace d i j)) = c₀ := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

/-- On vertices the tower of a map to the objects is the identity in the new directions and zero
in the others. -/
theorem towerHom_toObject_val {c₀ : Fin d → SimplexCategory} (v : c₀ ⟶ morphismIndex d 0)
    (i : ℕ) : ∀ (e : Fin (d + i)) x,
      ((towerHom v i e).toOrderHom x : ℕ) = if (e : ℕ) < i then (x : ℕ) else 0 := by
  induction i with
  | zero =>
    intro e x
    rw [if_neg (Nat.not_lt_zero _)]
    have h : (morphismIndex d 0 e).len = 0 :=
      congrArg SimplexCategory.len (morphismIndex_of_le (Nat.zero_le _))
    have hx := ((v e).toOrderHom x).isLt
    show ((v e).toOrderHom x : ℕ) = 0
    omega
  | succ i ih =>
    intro e
    induction e using Fin.cases with
    | zero => exact fun x => (if_pos i.succ_pos).symm
    | succ e =>
      intro x
      exact (ih e x).trans (if_congr (by simp) rfl rfl)

/-- The identity of a tower is not in its part when that of its bottom is not. -/
theorem not_towerPart_id {c₀ : Fin d → SimplexCategory} {B₀ : UnitPart c₀}
    (h : ¬ B₀.Mem (𝟙 c₀)) (i : ℕ) : ¬ (towerPart B₀ i).Mem (𝟙 (towerIndex c₀ i)) := by
  induction i with
  | zero => exact h
  | succ i ih => exact not_extendPart_id ih

/-- **The suspended cell in the product**: the tower of the map to the objects and the cell. -/
theorem iterSuspProductIso_towerCell (F : Local.Diagram d) {c₀ : Fin d → SimplexCategory}
    (a : (F.obj (topIndex c₀)) _⦋0⦌) (i : ℕ) :
    (show (pointedProductObj (towerPart (objectPart d) i)
        (restrictIndex (shiftPlace d i) ⋙ F)
        (topIndex (towerIndex c₀ i))).obj (op ⦋0⦌) from
      ((iterSuspProductIso F i).hom.app _).app _ (towerCell a i)).1 =
      (towerHom (toObjectIndex c₀) i,
        (F.map (eqToHom (congrArg topIndex (towerIndex_shiftPlace c₀ i)).symm)).app (op ⦋0⦌)
          a) := by
  induction i with
  | zero =>
    refine Prod.ext rfl ?_
    show a = (F.map (eqToHom rfl)).app (op ⦋0⦌) a
    rw [eqToHom_refl, F.map_id]
    rfl
  | succ i ih =>
    exact congrArg (fun q : (towerIndex c₀ i ⟶ towerIndex (morphismIndex d 0) i) ×
        (F.obj ((restrictIndex (shiftPlace d i)).obj (topIndex (towerIndex c₀ i)))) _⦋0⦌ =>
      (arrowOverMap q.1, q.2)) ih

end CobordismSingularities.Looping
