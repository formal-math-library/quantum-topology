import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalentDiagrams
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Interval

/-!
# The components of the ∞-groupoid of rigid braided categories

Equivalent families of calculi over a point are joined by families over the interval.  Conversely, a
family over the interval has equivalent values at its two ends: the cell with its parameters
doubled, one copy over each end, includes both.

## Main results

* `Supplements.mk_eq_of_areEquivalent`: equivalent diagrams lie in one component.
* `Supplements.areEquivalent_values_of_mk_eq`: calculi in one component have equivalent values.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

/-! ### Equivalent diagrams -/

/-- The solidly framed boxes over a vertex of the interval. -/
abbrev solidFramings.endpoint (i : Fin 2) : solidFramings ⦋0⦌ ⟶ solidFramings ⦋1⦌ :=
  solidFramings.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)

open Classical in
/-- A family over the interval is isomorphic to one with given isomorphic ends. -/
theorem exists_iso_endpoints {W : (solidFramings ⦋1⦌).Elements ⥤ SSet.{0}}
    {F₀ F₁ : (solidFramings ⦋0⦌).Elements ⥤ SSet.{0}}
    (e₀ : CategoryOfElements.map (solidFramings.endpoint 0) ⋙ W ≅ F₀)
    (e₁ : CategoryOfElements.map (solidFramings.endpoint 1) ⋙ W ≅ F₁) :
    ∃ W' : (solidFramings ⦋1⦌).Elements ⥤ SSet.{0}, Nonempty (W ≅ W') ∧
      CategoryOfElements.map (solidFramings.endpoint 0) ⋙ W' = F₀ ∧
      CategoryOfElements.map (solidFramings.endpoint 1) ⋙ W' = F₁ := by
  let q (x : (solidFramings ⦋1⦌).Elements) : (solidFramings ⦋0⦌).Elements :=
    ⟨x.1, (x.2.1, OrderHom.const _ 0)⟩
  let e (x : (solidFramings ⦋1⦌).Elements) {i : Fin 2} (h : x.2.2 = OrderHom.const _ i) :
      W.obj x ≅ (CategoryOfElements.map (solidFramings.endpoint i) ⋙ W).obj (q x) :=
    eqToIso (congrArg (fun σ => W.obj ⟨x.1, (x.2.1, σ)⟩) h)
  let Z (x : (solidFramings ⦋1⦌).Elements) : Σ Z, (W.obj x ≅ Z) :=
    if h : x.2.2 = OrderHom.const _ 0 then ⟨F₀.obj (q x), e x h ≪≫ e₀.app (q x)⟩
    else if h : x.2.2 = OrderHom.const _ 1 then ⟨F₁.obj (q x), e x h ≪≫ e₁.app (q x)⟩
    else ⟨W.obj x, Iso.refl _⟩
  refine ⟨W.copyObj (fun x => (Z x).1) (fun x => (Z x).2), ⟨Functor.isoCopyObj _ _ _⟩,
    copyObj_eq (G := CategoryOfElements.map (solidFramings.endpoint 0) ⋙ W) e₀ (Z := fun y => Z _)
      fun y => ?_,
    copyObj_eq (G := CategoryOfElements.map (solidFramings.endpoint 1) ⋙ W) e₁ (Z := fun y => Z _)
      fun y => ?_⟩
  · obtain ⟨J, g, τ⟩ := y
    obtain rfl : τ = OrderHom.const _ 0 :=
      OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    refine (dif_pos rfl).trans (Sigma.ext rfl (heq_of_eq (Iso.ext ?_)))
    exact Category.id_comp _
  · obtain ⟨J, g, τ⟩ := y
    obtain rfl : τ = OrderHom.const _ 0 :=
      OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    have hne : OrderHom.const (Fin (J.unop.cell.dim + 1)) (1 : Fin 2) ≠ OrderHom.const _ 0 :=
      fun h => one_ne_zero (DFunLike.congr_fun h 0)
    refine (dif_neg hne).trans ((dif_pos rfl).trans (Sigma.ext rfl (heq_of_eq (Iso.ext ?_))))
    exact Category.id_comp _

/-- Calculi that are isomorphic to the ends of a family over the interval lie in one component. -/
theorem mk_eq_of_iso {W : (solidFramings ⦋1⦌).Elements ⥤ SSet.{0}} (hW : IsCalculusFamily W)
    {x y : Brd _⦋0⦌} (e₀ : CategoryOfElements.map (solidFramings.endpoint 0) ⋙ W ≅ x.1)
    (e₁ : CategoryOfElements.map (solidFramings.endpoint 1) ⋙ W ≅ y.1) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨W', ⟨e⟩, h₀, h₁⟩ := exists_iso_endpoints e₀ e₁
  refine SSet.π₀.sound (SSet.Edge.mk (⟨W', hW.of_iso e⟩ : Brd _⦋1⦌) (Subtype.ext ?_)
    (Subtype.ext ?_))
  · rw [← h₀, solidFramings.endpoint, ← SimplexCategory.δ_one_eq_const]
    rfl
  · rw [← h₁, solidFramings.endpoint, ← SimplexCategory.δ_zero_eq_const]
    rfl

/-- If one calculus includes in another by weak equivalences, they lie in one component. -/
theorem mk_eq_of_mono {x y : Brd _⦋0⦌} (w : x.1 ⟶ y.1) [Mono w]
    (hw : ∀ d, IsWeakEquivalence (w.app d)) : SSet.π₀.mk x = SSet.π₀.mk y := by
  let π : solidFramings ⦋1⦌ ⟶ solidFramings ⦋0⦌ := solidFramings.map (SimplexCategory.σ 0)
  let F := CategoryOfElements.map π ⋙ x.1
  let M := CategoryOfElements.map π ⋙ y.1
  let v : F ⟶ M := Functor.whiskerLeft (CategoryOfElements.map π) w
  have (d : (solidFramings ⦋1⦌).Elements) : Mono (v.app d) := inferInstanceAs (Mono (w.app _))
  have : Mono v := NatTrans.mono_of_mono_app _
  let A (d : (solidFramings ⦋1⦌).Elements) : Prop := d.2.2 = OrderHom.const _ 0
  have hA {d d' : (solidFramings ⦋1⦌).Elements} (f : d ⟶ d') (hd : A d) : A d' := by
    change d'.2.2 = _
    rw [← f.2]
    exact congrArg (fun σ => OrderHom.comp σ (Picture.tube f.1.unop).param) hd
  let S (d : (solidFramings ⦋1⦌).Elements) : (M.obj d).Subcomplex :=
    { obj := fun m => {c | ∀ d' (f : d ⟶ d'), A d' → ∃ b, (v.app d').app m b = (M.map f).app m c}
      map := fun {m m'} θ c hc d' f hd' => by
        obtain ⟨b, hb⟩ := hc d' f hd'
        refine ⟨(F.obj d').map θ b, ?_⟩
        rw [NatTrans.naturality_apply, hb]
        exact (NatTrans.naturality_apply (M.map f) θ c).symm }
  have hS {d d' : (solidFramings ⦋1⦌).Elements} (f : d ⟶ d') : S d ≤ (S d').preimage (M.map f) :=
    fun m c hc z g hz => by
      obtain ⟨b, hb⟩ := hc z (f ≫ g) hz
      exact ⟨b, hb.trans (congrArg (fun t => t.app m c) (M.map_comp f g))⟩
  have hM : IsCalculusFamily M := (Brd.map (SimplexCategory.σ (n := 0) 0).op y).2
  obtain ⟨h₁, h₂⟩ := isInjectivelyFibrant_subdiagram v hA hS
    (Brd.map (SimplexCategory.σ (n := 0) 0).op x).2.1 hM.1 (fun d => hw _) fun d m c => Iff.rfl
  have hwi (d) (m : SimplexCategoryᵒᵖ) : Function.Injective ((w.app d).app m) :=
    (mono_iff_injective _).1 inferInstance
  let τ₀ : CategoryOfElements.map (solidFramings.endpoint 0) ⋙ F ⟶
      CategoryOfElements.map (solidFramings.endpoint 0) ⋙ subdiagram M S hS :=
    { app := fun d =>
        { app := fun m => ↾fun b => ⟨(v.app _).app m b, fun d' f _ =>
            ⟨(F.map f).app m b, congrArg (fun t => t.app m b) (v.naturality f)⟩⟩
          naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun b =>
            Subtype.ext (NatTrans.naturality_apply (v.app _) θ b) }
      naturality := fun d d' f => NatTrans.ext <| funext fun m =>
        ConcreteCategory.hom_ext _ _ fun b => Subtype.ext (congrArg (fun t => t.app m b)
          (v.naturality ((CategoryOfElements.map (solidFramings.endpoint 0)).map f))) }
  have : IsIso τ₀ := isIso_of_bijective τ₀ fun d m => by
    refine ⟨fun b b' h => hwi _ m (congrArg Subtype.val h), fun c => ?_⟩
    obtain ⟨b, hb⟩ := c.2 _ (𝟙 _) rfl
    exact ⟨b, Subtype.ext (hb.trans (congrArg (fun t => t.app m c.1) (M.map_id _)))⟩
  let τ₁ : CategoryOfElements.map (solidFramings.endpoint 1) ⋙ subdiagram M S hS ⟶
      CategoryOfElements.map (solidFramings.endpoint 1) ⋙ M :=
    Functor.whiskerLeft (CategoryOfElements.map (solidFramings.endpoint 1)) (subdiagram.ι hS)
  have : IsIso τ₁ := isIso_of_bijective τ₁ fun d m => by
    refine ⟨Subtype.val_injective, fun c => ⟨⟨c, fun d' f hd' => ?_⟩, rfl⟩⟩
    exact absurd (DFunLike.congr_fun ((congrArg Prod.snd f.2).trans hd') 0) one_ne_zero
  have h (i : Fin 2) (z : Brd _⦋0⦌) :
      CategoryOfElements.map (solidFramings.endpoint i) ⋙ CategoryOfElements.map π ⋙ z.1 = z.1 := by
    have h' : (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    refine congrArg Subtype.val ((Brd.map_comp_apply (SimplexCategory.σ (n := 0) 0).op
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op z).symm.trans ?_)
    rw [← op_comp, h']
    exact Brd.map_id_apply _ z
  exact mk_eq_of_iso (hM.of_isWeakEquivalence' h₁ (subdiagram.ι hS) h₂)
    ((asIso τ₀).symm ≪≫ eqToIso (h 0 x)) (asIso τ₁ ≪≫ eqToIso (h 1 y))

/-- **Equivalent calculi lie in one component.** -/
theorem mk_eq_of_areEquivalent {x y : Brd _⦋0⦌} (h : AreEquivalent x.1 y.1) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨M, a, b, hM, ha, hb⟩ := h
  have hI := isInjectivelyFibrant_cobar hM
  have key (z : Brd _⦋0⦌) (c : z.1 ⟶ M) (hc : ∀ d, IsWeakEquivalence (c.app d))
      (hM' : IsCalculusFamily (cobar M)) :
      SSet.π₀.mk z = SSet.π₀.mk (⟨cobar M, hM'⟩ : Brd _⦋0⦌) := by
    obtain ⟨N, i, j, _, _, hi, hj, hN⟩ := exists_mono_mono (c ≫ cobar.unit M)
      fun d => (hc d).comp (cobar.isWeakEquivalence_unit_app M d)
    have hN' := hM'.of_isWeakEquivalence (hN hI) j hj
    exact (mk_eq_of_mono (y := ⟨N, hN'⟩) i hi).trans
      (mk_eq_of_mono (x := ⟨cobar M, hM'⟩) (y := ⟨N, hN'⟩) j hj).symm
  have hM' : IsCalculusFamily (cobar M) := x.2.of_isWeakEquivalence hI (a ≫ cobar.unit M)
    fun d => (ha d).comp (cobar.isWeakEquivalence_unit_app M d)
  exact (key x a ha hM').trans (key y b hb hM').symm

/-! ### Families over the interval -/

section Double

variable {l m n : ℕ}

/-- One of two copies of a simplex, put one after the other. -/
def copyOperator (n : ℕ) : Fin 2 → (Fin (n + 1) →o Fin (n + 1 + (n + 1)))
  | 0 => ⟨Fin.castAdd (n + 1), fun _ _ h => h⟩
  | 1 => ⟨Fin.natAdd (n + 1), fun _ _ h => Nat.add_le_add_left h _⟩

/-- A monotone map out of two copies of a simplex, from one out of each. -/
def glueCopies {α : Type*} [Preorder α] (f : Fin 2 → (Fin (n + 1) →o α))
    (h : ∀ i j, f 0 i ≤ f 1 j) : Fin (n + 1 + (n + 1)) →o α where
  toFun := Fin.addCases (f 0) (f 1)
  monotone' i j hij := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left]
        exact (f 0).monotone hij
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        exact h i j
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right j =>
        simp only [Fin.addCases_right]
        exact (f 1).monotone (Nat.le_of_add_le_add_left hij)

/-- A glued map restricts to the given ones. -/
theorem glueCopies_comp {α : Type*} [Preorder α] {f : Fin 2 → (Fin (n + 1) →o α)}
    (h : ∀ i j, f 0 i ≤ f 1 j) : ∀ i, (glueCopies f h).comp (copyOperator n i) = f i
  | 0 => OrderHom.ext _ _ (funext fun j => Fin.addCases_left (motive := fun _ => α) j)
  | 1 => OrderHom.ext _ _ (funext fun j => Fin.addCases_right (motive := fun _ => α) j)

/-- Maps out of two copies are equal when they are on each copy. -/
theorem ext_copyOperator {α : Type*} {f g : Fin (n + 1 + (n + 1)) → α}
    (h : ∀ i, f ∘ copyOperator n i = g ∘ copyOperator n i) : f = g := funext fun j => by
  induction j using Fin.addCases with
  | left j => exact congrFun (h 0) j
  | right j => exact congrFun (h 1) j

/-- The vertices of a simplex, from those of two copies. -/
def foldVertices (n : ℕ) : Fin (n + 1 + (n + 1)) → Fin (n + 1) :=
  Fin.addCases id id

/-- The copies fold to the simplex. -/
theorem foldVertices_copyOperator (n : ℕ) : ∀ i, foldVertices n ∘ copyOperator n i = id
  | 0 => funext fun j => Fin.addCases_left (motive := fun _ => Fin (n + 1)) j
  | 1 => funext fun j => Fin.addCases_right (motive := fun _ => Fin (n + 1)) j

/-- The operator to the interval that tells two copies of a simplex apart. -/
def copyIndex (n : ℕ) : Fin (n + 1 + (n + 1)) →o Fin 2 :=
  glueCopies (OrderHom.const _) fun _ _ => Fin.zero_le _

/-- A copy has its index. -/
theorem copyIndex_comp (n : ℕ) (i : Fin 2) :
    (copyIndex n).comp (copyOperator n i) = OrderHom.const _ i :=
  glueCopies_comp _ i

/-- An operator on both copies of a simplex. -/
def doubleOperator (θ : Fin (m + 1) →o Fin (n + 1)) :
    Fin (m + 1 + (m + 1)) →o Fin (n + 1 + (n + 1)) :=
  glueCopies (fun i => (copyOperator n i).comp θ) fun i _ =>
    (θ i).2.le.trans (Nat.le_add_right _ _)

/-- Operators respect the copies. -/
theorem doubleOperator_comp_copyOperator (θ : Fin (m + 1) →o Fin (n + 1)) (i : Fin 2) :
    (doubleOperator θ).comp (copyOperator m i) = (copyOperator n i).comp θ :=
  glueCopies_comp _ i

/-- Folding two copies is compatible with operators. -/
theorem foldVertices_doubleOperator (θ : Fin (m + 1) →o Fin (n + 1)) :
    foldVertices n ∘ doubleOperator θ = θ ∘ foldVertices m := ext_copyOperator fun i => by
  have h : doubleOperator θ ∘ copyOperator m i = copyOperator n i ∘ θ :=
    congrArg DFunLike.coe (doubleOperator_comp_copyOperator θ i)
  rw [Function.comp_assoc, h, ← Function.comp_assoc, foldVertices_copyOperator,
    Function.comp_assoc, foldVertices_copyOperator]
  rfl

/-- Operators keep the indices of the copies. -/
theorem copyIndex_comp_doubleOperator (θ : Fin (m + 1) →o Fin (n + 1)) :
    (copyIndex n).comp (doubleOperator θ) = copyIndex m :=
  DFunLike.coe_injective (ext_copyOperator fun i => congrArg DFunLike.coe <|
    (congrArg (copyIndex n).comp (doubleOperator_comp_copyOperator θ i)).trans
      ((congrArg (OrderHom.comp · θ) (copyIndex_comp n i)).trans (copyIndex_comp m i).symm))

/-- The identity on both copies. -/
theorem doubleOperator_id : doubleOperator (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) =
    OrderHom.id :=
  DFunLike.coe_injective (ext_copyOperator fun i =>
    congrArg DFunLike.coe (doubleOperator_comp_copyOperator _ i))

/-- A composite on both copies. -/
theorem doubleOperator_comp (θ' : Fin (m + 1) →o Fin (n + 1)) (θ : Fin (l + 1) →o Fin (m + 1)) :
    doubleOperator (θ'.comp θ) = (doubleOperator θ').comp (doubleOperator θ) :=
  DFunLike.coe_injective (ext_copyOperator fun i => congrArg DFunLike.coe <|
    (doubleOperator_comp_copyOperator (θ'.comp θ) i).trans
      ((congrArg (OrderHom.comp · θ) (doubleOperator_comp_copyOperator θ' i)).symm.trans
        (congrArg (doubleOperator θ').comp (doubleOperator_comp_copyOperator θ i)).symm))

end Double

/-- The cell with its parameters doubled. -/
def doubleCell : BoxCell ⥤ BoxCell where
  obj J := (⟨J.cell.dim + 1 + J.cell.dim, J.cell.len,
    fun i => (J.cell.I i).spatial (foldVertices J.cell.dim),
    fun i _ _ h s => J.cell.separated i h (ExtSimplex.map (foldVertices J.cell.dim) s)⟩ : Cell)
  map {J K} e := ⟨(doubleOperator e.1.1, e.1.2), fun i j s => by
    have h : ExtSimplex.map (foldVertices K.cell.dim) (ExtSimplex.map (doubleOperator e.1.1) s) =
        ExtSimplex.map e.1.1 (ExtSimplex.map (foldVertices J.cell.dim) s) := by
      rw [← ExtSimplex.map_comp, ← ExtSimplex.map_comp, foldVertices_doubleOperator]
    exact ⟨(congrArg ((K.cell.I i).a (e.1.2 i j)) h).trans_le
      (e.2 i j (ExtSimplex.map (foldVertices J.cell.dim) s)).1,
      (e.2 i j (ExtSimplex.map (foldVertices J.cell.dim) s)).2.trans_eq
        (congrArg ((K.cell.I i).b (e.1.2 i j)) h).symm⟩⟩
  map_id J := Subtype.ext (Prod.ext doubleOperator_id rfl)
  map_comp e e' := Subtype.ext (Prod.ext (doubleOperator_comp e'.1.1 e.1.1) rfl)

/-- The cell is included in its double in two ways. -/
def copyCell (i : Fin 2) : 𝟭 BoxCell ⟶ doubleCell where
  app J := ⟨(copyOperator J.cell.dim i, fun _ => OrderHom.id), fun k j s => by
    have h : ExtSimplex.map (foldVertices J.cell.dim)
        (ExtSimplex.map (copyOperator J.cell.dim i) s) = s := by
      rw [← ExtSimplex.map_comp, foldVertices_copyOperator, ExtSimplex.map_id]
    exact ⟨(congrArg ((J.cell.I k).a j) h).le, (congrArg ((J.cell.I k).b j) h).ge⟩⟩
  naturality _ _ e := Subtype.ext (Prod.ext (doubleOperator_comp_copyOperator e.1.1 i).symm rfl)

/-- An operator of cells keeps constant framings. -/
theorem map_operator {p : SimplexCategory} {J K : BoxCell} (o : J ⟶ K) (g : Matrix.rotationGroup 3)
    (σ : Fin (K.cell.dim + 1) →o Fin (p.len + 1)) :
    (solidFramings p).map (BoxCell.toPicture.map o).op (ContinuousMap.const _ g, σ) =
      (ContinuousMap.const _ g, σ.comp o.1.1) :=
  Prod.ext (ContinuousMap.ext fun _ => (congrArg (· * g) inv_one).trans (one_mul g)) rfl

/-- The doubled cells with their standard frames, one copy over each end of the interval. -/
def doubleFramed : BoxCellᵒᵖ ⥤ (solidFramings ⦋1⦌).Elements where
  obj J := ⟨op (BoxCell.toPicture.obj (doubleCell.obj J.unop)),
    (ContinuousMap.const _ 1, copyIndex J.unop.cell.dim)⟩
  map {_ _} e := ⟨(BoxCell.toPicture.map (doubleCell.map e.unop)).op,
    (map_operator _ 1 _).trans (Prod.ext rfl (copyIndex_comp_doubleOperator e.unop.1.1))⟩
  map_id J := Subtype.ext (((congrArg (fun f => (BoxCell.toPicture.map f).op)
    (doubleCell.map_id J.unop))).trans (congrArg Quiver.Hom.op (BoxCell.toPicture.map_id _)))
  map_comp e e' := Subtype.ext ((congrArg (fun f => (BoxCell.toPicture.map f).op)
    (doubleCell.map_comp e'.unop e.unop)).trans
      (congrArg Quiver.Hom.op (BoxCell.toPicture.map_comp _ _)))

/-- The doubled cell restricts to the cell over each end. -/
def toEnd (i : Fin 2) : doubleFramed ⟶ BoxCell.toFramed.op ⋙ solidFramings.atVertex i 1 where
  app J := ⟨(BoxCell.toPicture.map ((copyCell i).app J.unop)).op,
    (map_operator _ 1 _).trans (Prod.ext rfl (copyIndex_comp J.unop.cell.dim i))⟩
  naturality _ _ e := Subtype.ext ((congrArg Quiver.Hom.op
    (BoxCell.toPicture.map_comp _ _)).symm.trans ((congrArg (fun f => (BoxCell.toPicture.map f).op)
      ((copyCell i).naturality e.unop).symm).trans
        (congrArg Quiver.Hom.op (BoxCell.toPicture.map_comp _ _))))

/-- The values on cells over the two ends of an interval are equivalent. -/
theorem areEquivalent_endpoints {F : (solidFramings ⦋1⦌).Elements ⥤ SSet.{0}}
    (hF : IsCalculusFamily F) :
    AreEquivalent (BoxCell.toFramed.op ⋙ solidFramings.atVertex 0 1 ⋙ F)
      (BoxCell.toFramed.op ⋙ solidFramings.atVertex 1 1 ⋙ F) := by
  have h (i : Fin 2) (J : BoxCellᵒᵖ) : IsWeakEquivalence (F.map ((toEnd i).app J)) :=
    hF.2.1 ((copyCell i).app J.unop) (inferInstanceAs (IsIso (𝟙 (BoxCell.toIndex.obj J.unop)))) _
      rfl
  exact .of_span (fun _ => kanComplex_of_isInjectivelyFibrant hF.1 _)
    (Functor.whiskerRight (toEnd 0) F) (Functor.whiskerRight (toEnd 1) F) (h 0) (h 1)

/-- Calculi in one component have equivalent values on cells. -/
theorem areEquivalent_values_of_mk_eq {x y : Brd _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    AreEquivalent (BoxCell.toFramed.op ⋙ solidFramings.atVertex 0 1 ⋙ x.1)
      (BoxCell.toFramed.op ⋙ solidFramings.atVertex 0 1 ⋙ y.1) := by
  replace h := (SSet.π₀.mk_eq_mk_iff x y).1 h
  induction h with
  | rel x y e =>
    obtain ⟨⟨s, rfl, rfl⟩⟩ := e
    exact areEquivalent_endpoints s.2
  | refl x => exact .refl fun _ => kanComplex_of_isInjectivelyFibrant x.2.1 _
  | symm x y _ h => exact h.symm
  | trans x y z _ _ h h' => exact h.trans h'

end Supplements

end
