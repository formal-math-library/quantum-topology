import Canon.Bridge.Proofs.CGP.SlicedClass
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.RibbonGraph.RibbonLaw

/-!
# Classes of sliced diagrams that remember the bracketing of coupons

An expression in elementary graphs gives a class of sliced diagrams whose coupons are coloured by
morphisms together with the bracketed rows of their bases.  Every reading of expressions in a
ribbon category that has the pairings of duals as cups and caps factors through this class by the
evaluation of sliced diagrams.  For the reading by drawings this says that expressions with one
such class are drawn by isomorphic diagrams; for the reading by sliced diagrams with morphisms as
coupons it says that they have one class there.

## Main definitions and results

* `RibbonDiagramB.OtherBridge.BracketedColour`: the colours of coupons with their rows.
* `RibbonDiagramB.OtherBridge.rowsReading`: the class of sliced diagrams of an expression.
* `RibbonDiagramB.OtherBridge.RibbonReading`: readings with the pairings as cups and caps.
* `RibbonDiagramB.OtherBridge.RibbonReading.map_value`: they factor through the class.
* `RibbonDiagramB.OtherBridge.drawnReading`, `RibbonDiagramB.OtherBridge.slicedReading`: the two.
* `RibbonDiagramB.OtherBridge.sliced_eq_of_rowsValue_eq`: one class, one class of sliced diagrams.
* `RibbonDiagramB.OtherBridge.isomorphic_of_rowsValue_eq`: one class, isomorphic drawings.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Functor.OplaxMonoidal (δ η)

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colour of a coupon together with the bracketed rows of its two bases. -/
structure BracketedColour (s t : List (TangleEnd C)) : Type max u v where
  /-- The row of the lower base. -/
  source : FreeMonoidalCategory (C × Bool)
  /-- The row of the upper base. -/
  target : FreeMonoidalCategory (C × Bool)
  ends_source : ends source = s
  ends_target : ends target = t
  /-- The colour. -/
  colour : obj source ⟶ obj target

variable {C}

/-- A signed colour as a line with one end. -/
abbrev endLine (a : C × Bool) : DiagramCategory C (BracketedColour C) := ⟨[a]⟩

/-- The line of a row consists of its entries. -/
theorem ends_project_endLine : ∀ X : FreeMonoidalCategory (C × Bool),
    ((FreeMonoidalCategory.project endLine).obj X).ends = ends X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (· ++ ·) (ends_project_endLine X) (ends_project_endLine Y)

/-- Cups, caps and coupons as classes of sliced diagrams. -/
def rowsReading : Interpretation C (DiagramCategory C (BracketedColour C)) where
  point := endLine
  twist := RibbonCategory.twist
  cup V := homMk (ofGenerator (.cup (V, true)))
  cap V := homMk (ofGenerator (.cap (V, false)))
  coupon X Y f :=
    homMk (X := (FreeMonoidalCategory.project endLine).obj X)
      (Y := (FreeMonoidalCategory.project endLine).obj Y)
      (ofGenerator (Generator.coupon (κ := C) (Coupon := BracketedColour C)
        (s := ((FreeMonoidalCategory.project endLine).obj X).ends)
        (t := ((FreeMonoidalCategory.project endLine).obj Y).ends)
        ⟨X, Y, (ends_project_endLine X).symm, (ends_project_endLine Y).symm, f⟩))

variable (C) in
/-- A reading of expressions in a ribbon category whose objects of downward ends are the duals of
those of upward ends and whose cups and caps are their pairings. -/
structure RibbonReading (D : Type u₁) [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] [RibbonCategory D] extends Interpretation C D where
  endObject_eq : ∀ a : C × Bool, endObject (fun V => point (V, true)) a = point a
  twist_eq : ∀ A : D, (twist A).hom = (RibbonCategory.twist A).hom
  coevaluation_eq : ∀ V : C, η_ (point (V, true)) (point (V, true))ᘁ ≫
    (𝟙 (point (V, true)) ⊗ₘ eqToHom (endObject_eq (V, false))) = cup V
  evaluation_eq : ∀ V : C, ε_ (point (V, true)) (point (V, true))ᘁ =
    (eqToHom (endObject_eq (V, false)) ⊗ₘ 𝟙 (point (V, true))) ≫ cap V

namespace RibbonReading

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D] (J : RibbonReading C D)

/-- The object of an upward end. -/
abbrev up (V : C) : D := J.point (V, true)

/-- The product of the ends of a row is the product of their objects. -/
def endsRowIso : ∀ X : FreeMonoidalCategory (C × Bool),
    endsObject J.up (ends X) ≅ (FreeMonoidalCategory.project J.point).obj X
  | .of a => ρ_ _ ≪≫ eqToIso (J.endObject_eq a)
  | .unit => Iso.refl _
  | .tensor X Y => tensorListAppendIso (endObject J.up) (ends X) (ends Y) ≪≫
      (endsRowIso X ⊗ᵢ endsRowIso Y)

/-- What a coupon stands for. -/
def boxMap ⦃s t : List (TangleEnd C)⦄ (box : BracketedColour C s t) :
    endsObject J.up s ⟶ endsObject J.up t :=
  eqToHom (congrArg (endsObject J.up) box.ends_source.symm) ≫ (J.endsRowIso box.source).hom ≫
    J.coupon box.source box.target box.colour ≫
      (J.endsRowIso box.target).inv ≫ eqToHom (congrArg (endsObject J.up) box.ends_target)

/-- The evaluation of sliced diagrams. -/
abbrev functor : DiagramCategory C (BracketedColour C) ⥤ D :=
  DiagramCategory.evaluation (respectsCouponMoves J.up J.boxMap)

/-- The image of the line of a row. -/
abbrev lineObjIso (X : FreeMonoidalCategory (C × Bool)) :
    J.functor.obj ((FreeMonoidalCategory.project endLine).obj X) ≅
      (FreeMonoidalCategory.project J.point).obj X :=
  projectIso J.functor endLine J.point (fun a => ρ_ _ ≪≫ eqToIso (J.endObject_eq a)) X

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D] in
/-- Comultiplications of products of lists do not see equal lists. -/
theorem tensorListAppendIso_congr (F : C × Bool → D) {s s' t t' : List (C × Bool)} (h : s = s')
    (h' : t = t') :
    (tensorListAppendIso F s t).hom =
      eqToHom (congrArg₂ (fun a b => Canon.tensorList F (a ++ b)) h h') ≫
        (tensorListAppendIso F s' t').hom ≫
          (eqToHom (congrArg (Canon.tensorList F) h).symm ⊗ₘ
            eqToHom (congrArg (Canon.tensorList F) h').symm) := by
  subst h h'
  simp

/-- The image of the line of a row is the product of its ends. -/
theorem lineObjIso_hom_eq : ∀ X : FreeMonoidalCategory (C × Bool),
    (J.lineObjIso X).hom =
      eqToHom (congrArg (endsObject J.up) (ends_project_endLine X)) ≫ (J.endsRowIso X).hom
  | .of a => (Category.id_comp _).symm
  | .unit => (Category.id_comp _).symm
  | .tensor X Y => by
    refine (congrArg₂ (fun p q => δ J.functor _ _ ≫ (p ⊗ₘ q))
      (lineObjIso_hom_eq X) (lineObjIso_hom_eq Y)).trans ?_
    refine (congrArg (· ≫ _) (tensorListAppendIso_congr (endObject J.up)
      (ends_project_endLine X) (ends_project_endLine Y))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (tensorHom_comp_tensorHom _ _ _ _).trans ?_
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D] in
/-- An identification taken back and forth cancels at the end of a composite. -/
theorem conj_cancel {w x x' y y' z : D} (p : w ⟶ x) (a : x ⟶ x') (m : x' ⟶ y') (b : y ≅ y')
    (h : y = z) (h' : z = y) :
    (p ≫ a ≫ m ≫ b.inv ≫ eqToHom h) ≫ eqToHom h' ≫ b.hom = (p ≫ a) ≫ m := by
  subst h
  simp

/-- The evaluation carries the class of an expression to its value. -/
theorem map_value {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    J.functor.map (rowsReading.value T) ≫ (J.lineObjIso Y).hom =
      (J.lineObjIso X).hom ≫ J.toInterpretation.value T := by
  have hR := isRibbonFunctor_evaluation (respectsCouponMoves J.up J.boxMap)
  refine Interpretation.map_value J.functor rowsReading J.toInterpretation _ hR.map_braiding
    (fun A => (hR.map_twist A).trans (J.twist_eq _).symm)
    (fun {A B} f => by rw [J.twist_eq, J.twist_eq]; exact RibbonCategory.twist_naturality f)
    ?_ ?_ ?_ T
  · intro V
    refine (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans ?_
    rw [← J.coevaluation_eq]
    show (η_ (J.up V) (J.up V)ᘁ ≫ J.up V ◁ (ρ_ (J.up V)ᘁ).inv) ≫
        (tensorListAppendIso (endObject J.up) [(V, true)] [(V, false)]).hom ≫
          (((ρ_ (J.up V)).hom ≫ 𝟙 (J.up V)) ⊗ₘ
            ((ρ_ (J.up V)ᘁ).hom ≫ eqToHom (J.endObject_eq (V, false)))) =
      𝟙 (𝟙_ D) ≫ η_ (J.up V) (J.up V)ᘁ ≫
        (𝟙 (J.up V) ⊗ₘ eqToHom (J.endObject_eq (V, false)))
    simp [tensorListAppendIso_cons, tensorListAppendIso_nil, endObject]
    monoidal
  · intro V
    refine (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans ?_
    show ((J.up V)ᘁ ◁ (ρ_ (J.up V)).hom ≫ ε_ (J.up V) (J.up V)ᘁ) ≫ 𝟙 (𝟙_ D) =
      ((tensorListAppendIso (endObject J.up) [(V, false)] [(V, true)]).hom ≫
          (((ρ_ (J.up V)ᘁ).hom ≫ eqToHom (J.endObject_eq (V, false))) ⊗ₘ
            ((ρ_ (J.up V)).hom ≫ 𝟙 (J.up V)))) ≫ J.cap V
    rw [J.evaluation_eq]
    simp [tensorListAppendIso_cons, tensorListAppendIso_nil, endObject]
    monoidal
  · intro X Y f
    refine (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans ?_
    show J.boxMap _ ≫ (J.lineObjIso Y).hom = (J.lineObjIso X).hom ≫ J.coupon X Y f
    rw [lineObjIso_hom_eq, lineObjIso_hom_eq]
    exact conj_cancel _ _ _ _ _ _

/-- Expressions with one class of sliced diagrams have one value. -/
theorem value_eq_of_rowsValue_eq {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : rowsReading.value T = rowsReading.value T') :
    J.toInterpretation.value T = J.toInterpretation.value T' := by
  refine (cancel_epi (J.lineObjIso X).hom).1 ?_
  exact (J.map_value T).symm.trans
    ((congrArg (fun m => J.functor.map m ≫ _) h).trans (J.map_value T'))

end RibbonReading

section Drawn

variable (k : Type w) [CommRing k]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory

/-- The ribbon category of classes of ribbon diagrams over the square. -/
@[instance_reducible]
def classRibbonCategory : RibbonCategory (RibbonCat k C) :=
  TensorCat.toOtherRibbonCategory (RibbonCat.twistIso k C) (RibbonCat.isRibbon_twistIso k C)

attribute [local instance] classRibbonCategory

/-- The object of an upward end. -/
abbrev upPoint (V : C) : RibbonCat k C := pointObject k (V, true)

/-- The object of an end is its centre point. -/
theorem endObject_eq_pointObject : ∀ a : C × Bool,
    endObject (upPoint k) a = pointObject k a
  | (_, true) => rfl
  | (V, false) => Boundary.eq_of_pts_eq (dual_point_pts V true)

/-- Equal boundaries and equal figures give one arrow. -/
theorem toHom_comp_eqToHom {A B B' : RibbonCat k C} (h : B = B') (D : Diagram A B)
    (D' : Diagram A B') (hf : D'.figure = D.figure) :
    CategoryStruct.comp (show A ⟶ B from D.toHom k) (eqToHom h) =
      (show A ⟶ B' from D'.toHom k) := by
  subst h
  exact (Category.comp_id _).trans (Diagram.toHom_eq_of_figure_eq k hf)

/-- Equal boundaries and equal figures give one arrow, at the source. -/
theorem eqToHom_comp_toHom {A A' B : RibbonCat k C} (h : A' = A) (D : Diagram A B)
    (D' : Diagram A' B) (hf : D'.figure = D.figure) :
    CategoryStruct.comp (eqToHom h) (show A ⟶ B from D.toHom k) =
      (show A' ⟶ B from D'.toHom k) := by
  subst h
  exact (Category.id_comp _).trans (Diagram.toHom_eq_of_figure_eq k hf)

/-- The unit of the duality of a centre point is the drawing of the cup. -/
theorem coevaluation_eq_cup (V : C) :
    η_ (upPoint k V) (upPoint k V)ᘁ ≫
        (𝟙 (upPoint k V) ⊗ₘ eqToHom (endObject_eq_pointObject k (V, false))) =
      (classReading k).cup V := by
  have hc : Boundary.IsPush (RibbonDiagramB.point (V, true)) 0 :=
    Boundary.isPush_zero_point _ RibbonDiagramB.centre_mem_openSquare V true
  obtain ⟨E, hE⟩ := exists_diagram_arcs true _ hc Boundary.empty
    ((RibbonDiagramB.point (V, true)).tensor (RibbonDiagramB.point (V, true)).dual) rfl rfl
  have e : η_ (upPoint k V) (upPoint k V)ᘁ = _ := RibbonCat.capHom_eq k _ hc hE
  refine (congrArg₂ (· ≫ ·) e (tensorHom_eqToHom (h := (rfl : upPoint k V = upPoint k V))
    (h' := endObject_eq_pointObject k (V, false)))).trans ?_
  refine (toHom_comp_eqToHom k _ E _ ((isDrawn_cup V).choose_spec.trans hE.symm)).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The counit of the duality of a centre point is the drawing of the cap. -/
theorem evaluation_eq_cap (V : C) :
    ε_ (upPoint k V) (upPoint k V)ᘁ =
      (eqToHom (endObject_eq_pointObject k (V, false)) ⊗ₘ 𝟙 (upPoint k V)) ≫
        (classReading k).cap V := by
  have hc : Boundary.IsPush (RibbonDiagramB.point (V, true)) 0 :=
    Boundary.isPush_zero_point _ RibbonDiagramB.centre_mem_openSquare V true
  obtain ⟨E, hE⟩ := exists_diagram_arcs false _ hc
    ((RibbonDiagramB.point (V, true)).dual.tensor (RibbonDiagramB.point (V, true))) Boundary.empty
    rfl rfl
  have e : ε_ (upPoint k V) (upPoint k V)ᘁ = _ := RibbonCat.cupHom_eq k _ hc hE
  refine e.trans (Eq.trans ?_ (congrArg (· ≫ _) (tensorHom_eqToHom
    (h := endObject_eq_pointObject k (V, false)) (h' := (rfl : upPoint k V = upPoint k V))).symm))
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact (eqToHom_comp_toHom k _ _ E (hE.trans (isDrawn_cap V).choose_spec.symm)).symm

/-- The reading by drawings, with the pairings of duals. -/
def drawnReading : RibbonReading C (RibbonCat k C) where
  toInterpretation := classReading k
  endObject_eq := endObject_eq_pointObject k
  twist_eq _ := rfl
  coevaluation_eq := coevaluation_eq_cup k
  evaluation_eq := evaluation_eq_cap k

/-- Expressions with one class of sliced diagrams are drawn by isomorphic diagrams. -/
theorem isomorphic_of_rowsValue_eq {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : rowsReading.value T = rowsReading.value T')
    {D D' : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure)
    (hD' : D'.figure = T'.figure) : D.Isomorphic D' :=
  isomorphic_of_value_eq ((drawnReading ℤ).value_eq_of_rowsValue_eq h) hD hD'

end Drawn

section Sliced

variable [BraidedCategory C] [RibbonCategory C]

omit [BraidedCategory C] [RibbonCategory C] in
/-- A downward end is the dual of the upward one. -/
theorem endObject_eq_point : ∀ a : C × Bool, endObject (fun V => point (V, true)) a = point a
  | (_, true) => rfl
  | (_, false) => rfl

/-- The reading by sliced diagrams with morphisms as coupons. -/
def slicedReading : RibbonReading C (DiagramCategory C (CouponColour C)) where
  point := point
  twist := RibbonCategory.twist
  cup V := homMk (ofGenerator (.cup (V, true)))
  cap V := homMk (ofGenerator (.cap (V, false)))
  coupon X Y f := sliced (RibbonDiagramB.coupon X Y f)
  endObject_eq := endObject_eq_point
  twist_eq _ := rfl
  coevaluation_eq V := by
    refine (congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans ((Category.comp_id _).trans ?_)
    exact homMk_eq_of_slices rfl
  evaluation_eq V := by
    refine Eq.trans ?_ ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
    exact homMk_eq_of_slices rfl

/-- The value of an expression in that reading is its class. -/
theorem value_slicedReading {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    slicedReading.toInterpretation.value T = sliced T := by
  induction T with
  | id X => rfl
  | comp f g hf hg => exact congrArg₂ (· ≫ ·) hf hg
  | tensor f g hf hg => exact congrArg₂ (· ⊗ₘ ·) hf hg
  | struct s => rfl
  | crossing X Y => rfl
  | crossingInv X Y => rfl
  | twist X => rfl
  | twistInv X => rfl
  | cup V => rfl
  | cap V => rfl
  | coupon X Y f => rfl

/-- Expressions with one bracketed class have one class of sliced diagrams. -/
theorem sliced_eq_of_rowsValue_eq {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : rowsReading.value T = rowsReading.value T') :
    sliced T = sliced T' :=
  (value_slicedReading T).symm.trans
    ((slicedReading.value_eq_of_rowsValue_eq h).trans (value_slicedReading T'))

end Sliced

end RibbonDiagramB.OtherBridge

end
