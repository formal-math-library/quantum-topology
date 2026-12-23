/-
Surroundings of a part beside a row, turned into surroundings beside the turned row of its source.
-/
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.RibbonDiagram.Figure
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Surroundings beside the turned row

In the category of ribbon diagrams over the square, a morphism into `P ⊗ X` from the unit is the
cap of `X` followed by a morphism on the dual of `X`, and braiding moves a part to the left of
what stands beside it.  All the morphisms used are classes of single diagrams, so surroundings
`(a, b)` of the parts `e` in `a ≫ P ◁ e ≫ b` give surroundings by single diagrams with the parts
in `a' ≫ e ▷ R ≫ b'`, where `R` is the turned row of the source of the parts.

## Main results

* `Export.exists_dualRow`: the turned row is isomorphic to the dual of the row by diagrams.
* `Export.exists_turned_surroundings`: surroundings beside the turned row.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

universe w v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [CommRing k]

/-- The morphism `f` of the category of ribbon diagrams is the class of one diagram. -/
def IsDiagramHom {A B : RibbonCat k C} (f : A ⟶ B) : Prop :=
  ∃ D : Diagram A B, D.toHom k = f

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory

/-- A composite of classes of diagrams is the class of a diagram. -/
theorem IsDiagramHom.comp {A B D : RibbonCat k C} {f : A ⟶ B} {g : B ⟶ D} (hf : IsDiagramHom f)
    (hg : IsDiagramHom g) : IsDiagramHom (f ≫ g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  obtain ⟨H, hH⟩ := F.exists_isStack G
  exact ⟨H, (RibbonCat.stackHom_toHom k hH).symm⟩

/-- Identities are classes of diagrams. -/
theorem IsDiagramHom.id (A : RibbonCat k C) : IsDiagramHom (𝟙 A) :=
  ⟨_, rfl⟩

/-- A juxtaposition of classes of diagrams is the class of a diagram. -/
theorem IsDiagramHom.tensor {A B A' B' : RibbonCat k C} {f : A ⟶ B} {g : A' ⟶ B'}
    (hf : IsDiagramHom f) (hg : IsDiagramHom g) : IsDiagramHom (f ⊗ₘ g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  obtain ⟨H, hH⟩ := F.exists_isTensor G
  exact ⟨H, (RibbonCat.tensorHom_toHom k hH).symm⟩

/-- A class of a diagram whiskered on the left is the class of a diagram. -/
theorem IsDiagramHom.whiskerLeft (P : RibbonCat k C) {A B : RibbonCat k C} {f : A ⟶ B}
    (hf : IsDiagramHom f) : IsDiagramHom (P ◁ f) :=
  (IsDiagramHom.id P).tensor hf

/-- A class of a diagram whiskered on the right is the class of a diagram. -/
theorem IsDiagramHom.whiskerRight {A B : RibbonCat k C} {f : A ⟶ B} (hf : IsDiagramHom f)
    (P : RibbonCat k C) : IsDiagramHom (f ▷ P) :=
  hf.tensor (IsDiagramHom.id P)

/-- The class of vertical ribbons carried along a straight slide is the class of a diagram. -/
theorem isDiagramHom_slideHom {m : ℕ} (A : Fin m → Boundary C) {c c' : Fin m → Block}
    (hc : Block.IsStrip c) (hc' : Block.IsStrip c') {X Y : Boundary C}
    (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts) :
    IsDiagramHom (A := (X : RibbonCat k C)) (B := Y) (RibbonCat.slideHom k A hc hc' hX hY) := by
  obtain ⟨E, hE⟩ := RibbonCat.exists_diagram_slide hc hc' hX hY
  exact ⟨E, (RibbonCat.slideHom_eq k hc hc' hX hY hE).symm⟩

/-- The associators are classes of diagrams. -/
theorem isDiagramHom_associator (A B D : RibbonCat k C) :
    IsDiagramHom (α_ A B D).hom ∧ IsDiagramHom (α_ A B D).inv :=
  ⟨isDiagramHom_slideHom ![A, B, D] Block.isStrip_assoc_source Block.isStrip_assoc_target
      (Boundary.tensor_tensor_pts A B D) (Boundary.tensor_tensor_pts' A B D),
    isDiagramHom_slideHom ![A, B, D] Block.isStrip_assoc_target Block.isStrip_assoc_source
      (Boundary.tensor_tensor_pts' A B D) (Boundary.tensor_tensor_pts A B D)⟩

/-- The unitors are classes of diagrams. -/
theorem isDiagramHom_unitors (A : RibbonCat k C) :
    (IsDiagramHom (λ_ A).hom ∧ IsDiagramHom (λ_ A).inv) ∧
      IsDiagramHom (ρ_ A).hom ∧ IsDiagramHom (ρ_ A).inv :=
  have hl := Block.isStrip_single Block.isRect_lHalf
  have hr := Block.isStrip_single Block.isRect_rHalf
  have h₁ := Block.isStrip_single Block.isRect_one
  have hA := Boundary.pts_eq_iUnion_one (A := (A : Boundary C))
  ⟨⟨isDiagramHom_slideHom _ hr h₁ (Boundary.empty_tensor_pts A) hA,
      isDiagramHom_slideHom _ h₁ hr hA (Boundary.empty_tensor_pts A)⟩,
    isDiagramHom_slideHom _ hl h₁ (Boundary.tensor_empty_pts A) hA,
    isDiagramHom_slideHom _ h₁ hl hA (Boundary.tensor_empty_pts A)⟩

/-- The braidings are classes of diagrams. -/
theorem isDiagramHom_braiding (A B : RibbonCat k C) :
    IsDiagramHom (β_ A B).hom ∧ IsDiagramHom (β_ A B).inv := by
  constructor
  · obtain ⟨E, -, hE⟩ := RibbonCat.exists_diagram_braiding_eq k (A : Boundary C) B
    exact ⟨E, hE.symm⟩
  · have h := RibbonCat.pts_cross_zero (A : Boundary C) B
    have h' := RibbonCat.pts_cross_one (A : Boundary C) B
    have hP := Block.isPath_cross.rev
    have hX : (Boundary.tensor (B : Boundary C) A).pts = ⋃ j, Boundary.movePt
        (Block.rev (fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
          Block.cross Block.back Block.rHalf Block.lHalf t]) 0 j) ''
          (![(A : Boundary C), B] j).pts := by
      rw [Block.rev_zero]; exact h'
    have hY : (Boundary.tensor (A : Boundary C) B).pts = ⋃ j, Boundary.movePt
        (Block.rev (fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
          Block.cross Block.back Block.rHalf Block.lHalf t]) 1 j) ''
          (![(A : Boundary C), B] j).pts := by
      rw [Block.rev_one]; exact h
    obtain ⟨E, hE⟩ := exists_diagram_tubeFigure ![(A : Boundary C), B] hP _ _ hX hY
    exact ⟨E, (RibbonCat.pathHom_eq k hP hX hY hE).symm⟩

/-- The isomorphism of equal boundaries is the class of a diagram. -/
theorem isDiagramHom_eqToHom {A B : RibbonCat k C} (h : A = B) : IsDiagramHom (eqToHom h) := by
  subst h
  exact IsDiagramHom.id A

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Boundaries with the same points are equal. -/
theorem boundary_ext {A B : Boundary C} (h : A.pts = B.pts) : A = B := by
  cases A
  cases B
  cases h
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of a juxtaposition of boundaries is the juxtaposition of their duals. -/
theorem dual_tensor_eq (A B : Boundary C) : (A.tensor B).dual = A.dual.tensor B.dual := by
  refine boundary_ext ?_
  show _ '' (_ '' A.pts ∪ _ '' B.pts) = _ '' (_ '' A.pts) ∪ _ '' (_ '' B.pts)
  simp only [image_union, image_image]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of one centred point is the point turned. -/
theorem dual_point_eq (e : C × Bool) : (point e).dual = point (e.1, !e.2) := by
  refine boundary_ext ?_
  show _ '' {_} = _
  rw [image_singleton]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of the empty boundary is empty. -/
theorem dual_empty_eq : (Boundary.empty : Boundary C).dual = Boundary.empty := by
  refine boundary_ext ?_
  show _ '' (∅ : Set _) = ∅
  rw [image_empty]

variable (k) in
/-- The boundary of a sequence bracketed to the right and closed by the empty row, as an object
of the category of ribbon diagrams. -/
abbrev rowBoundary (l : List (C × Bool)) : RibbonCat k C :=
  boundary (l.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)

variable (k) in
/-- The boundary of one centred point, as an object of the category of ribbon diagrams. -/
abbrev pointBoundary (e : C × Bool) : RibbonCat k C :=
  point e

variable (k) in
/-- The dual of the boundary of a sequence, as an object of the category of ribbon diagrams. -/
abbrev dualRowBoundary (l : List (C × Bool)) : RibbonCat k C :=
  Boundary.dual (rowBoundary k l)

/-- The boundary of a sequence bracketed to the right, with one entry more at its end, is the
boundary of the sequence beside the point of that entry, by diagrams. -/
theorem exists_row_append (x : C × Bool) : ∀ l : List (C × Bool),
    ∃ v : rowBoundary k (l ++ [x]) ≅ rowBoundary k l ⊗ pointBoundary k x,
      IsDiagramHom v.hom ∧ IsDiagramHom v.inv
  | [] => by
    obtain ⟨⟨hl, hl'⟩, hr, hr'⟩ := isDiagramHom_unitors (pointBoundary k x)
    exact ⟨ρ_ _ ≪≫ (λ_ _).symm, hr.comp hl', hl.comp hr'⟩
  | y :: l => by
    obtain ⟨v, hv, hv'⟩ := exists_row_append x l
    exact ⟨whiskerLeftIso (pointBoundary k y) v ≪≫ (α_ _ _ _).symm,
      (IsDiagramHom.whiskerLeft _ hv).comp (isDiagramHom_associator _ _ _).2,
      (isDiagramHom_associator _ _ _).1.comp (IsDiagramHom.whiskerLeft _ hv')⟩

/-- **The turned row is the dual of the row, by diagrams.**  The row of the turned ends of a
sequence, backwards and with every direction reversed, is isomorphic to the dual of the row of
the sequence by classes of single diagrams. -/
theorem exists_dualRow : ∀ s : List (C × Bool),
    ∃ u : rowBoundary k (s.reverse.map fun e => (e.1, !e.2)) ≅ dualRowBoundary k s,
      IsDiagramHom u.hom ∧ IsDiagramHom u.inv
  | [] =>
    have h : rowBoundary k ([] : List (C × Bool)) = dualRowBoundary k [] := dual_empty_eq.symm
    ⟨eqToIso h, isDiagramHom_eqToHom h, isDiagramHom_eqToHom h.symm⟩
  | e :: s => by
    obtain ⟨u, hu, hu'⟩ := exists_dualRow s
    obtain ⟨v, hv, hv'⟩ := exists_row_append (k := k) (e.1, !e.2)
      (s.reverse.map fun e => (e.1, !e.2))
    let E := pointBoundary k (e.1, !e.2)
    have h₁ : rowBoundary k ((e :: s).reverse.map fun e => (e.1, !e.2)) =
        rowBoundary k ((s.reverse.map fun e => (e.1, !e.2)) ++ [(e.1, !e.2)]) := by simp
    have h₂ : E ⊗ dualRowBoundary k s = dualRowBoundary k (e :: s) :=
      ((dual_tensor_eq (point e) (rowBoundary k s : Boundary C)).trans
        (congrArg (fun Z => Boundary.tensor Z (dualRowBoundary k s : Boundary C))
          (dual_point_eq e))).symm
    refine ⟨eqToIso h₁ ≪≫ v ≪≫ whiskerRightIso u E ≪≫ β_ _ E ≪≫ eqToIso h₂, ?_, ?_⟩
    · exact (isDiagramHom_eqToHom h₁).comp (hv.comp ((hu.whiskerRight E).comp
        ((isDiagramHom_braiding _ E).1.comp (isDiagramHom_eqToHom h₂))))
    · exact ((((isDiagramHom_eqToHom h₂.symm).comp (isDiagramHom_braiding _ E).2).comp
        (hu'.whiskerRight E)).comp hv').comp (isDiagramHom_eqToHom h₁.symm)

/-- **Surroundings beside the turned row.**  Diagrams around parts with common vertical ribbons
on their left give diagrams around the parts with the turned row of their source on the right. -/
theorem exists_turned_surroundings {P X Y R : RibbonCat k C}
    (u : R ≅ (Boundary.dual X : RibbonCat k C))
    (hu : IsDiagramHom u.hom) (hu' : IsDiagramHom u.inv) {a : 𝟙_ (RibbonCat k C) ⟶ P ⊗ X}
    {b : P ⊗ Y ⟶ 𝟙_ (RibbonCat k C)} (ha : IsDiagramHom a) (hb : IsDiagramHom b) :
    ∃ (a' : 𝟙_ (RibbonCat k C) ⟶ X ⊗ R) (b' : Y ⊗ R ⟶ 𝟙_ (RibbonCat k C)),
      IsDiagramHom a' ∧ IsDiagramHom b' ∧ ∀ e : X ⟶ Y, a ≫ P ◁ e ≫ b = a' ≫ e ▷ R ≫ b' := by
  let η : 𝟙_ (RibbonCat k C) ⟶ X ⊗ (Xᘁ) := η_ X (Xᘁ)
  let ε : (Xᘁ) ⊗ X ⟶ 𝟙_ (RibbonCat k C) := ε_ X (Xᘁ)
  have hη : IsDiagramHom η := ⟨_, rfl⟩
  have hε : IsDiagramHom ε := ⟨_, rfl⟩
  let a₁ := a ≫ (β_ P X).hom
  let f : R ⟶ P := u.hom ≫ (ρ_ (Xᘁ)).inv ≫ (Xᘁ) ◁ a₁ ≫ (α_ (Xᘁ) X P).inv ≫ ε ▷ P ≫ (λ_ P).hom
  have hf : IsDiagramHom f := hu.comp <| (isDiagramHom_unitors _).2.2.comp <|
    (IsDiagramHom.whiskerLeft _ (ha.comp (isDiagramHom_braiding P X).1)).comp <|
    (isDiagramHom_associator _ _ _).2.comp <|
    (hε.whiskerRight P).comp (isDiagramHom_unitors P).1.1
  refine ⟨η ≫ X ◁ u.inv, Y ◁ f ≫ (β_ P Y).inv ≫ b, hη.comp (IsDiagramHom.whiskerLeft X hu'),
    (IsDiagramHom.whiskerLeft Y hf).comp ((isDiagramHom_braiding P Y).2.comp hb), fun e => ?_⟩
  have hzig : (η ≫ X ◁ u.inv) ≫ X ◁ f = a₁ := by
    calc (η ≫ X ◁ u.inv) ≫ X ◁ f
        = η ≫ X ◁ ((ρ_ (Xᘁ)).inv ≫ (Xᘁ) ◁ a₁ ≫ (α_ (Xᘁ) X P).inv ≫ ε ▷ P ≫ (λ_ P).hom) := by
          simp only [f, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc]
      _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ (RibbonCat k C) ≫ (X ⊗ (Xᘁ)) ◁ a₁) ⊗≫ X ◁ ε ▷ P ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ (RibbonCat k C) ◁ a₁ ≫ η ▷ (X ⊗ P)) ⊗≫ X ◁ ε ▷ P ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = a₁ ⊗≫ (η ▷ X ≫ (α_ X (Xᘁ) X).hom ≫ X ◁ ε) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = a₁ := by
          rw [ExactPairing.evaluation_coevaluation]
          monoidal
  calc a ≫ P ◁ e ≫ b = a₁ ≫ e ▷ P ≫ (β_ P Y).inv ≫ b := by
        simp only [a₁, Category.assoc]
        rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id_assoc]
    _ = (η ≫ X ◁ u.inv) ≫ e ▷ R ≫ Y ◁ f ≫ (β_ P Y).inv ≫ b := by
        rw [← hzig]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc]

end Export

end
