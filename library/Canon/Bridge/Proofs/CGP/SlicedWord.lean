import Canon.Bridge.Proofs.CGP.SlicedModel

/-!
# Expressions of words with bracketed coupons

A word of slices whose coupons remember their rows is read as an expression in elementary graphs
on right nested rows.  Its class of sliced diagrams is the class of the word, both with the rows
of the coupons and without them.

## Main definitions and results

* `RibbonDiagramB.OtherBridge.lineReading`: the reading with given colours for the coupons.
* `RibbonDiagramB.OtherBridge.rowsExpression`: the expression of a word.
* `RibbonDiagramB.OtherBridge.value_rowsExpression`: its value is the class of the word.
* `RibbonDiagramB.OtherBridge.sliced_eq_forget`: the class of an expression from its bracketed
  class, by forgetting the rows of the coupons.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Readings with given colours of coupons -/

section Reading

variable {K : List (TangleEnd C) → List (TangleEnd C) → Type w}

/-- A signed colour as a line with one end, for any colours of coupons. -/
abbrev lineEnd (a : C × Bool) : DiagramCategory C K := ⟨[a]⟩

/-- The line of a row, for any colours of coupons. -/
abbrev lineRow (X : FreeMonoidalCategory (C × Bool)) : DiagramCategory C K :=
  (FreeMonoidalCategory.project (lineEnd (K := K))).obj X

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The line of a row consists of its entries, for any colours of coupons. -/
theorem ends_lineRow : ∀ X : FreeMonoidalCategory (C × Bool), (lineRow (K := K) X).ends = ends X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (· ++ ·) (ends_lineRow X) (ends_lineRow Y)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A row with given entries has this line. -/
theorem lineRow_eq {X : FreeMonoidalCategory (C × Bool)} {s : List (TangleEnd C)}
    (h : ends X = s) : lineRow (K := K) X = ⟨s⟩ :=
  DiagramCategory.ext ((ends_lineRow X).trans h)

variable (φ : ∀ {s t : List (TangleEnd C)}, BracketedColour C s t → K s t)

/-- The reading by sliced diagrams with coupons coloured through `φ`. -/
def lineReading : Interpretation C (DiagramCategory C K) where
  point := lineEnd
  twist := RibbonCategory.twist
  cup V := homMk (ofGenerator (.cup (V, true)))
  cap V := homMk (ofGenerator (.cap (V, false)))
  coupon X Y f :=
    homMk (X := lineRow (K := K) X) (Y := lineRow (K := K) Y)
      (ofGenerator (Generator.coupon (κ := C) (Coupon := K)
        (s := (lineRow (K := K) X).ends) (t := (lineRow (K := K) Y).ends)
        (φ ⟨X, Y, (ends_lineRow X).symm, (ends_lineRow Y).symm, f⟩)))

/-- An elementary tangle with coupons coloured through `φ`. -/
def mapBoxGenerator : Generator C (BracketedColour C) → Generator C K
  | .crossing a b o => .crossing a b o
  | .cup a => .cup a
  | .cap a => .cap a
  | .coupon box => .coupon (φ box)

/-- The ends of an elementary tangle stay. -/
theorem src_mapBoxGenerator (g : Generator C (BracketedColour C)) :
    (mapBoxGenerator φ g).src = g.src := by cases g <;> rfl

/-- The upper ends of an elementary tangle stay. -/
theorem tgt_mapBoxGenerator (g : Generator C (BracketedColour C)) :
    (mapBoxGenerator φ g).tgt = g.tgt := by cases g <;> rfl

/-- A slice with coupons coloured through `φ`. -/
def mapBoxSlice (x : Slice C (BracketedColour C)) : Slice C K :=
  ⟨x.left, mapBoxGenerator φ x.gen, x.right⟩

/-- The lower ends of a slice stay. -/
theorem src_mapBoxSlice (x : Slice C (BracketedColour C)) : (mapBoxSlice φ x).src = x.src := by
  simp [Slice.src, mapBoxSlice, src_mapBoxGenerator]

/-- The upper ends of a slice stay. -/
theorem tgt_mapBoxSlice (x : Slice C (BracketedColour C)) : (mapBoxSlice φ x).tgt = x.tgt := by
  simp [Slice.tgt, mapBoxSlice, tgt_mapBoxGenerator]

/-- A word stays a path. -/
theorem isPath_mapBox : ∀ {s t : List (TangleEnd C)} {w : List (Slice C (BracketedColour C))},
    IsPath s w t → IsPath s (w.map (mapBoxSlice φ)) t
  | _, _, [], h => h
  | _, _, x :: _, h => ⟨(src_mapBoxSlice φ x).trans h.1, by
      rw [tgt_mapBoxSlice]
      exact isPath_mapBox h.2⟩

end Reading

/-! ### The expressions -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A bracketed row is the right nested row of its entries, rebracketed. -/
def nestIso : ∀ X : FreeMonoidalCategory (C × Bool), X ≅ nest (ends X)
  | .of a => (nestSingle a).symm
  | .unit => Iso.refl _
  | .tensor X Y => (nestIso X ⊗ᵢ nestIso Y) ≪≫ (nestAppend (ends X) (ends Y)).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The rebracketing between a row and a nested row with its entries. -/
def toNest {X : FreeMonoidalCategory (C × Bool)} {s : List (TangleEnd C)} (h : ends X = s) :
    X ≅ nest s :=
  nestIso X ≪≫ eqToIso (congrArg nest h)

/-- The expression of an elementary tangle; the cups and caps of the other side are composites. -/
def genExpression : ∀ g : Generator C (BracketedColour C),
    RibbonDiagramB C (genSource g) (genTarget g)
  | .crossing a b true => RibbonDiagramB.crossing (.of a) (.of b)
  | .crossing a b false => RibbonDiagramB.crossingInv (.of b) (.of a)
  | .cup (V, true) => RibbonDiagramB.cup V
  | .cup (V, false) => (RibbonDiagramB.cup V).comp
      ((RibbonDiagramB.crossing (.of (V, true)) (.of (V, false))).comp
        ((RibbonDiagramB.id (.of (V, false))).tensor (RibbonDiagramB.twist (.of (V, true)))))
  | .cap (V, false) => RibbonDiagramB.cap V
  | .cap (V, true) =>
      ((RibbonDiagramB.twist (.of (V, true))).tensor (RibbonDiagramB.id (.of (V, false)))).comp
        ((RibbonDiagramB.crossing (.of (V, true)) (.of (V, false))).comp (RibbonDiagramB.cap V))
  | .coupon box => RibbonDiagramB.coupon box.source box.target box.colour

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The entries of a padded row. -/
theorem ends_paddedRow (l r : List (TangleEnd C)) {Z : FreeMonoidalCategory (C × Bool)}
    {z : List (TangleEnd C)} (h : ends Z = z) : ends (paddedRow l Z r) = l ++ (z ++ r) := by
  show ends (nest l) ++ (ends Z ++ ends (nest r)) = _
  rw [ends_nest, ends_nest, h]

/-- The rebracketing that moves the lower ends of a slice into place. -/
def sliceIn (x : Slice C (BracketedColour C)) :
    nest x.src ⟶ paddedRow x.left (genSource x.gen) x.right :=
  (toNest (ends_paddedRow x.left x.right (ends_genSource x.gen))).inv

/-- The rebracketing that moves the upper ends of a slice back. -/
def sliceOut (x : Slice C (BracketedColour C)) :
    paddedRow x.left (genTarget x.gen) x.right ⟶ nest x.tgt :=
  (toNest (ends_paddedRow x.left x.right (ends_genTarget x.gen))).hom

/-- The expression of a slice. -/
def rowsSliceExpression (x : Slice C (BracketedColour C)) :
    RibbonDiagramB C (nest x.src) (nest x.tgt) :=
  (RibbonDiagramB.struct (sliceIn x)).comp
    (((RibbonDiagramB.id (nest x.left)).tensor
        ((genExpression x.gen).tensor (RibbonDiagramB.id (nest x.right)))).comp
      (RibbonDiagramB.struct (sliceOut x)))

/-- The expression of a word. -/
def rowsExpression : ∀ {s t : List (TangleEnd C)} (w : List (Slice C (BracketedColour C))),
    IsPath s w t → RibbonDiagramB C (nest s) (nest t)
  | _, _, [], h => RibbonDiagramB.struct (eqToHom (congrArg nest h))
  | _, _, x :: w, h => (RibbonDiagramB.struct (eqToHom (congrArg nest h.1.symm))).comp
      ((rowsSliceExpression x).comp (rowsExpression w h.2))

/-! ### Their values -/

section Values

variable {K : List (TangleEnd C) → List (TangleEnd C) → Type w}
  (φ : ∀ {s t : List (TangleEnd C)}, BracketedColour C s t → K s t)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A rebracketing in a category of sliced diagrams is an equality. -/
theorem exists_project_eq_eqToHom {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    ∃ h : lineRow (K := K) X = lineRow (K := K) Y,
      (FreeMonoidalCategory.project (lineEnd (K := K))).map s = eqToHom h := by
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => exact ⟨rfl, by simp⟩
  | α_hom X Y Z => exact ⟨_, associator_hom_eq⟩
  | α_inv X Y Z => exact ⟨_, associator_inv_eq⟩
  | l_hom X => exact ⟨_, (leftUnitor_hom_eq : (λ_ (lineRow (K := K) X)).hom = eqToHom _)⟩
  | l_inv X => exact ⟨_, (leftUnitor_inv_eq : (λ_ (lineRow (K := K) X)).inv = eqToHom _)⟩
  | ρ_hom X => exact ⟨_, (rightUnitor_hom_eq : (ρ_ (lineRow (K := K) X)).hom = eqToHom _)⟩
  | ρ_inv X => exact ⟨_, (rightUnitor_inv_eq : (ρ_ (lineRow (K := K) X)).inv = eqToHom _)⟩
  | @comp X Y Z a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p.trans q, by rw [Functor.map_comp, hp, hq, eqToHom_trans]⟩
  | @whiskerLeft W Y Z a ha =>
    obtain ⟨p, hp⟩ := ha
    refine ⟨congrArg (lineRow (K := K) W ⊗ ·) p, ?_⟩
    rw [project_map_whiskerLeft, hp]
    exact whiskerLeft_eqToHom _ _
  | @whiskerRight Y Z a W ha =>
    obtain ⟨p, hp⟩ := ha
    refine ⟨congrArg (· ⊗ lineRow (K := K) W) p, ?_⟩
    rw [project_map_whiskerRight, hp]
    exact eqToHom_whiskerRight _ _

/-- A coupon on equal lines is one coupon. -/
theorem homMk_coupon_eq {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y)
    {A B : DiagramCategory C K} (hA : ends X = A.ends) (hB : ends Y = B.ends) :
    homMk (X := A) (Y := B) (ofGenerator (Generator.coupon (φ ⟨X, Y, hA, hB, f⟩))) =
      eqToHom (DiagramCategory.ext hA.symm) ≫
        homMk (X := (⟨ends X⟩ : DiagramCategory C K)) (Y := ⟨ends Y⟩)
          (ofGenerator (Generator.coupon (φ ⟨X, Y, rfl, rfl, f⟩))) ≫
        eqToHom (DiagramCategory.ext hB) := by
  obtain ⟨s⟩ := A
  obtain ⟨t⟩ := B
  obtain rfl : ends X = s := hA
  obtain rfl : ends Y = t := hB
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The class of a slice followed by that of a word is the class of the longer word. -/
theorem glue_eq {P Q R : DiagramCategory C K} {y : Slice C K} {w : List (Slice C K)}
    {s m t : List (TangleEnd C)} (hP : P = ⟨y.src⟩) (hQ : ⟨y.tgt⟩ = Q)
    (hQ' : Q = ⟨m⟩) (hR : ⟨t⟩ = R) (hP' : P = ⟨s⟩) (_ : y.src = s) (hy' : y.tgt = m)
    (h : IsPath m w t) (h' : IsPath s (y :: w) t) :
    (eqToHom hP ≫ ((⟨y.left⟩ : DiagramCategory C K) ◁
        (generatorHom y.gen ▷ (⟨y.right⟩ : DiagramCategory C K)) :
          (⟨y.src⟩ : DiagramCategory C K) ⟶ ⟨y.tgt⟩) ≫ eqToHom hQ) ≫
        (eqToHom hQ' ≫ homMk (X := ⟨m⟩) (Y := ⟨t⟩) ⟨w, h⟩ ≫ eqToHom hR) =
      eqToHom hP' ≫ homMk (X := ⟨s⟩) (Y := ⟨t⟩) ⟨y :: w, h'⟩ ≫ eqToHom hR := by
  subst hy'
  obtain rfl : y.src = s := h'.1
  subst hQ hR hP
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact homMk_eq_of_slices (by
    simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator,
      Slice.whisker])

/-- The value of an elementary tangle. -/
theorem value_genExpression : ∀ g : Generator C (BracketedColour C),
    (lineReading φ).value (genExpression g) =
      eqToHom (lineRow_eq ((ends_genSource g).trans (src_mapBoxGenerator φ g).symm)) ≫
        generatorHom (mapBoxGenerator φ g) ≫
          eqToHom (lineRow_eq ((ends_genTarget g).trans (tgt_mapBoxGenerator φ g).symm)).symm
  | .crossing a b true =>
      (homMk_eq_of_slices rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .crossing a b false =>
      (homMk_eq_of_slices rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .cup (V, true) => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .cup (V, false) =>
      Eq.trans (Eq.trans (congrArg (_ ≫ _ ≫ ·) (id_tensorHom _ _)) (generatorHom_cup_down V).symm)
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .cap (V, false) => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .cap (V, true) =>
      Eq.trans (Eq.trans (congrArg (· ≫ _ ≫ _) (tensorHom_id _ _)) (generatorHom_cap_up V).symm)
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .coupon box => by
    obtain ⟨X, Y, hs, ht, f⟩ := box
    subst hs ht
    exact homMk_coupon_eq φ f (ends_lineRow X).symm (ends_lineRow Y).symm

/-- The value of an expression between two rebracketings. -/
theorem value_conj {X X' Y' Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ X') (s' : Y' ⟶ Y)
    (E : RibbonDiagramB C X' Y') {A B : DiagramCategory C K} (f : A ⟶ B)
    (p : lineRow X = A) (q : lineRow Y = B) (p' : lineRow X' = A) (q' : lineRow Y' = B)
    (e : (lineReading φ).value E = eqToHom p' ≫ f ≫ eqToHom q'.symm) :
    (lineReading φ).value ((RibbonDiagramB.struct s).comp (E.comp (RibbonDiagramB.struct s'))) =
      eqToHom p ≫ f ≫ eqToHom q.symm := by
  obtain ⟨h, hs⟩ := exists_project_eq_eqToHom (K := K) s
  obtain ⟨h', hs'⟩ := exists_project_eq_eqToHom (K := K) s'
  show (FreeMonoidalCategory.project (lineEnd (K := K))).map s ≫ (lineReading φ).value E ≫
    (FreeMonoidalCategory.project (lineEnd (K := K))).map s' = _
  rw [hs, hs', e]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A morphism padded by identities, read through equalities of lines. -/
theorem pad_eq {A B L L' R R' A' B' : DiagramCategory C K} (hA : A = A') (hB : B = B')
    (hL : L = L') (hR : R = R') {f : A ⟶ B} {g : A' ⟶ B'}
    (e : f = eqToHom hA ≫ g ≫ eqToHom hB.symm) :
    (𝟙 L ⊗ₘ (f ⊗ₘ 𝟙 R)) = eqToHom (by rw [hA, hL, hR]) ≫ L' ◁ (g ▷ R') ≫
      eqToHom (by rw [hB, hL, hR]) := by
  subst hA hB hL hR
  simp [e]

/-- A slice as a morphism. -/
abbrev boxSliceHom (x : Slice C (BracketedColour C)) :
    (⟨(mapBoxSlice φ x).src⟩ : DiagramCategory C K) ⟶ ⟨(mapBoxSlice φ x).tgt⟩ :=
  (⟨x.left⟩ : DiagramCategory C K) ◁
    (generatorHom (mapBoxGenerator φ x.gen) ▷ (⟨x.right⟩ : DiagramCategory C K))

/-- The value of the expression of a slice. -/
theorem value_rowsSliceExpression (x : Slice C (BracketedColour C)) :
    (lineReading φ).value (rowsSliceExpression x) =
      eqToHom (lineRow_eq ((ends_nest x.src).trans (src_mapBoxSlice φ x).symm)) ≫ boxSliceHom φ x ≫
        eqToHom (lineRow_eq ((ends_nest x.tgt).trans (tgt_mapBoxSlice φ x).symm)).symm :=
  value_conj φ _ _ _ _ (lineRow_eq ((ends_nest x.src).trans (src_mapBoxSlice φ x).symm))
    (lineRow_eq ((ends_nest x.tgt).trans (tgt_mapBoxSlice φ x).symm))
    (congrArg₂ (· ⊗ ·) (lineRow_eq (ends_nest x.left)) (congrArg₂ (· ⊗ ·)
      (lineRow_eq ((ends_genSource x.gen).trans (src_mapBoxGenerator φ x.gen).symm))
      (lineRow_eq (ends_nest x.right))))
    (congrArg₂ (· ⊗ ·) (lineRow_eq (ends_nest x.left)) (congrArg₂ (· ⊗ ·)
      (lineRow_eq ((ends_genTarget x.gen).trans (tgt_mapBoxGenerator φ x.gen).symm))
      (lineRow_eq (ends_nest x.right))))
    (pad_eq (lineRow_eq ((ends_genSource x.gen).trans (src_mapBoxGenerator φ x.gen).symm))
      (lineRow_eq ((ends_genTarget x.gen).trans (tgt_mapBoxGenerator φ x.gen).symm))
      (lineRow_eq (ends_nest x.left)) (lineRow_eq (ends_nest x.right))
      (value_genExpression φ x.gen))

/-- The value of the expression of a word is the class of the word. -/
theorem value_rowsExpression : ∀ {s t : List (TangleEnd C)}
    (w : List (Slice C (BracketedColour C))) (h : IsPath s w t),
    (lineReading φ).value (rowsExpression w h) =
      eqToHom (lineRow_eq (ends_nest s)) ≫
        homMk (X := (⟨s⟩ : DiagramCategory C K)) (Y := ⟨t⟩)
          ⟨w.map (mapBoxSlice φ), isPath_mapBox φ h⟩ ≫
        eqToHom (lineRow_eq (ends_nest t)).symm
  | s, t, [], h => by
    obtain rfl : s = t := h
    show (FreeMonoidalCategory.project (lineEnd (K := K))).map (𝟙 (nest s)) = _
    rw [CategoryTheory.Functor.map_id]
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm
  | _, t, x :: w, h => by
    obtain ⟨rfl, h'⟩ := h
    show (FreeMonoidalCategory.project (lineEnd (K := K))).map (𝟙 (nest x.src)) ≫
      (lineReading φ).value (rowsSliceExpression x) ≫
        (lineReading φ).value (rowsExpression w h') = _
    rw [value_rowsSliceExpression, value_rowsExpression w h', CategoryTheory.Functor.map_id]
    refine (Category.id_comp _).trans ?_
    exact glue_eq _ _ _ _ _ (src_mapBoxSlice φ x) (tgt_mapBoxSlice φ x) (isPath_mapBox φ h')
      (isPath_mapBox φ (show IsPath x.src (x :: w) t from ⟨rfl, h'⟩))

end Values

/-! ### The two readings -/

/-- Keeping the colours changes no slice. -/
theorem map_mapBoxSlice_id
    (w : List (Slice C (BracketedColour C))) :
    w.map (mapBoxSlice fun {_ _} box => box) = w := by
  have h : ∀ x : Slice C (BracketedColour C), mapBoxSlice (fun {_ _} box => box) x = x := by
    rintro ⟨l, g, r⟩
    cases g <;> rfl
  exact (List.map_congr_left fun x _ => h x).trans (List.map_id _)

/-- The bracketed class of an expression of a word is the class of the word. -/
theorem rowsValue_rowsExpression {s t : List (TangleEnd C)}
    (d : SlicedTangle C (BracketedColour C) s t) :
    rowsReading.value (rowsExpression d.slices d.isPath) =
      eqToHom (lineRow_eq (ends_nest s)) ≫ homMk (X := ⟨s⟩) (Y := ⟨t⟩) d ≫
        eqToHom (lineRow_eq (ends_nest t)).symm := by
  refine Eq.trans (value_rowsExpression (fun {_ _} box => box) d.slices d.isPath) ?_
  exact congrArg (fun m : (⟨s⟩ : DiagramCategory C (BracketedColour C)) ⟶ ⟨t⟩ =>
    eqToHom (lineRow_eq (ends_nest s)) ≫ m ≫ eqToHom (lineRow_eq (ends_nest t)).symm)
      (homMk_eq_of_slices (map_mapBoxSlice_id d.slices))

section Forget

variable [BraidedCategory C] [RibbonCategory C]

/-- The colour read between the lines of a coupon is the colour of the sliced class. -/
theorem forgetBox_eq {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y) :
    forgetBox ⟨X, Y, (ends_line X).symm, (ends_line Y).symm, f⟩ =
      (lineIso X).hom ≫ f ≫ (lineIso Y).inv := by
  unfold forgetBox
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The reading through forgotten rows is the class of sliced diagrams. -/
theorem value_forgetReading {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    (lineReading (K := CouponColour C) fun {_ _} box => forgetBox box).value T = sliced T := by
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
  | coupon X Y f =>
    exact congrArg (fun g : CouponColour C (line X).ends (line Y).ends =>
      homMk (X := line X) (Y := line Y) (ofGenerator (Generator.coupon g))) (forgetBox_eq f)

/-- The class of the expression of a word is the word with the rows forgotten. -/
theorem sliced_rowsExpression {s t : List (TangleEnd C)}
    (d : SlicedTangle C (BracketedColour C) s t) :
    sliced (rowsExpression d.slices d.isPath) =
      eqToHom (lineRow_eq (ends_nest s)) ≫ homMk (X := ⟨s⟩) (Y := ⟨t⟩) (forgetWord d) ≫
        eqToHom (lineRow_eq (ends_nest t)).symm := by
  rw [← value_forgetReading]
  refine Eq.trans (value_rowsExpression _ d.slices d.isPath) ?_
  refine congrArg (fun m : (⟨s⟩ : DiagramCategory C (CouponColour C)) ⟶ ⟨t⟩ =>
    eqToHom (lineRow_eq (ends_nest s)) ≫ m ≫ eqToHom (lineRow_eq (ends_nest t)).symm) ?_
  refine homMk_eq_of_slices (List.map_congr_left fun x _ => ?_)
  obtain ⟨l, g, r⟩ := x
  cases g <;> rfl

/-- **The class of sliced diagrams from the bracketed class.** -/
theorem sliced_eq_forget {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {d : SlicedTangle C (BracketedColour C) [] []}
    (h : rowsReading.value E = homMk (X := 𝟙_ _) (Y := 𝟙_ _) d) :
    sliced E = homMk (X := 𝟙_ _) (Y := 𝟙_ _) (forgetWord d) := by
  have e : rowsReading.value E = rowsReading.value (rowsExpression d.slices d.isPath) :=
    h.trans ((rowsValue_rowsExpression d).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  exact (sliced_eq_of_rowsValue_eq e).trans
    ((sliced_rowsExpression d).trans ((Category.id_comp _).trans (Category.comp_id _)))

end Forget

end RibbonDiagramB.OtherBridge

end
