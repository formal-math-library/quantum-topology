/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestGerms

/-!
# The pictures at rest from the germs of their windows

An excursion of the static part of a book is one pair of germs, or two germs at a corner with a
pair between them and bands on either side.  So the germs and bands of a front picture have as
values the pictures of the excursions at rest, those that compose to the static picture.

## Main definitions

* `DefectTQFT.BookPage.leftLabel`, `rightLabel`: the objects of a page with one slot and of the
  corner that an excursion passes, with their blocks.
* `DefectTQFT.BookPage.IsThroughCorner`: the rows about the four germs through a corner.

## Main results

* `DefectTQFT.BookPage.hasSignedValue_middlePicture_windows`,
  `hasSignedValue_leftCornerPicture_windows`, `hasSignedValue_rightCornerPicture_windows`,
  `hasSignedValue_lowRightRest_windows`, `hasSignedValue_highLeftRest_windows`: the excursions with
  one pair of germs.
* `DefectTQFT.BookPage.hasSignedValue_sideLeftRest_windows`,
  `hasSignedValue_lowLeftRest_windows`, `hasSignedValue_sideRightRest_windows`,
  `hasSignedValue_highRightRest_windows`: those through a corner.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding DefectTQFT.BookPicture DefectTQFT.BookRest
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

local instance : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

/-- The objects of a row with a pair, in another labelling. -/
private theorem listObj_pairE {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] {M K : Type*}
    {o : M → D₀} {o' : K → D₀} {a b : M} {a' b' : K} (ha : o a = o' a') (hb : o b = o' b') :
    ∀ {l : List (Option M)} {l' : List (Option K)},
      l.map (Option.map o) = l'.map (Option.map o') →
        listObj o (flatMap' (pairE a b) l) = listObj o' (flatMap' (pairE a' b') l')
  | [], [], _ => rfl
  | some x :: l, some x' :: l', h => by
    simp only [List.map_cons, List.cons.injEq, Option.map_some, Option.some.injEq] at h
    exact congrArg₂ (fun X Y : D₀ => X ⊗ Y) h.1 (listObj_pairE ha hb h.2)
  | none :: l, none :: l', h =>
    congrArg₂ (fun X Y : D₀ => X ⊗ Y) ha
      (congrArg₂ (fun X Y : D₀ => X ⊗ Y) hb (listObj_pairE ha hb (List.cons.inj h).2))
  | some _ :: _, none :: _, h => by simp at h
  | none :: _, some _ :: _, h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A morphism of a pair in a row only depends on the objects. -/
private theorem pairAct_heq {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] {M K : Type*}
    {o : M → D₀} {o' : K → D₀} {a b c e : M} {a' b' c' e' : K} (ha : o a = o' a')
    (hb : o b = o' b') (hc : o c = o' c') (he : o e = o' e') {f : o a ⊗ o b ⟶ o c ⊗ o e}
    {f' : o' a' ⊗ o' b' ⟶ o' c' ⊗ o' e'} (hf : HEq f f') :
    ∀ {l : List (Option M)} {l' : List (Option K)},
      l.map (Option.map o) = l'.map (Option.map o') → HEq (pairAct o f l) (pairAct o' f' l')
  | [], [], _ => HEq.rfl
  | some x :: l, some x' :: l', h => by
    simp only [List.map_cons, List.cons.injEq, Option.map_some, Option.some.injEq] at h
    have key : ∀ {X X' Y Y' Z Z' : D₀} {m : Y ⟶ Z} {m' : Y' ⟶ Z'}, X = X' → Y = Y' → Z = Z' →
        HEq m m' → HEq (X ◁ m) (X' ◁ m') := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl ⟨⟩
      rfl
    exact key h.1 (listObj_pairE ha hb h.2) (listObj_pairE hc he h.2)
      (pairAct_heq ha hb hc he hf h.2)
  | none :: l, none :: l', h => by
    have hl := (List.cons.inj h).2
    have key : ∀ {A A' B B' E E' F F' Y Y' Z Z' : D₀} {g : A ⊗ B ⟶ E ⊗ F}
        {g' : A' ⊗ B' ⟶ E' ⊗ F'} {m : Y ⟶ Z} {m' : Y' ⟶ Z'}, A = A' → B = B' → E = E' → F = F' →
        Y = Y' → Z = Z' → HEq g g' → HEq m m' →
        HEq (A ◁ B ◁ m ≫ (α_ _ _ _).inv ≫ g ▷ Z ≫ (α_ _ _ _).hom)
          (A' ◁ B' ◁ m' ≫ (α_ _ _ _).inv ≫ g' ▷ Z' ≫ (α_ _ _ _).hom) := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl ⟨⟩ ⟨⟩
      rfl
    exact key ha hb hc he (listObj_pairE ha hb hl) (listObj_pairE hc he hl) hf
      (pairAct_heq ha hb hc he hf hl)
  | some _ :: _, none :: _, h => by simp at h
  | none :: _, some _ :: _, h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Values between rows of factors only depend on the objects. -/
private theorem hasSignedValue_of_objects {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀]
    [RightRigidCategory D₀] [Preadditive D₀] [MonoidalPreadditive D₀] [BraidedCategory D₀]
    {θ : 𝟭 D₀ ≅ 𝟭 D₀} {hθ : TensorCat.IsRibbon θ} {A B : Boundary D₀} {D : Diagram A B}
    {W : Finset (ℝ × ℝ)} {L : Set ℝ} {P Q : D.Row} {M : Type*} {o : M → D₀} {K : Type*}
    {o' : K → D₀} {l m : List M} {F : listObj o l ⟶ listObj o m}
    (hv : HasSignedValue hθ D W L o P Q F) {l' m' : List K} (hl : l.map o = l'.map o')
    (hm : m.map o = m'.map o') {F' : listObj o' l' ⟶ listObj o' m'} (e : HEq F F') :
    HasSignedValue hθ D W L o' P Q F' := by
  obtain ⟨hP, hQ, hv⟩ := hv
  refine ⟨hP.trans hl, hQ.trans hm, ?_⟩
  have key : ∀ {X Y X₁ Y₁ X' Y' : D₀} (a : X = X₁) (b : Y = Y₁) (a' : X = X') (b' : Y = Y')
      (F : X₁ ⟶ Y₁) (F' : X' ⟶ Y'), HEq F F' →
        eqToHom a ≫ F ≫ eqToHom b.symm = eqToHom a' ≫ F' ≫ eqToHom b'.symm := by
    rintro X Y _ _ _ _ rfl rfl rfl rfl F F' e
    rw [eq_of_heq e]
  simp only [signedIso, eqToIso.hom, eqToIso.inv] at hv ⊢
  exact key (listObj_eq_of_map_eq hP) (listObj_eq_of_map_eq hQ)
    (listObj_eq_of_map_eq (hP.trans hl)) (listObj_eq_of_map_eq (hQ.trans hm)) F F' e ▸ hv

/-- A coupon in a row only depends on the objects. -/
private theorem hasSignedValue_pairAct_of_objects {D₀ : Type u} [Category.{v} D₀]
    [MonoidalCategory D₀] [RightRigidCategory D₀] [Preadditive D₀] [MonoidalPreadditive D₀]
    [BraidedCategory D₀] {θ : 𝟭 D₀ ≅ 𝟭 D₀} {hθ : TensorCat.IsRibbon θ} {A B : Boundary D₀}
    {D : Diagram A B} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {P Q : D.Row} {M K : Type*} {o : M → D₀}
    {a b c e : M} {f : o a ⊗ o b ⟶ o c ⊗ o e} {l : List (Option M)}
    (hv : HasSignedValue hθ D W L o P Q (pairAct o f l)) (o' : K → D₀) (a' b' c' e' : K)
    (l' : List (Option K)) {f' : o' a' ⊗ o' b' ⟶ o' c' ⊗ o' e'}
    (hl : l.map (Option.map o) = l'.map (Option.map o')) (ha : o a = o' a') (hb : o b = o' b')
    (hc : o c = o' c') (he : o e = o' e') (hf : HEq f f') :
    HasSignedValue hθ D W L o' P Q (pairAct o' f' l') := by
  have hm : ∀ {x y : M} {x' y' : K}, o x = o' x' → o y = o' y' →
      (flatMap' (pairE x y) l).map o = (flatMap' (pairE x' y') l').map o' := by
    intro x y x' y' hx hy
    have key := congrArg (List.flatMap fun z => z.elim [o x, o y] fun X => [X]) hl
    simp only [List.flatMap_map] at key
    simp only [flatMap', List.map_flatMap]
    refine (List.flatMap_congr fun z _ => ?_).trans (key.trans (List.flatMap_congr fun z _ => ?_))
    · cases z <;> rfl
    · cases z <;> simp [pairE, hx, hy]
  exact hasSignedValue_of_objects hv (hm ha hb) (hm hc he) (pairAct_heq ha hb hc he hf hl)

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- A morphism of a full subcategory only depends on that of the category. -/
private theorem homMk_heq {P : ObjectProperty C} {X Y X' Y' : P.FullSubcategory} (hX : X = X')
    (hY : Y = Y') {f : X.obj ⟶ Y.obj} {f' : X'.obj ⟶ Y'.obj} (e : HEq f f') :
    HEq (ObjectProperty.homMk f : X ⟶ Y) (ObjectProperty.homMk f' : X' ⟶ Y') := by
  subst hX hY
  rw [eq_of_heq e]

variable (c : ∀ g, (S.grading.component g).FullSubcategory) {d : ι → G} (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a)) {r : Rim G}

/-- The objects of an excursion through the left corner, with their blocks. -/
abbrev leftLabel {s : Block G ι} {last : G} (h : IsRow d r ⟨[s], last⟩) (i : Fin 11) :
    PageLabel S :=
  ((![0, 0, 2, 2, 1, 0, 0, 2, 2, 1, 0] : Fin 11 → Fin 3) i, leftColour S c obj hobj h i)

/-- The objects of an excursion through the right corner, with their blocks. -/
abbrev rightLabel {s : Block G ι} {last : G} (h : IsRow d r ⟨[s], last⟩) (i : Fin 11) :
    PageLabel S :=
  ((![0, 0, 2, 2, 1, 0, 0, 2, 2, 2, 0] : Fin 11 → Fin 3) i, rightColour S c obj hobj h i)

/-- The triangles of a tetrahedron have product degrees. -/
abbrev HasFaces (T : Tetra G) : Prop :=
  T.g02 = T.g01 * T.g12 ∧ T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23

variable {A B : Boundary (S.grading.component 1).FullSubcategory} {D : Diagram A B}
  {hθ : TensorCat.IsRibbon
    (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} {G₀ G₁ E₀ E₁ : StagedGerm D} {P : ℕ → D.Row}

/-- **The rows about the four germs of an excursion through a corner**: the corner below up to its
crossing, the inner flip back and out, the corner above from its crossing on. -/
structure IsThroughCorner (G₀ E₀ E₁ G₁ : StagedGerm D) (L : Set ℝ) (P : ℕ → D.Row) : Prop where
  corner₀ : (P 0).height = G₀.rowHeight false 0 ∧ (P 1).height = G₀.rowHeight true 1
  inner : IsExcursion E₀ E₁ L fun n => P (n + 2)
  corner₁ : (P 6).height = G₁.rowHeight false 1 ∧ (P 7).height = G₁.rowHeight true 0
  bottom_mem : (P 0).height ∈ insert 0 L
  top_mem : (P 7).height ∈ insert 1 L
  mid_mem : ∀ n, 0 < n → n < 7 → (P n).height ∈ L
  lt : ∀ n < 7, (P n).height < (P (n + 1)).height

/-- The five slabs of an excursion through a corner. -/
private theorem IsThroughCorner.trans_five {M : Type*}
    {o : M → (S.grading.component 1).FullSubcategory} {l₀ l₁ l₂ l₃ l₄ l₅ : List M}
    {f₀ : listObj o l₀ ⟶ listObj o l₁} {f₁ : listObj o l₁ ⟶ listObj o l₂}
    {f₂ : listObj o l₂ ⟶ listObj o l₃} {f₃ : listObj o l₃ ⟶ listObj o l₄}
    {f₄ : listObj o l₄ ⟶ listObj o l₅} (hX : IsThroughCorner G₀ E₀ E₁ G₁ L P)
    (h₀ : HasSignedValue hθ D W L o (P 0) (P 1) f₀) (h₁ : HasSignedValue hθ D W L o (P 1) (P 2) f₁)
    (h₂ : HasSignedValue hθ D W L o (P 2) (P 5) f₂) (h₃ : HasSignedValue hθ D W L o (P 5) (P 6) f₃)
    (h₄ : HasSignedValue hθ D W L o (P 6) (P 7) f₄) :
    HasSignedValue hθ D W L o (P 0) (P 7) (f₀ ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄) := by
  let Q : ℕ → D.Row := fun j => P ([0, 1, 2, 5, 6, 7].getD j 0)
  refine HasSignedValue.trans_five (P := Q) h₀ h₁ h₂ h₃ h₄ hX.inner.subset hX.bottom_mem
    hX.top_mem (fun j hj hj' => ?_) fun j hj => ?_
  · interval_cases j <;> exact hX.mid_mem _ (by simp) (by simp)
  · interval_cases j
    exacts [hX.lt 0 (by omega), hX.lt 1 (by omega),
      (hX.lt 2 (by omega)).trans ((hX.lt 3 (by omega)).trans (hX.lt 4 (by omega))),
      hX.lt 5 (by omega), hX.lt 6 (by omega)]

section NoSlot

variable {last : G} (h : IsRow d r (⟨[], last⟩ : Row G ι)) (f : HasFaces (middleTetra r last))

/-- **The excursion in the middle** from its two germs. -/
theorem hasSignedValue_middlePicture_windows
    (hG₀ : IsRestWindow c (middleTetra r last) f.1 f.2 false (Cell.restPlan .middle true) W L
      [(0, riseColour S c h.1)] [(2, fallColour S c h.2.2.2)] G₀)
    (hG₁ : IsRestWindow c (middleTetra r last) f.1 f.2 true (Cell.restPlan .middle false) W L
      [(0, riseColour S c h.1)] [(2, fallColour S c h.2.2.2)] G₁)
    (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (middlePicture S c obj hobj h) :=
  hasSignedValue_middlePicture c obj hobj h (hasSignedValue_turnLeft_turnRight c
    Cell.isTurn_middle.2 Cell.isTurn_middle.1 hG₀ hG₁ hX hband)

end NoSlot

section Corners

variable (R : Row G ι) (h : IsRow d r R) {n : ℕ}

/-- **The excursion at the left corner** from its two germs. -/
theorem hasSignedValue_leftCornerPicture_windows {post : List (PageLabel S)}
    (f : HasFaces (leftTetra r (nextLeg r R.blocks) (nextGap R.last R.blocks)))
    (e : blockList S (pageLabels S c d obj hobj r R h) =
      (0, riseColour S c h.1) :: (0, fallColour S c h.2.gap_eq) :: post)
    (hG₀ : IsRestWindow c _ f.1 f.2 false (Cell.restPlan (.cornerLeft n) true) W L [] post G₀)
    (hG₁ : IsRestWindow c _ f.1 f.2 true (Cell.restPlan (.cornerLeft n) false) W L [] post G₁)
    (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (leftCornerPicture S c d obj hobj r R h) :=
  hasSignedValue_leftCornerPicture c obj hobj R h post e
    (hasSignedValue_cornerPair c (.inl rfl) hG₀ hG₁ hX hband)

/-- **The excursion at the right corner** from its two germs. -/
theorem hasSignedValue_rightCornerPicture_windows {Pre : List (PageLabel S)}
    (f : HasFaces (rightTetra r R.last (lastTop r.wt R.blocks)))
    (e : blockList S (pageLabels S c d obj hobj r R h) = Pre ++
      [(2, riseColour S c h.2.last_eq.1), (2, fallColour S c h.2.last_eq.2)])
    (hG₀ : IsRestWindow c _ f.1 f.2 false (Cell.restPlan (.cornerRight n) true) W L Pre [] G₀)
    (hG₁ : IsRestWindow c _ f.1 f.2 true (Cell.restPlan (.cornerRight n) false) W L Pre [] G₁)
    (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (rightCornerPicture S c d obj hobj r R h) :=
  hasSignedValue_rightCornerPicture c obj hobj R h Pre e
    (hasSignedValue_cornerPair c (.inr rfl) hG₀ hG₁ hX hband)

end Corners

section OneSlot

variable {s : Block G ι} {last : G} (h : IsRow d r ⟨[s], last⟩)

/-- **The excursion below on the right** from its two germs. -/
theorem hasSignedValue_lowRightRest_windows (f : HasFaces (lowRightTetra r s last))
    (hG₀ : IsRestWindow c _ f.1 f.2 true (Cell.restPlan .lowRight true) W L
      ([0, 1].map (leftLabel c obj hobj h)) ([4, 2, 3, 7, 8].map (leftLabel c obj hobj h)) G₀)
    (hG₁ : IsRestWindow c _ f.1 f.2 false (Cell.restPlan .lowRight false) W L
      ([0, 1].map (leftLabel c obj hobj h)) ([4, 2, 3, 7, 8].map (leftLabel c obj hobj h)) G₁)
    (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (lowRightRest S c obj hobj h) :=
  hasSignedValue_turnRight_turnLeft (i := 0) (j := 0) c Cell.isTurn_rest.2.1 Cell.isTurn_rest.1
    hG₀ hG₁ hX hband

/-- **The excursion above on the left** from its two germs. -/
theorem hasSignedValue_highLeftRest_windows (f : HasFaces (highLeftTetra d r s))
    (hG₀ : IsRestWindow c _ f.1 f.2 true (Cell.restPlan .highLeft true) W L
      ([0, 1, 5, 6, 4].map (leftLabel c obj hobj h)) ([7, 8].map (leftLabel c obj hobj h)) G₀)
    (hG₁ : IsRestWindow c _ f.1 f.2 false (Cell.restPlan .highLeft false) W L
      ([0, 1, 5, 6, 4].map (leftLabel c obj hobj h)) ([7, 8].map (leftLabel c obj hobj h)) G₁)
    (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (highLeftRest S c obj hobj h) :=
  hasSignedValue_turnRight_turnLeft (i := 2) (j := 2) c Cell.isTurn_rest.2.2.2.1
    Cell.isTurn_rest.2.2.1 hG₀ hG₁ hX hband

/-- **The excursion at the left upper corner** from its four germs and the two bands. -/
theorem hasSignedValue_sideLeftRest_windows (f : HasFaces (leftTetra r s.leg s.gap))
    (g : HasFaces (sideLeftTetra r s))
    (hA₀ : IsRestWindow c _ f.1 f.2 false (Cell.restPlan (.cornerLeft 1) true) W L
      ([].map (leftLabel c obj hobj h))
      ([5, 6, 4, 2, 3, 7, 8].map (leftLabel c obj hobj h)) G₀)
    (hI₀ : IsRestWindow c _ g.1 g.2 false (Cell.restPlan .sideLeft true) W L
      ([10, 5, 6, 4].map (leftLabel c obj hobj h))
      ([3, 7, 8].map (leftLabel c obj hobj h)) E₀)
    (hI₁ : IsRestWindow c _ g.1 g.2 true (Cell.restPlan .sideLeft false) W L
      ([10, 5, 6, 4].map (leftLabel c obj hobj h))
      ([3, 7, 8].map (leftLabel c obj hobj h)) E₁)
    (hA₁ : IsRestWindow c _ f.1 f.2 true (Cell.restPlan (.cornerLeft 1) false) W L
      ([].map (leftLabel c obj hobj h))
      ([5, 6, 4, 2, 3, 7, 8].map (leftLabel c obj hobj h)) G₁)
    (hX : IsThroughCorner G₀ E₀ E₁ G₁ L P)
    (hdown : HasBraidValue hθ D W L [(0, false), (1, false), (2, false), (3, false)] (P 1) (P 2))
    (hidle : HasBraidValue hθ D W L [] (P 3) (P 4))
    (hup : HasBraidValue hθ D W L [(3, true), (2, true), (1, true), (0, true)] (P 5) (P 6)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 7) (sideLeftRest S c obj hobj h) := by
  have h₀ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_negativeRight (hθ := hθ) (i := 0) (j := 0) (i' := 1) (j' := 0) c
      (.inl rfl) hA₀ hX.corner₀.1 hX.corner₀.2)
    (leftColour S c obj hobj h) 0 1 9 10 [none, some 5, some 6, some 4, some 2, some 3, some 7,
      some 8]
    (f' := ObjectProperty.homMk (negativeRight S c _ f.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  have h₂ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_turnLeft_turnRight (i := 1) (j := 2) c Cell.isTurn_rest.2.2.2.2.2.1
      Cell.isTurn_rest.2.2.2.2.1 hI₀ hI₁ hX.inner hidle)
    (leftColour S c obj hobj h) 9 2 9 2 [some 10, some 5, some 6, some 4, none, some 3, some 7,
      some 8]
    (f' := ObjectProperty.homMk (negativeLeft S c (sideLeftTetra r s) g.1 ≫
      positiveRight S c (sideLeftTetra r s) g.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  have h₄ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_positiveLeft (hθ := hθ) (i := 0) (j := 0) (i' := 1) (j' := 0) c
      (.inl rfl) hA₁ hX.corner₁.1 hX.corner₁.2)
    (leftColour S c obj hobj h) 9 10 0 1 [none, some 5, some 6, some 4, some 2, some 3, some 7,
      some 8]
    (f' := ObjectProperty.homMk (positiveLeft S c _ f.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  exact hasSignedValue_of_objects (hX.trans_five h₀ (hdown.hasSignedValue h₀.snd.fst rfl) h₂
    (hup.hasSignedValue h₂.snd.fst rfl) h₄) rfl rfl HEq.rfl

/-- **The excursion below on the left** from its four germs and the two bands. -/
theorem hasSignedValue_lowLeftRest_windows (f : HasFaces (leftTetra r s.leg s.gap))
    (g : HasFaces (lowLeftTetra r s))
    (hA₀ : IsRestWindow c _ f.1 f.2 false (Cell.restPlan (.cornerLeft 1) true) W L
      ([].map (leftLabel c obj hobj h))
      ([5, 6, 4, 2, 3, 7, 8].map (leftLabel c obj hobj h)) G₀)
    (hI₀ : IsRestWindow c _ g.1 g.2 true (Cell.restPlan .lowLeft true) W L
      ([].map (leftLabel c obj hobj h))
      ([6, 9, 4, 2, 3, 7, 8].map (leftLabel c obj hobj h)) E₀)
    (hI₁ : IsRestWindow c _ g.1 g.2 false (Cell.restPlan .lowLeft false) W L
      ([].map (leftLabel c obj hobj h))
      ([6, 9, 4, 2, 3, 7, 8].map (leftLabel c obj hobj h)) E₁)
    (hA₁ : IsRestWindow c _ f.1 f.2 true (Cell.restPlan (.cornerLeft 1) false) W L
      ([].map (leftLabel c obj hobj h))
      ([5, 6, 4, 2, 3, 7, 8].map (leftLabel c obj hobj h)) G₁)
    (hX : IsThroughCorner G₀ E₀ E₁ G₁ L P)
    (hdown : HasBraidValue hθ D W L [(0, false), (1, false), (2, false)] (P 1) (P 2))
    (hidle : HasBraidValue hθ D W L [] (P 3) (P 4))
    (hup : HasBraidValue hθ D W L [(2, true), (1, true), (0, true)] (P 5) (P 6)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 7) (lowLeftRest S c obj hobj h) := by
  have h₀ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_negativeRight (hθ := hθ) (i := 0) (j := 0) (i' := 1) (j' := 0) c
      (.inl rfl) hA₀ hX.corner₀.1 hX.corner₀.2)
    (leftColour S c obj hobj h) 0 1 9 10 [none, some 5, some 6, some 4, some 2, some 3, some 7,
      some 8]
    (f' := ObjectProperty.homMk (negativeRight S c _ f.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  have h₂ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_lowLeft (i := 0) (j := 0) c hI₀ hI₁ hX.inner hidle)
    (leftColour S c obj hobj h) 10 5 10 5 [none, some 6, some 9, some 4, some 2, some 3, some 7,
      some 8]
    (f' := ObjectProperty.homMk (positiveHalf S c (lowLeftTetra r s) g.1 ≫
      negativeHalf S c (lowLeftTetra r s) g.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  have h₄ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_positiveLeft (hθ := hθ) (i := 0) (j := 0) (i' := 1) (j' := 0) c
      (.inl rfl) hA₁ hX.corner₁.1 hX.corner₁.2)
    (leftColour S c obj hobj h) 9 10 0 1 [none, some 5, some 6, some 4, some 2, some 3, some 7,
      some 8]
    (f' := ObjectProperty.homMk (positiveLeft S c _ f.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  exact hasSignedValue_of_objects (hX.trans_five h₀ (hdown.hasSignedValue h₀.snd.fst rfl) h₂
    (hup.hasSignedValue h₂.snd.fst rfl) h₄) rfl rfl HEq.rfl

/-- **The excursion at the right lower corner** from its four germs and the two bands. -/
theorem hasSignedValue_sideRightRest_windows (f : HasFaces (rightTetra r last s.behindTop))
    (g : HasFaces (sideRightTetra r s last))
    (hA₀ : IsRestWindow c _ f.1 f.2 false (Cell.restPlan (.cornerRight 1) true) W L
      ([0, 1, 5, 6, 4, 2, 3].map (rightLabel c obj hobj h))
      ([].map (rightLabel c obj hobj h)) G₀)
    (hI₀ : IsRestWindow c _ g.1 g.2 false (Cell.restPlan .sideRight true) W L
      ([0, 1, 5].map (rightLabel c obj hobj h))
      ([4, 2, 3, 9].map (rightLabel c obj hobj h)) E₀)
    (hI₁ : IsRestWindow c _ g.1 g.2 true (Cell.restPlan .sideRight false) W L
      ([0, 1, 5].map (rightLabel c obj hobj h))
      ([4, 2, 3, 9].map (rightLabel c obj hobj h)) E₁)
    (hA₁ : IsRestWindow c _ f.1 f.2 true (Cell.restPlan (.cornerRight 1) false) W L
      ([0, 1, 5, 6, 4, 2, 3].map (rightLabel c obj hobj h))
      ([].map (rightLabel c obj hobj h)) G₁)
    (hX : IsThroughCorner G₀ E₀ E₁ G₁ L P)
    (hdown : HasBraidValue hθ D W L [(7, false), (6, false), (5, false), (4, false)] (P 1) (P 2))
    (hidle : HasBraidValue hθ D W L [] (P 3) (P 4))
    (hup : HasBraidValue hθ D W L [(4, true), (5, true), (6, true), (7, true)] (P 5) (P 6)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 7) (sideRightRest S c obj hobj h) := by
  have h₀ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_negativeRight (hθ := hθ) (i := 2) (j := 2) (i' := 2) (j' := 0) c
      (.inr rfl) hA₀ hX.corner₀.1 hX.corner₀.2)
    (rightColour S c obj hobj h) 7 8 9 10 [some 0, some 1, some 5, some 6, some 4, some 2, some 3,
      none]
    (f' := ObjectProperty.homMk (negativeRight S c _ f.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  have h₂ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_turnLeft_turnRight (i := 0) (j := 0) c Cell.isTurn_rest.2.2.2.2.2.2.2
      Cell.isTurn_rest.2.2.2.2.2.2.1 hI₀ hI₁ hX.inner hidle)
    (rightColour S c obj hobj h) 6 10 6 10 [some 0, some 1, some 5, none, some 4, some 2, some 3,
      some 9]
    (f' := ObjectProperty.homMk (negativeLeft S c (sideRightTetra r s last) g.1 ≫
      positiveRight S c (sideRightTetra r s last) g.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  have h₄ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_positiveLeft (hθ := hθ) (i := 2) (j := 2) (i' := 2) (j' := 0) c
      (.inr rfl) hA₁ hX.corner₁.1 hX.corner₁.2)
    (rightColour S c obj hobj h) 9 10 7 8 [some 0, some 1, some 5, some 6, some 4, some 2, some 3,
      none]
    (f' := ObjectProperty.homMk (positiveLeft S c _ f.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  exact hasSignedValue_of_objects (hX.trans_five h₀ (hdown.hasSignedValue h₀.snd.fst rfl) h₂
    (hup.hasSignedValue h₂.snd.fst rfl) h₄) rfl rfl HEq.rfl

/-- **The excursion above on the right** from its four germs and the two bands. -/
theorem hasSignedValue_highRightRest_windows (f : HasFaces (rightTetra r last s.behindTop))
    (g : HasFaces (highRightTetra d r s last))
    (hA₀ : IsRestWindow c _ f.1 f.2 false (Cell.restPlan (.cornerRight 1) true) W L
      ([0, 1, 5, 6, 4, 2, 3].map (rightLabel c obj hobj h))
      ([].map (rightLabel c obj hobj h)) G₀)
    (hI₀ : IsRestWindow c _ g.1 g.2 true (Cell.restPlan .highRight true) W L
      ([0, 1, 5, 6, 4, 10, 2].map (rightLabel c obj hobj h))
      ([].map (rightLabel c obj hobj h)) E₀)
    (hI₁ : IsRestWindow c _ g.1 g.2 false (Cell.restPlan .highRight false) W L
      ([0, 1, 5, 6, 4, 10, 2].map (rightLabel c obj hobj h))
      ([].map (rightLabel c obj hobj h)) E₁)
    (hA₁ : IsRestWindow c _ f.1 f.2 true (Cell.restPlan (.cornerRight 1) false) W L
      ([0, 1, 5, 6, 4, 2, 3].map (rightLabel c obj hobj h))
      ([].map (rightLabel c obj hobj h)) G₁)
    (hX : IsThroughCorner G₀ E₀ E₁ G₁ L P)
    (hdown : HasBraidValue hθ D W L [(7, false), (6, false), (5, false)] (P 1) (P 2))
    (hidle : HasBraidValue hθ D W L [] (P 3) (P 4))
    (hup : HasBraidValue hθ D W L [(5, true), (6, true), (7, true)] (P 5) (P 6)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 7) (highRightRest S c obj hobj h) := by
  have h₀ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_negativeRight (hθ := hθ) (i := 2) (j := 2) (i' := 2) (j' := 0) c
      (.inr rfl) hA₀ hX.corner₀.1 hX.corner₀.2)
    (rightColour S c obj hobj h) 7 8 9 10 [some 0, some 1, some 5, some 6, some 4, some 2, some 3,
      none]
    (f' := ObjectProperty.homMk (negativeRight S c _ f.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  have h₂ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_highRight (i := 2) (j := 2) c hI₀ hI₁ hX.inner hidle)
    (rightColour S c obj hobj h) 3 9 3 9 [some 0, some 1, some 5, some 6, some 4, some 10, some 2,
      none]
    (f' := ObjectProperty.homMk (positive S c (highRightTetra d r s last) g.1 ≫
      negative S c (highRightTetra d r s last) g.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  have h₄ := hasSignedValue_pairAct_of_objects
    (hasSignedValue_positiveLeft (hθ := hθ) (i := 2) (j := 2) (i' := 2) (j' := 0) c
      (.inr rfl) hA₁ hX.corner₁.1 hX.corner₁.2)
    (rightColour S c obj hobj h) 9 10 7 8 [some 0, some 1, some 5, some 6, some 4, some 2, some 3,
      none]
    (f' := ObjectProperty.homMk (positiveLeft S c _ f.1))
    rfl rfl rfl rfl rfl (homMk_heq rfl rfl HEq.rfl)
  exact hasSignedValue_of_objects (hX.trans_five h₀ (hdown.hasSignedValue h₀.snd.fst rfl) h₂
    (hup.hasSignedValue h₂.snd.fst rfl) h₄) rfl rfl HEq.rfl

end OneSlot

end DefectTQFT.BookPage

end
