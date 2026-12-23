/-
The two rows of caps on the feet at the holes, as rows of caps of neighbours in words.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Rows
import Canon.Lemmas.LatticeConjectures.Skein.Loop.PlanarCaps
import Canon.Lemmas.LatticeConjectures.Skein.Loop.VertexValue

/-!
# The caps on the feet at the holes

A bracketed row is read as the word of its labels. Planar caps then have as value the two rows of
caps on the feet at the holes.

## Main definitions

* `DefectTQFT.HandlebodyModel.wordIso`: a bracketed row read as its word.
* `DefectTQFT.HandlebodyModel.footCap`: the cap of a foot and its partner.

## Main results

* `DefectTQFT.HandlebodyModel.adjacentCaps_capHoleValue`,
  `DefectTQFT.HandlebodyModel.adjacentCaps_capArchValue`: the two rows of caps.
* `DefectTQFT.HandlebodyModel.presentedVal_eq_rowComparison_comp`: the value of a diagram of caps
  between bracketed rows.
-/

open CategoryTheory MonoidalCategory RibbonGraphB TensorCat
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes LatticeConjectures.Modular

noncomputable section

universe w v u

namespace DefectTQFT.HandlebodyModel

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (pt : ι → C × Bool)

/-- A bracketed row is a rebracketing of the row of its word. -/
theorem nonempty_hom_listTree : ∀ W : FreeMonoidalCategory ι,
    Nonempty (labelRow pt W ⟶ labelRow pt (listTree (labels W)))
  | .of a => ⟨(ρ_ (labelRow pt (.of a))).inv⟩
  | .unit => ⟨𝟙 _⟩
  | .tensor X Y => by
    obtain ⟨sX⟩ := nonempty_hom_listTree X
    obtain ⟨sY⟩ := nonempty_hom_listTree Y
    obtain ⟨s, -⟩ := appendIso_comp_treeIso pt (labels X) (labels Y)
    exact ⟨(sX ⊗ₘ sY : labelRow pt (X.tensor Y) ⟶
      labelRow pt ((listTree (labels X)).tensor (listTree (labels Y)))) ≫ Groupoid.inv s⟩

/-- The object of a bracketed row as the product of the word of its labels. -/
def wordIso (W : FreeMonoidalCategory ι) :
    labelObj pt W ≅ wordObj (fun a => TangleB.RibbonCat.signedObj (pt a)) (labels W) :=
  asIso (RibbonDiagramB.rowMap (nonempty_hom_listTree pt W).some) ≪≫ (treeIso pt (labels W)).symm

/-- The word of two rows side by side. -/
theorem wordIso_tensor (X Y : FreeMonoidalCategory ι) :
    (wordIso pt (X.tensor Y)).hom =
      ((wordIso pt X).hom ⊗ₘ (wordIso pt Y).hom) ≫ (appendIso _ (labels X) (labels Y)).inv := by
  obtain ⟨s, hs⟩ := appendIso_comp_treeIso pt (labels X) (labels Y)
  let r : labelRow pt (X.tensor Y) ⟶ labelRow pt (listTree (labels X ++ labels Y)) :=
    ((nonempty_hom_listTree pt X).some ⊗ₘ (nonempty_hom_listTree pt Y).some :
      labelRow pt (X.tensor Y) ⟶ labelRow pt ((listTree (labels X)).tensor (listTree (labels Y)))) ≫
      Groupoid.inv s
  have hr : RibbonDiagramB.rowMap (nonempty_hom_listTree pt (X.tensor Y)).some =
      RibbonDiagramB.rowMap r := RibbonDiagramB.rowMap_eq _ _
  have hinv : RibbonDiagramB.rowMap s ≫ RibbonDiagramB.rowMap (Groupoid.inv s) = 𝟙 _ := by
    rw [← RibbonDiagramB.rowMap_comp, ← RibbonDiagramB.rowMap_id]
    exact RibbonDiagramB.rowMap_eq _ _
  have key : ∀ {A A' A'' B B' B'' P Q : C} (a : A ⟶ A') (b : B ⟶ B') (TA : A'' ≅ A')
      (TB : B'' ≅ B') (ap : Q ≅ A'' ⊗ B'') (T : Q ≅ P) (S : P ⟶ A' ⊗ B') (S' : A' ⊗ B' ⟶ P),
      T.hom ≫ S = ap.hom ≫ (TA.hom ⊗ₘ TB.hom) → S ≫ S' = 𝟙 _ →
      ((a ⊗ₘ b) ≫ S') ≫ T.inv = ((a ≫ TA.inv) ⊗ₘ (b ≫ TB.inv)) ≫ ap.inv := by
    intros A A' A'' B B' B'' P Q a b TA TB ap T S S' h hS
    have e : S' = (TA.inv ⊗ₘ TB.inv) ≫ ap.inv ≫ T.hom := by
      have h' := congrArg (fun z => (TA.inv ⊗ₘ TB.inv) ≫ ap.inv ≫ z ≫ S') h
      simp only [Category.assoc, hS, Category.comp_id] at h'
      rw [h']
      simp
    rw [e]
    simp
  exact (congrArg (· ≫ (treeIso pt (labels X ++ labels Y)).inv)
    (hr.trans ((RibbonDiagramB.rowMap_comp _ _).trans
      (congrArg (· ≫ _) (RibbonDiagramB.rowMap_tensor _ _))))).trans
    (key _ _ (treeIso pt (labels X)) (treeIso pt (labels Y)) _ (treeIso pt _) _ _ hs hinv)

/-- The word of one label. -/
theorem wordIso_of (a : ι) : (wordIso pt (.of a)).hom =
    (ρ_ _).inv ≫ (eqToHom (signedObj_eq (pt a)).symm ⊗ₘ 𝟙 (𝟙_ C)) := by
  change RibbonDiagramB.rowMap _ ≫ _ = _
  rw [RibbonDiagramB.rowMap_eq (nonempty_hom_listTree pt (.of a)).some
    (ρ_ (labelRow pt (.of a))).inv]
  rfl

/-- The word of the empty row. -/
theorem wordIso_unit : (wordIso pt .unit).hom = 𝟙 (𝟙_ C) :=
  (congrArg (· ≫ _) ((RibbonDiagramB.rowMap_eq (nonempty_hom_listTree pt .unit).some (𝟙 _)).trans
    (RibbonDiagramB.rowMap_id _))).trans (Category.id_comp _)

variable {pt} {σ : ι → ι}
  {cap : ∀ a, TangleB.RibbonCat.signedObj (pt a) ⊗ TangleB.RibbonCat.signedObj (pt (σ a)) ⟶ 𝟙_ C}

omit [RightRigidCategory C] in
/-- Rows of caps of neighbours side by side are one. -/
theorem adjacentCaps_append {obj : ι → C} {cap : ∀ a, obj a ⊗ obj (σ a) ⟶ 𝟙_ C}
    {l m k k' : List ι} {f : wordObj obj l ⟶ wordObj obj k}
    (hf : AdjacentCaps σ cap l k f) {g : wordObj obj m ⟶ wordObj obj k'}
    (hg : AdjacentCaps σ cap m k' g) :
    AdjacentCaps σ cap (l ++ m) (k ++ k')
      ((appendIso obj l m).hom ≫ (f ⊗ₘ g) ≫ (appendIso obj k k').inv) := by
  have keep' : ∀ {P R L M L' M' R' : C} (A : R ⟶ L ⊗ M) (f : L ⟶ L') (g : M ⟶ M')
      (B : L' ⊗ M' ⟶ R'), (P ◁ A ≫ (α_ P L M).inv) ≫ ((P ◁ f) ⊗ₘ g) ≫
        (α_ P L' M').hom ≫ P ◁ B = P ◁ (A ≫ (f ⊗ₘ g) ≫ B) := fun A f g B => by
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  have drop' : ∀ {P Q R L M N N' Z : C} (A : R ⟶ L ⊗ M) (c : P ⊗ Q ⟶ 𝟙_ C) (f : L ⟶ N)
      (g : M ⟶ N') (q : N ⊗ N' ⟶ Z),
      (P ◁ (Q ◁ A ≫ (α_ Q L M).inv) ≫ (α_ P (Q ⊗ L) M).inv) ≫
          ((((α_ P Q L).inv ≫ c ▷ L ≫ (λ_ L).hom) ≫ f) ⊗ₘ g) ≫ q =
        ((α_ P Q R).inv ≫ c ▷ R ≫ (λ_ R).hom) ≫ A ≫ (f ⊗ₘ g) ≫ q := by
    intros P Q R L M N N' Z A c f g q
    calc _ = 𝟙 _ ⊗≫ ((P ⊗ Q) ◁ A ≫ c ▷ (L ⊗ M)) ⊗≫ (f ⊗ₘ g) ≫ q := by
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  induction hf with
  | nil =>
    have e : (appendIso obj [] m).hom ≫ (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (appendIso obj [] k').inv = g :=
      (by simp : (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ _).hom = g)
    exact e.symm ▸ hg
  | @keep x l k f _ ih =>
    have e : (appendIso obj (x :: l) m).hom ≫ ((obj x ◁ f) ⊗ₘ g) ≫
        (appendIso obj (x :: k) k').inv =
        obj x ◁ ((appendIso obj l m).hom ≫ (f ⊗ₘ g) ≫ (appendIso obj k k').inv) :=
      keep' _ f g _
    change AdjacentCaps σ cap (x :: (l ++ m)) (x :: (k ++ k')) _
    exact e.symm ▸ ih.keep x
  | @drop a l k f _ ih =>
    have e : (appendIso obj (a :: σ a :: l) m).hom ≫ ((dropPair σ cap a l ≫ f) ⊗ₘ g) ≫
        (appendIso obj k k').inv = dropPair σ cap a (l ++ m) ≫ (appendIso obj l m).hom ≫
          (f ⊗ₘ g) ≫ (appendIso obj k k').inv :=
      drop' _ _ f g _
    change AdjacentCaps σ cap (a :: σ a :: (l ++ m)) (k ++ k') _
    exact e.symm ▸ ih.drop a

/-- Rows of caps between bracketed rows side by side. -/
theorem adjacentCaps_tensor {W W' X X' : FreeMonoidalCategory ι}
    {f : labelObj pt W ⟶ labelObj pt W'} {g : labelObj pt X ⟶ labelObj pt X'}
    (hf : AdjacentCaps σ cap (labels W) (labels W')
      ((wordIso pt W).inv ≫ f ≫ (wordIso pt W').hom))
    (hg : AdjacentCaps σ cap (labels X) (labels X')
      ((wordIso pt X).inv ≫ g ≫ (wordIso pt X').hom)) :
    AdjacentCaps σ cap (labels (W.tensor X)) (labels (W'.tensor X'))
      ((wordIso pt (W.tensor X)).inv ≫
        (f ⊗ₘ g : labelObj pt W ⊗ labelObj pt X ⟶ labelObj pt W' ⊗ labelObj pt X') ≫
          (wordIso pt (W'.tensor X')).hom) := by
  have key : ∀ {A A' B B' P P' Q Q' M M' : C} (a : A ≅ P) (b : A' ≅ P') (c : B ≅ Q) (d : B' ≅ Q')
      (f : A ⟶ B) (g : A' ⟶ B') (ap : M ≅ P ⊗ P') (ap' : M' ≅ Q ⊗ Q') (w : A ⊗ A' ≅ M)
      (w' : B ⊗ B' ≅ M'), w.hom = (a.hom ⊗ₘ b.hom) ≫ ap.inv →
      w'.hom = (c.hom ⊗ₘ d.hom) ≫ ap'.inv →
      w.inv ≫ (f ⊗ₘ g) ≫ w'.hom =
        ap.hom ≫ ((a.inv ≫ f ≫ c.hom) ⊗ₘ (b.inv ≫ g ≫ d.hom)) ≫ ap'.inv := by
    intros A A' B B' P P' Q Q' M M' a b c d f g ap ap' w w' h h'
    rw [h', Iso.inv_comp_eq, h]
    simp
  exact (key _ _ _ _ f g _ _ _ _ (wordIso_tensor pt W X) (wordIso_tensor pt W' X')) ▸
    adjacentCaps_append hf hg

omit [RightRigidCategory C] in
/-- Equal morphisms are rows of caps together. -/
theorem adjacentCaps_congr {obj : ι → C} {cap : ∀ a, obj a ⊗ obj (σ a) ⟶ 𝟙_ C} {l l' : List ι}
    {f g : wordObj obj l ⟶ wordObj obj l'} (h : AdjacentCaps σ cap l l' f) (e : g = f) :
    AdjacentCaps σ cap l l' g :=
  e.symm ▸ h

theorem adjacentCaps_id (W : FreeMonoidalCategory ι) :
    AdjacentCaps σ cap (labels W) (labels W)
      ((wordIso pt W).inv ≫ 𝟙 (labelObj pt W) ≫ (wordIso pt W).hom) := by
  rw [Category.id_comp, Iso.inv_hom_id]
  exact AdjacentCaps.refl σ cap _

section Feet

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X Y : ℕ → C)

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The word of one letter is a unitor. -/
theorem rightUnitor_inv_comp_tensor_id (Z : C) (h : Z = Z) :
    (ρ_ Z).inv ≫ (eqToHom h ⊗ₘ 𝟙 (𝟙_ C)) = (ρ_ Z).inv := by
  simp

/-- The cap of a foot and its partner. -/
def footCap (a : HoleFoot) :
    TangleB.RibbonCat.signedObj (footColour X Y a) ⊗
      TangleB.RibbonCat.signedObj (footColour X Y (footPartner a)) ⟶ 𝟙_ C :=
  eqToHom (congrArg TangleB.RibbonCat.signedObj (show footColour X Y a =
      ((footColour X Y (footPartner a)).1, !(footColour X Y (footPartner a)).2) by
      rw [footColour_footPartner, Bool.not_not])) ▷ _ ≫
    (letterPairing θ (footColour X Y (footPartner a))).evaluation'

theorem footCap_back (j : ℕ) : footCap θ X Y (Foot.back, j) = ε_ (Y j) ((Y j)ᘁ : C) :=
  (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)

theorem footCap_left (j : ℕ) : footCap θ X Y (Foot.left, j) = ε_ (X j) ((X j)ᘁ : C) :=
  (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)

/-- **The caps on the linking feet.** -/
theorem adjacentCaps_capHoleValue : ∀ n : ℕ,
    AdjacentCaps footPartner (footCap θ X Y) (labels (slotRow n)) (labels (holeRow n))
      ((wordIso (footColour X Y) (slotRow n)).inv ≫ capHoleValue X Y n ≫
        (wordIso (footColour X Y) (holeRow n)).hom)
  | 0 => adjacentCaps_id (cap := footCap θ X Y) .unit
  | n + 1 => by
    refine adjacentCaps_tensor (adjacentCaps_capHoleValue n) ?_
    have h := (AdjacentCaps.refl footPartner (footCap θ X Y) [(Foot.right, n)]).drop (Foot.back, n)
      |>.keep (Foot.left, n)
    refine adjacentCaps_congr h ?_
    refine (Iso.inv_comp_eq _).2 ?_
    rw [wordIso_tensor, wordIso_tensor, wordIso_tensor, wordIso_tensor,
      wordIso_of, wordIso_of, wordIso_of, wordIso_of]
    have key : ∀ (L B F R : C) (c : B ⊗ F ⟶ 𝟙_ C) (wL : L ⟶ L ⊗ 𝟙_ C) (wB : B ⟶ B ⊗ 𝟙_ C)
        (wF : F ⟶ F ⊗ 𝟙_ C) (wR : R ⟶ R ⊗ 𝟙_ C), wL = (ρ_ L).inv → wB = (ρ_ B).inv →
        wF = (ρ_ F).inv → wR = (ρ_ R).inv →
        (L ◁ c ≫ (ρ_ L).hom) ▷ R ≫
            (wL ⊗ₘ wR) ≫ ((α_ L (𝟙_ C) (R ⊗ 𝟙_ C)).hom ≫
              L ◁ (λ_ (R ⊗ 𝟙_ C)).hom) =
          (((wL ⊗ₘ ((wB ⊗ₘ wF) ≫
              ((α_ B (𝟙_ C) (F ⊗ 𝟙_ C)).hom ≫ B ◁ (λ_ (F ⊗ 𝟙_ C)).hom))) ≫
            ((α_ L (𝟙_ C) (B ⊗ (F ⊗ 𝟙_ C))).hom ≫ L ◁ (λ_ (B ⊗ (F ⊗ 𝟙_ C))).hom)) ⊗ₘ wR) ≫
          ((α_ L (B ⊗ (F ⊗ 𝟙_ C)) (R ⊗ 𝟙_ C)).hom ≫ L ◁ ((α_ B (F ⊗ 𝟙_ C) (R ⊗ 𝟙_ C)).hom ≫
              B ◁ ((α_ F (𝟙_ C) (R ⊗ 𝟙_ C)).hom ≫ F ◁ (λ_ (R ⊗ 𝟙_ C)).hom))) ≫
            L ◁ (((α_ B F (R ⊗ 𝟙_ C)).inv ≫ c ▷ (R ⊗ 𝟙_ C) ≫ (λ_ (R ⊗ 𝟙_ C)).hom) ≫
              𝟙 (R ⊗ 𝟙_ C)) := by
      rintro L B F R c _ _ _ _ rfl rfl rfl rfl
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    simp only [dropPair, footCap_back]
    exact (key ((X n)ᘁ : C) ((Y n)ᘁ : C) (Y n) (X n) (ε_ (Y n) ((Y n)ᘁ : C)) _ _ _ _
      (rightUnitor_inv_comp_tensor_id ((X n)ᘁ : C) rfl)
      (rightUnitor_inv_comp_tensor_id ((Y n)ᘁ : C) rfl)
      (rightUnitor_inv_comp_tensor_id (Y n) rfl)
      (rightUnitor_inv_comp_tensor_id (X n) rfl)).trans (Category.assoc _ _ _).symm

/-- **The caps on the feet round the holes.** -/
theorem adjacentCaps_capArchValue : ∀ n : ℕ,
    AdjacentCaps footPartner (footCap θ X Y) (labels (holeRow n))
      (labels (FreeMonoidalCategory.unit : FreeMonoidalCategory HoleFoot))
      ((wordIso (footColour X Y) (holeRow n)).inv ≫ capArchValue X Y n ≫
        (wordIso (footColour X Y) .unit).hom)
  | 0 => adjacentCaps_id (cap := footCap θ X Y) .unit
  | n + 1 => by
    have hpair : AdjacentCaps footPartner (footCap θ X Y) (labels (holePair n))
        (labels (FreeMonoidalCategory.unit : FreeMonoidalCategory HoleFoot))
        ((wordIso (footColour X Y) (holePair n)).inv ≫ ε_ (X n) ((X n)ᘁ : C) ≫
          (wordIso (footColour X Y) .unit).hom) := by
      refine adjacentCaps_congr
        ((AdjacentCaps.refl footPartner (footCap θ X Y) []).drop (Foot.left, n)) ?_
      refine (Iso.inv_comp_eq _).2 ?_
      rw [wordIso_tensor, wordIso_of, wordIso_of, wordIso_unit]
      have key : ∀ (L R : C) (c : L ⊗ R ⟶ 𝟙_ C) (wL : L ⟶ L ⊗ 𝟙_ C) (wR : R ⟶ R ⊗ 𝟙_ C),
          wL = (ρ_ L).inv → wR = (ρ_ R).inv →
          c ≫ 𝟙 (𝟙_ C) = ((wL ⊗ₘ wR) ≫
            ((α_ L (𝟙_ C) (R ⊗ 𝟙_ C)).hom ≫ L ◁ (λ_ (R ⊗ 𝟙_ C)).hom)) ≫
              ((α_ L R (𝟙_ C)).inv ≫ c ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 (𝟙_ C) := by
        rintro L R c _ _ rfl rfl
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
      simp only [dropPair, footCap_left]
      exact key ((X n)ᘁ : C) (X n) (ε_ (X n) ((X n)ᘁ : C)) _ _
        (rightUnitor_inv_comp_tensor_id ((X n)ᘁ : C) rfl) (rightUnitor_inv_comp_tensor_id (X n) rfl)
    have h := adjacentCaps_tensor (adjacentCaps_capArchValue n) hpair
    refine adjacentCaps_congr h ?_
    rw [wordIso_tensor (footColour X Y) .unit .unit, wordIso_unit]
    exact congrArg ((wordIso (footColour X Y) (holeRow (n + 1))).inv ≫ ·) (by
      simp [capArchValue]; rfl : (capArchValue X Y (n + 1) ≫ 𝟙 (𝟙_ C)) =
        (capArchValue X Y n ⊗ₘ ε_ (X n) ((X n)ᘁ : C)) ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ _).hom)

end Feet

/-- **The value of a diagram of caps between bracketed rows.** -/
theorem presentedVal_eq_rowComparison_comp [Preadditive C] [MonoidalPreadditive C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {P : ι → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hP : ∀ a, ((P a).2.2.1, (P a).2.2.2) = pt a)
    (P' : ι → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (hP' : ∀ a, ((P' a).2.2.1, (P' a).2.2.2) = pt a)
    {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred) {D : Diagram A B}
    {W W' : FreeMonoidalCategory ι} (hl : A.pointList = (labels W).map P)
    (hl' : B.pointList = (labels W').map P') {g}
    {e : Autonomous.listObj TangleB.RibbonCat.signedObj A.colWord =
      wordObj (fun a => TangleB.RibbonCat.signedObj (pt a)) (labels W)}
    {e' : wordObj (fun a => TangleB.RibbonCat.signedObj (pt a)) (labels W') =
      Autonomous.listObj TangleB.RibbonCat.signedObj B.colWord}
    (hD : D.presentedVal hθ hA hB =
      A.evalObjIso.hom ≫ eqToHom e ≫ g ≫ eqToHom e' ≫ B.evalObjIso.inv)
    {κ : labelObj pt W ⟶ labelObj pt W'} (hκ : g = (wordIso pt W).inv ≫ κ ≫ (wordIso pt W').hom)
    (h : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt W))
    (h' : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt W')) :
    D.presentedVal hθ hA hB =
      (rowComparison A _ h).hom ≫ κ ≫ (rowComparison B _ h').inv := by
  have bridge : ∀ {X : Boundary C} {V : FreeMonoidalCategory ι}
      (Q : ι → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (_ : ∀ a, ((Q a).2.2.1, (Q a).2.2.2) = pt a)
      (_ : X.pointList = (labels V).map Q)
      (hV : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt V))
      (u : wordObj (fun a => TangleB.RibbonCat.signedObj (pt a)) (labels V) =
        Autonomous.listObj TangleB.RibbonCat.signedObj X.colWord),
      (wordIso pt V).hom ≫ eqToHom u ≫ X.evalObjIso.inv = (rowComparison X _ hV).inv := by
    intro X V Q hQ hX hV u
    obtain rfl : (fun a => ((Q a).2.2.1, (Q a).2.2.2)) = pt := funext hQ
    let s := (nonempty_hom_listTree (fun a => ((Q a).2.2.1, (Q a).2.2.2)) V).some
    rw [evalObjIso_inv_eq hX (hV.trans (RibbonDiagramB.endObjs_eq_of_hom s)) u, ← Category.assoc,
      Iso.comp_inv_eq]
    simp only [wordIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [Iso.eq_inv_comp]
    simp [rowComparison, RibbonDiagramB.rowIso_hom_comp_rowMap]
  have hA' : A.evalObjIso.hom ≫ eqToHom e ≫ (wordIso pt W).inv = (rowComparison A _ h).hom := by
    simpa using congrArg Iso.inv (Iso.ext (bridge P hP hl h e.symm) :
      wordIso pt W ≪≫ eqToIso e.symm ≪≫ A.evalObjIso.symm = (rowComparison A _ h).symm)
  rw [hD, hκ, ← bridge P' hP' hl' h' e', ← hA']
  simp only [Category.assoc]

end DefectTQFT.HandlebodyModel

end
