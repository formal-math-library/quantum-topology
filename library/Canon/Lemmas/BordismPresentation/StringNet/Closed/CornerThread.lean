import Canon.Lemmas.BordismPresentation.StringNet.Normal.BlockLift
import Canon.Lemmas.StringNet.Thread

/-!
# Threading strands along words

When the legs of a vertex and the strands threaded between them are products of words, the
morphisms of `StringNet.thread` are the insertions of the corner values between the blocks, and
a dressed vertex is the value closed around the inserted corners.

## Main definitions and results

* `BordismPresentation.StringNets.blockSplit`: a word in three parts as a dressed leg.
* `BordismPresentation.StringNets.cornerInsert`: the corner value after a block.
* `BordismPresentation.StringNets.thread_eq_blockLift`,
  `BordismPresentation.StringNets.dressWord_eq_blockLift`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.StringNet (insertCorner threadStep thread dressWord)

universe w t v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}

/-- The inverse comparison for three words, by the associator. -/
theorem appIso_inv_assoc (X Y Z : List ι) :
    (appIso o X Y).inv ▷ listObj o Z ≫ (appIso o (X ++ Y) Z).inv ≫
        (castIso o (List.append_assoc X Y Z)).hom =
      (α_ _ _ _).hom ≫ listObj o X ◁ (appIso o Y Z).inv ≫ (appIso o X (Y ++ Z)).inv := by
  rw [← cancel_mono ((appIso o X (Y ++ Z)).hom ≫ listObj o X ◁ (appIso o Y Z).hom)]
  simp only [Category.assoc, ← appIso_assoc o X Y Z, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight_assoc]
  simp

/-- A word in three parts as a leg between two strands. -/
def blockSplit (U X T : List ι) :
    (listObj o U ⊗ listObj o X) ⊗ listObj o T ≅ listObj o (U ++ (X ++ T)) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (listObj o U) (appIso o X T).symm ≪≫ (appIso o U (X ++ T)).symm

/-- A value inserted in front of a word, on a word with one more part. -/
theorem insertCorner_appIso (T U R : List ι) (k : listObj o [] ⟶ listObj o (T ++ U))
    (h : T ++ (U ++ R) = (T ++ U) ++ R) :
    insertCorner (k ≫ (appIso o T U).hom) (listObj o R) ≫
        listObj o T ◁ (appIso o U R).inv ≫ (appIso o T (U ++ R)).inv ≫ (castIso o h).hom =
      onLeft k R := by
  simp only [insertCorner, onLeft, appIso_nil_hom, comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% appIso_inv_assoc (o := o) T U R]
  simp [← comp_whiskerRight_assoc]

/-- A word in three parts and a further word as four nested parts. -/
theorem blockSplit_whiskerRight (U X T Z : List ι) {W : List ι} (p : T ++ Z = W)
    (h : (U ++ (X ++ T)) ++ Z = U ++ (X ++ W)) :
    (blockSplit (o := o) U X T).hom ▷ listObj o Z ≫ (appIso o (U ++ (X ++ T)) Z).inv ≫
        (castIso o h).hom =
      (α_ _ _ _).hom ≫ (listObj o U ⊗ listObj o X) ◁ ((appIso o T Z).inv ≫ (castIso o p).hom) ≫
        (α_ _ _ _).hom ≫ listObj o U ◁ (appIso o X W).inv ≫ (appIso o U (X ++ W)).inv := by
  subst p
  have hc : ∀ {A B : List ι} (p : A = B) (q : U ++ A = U ++ B),
      (appIso o U A).inv ≫ (castIso o q).hom =
        listObj o U ◁ (castIso o p).hom ≫ (appIso o U B).inv := by
    intro A B p q
    subst p
    simp
  rw [show (castIso o h).hom = (castIso o (List.append_assoc U (X ++ T) Z)).hom ≫
    (castIso o (congrArg (U ++ ·) (List.append_assoc X T Z))).hom from
      (castIso_hom_trans o _ _).symm]
  simp only [blockSplit, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, comp_whiskerRight,
    Category.assoc]
  rw [reassoc_of% appIso_inv_assoc (o := o) U (X ++ T) Z, hc (List.append_assoc X T Z),
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc, appIso_inv_assoc (o := o) X T Z]
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
  monoidal

/-- One step of threading through a block. -/
theorem insertCorner_block (U X T U' R : List ι) (k : listObj o [] ⟶ listObj o (T ++ U'))
    (h : (U ++ (X ++ T)) ++ (U' ++ R) = U ++ (X ++ ((T ++ U') ++ R))) :
    (α_ _ _ _).inv ≫ (listObj o U ⊗ listObj o X) ◁
          insertCorner (k ≫ (appIso o T U').hom) (listObj o R) ≫ (α_ _ _ _).inv ≫
        ((blockSplit U X T).hom ⊗ₘ (appIso o U' R).inv) ≫
          (appIso o (U ++ (X ++ T)) (U' ++ R)).inv ≫ (castIso o h).hom =
      listObj o U ◁ (appIso o X R).inv ≫ (appIso o U (X ++ R)).inv ≫
        onRight U (onRight X (onLeft k R)) := by
  rw [← insertCorner_appIso T U' R k (List.append_assoc T U' R).symm, tensorHom_def',
    Category.assoc, blockSplit_whiskerRight U X T (U' ++ R) (List.append_assoc T U' R).symm h]
  simp only [onRight, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
  monoidal

/-- A step of threading followed by a threading along words. -/
theorem threadStep_block (U X T U' U'' R R' : List ι) {W W' : C}
    (k : listObj o [] ⟶ listObj o (T ++ U')) (t : listObj o U' ⊗ W ⟶ W' ⊗ listObj o U'')
    (b : W ⟶ listObj o R) (a : W' ⟶ listObj o R')
    (τ : listObj o (U' ++ R) ⟶ listObj o (R' ++ U''))
    (ht : t ≫ a ▷ listObj o U'' ≫ (appIso o R' U'').inv =
      listObj o U' ◁ b ≫ (appIso o U' R).inv ≫ τ)
    (h : (U ++ (X ++ T)) ++ (U' ++ R) = U ++ (X ++ ((T ++ U') ++ R))) :
    threadStep (P := listObj o U) (A := listObj o X) (k ≫ (appIso o T U').hom) t ≫
        (((blockSplit U X T).hom ⊗ₘ a) ≫ (appIso o (U ++ (X ++ T)) R').inv) ▷ listObj o U'' ≫
        (appIso o ((U ++ (X ++ T)) ++ R') U'').inv ≫
        (castIso o (List.append_assoc (U ++ (X ++ T)) R' U'')).hom =
      listObj o U ◁ ((𝟙 (listObj o X) ⊗ₘ b) ≫ (appIso o X R).inv) ≫
        (appIso o U (X ++ R)).inv ≫ onRight U (onRight X (onLeft k R)) ≫
        (castIso o h.symm).hom ≫ onRight (U ++ (X ++ T)) τ := by
  have hr : (appIso o (U ++ (X ++ T)) (U' ++ R)).inv ≫ onRight (U ++ (X ++ T)) τ =
      listObj o (U ++ (X ++ T)) ◁ τ ≫ (appIso o (U ++ (X ++ T)) (R' ++ U'')).inv := by
    simp [onRight]
  have hs := insertCorner_block U X T U' R k h
  have hs' := congrArg (fun z => z ≫ (castIso o h.symm).hom ≫ onRight (U ++ (X ++ T)) τ) hs
  simp only [Category.assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp, hr] at hs'
  simp only [threadStep, Category.assoc, comp_whiskerRight,
    appIso_inv_assoc (o := o) (U ++ (X ++ T)) R' U'', MonoidalCategory.whiskerLeft_comp]
  rw [← tensorHom_id ((blockSplit (o := o) U X T).hom ⊗ₘ a), ← associator_inv_naturality_assoc,
    Iso.inv_hom_id_assoc, tensorHom_id,
    reassoc_of% _root_.StringNet.tensorHom_comp_whiskerLeft' (blockSplit (o := o) U X T).hom
      (a ▷ listObj o U'') (appIso o R' U'').inv,
    reassoc_of% _root_.StringNet.whiskerLeft_comp_tensorHom' t (blockSplit (o := o) U X T).hom
      (a ▷ listObj o U'' ≫ (appIso o R' U'').inv), ht,
    ← _root_.StringNet.whiskerLeft_comp_tensorHom', ← _root_.StringNet.tensorHom_comp_whiskerLeft',
    Category.assoc, Category.assoc]
  have e₁ : (α_ (listObj o U ⊗ listObj o X) (listObj o T) (listObj o U' ⊗ W)).inv ≫
      ((listObj o U ⊗ listObj o X) ⊗ listObj o T) ◁ listObj o U' ◁ b =
      (listObj o U ⊗ listObj o X) ◁ listObj o T ◁ listObj o U' ◁ b ≫ (α_ _ _ _).inv :=
    (associator_inv_naturality_right _ _ _).symm
  rw [reassoc_of% e₁, ← whiskerLeft_comp_assoc, ← _root_.StringNet.insertCorner_natural,
    whiskerLeft_comp_assoc, ← associator_inv_naturality_right_assoc, hs', id_tensorHom]

/-- A morphism after a fixed word as a morphism inside a word. -/
theorem onRight_eq_inWord (U : List ι) {X Y : List ι} (f : listObj o X ⟶ listObj o Y) :
    onRight U f = inWord U [] (by simp) (by simp) f := by
  simp [inWord, onLeft_nil, onRight_comp, onRight_castIso]

/-- A morphism after a fixed word that is followed by a transport. -/
theorem onRight_of_comp_castIso (U : List ι) {X Y Z : List ι} (f : listObj o X ⟶ listObj o Y)
    (h : Y = Z) :
    onRight U (f ≫ (castIso o h).hom) =
      onRight U f ≫ (castIso o (congrArg (U ++ ·) h)).hom := by
  rw [onRight_comp, onRight_castIso]

section Thread

variable {J : Type t} (s : J → J) (U T X : J → List ι)
  (k : ∀ j, listObj o [] ⟶ listObj o (T j ++ U (s j)))

/-- The value in a corner inserted after the block before it. -/
def cornerInsert (j : J) : listObj o (X j) ⟶ listObj o (X j ++ (T j ++ U (s j))) :=
  inWord (X j) [] (by simp) (by simp) (k j)

omit k in
/-- The blocks with the corners after them, regrouped. -/
theorem flatMap_corner_eq : ∀ (n : ℕ) (i : J),
    U i ++ (List.iterate s i n).flatMap (fun j => X j ++ (T j ++ U (s j))) =
      (List.iterate s i n).flatMap (fun j => U j ++ (X j ++ T j)) ++ U (s^[n] i)
  | 0, i => by simp
  | n + 1, i => by
    simp only [List.iterate, List.flatMap_cons, List.append_assoc, flatMap_corner_eq n (s i),
      Function.iterate_succ_apply]

/-- The words of a dressed leg. -/
def dressedBlock (j : J) :
    (listObj o (U j) ⊗ listObj o (X j)) ⊗ listObj o (T j) ≅ listObj o (U j ++ (X j ++ T j)) :=
  blockSplit (U j) (X j) (T j)

/-- Threading along words is inserting the values of the corners. -/
theorem thread_eq_blockLift : ∀ (n : ℕ) (i : J),
    thread (A := fun j => listObj o (X j)) (P := fun j => listObj o (U j))
        (S := fun j => listObj o (T j)) s (fun j => k j ≫ (appIso o (T j) (U (s j))).hom) n i ≫
      (listMap (fun j => (dressedBlock U T X j).hom) (List.iterate s i n) ≫
        (blockIso (A := o) (fun j => U j ++ (X j ++ T j)) (fun _ => Iso.refl _)
          (List.iterate s i n)).inv) ▷ listObj o (U (s^[n] i)) ≫
      (appIso o ((List.iterate s i n).flatMap fun j => U j ++ (X j ++ T j)) (U (s^[n] i))).inv =
    listObj o (U i) ◁ (blockIso (A := o) X (fun _ => Iso.refl _) (List.iterate s i n)).inv ≫
      (appIso o (U i) ((List.iterate s i n).flatMap X)).inv ≫
      onRight (U i) (blockLift (cornerInsert s U T X k) (List.iterate s i n)) ≫
      (castIso o (flatMap_corner_eq s U T X n i)).hom
  | 0, i => by
    have hc : (castIso o (flatMap_corner_eq s U T X 0 i)).hom =
        (castIso o (List.append_nil (U i))).hom := rfl
    rw [hc]
    change ((ρ_ (listObj o (U i))).hom ≫ (λ_ (listObj o (U i))).inv) ≫
        (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) ▷ listObj o (U i) ≫ (λ_ (listObj o (U i))).hom =
      listObj o (U i) ◁ 𝟙 (𝟙_ C) ≫ (appIso o (U i) []).inv ≫ onRight (U i) (𝟙 (listObj o [])) ≫
        (castIso o (List.append_nil (U i))).hom
    rw [onRight_id, Category.comp_id, id_whiskerRight]
    erw [Category.id_comp, Category.id_comp, appIso_nil_right_inv]
    simp
  | n + 1, i => by
    have key := threadStep_block (U i) (X i) (T i) (U (s i)) (U (s^[n] (s i)))
      ((List.iterate s (s i) n).flatMap X)
      ((List.iterate s (s i) n).flatMap fun j => U j ++ (X j ++ T j)) (k i)
      (thread (A := fun j => listObj o (X j)) (P := fun j => listObj o (U j))
        (S := fun j => listObj o (T j)) s (fun j => k j ≫ (appIso o (T j) (U (s j))).hom) n (s i))
      (blockIso (A := o) X (fun _ => Iso.refl _) (List.iterate s (s i) n)).inv
      (listMap (fun j => (dressedBlock U T X j).hom) (List.iterate s (s i) n) ≫
        (blockIso (A := o) (fun j => U j ++ (X j ++ T j)) (fun _ => Iso.refl _)
          (List.iterate s (s i) n)).inv)
      (onRight (U (s i)) (blockLift (cornerInsert s U T X k) (List.iterate s (s i) n)) ≫
        (castIso o (flatMap_corner_eq s U T X n (s i))).hom)
      (thread_eq_blockLift n (s i)) (by simp)
    refine (cancel_mono (castIso o (List.append_assoc (U i ++ (X i ++ T i))
      ((List.iterate s (s i) n).flatMap fun j => U j ++ (X j ++ T j)) (U (s^[n] (s i))))).hom).1
        ?_
    refine ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans ?_
    refine Eq.trans ?_ ((key.trans ?_).trans ((Category.assoc _ _ _).trans
      (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))))).symm)
    · change threadStep _ _ ≫ (((dressedBlock U T X i).hom ⊗ₘ _) ≫
        ((𝟙 _ ⊗ₘ _) ≫ (appIso o _ _).inv)) ▷ _ ≫ _ = _
      simp only [dressedBlock, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      rfl
    · have hins : onRight (U i) (onRight (X i) (onLeft (k i)
          ((List.iterate s (s i) n).flatMap X))) =
          onRight (U i) (inWord (o := o) [] ((List.iterate s (s i) n).flatMap X)
            rfl rfl (cornerInsert s U T X k i)) ≫
          (castIso o (congrArg (U i ++ ·) (List.append_assoc (X i) (T i ++ U (s i))
            ((List.iterate s (s i) n).flatMap X)))).hom := by
        rw [← onRight_of_comp_castIso]
        congr 1
        rw [cornerInsert, inWord_nest, inWord_comp_castIso]
        · simp [inWord]
        · simp
      change _ = listObj o (U i) ◁ ((𝟙 _ ⊗ₘ _) ≫ (appIso o _ _).inv) ≫
        (appIso o (U i) (X i ++ (List.iterate s (s i) n).flatMap X)).inv ≫
        onRight (U i) (inWord (o := o) [] _ rfl rfl (cornerInsert s U T X k i) ≫
          inWord (o := o) (X i ++ (T i ++ U (s i))) [] _ _
            (blockLift (cornerInsert s U T X k) (List.iterate s (s i) n))) ≫ _ ≫ _
      rw [hins, onRight_comp, onRight_comp, onRight_castIso]
      simp only [Category.assoc, castIso_hom_trans_assoc]
      congr 3
      simp only [onRight_eq_inWord, inWord_nest, inWord_comp_castIso, castIso_comp_inWord]
      erw [castIso_hom_trans, inWord_comp_castIso, inWord_nest]
      refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;>
        simp

/-- A dressed vertex along words is the value with the corner values inserted, closed around
it. -/
theorem dressWord_eq_blockLift (n : ℕ) (i : J) (Q : List ι)
    (c : listObj o [] ⟶ listObj o (U i ++ Q))
    (e : listObj o (U (s^[n] i) ++ Q) ⟶ listObj o [])
    (ψ : listObj o [] ⟶ listObj o ((List.iterate s i n).flatMap X))
    (h : U i ++ ((List.iterate s i n).flatMap (fun j => X j ++ (T j ++ U (s j))) ++ Q) =
      (List.iterate s i n).flatMap (fun j => U j ++ (X j ++ T j)) ++
        ((U (s^[n] i) ++ Q) ++ []))
    (h' : (List.iterate s i n).flatMap (fun j => U j ++ (X j ++ T j)) =
      (List.iterate s i n).flatMap (fun j => U j ++ (X j ++ T j)) ++ ([] ++ [])) :
    dressWord (A := fun j => listObj o (X j)) (P := fun j => listObj o (U j))
        (S := fun j => listObj o (T j)) s (fun j => k j ≫ (appIso o (T j) (U (s j))).hom) n i
        (c ≫ (appIso o (U i) Q).hom) ((appIso o (U (s^[n] i)) Q).inv ≫ e)
        (ψ ≫ (blockIso (A := o) X (fun _ => Iso.refl _) (List.iterate s i n)).hom) ≫
      listMap (fun j => (dressedBlock U T X j).hom) (List.iterate s i n) ≫
        (blockIso (A := o) (fun j => U j ++ (X j ++ T j)) (fun _ => Iso.refl _)
          (List.iterate s i n)).inv =
    c ≫ inWord (U i) Q rfl rfl ψ ≫
      inWord (U i) Q rfl rfl (blockLift (cornerInsert s U T X k) (List.iterate s i n)) ≫
        inWord ((List.iterate s i n).flatMap fun j => U j ++ (X j ++ T j)) [] h h' e := by
  have hb : inWord (U i) Q rfl rfl ψ ≫
      inWord (U i) Q rfl rfl (blockLift (cornerInsert s U T X k) (List.iterate s i n)) =
      (appIso o (U i) Q).hom ≫
        ((ρ_ (listObj o (U i))).inv ≫ listObj o (U i) ◁ ψ ≫
          (appIso o (U i) ((List.iterate s i n).flatMap X)).inv ≫
          onRight (U i) (blockLift (cornerInsert s U T X k) (List.iterate s i n))) ▷ listObj o Q ≫
        (appIso o (U i ++ _) Q).inv ≫ (castIso o (List.append_assoc (U i) _ Q)).hom := by
    have hu : (appIso o (U i) []).inv ≫ onRight (U i) ψ =
        listObj o (U i) ◁ ψ ≫ (appIso o (U i) _).inv := by
      simp [onRight]
    have hρ : (ρ_ (listObj o (U i))).inv ≫ (appIso o (U i) []).inv =
        (castIso o (List.append_nil (U i)).symm).hom := by
      rw [← cancel_mono (castIso o (List.append_nil (U i))).hom, Category.assoc,
        appIso_nil_right_inv]
      simp
    rw [inWord_comp, ← reassoc_of% hu, reassoc_of% hρ, ← onRight_comp]
    have key : ∀ {A B : List ι} (f : listObj o A ⟶ listObj o B) (hA : U i ++ Q = U i ++ (A ++ Q))
        (hA' : U i = U i ++ A),
        inWord (U i) Q hA rfl f = (appIso o (U i) Q).hom ≫
          ((castIso o hA').hom ≫ onRight (U i) f) ▷ listObj o Q ≫
          (appIso o (U i ++ B) Q).inv ≫ (castIso o (List.append_assoc (U i) B Q)).hom := by
      intro A B f hA hA'
      have e₁ : onLeft ((castIso o hA').hom ≫ onRight (U i) f) Q ≫
          (castIso o (List.append_assoc (U i) B Q)).hom = inWord (U i) Q hA rfl f := by
        rw [onLeft_comp, onLeft_castIso, onLeft_onRight]
        simp [inWord]
      rw [← e₁]
      simp [onLeft]
    exact key _ _ _
  have hstep := thread_eq_blockLift s U T X k n i
  generalize listMap (fun j => (dressedBlock U T X j).hom) (List.iterate s i n) ≫
    (blockIso (A := o) (fun j => U j ++ (X j ++ T j)) (fun _ => Iso.refl _)
      (List.iterate s i n)).inv = a at hstep ⊢
  have hψ := congrArg (fun z => (ρ_ (listObj o (U i))).inv ≫
    listObj o (U i) ◁ (ψ ≫ (blockIso (A := o) X (fun _ => Iso.refl _)
      (List.iterate s i n)).hom) ≫ z) hstep
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc] at hψ
  simp only [dressWord, Category.assoc]
  rw [reassoc_of% hb]
  have hclose : ∀ {A : List ι} (R : List ι) (p : A = R ++ U (s^[n] i)) {L₂ : List ι}
      (q : L₂ = R ++ ((U (s^[n] i) ++ Q) ++ [])) (h'' : R = R ++ ([] ++ []))
      (r : A ++ Q = L₂),
      (castIso o p).hom ▷ listObj o Q ≫ (appIso o R (U (s^[n] i))).hom ▷ listObj o Q ≫
          (α_ _ _ _).hom ≫ listObj o R ◁ ((appIso o (U (s^[n] i)) Q).inv ≫ e) ≫ (ρ_ _).hom =
        (appIso o A Q).inv ≫ (castIso o r).hom ≫ inWord R [] q h'' e := by
    intro A R p L₂ q h'' r
    subst p r
    have key := appIso_assoc o R (U (s^[n] i)) Q
    rw [castIso_refl, Iso.refl_hom, id_whiskerRight, Category.id_comp,
      ← cancel_epi (appIso o (R ++ U (s^[n] i)) Q).hom, Iso.hom_inv_id_assoc, reassoc_of% key,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc]
    simp only [inWord, onRight, onLeft_nil, Category.assoc, castIso_refl, Iso.refl_hom,
      Category.id_comp, MonoidalCategory.whiskerLeft_comp]
    rw [← appIso_nil_right_inv o R]
    simp [castIso]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 2
  rw [← rightUnitor_naturality, whisker_exchange_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  have hθ := congrArg (· ≫ (appIso o ((List.iterate s i n).flatMap fun j => U j ++ (X j ++ T j))
    (U (s^[n] i))).hom) hψ
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hθ
  rw [hθ]
  simp only [comp_whiskerRight, Category.assoc]
  congr 4
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  exact hclose _ (flatMap_corner_eq s U T X n i) h h' _

end Thread

end BordismPresentation.StringNets
