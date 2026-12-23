import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerDual

/-!
# The values of cut-off corners

When some corners of a vertex are cut off by arcs of one colour, an arc is inserted between the
two legs at every such corner; the arc at the corner after the last leg runs round the outside.
This is what the morphisms that thread loops between the legs of a vertex compute.

## Main definitions and results

* `BordismPresentation.StringNets.cornerCups`: the value with the corners cut off.
* `BordismPresentation.StringNets.dressWord_eq_cornerCups`: it is the dressed vertex.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite castLine turnOn turnOff)
open _root_.StringNet (pivotalCoevaluation dressWord unitDualIso)

universe t w v u

section Word

variable {ι : Type w} {κ : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {a b : κ → List ι}

/-- Morphisms on blocks, the last block after the others. -/
theorem blockLift_concat (g : ∀ x, listObj o (a x) ⟶ listObj o (b x)) : ∀ (l : List κ) (j : κ)
    (h : (l ++ [j]).flatMap a = [] ++ (l.flatMap a ++ a j))
    (h' : l.flatMap b ++ a j = [] ++ (l.flatMap b ++ a j))
    (k : l.flatMap b ++ a j = l.flatMap b ++ (a j ++ []))
    (k' : (l ++ [j]).flatMap b = l.flatMap b ++ (b j ++ [])),
    blockLift g (l ++ [j]) =
      inWord (o := o) [] (a j) h h' (blockLift g l) ≫ inWord (o := o) (l.flatMap b) [] k k' (g j)
  | [], j, h, h', k, k' => by
    change inWord (o := o) [] [] rfl rfl (g j) ≫ inWord (o := o) (b j) [] _ _ (𝟙 (listObj o [])) =
      inWord (o := o) [] (a j) h h' (𝟙 (listObj o [])) ≫ inWord (o := o) [] [] k k' (g j)
    erw [inWord_id, inWord_id, inWord_comp_castIso, castIso_comp_inWord]
  | x :: l, j, h, h', k, k' => by
    have ih := blockLift_concat g l j (by simp) (by simp) (by simp) (by simp)
    simp only [List.cons_append, blockLift]
    rw [ih]
    simp only [inWord_of_comp, inWord_nest, Category.assoc]
    refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)))
      <;> simp

/-- Morphisms out of blocks that are spelt differently. -/
theorem blockMap_congr_words {B : κ → C} (h : ∀ x, a x = b x) (m : ∀ x, listObj o (b x) ⟶ B x) :
    ∀ (l : List κ) (e : l.flatMap a = l.flatMap b),
      blockMap a (fun x => (castIso o (h x)).hom ≫ m x) l = (castIso o e).hom ≫ blockMap b m l := by
  obtain rfl : a = b := funext h
  intro l e
  simp

/-- A concatenation of single letters is the product of their objects. -/
theorem listObj_flatMap_singleton (x : κ → ι) : ∀ l : List κ,
    listObj o (l.flatMap fun j => [x j]) = listObj (fun j => o (x j)) l
  | [] => rfl
  | j :: l => congrArg (o (x j) ⊗ ·) (listObj_flatMap_singleton x l)

/-- The product of one-letter blocks. -/
theorem blockIso_singleton (x : κ → ι) : ∀ l : List κ,
    (blockIso (A := o) (fun j => [x j]) (fun _ => Iso.refl _) l).hom =
      eqToHom (listObj_flatMap_singleton x l) ≫ listMap (fun j => (ρ_ (o (x j))).inv) l
  | [] => (Category.id_comp _).symm
  | j :: l => by
    change (appIso o [x j] (l.flatMap fun j => [x j])).hom ≫
      (𝟙 _ ⊗ₘ (blockIso (A := o) (fun j => [x j]) (fun _ => Iso.refl _) l).hom) = _
    rw [blockIso_singleton x l]
    refine Eq.trans ?_ (congrArg (· ≫ listMap (fun j => (ρ_ (o (x j))).inv) (j :: l))
      (MonoidalCategory.whiskerLeft_eqToHom (o (x j)) (listObj_flatMap_singleton x l)))
    simp only [appIso_cons_hom, appIso_nil_hom, List.nil_append, listMap_cons,
      tensorHom_def', MonoidalCategory.whiskerLeft_comp]
    monoidal

end Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The two ends of the arc in a corner, where there is one. -/
abbrev cupLegs (A : C) (t : Bool) : List (C × Bool) :=
  optLeg (A, true) t ++ optLeg (A, false) t

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The arc in a corner between two legs, where there is one. -/
def cornerArc (A : C) : ∀ t : Bool, 𝟙_ C ⟶ lineObj (cupLegs A t)
  | true => turnOn (A, true)
  | false => 𝟙 _

/-- The arc round the outside of a vertex, where there is one. -/
def outerArc (A : C) : ∀ t : Bool, 𝟙_ C ⟶ lineObj (optLeg (A, false) t ++ optLeg (A, true) t)
  | true => turnOn (A, false)
  | false => 𝟙 _

/-- The evaluation of the arc round the outside. -/
def closingArc (A : C) : ∀ t : Bool, lineObj (optLeg (A, false) t ++ optLeg (A, true) t) ⟶ 𝟙_ C
  | true => turnOff (A, false)
  | false => 𝟙 _

/-- The arcs inserted after the legs `x`, after those marked by `t`. -/
def insertArcs {J : Type t} (A : C) (x : J → C × Bool) (t : J → Bool) (l : List J) :
    lineObj (l.flatMap fun i => [x i]) ⟶ lineObj (l.flatMap fun i => [x i] ++ cupLegs A (t i)) :=
  blockLift (o := lineLetter)
    (fun i => inWord (o := lineLetter) (X := []) [x i] [] (by simp) (by simp) (cornerArc A (t i))) l

/-- The value with the corners cut off: an arc after every leg marked by `t`, the one after the
last leg round the outside. -/
def cornerCups {J : Type t} (A : C) (x : J → C × Bool) (t : J → Bool) (l : List J) (j : J)
    (ψ : 𝟙_ C ⟶ lineObj ((l ++ [j]).map x)) :
    𝟙_ C ⟶ lineObj (optLeg (A, false) (t j) ++
      (((l.flatMap fun i => [x i] ++ cupLegs A (t i)) ++ [x j]) ++ optLeg (A, true) (t j))) :=
  outerArc A (t j) ≫
    inWord (o := lineLetter) (X := []) (optLeg (A, false) (t j)) (optLeg (A, true) (t j)) rfl rfl
      (ψ ≫ inWord (o := lineLetter) [] [x j] (by simp [List.map_eq_flatMap]) rfl
        (insertArcs A x t l))

/-- An arc in a corner followed by the evaluation round the outside is straight. -/
theorem cornerArc_zigzag (A : C) : ∀ t : Bool,
    inWord (o := lineLetter) (X := []) (L' := cupLegs A t ++ optLeg (A, true) t) []
        (optLeg (A, true) t) rfl rfl (cornerArc A t) ≫
      inWord (o := lineLetter) (Y := []) (optLeg (A, true) t) []
        (by cases t <;> rfl) (by cases t <;> rfl) (closingArc A t) = 𝟙 _
  | true => by
    refine Eq.trans ?_ (linePairing.zag (A, false))
    refine congrArg₂ (· ≫ ·) ?_ rfl
    exact congrArg (inWord (o := lineLetter) (X := []) [] [(A, true)] rfl rfl)
      (Category.comp_id (turnOn (A, true))).symm
  | false => id_word (o := lineLetter) rfl rfl rfl rfl

/-- The coevaluation in a corner as an arc. -/
theorem coevaluation_comp_colourIso (A : C) : ∀ t : Bool,
    η_ (cornerColour A t) ((cornerColour A t)ᘁ) ≫
        ((colourIso A t).hom ⊗ₘ (dualColourIso A t).hom) =
      cornerArc A t ≫ (appIso lineLetter (optLeg (A, true) t) (optLeg (A, false) t)).hom
  | true => by
    change η_ A (Aᘁ : C) ≫ ((ρ_ A).inv ⊗ₘ (ρ_ (Aᘁ : C)).inv) =
      (η_ A (Aᘁ : C) ≫ A ◁ (ρ_ (Aᘁ : C)).inv) ≫
        A ◁ (λ_ ((Aᘁ : C) ⊗ 𝟙_ C)).inv ≫ (α_ A (𝟙_ C) ((Aᘁ : C) ⊗ 𝟙_ C)).inv
    monoidal
  | false => by
    refine (congrArg (_ ≫ ·) (id_tensorHom (𝟙_ C) (unitDualIso C).hom)).trans ?_
    refine _root_.StringNet.coevaluation_comp_unitDualIso_hom.trans ?_
    exact unitors_inv_equal.symm.trans (Category.id_comp _).symm

/-- The coevaluation round the outside as an arc. -/
theorem pivotalCoevaluation_comp_colourIso (A : C) : ∀ t : Bool,
    pivotalCoevaluation (cornerColour A t) ≫
        ((dualColourIso A t).hom ⊗ₘ (colourIso A t).hom) =
      outerArc A t ≫ (appIso lineLetter (optLeg (A, false) t) (optLeg (A, true) t)).hom
  | true => by
    change pivotalCoevaluation A ≫ ((ρ_ (Aᘁ : C)).inv ⊗ₘ (ρ_ A).inv) =
      (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁
          ((PivotalCategoryB.pivotalIso A).inv ≫ (ρ_ A).inv)) ≫
        (Aᘁ : C) ◁ (λ_ (A ⊗ 𝟙_ C)).inv ≫ (α_ (Aᘁ : C) (𝟙_ C) (A ⊗ 𝟙_ C)).inv
    dsimp only [pivotalCoevaluation]
    monoidal
  | false => by
    refine (congrArg (_ ≫ ·) (tensorHom_id (unitDualIso C).hom (𝟙_ C))).trans ?_
    refine _root_.StringNet.pivotalCoevaluation_unit.trans ?_
    exact unitors_inv_equal.symm.trans (Category.id_comp _).symm

/-- The evaluation round the outside as an arc. -/
theorem colourIso_comp_closingArc (A : C) : ∀ t : Bool,
    ((dualColourIso A t).hom ⊗ₘ (colourIso A t).hom) ≫
        (appIso lineLetter (optLeg (A, false) t) (optLeg (A, true) t)).inv ≫ closingArc A t =
      ε_ (cornerColour A t) ((cornerColour A t)ᘁ)
  | true => by
    change ((ρ_ (Aᘁ : C)).inv ⊗ₘ (ρ_ A).inv) ≫
      ((α_ (Aᘁ : C) (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ (Aᘁ : C) ◁ (λ_ (A ⊗ 𝟙_ C)).hom) ≫
        (Aᘁ : C) ◁ (ρ_ A).hom ≫ ε_ A (Aᘁ : C) = ε_ A (Aᘁ : C)
    monoidal
  | false => by
    refine (congrArg ((_ ⊗ₘ _) ≫ ·) (Category.comp_id _)).trans ?_
    refine (congrArg (· ≫ _) (tensorHom_id (unitDualIso C).hom (𝟙_ C))).trans ?_
    exact (congrArg (_ ≫ ·) unitors_equal).trans
      _root_.StringNet.unitDualIso_hom_whiskerRight_comp

variable {J : Type t} (A : C) (s : J → J) (x : J → C × Bool) (σ : J → Bool)

omit [RightRigidCategory C] [PivotalCategoryB C] [Category.{v} C] [MonoidalCategory C] in
/-- The legs with the arcs in the corners after them, between the ends of the outer arc. -/
theorem flatMap_crossBlock (m : ℕ) (b : J) (hb : s^[m + 1] b = b) :
    optLeg (A, false) (σ (s (s^[m] b))) ++
        ((((List.iterate s b m).flatMap fun i => [x i] ++ cupLegs A (σ (s i))) ++
          [x (s^[m] b)]) ++ optLeg (A, true) (σ (s (s^[m] b)))) =
      (List.iterate s b (m + 1)).flatMap fun i => crossBlock A (σ i) (x i) (σ (s i)) := by
  have h := flatMap_corner_eq (ι := C × Bool) s (fun i => optLeg (A, false) (σ i))
    (fun i => optLeg (A, true) (σ (s i))) (fun i => [x i]) m b
  rw [List.iterate_add s b m 1, List.flatMap_append, ← Function.iterate_succ_apply' s m b, hb]
  simp only [List.iterate, List.flatMap_cons, List.flatMap_nil, List.append_nil, crossBlock]
  rw [← List.append_assoc (optLeg (A, false) (σ b)), ← List.append_assoc (optLeg (A, false) (σ b)),
    h, ← Function.iterate_succ_apply' s m b, hb]
  simp

/-- The arc after the last leg, closed, is the arc round the outside. -/
theorem cornerCups_eq_closingArc (t : J → Bool) (l : List J) (j : J) {s₀ : Bool} (hs : t j = s₀)
    {L : List J} (hL : L = l ++ [j]) (ψ : 𝟙_ C ⟶ lineObj (L.flatMap fun i => [x i]))
    (ψ' : 𝟙_ C ⟶ lineObj ((l ++ [j]).map x)) (hψ : HEq ψ ψ') {M : List (C × Bool)}
    (h : optLeg (A, false) s₀ ++ ((L.flatMap fun i => [x i] ++ cupLegs A (t i)) ++
        optLeg (A, true) s₀) =
      M ++ ((optLeg (A, false) s₀ ++ optLeg (A, true) s₀) ++ []))
    (h' : M = M ++ ([] ++ []))
    (k : optLeg (A, false) (t j) ++ (((l.flatMap fun i => [x i] ++ cupLegs A (t i)) ++ [x j]) ++
      optLeg (A, true) (t j)) = M) :
    outerArc A s₀ ≫
        inWord (o := lineLetter) (X := []) (optLeg (A, false) s₀) (optLeg (A, true) s₀) rfl rfl ψ ≫
          inWord (o := lineLetter) (optLeg (A, false) s₀) (optLeg (A, true) s₀) rfl rfl
            (insertArcs A x t L) ≫
            inWord (o := lineLetter) (Y := []) M [] h h' (closingArc A s₀) =
      cornerCups A x t l j ψ' ≫ castLine k := by
  subst hs hL
  obtain rfl : ψ = ψ' ≫ castLine List.map_eq_flatMap := by
    refine eq_of_heq (hψ.trans ?_)
    simp [castLine]
  rw [insertArcs, blockLift_concat _ l j (by simp) (by simp) (by simp) (by simp)]
  simp only [cornerCups, castLine_eq, inWord_of_comp, inWord_nest, inWord_castIso, Category.assoc,
    inWord_comp_castIso]
  rw [inWord_lift (optLeg (A, false) (t j) ++ ((l.flatMap fun i => [x i] ++ cupLegs A (t i)) ++
      [x j])) [] (cornerArc_zigzag A (t j)) (by simp) (by simp) (by rw [← k]; simp) (by simp),
    inWord_comp_castIso]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [List.map_eq_flatMap, ← k]

/-- **Loops threaded between the legs of a vertex are arcs that cut off its corners.** -/
theorem dressWord_eq_cornerCups (m : ℕ) (b : J) (hb : s^[m + 1] b = b)
    (ψ : 𝟙_ C ⟶ listObj (fun i => lineLetter (x i)) (List.iterate s b (m + 1)))
    (ψ' : 𝟙_ C ⟶ lineObj ((List.iterate s b m ++ [s^[m] b]).map x))
    (hψ : HEq ψ ψ') :
    dressWord (A := fun i => lineLetter (x i)) (P := fun i => ((cornerColour A (σ i))ᘁ : C))
        (S := fun i => cornerColour A (σ (s i))) s
        (fun i => η_ (cornerColour A (σ (s i))) _) (m + 1) b
        (pivotalCoevaluation (cornerColour A (σ b)))
        (eqToHom (congrArg (fun y => ((cornerColour A (σ y))ᘁ : C) ⊗ cornerColour A (σ b)) hb) ≫
          ε_ (cornerColour A (σ b)) ((cornerColour A (σ b))ᘁ)) ψ ≫
      listMap (fun i => (crossIso A (σ i) (x i) (σ (s i))).hom) (List.iterate s b (m + 1)) ≫
        (blockIso (A := lineLetter) (fun i => crossBlock A (σ i) (x i) (σ (s i)))
          (fun _ => Iso.refl _) (List.iterate s b (m + 1))).inv =
      cornerCups A x (fun i => σ (s i)) (List.iterate s b m) (s^[m] b) ψ' ≫
        castLine (flatMap_crossBlock A s x σ m b hb) := by
  let U : J → List (C × Bool) := fun i => optLeg (A, false) (σ i)
  let T : J → List (C × Bool) := fun i => optLeg (A, true) (σ (s i))
  let X : J → List (C × Bool) := fun i => [x i]
  have hev : ∀ {y z : Bool} (hy : y = z),
      ((dualColourIso A y).hom ⊗ₘ (colourIso A z).hom) ≫
          ((appIso lineLetter (optLeg (A, false) y) (optLeg (A, true) z)).inv ≫
            castLine (congrArg (fun w => optLeg (A, false) w ++ optLeg (A, true) z) hy) ≫
              closingArc A z) =
        eqToHom (congrArg (fun w => ((cornerColour A w)ᘁ : C) ⊗ cornerColour A z) hy) ≫
          ε_ (cornerColour A z) ((cornerColour A z)ᘁ) := by
    intro y z hy
    subst hy
    simpa [castLine] using colourIso_comp_closingArc A y
  have h1 := _root_.StringNet.dressWord_natural_leg (A := fun i => lineLetter (x i))
    (B := fun i => listObj lineLetter (X i)) (P := fun i => ((cornerColour A (σ i))ᘁ : C))
    (S := fun i => cornerColour A (σ (s i))) s (fun i => η_ (cornerColour A (σ (s i))) _)
    (fun i => (ρ_ (lineLetter (x i))).inv) (m + 1) b
    (pivotalCoevaluation (cornerColour A (σ b)))
    (eqToHom (congrArg (fun y => ((cornerColour A (σ y))ᘁ : C) ⊗ cornerColour A (σ b)) hb) ≫
      ε_ (cornerColour A (σ b)) ((cornerColour A (σ b))ᘁ)) ψ
  have h2 := _root_.StringNet.dressWord_natural_strand (A := fun i => listObj lineLetter (X i))
    (P := fun i => ((cornerColour A (σ i))ᘁ : C)) (S := fun i => cornerColour A (σ (s i)))
    (P₂ := fun i => listObj lineLetter (U i)) (S₂ := fun i => listObj lineLetter (T i))
    s (fun i => η_ (cornerColour A (σ (s i))) _) (fun i => (dualColourIso A (σ i)).hom)
    (fun i => (colourIso A (σ (s i))).hom) (m + 1) b (colourIso A (σ b)).hom
    (pivotalCoevaluation (cornerColour A (σ b)))
    (eqToHom (congrArg (fun y => ((cornerColour A (σ y))ᘁ : C) ⊗ cornerColour A (σ b)) hb) ≫
      ε_ (cornerColour A (σ b)) ((cornerColour A (σ b))ᘁ))
    (outerArc A (σ b) ≫ (appIso lineLetter (U b) (optLeg (A, true) (σ b))).hom)
    ((appIso lineLetter (U (s^[m + 1] b)) (optLeg (A, true) (σ b))).inv ≫
      castLine (congrArg (fun y => optLeg (A, false) (σ y) ++ optLeg (A, true) (σ b)) hb) ≫
        closingArc A (σ b))
    (pivotalCoevaluation_comp_colourIso A (σ b)) (hev (congrArg σ hb))
    (ψ ≫ listMap (fun i => (ρ_ (lineLetter (x i))).inv) (List.iterate s b (m + 1)))
  rw [h1] at h2
  have h3 := dressWord_eq_blockLift (o := lineLetter) s U T X
    (fun i => cornerArc A (σ (s i))) (m + 1) b (optLeg (A, true) (σ b)) (outerArc A (σ b))
    (castLine (congrArg (fun y => optLeg (A, false) (σ y) ++ optLeg (A, true) (σ b)) hb) ≫
      closingArc A (σ b))
    (ψ ≫ eqToHom (listObj_flatMap_singleton x _).symm)
    (by rw [← List.append_assoc, flatMap_corner_eq]; simp) (by simp)
  rw [blockIso_singleton] at h3
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h3
  rw [show (fun i => η_ (cornerColour A (σ (s i))) ((cornerColour A (σ (s i)))ᘁ) ≫
      ((colourIso A (σ (s i))).hom ⊗ₘ (dualColourIso A (σ (s i))).hom)) =
      fun i => cornerArc A (σ (s i)) ≫ (appIso lineLetter (T i) (U (s i))).hom from
    funext fun i => coevaluation_comp_colourIso A (σ (s i))] at h2
  refine Eq.trans ?_ (Eq.trans ((congrArg (· ≫ listMap
    (fun i => (dressedBlock (o := lineLetter) U T X i).hom) _ ≫ _) h2).trans h3) ?_)
  · rw [Category.assoc, Category.assoc, ← reassoc_of% listMap_comp, ← reassoc_of% listMap_comp]
    refine congrArg (fun z => _ ≫ z ≫ _) (listMap_congr fun i _ => ?_)
    simp only [crossIso, dressedBlock, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, U, T, X,
      Category.assoc]
    simp [tensorHom_def]
  · rw [castLine_eq, inWord_of_comp, inWord_castIso, castIso_comp_inWord]
    refine cornerCups_eq_closingArc A x (fun i => σ (s i)) _ _
      ((congrArg σ (Function.iterate_succ_apply' s m b)).symm.trans (congrArg σ hb))
      (List.iterate_add s b m 1) _ ψ' ?_ _ (by simp) _
    exact (comp_eqToHom_heq ψ _).trans hψ

end BordismPresentation.StringNets
