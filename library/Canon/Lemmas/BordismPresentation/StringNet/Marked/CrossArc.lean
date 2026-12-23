import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerValue
import Canon.Lemmas.StringNet.ExtendedLoopUnit

/-!
# A strand round a value with a source

A strand that is threaded between the legs of a value and closed round it crosses the source of
the value. When the source is an object of the centre it crosses it by the half-braiding.

## Main definitions and results

* `BordismPresentation.StringNets.arcAround`: a strand that passes round a value, in words.
* `BordismPresentation.StringNets.crossArc`: the strand that crosses an object of the centre.
* `BordismPresentation.StringNets.crossClose_eq_crossArc`: loops threaded between the legs of a
  vertex are arcs that cut off its corners, the first of which crosses the source.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj castLine turnOn)
open _root_.StringNet (crossClose thread pivotalCoevaluation)

universe w t v u

section Word

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}

/-- A value `g` with the source `H` and a strand `a` that passes round it and crosses the source
by `c`. -/
def arcAround {H : C} {U : List ι} (Q : List ι) (c : H ⊗ listObj o U ⟶ listObj o U ⊗ H)
    (a : listObj o [] ⟶ listObj o (U ++ Q)) {L : List ι} (g : H ⟶ listObj o L) :
    H ⟶ listObj o (U ++ (L ++ Q)) :=
  (ρ_ H).inv ≫ H ◁ (a ≫ (appIso o U Q).hom) ≫ (α_ _ _ _).inv ≫ c ▷ listObj o Q ≫
    (α_ _ _ _).hom ≫ listObj o U ◁ (g ▷ listObj o Q ≫ (appIso o L Q).inv) ≫
      (appIso o U (L ++ Q)).inv

/-- A morphism after a value with a strand round it acts inside the word. -/
theorem arcAround_comp {H : C} {U : List ι} (Q : List ι) (c : H ⊗ listObj o U ⟶ listObj o U ⊗ H)
    (a : listObj o [] ⟶ listObj o (U ++ Q)) {L L' : List ι} (g : H ⟶ listObj o L)
    (f : listObj o L ⟶ listObj o L') :
    arcAround Q c a (g ≫ f) = arcAround Q c a g ≫ inWord U Q rfl rfl f := by
  simp [arcAround, inWord, onRight, onLeft]

/-- A morphism on the end of a word that is spelt with three parts. -/
theorem close_eq_inWord {A R U' Q L : List ι} (p : A = R ++ U')
    (e : listObj o (U' ++ Q) ⟶ listObj o []) (q : L = R ++ ((U' ++ Q) ++ []))
    (q' : R = R ++ ([] ++ [])) (r : A ++ Q = L) :
    (castIso o p).hom ▷ listObj o Q ≫ (appIso o R U').hom ▷ listObj o Q ≫
        (α_ _ _ _).hom ≫ listObj o R ◁ ((appIso o U' Q).inv ≫ e) ≫ (ρ_ _).hom =
      (appIso o A Q).inv ≫ (castIso o r).hom ≫ inWord R [] q q' e := by
  subst p r
  have key := appIso_assoc o R U' Q
  rw [castIso_refl, Iso.refl_hom, id_whiskerRight, Category.id_comp,
    ← cancel_epi (appIso o (R ++ U') Q).hom, Iso.hom_inv_id_assoc, reassoc_of% key,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc]
  simp only [inWord, onRight, onLeft_nil, Category.assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp, MonoidalCategory.whiskerLeft_comp]
  rw [← appIso_nil_right_inv o R]
  simp [castIso]

/-- A strand laid around a vertex with an incoming strand, along words. -/
theorem crossClose_eq_arcAround {H W L' : C} {U U' Q R R' L : List ι}
    (c : H ⊗ listObj o U ⟶ listObj o U ⊗ H) (a : listObj o [] ⟶ listObj o (U ++ Q))
    (e : listObj o (U' ++ Q) ⟶ listObj o []) {t : listObj o U ⊗ W ⟶ L' ⊗ listObj o U'}
    {w : L' ⟶ listObj o L} {b : W ⟶ listObj o R} {β : listObj o R ⟶ listObj o R'}
    (p : U ++ R' = L ++ U')
    (ht : t ≫ w ▷ listObj o U' ≫ (appIso o L U').inv =
      listObj o U ◁ b ≫ (appIso o U R).inv ≫ onRight U β ≫ (castIso o p).hom)
    (h : U ++ (R' ++ Q) = L ++ ((U' ++ Q) ++ [])) (h' : L = L ++ ([] ++ [])) (ψ : H ⟶ W) :
    crossClose c (a ≫ (appIso o U Q).hom) ((appIso o U' Q).inv ≫ e) t ψ ≫ w =
      arcAround Q c a (ψ ≫ b ≫ β) ≫ inWord L [] h h' e := by
  have ht' : t ≫ w ▷ listObj o U' = listObj o U ◁ (b ≫ β) ≫ (appIso o U R').inv ≫
      (castIso o p).hom ≫ (appIso o L U').hom := by
    rw [← cancel_mono (appIso o L U').inv, Category.assoc, ht]
    simp [onRight]
  rw [← _root_.StringNet.crossClose_comp_whiskerRight, ht']
  have hc := close_eq_inWord (o := o) p e h h' ((List.append_assoc U R' Q).trans rfl)
  simp only [crossClose, comp_whiskerRight, Category.assoc]
  rw [hc, arcAround]
  have key := appIso_inv_assoc (o := o) U R' Q
  rw [reassoc_of% key]
  simp
end Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The arcs after the legs depend on the marked legs alone. -/
theorem insertArcs_congr {J : Type t} (A : C) (x : J → C × Bool) {t t' : J → Bool} {l : List J}
    (ht : ∀ i ∈ l, t' i = t i) :
    ∃ h : (l.flatMap fun i => [x i] ++ cupLegs A (t i)) =
        l.flatMap fun i => [x i] ++ cupLegs A (t' i),
      insertArcs A x t' l = insertArcs A x t l ≫ castLine h := by
  induction l with
  | nil => exact ⟨rfl, (Category.comp_id _).symm⟩
  | cons i l ih =>
    obtain ⟨h, e⟩ := ih fun j hj => ht j (List.mem_cons_of_mem i hj)
    have hi := ht i List.mem_cons_self
    have key : ∀ {b b' : Bool} (hb : b' = b)
        {P P' : List (C × Bool)} (hP : P = P')
        {g : lineObj (l.flatMap fun i => [x i]) ⟶ lineObj P}
        {g' : lineObj (l.flatMap fun i => [x i]) ⟶ lineObj P'} (hg : g' = g ≫ castLine hP)
        (hw : ([x i] ++ cupLegs A b) ++ P = ([x i] ++ cupLegs A b') ++ P'),
        inWord (o := lineLetter) [] (l.flatMap fun i => [x i]) rfl rfl
            (inWord (o := lineLetter) (L := [x i]) (L' := [x i] ++ cupLegs A b') (X := []) [x i] []
              (by simp) (by simp) (cornerArc A b')) ≫
          inWord (o := lineLetter) ([x i] ++ cupLegs A b') [] (by simp) (by simp) g' =
        (inWord (o := lineLetter) [] (l.flatMap fun i => [x i]) rfl rfl
            (inWord (o := lineLetter) (L := [x i]) (L' := [x i] ++ cupLegs A b) (X := []) [x i] []
              (by simp) (by simp) (cornerArc A b)) ≫
          inWord (o := lineLetter) ([x i] ++ cupLegs A b) [] (by simp) (by simp) g) ≫
            castLine hw := by
      intro b b' hb P P' hP g g' hg hw
      subst hb hP hg
      simp [castLine]
    exact ⟨by simp only [List.flatMap_cons, hi, h], key hi h e _⟩

/-- The arc in the corner after the last leg, closed, is no arc. -/
theorem insertArcs_comp_closingArc {J : Type t} (A : C) (x : J → C × Bool) {t t' : J → Bool}
    {l : List J} {j : J} (ht : ∀ i ∈ l, t' i = t i) (hj : t' j = false) {s₀ : Bool} (hs : t j = s₀)
    {L : List J} (hL : L = l ++ [j]) {M : List (C × Bool)}
    (h : optLeg (A, false) s₀ ++ ((L.flatMap fun i => [x i] ++ cupLegs A (t i)) ++
        optLeg (A, true) s₀) =
      M ++ ((optLeg (A, false) s₀ ++ optLeg (A, true) s₀) ++ []))
    (h' : M = M ++ ([] ++ []))
    (k : optLeg (A, false) s₀ ++ ((L.flatMap fun i => [x i] ++ cupLegs A (t' i)) ++
        optLeg (A, true) s₀) = M) :
    inWord (o := lineLetter) (optLeg (A, false) s₀) (optLeg (A, true) s₀) rfl rfl
        (insertArcs A x t L) ≫
      inWord (o := lineLetter) (Y := []) M [] h h' (closingArc A s₀) =
    inWord (o := lineLetter) (optLeg (A, false) s₀) (optLeg (A, true) s₀) rfl rfl
        (insertArcs A x t' L) ≫ castLine k := by
  subst hs hL
  obtain ⟨e, he⟩ := insertArcs_congr A x ht
  have hj' : ∀ {b : Bool} (hb : b = false) {P Q : List (C × Bool)} (h₁ : P = [x j])
      (h₂ : Q = [x j] ++ cupLegs A b) (u : P = Q),
      inWord (o := lineLetter) (X := []) [x j] [] (by simp [h₁]) (by simp [h₂]) (cornerArc A b) =
        castLine u := by
    intro b hb P Q h₁ h₂ u
    subst hb h₁
    exact inWord_id _ _ _ _
  unfold insertArcs at he ⊢
  rw [blockLift_concat _ l j (by simp) (by simp) (by simp) (by simp),
    blockLift_concat _ l j (by simp) (by simp) (by simp) (by simp), he,
    hj' hj rfl rfl (by simp [hj])]
  simp only [castLine_eq, inWord_of_comp, inWord_nest, inWord_castIso, Category.assoc,
    inWord_comp_castIso]
  rw [inWord_lift (optLeg (A, false) (t j) ++ ((l.flatMap fun i => [x i] ++ cupLegs A (t i)) ++
      [x j])) [] (cornerArc_zigzag A (t j)) (by simp) (by simp) (by
        rw [← k]; simpa [hj] using e.symm) (by simp),
    inWord_comp_castIso]

/-- The value `g` with the source `y`, an object of the centre, and a strand coloured `A` that
passes round it and crosses the source by the half-braiding, where it is present. -/
noncomputable def crossArc (A : C) (y : Center C) {L : List (C × Bool)} (g : y.1 ⟶ lineObj L) :
    ∀ t : Bool, y.1 ⟶ lineObj (optLeg (A, false) t ++ (L ++ optLeg (A, true) t))
  | true => (ρ_ y.1).inv ≫ y.1 ◁ turnOn (A, false) ≫ (α_ y.1 (Aᘁ : C) (lineObj [(A, true)])).inv ≫
      (y.2.β (Aᘁ : C)).hom ▷ lineObj [(A, true)] ≫ (α_ (Aᘁ : C) y.1 (lineObj [(A, true)])).hom ≫
        (Aᘁ : C) ◁ (g ▷ lineObj [(A, true)] ≫ (appIso lineLetter L [(A, true)]).inv)
  | false => g ≫ castLine (by simp)

omit [PivotalCategoryB C] in
/-- A half-braiding crosses a single leg by the half-braiding of its colour. -/
theorem halfBraiding_singleton (y : Center C) (a : C × Bool) {R : List (C × Bool)} {Z : C}
    (r : 𝟙_ C ⟶ lineLetter a ⊗ Z) (g : y.1 ⊗ Z ⟶ lineObj R) :
    (ρ_ y.1).inv ≫ y.1 ◁ (r ≫ (ρ_ (lineLetter a)).inv ▷ Z) ≫
          (α_ y.1 (lineObj [a]) Z).inv ≫ (y.2.β (lineObj [a])).hom ▷ Z ≫
            (α_ (lineObj [a]) y.1 Z).hom ≫ lineObj [a] ◁ g ≫ (appIso lineLetter [a] R).inv =
      (ρ_ y.1).inv ≫ y.1 ◁ r ≫ (α_ y.1 (lineLetter a) Z).inv ≫ (y.2.β (lineLetter a)).hom ▷ Z ≫
        (α_ (lineLetter a) y.1 Z).hom ≫ lineLetter a ◁ g := by
  have hβ := y.2.naturality (ρ_ (lineLetter a)).inv
  have e : (appIso lineLetter [a] R).inv = (ρ_ (lineLetter a)).hom ▷ lineObj R := by
    rw [appIso_cons_inv, appIso_nil_inv]
    exact triangle _ _
  change (ρ_ y.1).inv ≫ y.1 ◁ (r ≫ (ρ_ (lineLetter a)).inv ▷ Z) ≫
          (α_ y.1 (lineLetter a ⊗ 𝟙_ C) Z).inv ≫ (y.2.β (lineLetter a ⊗ 𝟙_ C)).hom ▷ Z ≫
            (α_ (lineLetter a ⊗ 𝟙_ C) y.1 Z).hom ≫ (lineLetter a ⊗ 𝟙_ C) ◁ g ≫ _ = _
  rw [e, whisker_exchange, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hβ]
  simp

/-- The strand that passes round a value, in words. -/
theorem crossArc_eq_arcAround (A : C) (y : Center C) {L : List (C × Bool)} (g : y.1 ⟶ lineObj L) :
    ∀ t : Bool, crossArc A y g t = arcAround (U := optLeg (A, false) t) (optLeg (A, true) t)
      (y.2.β (lineObj (optLeg (A, false) t))).hom (outerArc A t) g
  | true => by
    refine (halfBraiding_singleton y (A, false) (turnOn (A, false)) _).symm.trans ?_
    have e : (appIso lineLetter [(A, false)] [(A, true)]).hom =
        (ρ_ (Aᘁ : C)).inv ▷ lineObj [(A, true)] := by
      rw [appIso_cons_hom, appIso_nil_hom]
      exact triangle_assoc_comp_left_inv _ _
    exact congrArg (fun z => (ρ_ y.1).inv ≫ y.1 ◁ (turnOn (A, false) ≫ z) ≫ _) e.symm
  | false => by
    have hβ : (y.2.β (𝟙_ C)).hom = _ := _root_.StringNet.discCross_unit (some y)
    change g ≫ castLine (by simp) = (ρ_ y.1).inv ≫ y.1 ◁ (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫
      (α_ y.1 (𝟙_ C) (𝟙_ C)).inv ≫ (y.2.β (𝟙_ C)).hom ▷ 𝟙_ C ≫ (α_ (𝟙_ C) y.1 (𝟙_ C)).hom ≫
        𝟙_ C ◁ (g ▷ 𝟙_ C ≫ (appIso lineLetter L []).inv) ≫ (λ_ (lineObj (L ++ []))).hom
    have e : (appIso lineLetter L []).inv =
        (ρ_ (lineObj L)).hom ≫ (castIso lineLetter (List.append_nil L).symm).hom := by
      rw [← appIso_nil_right_inv]
      simp
    rw [hβ, e]
    change _ = (ρ_ y.1).inv ≫ y.1 ◁ (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫
      (α_ y.1 (𝟙_ C) (𝟙_ C)).inv ≫ ((ρ_ y.1).hom ≫ (λ_ y.1).inv) ▷ 𝟙_ C ≫
        (α_ (𝟙_ C) y.1 (𝟙_ C)).hom ≫ _
    rw [castLine_eq]
    monoidal

section Thread

variable {J : Type t} (A : C) (s : J → J) (x : J → C × Bool) (σ : J → Bool)

omit [RightRigidCategory C] [PivotalCategoryB C] [Category.{v} C] [MonoidalCategory C] in
/-- The legs with the arcs in the corners between them, between the ends of the arc round them. -/
theorem flatMap_crossBlock_inner {m : ℕ} {b : J} (hb : s^[m + 1] b = b) {t' : J → Bool}
    (ht : ∀ i ∈ List.iterate s b m, t' i = σ (s i)) (ht' : t' (s^[m] b) = false) :
    optLeg (A, false) (σ b) ++ (((List.iterate s b (m + 1)).flatMap fun i =>
        [x i] ++ cupLegs A (t' i)) ++ optLeg (A, true) (σ b)) =
      (List.iterate s b (m + 1)).flatMap fun i => crossBlock A (σ i) (x i) (σ (s i)) := by
  rw [← flatMap_crossBlock A s x σ m b hb, ← Function.iterate_succ_apply' s m b, hb,
    List.iterate_add s b m 1, List.flatMap_append, List.flatMap_congr fun i hi => by rw [ht i hi]]
  simp [ht']

/-- **A loop threaded between the legs of a vertex that crosses its source.** -/
theorem crossClose_eq_crossArc (y : Center C) {m : ℕ} {b : J} (hb : s^[m + 1] b = b)
    {t' : J → Bool} (ht : ∀ i ∈ List.iterate s b m, t' i = σ (s i)) (ht' : t' (s^[m] b) = false)
    (ψ : y.1 ⟶ listObj (fun i => lineLetter (x i)) (List.iterate s b (m + 1))) :
    crossClose (y.2.β ((cornerColour A (σ b))ᘁ : C)).hom
        (pivotalCoevaluation (cornerColour A (σ b)))
        (eqToHom (congrArg (fun y => ((cornerColour A (σ y))ᘁ : C) ⊗ cornerColour A (σ b)) hb) ≫
          ε_ (cornerColour A (σ b)) ((cornerColour A (σ b))ᘁ))
        (thread (A := fun i => lineLetter (x i)) (P := fun i => ((cornerColour A (σ i))ᘁ : C))
          (S := fun i => cornerColour A (σ (s i))) s
          (fun i => η_ (cornerColour A (σ (s i))) _) (m + 1) b) ψ ≫
      listMap (fun i => (crossIso A (σ i) (x i) (σ (s i))).hom) (List.iterate s b (m + 1)) ≫
        (blockIso (A := lineLetter) (fun i => crossBlock A (σ i) (x i) (σ (s i)))
          (fun _ => Iso.refl _) (List.iterate s b (m + 1))).inv =
      crossArc A y (ψ ≫ eqToHom (listObj_flatMap_singleton (o := lineLetter) x _).symm ≫
          insertArcs A x t' (List.iterate s b (m + 1))) (σ b) ≫
        castLine (flatMap_crossBlock_inner A s x σ hb ht ht') := by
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
  have h1 := _root_.StringNet.crossClose_natural_leg (y.2.β ((cornerColour A (σ b))ᘁ : C)).hom
    (pivotalCoevaluation (cornerColour A (σ b)))
    (eqToHom (congrArg (fun y => ((cornerColour A (σ y))ᘁ : C) ⊗ cornerColour A (σ b)) hb) ≫
      ε_ (cornerColour A (σ b)) ((cornerColour A (σ b))ᘁ))
    (_root_.StringNet.thread_natural_leg (A := fun i => lineLetter (x i))
      (B := fun i => listObj lineLetter (X i)) (P := fun i => ((cornerColour A (σ i))ᘁ : C))
      (S := fun i => cornerColour A (σ (s i))) s (fun i => η_ (cornerColour A (σ (s i))) _)
      (fun i => (ρ_ (lineLetter (x i))).inv) (m + 1) b) ψ
  have h2 := _root_.StringNet.crossClose_natural_strand
    (c := (y.2.β ((cornerColour A (σ b))ᘁ : C)).hom) (c' := (y.2.β (lineObj (U b))).hom)
    (dualColourIso A (σ b)).hom (dualColourIso A (σ (s^[m + 1] b))).hom (colourIso A (σ b)).hom
    _ (y.2.naturality _).symm
    (pivotalCoevaluation_comp_colourIso A (σ b)) (hev (congrArg σ hb))
    (_root_.StringNet.thread_natural_strand (A := fun i => listObj lineLetter (X i))
      (P := fun i => ((cornerColour A (σ i))ᘁ : C)) (S := fun i => cornerColour A (σ (s i)))
      (P₂ := fun i => listObj lineLetter (U i)) (S₂ := fun i => listObj lineLetter (T i))
      s (fun i => η_ (cornerColour A (σ (s i))) _) (fun i => (dualColourIso A (σ i)).hom)
      (fun i => (colourIso A (σ (s i))).hom) (m + 1) b)
    (ψ ≫ listMap (fun i => (ρ_ (lineLetter (x i))).inv) (List.iterate s b (m + 1)))
  rw [h1] at h2
  rw [show (fun i => η_ (cornerColour A (σ (s i))) ((cornerColour A (σ (s i)))ᘁ) ≫
      ((colourIso A (σ (s i))).hom ⊗ₘ (dualColourIso A (σ (s i))).hom)) =
      fun i => cornerArc A (σ (s i)) ≫ (appIso lineLetter (T i) (U (s i))).hom from
    funext fun i => coevaluation_comp_colourIso A (σ (s i))] at h2
  have h3 := crossClose_eq_arcAround (o := lineLetter) (y.2.β (lineObj (U b))).hom
    (outerArc A (σ b))
    (castLine (congrArg (fun y => optLeg (A, false) (σ y) ++ optLeg (A, true) (σ b)) hb) ≫
      closingArc A (σ b))
    (flatMap_corner_eq s U T X (m + 1) b)
    (thread_eq_blockLift (o := lineLetter) s U T X (fun i => cornerArc A (σ (s i))) (m + 1) b)
    (by rw [← List.append_assoc, flatMap_corner_eq]; simp [U]) (by simp)
    (ψ ≫ listMap (fun i => (ρ_ (lineLetter (x i))).inv) (List.iterate s b (m + 1)))
  have hb' : listMap (fun i => (ρ_ (lineLetter (x i))).inv) (List.iterate s b (m + 1)) ≫
      (blockIso (A := lineLetter) X (fun _ => Iso.refl _) (List.iterate s b (m + 1))).inv =
      eqToHom (listObj_flatMap_singleton (o := lineLetter) x _).symm := by
    rw [Iso.comp_inv_eq, blockIso_singleton, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine Eq.trans ?_ (Eq.trans ((congrArg (· ≫ listMap
    (fun i => (dressedBlock (o := lineLetter) U T X i).hom) _ ≫ (blockIso (A := lineLetter)
      (fun i => U i ++ (X i ++ T i)) (fun _ => Iso.refl _) (List.iterate s b (m + 1))).inv)
        h2).trans h3) ?_)
  · rw [Category.assoc, Category.assoc, ← reassoc_of% listMap_comp, ← reassoc_of% listMap_comp]
    refine congrArg (fun z => _ ≫ z ≫ _) (listMap_congr fun i _ => ?_)
    simp only [crossIso, dressedBlock, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, U, T, X,
      Category.assoc]
    simp [tensorHom_def]
  · rw [Category.assoc, reassoc_of% hb', crossArc_eq_arcAround, ← Category.assoc ψ,
      ← Category.assoc ψ, arcAround_comp, arcAround_comp, castLine_eq, inWord_of_comp,
      inWord_castIso, castIso_comp_inWord, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) (insertArcs_comp_closingArc A x (t := fun i => σ (s i)) ht ht'
      ((congrArg σ (Function.iterate_succ_apply' s m b)).symm.trans (congrArg σ hb))
      (List.iterate_add s b m 1) _ _ _)

end Thread

end BordismPresentation.StringNets
