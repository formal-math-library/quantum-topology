import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerValue
import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.StringNet.Walk
import Canon.StringNet.Plaquette

/-!
# A loop round a vertex in normal form

Adding a loop round a vertex `p` to a coloured graph dual to a cell decomposition gives the
graph whose strand across an edge is the old strand between the arcs of the loop at the ends of
the edge that lie at `p`, with the values of the faces cut off at their corners at `p`.

## Main definitions and results

* `BordismPresentation.StringNets.crossLine`: the strands across an edge.
* `BordismPresentation.StringNets.cornerValue`: the value in a face.
* `BordismPresentation.StringNets.loops_loopAt_mk_eq_sidesClass`: the class of the graph with
  the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine)
open _root_.StringNet (walk posDart leg boundaryWord loopColour loopConv loopConvAux cornerDress
  signedHom negConv)

universe w t v u

variable {C : Type u} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (o : _root_.StringNet.Orientation M)

/-- Whether a dart starts at the vertex `p`. -/
noncomputable def startsAt (p : V) (d : D) : Bool :=
  open Classical in decide (M.vert d = p)

/-- The leg across a dart as a signed colour. -/
abbrev dartLeg (X : E → C) (d : D) : C × Bool :=
  (X (M.edge d), o.1 d)

/-- The line across an edge when a loop coloured `A` runs round the vertex `p`. -/
noncomputable abbrev crossLine (p : V) (A : C) (X : E → C) (e : E) : List (C × Bool) :=
  crossBlock A (startsAt (M := M) p (posDart M o e)) (X e, true)
    (startsAt (M := M) p ((M.rot⁻¹ * M.flip) (posDart M o e)))

/-- The line across an edge seen from a side of it. -/
theorem sideWord_crossLine (p : V) (A : C) (X : E → C) (d : D) :
    sideWord o (crossLine o p A X) (fun e => oppositeLine (crossLine o p A X e)) d =
      crossBlock A (startsAt (M := M) p d) (dartLeg o X d)
        (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)) := by
  cases h : o.1 d
  · simp only [sideWord, crossLine, dartLeg, h, Bool.false_eq_true, if_false,
      oppositeLine_crossBlock, startsAt]
    rw [_root_.StringNet.posDart_edge_of_neg M o h, _root_.StringNet.vert_next_flip,
      _root_.StringNet.vert_flip_eq_vert_next]
    rfl
  · simp only [sideWord, crossLine, dartLeg, h, if_true,
      _root_.StringNet.posDart_edge_of_pos M o h]

/-- The walk round a face with its last dart apart. -/
theorem walk_eq_concat (d : D) :
    walk M d = List.iterate (M.rot⁻¹ * M.flip) d
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1) ++
      [(⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - 1] d] := by
  conv_lhs => rw [walk, ← Nat.sub_add_cancel (_root_.StringNet.walk_period_pos M d)]
  exact List.iterate_add _ _ _ 1

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (base : F → D)

omit [PivotalCategoryB C] in
/-- The value of a vertex as a value on the line of its legs. -/
theorem boundaryWord_eq_lineObj (X : E → C) (f : F) :
    boundaryWord M o base X f =
      lineObj ((List.iterate (M.rot⁻¹ * M.flip) (base f)
          (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1) ++
        [(⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1]
          (base f)]).map (dartLeg o X)) := by
  rw [← walk_eq_concat]
  exact Autonomous.listObj_eq_of_map_eq (by rw [List.map_map]; rfl)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The lines along the sides of a face, between the ends of the arc round the outside. -/
theorem flatMap_crossSide (p : V) (A : C) (X : E → C) (f : F) :
    optLeg (A, false) (startsAt (M := M) p ((M.rot⁻¹ * M.flip)
        ((⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1]
          (base f)))) ++
      ((((List.iterate (M.rot⁻¹ * M.flip) (base f)
          (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1)).flatMap fun d =>
            [dartLeg o X d] ++
              cupLegs A (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) ++
          [dartLeg o X ((⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip))
            (base f) - 1] (base f))]) ++
        optLeg (A, true) (startsAt (M := M) p ((M.rot⁻¹ * M.flip)
          ((⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1]
            (base f))))) =
      (walk M (base f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e)) := by
  rw [funext (sideWord_crossLine o p A X), flatMap_crossBlock A _ _ (startsAt (M := M) p) _ _
    (by rw [Nat.sub_add_cancel (_root_.StringNet.walk_period_pos M (base f)),
      Function.iterate_minimalPeriod]),
    Nat.sub_add_cancel (_root_.StringNet.walk_period_pos M (base f))]

/-- The value in a face when a loop coloured `A` runs round the vertex `p`: the corners at `p` are
cut off. -/
noncomputable def cornerValue (p : V) (A : C) (X : E → C) (f : F)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    𝟙_ C ⟶ lineObj ((walk M (base f)).flatMap
      (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))) :=
  cornerCups A (dartLeg o X) (fun d => startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)) _ _
      (ψ ≫ eqToHom (boundaryWord_eq_lineObj o base X f)) ≫
    castLine (flatMap_crossSide o base p A X f)

/-- The vertex of a face with loops is the value with cut-off corners, read in blocks. -/
theorem cornerDress_eq_cornerValue (p : V) (A : C) (X : E → C) (f : F)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerDress o base (fun v => cornerColour A (open Classical in decide (v = p)))
        (fun d => η_ (cornerColour A (open Classical in
          decide (M.vert ((M.rot⁻¹ * M.flip) d) = p))) _) X f ψ =
      cornerValue o base p A X f ψ ≫
        blockMap (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))
          (fun d => castLine (sideWord_crossLine o p A X d) ≫
            (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
              (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) (walk M (base f)) := by
  have key : ∀ (n m : ℕ) (hn : n = m + 1) (hb : (⇑(M.rot⁻¹ * M.flip))^[n] (base f) = base f)
      (ψ : 𝟙_ C ⟶ listObj (leg M o X) (List.iterate (M.rot⁻¹ * M.flip) (base f) n))
      (ψ' : 𝟙_ C ⟶ lineObj ((List.iterate (M.rot⁻¹ * M.flip) (base f) m ++
        [(⇑(M.rot⁻¹ * M.flip))^[m] (base f)]).map (dartLeg o X)))
      (_ : HEq ψ ψ')
      (h : _ = (List.iterate (M.rot⁻¹ * M.flip) (base f) n).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))),
      _root_.StringNet.dressWord (A := leg M o X)
          (P := fun d => ((cornerColour A (startsAt (M := M) p d))ᘁ : C))
          (S := fun d => cornerColour A (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)))
          (⇑(M.rot⁻¹ * M.flip))
          (fun d => η_ (cornerColour A (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) _) n (base f)
          (_root_.StringNet.pivotalCoevaluation (cornerColour A (startsAt (M := M) p (base f))))
          (eqToHom (congrArg (fun d => ((cornerColour A (startsAt (M := M) p d))ᘁ : C) ⊗
              cornerColour A (startsAt (M := M) p (base f))) hb) ≫
            ε_ (cornerColour A (startsAt (M := M) p (base f))) _) ψ =
        (cornerCups A (dartLeg o X) (fun d => startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)) _ _ ψ' ≫
          castLine h) ≫
          blockMap (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))
            (fun d => castLine (sideWord_crossLine o p A X d) ≫
              (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
                (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv)
            (List.iterate (M.rot⁻¹ * M.flip) (base f) n) := by
    intro n m hn hb ψ ψ' hψ h
    subst hn
    have main := dressWord_eq_cornerCups A (⇑(M.rot⁻¹ * M.flip)) (dartLeg o X)
      (startsAt (M := M) p) m (base f) hb ψ ψ' hψ
    refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (blockMap_congr_words (o := lineLetter)
      (sideWord_crossLine o p A X)
      (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
        (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) _
      (by rw [funext (sideWord_crossLine o p A X)]))).symm
    have hm : blockMap (fun d => crossBlock A (startsAt (M := M) p d) (dartLeg o X d)
          (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)))
          (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
            (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv)
          (List.iterate (M.rot⁻¹ * M.flip) (base f) (m + 1)) =
        (blockIso (A := lineLetter) (fun d => crossBlock A (startsAt (M := M) p d) (dartLeg o X d)
          (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) (fun _ => Iso.refl _)
            (List.iterate (M.rot⁻¹ * M.flip) (base f) (m + 1))).hom ≫
          listMap (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
            (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) _ := by
      rw [blockIso_hom]
      refine ((blockMap_naturality (fun d => crossBlock A (startsAt (M := M) p d) (dartLeg o X d)
          (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) _
        (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
          (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv)
        (fun y => 𝟙 (lineLetter y)) _ (fun d => ?_) _).symm.trans ?_).symm
      · exact (congrArg (· ≫ _) (Autonomous.listMap_id _)).trans rfl
      · exact (congrArg (· ≫ _) (Autonomous.listMap_id _)).trans (Category.id_comp _)
    have main' := congrArg (fun z => z ≫ (blockIso (A := lineLetter) _ (fun _ => Iso.refl _)
        (List.iterate (M.rot⁻¹ * M.flip) (base f) (m + 1))).hom ≫
      listMap (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
        (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) _) main
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Autonomous.listMap_comp,
      Iso.hom_inv_id, Autonomous.listMap_id, Category.comp_id] at main'
    refine main'.trans ?_
    rw [hm]
    simp only [castLine_eq, Category.assoc, castIso_hom_trans_assoc]
  exact key _ _ (Nat.sub_add_cancel (_root_.StringNet.walk_period_pos M (base f))).symm
    Function.iterate_minimalPeriod ψ _ (comp_eqToHom_heq ψ _).symm _

/-- A strand between loops as the line across its edge. -/
noncomputable def crossColourIso (p : V) (A : C) (X : E → C) (e : E) :
    lineObj (crossLine o p A X e) ≅
      loopColour o (fun v => cornerColour A (open Classical in decide (v = p))) X e :=
  (crossIso A (startsAt (M := M) p (posDart M o e)) (X e, true)
    (startsAt (M := M) p ((M.rot⁻¹ * M.flip) (posDart M o e)))).symm

/-- The bundle of the line along a side is the identification of the dressed leg with the strand
between loops. -/
theorem crossIso_inv_comp_loopConvAux (p : V) (A : C) (X : E → C) (d : D) :
    ∀ (b : Bool) (h : o.1 d = b),
      castLine (sideWord_crossLine o p A X d) ≫
          (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
            (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv ≫
          eqToHom (by subst h; rfl) ≫
          loopConvAux o (fun v => cornerColour A (open Classical in decide (v = p))) X d b h ≫
          eqToHom (by rw [h]) =
        sideMap o (crossLine o p A X) (fun e => oppositeLine (crossLine o p A X e))
            (fun e => linePairing.cup (oppositeLine (crossLine o p A X e))) d ≫
          signedHom (o.1 d) (crossColourIso o p A X (M.edge d))
  | true, h => by
    have hp := _root_.StringNet.posDart_edge_of_pos M o h
    have cong : ∀ {s₁ s₂ t₁ t₂ : Bool} {x₁ x₂ : C × Bool} (hs : s₁ = s₂) (hx : x₁ = x₂)
        (ht : t₁ = t₂) {L : List (C × Bool)} (hL : L = crossBlock A s₁ x₁ t₁) {Y : C}
        (hY : ((cornerColour A s₁)ᘁ ⊗ lineLetter x₁) ⊗ cornerColour A t₁ = Y)
        (hY' : ((cornerColour A s₂)ᘁ ⊗ lineLetter x₂) ⊗ cornerColour A t₂ = Y),
        castLine hL ≫ (crossIso A s₁ x₁ t₁).inv ≫ eqToHom hY =
          castLine (hL.trans (by rw [hs, hx, ht])) ≫ (crossIso A s₂ x₂ t₂).inv ≫
            eqToHom hY' := by
      intro s₁ s₂ t₁ t₂ x₁ x₂ hs hx ht L hL Y hY hY'
      subst hs hx ht
      rfl
    have sig : ∀ {b : Bool} (hb : b = true) {Y Z : C} (g : Y ≅ Z),
        signedHom b g = eqToHom (by rw [hb]; rfl) ≫ g.hom ≫ eqToHom (by rw [hb]; rfl) := by
      intro b hb Y Z g
      subst hb
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [sig h]
    unfold sideMap
    rw [dif_pos h]
    simp only [loopConvAux, eqToHom_trans, eqToHom_trans_assoc, crossColourIso, Iso.symm_hom]
    exact cong (congrArg _ hp).symm (by simp [dartLeg, h]) (congrArg _ (congrArg _ hp).symm) _ _ _
  | false, h => by
    have hp := _root_.StringNet.posDart_edge_of_neg M o h
    have key : ∀ {s₁ s₂ t₁ t₂ : Bool} (Z : C) {x : C × Bool} (hx : x = (Z, false)) (hs : s₁ = s₂)
        (ht : t₁ = t₂) {L : List (C × Bool)} (hL : L = crossBlock A t₁ x s₁)
        (hL' : L = oppositeLine (crossBlock A s₂ (Z, true) t₂)) {W W' : C}
        (hc : ((cornerColour A t₁)ᘁ ⊗ lineLetter x) ⊗ cornerColour A s₁ =
          ((cornerColour A t₁)ᘁ ⊗ (Zᘁ : C)) ⊗ cornerColour A s₁)
        (hW : ((((cornerColour A s₁)ᘁ ⊗ Z) ⊗ cornerColour A t₁)ᘁ : C) = W)
        (hW' : ((((cornerColour A s₂)ᘁ ⊗ Z) ⊗ cornerColour A t₂)ᘁ : C) = W'),
        ∀ hWW : W = W',
        castLine hL ≫ (crossIso A t₁ x s₁).inv ≫ eqToHom hc ≫
            (negConv (cornerColour A t₁) Z (cornerColour A s₁) ≫ eqToHom hW) ≫ eqToHom hWW =
          castLine hL' ≫ toDual (crossBlock A s₂ (Z, true) t₂) ≫
            (crossIso A s₂ (Z, true) t₂).homᘁ ≫ eqToHom hW' := by
      intro s₁ s₂ t₁ t₂ Z x hx hs ht L hL hL' W W' hc hW hW' hWW
      subst hx hs ht hL hW hWW
      rw [← negConv_eq_toDual A s₁ t₁ Z]
      erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id,
        Iso.inv_hom_id_assoc, Category.comp_id]
      rfl
    have sig : ∀ {b : Bool} (hb : b = false) {Y Z : C} (g : Y ≅ Z),
        signedHom b g = eqToHom (by rw [hb]; rfl) ≫ g.invᘁ ≫ eqToHom (by rw [hb]; rfl) := by
      intro b hb Y Z g
      subst hb
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [sig h]
    unfold sideMap
    rw [dif_neg (by rw [h]; exact Bool.false_ne_true)]
    erw [LetterPairing.bend_cup, Category.id_comp]
    simp only [loopConvAux, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      crossColourIso, Iso.symm_inv]
    refine (key (X (M.edge d)) (x := dartLeg o X d) (congrArg (Prod.mk _) h)
      (s₁ := startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))
      (s₂ := startsAt (M := M) p (posDart M o (M.edge d)))
      (t₁ := startsAt (M := M) p d)
      (t₂ := startsAt (M := M) p ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d))))
      ?_ ?_ (sideWord_crossLine o p A X d) _ _ _ _ _).trans rfl
    · rw [hp, startsAt, startsAt, _root_.StringNet.vert_flip_eq_vert_next]
    · rw [hp, startsAt, startsAt, _root_.StringNet.vert_next_flip]

omit [Finite D] [PivotalCategoryB C] in
/-- Morphisms after morphisms out of blocks. -/
theorem blockMap_comp_listMap {B B' : D → C} (s : D → List (C × Bool))
    (g : ∀ d, lineObj (s d) ⟶ B d) (b : ∀ d, B d ⟶ B' d) (l : List D) :
    blockMap s g l ≫ listMap b l = blockMap s (fun d => g d ≫ b d) l := by
  refine (blockMap_naturality s g (fun d => g d ≫ b d) (fun y => 𝟙 (lineLetter y)) b
    (fun d => ?_) l).symm.trans ?_
  · exact (congrArg (· ≫ _) (Autonomous.listMap_id _)).trans (Category.id_comp _)
  · exact (congrArg (· ≫ _) (Autonomous.listMap_id _)).trans (Category.id_comp _)

section Space

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **A loop round a vertex in normal form.** -/
theorem loops_loopAt_mk_eq_sidesClass (p : V) (A : C) (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    _root_.StringNet.loops k M o base (_root_.StringNet.loopAt p A)
        (_root_.StringNet.mk k M o base X ψ) =
      sidesClass o k base (crossLine o p A X) (fun e => oppositeLine (crossLine o p A X e))
        (fun e => linePairing.cup (oppositeLine (crossLine o p A X e)))
        fun f => cornerValue o base p A X f (ψ f) := by
  have ha : _root_.StringNet.loopAt p A =
      fun v => cornerColour A (open Classical in decide (v = p)) := by
    funext v
    by_cases h : v = p <;> simp [_root_.StringNet.loopAt, cornerColour, h]
  unfold sidesClass
  rw [ha, _root_.StringNet.mk_comp_signedHom o base (crossColourIso o p A X)]
  dsimp only [_root_.StringNet.loops, _root_.StringNet.cornerLoops]
  rw [_root_.StringNet.lift_mk]
  congr 1
  funext f
  rw [_root_.StringNet.cornerVertex, cornerDress_eq_cornerValue]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·)
    ((blockMap_comp_listMap _ _ _ _).trans (Eq.trans ?_ (blockMap_comp_listMap _ _ _ _).symm))
  congr 1
  funext d
  have h := crossIso_inv_comp_loopConvAux o p A X d (o.1 d) rfl
  simp only [eqToHom_refl, Category.comp_id] at h
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ h)
  erw [Category.id_comp]
  rfl

end Space

end BordismPresentation.StringNets
