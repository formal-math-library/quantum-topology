import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerLoops
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossArc
import Canon.Lemmas.StringNet.ExtendedLoops

/-!
# A loop round a marked point in normal form

A loop round the vertex `p` cuts off the corners of the polygons at `p`. In the first corner of a
marked polygon it passes between the marked point and the vertex of the polygon and so crosses the
edge from the marked point by the half-braiding.

## Main definitions and results

* `BordismPresentation.StringNets.discCornerValue`: the value in a face when a loop runs round `p`.
* `BordismPresentation.StringNets.extendedLoops_loopAt_mk`: the class of the graph with the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj oppositeLine castLine)
open _root_.StringNet (walk leg boundaryWord discSource crossClose thread pivotalCoevaluation)

universe w t v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (o : _root_.StringNet.Orientation M) (base : F → D)

/-- Whether the corner after the side `d` of the face `f` lies at `p` and is not the first one. -/
noncomputable def innerCorner (p : V) (f : F) (d : D) : Bool :=
  startsAt (M := M) p ((M.rot⁻¹ * M.flip) d) &&
    open Classical in decide ((M.rot⁻¹ * M.flip) d ≠ base f)

/-- Before the last side of a face the corners are not the first one. -/
theorem innerCorner_of_mem (p : V) {f : F} {m : ℕ}
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) = m + 1) {d : D}
    (hd : d ∈ List.iterate (⇑(M.rot⁻¹ * M.flip)) (base f) m) :
    innerCorner (M := M) base p f d = startsAt (M := M) p ((M.rot⁻¹ * M.flip) d) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hd
  have h : (M.rot⁻¹ * M.flip) ((⇑(M.rot⁻¹ * M.flip))^[i] (base f)) ≠ base f := fun h =>
    absurd (Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos i)
      ((Function.iterate_succ_apply' _ i (base f)).trans h)) (by omega)
  classical exact (congrArg _ (decide_eq_true h)).trans (Bool.and_true _)

/-- After the last side of a face comes the first corner. -/
theorem innerCorner_last (p : V) {f : F} {m : ℕ}
    (hm : (⇑(M.rot⁻¹ * M.flip))^[m + 1] (base f) = base f) :
    innerCorner (M := M) base p f ((⇑(M.rot⁻¹ * M.flip))^[m] (base f)) = false := by
  have h : (M.rot⁻¹ * M.flip) ((⇑(M.rot⁻¹ * M.flip))^[m] (base f)) = base f :=
    (Function.iterate_succ_apply' _ m (base f)).symm.trans hm
  classical exact (congrArg _ (decide_eq_false (not_not.2 h))).trans (Bool.and_false _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The lines along the sides of a face, with the arcs in the inner corners between those in the
first one. -/
theorem flatMap_innerCorner (p : V) (A : C) (X : E → C) (f : F) :
    optLeg (A, false) (startsAt (M := M) p (base f)) ++
        (((walk M (base f)).flatMap fun d =>
          [dartLeg o X d] ++ cupLegs A (innerCorner (M := M) base p f d)) ++
          optLeg (A, true) (startsAt (M := M) p (base f))) =
      (walk M (base f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (_root_.StringNet.walk_period_pos M (base f)).ne'
  have hb : (⇑(M.rot⁻¹ * M.flip))^[m + 1] (base f) = base f := by
    rw [← Nat.succ_eq_add_one, ← hm, Function.iterate_minimalPeriod]
  rw [funext (sideWord_crossLine o p A X), walk, hm]
  exact flatMap_crossBlock_inner A _ (dartLeg o X) (startsAt (M := M) p) hb
    (fun d => innerCorner_of_mem base p hm) (innerCorner_last base p hb)

/-- The value in a face when a loop coloured `A` runs round the vertex `p`. -/
noncomputable def discCornerValue (p : V) (A : C) (X : E → C) (f : F) :
    ∀ y : Option (Center C), (discSource y ⟶ boundaryWord M o base X f) →
      (discSource y ⟶ lineObj ((walk M (base f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))))
  | none, ψ => cornerValue o base p A X f ψ
  | some y, ψ =>
      crossArc A y (ψ ≫ eqToHom (listObj_flatMap_singleton (o := lineLetter) (dartLeg o X) _).symm ≫
          insertArcs A (dartLeg o X) (innerCorner (M := M) base p f) (walk M (base f)))
        (startsAt (M := M) p (base f)) ≫ castLine (flatMap_innerCorner o base p A X f)

omit [PivotalCategoryB C] in
/-- Legs between loops that are a value on lines, read off the lines in blocks. -/
theorem eq_comp_blockMap_crossIso (p : V) (A : C) (X : E → C) {l : List D} {H : C}
    {Z : List (C × Bool)} {v : H ⟶ lineObj Z}
    {g : H ⟶ listObj (fun d => ((cornerColour A (startsAt (M := M) p d))ᘁ ⊗
      lineLetter (dartLeg o X d)) ⊗ cornerColour A (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) l}
    {hz : Z = l.flatMap fun d => crossBlock A (startsAt (M := M) p d) (dartLeg o X d)
      (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))}
    (main : g ≫ listMap (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
        (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).hom) l ≫
      (blockIso (A := lineLetter) (fun d => crossBlock A (startsAt (M := M) p d) (dartLeg o X d)
        (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) (fun _ => Iso.refl _) l).inv =
      v ≫ castLine hz)
    (h : Z = l.flatMap
      (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))) :
    g = (v ≫ castLine h) ≫
      blockMap (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))
        (fun d => castLine (sideWord_crossLine o p A X d) ≫
          (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
            (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) l := by
  have hb := blockMap_comp_listMap (fun d => crossBlock A (startsAt (M := M) p d) (dartLeg o X d)
    (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) (fun d => 𝟙 (lineObj _))
    (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
      (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) l
  simp only [Category.id_comp] at hb
  have hi := blockIso_hom (A := lineLetter) (fun d => crossBlock A (startsAt (M := M) p d)
    (dartLeg o X d) (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) (fun _ => Iso.refl _) l
  have main' := congrArg (fun z => z ≫ (blockIso (A := lineLetter) _ (fun _ => Iso.refl _) l).hom ≫
    listMap (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
      (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) l) main
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Autonomous.listMap_comp,
    Iso.hom_inv_id, Autonomous.listMap_id, Category.comp_id] at main'
  rw [main', hi]
  erw [hb]
  rw [castLine_eq, castLine_eq, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have hw := blockMap_congr_words (o := lineLetter) (sideWord_crossLine o p A X)
    (fun d => (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
      (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) l (h.symm.trans hz)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hw).symm
  rw [castIso_hom_trans_assoc]

/-- The vertex of a face with loops is the value with cut-off corners, read in blocks. -/
theorem discCornerDress_eq_discCornerValue (p : V) (A : C) (X : E → C) (f : F) :
    ∀ (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base X f),
      _root_.StringNet.discCornerDress o base
          (fun v => cornerColour A (open Classical in decide (v = p)))
          (fun d => η_ (cornerColour A (open Classical in
            decide (M.vert ((M.rot⁻¹ * M.flip) d) = p))) _) X f y ψ =
        discCornerValue o base p A X f y ψ ≫
          blockMap (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))
            (fun d => castLine (sideWord_crossLine o p A X d) ≫
              (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
                (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv) (walk M (base f))
  | none, ψ => cornerDress_eq_cornerValue o base p A X f ψ
  | some y, ψ => by
    have key : ∀ (n m : ℕ) (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) = m + 1)
        (hn : n = m + 1) (hb : (⇑(M.rot⁻¹ * M.flip))^[n] (base f) = base f)
        (ψ : y.1 ⟶ listObj (leg M o X) (List.iterate (M.rot⁻¹ * M.flip) (base f) n))
        (h : _ = (List.iterate (M.rot⁻¹ * M.flip) (base f) n).flatMap
          (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))),
        crossClose (y.2.β ((cornerColour A (startsAt (M := M) p (base f)))ᘁ : C)).hom
            (pivotalCoevaluation (cornerColour A (startsAt (M := M) p (base f))))
            (eqToHom (congrArg (fun d => ((cornerColour A (startsAt (M := M) p d))ᘁ : C) ⊗
                cornerColour A (startsAt (M := M) p (base f))) hb) ≫
              ε_ (cornerColour A (startsAt (M := M) p (base f))) _)
            (thread (A := leg M o X)
              (P := fun d => ((cornerColour A (startsAt (M := M) p d))ᘁ : C))
              (S := fun d => cornerColour A (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)))
              (⇑(M.rot⁻¹ * M.flip))
              (fun d => η_ (cornerColour A (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))) _) n
              (base f)) ψ =
          (crossArc A y (ψ ≫ eqToHom (listObj_flatMap_singleton (o := lineLetter)
                (dartLeg o X) _).symm ≫
              insertArcs A (dartLeg o X) (innerCorner (M := M) base p f)
                (List.iterate (M.rot⁻¹ * M.flip) (base f) n))
            (startsAt (M := M) p (base f)) ≫ castLine h) ≫
            blockMap (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))
              (fun d => castLine (sideWord_crossLine o p A X d) ≫
                (crossIso A (startsAt (M := M) p d) (dartLeg o X d)
                  (startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))).inv)
              (List.iterate (M.rot⁻¹ * M.flip) (base f) n) := by
      intro n m hm hn hb ψ h
      subst hn
      have main := crossClose_eq_crossArc A (⇑(M.rot⁻¹ * M.flip)) (dartLeg o X)
        (startsAt (M := M) p) y hb (fun d => innerCorner_of_mem base p hm)
        (innerCorner_last base p hb) ψ
      exact eq_comp_blockMap_crossIso o p A X main h
    obtain ⟨m, hm⟩ :=
      Nat.exists_eq_succ_of_ne_zero (_root_.StringNet.walk_period_pos M (base f)).ne'
    exact key _ m hm hm Function.iterate_minimalPeriod ψ _

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **A loop round a vertex in normal form**, on a surface with marked points. -/
theorem extendedLoops_loopAt_mk (Y : F → Option (Center C)) (p : V) (A : C) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    _root_.StringNet.extendedLoops k M o base Y (_root_.StringNet.loopAt p A)
        (_root_.StringNet.extendedMk k M o base Y X ψ) =
      _root_.StringNet.extendedMk k M o base Y (fun e => lineObj (crossLine o p A X e)) fun f =>
        discCornerValue o base p A X f (Y f) (ψ f) ≫
          blockMap (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))
            (sideMap o (crossLine o p A X) (fun e => oppositeLine (crossLine o p A X e))
              fun e => linePairing.cup (oppositeLine (crossLine o p A X e))) (walk M (base f)) := by
  have ha : _root_.StringNet.loopAt p A =
      fun v => cornerColour A (open Classical in decide (v = p)) := by
    funext v
    by_cases h : v = p <;> simp [_root_.StringNet.loopAt, cornerColour, h]
  rw [ha, _root_.StringNet.extendedMk_comp_signedHom k o base Y (crossColourIso o p A X)
    (fun f => discCornerValue o base p A X f (Y f) (ψ f) ≫ _), _root_.StringNet.extendedLoops_mk]
  congr 1
  funext f
  rw [_root_.StringNet.extendedCornerVertex, discCornerDress_eq_discCornerValue]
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

end BordismPresentation.StringNets
