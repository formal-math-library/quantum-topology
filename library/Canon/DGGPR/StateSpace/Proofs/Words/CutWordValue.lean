import Canon.DGGPR.StateSpace.Proofs.Words.CycleWord
import Canon.DGGPR.StateSpace.Proofs.Words.Opened
import Canon.Lyubashenko.Proofs.Bichrome.CutValueAt
import Canon.Lyubashenko.Proofs.Bichrome.MappedReading

/-!
# The value of an opened word that is closed again

The word of a closed bichrome graph, opened at its red cycles and at a blue strand, factors through
the legs of the coend.  Closed again, with red labels on the cycles, it is represented by a closed
plain word, and the value of this is the trace of the morphism after the legs.

## Main results

* `DGGPR.value_cup_fill`: the value of a plain word above red minima.
* `DGGPR.exists_isOpened_fill`: **the value of an opened word that is closed again**.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {n : ℕ} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- A slice with old colours alone is the same for all labels. -/
theorem mapColours_fillBox_eq (X Y : Fin n → C) {y : Slice (C ⊕ Fin n) (CycleBox F n)}
    (h : ∀ a ∈ y.src ++ y.tgt, a.1.isLeft = true) :
    y.mapColours (Sum.elim _root_.id X) (fillBox i X) =
      y.mapColours (Sum.elim _root_.id Y) (fillBox i Y) := by
  obtain ⟨l, g, r⟩ := y
  cases g with
  | crossing a b o => exact mapColours_fill_eq X Y (y := ⟨l, .crossing a b o, r⟩) h
  | cup a => exact mapColours_fill_eq X Y (y := ⟨l, .cup a, r⟩) h
  | cap a => exact mapColours_fill_eq X Y (y := ⟨l, .cap a, r⟩) h
  | coupon box =>
    cases box with
    | blue f => exact mapColours_fill_eq X Y (y := ⟨l, .coupon f, r⟩) h
    | coend a => simpa using h (.inr a, true) (by simp [Slice.src, Generator.src])
    | endLeg a => simpa using h (.inr a, true) (by simp [Slice.tgt, Generator.tgt])

/-- The lowered part of a plain word is the same for all labels. -/
theorem map_vec_fillBox (X Y : Fin n → C) {U : List (Slice (C ⊕ Fin n) (CycleBox F n))}
    {s t : List (TangleEnd (C ⊕ Fin n))} (hU : IsPath s U t)
    (sU : IsSeparated (fun c : C ⊕ Fin n => c.isRight = true) U) :
    (nf (fun c : C ⊕ Fin n => c.isRight = true) U).vec.map
        (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)) =
      (nf (fun c : C ⊕ Fin n => c.isRight = true) U).vec.map
        (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y)) :=
  List.map_congr_left fun y hy => mapColours_fillBox_eq X Y fun a ha =>
    Sum.not_isRight.1 (blue_of_mem_vec hU sU y hy a ha)

variable [Preadditive C] [BraidedCategory C] [Canon.RibbonCategory C] {α : 𝟙_ C ⟶ F}
  {red : C → Prop} {I : ObjectProperty C} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- **The value of a plain word above red minima**, for red labels `Y`, when the word factors
through the legs of the coend for labels `X` whose legs are epimorphisms. -/
theorem value_cup_fill (hj : IsRightDualCoend F (toRightCoendLeg i)) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {V : C} (hV : I V)
    (hpartial : ∀ (h : I (V ⊗ (Vᘁ : C))) (f : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C)),
      t ⟨_, h⟩ f = t ⟨V, hV⟩ (rightPartialTrace (Vᘁ : C) f))
    (hblue : ¬ red V) {U : List (Slice (C ⊕ Fin n) (CycleBox F n))}
    (hU : IsPath (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++
      [(.inl V, true), (.inl V, false)]) U [])
    (sU : IsSeparated (fun c : C ⊕ Fin n => c.isRight = true) U)
    (hc : NoClose (fun c : C ⊕ Fin n => c.isRight = true) U)
    (hcup : ∀ x ∈ U, ∀ (P : C) (o : Bool), x.gen = .cup (.inl P, o) → ¬ red P)
    {X : Fin n → C} (he : ∀ a Z, Epi (toRightCoendLeg i (X a) ▷ Z))
    {f : BraidRep.tensorPow F (List.ofFn X).length ⊗ lineObj [((V, true) : TangleEnd C)] ⟶
      lineObj [((V, true) : TangleEnd C)]}
    (hf : ∀ h : IsPath (redPairs (List.ofFn X) ++ [(V, true), (V, false)])
        (U.map (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X))) [],
      evalPath id boxMap _ h =
        legsLine (toRightCoendLeg i) (List.ofFn X) [(V, true), (V, false)] ≫ capStrand f)
    {Y : Fin n → C} (hY : ∀ a, red (Y a))
    (sY : IsSeparated red (U.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y)))) :
    value (toRightCoendLeg i) α red t (⟨[], .cup (V, true), []⟩ ::
        (pairCups (List.ofFn Y) [(V, true), (V, false)] ++
          U.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y)))) =
      t ⟨V, hV⟩ (strandEnd (((λ_ _).inv ≫
        Lyubashenko.powPoint α (List.ofFn X).length ▷ lineObj [((V, true) : TangleEnd C)]) ≫
          f)) := by
  let P : List (TangleEnd C) := [(V, true), (V, false)]
  let Q : List (TangleEnd (C ⊕ Fin n)) := [(.inl V, true), (.inl V, false)]
  have hmap : ∀ Z : Fin n → C, (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ Q).map
      (Prod.map (Sum.elim _root_.id Z) _root_.id) = redPairs (List.ofFn Z) ++ P := fun Z => by
    rw [List.map_append, map_redPairs, List.map_ofFn]
    rfl
  set N := nf (fun c : C ⊕ Fin n => c.isRight = true) U
  have rU := reads_nf hU sU
  have hUY : IsPath (redPairs (List.ofFn Y) ++ P)
      (U.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y))) [] :=
    hmap Y ▸ hU.mapColours _ _
  have hUX : IsPath (redPairs (List.ofFn X) ++ P)
      (U.map (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X))) [] :=
    hmap X ▸ hU.mapColours _ _
  -- the normal form with the labels `Y`
  have hbY : ∀ c ∈ List.ofFn Y, red c := fun c hc => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hc
    exact hY a
  obtain ⟨e₁, -, e₃⟩ := nf_mapColours (Sum.elim _root_.id Y) (fillBox i Y) (red' := red)
    (red := fun c : C ⊕ Fin n => c.isRight = true) (W := U) fun x hx a ha => by
      obtain ⟨Z | b, o⟩ := a
      · exact iff_of_false (hcup x hx Z o ha) (by simp)
      · exact iff_of_true (hY b) rfl
  obtain ⟨-, eV, eW⟩ := nf_pairCups_append P (List.ofFn Y) hbY
    (U.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y)))
  -- the two ends of each pair are joined
  have hm := mate_redPairs (cs := List.ofFn (Sum.inr : Fin n → C ⊕ Fin n))
    (List.nodup_ofFn.2 Sum.inr_injective) (L := Q ++ N.ends) (fun b hb hcs => by
      obtain ⟨k, hk⟩ := List.mem_ofFn.1 hcs
      rcases List.mem_append.1 hb with hb | hb
      · simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> simp at hk
      · exact rU.blue b hb (by simp [← hk]))
    (by simpa [Q] using valid_evs rU.word) (by simpa [Q] using fit_evs rU.word)
  -- the family above the minima, for the labels `X`
  have hfam := zv_nf_map_of_noClose (Sum.elim _root_.id X) (fillBox i X) (j := toRightCoendLeg i)
    (α := α) hU sU hc
  rw [hmap X, pullW_of_isPath hUX, hf] at hfam
  erw [single_self, Category.comp_id] at hfam
  have hcut := zv_pairCups (α := α) hj (rU.vec.mapColours (Sum.elim _root_.id X) (fillBox i X))
    (List.ofFn X) (fun c hc => by obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hc; exact he a) (S := P)
    (w := evs N.word) ?_ (by simpa using hm) hfam
  · rw [show (List.ofFn Y).length = (List.ofFn X).length by simp] at eW
    rw [← map_vec_fillBox Y X hU sU, e₁, e₃, ← eV, ← eW] at hcut
    refine (value_cup_cons hI ht (a := (V, true)) hblue hV ((isPath_pairCups _ P).append hUY)
      (isSeparated_append.2 ⟨fun y hy hk => ?_, sY⟩) hcut).trans ?_
    · obtain ⟨c, hcm, hg⟩ := mem_pairCups hy
      simp [hg, keep, hbY c hcm] at hk
    · exact trace_capStrand hI ht hV hpartial _ f _
  · have e : ((redPairs (List.ofFn X) ++ P) ++
        N.ends.map (Prod.map (Sum.elim _root_.id X) _root_.id)).map Prod.snd =
          ((redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ Q) ++ N.ends).map Prod.snd := by
      rw [← hmap X, ← List.map_append, List.map_map]
      rfl
    exact e ▸ valid_evs rU.word

section Minima

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {F G : κ}

/-- A finger has no minima. -/
theorem gen_ne_cup_of_mem_fingerWord {p : TangleEnd κ}
    (h : Coupon [p] [(G, false), (G, true), (F, true), p]) (e : TangleEnd κ)
    (L : List (TangleEnd κ)) {x : Slice κ Coupon} (hx : x ∈ fingerWord h e L) (a : TangleEnd κ) :
    x.gen ≠ .cup a := by
  have key : ∀ (o : Bool) (s t : List (TangleEnd κ)), ∀ y ∈ braidWord (Coupon := Coupon) o s t,
      y.gen ≠ .cup a := by
    intro o s t y hy hya
    rw [← map_liftNoCoupon_braidWord] at hy
    obtain ⟨⟨l, g, r⟩, hz, rfl⟩ := List.mem_map.1 hy
    cases g with
    | cup b => exact cupFree_braidWord o s t _ hz b rfl
    | coupon box => exact nomatch box
    | _ => simp [Generator.liftNoCoupon] at hya
  simp only [fingerWord, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact key _ _ _ y hy
  · simp only [emissionWord, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [Slice.whisker]
  · exact key _ _ _ y hy

/-- The words in the place of the coaction have no minima. -/
theorem gen_ne_cup_of_mem_coactionWord {base : κ → Prop}
    (h : ∀ p : TangleEnd κ, base p.1 → Coupon [p] [(G, false), (G, true), (F, true), p])
    (e a : TangleEnd κ) {M : List (TangleEnd κ)} {x : Slice κ Coupon}
    (hx : x ∈ coactionWord h e M) : x.gen ≠ .cup a := by
  suffices key : ∀ (M L : List (TangleEnd κ)), x ∈ coactionWordFrom h e L M → x.gen ≠ .cup a from
    key M [] hx
  intro M
  induction M with
  | nil => exact fun L hx => absurd hx List.not_mem_nil
  | cons p M ih =>
    intro L hx
    rw [coactionWordFrom] at hx
    split_ifs at hx with hp
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact gen_ne_cup_of_mem_fingerWord _ _ _ hy a
    · exact ih _ hx

end Minima

omit [Preadditive C] in
/-- The reading of a word has new minima for new colours only. -/
theorem isRight_or_mem_of_cup_mem_readWord [HasZeroMorphisms C] {G : C} {base : C → Prop}
    {w : List (Slice (C ⊕ Fin n) (CycleBox F n))} {M : List (TangleEnd (C ⊕ Fin n))}
    {x : Slice (C ⊕ Fin n) (CycleBox F n)} (hx : x ∈ readWord (cycleReading i G base) w M)
    {a : TangleEnd (C ⊕ Fin n)} (ha : x.gen = .cup a) :
    a.1.isRight = true ∨ ∃ y ∈ w, y.gen = .cup a := by
  obtain ⟨⟨l, g, r⟩, hy, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  cases g with
  | crossing | cap =>
    obtain rfl := List.mem_singleton.1 hz
    simp [Slice.whisker] at ha
  | cup b =>
    obtain rfl := List.mem_singleton.1 hz
    exact Or.inr ⟨_, hy, ha⟩
  | coupon box =>
    have leg : ∀ (e : TangleEnd (C ⊕ Fin n)) (N : List (TangleEnd (C ⊕ Fin n))),
        ∀ y ∈ legWord (base := cycleBase base n) (cycleFinger i G) e N, y.gen ≠ .cup a := by
      intro e N y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact gen_ne_cup_of_mem_coactionWord (x := z) _ _ a hz
      · obtain rfl := List.mem_singleton.1 hy
        simp
    cases box with
    | blue f =>
      obtain rfl := List.mem_singleton.1 hz
      simp [Slice.whisker] at ha
    | coend b => exact absurd ha (leg _ _ z hz)
    | endLeg b =>
      simp only [readGen, cycleReading, endWord, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | ⟨y, hy, rfl⟩ | rfl
      · cases ha
        exact Or.inl rfl
      · cases ha
        exact Or.inl rfl
      · exact absurd ha (leg _ _ y hy)
      · simp [Slice.whisker] at ha

omit [Preadditive C] in
open RibbonDiagramB.OtherBridge in
/-- The slices of an opened word that is closed again. -/
theorem slices_closeUp_filledWord (Y : Fin n → C) {V : C}
    (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)]) :
    (forgetWord (SlicedTangle.closeUp
      ⟨pairCups (List.ofFn Y) [(V, true)] ++ (filledWord i Y V W).slices,
        (isPath_pairCups _ _).append (filledWord i Y V W).isPath⟩)).slices =
      ⟨[], .cup (V, true), []⟩ :: (pairCups (List.ofFn Y) [(V, true), (V, false)] ++
        ((W.slices.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y))).map
          (Slice.whisker · [] [(V, false)]) ++ [⟨[], .cap (V, true), []⟩])) := by
  have hcomm : ∀ (l : List (Slice C (BracketedColour C))) (R : List (TangleEnd C)),
      (l.map (Slice.whisker · [] R)).map forgetSlice =
        (l.map forgetSlice).map (Slice.whisker · [] R) := fun l R => by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => rfl
  have e : (filledWord i Y V W).slices.map forgetSlice =
      W.slices.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y)) :=
    slices_forget_bracketWord (W.mapColours (Sum.elim _root_.id Y) (fillBox i Y))
  simp only [forgetWord, SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight,
    ofGenerator, List.map_append, hcomm, map_forgetSlice_pairCups, e, map_whisker_pairCups,
    List.append_assoc]
  rfl

/-- **The value of an opened word that is closed again**, with red labels `Y` on its cycles. -/
theorem exists_isOpened_fill (hi : IsDualCoend (𝟭 C) F i) {hI : ModifiedTrace.IsIdeal I}
    {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f)} {G : C}
    (h : HasFingers (toRightCoendLeg i) G fun X => ¬ red X ∧ I X) (hG : ¬ red G) (hF : ¬ red F)
    (hF' : ¬ red (Fᘁ : C)) {V : C} (hV : I V)
    (hpartial : ∀ (h : I (V ⊗ (Vᘁ : C))) (f : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C)),
      t ⟨_, h⟩ f = t ⟨V, hV⟩ (rightPartialTrace (Vᘁ : C) f))
    (hblue : ¬ red V)
    {W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)]}
    (hold : ∀ x ∈ W.slices, ∀ a ∈ x.src ++ x.tgt, ∀ P : C, a.1 = .inl P → ¬ red P)
    (hc : NoClose (fun c : C ⊕ Fin n => c.isRight = true)
      (readWord (cycleReading i G fun X => ¬ red X ∧ I X) W.slices [(.inl V, false)] ++
        [⟨[], .cap (.inl V, true), []⟩]))
    {X : Fin n → C} (he : ∀ a Z, Epi (toRightCoendLeg i (X a) ▷ Z))
    {f : BraidRep.tensorPow F (List.ofFn X).length ⊗ lineObj [((V, true) : TangleEnd C)] ⟶
      lineObj [((V, true) : TangleEnd C)]}
    (hf : ∀ h : IsPath (redPairs (List.ofFn X) ++ [(V, true)])
        (W.slices.map (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X))) [(V, true)],
      evalPath id boxMap _ h = legsLine (toRightCoendLeg i) (List.ofFn X) [(V, true)] ≫ f)
    {Y : Fin n → C} (hY : ∀ a, red (Y a)) :
    ∃ Z, IsOpened (legReading i G red fun X => ¬ red X ∧ I X)
        (valueExchange (isRightDualCoend_toRightCoendLeg hi) α red hI ht)
        (⟨[], .cup (V, true), []⟩ :: (pairCups (List.ofFn Y) [(V, true), (V, false)] ++
          ((W.slices.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y))).map
            (Slice.whisker · [] [(V, false)]) ++ [⟨[], .cap (V, true), []⟩]))) Z ∧
      IsAdmissible red I Z ∧ value (toRightCoendLeg i) α red t Z =
        t ⟨V, hV⟩ (strandEnd (((λ_ _).inv ≫
          Lyubashenko.powPoint α (List.ofFn X).length ▷ lineObj [((V, true) : TangleEnd C)]) ≫
            f)) := by
  let J := legReading i G red fun X => ¬ red X ∧ I X
  let R := valueExchange (isRightDualCoend_toRightCoendLeg hi) α red hI ht
  let P : List (TangleEnd C) := [(V, true), (V, false)]
  let W' : (Fin n → C) → List (Sl C) := fun Z =>
    W.slices.map (Slice.mapColours (Sum.elim _root_.id Z) (fillBox i Z))
  let U := readWord (cycleReading i G fun X => ¬ red X ∧ I X) W.slices [(.inl V, false)] ++
    [⟨[], .cap (.inl V, true), []⟩]
  have hbase : IsBased (cycleBase (fun X => ¬ red X ∧ I X) n) [(.inl V, false)] :=
    ⟨_, List.mem_singleton_self _, hblue, hV⟩
  have hb : IsBased (fun X => ¬ red X ∧ I X) [((V, false) : TangleEnd C)] :=
    ⟨_, List.mem_singleton_self _, hblue, hV⟩
  have hW : ∀ Z : Fin n → C, IsPath (redPairs (List.ofFn Z) ++ [(V, true)]) (W' Z) [(V, true)] := by
    intro Z
    have e : (cycleLine n V).map (Prod.map (Sum.elim _root_.id Z) _root_.id) =
        redPairs (List.ofFn Z) ++ [(V, true)] := by
      rw [List.map_append, map_redPairs, List.map_ofFn]
      rfl
    exact e ▸ W.isPath.mapColours (Sum.elim _root_.id Z) (fillBox i Z)
  have hWP : ∀ Z : Fin n → C, IsPath (redPairs (List.ofFn Z) ++ P)
      ((W' Z).map (Slice.whisker · [] [(V, false)])) P := fun Z => by
    simpa [P] using (hW Z).whisker [] [(V, false)]
  have hpl := isPlain_readWord_cycleReading (i := i) (G := G) W.isPath hbase
  have hUY : U.map (Slice.mapColours (Sum.elim _root_.id Y) (fillBox i Y)) =
      readWord J (W' Y) [(V, false)] ++ [⟨[], .cap (V, true), []⟩] := by
    rw [List.map_append, ← readWord_map_mapColours hY (fun _ h => h.1) hold]
    rfl
  -- the parts of the closed word and their representatives
  have r₁ : Represents J R P (redPairs (List.ofFn Y) ++ P) (pairCups (List.ofFn Y) P)
      (pairCups (List.ofFn Y) P) := represents_of_gen (isPath_pairCups _ P) fun x hx s t box h => by
    obtain ⟨c, -, hg⟩ := mem_pairCups hx
    simp [hg] at h
  have r₂ : Represents J R (redPairs (List.ofFn Y) ++ P) P
      ((W' Y).map (Slice.whisker · [] [(V, false)])) (readWord J (W' Y) [(V, false)]) := by
    simpa using represents_readWord (hW Y)
      (isReadable_map_mapColours h hG hF hF' hY hold) hb
  have r₃ : Represents J R P [] [⟨[], .cap (V, true), []⟩] [⟨[], .cap (V, true), []⟩] :=
    represents_of_gen ⟨rfl, rfl⟩ (by simp)
  have r := r₁.append (r₂.append r₃)
  have r₀ : Represents J R [] P [⟨[], .cup (V, true), []⟩] [⟨[], .cup (V, true), []⟩] :=
    represents_of_gen ⟨rfl, rfl⟩ (by simp)
  refine ⟨_, ⟨[⟨[], .cup (V, true), []⟩], _, P, _, _, rfl, ⟨rfl, rfl⟩, ?_, ⟨_, List.mem_cons_self,
    hblue, hV⟩, r₀, r, rfl⟩, ⟨isSeparated_iff.2 (r₀.plain.append r.plain).blue, (V, true), ?_, hV⟩,
    ?_⟩
  · exact (isPath_pairCups _ P).append ((hWP Y).append ⟨rfl, rfl⟩)
  · rw [nf_append, nf_singleton, low_of_keep_none (by simp [keep, hblue])]
    simp [Normal.below, block, Generator.tgt]
  · rw [List.singleton_append, ← hUY]
    refine value_cup_fill (isRightDualCoend_toRightCoendLeg hi) hI ht hV hpartial hblue ?_ ?_ hc ?_
      he ?_ hY ?_
    · exact IsPath.append (t := [(.inl V, true), (.inl V, false)]) (by simpa using hpl.path)
        ⟨rfl, rfl⟩
    · refine isSeparated_append.2 ⟨isSeparated_iff.2 hpl.blue, fun y hy hk => ?_⟩
      obtain rfl := List.mem_singleton.1 hy
      simp [keep] at hk
    · intro x hx Q o hg
      rcases List.mem_append.1 hx with hx | hx
      · obtain h' | ⟨y, hy, hg'⟩ := isRight_or_mem_of_cup_mem_readWord hx hg
        · simp at h'
        · exact hold y hy (.inl Q, o) (by simp [Slice.tgt, hg', Generator.tgt]) Q rfl
      · obtain rfl := List.mem_singleton.1 hx
        simp at hg
    · intro p
      have eL : (cycleLine n V ++ [(Sum.inl V, false)]).map
          (Prod.map (Sum.elim _root_.id X) _root_.id) = redPairs (List.ofFn X) ++ P := by
        rw [List.append_assoc, List.map_append, map_redPairs, List.map_ofFn]
        rfl
      have e := sameBetween_map_readWord hi h X W.isPath hbase
      rw [eL, map_mapColours_whisker] at e
      obtain ⟨q, q', e⟩ := e.append (v := [⟨[], .cap (V, true), []⟩])
        (SameBetween.refl (S := P) (T := []) ⟨rfl, rfl⟩)
      exact (eq_of_heq (evalPath_heq id boxMap rfl rfl List.map_append p q)).trans
        (e.trans (evalPath_whisker_cap (hW X) (hf (hW X)) q'))
    · rw [hUY]
      exact isSeparated_iff.2 (r₂.append r₃).plain.blue

end DGGPR

end
