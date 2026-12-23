import Canon.Lemmas.BordismPresentation.StringNet.Forest.Insert
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Stops
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineCalculus

/-!
# Gluing keyed pictures along a cut

The legs of a picture carry stops on numbered intervals and are keyed by them.  Composing the
values of two such pictures along the legs at common stops, at most one of the two with a node,
gives a picture keyed by the stops of the legs that remain, provided no interval is closed up.

## Main definitions and results

* `BordismPresentation.StringNets.keyed`: the keyed word of legs at stops.
* `BordismPresentation.StringNets.isForest_contractMany`: legs at common stops are joined.
* `BordismPresentation.StringNets.isForest_glueLines`: the composition along a cut.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine glueLines)

universe v u

variable {C : Type u}

/-- A signed colour at a stop. -/
abbrev Marked (C : Type u) : Type u :=
  (C × Bool) × Stop

/-- The keyed word of signed colours at stops. -/
noncomputable abbrev keyed (T : Set Stop) (l : List (Marked C)) : List ((C × Bool) × PartKey) :=
  l.map fun x => (x.1, stopKey T x.2 x.1.2)

/-- The same legs seen from the other side. -/
abbrev revMarked (X : List (Marked C)) : List (Marked C) :=
  (X.map fun x => (opposite x.1, x.2)).reverse

/-- The stops of a word. -/
abbrev stopSet (l : List (Marked C)) : Set Stop :=
  {p | p ∈ l.map Prod.snd}

/-- The stops of a word are finitely many. -/
theorem stopSet_finite (l : List (Marked C)) : (stopSet l).Finite :=
  List.finite_toSet _

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {nl : List ((C × Bool) × PartKey)}
  {f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)}

/-- **Legs at common stops are joined.** -/
theorem isForest_contractMany (hnl : ∀ x ∈ nl, ∃ p, x.2 = Sum.inr p) :
    ∀ (X U W : List (Marked C)) {T : Set Stop} {L L' : List (C × Bool)}
      {c : listObj lineLetter [] ⟶ listObj lineLetter L},
      T.Finite → (X.map Prod.snd).Nodup → stopSet X ⊆ T →
      (∀ y ∈ U ++ W, y.2 ∈ T ∧ y.2 ∉ stopSet X) →
      (∀ x ∈ X, ∃ q ∈ T, q.1 = x.2.1 ∧ q ∉ stopSet X) →
      linePairing.IsForest nl f (keyed T (U ++ (X ++ (revMarked X ++ W)))) L c →
      ∀ (h : L = U.map Prod.fst ++
          ((X.map Prod.fst ++ revFlip opposite (X.map Prod.fst)) ++ W.map Prod.fst))
        (h' : L' = U.map Prod.fst ++ ([] ++ W.map Prod.fst)),
        linePairing.IsForest nl f (keyed (T \ stopSet X) (U ++ W)) L'
          (c ≫ inWord (U.map Prod.fst) (W.map Prod.fst) h h'
            (linePairing.cap (X.map Prod.fst))) := by
  intro X
  induction X with
  | nil =>
    intro U W T L L' c _ _ _ _ _ hF h h'
    refine hF.congr (by simp [stopSet]) (by simpa using h.trans (by simpa using h'.symm)) ?_
    exact congrArg (c ≫ ·) (inWord_id (X := []) _ _ h h').symm
  | cons x X ih =>
    intro U W T L L' c hT hnd hXT hUW hothers hF h h'
    obtain ⟨a, p⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hpX, hnd⟩ := hnd
    have hsub : stopSet X ⊆ stopSet ((a, p) :: X) := fun q hq => List.mem_cons_of_mem _ hq
    have hpT : p ∈ T := hXT List.mem_cons_self
    -- the inner legs first
    have h1 := ih (U ++ [(a, p)]) ((opposite a, p) :: W) (T := T)
      (L' := (U ++ (a, p) :: (opposite a, p) :: W).map Prod.fst) hT hnd (hsub.trans hXT)
      (by
        intro y hy
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with (hy | rfl) | rfl | hy
        · exact ⟨(hUW y (List.mem_append_left _ hy)).1,
            fun h => (hUW y (List.mem_append_left _ hy)).2 (hsub h)⟩
        · exact ⟨hpT, hpX⟩
        · exact ⟨hpT, hpX⟩
        · exact ⟨(hUW y (List.mem_append_right _ hy)).1,
            fun h => (hUW y (List.mem_append_right _ hy)).2 (hsub h)⟩)
      (fun x hx => (hothers x (List.mem_cons_of_mem _ hx)).imp fun q hq =>
        ⟨hq.1, hq.2.1, fun h => hq.2.2 (hsub h)⟩)
      (hF.congr (by simp) rfl rfl) (by simp [h, revFlip]) (by simp)
    -- then the outer pair
    have hT' : (T \ stopSet X).Finite := hT.subset Set.sdiff_subset
    obtain ⟨q, hqT, hq1, hqn⟩ := hothers (a, p) List.mem_cons_self
    have hqp : q ≠ p := fun e => hqn (e ▸ List.mem_cons_self)
    have hj : LetterPairing.Joins (joinKey (T \ stopSet X) p)
        {k | k ∈ (keyed (T \ stopSet X) U ++ (a, stopKey (T \ stopSet X) p a.2) ::
          (opposite a, stopKey (T \ stopSet X) p (!a.2)) ::
            keyed (T \ stopSet X) W).map Prod.snd}
        (stopKey (T \ stopSet X) p a.2) (stopKey (T \ stopSet X) p (!a.2)) :=
      joins_joinKey hT' (q := q) ⟨hqT, fun h => hqn (hsub h)⟩ hq1 hqp _ _
    have h2 := (h1.congr (l' := keyed (T \ stopSet X) U ++ (a, stopKey (T \ stopSet X) p a.2) ::
        (opposite a, stopKey (T \ stopSet X) p (!a.2)) :: keyed (T \ stopSet X) W)
      (by simp) rfl rfl).contractAt linePairing_isCyclic (b := a) (L' := L')
        (σ := joinKey (T \ stopSet X) p)
        (fun z hz => by obtain ⟨r, hr⟩ := hnl z hz; rw [hr, joinKey_inr]) hj
        (by simp [Function.comp_def]) (by simpa [Function.comp_def] using h')
    refine h2.congr ?_ rfl ?_
    · rw [List.map_append, keyed, keyed, keyed, List.map_map, List.map_map, List.map_append]
      have hset : (T \ stopSet X) \ {p} = T \ stopSet ((a, p) :: X) := by
        ext r
        simp [stopSet]
        tauto
      congr 1 <;> refine List.map_congr_left fun y hy => ?_
      all_goals
        have hy' := hUW y (by simp [hy])
        have h3 : y.2 ≠ p := fun e => hy'.2 (e ▸ List.mem_cons_self)
        simp only [Function.comp]
        rw [← stopKey_diff_singleton hT' ⟨hpT, hpX⟩ ⟨hy'.1, fun h => hy'.2 (hsub h)⟩ h3, hset]
    · have hcap : linePairing.cap (((a, p) :: X).map Prod.fst) =
          inWord (L' := [a, opposite a]) [a] [opposite a] (by simp [revFlip]) (by simp)
            (linePairing.cap (X.map Prod.fst)) ≫ linePairing.counit a := rfl
      rw [hcap, inWord_of_comp, inWord_nest]
      simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc, List.map_map,
        Function.comp_def]
      congr 1
      refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
        (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp

/-- **The composition of two keyed pictures along a cut.** -/
theorem isForest_glueLines {U X W : List (Marked C)} {T : Set Stop}
    (hnl : ∀ x ∈ nl, ∃ p, x.2 = Sum.inr p)
    (hT : T = stopSet (U ++ X ++ (revMarked X ++ W)))
    (hU : ((U ++ X).map Prod.snd).Nodup) (hW : ((revMarked X ++ W).map Prod.snd).Nodup)
    (hothers : ∀ x ∈ X, ∃ y ∈ U ++ W, y.2.1 = x.2.1)
    (hkeys : ∀ k ∈ (keyed T (U ++ X)).map Prod.snd,
      k ∉ (keyed T (revMarked X ++ W)).map Prod.snd)
    {a : listObj lineLetter [] ⟶ listObj lineLetter (U.map Prod.fst ++ X.map Prod.fst)}
    {b : listObj lineLetter [] ⟶
      listObj lineLetter (oppositeLine (X.map Prod.fst) ++ W.map Prod.fst)}
    (hab : (linePairing.IsForest nl f (keyed T (U ++ X)) _ a ∧
        linePairing.IsForest ([] : List ((C × Bool) × PartKey)) (𝟙 _)
          (keyed T (revMarked X ++ W)) _ b) ∨
      (linePairing.IsForest ([] : List ((C × Bool) × PartKey)) (𝟙 _) (keyed T (U ++ X)) _ a ∧
        linePairing.IsForest nl f (keyed T (revMarked X ++ W)) _ b)) :
    linePairing.IsForest nl f (keyed (stopSet (U ++ W)) (U ++ W))
      (U.map Prod.fst ++ W.map Prod.fst)
      (glueLines (U.map Prod.fst) (X.map Prod.fst) (W.map Prod.fst) a b) := by
  have hUX : ∀ y ∈ U, y.2 ∉ stopSet X := by
    intro y hy hx
    rw [List.map_append, List.nodup_append] at hU
    exact hU.2.2 _ (List.mem_map_of_mem hy) _ hx rfl
  have hWX : ∀ y ∈ W, y.2 ∉ stopSet X := by
    intro y hy hx
    rw [List.map_append, List.nodup_append] at hW
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hx
    refine hW.2.2 y.2 (List.mem_map.2 ⟨(opposite x.1, x.2), ?_, hxy⟩) _ (List.mem_map_of_mem hy) rfl
    exact List.mem_reverse.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  have hTfin : T.Finite := hT ▸ stopSet_finite _
  have hmemT : ∀ y ∈ U ++ X ++ (revMarked X ++ W), y.2 ∈ T := fun y hy =>
    hT ▸ List.mem_map_of_mem hy
  -- the two pictures side by side
  have hkk : linePairing.IsForest nl f (keyed T ((U ++ X) ++ (revMarked X ++ W)))
      ((U.map Prod.fst ++ X.map Prod.fst) ++ (oppositeLine (X.map Prod.fst) ++ W.map Prod.fst))
      (a ≫ inWord (U.map Prod.fst ++ X.map Prod.fst) [] (by simp) (by simp) b) := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine (LetterPairing.IsForest.insertAt linePairing_isCyclic _ (A := keyed T (U ++ X))
        (B := []) (L' := (U.map Prod.fst ++ X.map Prod.fst) ++
          (oppositeLine (X.map Prod.fst) ++ W.map Prod.fst)) le_rfl
        (ha.congr (by simp) rfl rfl) hb (fun k hk => by
          rw [List.append_nil]; exact fun h => hkeys k h hk)
        (by simp [Function.comp_def]) (by simp [Function.comp_def])).congr (by simp) rfl ?_
      simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
      congr 1
      refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp [Function.comp_def]
    · refine (LetterPairing.IsForest.insertAt linePairing_isCyclic _ (A := [])
        (B := keyed T (revMarked X ++ W)) (L' := (U.map Prod.fst ++ X.map Prod.fst) ++
          (oppositeLine (X.map Prod.fst) ++ W.map Prod.fst)) le_rfl hb ha
        (fun k hk => hkeys k hk)
        (by simp [Function.comp_def]) (by simp [Function.comp_def])).congr (by simp) rfl ?_
      simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
      rw [inWord_swap_values _ _ a b rfl rfl]
      congr 1
      refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp [Function.comp_def]
  have hnd : (X.map Prod.snd).Nodup := by
    rw [List.map_append, List.nodup_append] at hU
    exact hU.2.1
  have hdiff : T \ stopSet X = stopSet (U ++ W) := by
    subst hT
    ext r
    constructor
    · rintro ⟨hr, hrX⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy | hy
      · exact List.mem_map_of_mem (List.mem_append_left _ hy)
      · exact absurd (List.mem_map_of_mem hy) hrX
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
        exact absurd (show x.2 ∈ stopSet X from List.mem_map.2 ⟨x, hx, rfl⟩) hrX
      · exact List.mem_map_of_mem (List.mem_append_right _ hy)
    · intro hr
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨List.mem_map_of_mem (by simp [hy]), hUX y hy⟩
      · exact ⟨List.mem_map_of_mem (by simp [hy]), hWX y hy⟩
  have h3 := isForest_contractMany hnl X U W (L' := U.map Prod.fst ++ W.map Prod.fst) hTfin hnd
    (fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact hmemT x (by simp [hx]))
    (fun y hy => ⟨hmemT y (by simp only [List.mem_append] at hy ⊢; tauto),
      (List.mem_append.1 hy).elim (hUX y) (hWX y)⟩)
    (fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hothers x hx
      exact ⟨y.2, hmemT y (by simp only [List.mem_append] at hy ⊢; tauto), hyx,
        (List.mem_append.1 hy).elim (hUX y) (hWX y)⟩)
    (hkk.congr (by simp) rfl rfl) (by simp [revFlip]) (by simp)
  rw [hdiff] at h3
  refine h3.congr rfl rfl ?_
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
  rw [glueLines_eq _ _ _ a b (by simp [revFlip]) (by simp) (by simp), LetterPairing.bend,
    inWord_of_comp, inWord_nest, inWord_nest, Category.assoc]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp

end BordismPresentation.StringNets
