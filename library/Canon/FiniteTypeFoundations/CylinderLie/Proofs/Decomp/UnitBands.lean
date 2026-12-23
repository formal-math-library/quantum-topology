/-
Words of crossings on bands some of which are empty.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandBlocks
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap

/-!
# Empty bands

On a list of bands some of which are the unit, a word of crossings is the word lifted to the
others, each unit a block of no strands.  A clasp with a unit band does nothing, and a clasp of two
others is their clasp among the others.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.bandSizes`, `stripIso`.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_stripWord`: a word on such bands.
* `FiniteTypeFoundations.LinkedRings.crossTo_liftWord_claspAt`: a clasp lifted.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One strand for each band, none for an empty one. -/
def bandSizes {β : Type*} (Bs : List (Option β)) : List ℕ :=
  Bs.map fun o => o.toList.length

/-- The product of bands some of which are empty is that of the others. -/
def stripIso : ∀ Bs : List (Option C),
    prodList (Bs.map (·.getD (𝟙_ C))) ≅ prodList Bs.reduceOption
  | [] => Iso.refl _
  | none :: Bs => whiskerLeftIso (𝟙_ C) (stripIso Bs) ≪≫ λ_ (prodList Bs.reduceOption)
  | some a :: Bs => whiskerLeftIso a (stripIso Bs)

variable [BraidedCategory C]

/-- A crossing on bands some of which are empty is the crossing lifted. -/
private theorem exists_stripCross (p : Bool) : ∀ (i : ℕ) (Bs : List (Option C)),
    ∃ g : prodList (Bs.map (·.getD (𝟙_ C))) ⟶ prodList ((swapAt i Bs).map (·.getD (𝟙_ C))),
      crossTo [(i, p)] (Bs.map (·.getD (𝟙_ C))) = ⟨(swapAt i Bs).map (·.getD (𝟙_ C)), g⟩ ∧
      crossTo (crossLift p i (bandSizes Bs)) Bs.reduceOption =
        ⟨(swapAt i Bs).reduceOption, (stripIso Bs).inv ≫ g ≫ (stripIso _).hom⟩
  | 0, [] => ⟨𝟙 _, Sigma.ext rfl (heq_of_eq (Category.comp_id _)),
      Sigma.ext rfl (heq_of_eq (show 𝟙 _ = _ by simp [swapAt]; exact (Iso.inv_hom_id _).symm))⟩
  | 0, [o] => ⟨𝟙 _, Sigma.ext rfl (heq_of_eq (Category.comp_id _)),
      Sigma.ext rfl (heq_of_eq (show 𝟙 _ = _ by simp [swapAt]))⟩
  | _ + 1, [] => ⟨𝟙 _, Sigma.ext rfl (heq_of_eq (Category.comp_id _)),
      Sigma.ext rfl (heq_of_eq (show 𝟙 _ = _ by simp [swapAt]; exact (Iso.inv_hom_id _).symm))⟩
  | 0, o :: o' :: Bs => by
    refine ⟨(α_ _ _ _).inv ≫
      crossPair p (o.getD (𝟙_ C)) (o'.getD (𝟙_ C)) ▷ prodList (Bs.map (·.getD (𝟙_ C))) ≫
      (α_ _ _ _).hom, Sigma.ext rfl (heq_of_eq (Category.comp_id _)), ?_⟩
    rcases o with _ | a <;> rcases o' with _ | b
    all_goals refine Sigma.ext rfl (heq_of_eq ?_)
    · show 𝟙 (prodList Bs.reduceOption) =
        ((λ_ _).inv ≫ 𝟙_ C ◁ ((λ_ _).inv ≫ (𝟙_ C) ◁ (stripIso Bs).inv)) ≫
        ((α_ _ _ _).inv ≫ crossPair p (𝟙_ C) (𝟙_ C) ▷ _ ≫ (α_ _ _ _).hom) ≫
        (𝟙_ C ◁ ((𝟙_ C) ◁ (stripIso Bs).hom ≫ (λ_ _).hom) ≫ (λ_ _).hom)
      cases p <;> simp [crossPair, unitors_equal]
    · show 𝟙 (b ⊗ prodList Bs.reduceOption) =
        ((λ_ _).inv ≫ 𝟙_ C ◁ (b ◁ (stripIso Bs).inv)) ≫
        ((α_ _ _ _).inv ≫ crossPair p (𝟙_ C) b ▷ _ ≫ (α_ _ _ _).hom) ≫
        (b ◁ ((𝟙_ C) ◁ (stripIso Bs).hom ≫ (λ_ _).hom))
      cases p <;> simp [crossPair, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
    · show 𝟙 (a ⊗ prodList Bs.reduceOption) =
        (a ◁ ((λ_ _).inv ≫ 𝟙_ C ◁ (stripIso Bs).inv)) ≫
        ((α_ _ _ _).inv ≫ crossPair p a (𝟙_ C) ▷ _ ≫ (α_ _ _ _).hom) ≫
        (𝟙_ C ◁ (a ◁ (stripIso Bs).hom) ≫ (λ_ _).hom)
      cases p <;> simp [crossPair, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
    · show ((α_ a b _).inv ≫ crossPair p a b ▷ _ ≫ (α_ b a _).hom) ≫ 𝟙 _ =
        (a ◁ b ◁ (stripIso Bs).inv) ≫
        ((α_ _ _ _).inv ≫ crossPair p a b ▷ _ ≫ (α_ _ _ _).hom) ≫
        (b ◁ a ◁ (stripIso Bs).hom)
      calc _ = 𝟙 _ ⊗≫ crossPair p a b ▷ prodList Bs.reduceOption ⊗≫
            (b ⊗ a) ◁ ((stripIso Bs).inv ≫ (stripIso Bs).hom) ⊗≫ 𝟙 _ := by
            rw [Iso.inv_hom_id]; monoidal
        _ = 𝟙 _ ⊗≫ (crossPair p a b ▷ prodList Bs.reduceOption ≫
              (b ⊗ a) ◁ (stripIso Bs).inv) ⊗≫
            (b ⊗ a) ◁ (stripIso Bs).hom ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
  | i + 1, none :: Bs => by
    obtain ⟨g, h₁, h₂⟩ := exists_stripCross p i Bs
    refine ⟨𝟙_ C ◁ g, (crossTo_shift (𝟙_ C) [(i, p)] _).trans (congrArg (consTo _) h₁), ?_⟩
    show crossTo (shiftBy 0 (crossLift p i (bandSizes Bs))) Bs.reduceOption = _
    rw [shiftBy_zero, h₂]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show _ = ((λ_ (prodList Bs.reduceOption)).inv ≫ 𝟙_ C ◁ (stripIso Bs).inv) ≫ 𝟙_ C ◁ g ≫
      (𝟙_ C ◁ (stripIso (swapAt i Bs)).hom ≫ (λ_ _).hom)
    simp
  | i + 1, some a :: Bs => by
    obtain ⟨g, h₁, h₂⟩ := exists_stripCross p i Bs
    refine ⟨a ◁ g, (crossTo_shift a [(i, p)] _).trans (congrArg (consTo _) h₁), ?_⟩
    refine ((crossTo_shift a (crossLift p i (bandSizes Bs)) Bs.reduceOption).trans
      (congrArg (consTo a) h₂)).trans (Sigma.ext rfl (heq_of_eq ?_))
    show a ◁ ((stripIso Bs).inv ≫ g ≫ (stripIso (swapAt i Bs)).hom) =
      a ◁ (stripIso Bs).inv ≫ a ◁ g ≫ a ◁ (stripIso (swapAt i Bs)).hom
    simp

/-- **A word on bands some of which are empty** is the word lifted to the others. -/
theorem exists_stripWord : ∀ (w : List (ℕ × Bool)) (Bs : List (Option C)),
    ∃ g : prodList (Bs.map (·.getD (𝟙_ C))) ⟶ prodList ((permuteBy w Bs).map (·.getD (𝟙_ C))),
      crossTo w (Bs.map (·.getD (𝟙_ C))) = ⟨(permuteBy w Bs).map (·.getD (𝟙_ C)), g⟩ ∧
      crossTo (liftWord w (bandSizes Bs)) Bs.reduceOption =
        ⟨(permuteBy w Bs).reduceOption, (stripIso Bs).inv ≫ g ≫ (stripIso _).hom⟩
  | [], Bs => ⟨𝟙 _, rfl, Sigma.ext rfl
      (heq_of_eq (((stripIso Bs).inv ≫= Category.id_comp _).trans (Iso.inv_hom_id _)).symm)⟩
  | c :: w, Bs => by
    obtain ⟨g, h₁, h₂⟩ := exists_stripCross c.2 c.1 Bs
    obtain ⟨g', h₁', h₂'⟩ := exists_stripWord w (swapAt c.1 Bs)
    refine ⟨g ≫ g', ?_, ?_⟩
    · show crossTo ([c] ++ w) _ = _
      rw [crossTo_append]
      have k := congrArg (fun y : Σ M : List C, prodList (Bs.map (·.getD (𝟙_ C))) ⟶ prodList M =>
        afterTo y.2 (crossTo w y.1)) h₁
      refine k.trans ?_
      show afterTo g (crossTo w ((swapAt c.1 Bs).map (·.getD (𝟙_ C)))) = _
      rw [h₁']
      rfl
    · rw [liftWord, crossTo_append, show swapAt c.1 (bandSizes Bs) = bandSizes (swapAt c.1 Bs)
        from (map_swapAt _ c.1 Bs).symm]
      have k := congrArg (fun y : Σ M : List C, prodList Bs.reduceOption ⟶ prodList M =>
        afterTo y.2 (crossTo (liftWord w (bandSizes (swapAt c.1 Bs))) y.1)) h₂
      refine k.trans ?_
      show afterTo _ (crossTo _ (swapAt c.1 Bs).reduceOption) = _
      rw [h₂']
      refine Sigma.ext rfl (heq_of_eq ?_)
      show ((stripIso Bs).inv ≫ g ≫ (stripIso (swapAt c.1 Bs)).hom) ≫
          ((stripIso (swapAt c.1 Bs)).inv ≫ g' ≫ (stripIso _).hom) =
        (stripIso Bs).inv ≫ (g ≫ g') ≫ (stripIso _).hom
      simp

/-- **A word that returns bands some of which are empty** acts as the word lifted to the others. -/
theorem wordMap_strip {w : List (ℕ × Bool)} {Bs : List (Option C)} (h : permuteBy w Bs = Bs) :
    wordMap w (Bs.map (·.getD (𝟙_ C))) =
      (stripIso Bs).hom ≫ wordMap (liftWord w (bandSizes Bs)) Bs.reduceOption ≫
        (stripIso Bs).inv := by
  obtain ⟨g, h₁, h₂⟩ : ∃ g, crossTo w (Bs.map (·.getD (𝟙_ C))) =
      ⟨Bs.map (·.getD (𝟙_ C)), g⟩ ∧ crossTo (liftWord w (bandSizes Bs)) Bs.reduceOption =
        ⟨Bs.reduceOption, (stripIso Bs).inv ≫ g ≫ (stripIso Bs).hom⟩ := by
    have h' := exists_stripWord w Bs
    rwa [h] at h'
  rw [wordMap_eq h₁, wordMap_eq h₂]
  simp

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- One word after another, lifted. -/
theorem liftWord_append : ∀ (w w' : List (ℕ × Bool)) (ks : List ℕ),
    liftWord (w ++ w') ks = liftWord w ks ++ liftWord w' (permuteBy w ks)
  | [], _, _ => rfl
  | c :: w, w', ks => by
    simp only [List.cons_append, liftWord, liftWord_append w w', List.append_assoc]
    rfl

/-- A word after a block of bands, lifted. -/
theorem liftWord_shiftBy : ∀ (w : List (ℕ × Bool)) (A ks : List ℕ),
    liftWord (shiftBy A.length w) (A ++ ks) = shiftBy A.sum (liftWord w ks)
  | [], _, _ => rfl
  | c :: w, A, ks => by
    have h : ∀ (A : List ℕ), crossLift c.2 (c.1 + A.length) (A ++ ks) =
        shiftBy A.sum (crossLift c.2 c.1 ks) := by
      intro A
      induction A with
      | nil => simp [shiftBy_zero]
      | cons a A ih =>
        show crossLift c.2 (c.1 + A.length + 1) (a :: (A ++ ks)) = _
        rw [crossLift, ih]
        simp [shiftBy, Function.comp_def, add_comm a, add_assoc]
    show crossLift c.2 (c.1 + A.length) (A ++ ks) ++
      liftWord (shiftBy A.length w) (swapAt (c.1 + A.length) (A ++ ks)) = _
    rw [h, show swapAt (c.1 + A.length) (A ++ ks) = A ++ swapAt c.1 ks from
      permuteBy_shiftBy [c] A ks, liftWord_shiftBy w A]
    simp [shiftBy, liftWord, List.map_append]

/-- A crossing undone, lifted. -/
private theorem crossLift_undo (p : Bool) : ∀ (i : ℕ) (ks : List ℕ), (∀ k ∈ ks, k ≤ 1) →
    crossLift (!p) i (swapAt i ks) = undoCrossings (crossLift p i ks)
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, a :: b :: ks, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    interval_cases a <;> interval_cases b <;>
      simp [swapAt, crossLift, blockWord, moveWord, shiftBy, undoCrossings]
  | i + 1, a :: ks, h => by
    show shiftBy a (crossLift (!p) i (swapAt i ks)) = _
    rw [crossLift_undo p i ks fun k hk => h k (List.mem_cons_of_mem _ hk)]
    simp [crossLift, shiftBy, undoCrossings, List.map_reverse, Function.comp_def]

/-- A word undone, lifted. -/
theorem liftWord_undoCrossings : ∀ (w : List (ℕ × Bool)) (ks : List ℕ), (∀ k ∈ ks, k ≤ 1) →
    liftWord (undoCrossings w) (permuteBy w ks) = undoCrossings (liftWord w ks)
  | [], _, _ => rfl
  | c :: w, ks, h => by
    have h' : ∀ k ∈ swapAt c.1 ks, k ≤ 1 := fun k hk => h k ((swapAt_perm _ _).mem_iff.1 hk)
    have e : undoCrossings (c :: w) = undoCrossings w ++ [(c.1, !c.2)] := by
      simp [undoCrossings]
    have back : permuteBy (undoCrossings w) (permuteBy w (swapAt c.1 ks)) = swapAt c.1 ks :=
      permuteBy_undoCrossings w _
    rw [e, show permuteBy (c :: w) ks = permuteBy w (swapAt c.1 ks) from rfl, liftWord_append,
      liftWord_undoCrossings w _ h', back]
    simp [liftWord, crossLift_undo c.2 c.1 ks h, undoCrossings, List.map_append]

/-- One band carried past others, lifted. -/
theorem liftWord_moveWord (p : Bool) : ∀ (B R : List ℕ),
    liftWord (moveWord p B.length) (1 :: (B ++ R)) = moveWord p B.sum
  | [], _ => rfl
  | b :: B, R => by
    rw [List.length_cons, moveWord_succ]
    show crossLift p 0 (1 :: b :: (B ++ R)) ++
      liftWord (shiftBy [b].length (moveWord p B.length)) ([b] ++ (1 :: (B ++ R))) = _
    rw [liftWord_shiftBy, liftWord_moveWord p B R]
    simp only [crossLift, blockWord, shiftBy, moveWord, List.sum_cons, List.sum_nil, add_zero,
      List.map_nil, List.nil_append, List.map_map, Function.comp_def, List.range_add,
      List.map_append]
    exact congrArg _ (List.map_congr_left fun x _ => by simp [add_comm])

/-- **A clasp of two bands, lifted**: their clasp, or nothing when one of them is empty. -/
theorem crossTo_liftWord_claspAt [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A B D : List ℕ} {a b p q : ℕ} (hp : p = A.length) (hq : q = A.length + B.length + 1)
    (hab : a ≤ 1 ∧ b ≤ 1) (hk : ∀ k ∈ A ++ (a :: (B ++ [b]) ++ D), k ≤ 1) (M : List C) :
    crossTo (liftWord (claspAt p q) (A ++ (a :: (B ++ [b]) ++ D))) M =
      if a = 1 ∧ b = 1 then crossTo (claspAt A.sum (A.sum + B.sum + 1)) M else ⟨M, 𝟙 _⟩ := by
  subst hp hq
  obtain ⟨move, hmove⟩ : ∃ m, m = shiftBy A.length (moveWord true B.length) := ⟨_, rfl⟩
  have hw : claspAt A.length (A.length + B.length + 1) =
      move ++ (shiftBy A.length (shiftBy B.length [(0, false), (0, false)]) ++
        undoCrossings move) := by
    simp [claspAt, hmove, shiftBy, moveWord, Function.comp_def, add_comm]
  have hpm : permuteBy move (A ++ (a :: (B ++ [b]) ++ D)) = A ++ (B ++ (a :: b :: D)) := by
    rw [hmove, show a :: (B ++ [b]) ++ D = [a] ++ (B ++ b :: D) by simp, permuteBy_shiftBy]
    have h := LinkedRings.permuteBy_blockWord true [a] B (b :: D)
    simpa [blockWord, shiftBy_zero, shiftBy] using congrArg (A ++ ·) h
  have hpd : permuteBy (shiftBy A.length (shiftBy B.length [(0, false), (0, false)]))
      (A ++ (B ++ (a :: b :: D))) = A ++ (B ++ (a :: b :: D)) := by
    rw [permuteBy_shiftBy, permuteBy_shiftBy]; rfl
  have hU : liftWord (undoCrossings move) (A ++ (B ++ (a :: b :: D))) =
      undoCrossings (liftWord move (A ++ (a :: (B ++ [b]) ++ D))) := by
    rw [← hpm, liftWord_undoCrossings _ _ hk]
  rw [hw, liftWord_append, hpm, liftWord_append, hpd, hU, liftWord_shiftBy, liftWord_shiftBy]
  obtain ⟨ha, hb⟩ := hab
  by_cases h : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, hmove, show 1 :: (B ++ [1]) ++ D = 1 :: (B ++ 1 :: D) by simp,
      liftWord_shiftBy, liftWord_moveWord]
    simp [claspAt, liftWord, crossLift, blockWord, moveWord, shiftBy, swapAt, Function.comp_def,
      add_comm]
  · rw [if_neg h]
    have e : liftWord [(0, false), (0, false)] (a :: b :: D) = [] := by
      interval_cases a <;> interval_cases b <;>
        simp_all [liftWord, crossLift, blockWord, moveWord, shiftBy, swapAt]
    rw [e]
    exact crossTo_undo _ M

end FiniteTypeFoundations.LinkedRings

end
