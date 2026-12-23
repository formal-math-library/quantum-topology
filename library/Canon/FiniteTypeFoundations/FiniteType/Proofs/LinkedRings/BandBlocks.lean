/-
Bands that are products of blocks of bands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepBands

/-!
# Blocks of bands

When the bands are products of blocks, a crossing of two bands is a word of crossings of their
members.  So a deep endomorphism of the bands is a deep endomorphism of the members: cabling
keeps the depth.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.flattenIso`: the product of the blocks.
* `FiniteTypeFoundations.LinkedRings.liftWord`: the word on the members.

## Main results

* `FiniteTypeFoundations.LinkedRings.IsDeepMap.flatten`: cabling keeps the depth.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

/-- One strand carried past `n` others, by crossings of the sign `p`. -/
def moveWord (p : Bool) (n : ℕ) : List (ℕ × Bool) :=
  (List.range n).map fun t => (t, p)

/-- A block of `m` strands carried past one of `n`. -/
def blockWord (p : Bool) : ℕ → ℕ → List (ℕ × Bool)
  | 0, _ => []
  | m + 1, n => shiftBy 1 (blockWord p m n) ++ moveWord p n

/-- The crossing at a position of blocks of the sizes `ks`, on the members. -/
def crossLift (p : Bool) : ℕ → List ℕ → List (ℕ × Bool)
  | 0, m :: n :: _ => blockWord p m n
  | i + 1, m :: ks => shiftBy m (crossLift p i ks)
  | _, _ => []

/-- A word of crossings of blocks of the sizes `ks`, on the members. -/
def liftWord : List (ℕ × Bool) → List ℕ → List (ℕ × Bool)
  | [], _ => []
  | c :: w, ks => crossLift c.2 c.1 ks ++ liftWord w (swapAt c.1 ks)

theorem moveWord_succ (p : Bool) (n : ℕ) :
    moveWord p (n + 1) = (0, p) :: shiftBy 1 (moveWord p n) := by
  simp [moveWord, shiftBy, List.range_succ_eq_map]

theorem shiftBy_succ (k : ℕ) (w : List (ℕ × Bool)) :
    shiftBy (k + 1) w = (shiftBy k w).map fun c : ℕ × Bool => (c.1 + 1, c.2) := by
  simp [shiftBy, Function.comp_def, add_assoc]

theorem shiftBy_zero (w : List (ℕ × Bool)) : shiftBy 0 w = w := by
  simp [shiftBy]

section Lists

variable {β : Type*}

private theorem permuteBy_moveWord (p : Bool) : ∀ (a : β) (B R : List β),
    permuteBy (moveWord p B.length) (a :: (B ++ R)) = B ++ a :: R
  | _, [], _ => rfl
  | a, b :: B, R => by
    rw [List.length_cons, moveWord_succ]
    show permuteBy (shiftBy [b].length _) ([b] ++ (a :: (B ++ R))) = _
    rw [permuteBy_shiftBy, permuteBy_moveWord p a B R]
    rfl

/-- A block carried past one, on any list. -/
theorem permuteBy_blockWord (p : Bool) : ∀ (A B R : List β),
    permuteBy (blockWord p A.length B.length) (A ++ (B ++ R)) = B ++ (A ++ R)
  | [], _, _ => rfl
  | a :: A, B, R => by
    rw [List.length_cons, blockWord, permuteBy_append]
    show permuteBy _ (permuteBy (shiftBy [a].length _) ([a] ++ (A ++ (B ++ R)))) = _
    rw [permuteBy_shiftBy, permuteBy_blockWord p A B R]
    exact permuteBy_moveWord p a B (A ++ R)

private theorem permuteBy_crossLift (p : Bool) : ∀ (i : ℕ) (Bs : List (List β)),
    permuteBy (crossLift p i (Bs.map List.length)) Bs.flatten = (swapAt i Bs).flatten
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, A :: B :: Bs => permuteBy_blockWord p A B Bs.flatten
  | _ + 1, [] => rfl
  | i + 1, A :: Bs => (permuteBy_shiftBy _ A _).trans
      (congrArg (A ++ ·) (permuteBy_crossLift p i Bs))

theorem permuteBy_liftWord : ∀ (w : List (ℕ × Bool)) (Bs : List (List β)),
    permuteBy (liftWord w (Bs.map List.length)) Bs.flatten = (permuteBy w Bs).flatten
  | [], _ => rfl
  | c :: w, Bs => by
    rw [liftWord, permuteBy_append, permuteBy_crossLift, ← map_swapAt, permuteBy_liftWord w]
    rfl

theorem exists_blocks : ∀ (ks : List ℕ) (L : List β), L.length = ks.sum →
    ∃ Bs : List (List β), Bs.map List.length = ks ∧ Bs.flatten = L
  | [], L, h => ⟨[], rfl, (List.eq_nil_of_length_eq_zero h).symm⟩
  | k :: ks, L, h => by
    obtain ⟨Bs, h1, h2⟩ := exists_blocks ks (L.drop k) (by
      rw [List.length_drop, h, List.sum_cons]; omega)
    refine ⟨L.take k :: Bs, ?_, by rw [List.flatten_cons, h2, List.take_append_drop]⟩
    rw [List.map_cons, h1, List.length_take, h, List.sum_cons, Nat.min_eq_left (by omega)]

end Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of the blocks is the product of their members. -/
def flattenIso : ∀ Bs : List (List C), prodList (Bs.map prodList) ≅ prodList Bs.flatten
  | [] => Iso.refl _
  | A :: Bs => whiskerLeftIso (prodList A) (flattenIso Bs) ≪≫ appendIso A Bs.flatten

/-- A block before. -/
def preTo (A : List C) {L : List C} (x : Σ M : List C, prodList L ⟶ prodList M) :
    Σ M : List C, prodList (A ++ L) ⟶ prodList M :=
  ⟨A ++ x.1, (appendIso A L).inv ≫ prodList A ◁ x.2 ≫ (appendIso A x.1).hom⟩

variable [BraidedCategory C]

/-- A word on the bands after a block. -/
theorem crossTo_shiftBy : ∀ (A : List C) (w : List (ℕ × Bool)) (L : List C),
    crossTo (shiftBy A.length w) (A ++ L) = preTo A (crossTo w L)
  | [], w, L => by
    rw [List.length_nil, shiftBy_zero]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show crossWord w L = (λ_ (prodList L)).inv ≫ 𝟙_ C ◁ crossWord w L ≫ (λ_ _).hom
    simp
  | a :: A, w, L => by
    rw [List.length_cons, shiftBy_succ]
    refine (crossTo_shift a _ _).trans ?_
    show consTo a (crossTo (shiftBy A.length w) (A ++ L)) = _
    rw [crossTo_shiftBy A w L]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show a ◁ ((appendIso A L).inv ≫ prodList A ◁ crossWord w L ≫ (appendIso A _).hom) =
      (a ◁ (appendIso A L).inv ≫ (α_ a (prodList A) (prodList L)).inv) ≫
        (a ⊗ prodList A) ◁ crossWord w L ≫
        ((α_ a (prodList A) _).hom ≫ a ◁ (appendIso A _).hom)
    monoidal

private theorem crossTo_moveWord (p : Bool) : ∀ (a : C) (B R : List C),
    crossTo (moveWord p B.length) (a :: (B ++ R)) = ⟨B ++ a :: R,
      a ◁ (appendIso B R).inv ≫ (α_ a (prodList B) (prodList R)).inv ≫
        crossPair p a (prodList B) ▷ prodList R ≫ (α_ (prodList B) a (prodList R)).hom ≫
          (appendIso B (a :: R)).hom⟩
  | a, [], R => Sigma.ext rfl (heq_of_eq (by
      show 𝟙 (a ⊗ prodList R) = a ◁ (λ_ (prodList R)).inv ≫ (α_ a (𝟙_ C) (prodList R)).inv ≫
        crossPair p a (𝟙_ C) ▷ prodList R ≫ (α_ (𝟙_ C) a (prodList R)).hom ≫
          (λ_ (a ⊗ prodList R)).hom
      cases p <;> simp [crossPair, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]))
  | a, b :: B, R => by
    rw [List.length_cons, moveWord_succ]
    show afterTo (crossList p 0 (a :: b :: (B ++ R)))
      (crossTo (shiftBy [b].length (moveWord p B.length)) ([b] ++ (a :: (B ++ R)))) = _
    rw [crossTo_shiftBy [b] _ (a :: (B ++ R)), crossTo_moveWord p a B R]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show ((α_ a b (prodList (B ++ R))).inv ≫ crossPair p a b ▷ prodList (B ++ R) ≫
        (α_ b a (prodList (B ++ R))).hom) ≫
        ((b ◁ (λ_ (a ⊗ prodList (B ++ R))).inv ≫
            (α_ b (𝟙_ C) (a ⊗ prodList (B ++ R))).inv) ≫
          (b ⊗ 𝟙_ C) ◁ (a ◁ (appendIso B R).inv ≫ (α_ a (prodList B) (prodList R)).inv ≫
            crossPair p a (prodList B) ▷ prodList R ≫ (α_ (prodList B) a (prodList R)).hom ≫
              (appendIso B (a :: R)).hom) ≫
          ((α_ b (𝟙_ C) _).hom ≫ b ◁ (λ_ _).hom)) =
      a ◁ (b ◁ (appendIso B R).inv ≫ (α_ b (prodList B) (prodList R)).inv) ≫
        (α_ a (b ⊗ prodList B) (prodList R)).inv ≫
        crossPair p a (b ⊗ prodList B) ▷ prodList R ≫
        (α_ (b ⊗ prodList B) a (prodList R)).hom ≫
          ((α_ b (prodList B) (a ⊗ prodList R)).hom ≫ b ◁ (appendIso B (a :: R)).hom)
    have hx : crossPair p a (b ⊗ prodList B) = (α_ a b (prodList B)).inv ≫
        crossPair p a b ▷ prodList B ≫ (α_ b a (prodList B)).hom ≫
          b ◁ crossPair p a (prodList B) ≫ (α_ b (prodList B) a).inv := by
      cases p <;> simp [crossPair, BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_inv]
    rw [hx]
    calc _ = 𝟙 _ ⊗≫ (crossPair p a b ▷ prodList (B ++ R) ≫ (b ⊗ a) ◁ (appendIso B R).inv) ⊗≫
          b ◁ crossPair p a (prodList B) ▷ prodList R ⊗≫
            b ◁ (𝟙 (prodList B ⊗ (a ⊗ prodList R)) ≫ (appendIso B (a :: R)).hom) := by
          monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- A block carried past one, on the bands. -/
theorem crossTo_blockWord (p : Bool) : ∀ (A B R : List C),
    crossTo (blockWord p A.length B.length) (A ++ (B ++ R)) = ⟨B ++ (A ++ R),
      (appendIso A (B ++ R)).inv ≫ prodList A ◁ (appendIso B R).inv ≫
        (α_ _ _ _).inv ≫ crossPair p (prodList A) (prodList B) ▷ prodList R ≫ (α_ _ _ _).hom ≫
          prodList B ◁ (appendIso A R).hom ≫ (appendIso B (A ++ R)).hom⟩
  | [], B, R => Sigma.ext rfl (heq_of_eq (by
      show 𝟙 (prodList (B ++ R)) = (λ_ (prodList (B ++ R))).inv ≫
        𝟙_ C ◁ (appendIso B R).inv ≫ (α_ _ _ _).inv ≫
        crossPair p (𝟙_ C) (prodList B) ▷ prodList R ≫ (α_ _ _ _).hom ≫
          prodList B ◁ (λ_ (prodList R)).hom ≫ (appendIso B R).hom
      cases p <;> simp [crossPair, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]))
  | a :: A, B, R => by
    rw [List.length_cons, blockWord, crossTo_append]
    have h₁ : crossTo (shiftBy [a].length (blockWord p A.length B.length))
        ([a] ++ (A ++ (B ++ R))) = _ :=
      (crossTo_shiftBy [a] _ (A ++ (B ++ R))).trans
        (congrArg (preTo [a]) (crossTo_blockWord p A B R))
    have k := congrArg (fun y : Σ M : List C, prodList (a :: (A ++ (B ++ R))) ⟶ prodList M =>
      afterTo y.2 (crossTo (moveWord p B.length) y.1)) h₁
    refine k.trans ?_
    show afterTo _ (crossTo (moveWord p B.length) (a :: (B ++ (A ++ R)))) = _
    rw [crossTo_moveWord p a B (A ++ R)]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show ((a ◁ (λ_ (prodList (A ++ (B ++ R)))).inv ≫
            (α_ a (𝟙_ C) (prodList (A ++ (B ++ R)))).inv) ≫
          (a ⊗ 𝟙_ C) ◁ ((appendIso A (B ++ R)).inv ≫ prodList A ◁ (appendIso B R).inv ≫
            (α_ _ _ _).inv ≫ crossPair p (prodList A) (prodList B) ▷ prodList R ≫
            (α_ _ _ _).hom ≫ prodList B ◁ (appendIso A R).hom ≫
              (appendIso B (A ++ R)).hom) ≫
          ((α_ a (𝟙_ C) (prodList (B ++ (A ++ R)))).hom ≫
            a ◁ (λ_ (prodList (B ++ (A ++ R)))).hom)) ≫
        (a ◁ (appendIso B (A ++ R)).inv ≫ (α_ a (prodList B) (prodList (A ++ R))).inv ≫
          crossPair p a (prodList B) ▷ prodList (A ++ R) ≫ (α_ (prodList B) a _).hom ≫
            (appendIso B (a :: (A ++ R))).hom) =
      (a ◁ (appendIso A (B ++ R)).inv ≫ (α_ a (prodList A) (prodList (B ++ R))).inv) ≫
        (a ⊗ prodList A) ◁ (appendIso B R).inv ≫ (α_ _ _ _).inv ≫
        crossPair p (a ⊗ prodList A) (prodList B) ▷ prodList R ≫ (α_ _ _ _).hom ≫
          prodList B ◁ ((α_ a (prodList A) (prodList R)).hom ≫ a ◁ (appendIso A R).hom) ≫
            (appendIso B (a :: (A ++ R))).hom
    have hx : crossPair p (a ⊗ prodList A) (prodList B) =
        (α_ a (prodList A) (prodList B)).hom ≫ a ◁ crossPair p (prodList A) (prodList B) ≫
          (α_ a (prodList B) (prodList A)).inv ≫ crossPair p a (prodList B) ▷ prodList A ≫
            (α_ (prodList B) a (prodList A)).hom := by
      cases p <;> simp [crossPair, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_inv]
    rw [hx]
    calc _ = 𝟙 _ ⊗≫ a ◁ ((appendIso A (B ++ R)).inv ≫ prodList A ◁ (appendIso B R).inv) ⊗≫
          a ◁ crossPair p (prodList A) (prodList B) ▷ prodList R ⊗≫
          a ◁ prodList B ◁ (appendIso A R).hom ⊗≫
          a ◁ ((appendIso B (A ++ R)).hom ≫ (appendIso B (A ++ R)).inv) ⊗≫
          crossPair p a (prodList B) ▷ prodList (A ++ R) ⊗≫
            (𝟙 (prodList B ⊗ (a ⊗ prodList (A ++ R))) ≫
              (appendIso B (a :: (A ++ R))).hom) := by monoidal
      _ = 𝟙 _ ⊗≫ a ◁ ((appendIso A (B ++ R)).inv ≫ prodList A ◁ (appendIso B R).inv) ⊗≫
          a ◁ crossPair p (prodList A) (prodList B) ▷ prodList R ⊗≫
          ((a ⊗ prodList B) ◁ (appendIso A R).hom ≫
            crossPair p a (prodList B) ▷ prodList (A ++ R)) ⊗≫
            (𝟙 (prodList B ⊗ (a ⊗ prodList (A ++ R))) ≫
              (appendIso B (a :: (A ++ R))).hom) := by
        rw [Iso.hom_inv_id]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

private theorem exists_crossLift (p : Bool) : ∀ (i : ℕ) (Bs : List (List C)),
    ∃ g : prodList (Bs.map prodList) ⟶ prodList ((swapAt i Bs).map prodList),
      crossTo [(i, p)] (Bs.map prodList) = ⟨(swapAt i Bs).map prodList, g⟩ ∧
      crossTo (crossLift p i (Bs.map List.length)) Bs.flatten =
        ⟨(swapAt i Bs).flatten, (flattenIso Bs).inv ≫ g ≫ (flattenIso _).hom⟩
  | 0, [] => ⟨𝟙 _, Sigma.ext rfl (heq_of_eq (Category.comp_id _)), Sigma.ext rfl
      (heq_of_eq (((flattenIso []).inv ≫= Category.id_comp _).trans (Iso.inv_hom_id _)).symm)⟩
  | 0, [A] => ⟨𝟙 _, Sigma.ext rfl (heq_of_eq (Category.comp_id _)), Sigma.ext rfl
      (heq_of_eq (((flattenIso [A]).inv ≫= Category.id_comp _).trans (Iso.inv_hom_id _)).symm)⟩
  | _ + 1, [] => ⟨𝟙 _, Sigma.ext rfl (heq_of_eq (Category.comp_id _)), Sigma.ext rfl
      (heq_of_eq (((flattenIso []).inv ≫= Category.id_comp _).trans (Iso.inv_hom_id _)).symm)⟩
  | 0, A :: B :: Bs =>
    ⟨crossList p 0 (prodList A :: prodList B :: Bs.map prodList),
      Sigma.ext rfl (heq_of_eq (Category.comp_id _)), by
      simp only [List.map_cons, crossLift, List.flatten_cons]
      refine (crossTo_blockWord p A B Bs.flatten).trans (Sigma.ext rfl (heq_of_eq ?_))
      show _ = ((appendIso A (B ++ Bs.flatten)).inv ≫ prodList A ◁
            ((appendIso B Bs.flatten).inv ≫ prodList B ◁ (flattenIso Bs).inv)) ≫
          ((α_ _ _ _).inv ≫ crossPair p (prodList A) (prodList B) ▷ prodList (Bs.map prodList) ≫
            (α_ _ _ _).hom) ≫
          (prodList B ◁ (prodList A ◁ (flattenIso Bs).hom ≫ (appendIso A Bs.flatten).hom) ≫
            (appendIso B (A ++ Bs.flatten)).hom)
      symm
      calc _ = 𝟙 _ ⊗≫ (appendIso A (B ++ Bs.flatten)).inv ⊗≫
            prodList A ◁ (appendIso B Bs.flatten).inv ⊗≫
            ((prodList A ⊗ prodList B) ◁ (flattenIso Bs).inv ≫
              crossPair p (prodList A) (prodList B) ▷ prodList (Bs.map prodList)) ⊗≫
            (prodList B ⊗ prodList A) ◁ (flattenIso Bs).hom ⊗≫
            prodList B ◁ (appendIso A Bs.flatten).hom ⊗≫
              (appendIso B (A ++ Bs.flatten)).hom := by monoidal
        _ = 𝟙 _ ⊗≫ (appendIso A (B ++ Bs.flatten)).inv ⊗≫
            prodList A ◁ (appendIso B Bs.flatten).inv ⊗≫
            crossPair p (prodList A) (prodList B) ▷ prodList Bs.flatten ⊗≫
            (prodList B ⊗ prodList A) ◁ ((flattenIso Bs).inv ≫ (flattenIso Bs).hom) ⊗≫
            prodList B ◁ (appendIso A Bs.flatten).hom ⊗≫
              (appendIso B (A ++ Bs.flatten)).hom := by rw [whisker_exchange]; monoidal
        _ = _ := by rw [Iso.inv_hom_id]; monoidal⟩
  | i + 1, A :: Bs => by
    obtain ⟨g, h₁, h₂⟩ := exists_crossLift p i Bs
    refine ⟨prodList A ◁ g, ?_, ?_⟩
    · exact (crossTo_shift (prodList A) [(i, p)] _).trans (congrArg (consTo _) h₁)
    · refine ((crossTo_shiftBy A _ _).trans (congrArg (preTo A) h₂)).trans
        (Sigma.ext rfl (heq_of_eq ?_))
      show (appendIso A Bs.flatten).inv ≫ prodList A ◁ ((flattenIso Bs).inv ≫ g ≫
          (flattenIso (swapAt i Bs)).hom) ≫ (appendIso A (swapAt i Bs).flatten).hom =
        ((appendIso A Bs.flatten).inv ≫ prodList A ◁ (flattenIso Bs).inv) ≫ prodList A ◁ g ≫
          (prodList A ◁ (flattenIso (swapAt i Bs)).hom ≫
            (appendIso A (swapAt i Bs).flatten).hom)
      simp

/-- A word on blocks is the lifted word on the members. -/
theorem exists_liftWord : ∀ (w : List (ℕ × Bool)) (Bs : List (List C)),
    ∃ g : prodList (Bs.map prodList) ⟶ prodList ((permuteBy w Bs).map prodList),
      crossTo w (Bs.map prodList) = ⟨(permuteBy w Bs).map prodList, g⟩ ∧
      crossTo (liftWord w (Bs.map List.length)) Bs.flatten =
        ⟨(permuteBy w Bs).flatten, (flattenIso Bs).inv ≫ g ≫ (flattenIso _).hom⟩
  | [], Bs => ⟨𝟙 _, rfl, Sigma.ext rfl
      (heq_of_eq (((flattenIso Bs).inv ≫= Category.id_comp _).trans (Iso.inv_hom_id _)).symm)⟩
  | c :: w, Bs => by
    obtain ⟨g, h₁, h₂⟩ := exists_crossLift c.2 c.1 Bs
    obtain ⟨g', h₁', h₂'⟩ := exists_liftWord w (swapAt c.1 Bs)
    refine ⟨g ≫ g', ?_, ?_⟩
    · show crossTo ([c] ++ w) (Bs.map prodList) = _
      rw [crossTo_append]
      have k := congrArg (fun y : Σ M : List C, prodList (Bs.map prodList) ⟶ prodList M =>
        afterTo y.2 (crossTo w y.1)) h₁
      refine k.trans ?_
      show afterTo g (crossTo w ((swapAt c.1 Bs).map prodList)) = _
      rw [h₁']
      rfl
    · rw [liftWord, crossTo_append, ← map_swapAt]
      have k := congrArg (fun y : Σ M : List C, prodList Bs.flatten ⟶ prodList M =>
        afterTo y.2 (crossTo (liftWord w ((swapAt c.1 Bs).map List.length)) y.1)) h₂
      refine k.trans ?_
      show afterTo _ (crossTo _ (swapAt c.1 Bs).flatten) = _
      rw [h₂']
      refine Sigma.ext rfl (heq_of_eq ?_)
      show ((flattenIso Bs).inv ≫ g ≫ (flattenIso (swapAt c.1 Bs)).hom) ≫
          ((flattenIso (swapAt c.1 Bs)).inv ≫ g' ≫ (flattenIso _).hom) =
        (flattenIso Bs).inv ≫ (g ≫ g') ≫ (flattenIso _).hom
      simp

variable {k : ℕ}

/-- **Cabling keeps the depth.** -/
theorem IsDeepMap.flatten {Bs : List (List C)}
    {f : prodList (Bs.map prodList) ⟶ prodList (Bs.map prodList)}
    (hf : IsDeepMap k (Bs.map prodList) f) :
    IsDeepMap k Bs.flatten ((flattenIso Bs).inv ≫ f ≫ (flattenIso Bs).hom) := by
  refine hf.map (flattenIso Bs).conj.toMonoidHom fun w hw => ?_
  rw [List.length_map] at hw
  refine ⟨liftWord w (Bs.map List.length), ?_, (wordMap_eq ?_).symm⟩
  · obtain ⟨Ns, h₁, h₂⟩ := exists_blocks (Bs.map List.length) (List.range Bs.flatten.length)
      (by simp [List.length_flatten])
    have hN : Ns.length = Bs.length := by simpa using congrArg List.length h₁
    have h := permuteBy_liftWord w Ns
    rwa [h₁, h₂, permuteBy_eq_self hw hN, h₂] at h
  · have hB : permuteBy w Bs = Bs := permuteBy_eq_self hw rfl
    obtain ⟨g, hg⟩ : ∃ g, crossTo w (Bs.map prodList) = ⟨Bs.map prodList, g⟩ ∧
        crossTo (liftWord w (Bs.map List.length)) Bs.flatten =
          ⟨Bs.flatten, (flattenIso Bs).inv ≫ g ≫ (flattenIso Bs).hom⟩ := by
      have h := exists_liftWord w Bs
      rwa [hB] at h
    rw [hg.2, wordMap_eq hg.1]
    rfl

end FiniteTypeFoundations.LinkedRings

end
