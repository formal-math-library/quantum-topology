/-
Pure braids act on products of bands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaAction
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.CrossList
import Canon.Lemmas.Braid.Pure
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Pure braids on bands

In a braided category the words of crossings on a list of bands satisfy the relations of the
braid group, so the pure braids act on the product of the bands by automorphisms.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.bandsHom`: the homomorphism.

## Main results

* `FiniteTypeFoundations.LinkedRings.bandsHom_mk_hom`: on the braid of a word it is the word.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A word of crossings with the list to which it goes. -/
def crossTo (w : List (ℕ × Bool)) (L : List C) : Σ M : List C, prodList L ⟶ prodList M :=
  ⟨permuteBy w L, crossWord w L⟩

/-- One further band before both sides. -/
def consTo (a : C) {L : List C} (x : Σ M : List C, prodList L ⟶ prodList M) :
    Σ M : List C, prodList (a :: L) ⟶ prodList M :=
  ⟨a :: x.1, a ◁ x.2⟩

omit [BraidedCategory C] in
private theorem consTo_id (a : C) (L : List C) :
    consTo a (⟨L, 𝟙 _⟩ : Σ M : List C, prodList L ⟶ prodList M) = ⟨a :: L, 𝟙 _⟩ :=
  Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_id a _))

/-- A morphism before. -/
def afterTo {L M : List C} (f : prodList L ⟶ prodList M)
    (x : Σ N : List C, prodList M ⟶ prodList N) : Σ N : List C, prodList L ⟶ prodList N :=
  ⟨x.1, f ≫ x.2⟩

omit [BraidedCategory C] in
/-- A band before a composite. -/
theorem consTo_afterTo (a : C) {L M : List C} (f : prodList L ⟶ prodList M)
    (x : Σ N : List C, prodList M ⟶ prodList N) :
    consTo a (afterTo f x) = afterTo (L := a :: L) (M := a :: M) (a ◁ f) (consTo a x) :=
  Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_comp a _ _))

/-- A band before a word of crossings shifted by one. -/
theorem crossTo_shift (a : C) : ∀ (w : List (ℕ × Bool)) (L : List C),
    crossTo (w.map fun c : ℕ × Bool => (c.1 + 1, c.2)) (a :: L) = consTo a (crossTo w L)
  | [], L => (consTo_id a L).symm
  | c :: w, L =>
    (congrArg (afterTo (L := a :: L) (M := a :: swapAt c.1 L) (a ◁ crossList c.2 c.1 L))
      (crossTo_shift a w (swapAt c.1 L))).trans
        (consTo_afterTo a (crossList c.2 c.1 L) _).symm

/-- Two crossings of one place cancel. -/
theorem crossTo_cancel (p : Bool) : ∀ (i : ℕ) (L : List C),
    crossTo [(i, p), (i, !p)] L = ⟨L, 𝟙 _⟩
  | 0, a :: b :: r => Sigma.ext rfl (heq_of_eq (by
      show ((α_ a b (prodList r)).inv ≫ crossPair p a b ▷ prodList r ≫
          (α_ b a (prodList r)).hom) ≫ ((α_ b a (prodList r)).inv ≫
          crossPair (!p) b a ▷ prodList r ≫ (α_ a b (prodList r)).hom) ≫
            𝟙 (a ⊗ (b ⊗ prodList r)) = 𝟙 (a ⊗ (b ⊗ prodList r))
      cases p <;> simp [crossPair, ← comp_whiskerRight_assoc]))
  | 0, [] => Sigma.ext rfl (heq_of_eq (by
      show 𝟙 (prodList ([] : List C)) ≫ 𝟙 (prodList ([] : List C)) ≫
        𝟙 (prodList ([] : List C)) = 𝟙 _
      simp))
  | 0, [a] => Sigma.ext rfl (heq_of_eq (by
      show 𝟙 (prodList [a]) ≫ 𝟙 (prodList [a]) ≫ 𝟙 (prodList [a]) = 𝟙 _
      simp))
  | _ + 1, [] => Sigma.ext rfl (heq_of_eq (by
      show 𝟙 (prodList ([] : List C)) ≫ 𝟙 (prodList ([] : List C)) ≫
        𝟙 (prodList ([] : List C)) = 𝟙 _
      simp))
  | i + 1, a :: r => by
    have h := crossTo_shift a [(i, p), (i, !p)] r
    rw [List.map_cons, List.map_cons, List.map_nil, crossTo_cancel p i r, consTo_id] at h
    exact h

/-- Distant crossings commute. -/
theorem crossTo_comm : ∀ (i j : ℕ) (L : List C), i + 2 ≤ j → j + 1 < L.length →
    crossTo [(i, true), (j, true)] L = crossTo [(j, true), (i, true)] L
  | 0, j + 2, a :: b :: r, _, _ => Sigma.ext rfl (heq_of_eq (by
      show crossList true 0 (a :: b :: r) ≫ crossList true (j + 2) (b :: a :: r) ≫ 𝟙 _ =
        crossList true (j + 2) (a :: b :: r) ≫ crossList true 0 (a :: b :: swapAt j r) ≫ 𝟙 _
      simp only [crossList, crossPair, if_true, prodList]
      calc _ = 𝟙 _ ⊗≫ ((β_ a b).hom ▷ prodList r ≫ (b ⊗ a) ◁ crossList true j r) ⊗≫
            𝟙 (b ⊗ (a ⊗ prodList (swapAt j r))) := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal))
  | i + 1, j + 1, a :: r, h, hj => by
    have h' := crossTo_comm i j r (by omega) (by simpa using hj)
    exact (crossTo_shift a [(i, true), (j, true)] r).trans
      ((congrArg (consTo a) h').trans (crossTo_shift a [(j, true), (i, true)] r).symm)
  | 0, 0, _, h, _ => absurd h (by omega)
  | 0, 1, _, h, _ => absurd h (by omega)
  | _ + 1, 0, _, h, _ => absurd h (by omega)
  | 0, _ + 2, [], _, hj => absurd hj (by simp)
  | 0, _ + 2, [_], _, hj => absurd hj (by simp)
  | _ + 1, _ + 1, [], _, hj => absurd hj (by simp)

/-- Neighbouring crossings satisfy the braid relation. -/
theorem crossTo_braid : ∀ (i : ℕ) (L : List C), i + 2 < L.length →
    crossTo [(i, true), (i + 1, true), (i, true)] L =
      crossTo [(i + 1, true), (i, true), (i + 1, true)] L
  | 0, a :: b :: c :: r, _ => Sigma.ext rfl (heq_of_eq (by
      show crossList true 0 (a :: b :: c :: r) ≫ crossList true 1 (b :: a :: c :: r) ≫
          crossList true 0 (b :: c :: a :: r) ≫ 𝟙 _ =
        crossList true 1 (a :: b :: c :: r) ≫ crossList true 0 (a :: c :: b :: r) ≫
          crossList true 1 (c :: a :: b :: r) ≫ 𝟙 _
      simp only [crossList, crossPair, if_true, prodList]
      calc _ = 𝟙 _ ⊗≫ ((β_ a b).hom ▷ c ⊗≫ b ◁ (β_ a c).hom ⊗≫ (β_ b c).hom ▷ a) ▷
            prodList r ⊗≫ 𝟙 (c ⊗ (b ⊗ (a ⊗ prodList r))) := by monoidal
        _ = _ := by rw [BraidedCategory.yang_baxter' a b c]; monoidal))
  | i + 1, a :: r, h => by
    have h' := crossTo_braid i r (by simp at h; omega)
    exact (crossTo_shift a [(i, true), (i + 1, true), (i, true)] r).trans
      ((congrArg (consTo a) h').trans
        (crossTo_shift a [(i + 1, true), (i, true), (i + 1, true)] r).symm)
  | 0, [], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | 0, [_, _], h => absurd h (by simp)
  | _ + 1, [], h => absurd h (by simp)

variable {n : ℕ}

/-- What can be reached from `L` by morphisms of products of `n` bands. -/
abbrev BandState (n : ℕ) (L : List C) : Type _ :=
  {x : Σ M : List C, prodList L ⟶ prodList M // x.1.length = n}

/-- A word after a morphism. -/
def BandState.step (w : List (ℕ × Bool)) {L : List C} (x : BandState n L) : BandState n L :=
  ⟨⟨(crossTo w x.1.1).1, x.1.2 ≫ (crossTo w x.1.1).2⟩, (length_permuteBy _ _).trans x.2⟩

theorem BandState.step_append (w w' : List (ℕ × Bool)) {L : List C} (x : BandState n L) :
    (x.step w).step w' = x.step (w ++ w') := by
  obtain ⟨⟨M, f⟩, hx⟩ := x
  induction w generalizing M f with
  | nil => exact Subtype.ext (Sigma.ext rfl (heq_of_eq (by
      show (f ≫ 𝟙 _) ≫ crossWord w' M = f ≫ crossWord w' M
      rw [Category.comp_id])))
  | cons c w ih =>
    have h := ih (swapAt c.1 M) (f ≫ crossList c.2 c.1 M) ((length_swapAt _ _).trans hx)
    refine Subtype.ext ?_
    have e := congrArg Subtype.val h
    show (⟨permuteBy w' (permuteBy w (swapAt c.1 M)), (f ≫ crossList c.2 c.1 M ≫
        crossWord w (swapAt c.1 M)) ≫ crossWord w' (permuteBy w (swapAt c.1 M))⟩ :
          Σ N : List C, prodList L ⟶ prodList N) =
      ⟨permuteBy (w ++ w') (swapAt c.1 M),
        f ≫ crossList c.2 c.1 M ≫ crossWord (w ++ w') (swapAt c.1 M)⟩
    simp only [BandState.step, crossTo, Category.assoc] at e ⊢
    exact e

theorem BandState.step_congr {w w' : List (ℕ × Bool)} {L : List C} (x : BandState n L)
    (h : crossTo w x.1.1 = crossTo w' x.1.1) : x.step w = x.step w' :=
  Subtype.ext (congrArg (fun y => (⟨y.1, x.1.2 ≫ y.2⟩ :
    Σ M : List C, prodList L ⟶ prodList M)) h)

private theorem step_cancel (i : ℕ) (p : Bool) {L : List C} (x : BandState n L) :
    (x.step [(i, p)]).step [(i, !p)] = x := by
  rw [BandState.step_append]
  refine Subtype.ext ?_
  show (⟨(crossTo [(i, p), (i, !p)] x.1.1).1, _ ≫ (crossTo [(i, p), (i, !p)] x.1.1).2⟩ :
    Σ M : List C, prodList L ⟶ prodList M) = x.1
  rw [crossTo_cancel p i x.1.1]
  exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))

/-- A crossing after a morphism. -/
def crossStep (L : List C) (i : Fin (n - 1)) : Equiv.Perm (BandState n L) where
  toFun x := x.step [((i : ℕ), true)]
  invFun x := x.step [((i : ℕ), false)]
  left_inv x := step_cancel i true x
  right_inv x := step_cancel i false x

/-- The braid group acts on the morphisms from `L` to products of `n` bands. -/
def crossAction (n : ℕ) (L : List C) : BraidGroup n →* Equiv.Perm (BandState n L) :=
  BraidGroup.lift (crossStep L)
    (fun i j h => Equiv.ext fun x => by
      show (x.step [_]).step [_] = (x.step [_]).step [_]
      rw [BandState.step_append, BandState.step_append]
      exact x.step_congr (crossTo_comm i j _ h (by have := x.2; have := j.isLt; omega)).symm)
    (fun i j h => Equiv.ext fun x => by
      show ((x.step [_]).step [_]).step [_] = ((x.step [_]).step [_]).step [_]
      simp only [BandState.step_append, List.cons_append, List.nil_append]
      refine x.step_congr ?_
      have := crossTo_braid (i : ℕ) x.1.1 (by have := x.2; have := j.isLt; omega)
      rwa [h] at this)

/-- The action of the braid of a word is the word. -/
theorem crossAction_mk (v : List (Fin (n - 1) × Bool)) {L : List C} (x : BandState n L) :
    crossAction n L (BraidGroup.mk n (FreeGroup.mk v)) x = x.step (positions v) := by
  induction v generalizing x with
  | nil =>
    show crossAction n L (BraidGroup.mk n 1) x = _
    rw [map_one, map_one]
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Category.comp_id _).symm))
  | cons c v ih =>
    obtain ⟨i, p⟩ := c
    rw [positions_cons, ← BandState.step_append, ← ih x,
      show FreeGroup.mk ((i, p) :: v) = FreeGroup.mk [(i, p)] * FreeGroup.mk v from rfl,
      map_mul, map_mul, Equiv.Perm.mul_apply]
    cases p <;> simp [crossAction, BraidGroup.lift_mk, crossStep]

/-- A word of crossings permutes as its braid does. -/
theorem permuteBy_positions_ofFn {α : Type*} (u : List (Fin (n - 1) × Bool)) (f : Fin n → α) :
    permuteBy (positions u) (List.ofFn f) =
      List.ofFn (f ∘ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk u))).symm) := by
  induction u with
  | nil =>
    show List.ofFn f = _
    rw [show FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 from rfl, map_one, map_one]
    rfl
  | cons c u ih =>
    obtain ⟨i, p⟩ := c
    rw [positions_cons, permuteBy_append, ih,
      show FreeGroup.mk ((i, p) :: u) = FreeGroup.mk [(i, p)] * FreeGroup.mk u from rfl,
      map_mul, map_mul]
    show swapAt (i : ℕ) (List.ofFn _) = _
    rw [swapAt_ofFn]
    refine congrArg List.ofFn (funext fun j => congrArg f ?_)
    have hσ : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk [(i, p)])) =
        BraidGroup.adjSwap n i := by
      cases p
      · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv,
          BraidGroup.mk_of, BraidGroup.toPerm_σ_inv]
      · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, BraidGroup.mk_of,
          BraidGroup.toPerm_σ]
    simp [hσ, BraidGroup.adjSwap, ← Equiv.Perm.inv_def]
    rfl

/-- A word of a pure braid returns every list of `n` entries. -/
theorem permuteBy_positions_of_mem {v : List (Fin (n - 1) × Bool)}
    (hv : BraidGroup.mk n (FreeGroup.mk v) ∈ PureBraidGroup n) {α : Type*} {L : List α}
    (hL : L.length = n) : permuteBy (positions v) L = L := by
  subst hL
  have h := permuteBy_positions_ofFn v fun i : Fin L.length => L[(i : ℕ)]
  rw [PureBraidGroup.mem_iff.1 hv] at h
  simpa [← Equiv.Perm.inv_def, Function.comp_def] using h

/-- The endomorphism of the product of the bands which a pure braid gives, with the list as the
target. -/
private theorem exists_crossEnd (L : List C) (hL : L.length = n) (x : ↥(PureBraidGroup n)) :
    ∃ f : prodList L ⟶ prodList L, ∀ (M : List C) (g : prodList M ⟶ prodList L),
      crossAction n M x.1 ⟨⟨L, g⟩, hL⟩ = ⟨⟨L, g ≫ f⟩, hL⟩ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨v, rfl⟩ : ∃ v, BraidGroup.mk n (FreeGroup.mk v) = x := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  have e := permuteBy_positions_of_mem hx hL
  refine ⟨crossWord (positions v) L ≫ eqToHom (congrArg prodList e), fun M g => ?_⟩
  rw [crossAction_mk]
  refine Subtype.ext ?_
  show (⟨permuteBy (positions v) L, g ≫ crossWord (positions v) L⟩ :
    Σ N : List C, prodList M ⟶ prodList N) = _
  generalize crossWord (positions v) L = c
  revert c
  generalize permuteBy (positions v) L = N at e ⊢
  subst e
  intro c
  simp

private def crossEnd (L : List C) (hL : L.length = n) (x : ↥(PureBraidGroup n)) :
    End (prodList L) :=
  (exists_crossEnd L hL x).choose

private theorem eq_crossEnd (L : List C) (hL : L.length = n) (x : ↥(PureBraidGroup n))
    (f : prodList L ⟶ prodList L)
    (h : crossAction n L x.1 ⟨⟨L, 𝟙 _⟩, hL⟩ = ⟨⟨L, f⟩, hL⟩) : crossEnd L hL x = f := by
  have h' := ((exists_crossEnd L hL x).choose_spec L (𝟙 _)).symm.trans h
  simp only [Subtype.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h'
  exact (Category.id_comp _).symm.trans h'

/-- **Pure braids act on the product of the bands.** -/
def bandsHom (L : List C) (hL : L.length = n) : ↥(PureBraidGroup n) →* (End (prodList L))ˣ :=
  MonoidHom.toHomUnits
    { toFun := crossEnd L hL
      map_one' := eq_crossEnd L hL 1 (𝟙 _) (by rw [OneMemClass.coe_one, map_one]; rfl)
      map_mul' := fun x y => eq_crossEnd L hL (x * y) _ (by
        rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply,
          (exists_crossEnd L hL y).choose_spec, (exists_crossEnd L hL x).choose_spec]
        show (⟨⟨L, (𝟙 _ ≫ crossEnd L hL y) ≫ crossEnd L hL x⟩, hL⟩ : BandState n L) = _
        rw [Category.id_comp]
        rfl) }

/-- On the braid of a word the action is the word. -/
theorem bandsHom_mk (L : List C) (hL : L.length = n) (v : List (Fin (n - 1) × Bool))
    (hv : BraidGroup.mk n (FreeGroup.mk v) ∈ PureBraidGroup n) :
    ((bandsHom L hL ⟨_, hv⟩ : (End (prodList L))ˣ) : End (prodList L)) =
      wordMap (positions v) L := by
  refine eq_crossEnd L hL _ _ ?_
  have e := permuteBy_positions_of_mem hv hL
  rw [crossAction_mk, wordMap, dif_pos e]
  refine Subtype.ext ?_
  show (⟨permuteBy (positions v) L, 𝟙 _ ≫ crossWord (positions v) L⟩ :
    Σ N : List C, prodList L ⟶ prodList N) =
      ⟨L, crossWord (positions v) L ≫ eqToHom (congrArg prodList e)⟩
  generalize crossWord (positions v) L = c
  revert c
  generalize permuteBy (positions v) L = N at e ⊢
  subst e
  intro c
  simp

end FiniteTypeFoundations.LinkedRings

end
