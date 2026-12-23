/-
Words of crossings at positions in the ribbon category depend only on their braid.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaAction
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.SlotWords

/-!
# Crossings at positions

A list of positions and signs, put on a sign word from the bottom up, is a word of slabs.  For the
positions of a braid word its morphism in the ribbon category depends only on the braid.

## Main results

* `FiniteTypeFoundations.ofWord_crossingSlabs_congr`: equal braids give equal morphisms.
-/

open TangleB TangleB.RibbonCat Autonomous.WordCat
open Canon (BraidGroup BraidWord)
open Canon.BraidGroup (σ left right toPerm ofWord)

noncomputable section

namespace FiniteTypeFoundations

variable {n : ℕ}

theorem crossingSlab_eq {i : ℕ} (p : Bool) {l r : List Bool} {s t : Bool} (h : l.length = i) :
    crossingSlab i p (l ++ s :: t :: r) = ⟨l, .box (p, s, t), r⟩ := by
  subst h
  simp [crossingSlab, List.getD_eq_getElem?_getD, List.drop_append, List.drop_eq_nil_of_le]

/-- The target of a path of slabs is unique. -/
theorem isPath_target_eq {v N N' : List Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath v W N) (h' : IsPath v W N') : N = N' :=
  (DeltaTangle.foldl_tgt h).symm.trans (DeltaTangle.foldl_tgt h')

theorem exists_eq_append_two {i : ℕ} {M : List Bool} (h : i + 1 < M.length) :
    ∃ l s t r, M = l ++ s :: t :: r ∧ l.length = i :=
  ⟨M.take i, M[i], M[i + 1], M.drop (i + 2),
    by rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop],
    by simp; omega⟩

theorem isPath_crossingSlab {i : ℕ} (p : Bool) {M : List Bool} (h : i + 1 < M.length) :
    IsPath M [crossingSlab i p M] (swapAt i M) := by
  obtain ⟨l, s, t, r, rfl, hl⟩ := exists_eq_append_two h
  rw [crossingSlab_eq p hl, ← hl, swapAt_append]
  exact ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩

theorem isPath_crossingSlabs (w : List (ℕ × Bool)) {M : List Bool}
    (h : ∀ c ∈ w, c.1 + 1 < M.length) : IsPath M (crossingSlabs w M) (permuteBy w M) := by
  induction w generalizing M with
  | nil => rfl
  | cons c w ih =>
    have hc := isPath_crossingSlab c.2 (h c List.mem_cons_self)
    exact hc.append (ih fun c' hc' => by
      rw [length_swapAt]; exact h c' (List.mem_cons_of_mem _ hc'))

/-- The positions of a braid word lie on its strands. -/
theorem lt_of_mem_positions {v : BraidWord n} {c : ℕ × Bool} (h : c ∈ positions v) :
    c.1 + 1 < n := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
  have := a.1.isLt
  omega

theorem positions_append (u v : BraidWord n) :
    positions (List.append u v) = positions v ++ positions u := by
  simp [positions]

/-- A word of crossings at the positions of `n` strands. -/
abbrev PositionWord (n : ℕ) : Type := {w : List (ℕ × Bool) // ∀ c ∈ w, c.1 + 1 < n}

theorem PositionWord.isPath (w : PositionWord n) {M : List Bool} (hM : M.length = n) :
    IsPath M (crossingSlabs w.1 M) (permuteBy w.1 M) :=
  isPath_crossingSlabs w.1 fun c hc => hM.symm ▸ w.2 c hc

/-- Two words of crossings permute every sign word alike and give one morphism on it. -/
def SameCrossings (w w' : PositionWord n) : Prop :=
  ∀ M : List Bool, M.length = n → permuteBy w.1 M = permuteBy w'.1 M ∧
    ∀ N (h : IsPath M (crossingSlabs w.1 M) N) (h' : IsPath M (crossingSlabs w'.1 M) N),
      RibbonCat.ofWord _ h = RibbonCat.ofWord _ h'

namespace SameCrossings

variable {w w' w'' : PositionWord n}

theorem refl (w : PositionWord n) : SameCrossings w w := fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩

theorem symm (h : SameCrossings w w') : SameCrossings w' w :=
  fun M hM => ⟨(h M hM).1.symm, fun N h₁ h₂ => ((h M hM).2 N h₂ h₁).symm⟩

theorem trans (h : SameCrossings w w') (h' : SameCrossings w' w'') : SameCrossings w w'' :=
  fun M hM => by
    obtain ⟨e, f⟩ := h M hM
    obtain ⟨e', f'⟩ := h' M hM
    refine ⟨e.trans e', fun N h₁ h₂ => ?_⟩
    obtain rfl := isPath_target_eq h₁ (w.isPath hM)
    have hp : IsPath M (crossingSlabs w'.1 M) (permuteBy w.1 M) := e ▸ w'.isPath hM
    exact (f _ h₁ hp).trans (f' _ hp h₂)

end SameCrossings

/-- The words of crossings up to the morphisms that they give. -/
@[reducible] def crossingSetoid (n : ℕ) : Setoid (PositionWord n) :=
  ⟨SameCrossings, SameCrossings.refl, SameCrossings.symm, SameCrossings.trans⟩

/-- A word put on top of another. -/
def PositionWord.append (w u : PositionWord n) : PositionWord n :=
  ⟨w.1 ++ u.1, fun c hc => (List.mem_append.1 hc).elim (w.2 c) (u.2 c)⟩

theorem PositionWord.append_congr {w w' u u' : PositionWord n} (h : SameCrossings w w')
    (h' : SameCrossings u u') : SameCrossings (w.append u) (w'.append u') := fun M hM => by
  obtain ⟨e, f⟩ := h M hM
  have hL : (permuteBy w.1 M).length = n := by rw [length_permuteBy, hM]
  obtain ⟨e', f'⟩ := h' _ hL
  refine ⟨by simp [PositionWord.append, permuteBy_append, e'.trans (congrArg _ e)],
    fun N h₁ h₂ => ?_⟩
  have hw := w.isPath hM
  have hw' : IsPath M (crossingSlabs w'.1 M) (permuteBy w.1 M) := e ▸ w'.isPath hM
  have hu := u.isPath hL
  have hu' : IsPath (permuteBy w.1 M) (crossingSlabs u'.1 (permuteBy w.1 M))
      (permuteBy u.1 (permuteBy w.1 M)) := e' ▸ u'.isPath hL
  have k₁ : crossingSlabs (w.append u).1 M =
      crossingSlabs w.1 M ++ crossingSlabs u.1 (permuteBy w.1 M) := crossingSlabs_append _ _ _
  have k₂ : crossingSlabs (w'.append u').1 M =
      crossingSlabs w'.1 M ++ crossingSlabs u'.1 (permuteBy w.1 M) := by
    rw [e]; exact crossingSlabs_append _ _ _
  obtain rfl : N = permuteBy u.1 (permuteBy w.1 M) := isPath_target_eq h₁ (k₁ ▸ hw.append hu)
  refine (ofWord_congr k₁ h₁ (hw.append hu)).trans
    (Eq.trans ?_ (ofWord_congr k₂ h₂ (hw'.append hu')).symm)
  rw [ofWord_append hw hu, ofWord_append hw' hu', f _ hw hw', f' _ hu hu']

/-- A crossing as a word. -/
def PositionWord.single (i : Fin (n - 1)) (p : Bool) : PositionWord n :=
  ⟨[((i : ℕ), p)], fun c hc => by
    rw [List.mem_singleton.1 hc]
    have := i.isLt
    show (i : ℕ) + 1 < n
    omega⟩

/-- A crossing and the opposite crossing cancel. -/
theorem sameCrossings_cancel (i : Fin (n - 1)) (p : Bool) :
    SameCrossings ((PositionWord.single i p).append (.single i (!p)))
      ⟨[], fun _ h => absurd h List.not_mem_nil⟩ := fun M hM => by
  have hi := i.isLt
  obtain ⟨l, s, t, r, rfl, hl⟩ := exists_eq_append_two (i := (i : ℕ)) (M := M) (by omega)
  have e : permuteBy [((i : ℕ), p), ((i : ℕ), !p)] (l ++ s :: t :: r) = l ++ s :: t :: r := by
    simp [permuteBy, ← hl, swapAt_append]
  refine ⟨e, fun N h h' => ?_⟩
  have eN : l ++ s :: t :: r = N := h'
  subst eN
  have k : crossingSlabs [((i : ℕ), p), ((i : ℕ), !p)] (l ++ s :: t :: r) =
      [⟨l, .box (p, s, t), r⟩, ⟨l, .box (!p, t, s), r⟩] := by
    simp [crossingSlabs, ← hl, swapAt_append, crossingSlab_eq (l := l) _ rfl]
  exact (ofWord_congr k h (k ▸ h)).trans (ofWord_cross_cancel p l s t r _ rfl)

/-- Distant crossings commute. -/
theorem sameCrossings_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j) (p q : Bool) :
    SameCrossings ((PositionWord.single i p).append (.single j q))
      ((PositionWord.single j q).append (.single i p)) := fun M hM => by
  have hj := j.isLt
  obtain ⟨l', s', t', r, rfl, hl'⟩ := exists_eq_append_two (i := (j : ℕ)) (M := M) (by omega)
  obtain ⟨l, s, t, m, rfl, hl⟩ := exists_eq_append_two (i := (i : ℕ)) (M := l') (by omega)
  have hl'' : (l ++ t :: s :: m).length = (j : ℕ) := by simpa using hl'
  have e₁ : swapAt (i : ℕ) (l ++ s :: t :: m ++ s' :: t' :: r) =
      l ++ t :: s :: m ++ s' :: t' :: r := by simp [← hl, swapAt_append]
  have e₂ : swapAt (j : ℕ) (l ++ s :: t :: m ++ s' :: t' :: r) =
      l ++ s :: t :: m ++ t' :: s' :: r := by rw [← hl', swapAt_append]
  have e₃ : swapAt (j : ℕ) (l ++ t :: s :: m ++ s' :: t' :: r) =
      l ++ t :: s :: m ++ t' :: s' :: r := by rw [← hl'', swapAt_append]
  have e₄ : swapAt (i : ℕ) (l ++ s :: t :: m ++ t' :: s' :: r) =
      l ++ t :: s :: m ++ t' :: s' :: r := by simp [← hl, swapAt_append]
  refine ⟨by
      show swapAt (j : ℕ) (swapAt (i : ℕ) _) = swapAt (i : ℕ) (swapAt (j : ℕ) _)
      rw [e₁, e₂, e₃, e₄],
    fun N h₁ h₂ => ?_⟩
  have k₁ : crossingSlabs [((i : ℕ), p), ((j : ℕ), q)] (l ++ s :: t :: m ++ s' :: t' :: r) =
      [⟨l, .box (p, s, t), m ++ s' :: t' :: r⟩, ⟨l ++ t :: s :: m, .box (q, s', t'), r⟩] := by
    simp only [crossingSlabs, e₁, crossingSlab_eq _ hl'']
    rw [List.append_assoc, List.cons_append, List.cons_append, crossingSlab_eq _ hl]
  have k₂ : crossingSlabs [((j : ℕ), q), ((i : ℕ), p)] (l ++ s :: t :: m ++ s' :: t' :: r) =
      [⟨l ++ s :: t :: m, .box (q, s', t'), r⟩, ⟨l, .box (p, s, t), m ++ t' :: s' :: r⟩] := by
    simp only [crossingSlabs, e₂, crossingSlab_eq _ hl']
    rw [List.append_assoc l (s :: t :: m), List.cons_append, List.cons_append,
      crossingSlab_eq _ hl]
  refine (ofWord_congr k₁ h₁ (k₁ ▸ h₁)).trans
    (Eq.trans ?_ (ofWord_congr k₂ h₂ (k₂ ▸ h₂)).symm)
  refine congrArg proj.map ?_
  refine homMk_eq_of_steps (X := Obj.mk _) (Y := Obj.mk _) ?_ _ _
  have hb := Step.mk (S := RibbonCat.sig) [] []
    (Basic.interchange l m r (Gen.box (S := RibbonCat.sig) (p, s, t))
      (Gen.box (S := RibbonCat.sig) (q, s', t')))
  simp only [List.nil_append, List.append_nil] at hb
  exact .single hb

/-- Neighbouring crossings satisfy the braid relation. -/
theorem sameCrossings_braid (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j) :
    SameCrossings (((PositionWord.single i true).append (.single j true)).append (.single i true))
      (((PositionWord.single j true).append (.single i true)).append (.single j true)) :=
  fun M hM => by
  have hj := j.isLt
  obtain ⟨l, s, t, r', rfl, hl⟩ := exists_eq_append_two (i := (i : ℕ)) (M := M) (by omega)
  rcases r' with _ | ⟨u, r⟩
  · simp at hM
    omega
  have hl1 : ∀ a : Bool, (l ++ [a]).length = (j : ℕ) := fun a => by simp; omega
  have sw0 : ∀ a b c : Bool, swapAt (i : ℕ) (l ++ a :: b :: c :: r) = l ++ b :: a :: c :: r :=
    fun a b c => by simp [← hl, swapAt_append]
  have sw1 : ∀ a b c : Bool, swapAt (j : ℕ) (l ++ a :: b :: c :: r) = l ++ a :: c :: b :: r :=
    fun a b c => by
      simpa [List.append_assoc, hl1] using swapAt_append (l ++ [a]) b c r
  have cs0 : ∀ a b c : Bool, crossingSlab (i : ℕ) true (l ++ a :: b :: c :: r) =
      ⟨l, .box (true, a, b), c :: r⟩ := fun a b c => crossingSlab_eq true hl
  have cs1 : ∀ a b c : Bool, crossingSlab (j : ℕ) true (l ++ a :: b :: c :: r) =
      ⟨l ++ [a], .box (true, b, c), r⟩ := fun a b c => by
    simpa [List.append_assoc] using crossingSlab_eq true (hl1 a) (s := b) (t := c) (r := r)
  refine ⟨by simp [PositionWord.append, PositionWord.single, permuteBy, sw0, sw1],
    fun N h₁ h₂ => ?_⟩
  have k₁ : crossingSlabs [((i : ℕ), true), ((j : ℕ), true), ((i : ℕ), true)]
      (l ++ s :: t :: u :: r) = [⟨l, .box (true, s, t), u :: r⟩,
        ⟨l ++ [t], .box (true, s, u), r⟩, ⟨l, .box (true, t, u), s :: r⟩] := by
    simp [crossingSlabs, sw0, sw1, cs0, cs1]
  have k₂ : crossingSlabs [((j : ℕ), true), ((i : ℕ), true), ((j : ℕ), true)]
      (l ++ s :: t :: u :: r) = [⟨l ++ [s], .box (true, t, u), r⟩,
        ⟨l, .box (true, s, u), t :: r⟩, ⟨l ++ [u], .box (true, s, t), r⟩] := by
    simp [crossingSlabs, sw0, sw1, cs0, cs1]
  exact (ofWord_congr k₁ h₁ (k₁ ▸ h₁)).trans
    ((ofWord_yangBaxter l s t u r _ (k₂ ▸ h₂)).trans (ofWord_congr k₂ h₂ (k₂ ▸ h₂)).symm)

/-- A crossing put on top, as a permutation of the words of crossings up to their morphisms. -/
def crossingPerm (i : Fin (n - 1)) : Equiv.Perm (Quotient (crossingSetoid n)) where
  toFun := Quotient.map (fun w => w.append (.single i true))
    fun _ _ h => PositionWord.append_congr h (SameCrossings.refl _)
  invFun := Quotient.map (fun w => w.append (.single i false))
    fun _ _ h => PositionWord.append_congr h (SameCrossings.refl _)
  left_inv q := by
    induction q using Quotient.inductionOn with | _ w =>
    refine Quotient.sound ?_
    have := PositionWord.append_congr (SameCrossings.refl w) (sameCrossings_cancel i true)
    show SameCrossings _ _
    simpa [PositionWord.append, List.append_assoc] using this
  right_inv q := by
    induction q using Quotient.inductionOn with | _ w =>
    refine Quotient.sound ?_
    have := PositionWord.append_congr (SameCrossings.refl w) (sameCrossings_cancel i false)
    show SameCrossings _ _
    simpa [PositionWord.append, List.append_assoc] using this

/-- The braid group acts on the words of crossings by putting crossings on top. -/
def crossingAction (n : ℕ) : BraidGroup n →* Equiv.Perm (Quotient (crossingSetoid n)) :=
  Canon.BraidGroup.lift crossingPerm
    (fun i j h => Equiv.ext fun q => by
      induction q using Quotient.inductionOn with | _ w =>
      refine Quotient.sound ?_
      have := PositionWord.append_congr (SameCrossings.refl w)
        (sameCrossings_comm i j h true true).symm
      show SameCrossings _ _
      simpa [PositionWord.append, List.append_assoc] using this)
    (fun i j h => Equiv.ext fun q => by
      induction q using Quotient.inductionOn with | _ w =>
      refine Quotient.sound ?_
      have := PositionWord.append_congr (SameCrossings.refl w) (sameCrossings_braid i j h)
      show SameCrossings _ _
      simpa [PositionWord.append, List.append_assoc] using this)

/-- The positions of a braid word, as a word of crossings on its strands. -/
def positionWord (v : BraidWord n) : PositionWord n :=
  ⟨positions v, fun _ => lt_of_mem_positions⟩

theorem mk_positionWord (v : BraidWord n) : Quotient.mk (crossingSetoid n) (positionWord v) =
    crossingAction n (ofWord v) (Quotient.mk _ ⟨[], fun _ h => absurd h List.not_mem_nil⟩) := by
  induction v with
  | nil => simp [positionWord, positions]
  | cons c v ih =>
    rw [Canon.BraidGroup.ofWord_cons, map_mul, Equiv.Perm.mul_apply, ← ih]
    obtain ⟨i, p⟩ := c
    cases p <;> simp [crossingAction, Canon.BraidGroup.lift_σ, crossingPerm, positionWord,
      positions_cons, PositionWord.append, PositionWord.single] <;> rfl

/-- **Crossings at the positions of equal braids give one morphism.** -/
theorem ofWord_crossingSlabs_congr {v v' : BraidWord n} (e : ofWord v = ofWord v')
    {M : List Bool} (hM : M.length = n) {N : List Bool}
    (h : IsPath M (crossingSlabs (positions v) M) N)
    (h' : IsPath M (crossingSlabs (positions v') M) N) :
    RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' :=
  have hq : Quotient.mk (crossingSetoid n) (positionWord v) = Quotient.mk _ (positionWord v') := by
    rw [mk_positionWord, mk_positionWord, e]
  ((Quotient.exact hq : SameCrossings _ _) M hM).2 N h h'

/-- A pure braid keeps every sign word. -/
theorem permuteBy_positions_of_pure {v : BraidWord n}
    (hv : ofWord v ∈ Canon.BraidGroup.pureBraidGroup n) {α : Type*} {M : List α}
    (hM : M.length = n) : permuteBy (positions v) M = M := by
  subst hM
  have h := permuteBy_positions v fun i : Fin M.length => M[(i : ℕ)]
  rw [(MonoidHom.mem_ker.1 hv : toPerm (ofWord v) = 1)] at h
  simpa [← Equiv.Perm.inv_def, Function.comp_def] using h

/-- The crossings of a pure braid go from a sign word to itself. -/
theorem isPath_crossingSlabs_of_pure {v : BraidWord n}
    (hv : ofWord v ∈ Canon.BraidGroup.pureBraidGroup n) {M : List Bool} (hM : M.length = n) :
    IsPath M (crossingSlabs (positions v) M) M := by
  have h := (positionWord v).isPath hM
  rwa [show (positionWord v).1 = positions v from rfl, permuteBy_positions_of_pure hv hM] at h

end FiniteTypeFoundations
