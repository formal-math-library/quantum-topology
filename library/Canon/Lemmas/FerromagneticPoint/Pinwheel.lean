/-
A pinwheel of four rooms around a face of a torus.
-/
import Canon.Lemmas.FerromagneticPoint.TorusFrames
import Canon.Lemmas.FerromagneticPoint.TorusLayers

/-!
# A pinwheel of four rooms

Four lines in a torus, each with a gate, stand around a square like the sails of a pinwheel.
Between them lie four rooms, and a wall through the rooms and the gates encloses the square.

## Main definitions

* `AdditionalLemmas.RandomBond.hub`: what the wall encloses.

## Main results

* `AdditionalLemmas.RandomBond.isRoomRing_pinwheel`: the rooms form a ring.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- The quarter turn of the faces about the face `0`. -/
def turnFace (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1)

/-- The quarter turn of the bonds about the face `0`. -/
def turnBond (e : ℤ × ℤ × Fin 2) : ℤ × ℤ × Fin 2 :=
  if e.2.2 = 0 then (1 - e.2.1, e.1, 1) else (-e.2.1, e.1, 0)

/-- The quarter turn respects the ends of the bonds. -/
theorem planeEnds_turnBond (e : ℤ × ℤ × Fin 2) :
    planeEnds (turnBond e) = Prod.map turnFace turnFace (planeEnds e) ∨
      planeEnds (turnBond e) = (Prod.map turnFace turnFace (planeEnds e)).swap := by
  obtain ⟨x, y, c⟩ := e
  fin_cases c
  · right
    simp [turnBond, turnFace, planeEnds, sub_eq_add_neg, add_comm]
  · left
    simp [turnBond, turnFace, planeEnds]

/-- The quarter turn of the faces is injective. -/
theorem turnFace_injective : Function.Injective turnFace := fun v v' h => by
  simpa [turnFace, Prod.ext_iff, and_comm] using h

/-- The quarter turn of the bonds is bijective. -/
theorem turnBond_bijective : Function.Bijective turnBond := by
  have h : ∀ e, turnBond (turnBond (turnBond (turnBond e))) = e := fun ⟨x, y, c⟩ => by
    fin_cases c <;> simp [turnBond]
  exact ⟨fun e e' he => by rw [← h e, he, h], fun e => ⟨_, h e⟩⟩

/-- The frame `i` of the faces: its origin is a corner of the square. -/
def pinFace (M : ℤ) (i : Fin 4) (v : ℤ × ℤ) : ℤ × ℤ := turnFace^[i] (v.1 + M, v.2 + M)

/-- The frame `i` of the bonds. -/
def pinBond (M : ℤ) (i : Fin 4) (e : ℤ × ℤ × Fin 2) : ℤ × ℤ × Fin 2 :=
  turnBond^[i] (e.1 + M, e.2.1 + M, e.2.2)

/-- The frames respect the ends of the bonds. -/
theorem planeEnds_pinBond (M : ℤ) (i : Fin 4) (e : ℤ × ℤ × Fin 2) :
    planeEnds (pinBond M i e) = Prod.map (pinFace M i) (pinFace M i) (planeEnds e) ∨
      planeEnds (pinBond M i e) = (Prod.map (pinFace M i) (pinFace M i) (planeEnds e)).swap := by
  have h : ∀ (n : ℕ) e, planeEnds (turnBond^[n] e) =
      Prod.map (turnFace^[n]) (turnFace^[n]) (planeEnds e) ∨
        planeEnds (turnBond^[n] e) =
          (Prod.map (turnFace^[n]) (turnFace^[n]) (planeEnds e)).swap := fun n => by
    induction n with
    | zero => exact fun e => .inl rfl
    | succ n ih =>
      intro e
      rw [Function.iterate_succ_apply, Function.iterate_succ]
      rcases ih (turnBond e) with h | h <;> rcases planeEnds_turnBond e with h' | h' <;>
        rw [h, h']
      exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]
  have h' : planeEnds (e.1 + M, e.2.1 + M, e.2.2) =
      Prod.map (fun v => (v.1 + M, v.2 + M)) (fun v => (v.1 + M, v.2 + M)) (planeEnds e) := by
    obtain ⟨x, y, c⟩ := e
    fin_cases c <;> simp [planeEnds, add_sub_right_comm]
  have := h i (e.1 + M, e.2.1 + M, e.2.2)
  rwa [h'] at this

/-- The frames of the faces are injective. -/
theorem pinFace_injective (M : ℤ) (i : Fin 4) : Function.Injective (pinFace M i) := fun v v' h => by
  simpa [Prod.ext_iff] using turnFace_injective.iterate i h

/-- The frames of the bonds are bijective. -/
theorem pinBond_bijective (M : ℤ) (i : Fin 4) : Function.Bijective (pinBond M i) :=
  (turnBond_bijective.iterate i).comp ⟨fun e e' h => by simpa [Prod.ext_iff] using h, fun e =>
    ⟨(e.1 - M, e.2.1 - M, e.2.2), by simp⟩⟩

/-- What the wall through the four gates encloses: a rectangle and four arms.  The line `i` has the
distance `a i` from the centre, and the arm in it has the length `b i`. -/
def hub (a b : Fin 4 → ℤ) : Set (ℤ × ℤ) :=
  {v | (-a 2 ≤ v.1 ∧ v.1 ≤ a 0) ∧ -a 3 ≤ v.2 ∧ v.2 ≤ a 1 ∨
    v.1 = a 0 ∧ -b 0 ≤ v.2 ∧ v.2 ≤ a 1 ∨ v.2 = a 1 ∧ -a 2 ≤ v.1 ∧ v.1 ≤ b 1 ∨
    v.1 = -a 2 ∧ -a 3 ≤ v.2 ∧ v.2 ≤ b 2 ∨ v.2 = -a 3 ∧ -b 3 ≤ v.1 ∧ v.1 ≤ a 0}

/-- The quarter turn permutes the four lines. -/
theorem turnFace_mem_hub {a b : Fin 4 → ℤ} {v : ℤ × ℤ} :
    turnFace v ∈ hub a b ↔ v ∈ hub (fun i => a (i + 1)) fun i => b (i + 1) := by
  simp only [hub, turnFace, Set.mem_ofPred_eq, zero_add, Fin.reduceAdd]
  constructor <;> rintro (h | h | h | h | h)
  · exact .inl (by omega)
  · exact .inr (.inr (.inr (.inr (by omega))))
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl (by omega))))
  · exact .inl (by omega)
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl (by omega))))
  · exact .inr (.inr (.inr (.inr (by omega))))
  · exact .inr (.inl (by omega))

section

variable {a b : Fin 4 → ℤ} {M : ℤ} (ha : ∀ i, M ≤ a i ∧ a i < 2 * M)
  (hb : ∀ i, 6 * M ≤ b i ∧ b i < 7 * M)

include ha hb

/-- The wall in the room `0`. -/
theorem mem_hub_iff {v : ℤ × ℤ} (h : (a 0 ≤ v.1 ∧ v.1 ≤ a 0 + 16 * M) ∧
    a 1 - 16 * M ≤ v.2 ∧ v.2 ≤ a 1) : v ∈ hub a b ↔
      v.1 = a 0 ∧ -b 0 ≤ v.2 ∧ v.2 ≤ a 1 ∨ v.2 = a 1 ∧ a 0 ≤ v.1 ∧ v.1 ≤ b 1 := by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
  have k0 := hb 0; have k1 := hb 1; have k2 := hb 2; have k3 := hb 3
  simp only [hub, Set.mem_ofPred_eq]
  omega

/-- The wall leaves the rooms at the gates only. -/
theorem exists_of_mem_hub {x y : ℤ} {c : Fin 2} {u u' : ℤ × ℤ} (hu : u ∈ hub a b)
    (hu' : u' ∉ hub a b) (h : planeEnds (x, y, c) = (u, u') ∨ planeEnds (x, y, c) = (u', u)) :
    (∃ i : Fin 4, (x, y, c) = turnBond^[i] (a i, -b i, 0)) ∨
      ∃ i : Fin 4, ∃ v : ℤ × ℤ, ((a i < v.1 ∧ v.1 < a i + 16 * M) ∧
        a (i + 1) - 16 * M < v.2 ∧ v.2 < a (i + 1)) ∧ turnFace^[i] v = u' := by
  by_contra! h'
  obtain ⟨h₁, h₂⟩ := h'
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
  have k0 := hb 0; have k1 := hb 1; have k2 := hb 2; have k3 := hb 3
  have l0 : ¬_ := fun h => h₂ 0 (u'.1, u'.2) h rfl
  have l1 : ¬_ := fun h => h₂ 1 (u'.2, -u'.1) h (Prod.ext (neg_neg _) rfl)
  have l2 : ¬_ := fun h => h₂ 2 (-u'.1, -u'.2) h (Prod.ext (neg_neg _) (neg_neg _))
  have l3 : ¬_ := fun h => h₂ 3 (-u'.2, u'.1) h (Prod.ext (neg_neg _) (neg_neg _))
  simp only [Fin.reduceAdd, zero_add] at l0 l1 l2 l3
  simp only [hub, Set.mem_ofPred_eq] at hu hu'
  fin_cases c <;> rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
    dsimp [planeEnds] at hu hu' l0 l1 l2 l3
  · have m0 : ¬(x = a 0 ∧ y = -b 0) := fun ⟨hx, hy⟩ => h₁ 0 (by simp [hx, hy])
    clear l1 l2
    rcases hu with hu | hu | hu | hu | hu <;> omega
  · have m2 : ¬(x = -a 2 ∧ y = 1 + b 2) := fun ⟨hx, hy⟩ => h₁ 2 (by simp [turnBond, hx, hy])
    clear l0 l3
    rcases hu with hu | hu | hu | hu | hu <;> omega
  · have m3 : ¬(x = -b 3 ∧ y = -a 3) := fun ⟨hx, hy⟩ => h₁ 3 (by simp [turnBond, hx, hy])
    clear l0 l1
    rcases hu with hu | hu | hu | hu | hu <;> omega
  · have m1 : ¬(x = 1 + b 1 ∧ y = a 1) := fun ⟨hx, hy⟩ => h₁ 1 (by simp [turnBond, hx, hy])
    clear l2 l3
    rcases hu with hu | hu | hu | hu | hu <;> omega

end

variable {L M : ℕ}

/-- The plane near the face `0` of the torus. -/
def centredFace (v : ZMod L × ZMod L) : ℤ × ℤ := (v.1.valMinAbs, v.2.valMinAbs)

/-- The plane covers the torus. -/
theorem torusFace_centredFace (v : ZMod L × ZMod L) : torusFace L (centredFace v) = v := by
  simp [torusFace, centredFace]

/-- Near the face `0` the two maps are inverse to each other. -/
theorem centredFace_torusFace [NeZero L] {v : ℤ × ℤ} (h₁ : 2 * |v.1| < L) (h₂ : 2 * |v.2| < L) :
    centredFace (torusFace L v) = v := by
  have h : ∀ a : ℤ, 2 * |a| < L → (a : ZMod L).valMinAbs = a := fun a ha => by
    have := le_abs_self a
    have := neg_abs_le a
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
  exact Prod.ext (h _ h₁) (h _ h₂)

/-- The distance from the face `0`. -/
theorem radius_eq_max (v : ZMod L × ZMod L) :
    (radius v : ℤ) = max |(centredFace v).1| |(centredFace v).2| := by
  simp [radius, centredFace]

/-- The frames keep the distance from the centre. -/
theorem max_abs_pinFace (M : ℤ) (i : Fin 4) (v : ℤ × ℤ) :
    max |(pinFace M i v).1| |(pinFace M i v).2| = max |v.1 + M| |v.2 + M| := by
  have h : ∀ (n : ℕ) v, max |(turnFace^[n] v).1| |(turnFace^[n] v).2| = max |v.1| |v.2| := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun v => (ih _).trans (by rw [turnFace, abs_neg, max_comm])
  exact h i _

/-- The faces in a frame are near the centre. -/
theorem abs_pinFace_le {M R : ℤ} (i : Fin 4) {v : ℤ × ℤ} (h₁ : -R ≤ v.1 + M ∧ v.1 + M ≤ R)
    (h₂ : -R ≤ v.2 + M ∧ v.2 + M ≤ R) :
    |(pinFace M i v).1| ≤ R ∧ |(pinFace M i v).2| ≤ R :=
  max_le_iff.1 ((max_abs_pinFace M i v).trans_le (max_le (abs_le.2 h₁) (abs_le.2 h₂)))

/-- The second face at a bond. -/
theorem planeEnds_snd (e : ℤ × ℤ × Fin 2) :
    (planeEnds e).2 = (e.1, e.2.1 - 1) ∨ (planeEnds e).2 = (e.1 - 1, e.2.1) :=
  ite_eq_or_eq _ _ _

/-- The bonds in a frame are near the centre. -/
theorem abs_pinBond_le {M R : ℤ} (i : Fin 4) {e : ℤ × ℤ × Fin 2} (h₁ : -R < e.1 + M ∧ e.1 + M ≤ R)
    (h₂ : -R < e.2.1 + M ∧ e.2.1 + M ≤ R) :
    |(pinBond M i e).1| ≤ R ∧ |(pinBond M i e).2.1| ≤ R := by
  rcases planeEnds_pinBond M i e with h | h
  · have h₃ : ((pinBond M i e).1, (pinBond M i e).2.1) = pinFace M i (planeEnds e).1 :=
      congrArg Prod.fst h
    have := abs_pinFace_le (v := (planeEnds e).1) i ⟨h₁.1.le, h₁.2⟩ ⟨h₂.1.le, h₂.2⟩
    rwa [← h₃] at this
  · have h₃ : ((pinBond M i e).1, (pinBond M i e).2.1) = pinFace M i (planeEnds e).2 :=
      congrArg Prod.fst h
    have : |(pinFace M i (planeEnds e).2).1| ≤ R ∧ |(pinFace M i (planeEnds e).2).2| ≤ R := by
      rcases planeEnds_snd e with h | h <;> rw [h] <;>
        exact abs_pinFace_le i (by dsimp only; omega) (by dsimp only; omega)
    rwa [← h₃] at this

/-- The rooms are disjoint. -/
theorem pinFace_ne {M : ℤ} {a : Fin 4 → ℤ} (ha : ∀ i, 0 ≤ a i ∧ a i < M) {i j : Fin 4}
    (hij : i ≠ j) {v v' : ℤ × ℤ}
    (hv : (a i < v.1 ∧ v.1 < a i + 16 * M) ∧ a (i + 1) - 16 * M < v.2 ∧ v.2 < a (i + 1))
    (hv' : (a j ≤ v'.1 ∧ v'.1 ≤ a j + 16 * M) ∧ a (j + 1) - 16 * M ≤ v'.2 ∧ v'.2 ≤ a (j + 1)) :
    pinFace M i v ≠ pinFace M j v' := fun h => by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
  fin_cases i <;> fin_cases j <;> simp [pinFace, turnFace] at hij h hv hv' <;> omega

/-- What the wall encloses is near the centre. -/
theorem abs_lt_of_mem_hub {M : ℤ} {a b : Fin 4 → ℤ} (ha : ∀ i, M ≤ a i ∧ a i < 2 * M)
    (hb : ∀ i, 6 * M ≤ b i ∧ b i < 7 * M) {v : ℤ × ℤ} (hv : v ∈ hub a b) :
    |v.1| < 7 * M ∧ |v.2| < 7 * M := by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
  have k0 := hb 0; have k1 := hb 1; have k2 := hb 2; have k3 := hb 3
  simp only [abs_lt]
  rcases hv with hv | hv | hv | hv | hv <;> omega

/-- The wall in the frame `i`. -/
theorem pinFace_mem_hub_iff {M : ℤ} {a b : Fin 4 → ℤ} (ha : ∀ i, M ≤ a i ∧ a i < 2 * M)
    (hb : ∀ i, 6 * M ≤ b i ∧ b i < 7 * M) (i : Fin 4) {v : ℤ × ℤ}
    (h : (a i ≤ v.1 + M ∧ v.1 + M ≤ a i + 16 * M) ∧
      a (i + 1) - 16 * M ≤ v.2 + M ∧ v.2 + M ≤ a (i + 1)) :
    pinFace M i v ∈ hub a b ↔ v.1 + M = a i ∧ -b i ≤ v.2 + M ∧ v.2 + M ≤ a (i + 1) ∨
      v.2 + M = a (i + 1) ∧ a i ≤ v.1 + M ∧ v.1 + M ≤ b (i + 1) := by
  have h₁ : ∀ (n : ℕ) (a b : Fin 4 → ℤ) u, turnFace^[n] u ∈ hub a b ↔
      u ∈ hub (fun i => a (i + Fin.ofNat 4 n)) fun i => b (i + Fin.ofNat 4 n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a b u
      have : ∀ i, i + Fin.ofNat 4 n + 1 = i + Fin.ofNat 4 (n + 1) := fun i => by
        simp only [Fin.ext_iff, Fin.val_add, Fin.val_ofNat, Fin.val_one]
        omega
      rw [Function.iterate_succ_apply', turnFace_mem_hub, ih]
      simp only [this]
  rw [pinFace, h₁, mem_hub_iff (M := M) (fun _ => ha _) (fun _ => hb _)] <;>
    simp only [Fin.ofNat_val_eq_self, zero_add, add_comm 1 i]
  exact h

/-- **A pinwheel of rooms** around a square is a ring. -/
theorem isRoomRing_pinwheel [NeZero L] (hM : 0 < M) (hL : 40 * M ≤ L) :
    IsRoomRing (edgeFaces L) ({v | radius v = M} ∪ {v | radius v = 18 * M})
      (border (edgeFaces L) {v | radius v = M}) (fun i v => torusFace L (pinFace M i v))
      (fun i e => torusBond L (pinBond M i e))
      (fun w : Fin M × Fin M => (((w.1 : ℕ) : ℤ), ((w.2 : ℕ) : ℤ) - 8 * M))
      (fun w => (6 * M - 1 - (w.2 : ℕ), (w.1 : ℕ))) M (16 * M) 4 where
  ends_eq i := edgeFaces_torusBond_comp (planeEnds_pinBond M i)
  exists_eq i v e := exists_torusBond_comp_eq (planeEnds_pinBond M i) (pinFace_injective M i)
    (pinBond_bijective M i).2
  injOn i v hv v' hv' h := by
    simp only [Set.mem_ofPred_eq] at hv hv'
    push_cast at hv hv'
    have h₁ := abs_pinFace_le (M := M) (R := 18 * M) i (v := v) (by omega) (by omega)
    have h₂ := abs_pinFace_le (M := M) (R := 18 * M) i (v := v') (by omega) (by omega)
    simp only [abs_le] at h₁ h₂
    exact pinFace_injective M i (torusFace_inj h (by omega) (by omega))
  injOn' i e he e' he' h := by
    simp only [Set.mem_ofPred_eq] at he he'
    push_cast at he he'
    have h₁ := abs_pinBond_le (M := M) (R := 18 * M) i (e := e) (by omega) (by omega)
    have h₂ := abs_pinBond_le (M := M) (R := 18 * M) i (e := e') (by omega) (by omega)
    simp only [abs_le] at h₁ h₂
    exact (pinBond_bijective M i).1 (torusBond_inj h (by omega) (by omega))
  le_card := by simp [pow_two]
  left_injective w w' h := by simpa [Prod.ext_iff, Fin.ext_iff] using h
  top_injective w w' h := by simpa [Prod.ext_iff, Fin.ext_iff, and_comm] using h
  le_left w := by dsimp only; omega
  le_top w := by dsimp only; omega
  le_sub w w' := by dsimp only; push_cast; omega
  ne w i j hij v v' hv hv' h := by
    have hw : ∀ i, (0 : ℤ) ≤ ((w i).1 : ℕ) ∧ (((w i).1 : ℕ) : ℤ) < M := fun i => by omega
    have hi := hw i; have hi' := hw (i + 1); have hj := hw j; have hj' := hw (j + 1)
    simp only [planeCore, Set.mem_ofPred_eq] at hv
    push_cast at hv hv'
    have h₁ := abs_pinFace_le (M := M) (R := 18 * M) i (v := v) (by omega) (by omega)
    have h₂ := abs_pinFace_le (M := M) (R := 18 * M) j (v := v') (by omega) (by omega)
    simp only [abs_le] at h₁ h₂
    exact pinFace_ne hw hij hv hv' (torusFace_inj h (by omega) (by omega))
  notMem w i v hv h := by
    have hi : (0 : ℤ) ≤ ((w i).1 : ℕ) ∧ (((w i).1 : ℕ) : ℤ) < M := by omega
    have hi' : (0 : ℤ) ≤ ((w (i + 1)).1 : ℕ) ∧ (((w (i + 1)).1 : ℕ) : ℤ) < M := by omega
    simp only [planeCore, Set.mem_ofPred_eq] at hv
    push_cast at hv
    have h₁ := abs_pinFace_le (M := M) (R := 18 * M - 1) i (v := v) (by omega) (by omega)
    have h₂ := radius_eq_max (torusFace L (pinFace M i v))
    rw [centredFace_torusFace (by omega) (by omega)] at h₂
    have h₃ := max_abs_pinFace M i v
    have h₄ := (le_abs_self (v.1 + M)).trans (le_max_left _ |v.2 + M|)
    simp only [Set.mem_union, Set.mem_ofPred_eq] at h
    omega
  wall w := by
    obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℤ, ∀ i, a i = ((w i).1 : ℕ) + M := ⟨_, fun _ => rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 4 → ℤ, ∀ i, b i = 7 * M - 1 - ((w i).2 : ℕ) := ⟨_, fun _ => rfl⟩
    have ha' : ∀ i, M ≤ a i ∧ a i < 2 * M := fun i => by have := ha i; omega
    have hb' : ∀ i, 6 * M ≤ b i ∧ b i < 7 * M := fun i => by have := hb i; omega
    obtain ⟨H, hH⟩ : ∃ H : ZMod L × ZMod L → ZMod 2, ∀ v, H v =
      if centredFace v ∈ hub a b then 1 else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : ZMod L × ZMod L → ZMod 2, ∀ v, σ v =
      if radius v = M then 0 else H v := ⟨_, fun _ => rfl⟩
    have h₀ : ∀ v, ({v | radius v = M} : Set (ZMod L × ZMod L)).indicator 1 v + σ v = H v :=
      fun v => by
        by_cases hv : radius v = M
        · have h := radius_eq_max v
          rw [hv] at h
          have h₁ := abs_le.1 ((le_max_left _ _).trans h.ge)
          have h₂ := abs_le.1 ((le_max_right _ _).trans h.ge)
          have h₃ : centredFace v ∈ hub a b := by
            have := ha' 0; have := ha' 1; have := ha' 2; have := ha' 3
            exact .inl (by omega)
          rw [Set.indicator_of_mem (by exact hv), hσ, if_pos hv, hH, if_pos h₃, add_zero,
            Pi.one_apply]
        · rw [Set.indicator_of_notMem (by exact hv), hσ, if_neg hv, zero_add]
    have h₁ : ∀ e, border (edgeFaces L) {v | radius v = M} e + cut (edgeFaces L) σ e =
        H (edgeFaces L e).1 + H (edgeFaces L e).2 := fun e => by
      rw [border, cut_apply, cut_apply, ← h₀, ← h₀]
      ring
    refine ⟨σ, fun v hv => ?_, fun i e he => ?_, univ.image fun i : Fin 4 =>
      torusBond L (turnBond^[i] (a i, -b i, 0)), card_image_le.trans (by simp), fun e he he' => ?_⟩
    · rcases hv with hv | hv
      · rw [hσ, if_pos (by exact hv)]
      · have h₂ := radius_eq_max v
        rw [show radius v = 18 * M from hv] at h₂
        rw [hσ, if_neg (by rw [show radius v = 18 * M from hv]; omega), hH, if_neg]
        intro h
        have h₃ := abs_lt_of_mem_hub ha' hb' h
        push_cast at h₂
        omega
    · have hi := ha i; have hi' := ha (i + 1); have hj := hb i; have hj' := hb (i + 1)
      have h₂ : ∀ v, v = (planeEnds e).1 ∨ v = (planeEnds e).2 → H (torusFace L (pinFace M i v)) =
          (planeArc (((w i).1 : ℕ), ((w i).2 : ℕ) - 8 * M)
            (6 * M - 1 - ((w (i + 1)).2 : ℕ), ((w (i + 1)).1 : ℕ))).indicator 1 v := fun v hv => by
        have h₃ : (a i ≤ v.1 + M ∧ v.1 + M ≤ a i + 16 * M) ∧
            a (i + 1) - 16 * M ≤ v.2 + M ∧ v.2 + M ≤ a (i + 1) := by
          simp only [planeCore, Set.mem_ofPred_eq] at he
          push_cast at he
          rw [show (planeEnds e).1 = (e.1, e.2.1) from rfl] at he hv
          rcases planeEnds_snd e with h | h <;> rw [h] at he hv <;> rcases hv with rfl | rfl <;>
            dsimp only at he ⊢ <;> omega
        have h₄ := abs_pinFace_le (M := M) (R := 18 * M) i (v := v) (by omega) (by omega)
        rw [hH, centredFace_torusFace (by omega) (by omega), Set.indicator_apply, Pi.one_apply]
        refine if_congr ((pinFace_mem_hub_iff ha' hb' i h₃).trans ?_) rfl rfl
        simp only [planeArc, Set.mem_ofPred_eq]
        omega
      rw [h₁, border, cut_apply, ← h₂ _ (.inl rfl), ← h₂ _ (.inr rfl)]
      rcases edgeFaces_torusBond_comp (L := L) (planeEnds_pinBond M i) e with h | h
      · rw [h]
        rfl
      · rw [h, add_comm]
        rfl
    · have h₂ : ∀ x y, (edgeFaces L e = (x, y) ∨ edgeFaces L e = (y, x)) →
          centredFace x ∈ hub a b → centredFace y ∈ hub a b := fun x y hxy hx => by
        by_contra hy
        obtain ⟨e', rfl, h₃⟩ := exists_torusBond_eq (v := centredFace x) (e := e) <| by
          rw [torusFace_centredFace]
          exact hxy.imp (fun h => by rw [h]) fun h => by rw [h]
        obtain ⟨u, hu, hu'⟩ : ∃ u, torusFace L u = y ∧
            (planeEnds e' = (centredFace x, u) ∨ planeEnds e' = (u, centredFace x)) := by
          have hne : x ≠ y := fun h => hy (h ▸ hx)
          rw [edgeFaces_torusBond] at hxy
          rcases h₃ with h | h <;> have h₄ := (congrArg (torusFace L) h).trans
            (torusFace_centredFace x) <;> rcases hxy with h' | h'
          · exact ⟨_, congrArg Prod.snd h', .inl (Prod.ext h rfl)⟩
          · exact absurd (h₄.symm.trans (congrArg Prod.fst h')) hne
          · exact absurd (h₄.symm.trans (congrArg Prod.snd h')) hne
          · exact ⟨_, congrArg Prod.fst h', .inr (Prod.ext rfl h)⟩
        have h₃ := abs_lt_of_mem_hub ha' hb' hx
        have h₄ : centredFace y = u := by
          have h₅ : |u.1| < 7 * M + 1 ∧ |u.2| < 7 * M + 1 := by
            simp only [abs_lt] at h₃ ⊢
            rcases planeEnds_snd e' with h | h <;> rcases hu' with h' | h' <;>
              rw [h'] at h <;> have h'' := congrArg Prod.fst h' <;>
              simp only [planeEnds, Prod.ext_iff] at h h'' <;> omega
          rw [← hu, centredFace_torusFace (by omega) (by omega)]
        rw [h₄] at hy
        rcases exists_of_mem_hub ha' hb' hx hy hu' with ⟨i, hi⟩ | ⟨i, v, hv, hv'⟩
        · exact he (mem_image.2 ⟨i, mem_univ _, by rw [← hi]⟩)
        · have h₅ := he' i (v.1 - M, v.2 - M) (by
            have := ha i; have := ha (i + 1)
            simp only [planeCore, Set.mem_ofPred_eq]
            push_cast
            omega)
          rw [pinFace, sub_add_cancel, sub_add_cancel, hv', hu] at h₅
          exact hxy.elim (fun h => h₅.2 (by rw [h])) fun h => h₅.1 (by rw [h])
      have h₃ : centredFace (edgeFaces L e).1 ∈ hub a b ↔ centredFace (edgeFaces L e).2 ∈ hub a b :=
        ⟨h₂ _ _ (.inl rfl), h₂ _ _ (.inr rfl)⟩
      rw [h₁, hH, hH]
      simp only [h₃, CharTwo.add_self_eq_zero]

end AdditionalLemmas.RandomBond
