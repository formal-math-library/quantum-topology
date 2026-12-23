/-
Words of pieces, their equivalence, and the word of a diagram.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Good
import Canon.Kirby.TangleCategory

/-!
# Words of pieces of diagrams

Pieces respect agreement of states, so words that act alike on good states may be put in the place
of one another.  A diagram at an offset gives a word of pieces, in which a crossing of bundles is
made of crossings of single strands.

## Main definitions

* `Kirby.KL.Sim`: two words act alike on good states.
* `Kirby.KL.ops`: the word of a diagram.

## Main results

* `Kirby.KL.Eqv.run`: words respect agreement.
* `Kirby.KL.Sim.append`: similar words may be stacked.
* `Kirby.KL.ops_ok`: the word of a diagram fits.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- A bundle of `a` strands from `i` on and its right neighbours, `b` strands, change places; the
bundle of `a` strands is over when the flag holds. -/
def crossOps (o : Bool) (i : ℕ) : ℕ → ℕ → List Op
  | 0, _ => []
  | a + 1, b => ((List.range b).map fun k => Op.cross (i + a + k) o) ++ crossOps o i a b

/-- The word of a diagram whose leftmost end is at the given place, the lowest piece first. -/
def ops : {a b : ℕ} → KirbyDiagram a b → ℕ → List Op
  | _, _, .id _, _ => []
  | _, _, .comp f g, o => ops f o ++ ops g o
  | _, _, @KirbyDiagram.tensor _ b _ _ f g, o => ops f o ++ ops g (o + b)
  | _, _, .crossing a b, o => crossOps true o a b
  | _, _, .crossingInv a b, o => crossOps false o b a
  | _, _, .cup, o => [.cup o]
  | _, _, .cap, o => [.cap o]
  | _, _, .ring n, o => [.ring o n]

theorem ops_strands {a b : ℕ} (h : a = b) (o : ℕ) : ops (KirbyDiagram.strands h) o = [] := by
  subst h
  rfl

/-- A passing strand fits and keeps the number of ends. -/
theorem passOps_ok (o : Bool) (p n : ℕ) : ∀ b, p + b < n →
    OkW ((List.range b).map fun k => Op.cross (p + k) o) n ∧
      widthW ((List.range b).map fun k => Op.cross (p + k) o) n = n
  | 0, _ => ⟨trivial, rfl⟩
  | b + 1, h => by
    obtain ⟨h₁, h₂⟩ := passOps_ok o p n b (by omega)
    have e : widthW [Op.cross (p + b) o] n = n := rfl
    rw [List.range_succ, List.map_append, List.map_singleton, okW_append, widthW_append, e]
    exact ⟨⟨h₁, show p + b + 1 < n by omega, trivial⟩, h₂⟩

/-- A crossing of bundles fits and keeps the number of ends. -/
theorem crossOps_ok (o : Bool) (i b n : ℕ) : ∀ a, i + a + b ≤ n →
    OkW (crossOps o i a b) n ∧ widthW (crossOps o i a b) n = n
  | 0, _ => ⟨trivial, rfl⟩
  | a + 1, h => by
    obtain ⟨h₁, h₂⟩ := crossOps_ok o i b n a (by omega)
    obtain ⟨h₃, h₄⟩ := passOps_ok o (i + a) n b (by omega)
    rw [crossOps, okW_append, widthW_append, h₂]
    exact ⟨⟨h₃, h₁⟩, h₄⟩

/-- The word of a diagram fits on a line that holds its top ends. -/
theorem ops_ok : ∀ {a b : ℕ} (f : KirbyDiagram a b) (o r : ℕ),
    OkW (ops f o) (o + b + r) ∧ widthW (ops f o) (o + b + r) = o + a + r
  | _, _, .id a, _, _ => ⟨trivial, rfl⟩
  | a, c, @KirbyDiagram.comp _ b _ f g, o, r => by
    obtain ⟨h₁, h₂⟩ := ops_ok f o r
    obtain ⟨h₃, h₄⟩ := ops_ok g o r
    rw [ops, okW_append, widthW_append, h₄]
    exact ⟨⟨h₁, h₃⟩, h₂⟩
  | _, _, @KirbyDiagram.tensor a b c d f g, o, r => by
    obtain ⟨h₁, h₂⟩ := ops_ok f o (c + r)
    obtain ⟨h₃, h₄⟩ := ops_ok g (o + b) r
    rw [ops, okW_append, widthW_append, show o + (b + d) + r = o + b + d + r by omega, h₄,
      show o + b + c + r = o + b + (c + r) by omega]
    exact ⟨⟨h₁, h₃⟩, by rw [h₂]; omega⟩
  | _, _, .crossing a b, o, r => by
    obtain ⟨h₁, h₂⟩ := crossOps_ok true o b (o + (b + a) + r) a (by omega)
    exact ⟨h₁, by rw [ops, h₂]; omega⟩
  | _, _, .crossingInv a b, o, r => by
    obtain ⟨h₁, h₂⟩ := crossOps_ok false o a (o + (a + b) + r) b (by omega)
    exact ⟨h₁, by rw [ops, h₂]; omega⟩
  | _, _, .cup, o, r => ⟨⟨show o + 1 < o + 2 + r by omega, trivial⟩,
      show o + 2 + r - 2 = o + 0 + r by omega⟩
  | _, _, .cap, o, r => ⟨⟨show o ≤ o + 0 + r by omega, trivial⟩,
      show o + 0 + r + 2 = o + 2 + r by omega⟩
  | _, _, .ring n, o, r => ⟨⟨show o + n ≤ o + n + r by omega, trivial⟩, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The line above a crossing fits. -/
theorem Fit.swapAt {κ : Type u} {n i : ℕ} {m : ℕ → ℕ} {L : List (TangleEnd κ)} (hi : i + 1 < n)
    (hL : Fit n (crossM i m) L) : Fit n m (swapAt L i) := by
  obtain ⟨hl, hL⟩ := hL
  refine ⟨by rw [length_swapAt]; exact hl, fun y hy => ?_⟩
  rw [getElem?_swapAt _ _ _ (by omega), getElem?_swapAt _ _ _ (by omega)]
  simpa [crossM] using hL _ (swap_lt hi hy)

/-- A maximum on a line that fits below it has an arc of one colour. -/
theorem Fit.capEnds {κ : Type u} {n i : ℕ} {m : ℕ → ℕ} {L : List (TangleEnd κ)} (hi : i ≤ n)
    (hL : Fit (n + 2) (capM i m) L) : L[i + 1]? = L[i]?.map TangleEnd.flip := by
  simpa [capM] using hL.2 i (by omega)

/-- The line above a maximum fits. -/
theorem Fit.erase2 {κ : Type u} {n i : ℕ} {m : ℕ → ℕ} {L : List (TangleEnd κ)} (hi : i ≤ n)
    (hL : Fit (n + 2) (capM i m) L) : Fit n m (erase2 L i) := by
  obtain ⟨hl, hL⟩ := hL
  refine ⟨by rw [length_erase2 (by omega)]; omega, fun y hy => ?_⟩
  rw [getElem?_erase2 (by omega), getElem?_erase2 (by omega)]
  have := hL (ins2 i y) (by unfold ins2; split_ifs <;> omega)
  simpa [capM, (ins2_ne' i y).1, (ins2_ne' i y).2, del2_ins2'] using this

/-- The line above a minimum that closes an arc fits in every colour of that arc. -/
theorem Fit.insert2_close {κ : Type u} {n i : ℕ} {m : ℕ → ℕ} {L : List (TangleEnd κ)}
    (hm : Pairing n m) (hi : i + 1 < n) (hc : m i = i + 1) (hL : Fit (n - 2) (cupM i m) L)
    (c : TangleEnd κ) : Fit n m (insert2 L i c c.flip) := by
  obtain ⟨hl, hL⟩ := hL
  have hc' : m (i + 1) = i := by rw [← hc, hm.inv i (by omega)]
  refine ⟨by rw [length_insert2 (by omega)]; omega, fun y hy => ?_⟩
  by_cases h₀ : y = i
  · subst h₀
    rw [hc, getElem?_insert2_left (by omega), getElem?_insert2_right (by omega)]
    rfl
  by_cases h₁ : y = i + 1
  · subst h₁
    rw [hc', getElem?_insert2_left (by omega), getElem?_insert2_right (by omega)]
    simp
  obtain ⟨z, hz, rfl⟩ : ∃ z < n - 2, y = ins2 i z :=
    ⟨del2 i y, del2_lt hi hy h₀ h₁, (ins2_del2' h₀ h₁).symm⟩
  rcases cupM_cases hm hi hz with e | ⟨-, e, -⟩ | ⟨-, e, -⟩
  · rw [e, getElem?_insert2 (by omega), getElem?_insert2 (by omega)]
    exact hL z hz
  · exact absurd (hc.symm.trans e).symm (ins2_ne' i z).2
  · exact absurd (hc'.symm.trans e).symm (ins2_ne' i z).1

omit [RightRigidCategory C] in
/-- The line above a minimum that continues an arc fits in the colour of that arc. -/
theorem Fit.insert2_join {n i : ℕ} {m : ℕ → ℕ} {L : List (TangleEnd C)}
    (hm : Pairing n m) (hi : i + 1 < n) (hc : m i ≠ i + 1) (hL : Fit (n - 2) (cupM i m) L) :
    Fit n m (insert2 L i (joinEnd i m L) (joinEnd i m L).flip) := by
  obtain ⟨hl, hL⟩ := hL
  have hi' : i < n := by omega
  have hmi := hm.ne i hi'
  have hz := del2_lt hi (hm.lt i hi') hmi hc
  obtain ⟨c, hc₀⟩ : ∃ c, L[del2 i (m i)]? = some c :=
    ⟨_, List.getElem?_eq_getElem (show del2 i (m i) < L.length by omega)⟩
  have hje : joinEnd i m L = c.flip := by rw [joinEnd, endAt_of_getElem? hc₀]
  have hmz : m (ins2 i (del2 i (m i))) = i := by rw [ins2_del2' hmi hc, hm.inv i hi']
  have hc₁ : L[del2 i (m (i + 1))]? = some c.flip := by
    rcases cupM_cases hm hi hz with e | ⟨-, -, e⟩ | ⟨e, -, -⟩
    · rw [hmz] at e
      exact absurd e.symm (ins2_ne' i _).1
    · rw [e, del2_ins2', hL _ hz, hc₀]
      rfl
    · rw [hmz] at e
      omega
  rw [hje]
  refine ⟨by rw [length_insert2 (by omega)]; omega, fun y hy => ?_⟩
  have hm₁ : m (i + 1) ≠ i := fun e => hc ((congrArg m e.symm).trans (hm.inv _ hi))
  by_cases h₀ : y = i
  · subst h₀
    conv_lhs => rw [← ins2_del2' hmi hc, getElem?_insert2 (by omega), hc₀]
    rw [getElem?_insert2_left (by omega)]
    simp
  by_cases h₁ : y = i + 1
  · subst h₁
    conv_lhs => rw [← ins2_del2' hm₁ (hm.ne _ hi), getElem?_insert2 (by omega), hc₁]
    rw [getElem?_insert2_right (by omega)]
    simp
  obtain ⟨z, hz', rfl⟩ : ∃ z < n - 2, y = ins2 i z :=
    ⟨del2 i y, del2_lt hi hy h₀ h₁, (ins2_del2' h₀ h₁).symm⟩
  rcases cupM_cases hm hi hz' with e | ⟨e, e', -⟩ | ⟨e, e', -⟩
  · rw [e, getElem?_insert2 (by omega), getElem?_insert2 (by omega)]
    exact hL z hz'
  · rw [e, getElem?_insert2_left (by omega), getElem?_insert2 (by omega),
      ← del2_ins2' i z, ← e', hc₀]
    rfl
  · rw [e, getElem?_insert2_right (by omega), getElem?_insert2 (by omega),
      ← del2_ins2' i z, ← e', hc₁]
    rfl

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (h : 𝟭 C ⟶ 𝟭 C)

/-- Two words act alike on good states with the given number of ends. -/
structure Sim (n : ℕ) (w w' : List Op) : Prop where
  /-- The first word fits. -/
  ok : OkW w n
  /-- The second word fits. -/
  ok' : OkW w' n
  /-- They leave the same number of ends. -/
  width : widthW w n = widthW w' n
  /-- They act alike. -/
  eqv : ∀ s : St C, Good s → s.n = n → Eqv (run j α h w s) (run j α h w' s)

variable {j α h}

/-- A piece respects agreement of states. -/
theorem Eqv.step {s s' : St C} (e : Eqv s s') (hp : Pairing s.n s.m) :
    ∀ {x : Op}, x.Ok s.n → Eqv (KL.step j α h x s) (KL.step j α h x s')
  | .cross i o, hi => by
    change i + 1 < s.n at hi
    refine ⟨e.width, fun x hx => ?_, fun L hL => ?_⟩
    · change crossM i s.m x = crossM i s'.m x
      unfold crossM
      rw [e.mate _ (swap_lt hi hx)]
    · have hl : s.n ≤ L.length := hL.1
      refine pre_congr _ ?_
      rw [tgt_crossS o (by omega)]
      exact e.val_eq _ (Fit.swapAt hi hL)
  | .cap i, hi => by
    change i ≤ s.n at hi
    refine ⟨congrArg (· + 2) e.width, fun x hx => ?_, fun L hL => ?_⟩
    · change x < s.n + 2 at hx
      change capM i s.m x = capM i s'.m x
      unfold capM
      split_ifs with h₀ h₁
      · rfl
      · rfl
      · rw [e.mate _ (by unfold del2; split_ifs <;> omega)]
    · refine pre_congr _ ?_
      rw [show (capS L i).tgt = Lyubashenko.Contraction.erase2 L i by
        simp [capS, Slice.tgt, Generator.tgt, Lyubashenko.Contraction.erase2]]
      exact e.val_eq _ (Fit.erase2 hi hL)
  | .cup i, hi => by
    change i + 1 < s.n at hi
    have hmi : s.m i = s'.m i := e.mate i (by omega)
    refine ⟨congrArg (· - 2) e.width, fun x hx => ?_, fun L hL => ?_⟩
    · change x < s.n - 2 at hx
      change cupM i s.m x = cupM i s'.m x
      unfold cupM
      rw [e.mate _ (ins2_lt hi hx), hmi, e.mate _ hi]
    · change (if s.m i = i + 1 then closeV j α i true s.val
          else fun L => pre (cupS L i (joinEnd i s.m L)) s.val L) L =
        (if s'.m i = i + 1 then closeV j α i true s'.val
          else fun L => pre (cupS L i (joinEnd i s'.m L)) s'.val L) L
      by_cases hc : s.m i = i + 1
      · rw [if_pos hc, if_pos (hmi ▸ hc)]
        refine closeV_congr i true fun X => ?_
        rw [pairLine_self]
        exact e.val_eq _ (Fit.insert2_close hp hi hc hL (X, true))
      · rw [if_neg hc, if_neg (hmi ▸ hc)]
        simp only [joinEnd, ← hmi]
        refine pre_congr _ ?_
        rw [show ∀ c : TangleEnd C, (cupS L i c).tgt = insert2 L i c c.flip from fun c => by
          simp [cupS, Slice.tgt, Generator.tgt, insert2]]
        exact e.val_eq _ (Fit.insert2_join hp hi hc hL)
  | .ring i k, hi => by
    refine ⟨e.width, e.mate, fun L hL => pre_congr _ ?_⟩
    rw [show (ringS h L i k).tgt = L by simp [ringS, Slice.tgt, Generator.tgt, ← List.drop_drop]]
    exact e.val_eq L hL

variable (hj : IsRightDualCoend F j)
include hj

/-- A word respects agreement of states. -/
theorem Eqv.run : ∀ {w : List Op} {s s' : St C}, Eqv s s' → Good s → OkW w s.n →
    Eqv (KL.run j α h w s) (KL.run j α h w s')
  | [], _, _, e, _, _ => e
  | x :: w, s, s', e, hs, hw => by
    refine (Eqv.run (w := w) e hs hw.2).step (hs.run hj hw.2).pairing ?_
    rw [n_run]
    exact hw.1

omit hj in
theorem Sim.refl {n : ℕ} {w : List Op} (hw : OkW w n) : Sim j α h n w w :=
  ⟨hw, hw, rfl, fun _ _ _ => Eqv.refl _⟩

omit hj in
theorem Sim.symm {n : ℕ} {w w' : List Op} (e : Sim j α h n w w') : Sim j α h n w' w :=
  ⟨e.ok', e.ok, e.width.symm, fun s hs hn => (e.eqv s hs hn).symm⟩

omit hj in
theorem Sim.trans {n : ℕ} {w w' w'' : List Op} (e : Sim j α h n w w')
    (e' : Sim j α h n w' w'') : Sim j α h n w w'' :=
  ⟨e.ok, e'.ok', e.width.trans e'.width, fun s hs hn => (e.eqv s hs hn).trans (e'.eqv s hs hn)⟩

/-- Similar words may be stacked. -/
theorem Sim.append {n : ℕ} {a a' b b' : List Op} (eb : Sim j α h n b b')
    (ea : Sim j α h (widthW b n) a a') : Sim j α h n (a ++ b) (a' ++ b') := by
  refine ⟨(okW_append a b n).2 ⟨ea.ok, eb.ok⟩, (okW_append a' b' n).2 ⟨eb.width ▸ ea.ok', eb.ok'⟩,
    by rw [widthW_append, widthW_append, ← eb.width, ea.width], fun s hs hn => ?_⟩
  subst hn
  rw [append_run, append_run]
  refine (ea.eqv _ (hs.run hj eb.ok) (n_run j α h b s)).trans ?_
  refine (eb.eqv s hs rfl).run hj (hs.run hj eb.ok) ?_
  rw [n_run]
  exact ea.ok'

end Kirby.KL
