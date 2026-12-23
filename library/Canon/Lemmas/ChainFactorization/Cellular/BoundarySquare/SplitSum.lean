/-
Sums over the ways of cutting a word.
-/
import Canon.ChainFactorization.CellularGluing
import Canon.Lemmas.ChainFactorization.Cellular.Quotient

/-!
# Sums over cuts of a word

`wordSum F w` is the sum of `F a b` over the ways to write a word as `w = a ++ b`.  A sum over
cuts `P ++ B ++ R` is two of them, and repeated splitting is associative; this is the bookkeeping
for the square of the boundary of a cell.

## Main results

* `ChainFactorization.sum_map_cuts`
* `ChainFactorization.wordSum_assoc`
* `ChainFactorization.wordSum_cons_middle`
-/

universe w

namespace ChainFactorization

variable {E : Type*} {M : Type w} [AddCommMonoid M]

/-- The sum over the ways to write a word as `a ++ b`. -/
def wordSum (F : List E → List E → M) : List E → M
  | [] => F [] []
  | x :: w => F [] (x :: w) + wordSum (fun a b => F (x :: a) b) w

/-- The sum over the ways to write a word as `P ++ B ++ R`. -/
def cutSum (F : List E → List E → List E → M) (w : List E) : M :=
  wordSum (fun P x => wordSum (fun B R => F P B R) x) w

theorem wordSum_congr {F G : List E → List E → M} {w : List E}
    (h : ∀ a b, a ++ b = w → F a b = G a b) : wordSum F w = wordSum G w := by
  induction w generalizing F G with
  | nil => exact h [] [] rfl
  | cons x w ih =>
    rw [wordSum, wordSum, h [] (x :: w) rfl,
      ih fun a b hab => h (x :: a) b (by rw [List.cons_append, hab])]

theorem wordSum_add (F G : List E → List E → M) (w : List E) :
    wordSum (fun a b => F a b + G a b) w = wordSum F w + wordSum G w := by
  induction w generalizing F G with
  | nil => rfl
  | cons x w ih => simp only [wordSum, ih, add_add_add_comm]

theorem wordSum_zero (w : List E) : wordSum (fun _ _ => (0 : M)) w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [wordSum, zero_add]; exact ih

/-- Linear maps pass through the sum. -/
theorem map_wordSum {N : Type*} [AddCommMonoid N] (f : M →+ N) (F : List E → List E → M)
    (w : List E) : f (wordSum F w) = wordSum (fun a b => f (F a b)) w := by
  induction w generalizing F with
  | nil => rfl
  | cons x w ih => rw [wordSum, map_add, ih]; rfl

theorem smul_wordSum {K : Type*} [Semiring K] [Module K M] (c : K) (F : List E → List E → M)
    (w : List E) : c • wordSum F w = wordSum (fun a b => c • F a b) w :=
  map_wordSum (DistribSMul.toAddMonoidHom M c) F w

/-- Two independent sums commute. -/
theorem wordSum_comm (F : List E → List E → List E → List E → M) (u v : List E) :
    wordSum (fun a b => wordSum (fun c e => F a b c e) v) u =
      wordSum (fun c e => wordSum (fun a b => F a b c e) u) v := by
  induction u generalizing F with
  | nil => rfl
  | cons x u ih =>
    rw [wordSum, ih fun a b c e => F (x :: a) b c e, ← wordSum_add]
    rfl

/-- Splitting the left part again is splitting the right part again. -/
theorem wordSum_assoc (F : List E → List E → List E → M) (w : List E) :
    wordSum (fun u c => wordSum (fun a b => F a b c) u) w =
      wordSum (fun a v => wordSum (fun b c => F a b c) v) w := by
  induction w generalizing F with
  | nil => rfl
  | cons x w ih =>
    simp only [wordSum, wordSum_add, ih fun a b c => F (x :: a) b c, add_assoc]

/-- A word splits before or after a given letter. -/
theorem wordSum_cons_middle (F : List E → List E → M) (h : E) (u v : List E) :
    wordSum F (u ++ h :: v) = wordSum (fun a b => F a (b ++ h :: v)) u +
      wordSum (fun a b => F (u ++ h :: a) b) v := by
  induction u generalizing F with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append, wordSum, ih fun a b => F (x :: a) b, add_assoc]

open Classical in
/-- A concatenation splits in the first word, or properly in the second. -/
theorem wordSum_append (F : List E → List E → M) (u v : List E) :
    wordSum F (u ++ v) = wordSum (fun a b => F a (b ++ v)) u +
      wordSum (fun a b => if a = [] then 0 else F (u ++ a) b) v := by
  cases v with
  | nil => simp [wordSum]
  | cons h v => simp [wordSum_cons_middle, wordSum]

open Classical in
/-- Only the split with nothing on the left. -/
theorem wordSum_ite_nil (F : List E → M) (w : List E) :
    wordSum (fun a b => if a = [] then F b else 0) w = F w := by
  cases w with
  | nil => simp [wordSum]
  | cons x w => simp [wordSum, wordSum_zero]

theorem wordSum_eq_sum_range (F : List E → List E → M) (w : List E) :
    wordSum F w =
      ((List.range (w.length + 1)).map fun i => F (w.take i) (w.drop i)).sum := by
  induction w generalizing F with
  | nil => simp [wordSum]
  | cons x w ih =>
    rw [wordSum, ih, List.length_cons, List.range_succ_eq_map (n := w.length + 1), List.map_cons,
      List.sum_cons, List.map_map]
    rfl

/-- A sum over the cuts of a word. -/
theorem sum_map_cuts (F : List E → List E → List E → M) (w : List E) :
    ((cuts w).map fun t => F t.1 t.2.1 t.2.2).sum = cutSum F w := by
  rw [cutSum, wordSum_eq_sum_range, cuts, List.map_flatMap, List.flatMap,
    List.sum_flatten, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  rw [Function.comp_apply, wordSum_eq_sum_range, List.map_map, List.length_drop,
    Nat.sub_add_comm (Nat.le_of_lt_succ (List.mem_range.1 hi))]
  exact congrArg List.sum (List.map_congr_left fun j _ => by simp [List.drop_drop])

/-- A word `P ++ h :: R` is cut with the letter `h` in the last, middle or first piece. -/
theorem cutSum_cons_middle (F : List E → List E → List E → M) (h : E) (u v : List E) :
    cutSum F (u ++ h :: v) =
      cutSum (fun a b c => F a b (c ++ h :: v)) u +
      wordSum (fun a b => wordSum (fun e f => F a (b ++ h :: e) f) v) u +
      cutSum (fun a b c => F (u ++ h :: a) b c) v := by
  simp only [cutSum, wordSum_cons_middle, wordSum_add]

open Classical in
/-- The signed sum over filtered cuts as a sum over all cuts. -/
theorem signedSum_filterMap_cuts {K : Type*} [CommRing K] {M : Type w} [AddCommGroup M]
    [Module K M] {Y : Type*} (g : Y → M) (c : List E → List E → List E → Prop)
    [∀ P B R, Decidable (c P B R)] (t : List E → List E → List E → ℤ × Y) (w : List E) :
    signedSum K g ((cuts w).filterMap fun x =>
        if c x.1 x.2.1 x.2.2 then some (t x.1 x.2.1 x.2.2) else none) =
      cutSum (fun P B R =>
        if c P B R then (((t P B R).1.negOnePow : ℤ) : K) • g (t P B R).2 else 0) w := by
  rw [← sum_map_cuts]
  induction cuts w with
  | nil => simp
  | cons x l ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    split_ifs <;> simp

/-- The sum over the ways to write a word as five pieces. -/
def fiveSum (F : List E → List E → List E → List E → List E → M) (w : List E) : M :=
  wordSum (fun a x => wordSum (fun b y => cutSum (fun c e f => F a b c e f) y) x) w

/-- Cutting the first piece of a cut again gives five pieces. -/
theorem cutSum_cutSum_left (F : List E → List E → List E → List E → List E → M) (w : List E) :
    cutSum (fun P B R => cutSum (fun a b c => F a b c B R) P) w = fiveSum F w := by
  simp only [cutSum, fiveSum]
  rw [wordSum_congr fun P x _ => wordSum_comm (fun B R a y =>
      wordSum (fun b c => F a b c B R) y) x P, wordSum_assoc]
  refine wordSum_congr fun a z _ => ?_
  rw [wordSum_congr fun y x _ => wordSum_comm (fun B R b c => F a b c B R) x y, wordSum_assoc]

/-- Cutting the outer pieces of a cut in two gives five pieces. -/
theorem cutSum_wordSum_wordSum (F : List E → List E → List E → List E → List E → M)
    (w : List E) :
    cutSum (fun P B R => wordSum (fun a b => wordSum (fun e f => F a b B e f) R) P) w =
      fiveSum F w := by
  simp only [cutSum, fiveSum]
  rw [wordSum_congr fun P x _ => wordSum_comm (fun B R a b =>
      wordSum (fun e f => F a b B e f) R) x P, wordSum_assoc]

/-- Cutting the middle piece of a cut again gives five pieces. -/
theorem cutSum_cutSum_middle (F : List E → List E → List E → List E → List E → M) (w : List E) :
    cutSum (fun a C f => cutSum (fun b c e => F a b c e f) C) w = fiveSum F w := by
  simp only [cutSum, fiveSum]
  refine wordSum_congr fun a x _ => ?_
  rw [wordSum_assoc]
  refine wordSum_congr fun b z _ => ?_
  rw [wordSum_assoc]

open Classical in
/-- Cutting the middle piece in two gives the five pieces whose second is empty. -/
theorem cutSum_wordSum_middle (F : List E → List E → List E → List E → M) (w : List E) :
    cutSum (fun a C f => wordSum (fun c e => F a c e f) C) w =
      fiveSum (fun a b c e f => if b = [] then F a c e f else 0) w := by
  simp only [cutSum, fiveSum]
  refine wordSum_congr fun a x _ => ?_
  rw [wordSum_assoc,
    wordSum_congr fun b y _ => show (wordSum (fun c z => wordSum (fun e f =>
      if b = [] then F a c e f else 0) z) y) = if b = [] then
        wordSum (fun c z => wordSum (fun e f => F a c e f) z) y else 0 by
      split_ifs <;> simp [wordSum_zero],
    wordSum_ite_nil fun y => wordSum (fun c z => wordSum (fun e f => F a c e f) z) y]

theorem wordSum_map {E' : Type*} (F : List E' → List E' → M) (f : E → E') (w : List E) :
    wordSum F (w.map f) = wordSum (fun a b => F (a.map f) (b.map f)) w := by
  induction w generalizing F with
  | nil => rfl
  | cons x w ih => simp only [List.map_cons, wordSum, ih fun a b => F (f x :: a) b]; rfl

theorem cutSum_map {E' : Type*} (F : List E' → List E' → List E' → M) (f : E → E') (w : List E) :
    cutSum F (w.map f) = cutSum (fun a b c => F (a.map f) (b.map f) (c.map f)) w := by
  simp only [cutSum, wordSum_map]

theorem cutSum_congr {F G : List E → List E → List E → M} {w : List E}
    (h : ∀ a b c, a ++ (b ++ c) = w → F a b c = G a b c) : cutSum F w = cutSum G w :=
  wordSum_congr fun a _ hx => wordSum_congr fun b c hc => h a b c (by rw [hc, hx])

theorem cutSum_add (F G : List E → List E → List E → M) (w : List E) :
    cutSum (fun a b c => F a b c + G a b c) w = cutSum F w + cutSum G w := by
  simp only [cutSum, wordSum_add]

theorem fiveSum_add (F G : List E → List E → List E → List E → List E → M) (w : List E) :
    fiveSum (fun a b c e f => F a b c e f + G a b c e f) w = fiveSum F w + fiveSum G w := by
  simp only [fiveSum, cutSum_add, wordSum_add]

open Classical in
/-- Cutting the last piece in two gives the five pieces whose third is empty. -/
theorem cutSum_wordSum_right (F : List E → List E → List E → List E → M) (w : List E) :
    cutSum (fun a b y => wordSum (fun e f => F a b e f) y) w =
      fiveSum (fun a b c e f => if c = [] then F a b e f else 0) w := by
  refine cutSum_congr fun a b y _ => ?_
  rw [cutSum, wordSum_congr fun c z _ => show (wordSum (fun e f =>
    if c = [] then F a b e f else 0) z) = if c = [] then wordSum (fun e f => F a b e f) z else 0 by
      split_ifs <;> simp [wordSum_zero],
    wordSum_ite_nil fun z => wordSum (fun e f => F a b e f) z]

open Classical in
/-- Cutting the first piece in two gives the five pieces whose fourth is empty. -/
theorem cutSum_wordSum_left (F : List E → List E → List E → List E → M) (w : List E) :
    cutSum (fun P B R => wordSum (fun a b => F a b B R) P) w =
      fiveSum (fun a b c e f => if e = [] then F a b c f else 0) w := by
  rw [← cutSum_wordSum_wordSum]
  exact cutSum_congr fun P B R _ => wordSum_congr fun a b _ =>
    (wordSum_ite_nil (fun f => F a b B f) R).symm

/-- A sum over five pieces vanishes when every term does. -/
theorem fiveSum_eq_zero {F : List E → List E → List E → List E → List E → M} {w : List E}
    (h : ∀ a b c e f, a ++ (b ++ (c ++ (e ++ f))) = w → F a b c e f = 0) : fiveSum F w = 0 := by
  rw [fiveSum, ← wordSum_zero w]
  refine wordSum_congr fun a x hx => ?_
  rw [← wordSum_zero x]
  refine wordSum_congr fun b y hy => ?_
  rw [cutSum, ← wordSum_zero y]
  refine wordSum_congr fun c z hz => ?_
  rw [← wordSum_zero z]
  exact wordSum_congr fun e f hf => h a b c e f (by rw [hf, hz, hy, hx])

end ChainFactorization
