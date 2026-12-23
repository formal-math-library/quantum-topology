/-
Alternating sums over the resolutions of a marked braid word, letter by letter.
-/
import Canon.Lemmas.Braid.MarkedWord
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Alternating sums over marked braid words, letter by letter

The alternating sum `Braid.MarkedWord.altSum f w` of a function of braid words over the
resolutions of a marked word can be computed one letter at a time: a letter with a sign is moved
into the function, and a letter with a mark replaces the function by the difference of its values
on the two signs of the letter.  For this the sum is taken over the resolutions in which only the
marks of a set `J` may get the inverse of a generator (`Braid.MarkedWord.altSumOn`).

* `Braid.MarkedWord.marks w`: the marks of the letters of `w`, in their order.
* `Braid.MarkedWord.altSumOn_cons_inl`, `Braid.MarkedWord.altSumOn_cons_inr`: the two steps.
* `Braid.MarkedWord.altSum_eq_altSumOn`: the alternating sum is the one for the set of all marks.
* `Braid.MarkedWord.IsMarked.nodup_marks`, `Braid.MarkedWord.IsMarked.toFinset_marks`: in a
  marked word every mark occurs once.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-- The marks of the letters of a marked word, in the order of the letters. -/
def marks (w : MarkedWord n k) : List (Fin k) :=
  w.filterMap fun l => l.2.getRight?

/-- The empty word has no marks. -/
@[simp]
theorem marks_nil : marks ([] : MarkedWord n k) = [] := rfl

/-- A first letter without a mark adds no mark. -/
@[simp]
theorem marks_cons_inl (i : Fin (n - 1)) (b : Bool) (w : MarkedWord n k) :
    marks ((i, Sum.inl b) :: w) = marks w := rfl

/-- A first letter with the mark `j` adds the mark `j` in front. -/
@[simp]
theorem marks_cons_inr (i : Fin (n - 1)) (j : Fin k) (w : MarkedWord n k) :
    marks ((i, Sum.inr j) :: w) = j :: marks w := rfl

/-- The marks of a marked word are the marks of its marked letters. -/
theorem mem_marks {w : MarkedWord n k} {j : Fin k} :
    j ∈ marks w ↔ ∃ l ∈ w, l.2 = Sum.inr j := by
  unfold marks
  rw [List.mem_filterMap]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rcases l with ⟨i, x | x⟩
  · simp
  · simp [eq_comm]

/-- The resolution of the empty word is the empty word. -/
@[simp]
theorem resolve_nil (ε : Fin k → Bool) : resolve ([] : MarkedWord n k) ε = [] := rfl

/-- A resolution keeps a first letter without a mark. -/
@[simp]
theorem resolve_cons_inl (i : Fin (n - 1)) (b : Bool) (w : MarkedWord n k) (ε : Fin k → Bool) :
    resolve ((i, Sum.inl b) :: w) ε = (i, b) :: resolve w ε := rfl

/-- A resolution replaces a first letter with the mark `j` by the crossing with the sign `ε j`. -/
@[simp]
theorem resolve_cons_inr (i : Fin (n - 1)) (j : Fin k) (w : MarkedWord n k) (ε : Fin k → Bool) :
    resolve ((i, Sum.inr j) :: w) ε = (i, ε j) :: resolve w ε := rfl

/-- The resolution of a marked word depends only on the signs of the marks of its letters. -/
theorem resolve_congr {w : MarkedWord n k} {ε ε' : Fin k → Bool}
    (h : ∀ j ∈ marks w, ε j = ε' j) : resolve w ε = resolve w ε' := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨i, b | j⟩
    · rw [resolve_cons_inl, resolve_cons_inl, ih h]
    · rw [resolve_cons_inr, resolve_cons_inr, h j (by simp),
        ih fun j' hj' => h j' (by simp [hj'])]

/-- The alternating sum of the function `f` of braid words over the resolutions of a marked word
in which the marks outside the set `J` get a generator: the resolution in which exactly the marks
of a subset `S` of `J` get the inverse of a generator has the sign `(-1) ^ |S|`. -/
def altSumOn {A : Type*} [AddCommGroup A] (J : Finset (Fin k))
    (f : List (Fin (n - 1) × Bool) → A) (w : MarkedWord n k) : A :=
  ∑ S ∈ J.powerset, (-1 : ℤ) ^ S.card • f (w.resolve fun j => decide (j ∉ S))

variable {A : Type*} [AddCommGroup A]

/-- Without marks to resolve negatively the alternating sum is the value at the top word. -/
theorem altSumOn_empty (f : List (Fin (n - 1) × Bool) → A) (w : MarkedWord n k) :
    altSumOn ∅ f w = f w.top := by
  unfold altSumOn top
  rw [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul]
  simp

/-- A first letter with a sign can be moved into the function. -/
theorem altSumOn_cons_inl (J : Finset (Fin k)) (f : List (Fin (n - 1) × Bool) → A)
    (i : Fin (n - 1)) (b : Bool) (w : MarkedWord n k) :
    altSumOn J f ((i, Sum.inl b) :: w) = altSumOn J (fun u => f ((i, b) :: u)) w := rfl

/-- A first letter with a mark `j` that no other letter carries replaces the function by the
difference of its values on the two signs of the letter. -/
theorem altSumOn_cons_inr {J : Finset (Fin k)} (f : List (Fin (n - 1) × Bool) → A)
    (i : Fin (n - 1)) {j : Fin k} (hJ : j ∉ J) {w : MarkedWord n k} (hw : j ∉ marks w) :
    altSumOn (insert j J) f ((i, Sum.inr j) :: w) =
      altSumOn J (fun u => f ((i, true) :: u) - f ((i, false) :: u)) w := by
  unfold altSumOn
  rw [Finset.sum_powerset_insert hJ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hjS : j ∉ S := fun h => hJ (Finset.mem_powerset.mp hS h)
  rw [Finset.card_insert_of_notMem hjS, pow_succ, mul_neg_one, neg_smul, ← smul_neg, ← smul_add,
    resolve_cons_inr, resolve_cons_inr, ← sub_eq_add_neg]
  have h1 : decide (j ∉ S) = true := by simpa using hjS
  have h2 : decide (j ∉ insert j S) = false := by simp
  have h3 : (w.resolve fun j' => decide (j' ∉ insert j S)) =
      w.resolve fun j' => decide (j' ∉ S) := by
    refine resolve_congr fun j' hj' => ?_
    have hne : j' ≠ j := fun h => hw (h ▸ hj')
    simp [Finset.mem_insert, hne]
  rw [h1, h2, h3]

/-- The alternating sum over all resolutions is the one in which every mark may get the inverse
of a generator. -/
theorem altSum_eq_altSumOn (f : List (Fin (n - 1) × Bool) → A) (w : MarkedWord n k) :
    altSum f w = altSumOn Finset.univ f w := by
  unfold altSum altSumOn
  rw [Finset.powerset_univ]
  let e : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := fun ε => Finset.univ.filter fun j => ε j = false
      invFun := fun S j => decide (j ∉ S)
      left_inv := fun ε => by
        funext j
        cases h : ε j <;> simp [h]
      right_inv := fun S => by
        ext j
        simp }
  refine Fintype.sum_equiv e _ _ fun ε => ?_
  have h : (fun j => decide (j ∉ e ε)) = ε := e.left_inv ε
  rw [h]
  rfl

/-- An additive map commutes with the alternating sums. -/
theorem altSumOn_map {B : Type*} [AddCommGroup B] (φ : A →+ B) (J : Finset (Fin k))
    (f : List (Fin (n - 1) × Bool) → A) (w : MarkedWord n k) :
    altSumOn J (fun u => φ (f u)) w = φ (altSumOn J f w) := by
  unfold altSumOn
  rw [map_sum]
  exact Finset.sum_congr rfl fun S _ => (map_zsmul φ _ _).symm

section Crossed

variable {B : Type*} [Ring B] (c : Fin (n - 1) → Bool → B) (T : Fin (n - 1) → B →+ B)

/-- The value on a marked word of a function of braid words that is built letter by letter, a
letter `(i, b)` multiplying by `c i b` the image under `T i` of the value on the rest: a letter
with a mark contributes the difference `c i true - c i false`. -/
def crossedValue (c : Fin (n - 1) → Bool → B) (T : Fin (n - 1) → B →+ B) (z : B) :
    MarkedWord n k → B
  | [] => z
  | (i, Sum.inl b) :: w => c i b * T i (crossedValue c T z w)
  | (i, Sum.inr _) :: w => (c i true - c i false) * T i (crossedValue c T z w)

variable {c T}

/-- The alternating sum of a function built letter by letter, over the marks of a word in which
no mark occurs twice. -/
theorem altSumOn_eq_crossedValue {f : List (Fin (n - 1) × Bool) → B}
    (hf : ∀ i b u, f ((i, b) :: u) = c i b * T i (f u)) {w : MarkedWord n k}
    (hw : (marks w).Nodup) :
    altSumOn (marks w).toFinset f w = crossedValue c T (f []) w := by
  induction w with
  | nil =>
    rw [marks_nil, List.toFinset_nil, altSumOn_empty]
    rfl
  | cons l w ih =>
    rcases l with ⟨i, b | j⟩
    · rw [marks_cons_inl] at hw ⊢
      rw [altSumOn_cons_inl]
      have h1 : (fun u => f ((i, b) :: u)) =
          fun u => ((AddMonoidHom.mulLeft (c i b)).comp (T i)) (f u) := by
        funext u
        exact hf i b u
      rw [h1, altSumOn_map, ih hw]
      rfl
    · rw [marks_cons_inr] at hw ⊢
      rw [List.nodup_cons] at hw
      rw [List.toFinset_cons, altSumOn_cons_inr f i (by simpa using hw.1) hw.1]
      have h1 : (fun u => f ((i, true) :: u) - f ((i, false) :: u)) =
          fun u => ((AddMonoidHom.mulLeft (c i true - c i false)).comp (T i)) (f u) := by
        funext u
        rw [hf i true u, hf i false u, ← sub_mul]
        rfl
      rw [h1, altSumOn_map, ih hw.2]
      rfl

end Crossed

/-- In a marked word no mark occurs twice. -/
theorem IsMarked.nodup_marks {w : MarkedWord n k} (hw : w.IsMarked) : (marks w).Nodup := by
  have key : ∀ (v : MarkedWord n k),
      (∀ j : Fin k, ∀ l l' : Fin v.length, (v.get l).2 = Sum.inr j → (v.get l').2 = Sum.inr j →
        l = l') → (marks v).Nodup := by
    intro v
    induction v with
    | nil => intro _; exact List.nodup_nil
    | cons a v ih =>
      intro hv
      have hv' : ∀ j : Fin k, ∀ l l' : Fin v.length, (v.get l).2 = Sum.inr j →
          (v.get l').2 = Sum.inr j → l = l' := by
        intro j l l' hl hl'
        have := hv j l.succ l'.succ (by simpa using hl) (by simpa using hl')
        exact Fin.succ_injective _ this
      rcases a with ⟨i, b | j⟩
      · rw [marks_cons_inl]
        exact ih hv'
      · rw [marks_cons_inr, List.nodup_cons]
        refine ⟨fun hj => ?_, ih hv'⟩
        obtain ⟨l, hl, hl2⟩ := mem_marks.mp hj
        obtain ⟨m, rfl⟩ := List.get_of_mem hl
        have := hv j ⟨0, by simp⟩ m.succ rfl (by simpa using hl2)
        exact absurd (congrArg Fin.val this) (by simp)
  refine key w fun j l l' hl hl' => ?_
  obtain ⟨l₀, -, huniq⟩ := hw j
  rw [huniq l hl, huniq l' hl']

/-- In a marked word every mark occurs. -/
theorem IsMarked.toFinset_marks {w : MarkedWord n k} (hw : w.IsMarked) :
    (marks w).toFinset = Finset.univ := by
  ext j
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  obtain ⟨l, hl, -⟩ := hw j
  exact mem_marks.mpr ⟨w.get l, List.get_mem _ _, hl⟩

/-- A marked word with `k` marks has `k` letters with a mark. -/
theorem IsMarked.length_marks {w : MarkedWord n k} (hw : w.IsMarked) : (marks w).length = k := by
  rw [← List.toFinset_card_of_nodup hw.nodup_marks, hw.toFinset_marks, Finset.card_univ,
    Fintype.card_fin]

/-- The alternating sum over the resolutions of a marked word depends only on the values of the
function at the resolutions. -/
theorem altSum_congr {f g : List (Fin (n - 1) × Bool) → A} {w : MarkedWord n k}
    (h : ∀ ε, f (w.resolve ε) = g (w.resolve ε)) : altSum f w = altSum g w := by
  unfold altSum
  exact Finset.sum_congr rfl fun ε _ => by rw [h ε]

/-- An additive map commutes with the alternating sum over the resolutions of a marked word. -/
theorem altSum_map {B : Type*} [AddCommGroup B] (φ : A →+ B)
    (f : List (Fin (n - 1) × Bool) → A) (w : MarkedWord n k) :
    altSum (fun u => φ (f u)) w = φ (altSum f w) := by
  unfold altSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun ε _ => (map_zsmul φ _ _).symm

section CrossedMarked

variable {B : Type*} [Ring B] {c : Fin (n - 1) → Bool → B} {T : Fin (n - 1) → B →+ B}

/-- The alternating sum over the resolutions of a marked word of a function built letter by
letter. -/
theorem IsMarked.altSum_eq_crossedValue {f : List (Fin (n - 1) × Bool) → B}
    (hf : ∀ i b u, f ((i, b) :: u) = c i b * T i (f u)) {w : MarkedWord n k}
    (hw : w.IsMarked) : altSum f w = crossedValue c T (f []) w := by
  rw [altSum_eq_altSumOn, ← hw.toFinset_marks, altSumOn_eq_crossedValue hf hw.nodup_marks]

end CrossedMarked

end MarkedWord

end Braid
