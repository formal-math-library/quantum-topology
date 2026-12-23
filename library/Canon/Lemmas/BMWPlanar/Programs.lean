/-
Programs: the words of slices of BMW made of placed boxes, cup–caps, and caps and cups at the
far right.
-/
import Canon.Lemmas.PlanarAlgebra.Isotopy
import Canon.PlanarAlgebra.BMW

/-!
# Programs of placed boxes, cup–caps and far-right caps and cups

Every list of slices with the labels of BMW is isotopic to a *program*: a list of letters, each
of which is a box placed on two neighbouring strings, a cup above a cap on two neighbouring
strings, a cap on the right of all strings or a cup joining the last two strings.  A cap at any
place is the cap at the far right followed by cup–caps that lead it to its place by zigzags, and
likewise for cups.

A program between equal numbers of end points that has a far-right cap contains a far-right cap
and a far-right cup with only placed boxes and cup–caps between them, in one of the two orders.
A cup followed by a cap is a cup–cap below the letters between them; this removes one cap.

## Main definitions

* `PlanarAlgebraB.BMW.Letter`, `PlanarAlgebraB.BMW.progWord`, `PlanarAlgebraB.BMW.ProgOk`: letters,
  the slices of a program and the programs that fit between given numbers of end points.

## Main results

* `PlanarAlgebraB.BMW.exists_program`: every list of slices is isotopic to a program.
* `PlanarAlgebraB.BMW.exists_peak_or_valley`: the cap and the cup with plain letters between.
* `PlanarAlgebraB.BMW.exists_isotopic_of_valley`: a cup followed by a cap is removed.
-/

namespace PlanarAlgebraB

namespace BMW

theorem shade_false_eq_false_iff : ∀ i : ℕ, shade false i = false ↔ i % 2 = 0
  | 0 => by simp [shade]
  | 1 => by simp [shade]
  | i + 2 => by rw [shade_add_two, shade_false_eq_false_iff i]; omega

/-- The letters of programs: a box placed on the strings `i` and `i + 1`, the cup above the cap
on the strings `j` and `j + 1`, the cap on the right of all strings and the cup that joins the
last two strings. -/
inductive Letter : Type
  | box (l : Label 2) (i : ℕ)
  | e (j : ℕ)
  | cap
  | cup
  deriving DecidableEq

namespace Letter

/-- The slices of a letter below `c` end points. -/
def word (c : ℕ) : Letter → List (Slice Label)
  | box l i => placeWord l i
  | e j => [Slice.cup j, Slice.cap j]
  | cap => [Slice.cap c]
  | cup => [Slice.cup (c - 2)]

/-- The number of end points below a letter that has `c` end points above it. -/
def next (c : ℕ) : Letter → ℕ
  | box _ _ => c
  | e _ => c
  | cap => c + 2
  | cup => c - 2

/-- A letter fits below `c` end points if its strings are among them. -/
def Fits (c : ℕ) : Letter → Prop
  | box _ i => i + 2 ≤ c
  | e j => j + 2 ≤ c
  | cap => True
  | cup => 2 ≤ c

/-- The plain letters: placed boxes and cup–caps. -/
def IsPlain : Letter → Prop
  | box _ _ => True
  | e _ => True
  | cap => False
  | cup => False

theorem Fits.valid {c : ℕ} {l : Letter} (h : l.Fits c) : Valid false c (l.word c) (l.next c) := by
  cases l with
  | box l i =>
    have h' : i + 2 ≤ c := h
    show Valid false c (placeWord l i) c
    unfold placeWord
    split_ifs with hi
    · refine ⟨⟨h', (shade_false_eq_false_iff i).2 hi⟩, ?_⟩
      show c - 2 + 2 = c
      omega
    · refine ⟨h', ⟨?_, (shade_false_eq_false_iff (i + 1)).2 (by omega)⟩, ?_, ?_⟩
      · show i + 1 + 2 ≤ c - 0 + 2
        omega
      · show i + 2 ≤ c - 0 + 2 - 2 + 2
        omega
      · show c - 0 + 2 - 2 + 2 - 2 + 0 = c
        omega
  | e j => exact valid_cup_cap false h
  | cap => exact ⟨Nat.le_refl c, rfl⟩
  | cup =>
    have h' : 2 ≤ c := h
    refine ⟨?_, rfl⟩
    show c - 2 + 2 ≤ c
    omega

theorem isPlain_of_ne {l : Letter} (h₁ : l ≠ cap) (h₂ : l ≠ cup) : l.IsPlain := by
  cases l with
  | box l i => trivial
  | e j => trivial
  | cap => exact h₁ rfl
  | cup => exact h₂ rfl

theorem IsPlain.next_eq {l : Letter} (h : l.IsPlain) (c : ℕ) : l.next c = c := by
  cases l with
  | box l i => rfl
  | e j => rfl
  | cap => exact h.elim
  | cup => exact h.elim

theorem IsPlain.word_eq {l : Letter} (h : l.IsPlain) (c c' : ℕ) : l.word c = l.word c' := by
  cases l with
  | box l i => rfl
  | e j => rfl
  | cap => exact h.elim
  | cup => exact h.elim

theorem IsPlain.fits_mono {l : Letter} (h : l.IsPlain) {c c' : ℕ} (hc : c ≤ c')
    (hl : l.Fits c) : l.Fits c' := by
  cases l with
  | box l i => exact Nat.le_trans hl hc
  | e j => exact Nat.le_trans hl hc
  | cap => exact h.elim
  | cup => exact h.elim

end Letter

/-- The slices of a program that starts below `c` end points. -/
def progWord : ℕ → List Letter → List (Slice Label)
  | _, [] => []
  | c, l :: p => l.word c ++ progWord (l.next c) p

/-- `ProgOk a p b`: the letters of the program `p` fit one below the other, starting from `a` end
points and ending with `b`. -/
def ProgOk : ℕ → List Letter → ℕ → Prop
  | c, [], b => c = b
  | c, l :: p, b => l.Fits c ∧ ProgOk (l.next c) p b

theorem ProgOk.valid {p : List Letter} : ∀ {a b : ℕ}, ProgOk a p b →
    Valid false a (progWord a p) b := by
  induction p with
  | nil => exact fun h => h
  | cons l p ih => exact fun h => h.1.valid.append (ih h.2)

theorem ProgOk.append {p q : List Letter} : ∀ {a c b : ℕ}, ProgOk a p c → ProgOk c q b →
    ProgOk a (p ++ q) b := by
  induction p with
  | nil =>
    intro a c b hp hq
    have e : a = c := hp
    subst e
    exact hq
  | cons l p ih => exact fun hp hq => ⟨hp.1, ih hp.2 hq⟩

theorem ProgOk.of_append {p q : List Letter} : ∀ {a b : ℕ}, ProgOk a (p ++ q) b →
    ∃ c, ProgOk a p c ∧ ProgOk c q b := by
  induction p with
  | nil => exact fun {a b} h => ⟨a, rfl, h⟩
  | cons l p ih =>
    intro a b h
    obtain ⟨c, hp, hq⟩ := ih h.2
    exact ⟨c, ⟨h.1, hp⟩, hq⟩

theorem progWord_append {p : List Letter} (q : List Letter) : ∀ {a c : ℕ}, ProgOk a p c →
    progWord a (p ++ q) = progWord a p ++ progWord c q := by
  induction p with
  | nil =>
    intro a c hp
    have e : a = c := hp
    subst e
    rfl
  | cons l p ih =>
    intro a c hp
    show l.word a ++ progWord (l.next a) (p ++ q) = l.word a ++ progWord (l.next a) p ++ _
    rw [ih hp.2, List.append_assoc]

theorem progWord_eq_of_isPlain {p : List Letter} (hp : ∀ l ∈ p, l.IsPlain) (c c' : ℕ) :
    progWord c p = progWord c' p := by
  induction p generalizing c c' with
  | nil => rfl
  | cons l p ih =>
    have hl := hp l List.mem_cons_self
    show l.word c ++ progWord (l.next c) p = l.word c' ++ progWord (l.next c') p
    rw [hl.word_eq c c', ih (fun l' h => hp l' (List.mem_cons_of_mem _ h)) (l.next c) (l.next c')]

theorem ProgOk.eq_of_isPlain {p : List Letter} (hp : ∀ l ∈ p, l.IsPlain) :
    ∀ {a b : ℕ}, ProgOk a p b → b = a := by
  induction p with
  | nil => exact fun h => h.symm
  | cons l p ih =>
    intro a b h
    have hl := hp l List.mem_cons_self
    have := ih (fun l' h => hp l' (List.mem_cons_of_mem _ h)) h.2
    rw [this, hl.next_eq]

theorem ProgOk.mono_of_isPlain {p : List Letter} (hp : ∀ l ∈ p, l.IsPlain) {c c' : ℕ}
    (hc : c ≤ c') (h : ProgOk c p c) : ProgOk c' p c' := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    have hl := hp l List.mem_cons_self
    have h2 : ProgOk (l.next c) p c := h.2
    rw [hl.next_eq] at h2
    refine ⟨hl.fits_mono hc h.1, ?_⟩
    rw [hl.next_eq]
    exact ih (fun l' h => hp l' (List.mem_cons_of_mem _ h)) h2

/-! ### Every list of slices is isotopic to a program -/

/-- The cup–caps at the places `i + k - 1`, …, `i`. -/
def eDown (i : ℕ) : ℕ → List Letter
  | 0 => []
  | k + 1 => Letter.e (i + k) :: eDown i k

/-- The cup–caps at the places `i`, …, `i + k - 1`. -/
def eUp (i : ℕ) : ℕ → List Letter
  | 0 => []
  | k + 1 => Letter.e i :: eUp (i + 1) k

theorem progOk_eDown (i k : ℕ) {c : ℕ} (h : i + k + 1 ≤ c) : ProgOk c (eDown i k) c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ⟨?_, ih (by omega)⟩
    show i + k + 2 ≤ c
    omega

theorem progOk_eUp (i k : ℕ) {c : ℕ} (h : i + k + 1 ≤ c) : ProgOk c (eUp i k) c := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    refine ⟨?_, ih (i + 1) (by omega)⟩
    show i + 2 ≤ c
    omega

/-- A cap is the cap further right followed by cup–caps: zigzags lead it to its place. -/
theorem isotopic_cap_eDown (i k c : ℕ) {a b : ℕ}
    (hv : Valid false a (Slice.cap (i + k) :: progWord c (eDown i k)) b) :
    IsotopicB false a b (Slice.cap (i + k) :: progWord c (eDown i k)) [Slice.cap i] := by
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    have e : Slice.cap (i + (k + 1)) :: progWord c (eDown i (k + 1)) =
        [] ++ [Slice.cap (i + k + 1), Slice.cup (i + k)] ++
          (Slice.cap (i + k) :: progWord c (eDown i k)) := rfl
    rw [e] at hv ⊢
    have h₁ := IsotopicB.of_snake ⟨i + k, Or.inr rfl⟩ hv
    exact Relation.EqvGen.trans _ _ _ h₁ (ih ((IsotopicB.valid_iff h₁).1 hv))

/-- A cup is cup–caps followed by the cup further right: zigzags lead it to its place. -/
theorem isotopic_eUp_cup (i k c : ℕ) {a b : ℕ}
    (hv : Valid false a (progWord c (eUp i k) ++ [Slice.cup (i + k)]) b) :
    IsotopicB false a b (progWord c (eUp i k) ++ [Slice.cup (i + k)]) [Slice.cup i] := by
  induction k generalizing i a with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    have e : progWord c (eUp i (k + 1)) ++ [Slice.cup (i + (k + 1))] =
        [Slice.cup i, Slice.cap i] ++ (progWord c (eUp (i + 1) k) ++ [Slice.cup (i + 1 + k)]) := by
      show Slice.cup i :: Slice.cap i :: (progWord c (eUp (i + 1) k) ++ [Slice.cup (i + (k + 1))]) =
        _
      rw [Nat.add_right_comm i 1 k, Nat.add_assoc i k 1]
      rfl
    rw [e] at hv ⊢
    obtain ⟨c', hu, hr⟩ := hv.of_append
    have h₁ := IsotopicB.append_left hu (ih (i + 1) hr)
    have hv₁ := (IsotopicB.valid_iff h₁).1 hv
    have e' : [Slice.cup i, Slice.cap i] ++ [Slice.cup (i + 1)] =
        [(Slice.cup i : Slice Label)] ++ [Slice.cap i, Slice.cup (i + 1)] ++ [] := rfl
    rw [e'] at h₁ hv₁
    exact Relation.EqvGen.trans _ _ _ h₁ (IsotopicB.of_snake ⟨i, Or.inl rfl⟩ hv₁)

/-- Every slice is isotopic to a program. -/
theorem exists_program_slice {a : ℕ} {g : Slice Label} (hg : g.Fits false a) :
    ∃ q : List Letter, ProgOk a q (a - g.top + g.bot) ∧
      IsotopicB false a (a - g.top + g.bot) (progWord a q) [g] := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · -- a cup
    have hi : i + 2 ≤ a := hg
    have hok : ProgOk a (eUp i (a - 2 - i) ++ [Letter.cup]) (a - 2 + 0) :=
      (progOk_eUp i (a - 2 - i) (by omega)).append ⟨by show 2 ≤ a; omega, rfl⟩
    refine ⟨_, hok, ?_⟩
    have hv := hok.valid
    rw [progWord_append _ (progOk_eUp i (a - 2 - i) (by omega))] at hv ⊢
    have e : progWord a [Letter.cup] = [Slice.cup (i + (a - 2 - i))] := by
      show [Slice.cup (a - 2)] = _
      rw [show i + (a - 2 - i) = a - 2 by omega]
    rw [e] at hv ⊢
    exact isotopic_eUp_cup i (a - 2 - i) a hv
  · -- a cap
    have hi : i ≤ a := hg
    have hok : ProgOk a (Letter.cap :: eDown i (a - i)) (a - 0 + 2) :=
      ⟨trivial, progOk_eDown i (a - i) (by show i + (a - i) + 1 ≤ a + 2; omega)⟩
    refine ⟨_, hok, ?_⟩
    have hv := hok.valid
    have e : progWord a (Letter.cap :: eDown i (a - i)) =
        Slice.cap (i + (a - i)) :: progWord (a + 2) (eDown i (a - i)) := by
      show Slice.cap a :: progWord (a + 2) (eDown i (a - i)) = _
      rw [show i + (a - i) = a by omega]
    rw [e] at hv ⊢
    exact isotopic_cap_eDown i (a - i) (a + 2) hv
  · -- a box
    cases x with
    | R =>
      have hi : i + 2 ≤ a ∧ shade false i = false := hg
      refine ⟨[Letter.box Label.R i], ⟨hi.1, ?_⟩, ?_⟩
      · show a = a - 2 + 2
        omega
      · have e : progWord a [Letter.box Label.R i] = [(i, Sum.inr ⟨2, Label.R⟩)] := by
          show placeWord Label.R i ++ [] = _
          rw [List.append_nil, placeWord, if_pos ((shade_false_eq_false_iff i).1 hi.2)]
          rfl
        rw [e]
        exact Relation.EqvGen.refl _
    | Q =>
      have hi : i + 2 ≤ a ∧ shade false i = false := hg
      refine ⟨[Letter.box Label.Q i], ⟨hi.1, ?_⟩, ?_⟩
      · show a = a - 2 + 2
        omega
      · have e : progWord a [Letter.box Label.Q i] = [(i, Sum.inr ⟨2, Label.Q⟩)] := by
          show placeWord Label.Q i ++ [] = _
          rw [List.append_nil, placeWord, if_pos ((shade_false_eq_false_iff i).1 hi.2)]
          rfl
        rw [e]
        exact Relation.EqvGen.refl _

/-- Every list of slices is isotopic to a program. -/
theorem exists_program {w : List (Slice Label)} : ∀ {a b : ℕ}, Valid false a w b →
    ∃ p : List Letter, ProgOk a p b ∧ IsotopicB false a b (progWord a p) w := by
  induction w with
  | nil => exact fun {a b} h => ⟨[], h, Relation.EqvGen.refl _⟩
  | cons g w ih =>
    intro a b h
    obtain ⟨hg, hw⟩ := h
    obtain ⟨p, hp, hpw⟩ := ih hw
    obtain ⟨q, hq, hqg⟩ := exists_program_slice hg
    refine ⟨q ++ p, hq.append hp, ?_⟩
    rw [progWord_append p hq]
    have hgv : Valid false a [g] (a - g.top + g.bot) := ⟨hg, rfl⟩
    exact Relation.EqvGen.trans _ _ _ (IsotopicB.append_right hqg hp.valid)
      (IsotopicB.append_left hgv hpw)

/-! ### Peaks and valleys -/

/-- The number of far-right caps of a program. -/
def capCount (p : List Letter) : ℕ :=
  p.count Letter.cap

theorem capCount_eq_zero_of_isPlain {p : List Letter} (hp : ∀ l ∈ p, l.IsPlain) :
    capCount p = 0 :=
  List.count_eq_zero.2 fun h => hp _ h

/-- In a program the far-right caps and cups account for the change of the number of end
points. -/
theorem ProgOk.add_count {p : List Letter} : ∀ {a b : ℕ}, ProgOk a p b →
    b + 2 * p.count Letter.cup = a + 2 * p.count Letter.cap := by
  induction p with
  | nil =>
    intro a b h
    have e : a = b := h
    simp [e]
  | cons l p ih =>
    intro a b h
    have := ih h.2
    cases l with
    | box l i =>
      have e : (Letter.box l i).next a = a := rfl
      rw [e] at this
      simpa using this
    | e j =>
      have e : (Letter.e j).next a = a := rfl
      rw [e] at this
      simpa using this
    | cap =>
      have e : Letter.cap.next a = a + 2 := rfl
      rw [e] at this
      simp only [List.count_cons_self, List.count_cons_of_ne (a := Letter.cup) (b := Letter.cap)
        (by decide)]
      omega
    | cup =>
      have e : Letter.cup.next a = a - 2 := rfl
      have h2 : 2 ≤ a := h.1
      rw [e] at this
      simp only [List.count_cons_self, List.count_cons_of_ne (a := Letter.cap) (b := Letter.cup)
        (by decide)]
      omega

/-- A list of letters has a far-right cap and a far-right cup with only plain letters between
them, in one of the two orders, or it has no far-right cap, or no far-right cup. -/
theorem exists_peak_or_valley_or (p : List Letter) :
    (∃ u y v : List Letter, (∀ l ∈ y, l.IsPlain) ∧
      (p = u ++ Letter.cap :: (y ++ Letter.cup :: v) ∨
        p = u ++ Letter.cup :: (y ++ Letter.cap :: v))) ∨
      Letter.cap ∉ p ∨ Letter.cup ∉ p := by
  induction p with
  | nil => exact Or.inr (Or.inl List.not_mem_nil)
  | cons l p ih =>
    rcases ih with ⟨u, y, v, hy, h | h⟩ | h | h
    · exact Or.inl ⟨l :: u, y, v, hy, Or.inl (by rw [h]; rfl)⟩
    · exact Or.inl ⟨l :: u, y, v, hy, Or.inr (by rw [h]; rfl)⟩
    · -- no cap in the tail
      by_cases hl : l = Letter.cap
      · subst hl
        by_cases hc : Letter.cup ∈ p
        · obtain ⟨y, v, rfl, hy⟩ := List.eq_append_cons_of_mem hc
          refine Or.inl ⟨[], y, v, fun l' hl' => Letter.isPlain_of_ne ?_ ?_, Or.inl rfl⟩
          · rintro rfl
            exact h (List.mem_append_left _ hl')
          · rintro rfl
            exact hy hl'
        · exact Or.inr (Or.inr fun h' => hc ((List.mem_cons.1 h').resolve_left (by decide)))
      · exact Or.inr (Or.inl fun h' => h ((List.mem_cons.1 h').resolve_left (Ne.symm hl)))
    · -- no cup in the tail
      by_cases hl : l = Letter.cup
      · subst hl
        by_cases hc : Letter.cap ∈ p
        · obtain ⟨y, v, rfl, hy⟩ := List.eq_append_cons_of_mem hc
          refine Or.inl ⟨[], y, v, fun l' hl' => Letter.isPlain_of_ne ?_ ?_, Or.inr rfl⟩
          · rintro rfl
            exact hy hl'
          · rintro rfl
            exact h (List.mem_append_left _ hl')
        · exact Or.inr (Or.inl fun h' => hc ((List.mem_cons.1 h').resolve_left (by decide)))
      · exact Or.inr (Or.inr fun h' => h ((List.mem_cons.1 h').resolve_left (Ne.symm hl)))

/-- A program between equal numbers of end points that has a far-right cap contains a far-right
cap and a far-right cup with only plain letters between them, in one of the two orders. -/
theorem exists_peak_or_valley {n : ℕ} {p : List Letter} (hp : ProgOk n p n)
    (hcap : 0 < capCount p) :
    ∃ u y v : List Letter, (∀ l ∈ y, l.IsPlain) ∧
      (p = u ++ Letter.cap :: (y ++ Letter.cup :: v) ∨
        p = u ++ Letter.cup :: (y ++ Letter.cap :: v)) := by
  rcases exists_peak_or_valley_or p with h | h | h
  · exact h
  · exact absurd (List.count_pos_iff.1 hcap) h
  · have := hp.add_count
    rw [List.count_eq_zero.2 h] at this
    have hc : 0 < p.count Letter.cap := hcap
    omega

/-- A far-right cup followed, after plain letters, by a far-right cap: the program is isotopic
to one with one far-right cap less, in which the plain letters are followed by a cup–cap. -/
theorem exists_isotopic_of_valley {n m : ℕ} {u y v : List Letter} (hy : ∀ l ∈ y, l.IsPlain)
    (hp : ProgOk n (u ++ Letter.cup :: (y ++ Letter.cap :: v)) m) :
    ∃ q : List Letter, ProgOk n q m ∧
      capCount q + 1 = capCount (u ++ Letter.cup :: (y ++ Letter.cap :: v)) ∧
      IsotopicB false n m (progWord n q)
        (progWord n (u ++ Letter.cup :: (y ++ Letter.cap :: v))) := by
  obtain ⟨c, hu, hc2, hr⟩ := hp.of_append
  have hc2' : 2 ≤ c := hc2
  have hr' : ProgOk (c - 2) (y ++ Letter.cap :: v) m := hr
  obtain ⟨c', hy', hv⟩ := hr'.of_append
  have ec : c' = c - 2 := ProgOk.eq_of_isPlain hy hy'
  subst ec
  have hv' : ProgOk (c - 2 + 2) v m := hv.2
  have ecc : c - 2 + 2 = c := by omega
  rw [ecc] at hv'
  have hyc : ProgOk c y c := ProgOk.mono_of_isPlain hy (Nat.sub_le c 2) hy'
  have he : ProgOk c (Letter.e (c - 2) :: v) m := ⟨by show c - 2 + 2 ≤ c; omega, hv'⟩
  refine ⟨u ++ (y ++ Letter.e (c - 2) :: v), hu.append (hyc.append he), ?_, ?_⟩
  · simp only [capCount, List.count_append, List.count_cons_self,
      List.count_cons_of_ne (a := Letter.cap) (b := Letter.cup) (by decide),
      List.count_cons_of_ne (a := Letter.cap) (b := Letter.e (c - 2)) (by simp)]
    omega
  · rw [progWord_append _ hu, progWord_append _ hu, progWord_append _ hyc]
    refine IsotopicB.append_left hu.valid ?_
    have e₁ : progWord c (Letter.e (c - 2) :: v) =
        [Slice.cup (c - 2), Slice.cap (c - 2)] ++ progWord c v := rfl
    have e₂ : progWord c (Letter.cup :: (y ++ Letter.cap :: v)) =
        Slice.cup (c - 2) :: (progWord (c - 2) y ++ [Slice.cap (c - 2)]) ++ progWord c v := by
      show Slice.cup (c - 2) :: progWord (c - 2) (y ++ Letter.cap :: v) = _
      rw [progWord_append _ hy']
      show _ = Slice.cup (c - 2) :: (progWord (c - 2) y ++ [Slice.cap (c - 2)]) ++ progWord c v
      have e₃ : progWord (c - 2) (Letter.cap :: v) = Slice.cap (c - 2) :: progWord c v := by
        show Slice.cap (c - 2) :: progWord (c - 2 + 2) v = _
        rw [ecc]
      rw [e₃]
      simp
    rw [e₁, e₂, ← List.append_assoc, progWord_eq_of_isPlain hy c (c - 2)]
    have hb := IsotopicB.block_cup (s := false) hy'.valid 0
    rw [Nat.add_zero, ecc] at hb
    exact IsotopicB.append_right hb hv'.valid

end BMW

end PlanarAlgebraB
