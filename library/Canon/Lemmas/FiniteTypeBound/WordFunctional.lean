/-
Functionals on chord diagrams given by top symbols of the operators of words.
-/
import Canon.Lemmas.FiniteTypeBound.ChordSum
import Canon.Lemmas.ChordDiagram.Deframing

/-!
# The functionals on chord diagrams

The operator of a word of chord ends depends only on the chord diagram of the word and satisfies
the four-term relation, so every functional on operators gives one on the space of chord diagrams
on a circle modulo the four-term relations.

## Main definitions

* `FiniteTypeBound.wordFunctional`: the functional given by a list of indices.
-/

noncomputable section

namespace FiniteTypeBound

open ChordDiagram

variable {α κ ι : Type*}

/-- The chord ends of a word: an occurrence of a letter is marked true when the letter occurs
again later. -/
def sidesOf [DecidableEq α] : List α → List (α × Bool)
  | [] => []
  | a :: l => (a, decide (a ∈ l)) :: sidesOf l

/-- Forgetting the marks gives the word back. -/
theorem sidesOf_map_fst [DecidableEq α] (l : List α) : (sidesOf l).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sidesOf, ih]

/-- The numbers of marked and of unmarked occurrences of a letter. -/
theorem count_sidesOf [DecidableEq α] (l : List α) (a : α) (t : Bool) :
    (sidesOf l).count (a, t) = if t then l.count a - 1 else min 1 (l.count a) := by
  induction l with
  | nil => cases t <;> simp [sidesOf]
  | cons b l ih =>
    rw [sidesOf, List.count_cons, ih, List.count_cons]
    by_cases hb : b = a
    · subst hb
      by_cases hm : b ∈ l
      · have := List.count_pos_iff.mpr hm
        cases t <;> simp [hm]
      · have := List.count_eq_zero.mpr hm
        cases t <;> simp [hm, this]
    · simp [hb]

/-- When every letter occurs twice, the chord ends of the word form a proper word. -/
theorem isProper_sidesOf [DecidableEq α] {l : List α}
    (h : ∀ a, l.countP (fun x => decide (x = a)) = 2) : IsProper (sidesOf l) := by
  rintro ⟨a, t⟩
  rw [count_sidesOf, List.count_eq_countP, show (fun x => x == a) = fun x => decide (x = a) from
    funext fun x => by by_cases hx : x = a <;> simp [hx], h a]
  cases t <;> rfl

/-- Each chord of a proper word of chord ends stands in it twice. -/
theorem IsProper.count_map_fst [Fintype κ] [DecidableEq κ] {h : List (κ × Bool)}
    (hh : IsProper h) (a : κ) : (h.map Prod.fst).count a = 2 := by
  have hperm : h.Perm ((Finset.univ : Finset (κ × Bool)).toList) :=
    (List.perm_ext_iff_of_nodup hh.nodup (Finset.nodup_toList _)).mpr fun x => by
      simpa using List.count_pos_iff.mp (by rw [hh x]; exact Nat.one_pos)
  rw [(hperm.map Prod.fst).count_eq, ← Multiset.coe_count, ← Multiset.map_coe,
    Finset.coe_toList, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  rw [show (Finset.univ : Finset (κ × Bool)).filter (fun x => a = x.1) = {a} ×ˢ Finset.univ by
    ext ⟨c, t⟩; cases t <;> simp [eq_comm]]
  simp

/-- A letter of a word as an element of the set of its letters. -/
def letters (w : List ℕ) : List ↥w.toFinset :=
  w.attach.map fun a => ⟨a.1, List.mem_toFinset.mpr a.2⟩

/-- The letters of a word give the word back. -/
theorem letters_map_val (w : List ℕ) : (letters w).map Subtype.val = w := by
  rw [letters, List.map_map]
  exact w.attach_map_subtype_val

variable [Fintype ι] [DecidableEq ι]

/-- The operator of a word in natural numbers. -/
def wordSum (ι : Type*) [Fintype ι] [DecidableEq ι] (w : List ℕ) :
    Module.End ℚ (MvPolynomial (ι × ι) ℚ) :=
  chordSum (sidesOf (letters w))

variable [Fintype κ] [DecidableEq κ]

/-- The operator of the word of the chord names of a proper word of chord ends is the operator of
that word. -/
theorem wordSum_map {h : List (κ × Bool)} (hh : IsProper h) {ν : κ → ℕ}
    (hν : Function.Injective ν) :
    wordSum ι (h.map fun x => ν x.1) = chordSum h := by
  set w := h.map fun x => ν x.1 with hw
  have hmem : ∀ a, ν a ∈ w.toFinset := fun a => List.mem_toFinset.mpr <| List.mem_map.mpr
    ⟨(a, false), List.count_pos_iff.mp (by rw [hh]; exact Nat.one_pos), rfl⟩
  let e : κ ≃ ↥w.toFinset := Equiv.ofBijective (fun a => ⟨ν a, hmem a⟩)
    ⟨fun a b hab => hν (congrArg Subtype.val hab), fun ⟨y, hy⟩ => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact ⟨x.1, rfl⟩⟩
  have hinj : Function.Injective (Prod.map e (id : Bool → Bool)) :=
    e.injective.prodMap Function.injective_id
  have hnd : (h.map (Prod.map e id)).Nodup := hh.nodup.map hinj
  have hfst : (letters w) = (h.map (Prod.map e id)).map Prod.fst := by
    refine Subtype.val_injective.list_map ?_
    rw [letters_map_val, List.map_map, List.map_map]
    exact hw
  have hp : IsProper (sidesOf (letters w)) := isProper_sidesOf fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [hfst, List.map_map, List.countP_map, ← hh.count_map_fst a, List.count_eq_countP,
      List.countP_map]
    refine List.countP_congr fun x _ => ?_
    simp
  rw [wordSum, chordSum_congr (h' := h.map (Prod.map e id)) hp.nodup hnd
    (by rw [sidesOf_map_fst, hfst]), chordSum_map_equiv]

/-- The value of the functional of a list of indices at the code of a chord diagram. -/
def codeValue (cs : List ι) (w : Fin 1 → List ℕ) : ℚ := topSymbol cs (wordSum ι (w 0))

/-- The chord ends of a word in which every letter occurs twice form a proper word. -/
theorem isProper_sidesOf_letters {l : List ℕ} (hl : ∀ a ∈ l, l.count a = 2) :
    IsProper (sidesOf (letters l)) :=
  isProper_sidesOf fun a => by
    refine Eq.trans ?_ (hl _ (List.mem_toFinset.mp a.2))
    conv_rhs => arg 2; rw [← letters_map_val l]
    rw [List.count_eq_countP, List.countP_map]
    refine List.countP_congr fun x _ => ?_
    simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_iff]
    exact Subtype.ext_iff

variable [Nonempty ι]

/-- The value at a code does not change when the code is rotated. -/
theorem codeValue_rotate (cs : List ι) (w : Fin 1 → List ℕ) (r : Fin 1 → ℕ) (hw : IsCode w) :
    codeValue cs (fun c => (w c).rotate (r c)) = codeValue cs w := by
  have hh : IsProper (sidesOf (letters (w 0))) :=
    isProper_sidesOf_letters (isCode_one_iff.mp hw)
  have e : (sidesOf (letters (w 0))).map (fun x => (x.1 : ℕ)) = w 0 := by
    conv_rhs => rw [← letters_map_val (w 0), ← sidesOf_map_fst (letters (w 0)), List.map_map]
    rfl
  have h₁ := wordSum_map (ι := ι) (hh.perm (List.rotate_perm _ (r 0)).symm) Subtype.val_injective
  rw [List.map_rotate, e] at h₁
  rw [codeValue, h₁, chordSum_rotate hh]
  rfl

omit [Nonempty ι] in
/-- The value at a code does not change when its letters are renamed injectively. -/
theorem codeValue_map (cs : List ι) (w : Fin 1 → List ℕ) (g : ℕ → ℕ) (hw : IsCode w)
    (hg : ∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) :
    codeValue cs (fun c => (w c).map g) = codeValue cs w := by
  have hh : IsProper (sidesOf (letters (w 0))) :=
    isProper_sidesOf_letters (isCode_one_iff.mp hw)
  have hinj : Function.Injective fun a : ↥(w 0).toFinset => g a := fun a b hab =>
    Subtype.ext (hg _ (mem_flat.mpr ⟨0, List.mem_toFinset.mp a.2⟩) _
      (mem_flat.mpr ⟨0, List.mem_toFinset.mp b.2⟩) hab)
  have e : (sidesOf (letters (w 0))).map (fun x => g (x.1 : ℕ)) = (w 0).map g := by
    conv_rhs => rw [← letters_map_val (w 0), ← sidesOf_map_fst (letters (w 0)), List.map_map,
      List.map_map]
    rfl
  rw [codeValue, ← e, wordSum_map hh hinj]
  rfl

/-- The four-term relation for the words of the chord names of a proper word of chord ends. -/
theorem wordSum_fourTerm_names {P Q R : List (κ × Bool)} {x : κ × Bool} {a : κ} {s t : Bool}
    (hp : IsProper (P ++ x :: (a, s) :: (Q ++ (a, t) :: R))) (hx : x.1 ≠ a) {ν : κ → ℕ}
    (hν : Function.Injective ν) :
    wordSum ι ((P ++ x :: (a, s) :: (Q ++ (a, t) :: R)).map fun z => ν z.1)
      - wordSum ι ((P ++ (a, s) :: x :: (Q ++ (a, t) :: R)).map fun z => ν z.1)
      + wordSum ι ((P ++ (a, s) :: (Q ++ x :: (a, t) :: R)).map fun z => ν z.1)
      - wordSum ι ((P ++ (a, s) :: (Q ++ (a, t) :: x :: R)).map fun z => ν z.1) = 0 := by
  have hn₁ : (a, s) ∉ P ++ [x] ++ (Q ++ (a, t) :: R) := by
    have := hp.nodup
    rw [show P ++ x :: (a, s) :: (Q ++ (a, t) :: R)
      = P ++ [x] ++ (a, s) :: (Q ++ (a, t) :: R) by simp] at this
    exact (List.nodup_cons.mp (List.nodup_middle.mp this)).1
  have hn₂ : (a, t) ∉ P ++ x :: (a, s) :: Q ++ R := by
    have := hp.nodup
    rw [show P ++ x :: (a, s) :: (Q ++ (a, t) :: R)
      = P ++ x :: (a, s) :: Q ++ (a, t) :: R by simp] at this
    exact (List.nodup_cons.mp (List.nodup_middle.mp this)).1
  simp only [List.mem_append, List.mem_cons, not_or] at hn₁ hn₂
  obtain rfl : t = !s := by
    revert hn₁
    cases s <;> cases t <;> simp
  have hmem : ∀ (L : List (κ × Bool)), (a, s) ∉ L → (a, !s) ∉ L → ∀ y ∈ L, y.1 ≠ a := by
    rintro L h₁ h₂ ⟨d, u⟩ hy rfl
    cases s <;> cases u <;> simp_all
  have four := chordSum_fourTerm (ι := ι) P Q R x a s hx (hmem P hn₁.1.1 hn₂.1.1)
    (hmem Q hn₁.2.1 hn₂.1.2.2.2) (hmem R hn₁.2.2.2 hn₂.2)
  have p₂ : (P ++ x :: (a, s) :: (Q ++ (a, !s) :: R)).Perm
      (P ++ (a, s) :: x :: (Q ++ (a, !s) :: R)) :=
    List.Perm.append_left _ (List.Perm.swap _ _ _)
  have p₃ : (P ++ x :: (a, s) :: (Q ++ (a, !s) :: R)).Perm
      (P ++ (a, s) :: (Q ++ x :: (a, !s) :: R)) :=
    p₂.trans (List.Perm.append_left _ (List.Perm.cons _ List.perm_middle.symm))
  have p₄ : (P ++ x :: (a, s) :: (Q ++ (a, !s) :: R)).Perm
      (P ++ (a, s) :: (Q ++ (a, !s) :: x :: R)) :=
    p₃.trans (List.Perm.append_left _ (List.Perm.cons _
      (List.Perm.append_left _ (List.Perm.swap _ _ _))))
  rw [wordSum_map hp hν, wordSum_map (hp.perm p₂) hν, wordSum_map (hp.perm p₃) hν,
    wordSum_map (hp.perm p₄) hν]
  exact four

/-- The operators of four words of a four-term configuration: the foot of the chord `b` is put
before and after each of the two feet of `a`. -/
theorem wordSum_fourTerm (P Q R : List ℕ) {a b : ℕ} (hab : b ≠ a)
    (h : ∀ x ∈ P ++ b :: a :: (Q ++ a :: R), (P ++ b :: a :: (Q ++ a :: R)).count x = 2) :
    wordSum ι (P ++ b :: a :: (Q ++ a :: R)) - wordSum ι (P ++ a :: b :: (Q ++ a :: R))
      + wordSum ι (P ++ a :: (Q ++ b :: a :: R)) - wordSum ι (P ++ a :: (Q ++ a :: b :: R)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = P ++ b :: a :: (Q ++ a :: R) := ⟨_, rfl⟩
  rw [← hw] at h
  have hp : IsProper (sidesOf (letters w)) := isProper_sidesOf_letters h
  have e : (sidesOf (letters w)).map (fun x => (x.1 : ℕ)) = P ++ b :: a :: (Q ++ a :: R) := by
    rw [← hw]
    conv_rhs => rw [← letters_map_val w, ← sidesOf_map_fst (letters w), List.map_map]
    rfl
  obtain ⟨P', T₁, hH, rfl, hT₁⟩ := List.map_eq_append_iff.mp e
  obtain ⟨x, T₂, rfl, rfl, hT₂⟩ := List.map_eq_cons_iff.mp hT₁
  obtain ⟨⟨a', s⟩, T₃, rfl, rfl, hT₃⟩ := List.map_eq_cons_iff.mp hT₂
  obtain ⟨Q', T₄, rfl, rfl, hT₄⟩ := List.map_eq_append_iff.mp hT₃
  obtain ⟨⟨a'', s'⟩, R', rfl, ha'', rfl⟩ := List.map_eq_cons_iff.mp hT₄
  obtain rfl : a'' = a' := Subtype.ext ha''
  rw [hH] at hp
  have := wordSum_fourTerm_names (ι := ι) hp (fun h => hab (congrArg Subtype.val h))
    Subtype.val_injective
  simpa only [List.map_append, List.map_cons] using this

/-- The values at codes give a functional that vanishes on the four-term relations. -/
theorem fourTerm_le_ker_codeValue (cs : List ι) :
    fourTerm ℚ 1 ≤ LinearMap.ker
      (Finsupp.linearCombination ℚ (OnCircles.lift (codeValue cs))) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
    Finsupp.linearCombination_single, one_smul]
  rw [OnCircles.lift_mk _ (codeValue_rotate cs) (codeValue_map cs),
    OnCircles.lift_mk _ (codeValue_rotate cs) (codeValue_map cs),
    OnCircles.lift_mk _ (codeValue_rotate cs) (codeValue_map cs),
    OnCircles.lift_mk _ (codeValue_rotate cs) (codeValue_map cs)]
  have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
  clear hne
  simp only [codeValue, insertAt, insertAfter, Function.update_self] at h₁ h₂ h₃ h₄ ⊢
  rw [← map_sub, ← map_add, ← map_sub]
  suffices key : ∀ i j, i < j → (w 0)[i]? = some a → (w 0)[j]? = some a →
      IsCode (insertAt w 0 i b) →
      wordSum ι ((w 0).insertIdx i b) - wordSum ι ((w 0).insertIdx (i + 1) b)
        + wordSum ι ((w 0).insertIdx j b) - wordSum ι ((w 0).insertIdx (j + 1) b) = 0 by
    rcases lt_or_gt_of_ne hi with h | h
    · rw [key i₁ i₂ h ha₁ ha₂ h₁, map_zero]
    · have e := key i₂ i₁ h ha₂ ha₁ h₃
      rw [show ∀ A B C D : Module.End ℚ (MvPolynomial (ι × ι) ℚ),
        A - B + C - D = C - D + A - B from fun A B C D => by abel, e, map_zero]
  intro i j hij hi' hj' hcode
  obtain ⟨hil, hia⟩ := List.getElem?_eq_some_iff.mp hi'
  obtain ⟨hjl, hja⟩ := List.getElem?_eq_some_iff.mp hj'
  obtain ⟨P, Q, R, hl, rfl, rfl⟩ : ∃ P Q R, w 0 = P ++ a :: (Q ++ a :: R) ∧ P.length = i ∧
      P.length + 1 + Q.length = j := by
    refine ⟨(w 0).take i, ((w 0).drop (i + 1)).take (j - i - 1), (w 0).drop (j + 1), ?_, ?_, ?_⟩
    · conv_lhs => rw [← List.take_append_drop i (w 0), List.drop_eq_getElem_cons hil, hia,
        ← List.take_append_drop (j - i - 1) ((w 0).drop (i + 1)), List.drop_drop,
        show i + 1 + (j - i - 1) = j by omega, List.drop_eq_getElem_cons hjl, hja]
    · simp [hil.le]
    · simp only [List.length_take, List.length_drop]
      omega
  have hins : ∀ (L L' : List ℕ), (L ++ L').insertIdx L.length b = L ++ b :: L' := fun L L' => by
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
  have e₁ : (w 0).insertIdx P.length b = P ++ b :: a :: (Q ++ a :: R) := by rw [hl, hins]
  have e₂ : (w 0).insertIdx (P.length + 1) b = P ++ a :: b :: (Q ++ a :: R) := by
    rw [hl]
    simpa using hins (P ++ [a]) (Q ++ a :: R)
  have e₃ : (w 0).insertIdx (P.length + 1 + Q.length) b = P ++ a :: (Q ++ b :: a :: R) := by
    rw [hl]
    simpa [Nat.add_assoc, Nat.add_comm 1] using hins (P ++ a :: Q) (a :: R)
  have e₄ : (w 0).insertIdx (P.length + 1 + Q.length + 1) b
      = P ++ a :: (Q ++ a :: b :: R) := by
    rw [hl]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hins (P ++ a :: (Q ++ [a])) R
  have hc : ∀ x ∈ P ++ b :: a :: (Q ++ a :: R),
      (P ++ b :: a :: (Q ++ a :: R)).count x = 2 := by
    have := isCode_one_iff.mp hcode
    rwa [insertAt, Function.update_self, e₁] at this
  have hab : b ≠ a := by
    rintro rfl
    have := hc b (by simp)
    simp at this
    omega
  rw [e₁, e₂, e₃, e₄]
  exact wordSum_fourTerm P Q R hab hc

/-- The functional on the chord diagrams modulo the four-term relations given by a list of
indices. -/
def wordFunctional (cs : List ι) : Space ℚ 1 →ₗ[ℚ] ℚ :=
  (fourTerm ℚ 1).liftQ (Finsupp.linearCombination ℚ (OnCircles.lift (codeValue cs)))
    (fourTerm_le_ker_codeValue cs)

/-- The value of the functional at the class of a proper word of chord ends. -/
theorem wordFunctional_ofWords (cs : List ι) {h : List (κ × Bool)} (hh : IsProper h) {ν : κ → ℕ}
    (hν : Function.Injective ν) :
    wordFunctional cs (Space.ofWords ℚ fun _ : Fin 1 => h.map fun x => ν x.1)
      = topSymbol cs (chordSum h) := by
  have hcode : IsCode (fun _ : Fin 1 => h.map fun x => ν x.1) := by
    refine isCode_one_iff.mpr fun y hy => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    rw [show (fun x : κ × Bool => ν x.1) = ν ∘ Prod.fst from rfl, ← List.map_map,
      List.count_map_of_injective _ _ hν, hh.count_map_fst]
  rw [Space.ofWords_of_isCode ℚ hcode]
  show Finsupp.linearCombination ℚ _ (Finsupp.single _ 1) = _
  rw [Finsupp.linearCombination_single, one_smul,
    OnCircles.lift_mk _ (codeValue_rotate cs) (codeValue_map cs), codeValue, wordSum_map hh hν]

end FiniteTypeBound

end
