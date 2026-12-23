/-
Stendhal triples as words in black and red strands.
-/
import Canon.Lemmas.KLR.TensorProductAlgebra
import Canon.Other.Proofs.DiagramAlgebra.Stendhal
import Canon.Other.Proofs.DiagramAlgebra.KLR.Grading
import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.PolynomialRepresentation

/-!
# Stendhal triples as words in black and red strands

A Stendhal triple `(i, κ)` of this library is the same as a word in black and red strands, which
is a Stendhal triple of the other part of the library: the `a`-th black strand stands in the position
`a + #{m | κ m ≤ a}` and the `m`-th red strand in the position `κ m + m`.

## Main definitions

* `KLR.StendhalTriple.blackPos`, `KLR.StendhalTriple.redPos`: the positions of the strands.
* `KLR.StendhalTriple.word`: the word of a triple.
* `KLR.StendhalTriple.tripleEquiv`: the bijection with the triples of the other part of the library.
-/

noncomputable section

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)

namespace StendhalTriple

section Position

variable {l n : ℕ} (κ : OrderHom (Fin l) (Fin (n + 1)))

/-- The number of red strands with at most `a` black strands on their left. -/
def kappaCount (a : ℕ) : ℕ :=
  (Finset.univ.filter fun m => (κ m : ℕ) ≤ a).card

/-- The position of the black strand `a` among all strands. -/
def blackPos (a : Fin n) : ℕ :=
  a + kappaCount κ a

/-- The position of the red strand `m` among all strands. -/
def redPos (m : Fin l) : ℕ :=
  κ m + m

/-- The red strands with at most `a` black strands on their left are the first ones. -/
theorem kappa_le_iff (a : ℕ) (m : Fin l) : (κ m : ℕ) ≤ a ↔ (m : ℕ) < kappaCount κ a := by
  constructor
  · intro h
    have h' : (Finset.Iic m) ⊆ Finset.univ.filter fun m => (κ m : ℕ) ≤ a := fun m' hm' =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        le_trans (Fin.le_def.1 (κ.monotone (Finset.mem_Iic.1 hm'))) h⟩
    have := Finset.card_le_card h'
    rw [Fin.card_Iic] at this
    exact this
  · intro h
    by_contra hc
    have h' : (Finset.univ.filter fun m => (κ m : ℕ) ≤ a) ⊆ Finset.Iio m := fun m' hm' =>
      Finset.mem_Iio.2 <| lt_of_not_ge fun hle =>
        hc (le_trans (Fin.le_def.1 (κ.monotone hle)) (Finset.mem_filter.1 hm').2)
    have := Finset.card_le_card h'
    rw [Fin.card_Iio] at this
    exact absurd h (not_lt.2 this)

/-- There are `l` red strands. -/
theorem kappaCount_le (a : ℕ) : kappaCount κ a ≤ l :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin l)

/-- The count of red strands grows with the number of black strands. -/
theorem kappaCount_mono {a b : ℕ} (h : a ≤ b) : kappaCount κ a ≤ kappaCount κ b :=
  Finset.card_le_card fun _ hm => Finset.mem_filter.2
    ⟨Finset.mem_univ _, (Finset.mem_filter.1 hm).2.trans h⟩

/-- The positions of the black strands increase. -/
theorem blackPos_strictMono : StrictMono (blackPos κ) := fun _ _ h =>
  add_lt_add_of_lt_of_le (Fin.lt_def.1 h) (kappaCount_mono κ (Fin.lt_def.1 h).le)

/-- The positions of the red strands increase. -/
theorem redPos_strictMono : StrictMono (redPos κ) := fun _ _ h =>
  add_lt_add_of_le_of_lt (Fin.le_def.1 (κ.monotone h.le)) (Fin.lt_def.1 h)

/-- A red strand with at most `a` black strands on its left is left of the black strand `a`. -/
theorem redPos_lt_blackPos {a : Fin n} {m : Fin l} (h : (κ m : ℕ) ≤ a) :
    redPos κ m < blackPos κ a := by
  have := (kappa_le_iff κ a m).1 h
  simp only [redPos, blackPos]
  omega

/-- A red strand with more than `a` black strands on its left is right of the black strand `a`. -/
theorem blackPos_lt_redPos {a : Fin n} {m : Fin l} (h : (a : ℕ) < κ m) :
    blackPos κ a < redPos κ m := by
  have := mt (kappa_le_iff κ a m).2 (not_le.2 h)
  simp only [redPos, blackPos]
  omega

/-- A black and a red strand stand in different positions. -/
theorem blackPos_ne_redPos (a : Fin n) (m : Fin l) : blackPos κ a ≠ redPos κ m := by
  rcases le_or_gt (κ m : ℕ) a with h | h
  · exact (redPos_lt_blackPos κ h).ne'
  · exact (blackPos_lt_redPos κ h).ne

/-- The black strands stand among `n + l` strands. -/
theorem blackPos_lt (a : Fin n) : blackPos κ a < n + l := by
  have := kappaCount_le κ a
  simp only [blackPos]
  omega

/-- The red strands stand among `n + l` strands. -/
theorem redPos_lt (m : Fin l) : redPos κ m < n + l := by
  have h := (κ m).isLt
  have h' := m.isLt
  simp only [redPos]
  omega

/-- The bijection of the strands with their positions. -/
def strandEquiv : Fin n ⊕ Fin l ≃ Fin (n + l) :=
  Equiv.ofBijective
    (Sum.elim (fun a => ⟨blackPos κ a, blackPos_lt κ a⟩) fun m => ⟨redPos κ m, redPos_lt κ m⟩) <|
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨Function.Injective.sumElim
        (fun _ _ h => (blackPos_strictMono κ).injective (congrArg Fin.val h))
        (fun _ _ h => (redPos_strictMono κ).injective (congrArg Fin.val h))
        (fun a m h => blackPos_ne_redPos κ a m (congrArg Fin.val h)), by simp⟩

/-- Every position holds a black or a red strand. -/
theorem exists_pos {p : ℕ} (hp : p < n + l) :
    (∃ a, blackPos κ a = p) ∨ ∃ m, redPos κ m = p := by
  obtain ⟨a | m, h⟩ := (strandEquiv κ).surjective ⟨p, hp⟩
  · exact .inl ⟨a, congrArg Fin.val h⟩
  · exact .inr ⟨m, congrArg Fin.val h⟩

end Position

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The word of the strands of a triple, from the left, with `none` for a red strand. -/
def word (s : StendhalTriple lam ν) : List (Option I) :=
  List.ofFn fun p => Sum.elim (fun a => some (s.seq a)) (fun _ => none)
    ((strandEquiv s.kappa).symm p)

/-- A word has a letter for every strand. -/
@[simp]
theorem length_word (s : StendhalTriple lam ν) : s.word.length = Multiset.card ν + l := by
  simp [word]

/-- The letter at the position of a black strand. -/
theorem getElem?_blackPos (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    s.word[blackPos s.kappa a]? = some (some (s.seq a)) := by
  rw [word, List.getElem?_ofFn, dif_pos (blackPos_lt s.kappa a)]
  have : (strandEquiv s.kappa).symm ⟨blackPos s.kappa a, blackPos_lt s.kappa a⟩ = .inl a :=
    (Equiv.symm_apply_eq _).2 rfl
  simp [this]

/-- The letter at the position of a red strand. -/
theorem getElem?_redPos (s : StendhalTriple lam ν) (m : Fin l) :
    s.word[redPos s.kappa m]? = some none := by
  rw [word, List.getElem?_ofFn, dif_pos (redPos_lt s.kappa m)]
  have : (strandEquiv s.kappa).symm ⟨redPos s.kappa m, redPos_lt s.kappa m⟩ = .inr m :=
    (Equiv.symm_apply_eq _).2 rfl
  simp [this]

/-- The black letters of a word are those of the black strands. -/
theorem exists_of_getElem?_eq_some {s : StendhalTriple lam ν} {p : ℕ} {i : I}
    (h : s.word[p]? = some (some i)) :
    ∃ a, blackPos s.kappa a = p ∧ s.seq a = i := by
  have hp : p < Multiset.card ν + l := by
    simpa using (List.getElem?_eq_some_iff.1 h).1
  rcases exists_pos s.kappa hp with ⟨a, rfl⟩ | ⟨m, rfl⟩
  · rw [getElem?_blackPos] at h
    exact ⟨a, rfl, Option.some_inj.1 (Option.some_inj.1 h)⟩
  · rw [getElem?_redPos] at h
    simp at h

/-- The red letters of a word are those of the red strands. -/
theorem exists_of_getElem?_eq_none {s : StendhalTriple lam ν} {p : ℕ}
    (h : s.word[p]? = some none) : ∃ m, redPos s.kappa m = p := by
  have hp : p < Multiset.card ν + l := by
    simpa using (List.getElem?_eq_some_iff.1 h).1
  rcases exists_pos s.kappa hp with ⟨a, rfl⟩ | ⟨m, rfl⟩
  · rw [getElem?_blackPos] at h
    simp at h
  · exact ⟨m, rfl⟩

/-- The content of a word. -/
theorem coe_word (s : StendhalTriple lam ν) :
    (s.word : Multiset (Option I)) = ν.map some + Multiset.replicate l none := by
  rw [word, ← Fin.univ_val_map]
  conv_lhs => rw [← Multiset.map_univ_val_equiv (strandEquiv s.kappa), Multiset.map_map]
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  congr 1
  · conv_rhs => rw [← s.seq.2, Multiset.map_map]
    simp [Function.comp_def]
  · simp [Function.comp_def, Multiset.map_const']

/-- A triple is determined by its word. -/
theorem word_injective : Function.Injective (word : StendhalTriple lam ν → List (Option I)) := by
  intro s t h
  have hr : Set.range (redPos s.kappa) = Set.range (redPos t.kappa) := by
    ext p
    constructor
    · rintro ⟨m, rfl⟩
      exact exists_of_getElem?_eq_none (h ▸ getElem?_redPos s m)
    · rintro ⟨m, rfl⟩
      exact exists_of_getElem?_eq_none (h.symm ▸ getElem?_redPos t m)
  have hr' : redPos s.kappa = redPos t.kappa :=
    ((redPos_strictMono s.kappa).range_inj (redPos_strictMono t.kappa)).1 hr
  have hk : s.kappa = t.kappa := OrderHom.ext _ _ <| funext fun m => Fin.ext <| by
    have := congrFun hr' m
    simp only [redPos] at this
    omega
  refine ext (KLRAlgebra.Seq.ext fun a => ?_) hk
  have := h ▸ getElem?_blackPos s a
  rw [hk, getElem?_blackPos] at this
  exact (Option.some_inj.1 (Option.some_inj.1 this)).symm

/-- A strictly increasing family of `l` numbers below `N`: the `m`-th is at least `m`, and
consecutive ones differ by at least one. -/
theorem add_sub_le_of_strictMono {l : ℕ} {f : Fin l → ℕ} (hf : StrictMono f) {i j : Fin l}
    (h : i ≤ j) : f i + ((j : ℕ) - i) ≤ f j := by
  have : ∀ d : ℕ, ∀ hd : (i : ℕ) + d < l, f i + d ≤ f ⟨i + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact le_of_eq (congrArg f (Fin.ext rfl))
    | succ d ih =>
      intro hd
      have := ih (by omega)
      have := hf (show (⟨i + d, by omega⟩ : Fin l) < ⟨i + (d + 1), hd⟩ from Fin.lt_def.2 (by simp))
      omega
  have h' := Fin.le_def.1 h
  have := this ((j : ℕ) - i) (by omega)
  convert this using 2
  exact Fin.ext (show (j : ℕ) = i + ((j : ℕ) - i) by omega)

/-- Every word with the right content is the word of a triple. -/
theorem exists_word_eq {w : List (Option I)}
    (hw : (w : Multiset (Option I)) = ν.map some + Multiset.replicate l none) :
    ∃ s : StendhalTriple lam ν, s.word = w := by
  classical
  have hlen : w.length = Multiset.card ν + l := by simpa using congrArg Multiset.card hw
  let g : Fin (Multiset.card ν + l) → Option I := fun p => w[(p : ℕ)]'(by omega)
  have hg : List.ofFn g = w := List.ext_getElem (by simp [hlen]) fun i h _ => by simp [g]
  let R : Finset (Fin (Multiset.card ν + l)) := Finset.univ.filter fun p => g p = none
  have hR : R.card = l := by
    calc R.card = (Multiset.filter (fun p => g p = none) Finset.univ.val).card := rfl
      _ = (Multiset.map g Finset.univ.val).count none := by
        rw [Multiset.count_map]
        congr 1
        exact Multiset.filter_congr fun p _ => eq_comm
      _ = l := by
        rw [Fin.univ_val_map, hg, hw, Multiset.count_add, Multiset.count_eq_zero.2 (by simp),
          Multiset.count_replicate_self, zero_add]
  let e := R.orderEmbOfFin hR
  have he : StrictMono fun m => (e m : ℕ) := fun a b h => e.strictMono h
  have hlow : ∀ m : Fin l, (m : ℕ) ≤ e m := fun m => by
    have := add_sub_le_of_strictMono he (show (⟨0, m.pos⟩ : Fin l) ≤ m from Fin.le_def.2 (by simp))
    simp at this
    omega
  have hhigh : ∀ m : Fin l, (e m : ℕ) < Multiset.card ν + 1 + m := fun m => by
    have hl : l - 1 < l := by have := m.pos; omega
    have := add_sub_le_of_strictMono he
      (show m ≤ (⟨l - 1, hl⟩ : Fin l) from Fin.le_def.2 (by have := m.isLt; simp; omega))
    have := (e ⟨l - 1, hl⟩).isLt
    have := m.isLt
    simp at *
    omega
  let κ : OrderHom (Fin l) (Fin (Multiset.card ν + 1)) :=
    ⟨fun m => ⟨e m - m, by have := hhigh m; have := hlow m; omega⟩, fun a b h => by
      have := add_sub_le_of_strictMono he h
      have := hlow a
      have := Fin.le_def.1 h
      simp only [Fin.le_def]
      omega⟩
  have hκ : ∀ m, redPos κ m = e m := fun m => by
    have := hlow m
    show (e m : ℕ) - m + m = e m
    omega
  have hb : ∀ a, ∃ i, g ⟨blackPos κ a, blackPos_lt κ a⟩ = some i := fun a => by
    rw [← Option.ne_none_iff_exists']
    intro hnone
    have hmem : (⟨blackPos κ a, blackPos_lt κ a⟩ : Fin (Multiset.card ν + l)) ∈ R := by
      simp [R, hnone]
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin R hR] at hmem
    obtain ⟨m, hm⟩ := hmem
    exact blackPos_ne_redPos κ a m ((hκ m).trans (congrArg Fin.val hm)).symm
  choose f hf using hb
  have hfun : ∀ p, Sum.elim (fun a => some (f a)) (fun _ => none)
      ((strandEquiv κ).symm p) = g p := by
    intro p
    obtain ⟨a | m, rfl⟩ := (strandEquiv κ).surjective p
    · rw [Equiv.symm_apply_apply]
      exact (hf a).symm
    · rw [Equiv.symm_apply_apply]
      have h1 : e m ∈ R := Finset.orderEmbOfFin_mem R hR m
      have h2 : strandEquiv κ (.inr m) = e m := Fin.ext (hκ m)
      simp only [Finset.mem_filter, R] at h1
      rw [h2, h1.2]
      rfl
  have hseq : Finset.univ.val.map f = ν := by
    have h1 : (Finset.univ.val.map g) = ν.map some + Multiset.replicate l none := by
      rw [Fin.univ_val_map, hg, hw]
    rw [← funext hfun] at h1
    conv_lhs at h1 => rw [← Multiset.map_univ_val_equiv (strandEquiv κ), Multiset.map_map]
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
      Multiset.map_map, Multiset.map_map] at h1
    simp only [Function.comp_def, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Multiset.map_const'] at h1
    rw [Finset.card_val, Finset.card_univ, Fintype.card_fin, add_left_inj] at h1
    exact Multiset.map_injective (Option.some_injective I) ((Multiset.map_map _ _ _).trans h1)
  refine ⟨⟨⟨f, hseq⟩, κ⟩, ?_⟩
  rw [← hg, word]
  exact congrArg List.ofFn (funext hfun)

section Equiv

variable {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

/-- A triple as a triple of the other part of the library. -/
def toTriple (s : StendhalTriple lam ν) : Canon.Stendhal.Triple μ l :=
  ⟨s.word, by rw [hν, coe_word]⟩

/-- The word of a triple of the other part of the library. -/
@[simp]
theorem toTriple_val (s : StendhalTriple lam ν) : (s.toTriple hν).val = s.word := rfl

/-- Stendhal triples of the two parts of the library correspond. -/
def tripleEquiv : StendhalTriple lam ν ≃ Canon.Stendhal.Triple μ l :=
  Equiv.ofBijective (toTriple hν)
    ⟨fun _ _ h => word_injective (congrArg Canon.Stendhal.Triple.val h),
      fun w => (exists_word_eq (lam := lam) (w := w.val) (by rw [w.coe_val, hν])).imp
        fun _ h => Canon.Stendhal.Triple.ext h⟩

/-- The bijection of triples is `toTriple`. -/
@[simp]
theorem tripleEquiv_apply (s : StendhalTriple lam ν) : tripleEquiv hν s = s.toTriple hν := rfl

/-- The word of the triple that corresponds to a triple of the other part of the library. -/
@[simp]
theorem word_tripleEquiv_symm (w : Canon.Stendhal.Triple μ l) :
    ((tripleEquiv (lam := lam) hν).symm w).word = w.val :=
  congrArg Canon.Stendhal.Triple.val ((tripleEquiv (lam := lam) hν).apply_symm_apply w)

end Equiv

/-- A triple is violated when its word starts with a black strand. -/
theorem isViolated_iff_word (s : StendhalTriple lam ν) :
    s.IsViolated ↔ ∃ i, s.word[0]? = some (some i) := by
  constructor
  · rintro ⟨a, ha⟩
    have h0 : 0 < Multiset.card ν := a.pos
    have hpos : blackPos s.kappa ⟨0, h0⟩ = 0 := by
      have : kappaCount s.kappa 0 = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m _ => by have := ha m; omega)
      simpa [blackPos] using this
    exact ⟨_, hpos ▸ getElem?_blackPos s ⟨0, h0⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨a, ha, -⟩ := exists_of_getElem?_eq_some hi
    refine ⟨a, fun m => ?_⟩
    by_contra h
    have := redPos_lt_blackPos s.kappa (not_lt.1 h)
    omega

/-- Two black strands are neighbours when they stand in neighbouring positions. -/
theorem adjacent_iff (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    s.Adjacent a ↔ blackPos s.kappa (hi a) = blackPos s.kappa (lo a) + 1 := by
  have hcount : kappaCount s.kappa ((a : ℕ) + 1) = kappaCount s.kappa (a : ℕ) +
      (Finset.univ.filter fun m => (s.kappa m : ℕ) = (a : ℕ) + 1).card := by
    rw [kappaCount, kappaCount, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun m _ h h' => by omega)]
    congr 1
    ext m
    simp
    omega
  simp only [blackPos, KLRAlgebra.hi_val, KLRAlgebra.lo_val]
  constructor
  · intro h
    have : (Finset.univ.filter fun m => (s.kappa m : ℕ) = (a : ℕ) + 1).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m _ => h m)
    omega
  · intro h m hm
    have : 0 < (Finset.univ.filter fun m => (s.kappa m : ℕ) = (a : ℕ) + 1).card :=
      Finset.card_pos.2 ⟨m, by simpa using hm⟩
    omega

/-- The black strand `lo a` stands just before `hi a` in a triple in which they are neighbours. -/
theorem Adjacent.blackPos_hi {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent a) : blackPos s.kappa (hi a) = blackPos s.kappa (lo a) + 1 :=
  (adjacent_iff s a).1 h

/-- The word after exchanging two neighbouring black strands. -/
theorem word_swap {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)} (h : s.Adjacent a) :
    (s.swap a).word = Canon.KLR.swapAt s.word (blackPos s.kappa (lo a)) := by
  have hh := h.blackPos_hi
  have hlt := blackPos_lt s.kappa (hi a)
  obtain ⟨h1, h2⟩ := (Canon.KLR.swapAt_getElem?_self s.word (blackPos s.kappa (lo a))).resolve_right
    fun h' => by rw [← hh, getElem?_blackPos] at h'; exact Option.some_ne_none _ h'.2
  refine List.ext_getElem? fun p => ?_
  by_cases hp : p < Multiset.card ν + l
  · rcases exists_pos s.kappa hp with ⟨b, rfl⟩ | ⟨m, rfl⟩
    · refine (getElem?_blackPos (s.swap a) b).trans ?_
      by_cases hbl : b = lo a
      · subst hbl
        rw [h1, ← hh, getElem?_blackPos, swap_seq, Seq.swap_apply_lo]
      · by_cases hbh : b = hi a
        · subst hbh
          rw [hh, h2, getElem?_blackPos, swap_seq, Seq.swap_apply_hi]
        · rw [Canon.KLR.swapAt_getElem? _
            ((blackPos_strictMono s.kappa).injective.ne hbl)
            (hh ▸ (blackPos_strictMono s.kappa).injective.ne hbh),
            getElem?_blackPos, swap_seq, Seq.swap_apply_of_ne _ hbl hbh]
    · refine (getElem?_redPos (s.swap a) m).trans ?_
      rw [Canon.KLR.swapAt_getElem? _ (blackPos_ne_redPos s.kappa (lo a) m).symm
        (hh ▸ (blackPos_ne_redPos s.kappa (hi a) m).symm), getElem?_redPos]
  · rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by rw [(Canon.KLR.swapAt_perm _ _).length_eq]; simp; omega)]

namespace Step

variable {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
include h

/-- Before a step exactly the red strands up to the moving one are left of the moving black
strand. -/
theorem kappaCount_source : kappaCount s.kappa (s.kappa m) = m + 1 := by
  refine le_antisymm ?_ ((kappa_le_iff s.kappa _ m).1 le_rfl)
  by_contra hlt
  have hm : (m : ℕ) + 1 < l := by have := kappaCount_le s.kappa (s.kappa m : ℕ); omega
  have h1 := (kappa_le_iff s.kappa (s.kappa m : ℕ) ⟨m + 1, hm⟩).2 (by simp at hlt ⊢; omega)
  have h2 := Fin.le_def.1 (t.kappa.monotone (show m ≤ ⟨m + 1, hm⟩ from Fin.le_def.2 (by simp)))
  rw [h.kappa_eq, h.kappa_eq_of_ne (fun e => by have := congrArg Fin.val e; simp at this)] at h2
  omega

/-- Before a step the black strand stands just right of the red one. -/
theorem blackPos_strand : blackPos s.kappa h.strand = redPos s.kappa m + 1 := by
  have := h.kappaCount_source
  simp only [blackPos, redPos, strand_val, this]
  omega

/-- After a step the red strand stands one position further to the right. -/
theorem redPos_target : redPos t.kappa m = redPos s.kappa m + 1 := by
  simp only [redPos, h.kappa_eq]
  omega

/-- A step moves no other red strand. -/
theorem redPos_of_ne {m' : Fin l} (hm : m' ≠ m) : redPos t.kappa m' = redPos s.kappa m' := by
  simp only [redPos, h.kappa_eq_of_ne hm]

/-- After a step the black strand stands in the former position of the red one. -/
theorem blackPos_strand_target : blackPos t.kappa h.strand = redPos s.kappa m := by
  have hc : kappaCount t.kappa (s.kappa m : ℕ) = m := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      have := (kappa_le_iff t.kappa (s.kappa m : ℕ) m).2 (by omega)
      rw [h.kappa_eq] at this
      omega
    · by_contra hlt
      have hm : (m : ℕ) - 1 < l := by have := m.isLt; omega
      refine absurd ((kappa_le_iff t.kappa (s.kappa m : ℕ) ⟨m - 1, hm⟩).1 ?_) (by simp; omega)
      rw [h.kappa_eq_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
      exact Fin.le_def.1 (s.kappa.monotone (Fin.le_def.2 (by simp)))
  simp only [blackPos, redPos, strand_val, hc]

/-- A step moves no other black strand. -/
theorem blackPos_of_ne {a : Fin (Multiset.card ν)} (ha : a ≠ h.strand) :
    blackPos t.kappa a = blackPos s.kappa a := by
  have : (a : ℕ) ≠ s.kappa m := fun e => ha (Fin.ext (e.trans h.strand_val.symm))
  simp only [blackPos, kappaCount]
  congr 2
  ext m'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hm : m' = m
  · subst hm
    rw [h.kappa_eq]
    omega
  · rw [h.kappa_eq_of_ne hm]

/-- The word after a step. -/
theorem word_eq : t.word = Canon.KLR.swapAt s.word (redPos s.kappa m) := by
  have hb := h.blackPos_strand
  obtain ⟨h1, h2⟩ := (Canon.KLR.swapAt_getElem?_self s.word (redPos s.kappa m)).resolve_right
    fun h' => by rw [← hb, getElem?_blackPos] at h'; exact Option.some_ne_none _ h'.2
  refine List.ext_getElem? fun p => ?_
  by_cases hp : p < Multiset.card ν + l
  · rcases exists_pos t.kappa hp with ⟨b, rfl⟩ | ⟨m', rfl⟩
    · rw [getElem?_blackPos]
      by_cases hbs : b = h.strand
      · subst hbs
        rw [h.blackPos_strand_target, h1, ← hb, getElem?_blackPos, h.seq_eq]
      · rw [h.blackPos_of_ne hbs, Canon.KLR.swapAt_getElem? _ (blackPos_ne_redPos s.kappa b m)
          (hb ▸ (blackPos_strictMono s.kappa).injective.ne hbs), getElem?_blackPos, h.seq_eq]
    · rw [getElem?_redPos]
      by_cases hm : m' = m
      · subst hm
        rw [h.redPos_target, h2, getElem?_redPos]
      · rw [h.redPos_of_ne hm, Canon.KLR.swapAt_getElem? _
          ((redPos_strictMono s.kappa).injective.ne hm)
          (hb ▸ (blackPos_ne_redPos s.kappa h.strand m').symm), getElem?_redPos]
  · rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by rw [(Canon.KLR.swapAt_perm _ _).length_eq]; simp; omega)]

end Step

/-- A red strand followed by a black one gives a step. -/
theorem exists_step_of_pos (s : StendhalTriple lam ν) {m : Fin l} {a : Fin (Multiset.card ν)}
    (h : blackPos s.kappa a = redPos s.kappa m + 1) :
    ∃ t, ∃ hs : s.Step m t, hs.strand = a := by
  have hle : (s.kappa m : ℕ) ≤ a := by
    by_contra hc
    have := blackPos_lt_redPos s.kappa (not_le.1 hc)
    omega
  have hlt := (kappa_le_iff s.kappa a m).1 hle
  simp only [blackPos, redPos] at h
  have hka : (s.kappa m : ℕ) = a := by omega
  have hct : kappaCount s.kappa (a : ℕ) = m + 1 := by omega
  obtain ⟨t, ht⟩ := s.exists_step m (by omega) fun m' hm' => Fin.lt_def.2 <| by
    by_contra hc
    have := (kappa_le_iff s.kappa a m').1 (by omega)
    have := Fin.lt_def.1 hm'
    omega
  exact ⟨t, ht, Fin.ext (ht.strand_val.trans hka)⟩

/-- A black strand followed by a red one gives a step to this triple. -/
theorem exists_step_to_of_pos (t : StendhalTriple lam ν) {m : Fin l} {a : Fin (Multiset.card ν)}
    (h : redPos t.kappa m = blackPos t.kappa a + 1) :
    ∃ s : StendhalTriple lam ν, ∃ hs : s.Step m t, hs.strand = a := by
  have hlt : (a : ℕ) < t.kappa m := by
    by_contra hc
    have := redPos_lt_blackPos t.kappa (not_lt.1 hc)
    omega
  have hc := mt (kappa_le_iff t.kappa a m).2 (not_le.2 hlt)
  simp only [blackPos, redPos] at h
  have hka : (t.kappa m : ℕ) = a + 1 := by omega
  have hct : kappaCount t.kappa (a : ℕ) = m := by omega
  classical
  have hmono : Monotone (Function.update (t.kappa : Fin l → Fin (Multiset.card ν + 1)) m
      ⟨a, by have := a.isLt; omega⟩) := fun x y hxy => by
    by_cases hx : x = m <;> by_cases hy : y = m
    · rw [hx, hy]
    · rw [hx, Function.update_self, Function.update_of_ne hy]
      have h1 := Fin.le_def.1 (t.kappa.monotone (hx ▸ hxy))
      exact Fin.le_def.2 (by simp; omega)
    · rw [hy, Function.update_self, Function.update_of_ne hx]
      have h1 := (kappa_le_iff t.kappa a x).2 (by
        have := Fin.lt_def.1 (lt_of_le_of_ne (hy ▸ hxy) hx)
        omega)
      exact Fin.le_def.2 h1
    · rw [Function.update_of_ne hx, Function.update_of_ne hy]
      exact t.kappa.monotone hxy
  refine ⟨⟨t.seq, ⟨_, hmono⟩⟩, ⟨rfl, ?_, fun m' hm => ?_⟩, Fin.ext ?_⟩
  · show (t.kappa m : ℕ) = Nat.succ (Function.update (t.kappa : Fin l → _) m _ m : Fin _).val
    rw [Function.update_self]
    exact hka
  · show t.kappa m' = Function.update (t.kappa : Fin l → _) m _ m'
    rw [Function.update_of_ne hm]
  · show (Function.update (t.kappa : Fin l → _) m _ m : Fin _).val = a
    rw [Function.update_self]

/-- The number of red strands in the first `p` positions of a word. -/
theorem redCount_take_word (s : StendhalTriple lam ν) (p : ℕ) :
    Canon.Stendhal.redCount (s.word.take p) =
      (Finset.univ.filter fun m => redPos s.kappa m < p).card := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.take_add_one, Canon.Stendhal.redCount_append, ih]
    by_cases hp : p < Multiset.card ν + l
    · rcases exists_pos s.kappa hp with ⟨a, rfl⟩ | ⟨m, rfl⟩
      · rw [getElem?_blackPos]
        simp only [Option.toList_some, Canon.Stendhal.redCount, add_zero]
        congr 1
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := blackPos_ne_redPos s.kappa a m
        omega
      · rw [getElem?_redPos]
        simp only [Option.toList_some, Canon.Stendhal.redCount, zero_add]
        rw [← Finset.card_insert_of_notMem (a := m) (by simp)]
        congr 1
        ext m'
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | h') <;> omega
        · intro h'
          rcases (Nat.lt_succ_iff.1 h').lt_or_eq with h'' | h''
          · exact .inr h''
          · exact .inl ((redPos_strictMono s.kappa).injective h'')
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp only [Option.toList_none, Canon.Stendhal.redCount, add_zero]
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := redPos_lt s.kappa m
      omega

/-- A red strand has as many red strands on its left as its number says. -/
theorem redCount_take_redPos (s : StendhalTriple lam ν) (m : Fin l) :
    Canon.Stendhal.redCount (s.word.take (redPos s.kappa m)) = m := by
  rw [redCount_take_word]
  rw [show (Finset.univ.filter fun m' => redPos s.kappa m' < redPos s.kappa m) = Finset.Iio m by
    ext; simp [(redPos_strictMono s.kappa).lt_iff_lt]]
  simp

end StendhalTriple

end KLR

end
