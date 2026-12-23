import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.DegreeQuotient
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.DegreeComponent
import Canon.Other.Proofs.FiniteType.ChordSpace
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Inclusion

/-!
# Chord diagrams on circles in the two parts of the library

A chord word of the other part of the library on `k` circles, read with its chord names as natural numbers,
is a Gauss code. This gives a bijection of its chord diagrams with `d` chords with the diagrams of
order `d` of `ChordDiagram.OnCircles k`, and it carries the four-term relations to the four-term
relations.

## Main definitions and results

* `ChordDiagram.OnCircles.ofOther`: the diagram of a chord diagram of the other part of the library.
* `ChordDiagram.OnCircles.ofOther_mk_eq`: it may be computed with any renaming of the chords.
* `ChordDiagram.Space.degreeEquiv R k d`: the part of degree `d` is the space of framed chord
  diagrams with `d` chords of the other part of the library.
-/

noncomputable section

open Finsupp
open Canon.FiniteType (Skeleton ChordWord FourTermData FramedChordSpace)

namespace ChordDiagram

variable {k d : ℕ}

/-- A chord word on circles as a family of words in natural numbers. -/
def otherWords (v : ChordWord (Skeleton.circles k) (Fin d)) : Fin k → List ℕ :=
  fun c => (v.word (Sum.inl c)).map Fin.val

/-- A sum over the components of a family of circles. -/
theorem sum_circles {M : Type*} [AddCommMonoid M] (f : (Skeleton.circles k).Component → M) :
    ∑ c, f c = ∑ c : Fin k, f (Sum.inl c) := by
  rw [Fintype.sum_sum_type]
  simp

/-- A chord occurs twice in the family of words of a chord word. -/
theorem count_flat_otherWords (v : ChordWord (Skeleton.circles k) (Fin d)) (a : Fin d) :
    (flat (otherWords v)).count (a : ℕ) = 2 := by
  rw [count_flat, ← v.count_eq_two a, sum_circles]
  exact Finset.sum_congr rfl fun c _ => List.count_map_of_injective _ _ Fin.val_injective a

/-- The letters of a chord word are the numbers less than its number of chords. -/
theorem mem_flat_otherWords (v : ChordWord (Skeleton.circles k) (Fin d)) {a : ℕ} :
    a ∈ flat (otherWords v) ↔ a < d := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := mem_flat.1 h
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
    exact b.isLt
  · intro h
    exact List.count_pos_iff.1 (by rw [count_flat_otherWords v ⟨a, h⟩]; omega)

/-- The words of a chord word form a Gauss code. -/
theorem isCode_otherWords (v : ChordWord (Skeleton.circles k) (Fin d)) :
    IsCode (otherWords v) :=
  isCode_iff_flat.2 fun a ha => count_flat_otherWords v ⟨a, (mem_flat_otherWords v).1 ha⟩

/-- The diagram of the code of a chord word has as many chords. -/
theorem order_otherWords (v : ChordWord (Skeleton.circles k) (Fin d)) :
    (OnCircles.mk _ (isCode_otherWords v)).order = d := by
  have h : (flat (otherWords v)).dedup.length = d := by
    rw [← List.card_toFinset, show (flat (otherWords v)).toFinset = Finset.range d from
      Finset.ext fun a => by simp [mem_flat_otherWords]]
    exact Finset.card_range d
  rw [OnCircles.order_mk, ← length_flat, (isCode_otherWords v).length_flat, h]
  omega

/-- The chord diagram on circles of a chord diagram of the other part of the library. -/
def OnCircles.ofOther (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) : OnCircles k :=
  Quotient.liftOn D (fun v => OnCircles.mk (otherWords v) (isCode_otherWords v)) fun v v' h => by
    obtain ⟨e, he⟩ := h
    let g : ℕ → ℕ := fun a => if h : a < d then (e ⟨a, h⟩ : ℕ) else a
    have hg : ∀ a ∈ flat (otherWords v), ∀ b ∈ flat (otherWords v), g a = g b → a = b := by
      intro a ha b hb hab
      simp only [g, dif_pos ((mem_flat_otherWords v).1 ha),
        dif_pos ((mem_flat_otherWords v).1 hb)] at hab
      exact congrArg Fin.val (e.injective (Fin.val_injective hab))
    refine (OnCircles.mk_map (isCode_otherWords v) g hg).symm.trans
      (OnCircles.mk_eq_of_isRotated ((isCode_otherWords v).map g hg) (isCode_otherWords v')
        fun c => ?_).symm
    have h1 : ((v.word (Sum.inl c)).map e).map Fin.val ~r otherWords v' c :=
      List.IsRotated.map (he (Sum.inl c)) Fin.val
    convert h1 using 1
    simp only [otherWords, List.map_map]
    exact List.map_congr_left fun a _ => dif_pos a.isLt

/-- The diagram of a chord word of the other part of the library. -/
theorem OnCircles.ofOther_mk (v : ChordWord (Skeleton.circles k) (Fin d)) :
    OnCircles.ofOther (.mk v) = OnCircles.mk (otherWords v) (isCode_otherWords v) :=
  rfl

/-- A code that renames the chords of a chord word gives its diagram. -/
theorem OnCircles.ofOther_mk_eq {w : Fin k → List ℕ} (hw : IsCode w)
    (v : ChordWord (Skeleton.circles k) (Fin d)) (f : Fin d → ℕ) (hf : Function.Injective f)
    (h : ∀ c, w c = (v.word (Sum.inl c)).map f) :
    OnCircles.ofOther (.mk v) = OnCircles.mk w hw := by
  let g : ℕ → ℕ := fun a => if h : a < d then f ⟨a, h⟩ else a
  have hg : ∀ a ∈ flat (otherWords v), ∀ b ∈ flat (otherWords v), g a = g b → a = b := by
    intro a ha b hb hab
    simp only [g, dif_pos ((mem_flat_otherWords v).1 ha),
      dif_pos ((mem_flat_otherWords v).1 hb)] at hab
    exact congrArg Fin.val (hf hab)
  refine (OnCircles.mk_map (isCode_otherWords v) g hg).symm.trans (Subtype.ext ?_)
  show codes _ = codes w
  congr 1
  funext c
  rw [h c, otherWords, List.map_map]
  exact List.map_congr_left fun a _ => dif_pos a.isLt

/-- The diagram of a chord diagram of the other part of the library has as many chords. -/
theorem OnCircles.order_ofOther (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    (OnCircles.ofOther D).order = d := by
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  exact order_otherWords v

/-- Different chord diagrams of the other part of the library give different diagrams. -/
theorem OnCircles.ofOther_injective :
    Function.Injective (OnCircles.ofOther (k := k) (d := d)) := by
  intro D D' h
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  obtain ⟨v', rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D'
  rw [ofOther_mk, ofOther_mk] at h
  obtain ⟨r, f, hf, hr⟩ := (mk_eq_mk_iff (isCode_otherWords v') (isCode_otherWords v)).1 h
  have hlt : ∀ a : Fin d, f a < d := fun a => by
    obtain ⟨c, hc⟩ := mem_flat.1 ((mem_flat_otherWords v').2 a.isLt)
    refine (mem_flat_otherWords v).1 (mem_flat.2 ⟨c, ?_⟩)
    rw [hr c]
    exact List.mem_map.2 ⟨a, List.mem_rotate.2 hc, rfl⟩
  let e : Fin d ≃ Fin d := Equiv.ofBijective (fun a => ⟨f a, hlt a⟩) <|
    Finite.injective_iff_bijective.1 fun a b hab => Fin.val_injective <|
      hf _ ((mem_flat_otherWords v').2 a.isLt) _ ((mem_flat_otherWords v').2 b.isLt)
        (congrArg Fin.val hab)
  refine (Canon.FiniteType.ChordDiagram.mk_eq_mk.2 ⟨e, ?_⟩).symm
  rintro (c | c)
  · refine ⟨r c, List.map_injective_iff.2 Fin.val_injective ?_⟩
    show List.map Fin.val ((((v'.word (Sum.inl c)).map e)).rotate (r c)) = otherWords v c
    rw [hr c, otherWords]
    simp only [List.map_rotate, List.map_map]
    rfl
  · exact c.elim0

/-- A function that renames letters into `Fin d`, injectively on a given finite set of `d` of
them, with its inverse. -/
theorem exists_naming {S : Finset ℕ} (hS : S.card = d) :
    ∃ (g : ℕ → Option (Fin d)) (f : Fin d → ℕ), Function.Injective f ∧
      (∀ j, f j ∈ S ∧ g (f j) = some j) ∧ ∀ a ∈ S, ∃ j, g a = some j ∧ f j = a := by
  classical
  let e : {a // a ∈ S} ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using hS)
  refine ⟨fun a => if h : a ∈ S then some (e ⟨a, h⟩) else none, fun j => e.symm j,
    Subtype.val_injective.comp e.symm.injective, fun j => ⟨(e.symm j).2, ?_⟩,
    fun a ha => ⟨e ⟨a, ha⟩, dif_pos ha, by simp⟩⟩
  simp

/-- Words whose letters lie in a named set, renamed. -/
theorem exists_words {S : Finset ℕ} {f : Fin d → ℕ} (hf : ∀ a ∈ S, ∃ j, f j = a)
    (w : Fin k → List ℕ) (hw : ∀ a ∈ flat w, a ∈ S) :
    ∃ u : (Skeleton.circles k).Component → List (Fin d), ∀ c, w c = (u (Sum.inl c)).map f := by
  have h : ∀ c, ∃ u : List (Fin d), w c = u.map f := by
    intro c
    have hc : ∀ a ∈ w c, ∃ j, f j = a := fun a ha => hf a (hw a (mem_flat.2 ⟨c, ha⟩))
    generalize w c = l at hc ⊢
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a l ih =>
      obtain ⟨j, rfl⟩ := hc a List.mem_cons_self
      obtain ⟨u, rfl⟩ := ih fun b hb => hc b (List.mem_cons_of_mem _ hb)
      exact ⟨j :: u, rfl⟩
  choose u hu using h
  exact ⟨Sum.elim u fun c => c.elim0, hu⟩

/-- Every diagram of order `d` comes from the other part of the library. -/
theorem OnCircles.exists_ofOther_eq (D : OnCircles k) (hd : D.order = d) :
    ∃ D', OnCircles.ofOther (d := d) D' = D := by
  obtain ⟨w, hw, rfl⟩ := exists_mk D
  have hS : (flat w).toFinset.card = d := by
    rw [List.card_toFinset]
    rw [order_mk, ← length_flat] at hd
    have := hw.length_flat
    omega
  obtain ⟨_, f, hf, hfS, hsurj⟩ := exists_naming hS
  obtain ⟨u, hu⟩ := exists_words (fun a ha => (hsurj a ha).imp fun _ h => h.2) w
    fun a ha => List.mem_toFinset.2 ha
  refine ⟨.mk ⟨u, fun a => ?_⟩, ofOther_mk_eq hw _ f hf hu⟩
  rw [sum_circles, ← isCode_iff_flat.1 hw (f a) (List.mem_toFinset.1 (hfS a).1), count_flat]
  exact Finset.sum_congr rfl fun c _ => by rw [hu c, List.count_map_of_injective _ _ hf]

variable (k d) in
/-- The chord diagrams with `d` chords of the two parts of the library. -/
def otherEquiv :
    Canon.FiniteType.ChordDiagram (Skeleton.circles k) d ≃ {D : OnCircles k // D.order = d} :=
  Equiv.ofBijective (fun D => ⟨OnCircles.ofOther D, OnCircles.order_ofOther D⟩)
    ⟨fun _ _ h => OnCircles.ofOther_injective (congrArg Subtype.val h),
      fun D => (OnCircles.exists_ofOther_eq D.1 D.2).imp fun _ h => Subtype.ext h⟩

@[simp]
theorem coe_otherEquiv (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    (otherEquiv k d D : OnCircles k) = OnCircles.ofOther D := rfl

section FourTerm

variable (T : FourTermData (Skeleton.circles k) d)

/-- The words of four-term data, in natural numbers. -/
def baseWords : Fin k → List ℕ := fun c => (T.word (Sum.inl c)).map Fin.val

/-- Inserting the travelling end commutes with reading the names as numbers. -/
theorem otherWords_insertWord (c : Fin k) (i : ℕ) (hi : i ≤ (T.word (Sum.inl c)).length) :
    otherWords (T.insertWord (Sum.inl c) i hi) = insertAt (baseWords T) c i T.movingChord := by
  funext c'
  unfold otherWords insertAt baseWords FourTermData.insertWord
  by_cases hc : c' = c
  · subst hc; simp [List.map_insertIdx]
  · simp [Function.update_of_ne hc, Function.update_of_ne (Sum.inl_injective.ne hc)]

/-- Inserting the travelling end gives a Gauss code. -/
theorem isCode_insert (c : Fin k) (i : ℕ) (hi : i ≤ (T.word (Sum.inl c)).length) :
    IsCode (insertAt (baseWords T) c i T.movingChord) :=
  otherWords_insertWord T c i hi ▸ isCode_otherWords _

/-- The diagram with the travelling end at a given place, in this library. -/
theorem ofOther_insert (c : Fin k) (i : ℕ) (hi : i ≤ (T.word (Sum.inl c)).length) :
    OnCircles.ofOther (.mk (T.insertWord (Sum.inl c) i hi)) =
      OnCircles.mk _ (isCode_insert T c i hi) :=
  Subtype.ext (congrArg codes (otherWords_insertWord T c i hi))

end FourTerm

namespace Space

variable (R : Type*) [CommRing R] (k d)

/-- The classes of the diagrams of the other part of the library satisfy the four-term relations. -/
theorem satisfiesFourTerm_ofOther :
    Canon.FiniteType.SatisfiesFourTerm fun D => Space.of R (OnCircles.ofOther (k := k) (d := d) D) := by
  intro T
  obtain ⟨⟨c₁, i₁⟩, ⟨c₂, i₂⟩, hpq, hends⟩ := Finset.card_eq_two.1 T.card_fixedEnds
  rcases c₁ with c₁ | c₁
  swap; · exact c₁.elim0
  rcases c₂ with c₂ | c₂
  swap; · exact c₂.elim0
  rw [hends, Finset.sum_pair hpq]
  have mem : ∀ p ∈ T.fixedEnds, (T.word p.1).get p.2 = T.fixedChord := fun p hp =>
    (Finset.mem_filter.1 hp).2
  have ha₁ := mem ⟨Sum.inl c₁, i₁⟩ (by simp [hends])
  have ha₂ := mem ⟨Sum.inl c₂, i₂⟩ (by simp [hends])
  have hrel : single (OnCircles.mk _ (isCode_insert T c₁ i₁ i₁.isLt.le)) (1 : R) -
      single (OnCircles.mk _ (isCode_insert T c₁ (i₁ + 1) i₁.isLt)) 1 +
      single (OnCircles.mk _ (isCode_insert T c₂ i₂ i₂.isLt.le)) 1 -
      single (OnCircles.mk _ (isCode_insert T c₂ (i₂ + 1) i₂.isLt)) 1 ∈ ChordDiagram.fourTerm R k := by
    refine Submodule.subset_span ⟨baseWords T, T.fixedChord, T.movingChord, c₁, c₂, i₁, i₂,
      isCode_insert T c₁ i₁ i₁.isLt.le, isCode_insert T c₁ (i₁ + 1) i₁.isLt,
      isCode_insert T c₂ i₂ i₂.isLt.le, isCode_insert T c₂ (i₂ + 1) i₂.isLt, ?_, ?_, ?_, rfl⟩
    · simp [baseWords, ← ha₁]
    · simp [baseWords, ← ha₂]
    · simp only [ne_eq, Prod.mk.injEq, not_and]
      rintro rfl h
      exact hpq (congrArg (Sigma.mk _) (Fin.ext h))
  have hz : Space.of R (OnCircles.mk _ (isCode_insert T c₁ i₁ i₁.isLt.le)) -
      Space.of R (OnCircles.mk _ (isCode_insert T c₁ (i₁ + 1) i₁.isLt)) +
      Space.of R (OnCircles.mk _ (isCode_insert T c₂ i₂ i₂.isLt.le)) -
      Space.of R (OnCircles.mk _ (isCode_insert T c₂ (i₂ + 1) i₂.isLt)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hrel
  show Space.of R (OnCircles.ofOther (.mk (T.insertWord (Sum.inl c₁) (i₁ + 1) i₁.isLt))) -
      Space.of R (OnCircles.ofOther (.mk (T.insertWord (Sum.inl c₁) i₁ i₁.isLt.le))) +
      (Space.of R (OnCircles.ofOther (.mk (T.insertWord (Sum.inl c₂) (i₂ + 1) i₂.isLt))) -
      Space.of R (OnCircles.ofOther (.mk (T.insertWord (Sum.inl c₂) i₂ i₂.isLt.le)))) = 0
  rw [ofOther_insert, ofOther_insert, ofOther_insert, ofOther_insert]
  refine neg_eq_zero.1 (Eq.trans ?_ hz)
  abel

/-- The class of a diagram of the other part of the library, in the space of chord diagrams. -/
def ofFramed : FramedChordSpace R (Skeleton.circles k) d →ₗ[R] Space R k :=
  FramedChordSpace.lift _ (satisfiesFourTerm_ofOther k d R)

@[simp]
theorem ofFramed_ofDiagram (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    ofFramed k d R (FramedChordSpace.ofDiagram R D) = Space.of R (OnCircles.ofOther D) :=
  FramedChordSpace.lift_ofDiagram _ _ D

open scoped Classical in
/-- The class in the other part of the library of a diagram: zero unless it has `d` chords. -/
def framedOf (D : OnCircles k) : FramedChordSpace R (Skeleton.circles k) d :=
  if h : D.order = d then FramedChordSpace.ofDiagram R ((otherEquiv k d).symm ⟨D, h⟩) else 0

theorem framedOf_ofOther (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    framedOf k d R (OnCircles.ofOther D) = FramedChordSpace.ofDiagram R D := by
  rw [framedOf, dif_pos (OnCircles.order_ofOther D)]
  exact congrArg _ ((otherEquiv k d).symm_apply_apply D)

theorem fourTerm_le_ker_framedOf :
    ChordDiagram.fourTerm R k ≤ LinearMap.ker (linearCombination R (framedOf k d R)) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, linearCombination_single,
    one_smul]
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
  have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp ha₂).1
  have e₁ := order_mk_insertAt_eq hi₁.le h₁
  have e₂ : (OnCircles.mk _ h₂).order = ((flat w).length + 1) / 2 :=
    order_mk_insertAt_eq (Nat.succ_le_of_lt hi₁) h₂
  have e₃ := order_mk_insertAt_eq hi₂.le h₃
  have e₄ : (OnCircles.mk _ h₄).order = ((flat w).length + 1) / 2 :=
    order_mk_insertAt_eq (Nat.succ_le_of_lt hi₂) h₄
  by_cases hn : ((flat w).length + 1) / 2 = d
  swap
  · simp only [framedOf, dif_neg (e₁ ▸ hn), dif_neg (e₂ ▸ hn), dif_neg (e₃ ▸ hn),
      dif_neg (e₄ ▸ hn), sub_zero, add_zero]
  have hflat : ∀ x, x ∈ flat (insertAt w c₁ i₁ b) ↔ x = b ∨ x ∈ flat w :=
    mem_flat_insertAt w c₁ hi₁.le b
  have hcount : ∀ x, (flat w).count x + (if x = b then 1 else 0) =
      if x = b ∨ x ∈ flat w then 2 else 0 := fun x => by
    rw [← count_flat_insertAt w c₁ hi₁.le b x]
    split_ifs with hx
    · exact isCode_iff_flat.1 h₁ x ((hflat x).2 hx)
    · exact List.count_eq_zero.2 fun h => hx ((hflat x).1 h)
  have hS : (flat (insertAt w c₁ i₁ b)).toFinset.card = d := by
    rw [List.card_toFinset]
    have := h₁.length_flat
    rw [length_flat_insertAt w c₁ hi₁.le b] at this
    omega
  obtain ⟨_, f, hf, hfS, hsurj⟩ := exists_naming hS
  obtain ⟨j, -, hj⟩ := hsurj b (List.mem_toFinset.2 ((hflat b).2 (Or.inl rfl)))
  obtain ⟨j', -, hj'⟩ := hsurj a (List.mem_toFinset.2 ((hflat a).2 (Or.inr
    (mem_flat.2 ⟨c₁, List.mem_of_getElem? ha₁⟩))))
  obtain ⟨u, hu⟩ := exists_words (fun x hx => (hsurj x hx).imp fun _ h => h.2) w
    fun x hx => List.mem_toFinset.2 ((hflat x).2 (Or.inr hx))
  have hab : a ≠ b := by
    rintro rfl
    have hge : 2 ≤ (flat w).count a := by
      rw [count_flat]
      by_cases hc : c₁ = c₂
      · subst hc
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c₁))
        obtain ⟨g₁, g₁'⟩ := List.getElem?_eq_some_iff.mp ha₁
        obtain ⟨g₂, g₂'⟩ := List.getElem?_eq_some_iff.mp ha₂
        have : List.Duplicate a (w c₁) := List.duplicate_iff_exists_distinct_get.2 <| by
          rcases lt_trichotomy i₁ i₂ with h | h | h
          · exact ⟨⟨i₁, g₁⟩, ⟨i₂, g₂⟩, h, g₁'.symm, g₂'.symm⟩
          · exact absurd (by rw [h]) hne
          · exact ⟨⟨i₂, g₂⟩, ⟨i₁, g₁⟩, h, g₂'.symm, g₁'.symm⟩
        exact List.duplicate_iff_two_le_count.1 this
      · have h2 : ∑ c ∈ ({c₁, c₂} : Finset (Fin k)), (w c).count a ≤ ∑ c, (w c).count a :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_pair hc] at h2
        have := List.count_pos_iff.2 (List.mem_of_getElem? ha₁)
        have := List.count_pos_iff.2 (List.mem_of_getElem? ha₂)
        omega
    have := hcount a
    rw [if_pos rfl, if_pos (Or.inl rfl)] at this
    omega
  have hfix : j' ≠ j := by
    rintro rfl
    exact hab (hj'.symm.trans hj)
  let T : FourTermData (Skeleton.circles k) d :=
    ⟨u, j', j, hfix, fun y => by
      rw [sum_circles]
      have h2 : ∑ c, (u (Sum.inl c)).count y = (flat w).count (f y) := by
        rw [count_flat]
        exact Finset.sum_congr rfl fun c _ => by rw [hu c, List.count_map_of_injective _ _ hf]
      rw [h2]
      have := hcount (f y)
      rw [if_pos ((hflat _).1 (List.mem_toFinset.1 (hfS y).1))] at this
      by_cases hy : y = j
      · subst hy
        rw [if_pos hj] at this
        rw [if_pos rfl]
        omega
      · rw [if_neg fun h : f y = b => hy (hf (h.trans hj.symm))] at this
        rw [if_neg hy]
        omega⟩
  have hlen : ∀ c, (u (Sum.inl c)).length = (w c).length := fun c => by
    rw [hu c, List.length_map]
  have key : ∀ (c : Fin k) (i : ℕ) (hi : i ≤ (T.word (Sum.inl c)).length)
      (h : IsCode (insertAt w c i b)),
      framedOf k d R (OnCircles.mk _ h) =
        FramedChordSpace.ofDiagram R (.mk (T.insertWord (Sum.inl c) i hi)) := by
    intro c i hi h
    rw [← framedOf_ofOther k d R (.mk (T.insertWord (Sum.inl c) i hi))]
    refine congrArg _ (OnCircles.ofOther_mk_eq h _ f hf fun c' => ?_).symm
    by_cases hc : c' = c
    · subst hc
      simp [insertAt, FourTermData.insertWord, T, List.map_insertIdx, ← hu, hj]
    · simp [insertAt, FourTermData.insertWord, T, Function.update_of_ne hc,
        Function.update_of_ne (Sum.inl_injective.ne hc), ← hu]
  rw [key c₁ i₁ (le_of_le_of_eq hi₁.le (hlen c₁).symm) h₁,
    key c₁ (i₁ + 1) (le_of_le_of_eq hi₁ (hlen c₁).symm) h₂,
    key c₂ i₂ (le_of_le_of_eq hi₂.le (hlen c₂).symm) h₃,
    key c₂ (i₂ + 1) (le_of_le_of_eq hi₂ (hlen c₂).symm) h₄]
  let p : Σ c, Fin (T.word c).length := ⟨Sum.inl c₁, ⟨i₁, lt_of_lt_of_eq hi₁ (hlen c₁).symm⟩⟩
  let q : Σ c, Fin (T.word c).length := ⟨Sum.inl c₂, ⟨i₂, lt_of_lt_of_eq hi₂ (hlen c₂).symm⟩⟩
  have hpq : p ≠ q := fun h => hne (by
    obtain ⟨hc, hi⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := Sum.inl_injective hc
    exact Prod.ext rfl (congrArg Fin.val (eq_of_heq hi)))
  have hmem : ∀ (c : Fin k) (i : ℕ) (hi : i < (T.word (Sum.inl c)).length),
      (w c)[i]? = some a → (⟨Sum.inl c, ⟨i, hi⟩⟩ : Σ c, Fin (T.word c).length) ∈ T.fixedEnds := by
    intro c i hi ha
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hf ?_⟩
    rw [hj']
    rw [hu c, List.getElem?_map, List.getElem?_eq_getElem hi] at ha
    simpa [T] using ha
  have hends : T.fixedEnds = {p, q} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (hmem _ _ _ ha₁) (Finset.singleton_subset_iff.2 (hmem _ _ _ ha₂)))
    (by rw [T.card_fixedEnds, Finset.card_pair hpq])).symm
  have h4 := FramedChordSpace.satisfiesFourTerm_ofDiagram R T
  rw [hends, Finset.sum_pair hpq] at h4
  refine neg_eq_zero.1 (Eq.trans ?_ h4)
  simp only [FourTermData.insertBefore, FourTermData.insertAfter, p, q]
  abel

/-- The projection to the diagrams with `d` chords, valued in the other part of the library. -/
def toFramed : Space R k →ₗ[R] FramedChordSpace R (Skeleton.circles k) d :=
  Submodule.liftQ _ (linearCombination R (framedOf k d R)) (fourTerm_le_ker_framedOf k d R)

theorem toFramed_of (D : OnCircles k) : toFramed k d R (Space.of R D) = framedOf k d R D :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)

theorem toFramed_ofFramed (x : FramedChordSpace R (Skeleton.circles k) d) :
    toFramed k d R (ofFramed k d R x) = x := by
  refine LinearMap.congr_fun (f := toFramed k d R ∘ₗ ofFramed k d R) (g := LinearMap.id)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  simp [toFramed_of, framedOf_ofOther]

theorem range_ofFramed : LinearMap.range (ofFramed k d R) = Space.degree R k d := by
  rw [LinearMap.range_eq_map, ← FramedChordSpace.span_range_ofDiagram, Submodule.map_span,
    Space.degree, ← Set.range_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨_, OnCircles.order_ofOther D, (ofFramed_ofDiagram k d R D).symm⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨D', rfl⟩ := OnCircles.exists_ofOther_eq D hD
    exact ⟨D', ofFramed_ofDiagram k _ R D'⟩

/-- The part of degree `d` of the space of chord diagrams is the space of framed chord diagrams
with `d` chords of the other part of the library. -/
def degreeEquiv : Space.degree R k d ≃ₗ[R] FramedChordSpace R (Skeleton.circles k) d :=
  (LinearEquiv.ofEq _ _ (range_ofFramed k d R).symm).trans
    (LinearEquiv.ofLeftInverse (f := ofFramed k d R) (g := toFramed k d R)
      (toFramed_ofFramed k d R)).symm

@[simp]
theorem degreeEquiv_apply (x : Space.degree R k d) :
    degreeEquiv k d R x = toFramed k d R x := rfl

@[simp]
theorem coe_degreeEquiv_symm (x : FramedChordSpace R (Skeleton.circles k) d) :
    ((degreeEquiv k d R).symm x : Space R k) = ofFramed k d R x := rfl

end Space

end ChordDiagram

end
