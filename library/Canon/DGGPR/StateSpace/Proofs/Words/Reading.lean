import Canon.DGGPR.StateSpace.Proofs.Words.Family
import Canon.Lyubashenko.Proofs.Bichrome.CutWord

/-!
# Words read with natural families for their coupons

When every coupon of a word is read as a natural family, the word is read as a natural family, and
isotopic words are read alike.

## Main definitions

* `DGGPR.readWord`: a word read beside further strands.
* `DGGPR.IsReadable`: every coupon of the word is read as a natural family.

## Main results

* `DGGPR.IsReadable.isFamily`: a readable word is a natural family.
* `DGGPR.rel_readWord_of_equivalent`: **isotopic words are read alike**.
-/

open Canon Canon.SlicedTangle Lyubashenko.Bichrome

namespace DGGPR

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (J : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → List (TangleEnd κ) → List (Slice κ Coupon))

/-- A generator read beside the strands `M`: coupons are read through `J`. -/
def readGen (M : List (TangleEnd κ)) : Generator κ Coupon → List (Slice κ Coupon)
  | .coupon box => J box M
  | .crossing a b o => [⟨[], .crossing a b o, M⟩]
  | .cup a => [⟨[], .cup a, M⟩]
  | .cap a => [⟨[], .cap a, M⟩]

/-- A word read beside the strands `M`. -/
def readWord (w : List (Slice κ Coupon)) (M : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  w.flatMap fun x => (readGen J (x.right ++ M) x.gen).map (Slice.whisker · x.left [])

variable {J}

theorem readWord_nil (M : List (TangleEnd κ)) : readWord J [] M = [] := rfl

theorem readWord_append (w w' : List (Slice κ Coupon)) (M : List (TangleEnd κ)) :
    readWord J (w ++ w') M = readWord J w M ++ readWord J w' M :=
  List.flatMap_append

theorem readWord_cons (x : Slice κ Coupon) (w : List (Slice κ Coupon)) (M : List (TangleEnd κ)) :
    readWord J (x :: w) M =
      (readGen J (x.right ++ M) x.gen).map (Slice.whisker · x.left []) ++ readWord J w M :=
  rfl

theorem readWord_whisker (w : List (Slice κ Coupon)) (l r M : List (TangleEnd κ)) :
    readWord J (w.map (Slice.whisker · l r)) M =
      (readWord J w (r ++ M)).map (Slice.whisker · l []) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, readWord_cons, ih, readWord_cons, List.map_append, map_whisker_map_whisker]
    simp [Slice.whisker]

/-- A word without coupons is read as it stands. -/
theorem readWord_of_gen {w : List (Slice κ Coupon)}
    (hw : ∀ x ∈ w, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) (M : List (TangleEnd κ)) :
    readWord J w M = w.map (Slice.whisker · [] M) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨l, g, r⟩ := x
    rw [readWord_cons, ih fun y hy => hw y (List.mem_cons_of_mem _ hy)]
    cases g with
    | coupon box => exact absurd rfl (hw _ List.mem_cons_self _ _ box)
    | _ => simp [readGen, Slice.whisker]

variable {red base : κ → Prop} (R : Exchange Coupon red base)

variable (J) in
/-- Every coupon of the word is read as a natural family. -/
def IsReadable (w : List (Slice κ Coupon)) : Prop :=
  ∀ x ∈ w, ∀ (s t : List (TangleEnd κ)) (box : Coupon s t), x.gen = .coupon box →
    IsFamily R s t (J box)

variable {R} {S T : List (TangleEnd κ)} {w w' : List (Slice κ Coupon)}

theorem isReadable_append : IsReadable J R (w ++ w') ↔ IsReadable J R w ∧ IsReadable J R w' := by
  simp only [IsReadable, List.mem_append, or_imp, forall_and]

theorem isReadable_whisker (l r : List (TangleEnd κ)) :
    IsReadable J R (w.map (Slice.whisker · l r)) ↔ IsReadable J R w :=
  ⟨fun h x hx => h (x.whisker l r) (List.mem_map_of_mem hx), fun h x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h y hy⟩

/-- A readable generator is a natural family. -/
theorem isFamily_readGen {g : Generator κ Coupon}
    (h : ∀ (s t : List (TangleEnd κ)) (box : Coupon s t), g = .coupon box →
      IsFamily R s t (J box)) :
    IsFamily R g.src g.tgt (readGen J · g) := by
  have key : ∀ g : Generator κ Coupon, (∀ s t (box : Coupon s t), g ≠ .coupon box) →
      IsFamily R g.src g.tgt fun M => [(⟨[], g, []⟩ : Slice κ Coupon)].map (Slice.whisker · [] M) :=
    fun g hg => .of_plain (.of_gen (by simp [IsPath, Slice.src, Slice.tgt]) fun x hx => by
      obtain rfl := List.mem_singleton.1 hx
      exact hg)
  cases g with
  | coupon box => exact h _ _ box rfl
  | crossing a b o => simpa [Slice.whisker, readGen] using key (.crossing a b o) (by simp)
  | cup a => simpa [Slice.whisker, readGen] using key (.cup a) (by simp)
  | cap a => simpa [Slice.whisker, readGen] using key (.cap a) (by simp)

/-- **A readable word is a natural family.** -/
theorem IsReadable.isFamily : ∀ {w : List (Slice κ Coupon)} {S : List (TangleEnd κ)},
    IsPath S w T → IsReadable J R w → IsFamily R S T (readWord J w)
  | [], _, h, _ => by
    obtain rfl := h
    exact .of_plain (.nil _)
  | ⟨l, g, r⟩ :: w, _, ⟨rfl, h⟩, hw =>
    (((isFamily_readGen (hw _ List.mem_cons_self)).right r).left l).comp
      (IsReadable.isFamily h fun y hy => hw y (List.mem_cons_of_mem _ hy))

theorem IsReadable.of_gen (hw : ∀ x ∈ w, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) :
    IsReadable J R w :=
  fun x hx s t box h => absurd h (hw x hx s t box)

/-- **The two sides of a move are read alike.** -/
theorem rel_readWord_of_move (hm : IsotopyMove w w') (hS : IsPath S w T) (hS' : IsPath S w' T)
    (hw : IsReadable J R w) {M : List (TangleEnd κ)} (hM : IsBased base M) :
    R.Rel (S ++ M) (T ++ M) (readWord J w M) (readWord J w' M) := by
  have plain : (∀ x ∈ w, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) →
      (∀ x ∈ w', ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) →
      R.Rel (S ++ M) (T ++ M) (readWord J w M) (readWord J w' M) := fun h h' => by
    rw [readWord_of_gen h, readWord_of_gen h']
    refine R.isotopic ((hM.append_left _).append_right _) ((IsPlain.of_gen hS h).right M) ?_
    simpa using (WordIsotopic.of_move hm hS hS').whisker [] M
  rcases hm with hm | ⟨p, q, box, x, o, rfl, rfl⟩ | ⟨p, q, box, rfl, rfl⟩
  · cases hm with
    | interchange g h m =>
      obtain rfl : S = g.src ++ (m ++ h.src) := by simpa [Slice.src] using hS.1.symm
      obtain rfl : g.tgt ++ (m ++ h.tgt) = T := by simpa [Slice.tgt, IsPath] using hS.2.2
      have hg := isFamily_readGen (hw _ List.mem_cons_self)
      have hh := isFamily_readGen (hw _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simpa [readWord_cons, readWord] using hg.interchange hh m hM
    | _ => exact plain (by simp) (by simp)
  · obtain rfl : S = x :: p := by simpa [Slice.src, Generator.src] using hS.1.symm
    have hf := hw _ List.mem_cons_self p q box rfl
    obtain rfl : T = q ++ [x] := IsPath.tgt_unique hS
      ⟨by simp [Slice.src, Generator.src],
        by simpa [Slice.tgt, Generator.tgt] using isPath_passRight (Coupon := Coupon) x o q⟩
    have hp : ∀ z : List (TangleEnd κ), readWord J (passRight x o z) M =
        (passRight x o z).map (Slice.whisker · [] M) := fun z =>
      readWord_of_gen (fun y hy s t box h => by
        obtain ⟨a, b, e⟩ := gen_ne_coupon_of_mem_passRight x o hy
        simp [e] at h) M
    have e := hf.slide x o hM
    simpa [readWord_cons, readWord_append, hp, readGen, readWord_nil] using e
  · have hf := hw ⟨dualEnds q, .coupon box, dualEnds p⟩ (by simp) p q box rfl
    have hp : IsPath (dualEnds q) ((cupsWord (Coupon := Coupon) p).map
        (Slice.whisker · (dualEnds q) []) ++ ⟨dualEnds q, .coupon box, dualEnds p⟩ ::
          (capsWord (dualEnds q)).map (Slice.whisker · [] (dualEnds p))) (dualEnds p) := by
      simpa [rightTurn, Slice.whisker] using isPath_rightTurn (w := [⟨[], .coupon box, []⟩])
        (show IsPath p _ q by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    obtain rfl : S = dualEnds q := IsPath.src_unique (by simp) hS hp
    obtain rfl : T = dualEnds p := IsPath.tgt_unique hS hp
    have hcups : ∀ z N : List (TangleEnd κ), readWord J (cupsWord z) N =
        (cupsWord z).map (Slice.whisker · [] N) := fun z N =>
      readWord_of_gen (fun y hy s t box h => by
        obtain ⟨a, e⟩ := exists_cup_of_mem_cupsWord hy
        simp [e] at h) N
    have hcaps : ∀ z N : List (TangleEnd κ), readWord J (capsWord z) N =
        (capsWord z).map (Slice.whisker · [] N) := fun z N =>
      readWord_of_gen (fun y hy s t box h => by
        obtain ⟨a, e⟩ := exists_cap_of_mem_capsWord hy
        simp [e] at h) N
    have e := hf.turn hM
    simp only [rightTurned, leftTurned] at e
    simpa only [readWord_cons, readWord_append, readWord_whisker, hcups, hcaps, readGen,
      map_whisker_map_whisker, List.append_nil, List.nil_append] using e

/-- The two sides of a move have the same coupons. -/
theorem isReadable_iff_of_move (hm : IsotopyMove w w') :
    IsReadable J R w ↔ IsReadable J R w' := by
  have hp : ∀ (x : TangleEnd κ) (o : Bool) (z : List (TangleEnd κ)),
      IsReadable J R (passRight x o z) := fun x o z => .of_gen fun y hy s t box h => by
    obtain ⟨a, b, e⟩ := gen_ne_coupon_of_mem_passRight x o hy
    simp [e] at h
  have hcups : ∀ z l r : List (TangleEnd κ),
      IsReadable J R ((cupsWord z).map (Slice.whisker · l r)) := fun z l r =>
    (isReadable_whisker l r).2 (.of_gen fun y hy s t box h => by
      obtain ⟨a, e⟩ := exists_cup_of_mem_cupsWord hy
      simp [e] at h)
  have hcaps : ∀ z l r : List (TangleEnd κ),
      IsReadable J R ((capsWord z).map (Slice.whisker · l r)) := fun z l r =>
    (isReadable_whisker l r).2 (.of_gen fun y hy s t box h => by
      obtain ⟨a, e⟩ := exists_cap_of_mem_capsWord hy
      simp [e] at h)
  have hcons : ∀ (x : Slice κ Coupon) (v : List (Slice κ Coupon)),
      IsReadable J R (x :: v) ↔ IsReadable J R [x] ∧ IsReadable J R v := fun x v =>
    isReadable_append (w := [x])
  rcases hm with hm | ⟨p, q, box, x, o, rfl, rfl⟩ | ⟨p, q, box, rfl, rfl⟩
  · cases hm with
    | interchange g h m =>
      simp only [IsReadable, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact and_comm
    | _ => exact iff_of_true (.of_gen (by simp)) (.of_gen (by simp))
  · rw [hcons, isReadable_append]
    simp only [hp, and_true, true_and]
    simp [IsReadable]
  · rw [isReadable_append, isReadable_append, hcons]
    conv_rhs => rw [hcons]
    simp only [hcups, hcaps, and_true, true_and]
    simp [IsReadable]

/-- The place of a move in a word. -/
theorem exists_window {b a : List (Slice κ Coupon)} {l r : List (TangleEnd κ)}
    (hm : IsotopyMove w w') (h : IsPath S (b ++ (w.map (Slice.whisker · l r) ++ a)) T)
    (h' : IsPath S (b ++ (w'.map (Slice.whisker · l r) ++ a)) T) :
    ∃ s t, IsPath S b (l ++ (s ++ r)) ∧ IsPath s w t ∧ IsPath s w' t ∧
      IsPath (l ++ (t ++ r)) a T := by
  obtain ⟨P, hb, hwa⟩ := isPath_append_iff.1 h
  obtain ⟨Q, hwm, ha⟩ := isPath_append_iff.1 hwa
  obtain ⟨P', hb', hwa'⟩ := isPath_append_iff.1 h'
  obtain ⟨Q', hwm', ha'⟩ := isPath_append_iff.1 hwa'
  obtain rfl := IsPath.tgt_unique hb hb'
  obtain rfl : Q = Q' := by
    cases a with
    | nil => exact (ha : Q = T).trans (ha' : Q' = T).symm
    | cons y a => exact ha.1.symm.trans ha'.1
  have hw : w ≠ [] := by
    rcases hm with hm | ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · cases hm <;> simp
    · simp
    · simp
  obtain ⟨s, t, hp, rfl, rfl⟩ := exists_isPath_of_map_whisker hw hwm
  refine ⟨s, t, hb, hp, ?_, ha⟩
  by_cases hw' : w' = []
  · subst hw'
    exact List.append_cancel_right (List.append_cancel_left (hwm' : l ++ (s ++ r) = l ++ (t ++ r)))
  · obtain ⟨s', t', hp', hs, ht⟩ := exists_isPath_of_map_whisker hw' hwm'
    obtain rfl : s = s' := List.append_cancel_right (List.append_cancel_left hs)
    obtain rfl : t = t' := List.append_cancel_right (List.append_cancel_left ht)
    exact hp'

theorem isReadable_iff_of_equivalent {d d' : SlicedTangle κ Coupon S T} (h : d.Equivalent d') :
    IsReadable J R d.slices ↔ IsReadable J R d'.slices := by
  induction h with
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'
  | rel x y hxy =>
    obtain ⟨b, a, w, w', l, r, hm, hx, hy⟩ := hxy
    rw [hx, hy]
    simp only [isReadable_append, isReadable_whisker, isReadable_iff_of_move hm]

/-- **Isotopic readable words are read alike.** -/
theorem rel_readWord_of_equivalent {d d' : SlicedTangle κ Coupon S T} (h : d.Equivalent d')
    {M : List (TangleEnd κ)} (hM : IsBased base M) (hd : IsReadable J R d.slices) :
    R.Rel (S ++ M) (T ++ M) (readWord J d.slices M) (readWord J d'.slices M) := by
  induction h with
  | refl x => exact R.refl ((hd.isFamily x.isPath).plain hM)
  | symm x y h ih => exact R.symm (ih ((isReadable_iff_of_equivalent h).2 hd))
  | trans x y z h _ ih ih' => exact R.trans (ih hd) (ih' ((isReadable_iff_of_equivalent h).1 hd))
  | rel x y hxy =>
    obtain ⟨b, a, w, w', l, r, hm, hx, hy⟩ := hxy
    obtain ⟨p, q, hb, hw, hw', ha⟩ := exists_window hm (hx ▸ x.isPath) (hy ▸ y.isPath)
    rw [hx] at hd ⊢
    rw [hy]
    simp only [isReadable_append, isReadable_whisker] at hd
    have e := Exchange.left l (rel_readWord_of_move hm hw hw' hd.2.1 (hM.append_left r))
    simp only [readWord_append, readWord_whisker]
    exact R.append (R.refl ((hd.1.isFamily hb).plain hM)) (R.append (Exchange.cast e (by simp)
      (by simp)) (R.refl ((hd.2.2.isFamily ha).plain hM)))

end DGGPR
