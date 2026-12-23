/-
Common slots for the legs of two families of descending arcs in levels.
-/
import Canon.Lemmas.Logic.QuickDecide
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CrossinglessPair
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Common slots

Two families of descending arcs with the same numbered ends have common slots when one order of
the slots makes both unlinked and, wherever two legs exchange their places on the way to their
slots, the same leg is below in both.  Families whose arcs lie alike in levels have them: the
slots follow the levels.  So have two families that differ as before and after a saddle in one
level: there one end moves across those of the other side, and the order of the pair that is kept
apart and the direction of one of the arcs that cross are free to make the crossings agree.

## Main definitions

* `FloerLinks.HeldLayered.CommonSlots`: common slots.

## Main results

* `FloerLinks.HeldLayered.exists_commonSlots_of_alike`: arcs that lie alike have them.
* `FloerLinks.HeldLayered.exists_commonSlots_of_pair`: the two sides of a saddle have them.
-/

noncomputable section

open Set Function Canon.Link.DescendingArcs

namespace FloerLinks.HeldLayered

variable {L L' : Canon.Link} {c : ℝ × ℝ} {r : ℝ} {m m' n : ℕ}

/-- One order of slots for the ends of two families: both are unlinked, and of two legs that
exchange their places the same one is below in both. -/
structure CommonSlots (A : L.DescendingArcs c r m) (A' : L'.DescendingArcs c r m')
    (σ : Fin n ≃ Fin m × Bool) (σ' : Fin n ≃ Fin m' × Bool) (p : Equiv.Perm (Fin n)) : Prop where
  /-- The first family is unlinked. -/
  unlinked : IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ)
  /-- The second family is unlinked. -/
  unlinked' : IsUnlinked fun x => ((p (σ'.symm x) : ℕ) : ℝ)
  /-- Exchanged legs have one below. -/
  below_eq : ∀ i l, i ≠ l → (p i < p l ↔ l < i) → A.legBelow σ i l = A'.legBelow σ' i l

/-- The value of `y` is between those of `x` and `x'`. -/
private abbrev Between {α : Type*} (f : α → ℕ) (x x' y : α) : Prop :=
  f x ≤ f y ∧ f y ≤ f x' ∨ f x' ≤ f y ∧ f y ≤ f x

/-- An order of the numbers by keys, and within a key by given different numbers. -/
theorem exists_slotPerm (key : Fin n → ℕ) {Q : Fin n → Fin n} (hQ : Injective Q) :
    ∃ p : Equiv.Perm (Fin n), ∀ i l, p i < p l ↔ key i < key l ∨ key i = key l ∧ Q i < Q l := by
  let K : Fin n → ℕ ×ₗ Fin n := fun i => toLex (key i, Q i)
  have hK : Injective K := fun i l h => hQ (Prod.ext_iff.1 (toLex.injective h)).2
  refine ⟨(Tuple.sort K).symm, fun i l => ?_⟩
  have hmono : StrictMono (K ∘ Tuple.sort K) :=
    (Tuple.monotone_sort K).strictMono_of_injective (hK.comp (Tuple.sort K).injective)
  rw [← hmono.lt_iff_lt]
  simp [K, Prod.Lex.toLex_lt_toLex]

/-- The two ends of an arc. -/
private theorem eq_or_flag (σ : Fin n ≃ Fin m × Bool) {i l : Fin n} (h : (σ l).1 = (σ i).1) :
    l = i ∨ (σ l).2 = !(σ i).2 := by
  by_cases hb : (σ l).2 = (σ i).2
  · exact .inl (σ.injective (Prod.ext h hb))
  · exact .inr (by revert hb; cases (σ l).2 <;> cases (σ i).2 <;> simp)

/-- Slots ordered by levels unlink arcs that are unlinked within each level. -/
theorem isUnlinked_of_levels {σ : Fin n ≃ Fin m × Bool} {p : Equiv.Perm (Fin n)} {key : Fin n → ℕ}
    {Q : Fin n → Fin n} {μ : Fin m → ℕ}
    (hp : ∀ i l, p i < p l ↔ key i < key l ∨ key i = key l ∧ Q i < Q l)
    (hμ : ∀ i, key i = μ (σ i).1)
    (h : ∀ i i' l l', key i = key l → (σ i').1 = (σ i).1 → i' ≠ i → (σ l).1 ≠ (σ i).1 →
      (σ l').1 = (σ l).1 → l' ≠ l →
        (Between (fun x => (Q x : ℕ)) i i' l ↔ Between (fun x => (Q x : ℕ)) i i' l')) :
    IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ) := by
  intro j j' hne
  simp only [mem_uIcc, Nat.cast_le, Fin.val_fin_le]
  have hkey : ∀ j b, key (σ.symm (j, b)) = μ j := fun j b => by rw [hμ, Equiv.apply_symm_apply]
  have hle : ∀ x y, p x ≤ p y ↔ key x < key y ∨ key x = key y ∧ (Q x : ℕ) ≤ Q y := fun x y => by
    rw [← not_lt, hp, Fin.lt_def]
    omega
  by_cases hk : μ j = μ j'
  · have := h (σ.symm (j, false)) (σ.symm (j, true)) (σ.symm (j', false)) (σ.symm (j', true))
      (by simp [hkey, hk]) (by simp) (σ.symm.injective.ne (by simp)) (by simpa using hne.symm)
      (by simp) (σ.symm.injective.ne (by simp))
    simpa [Between, hle, hkey, hk] using this
  · simp only [hle, hkey]
    omega

/-- Legs of different arcs: that of the earlier arc is below. -/
theorem legBelow_of_arc_ne (A : L.DescendingArcs c r m) (σ : Fin n ≃ Fin m × Bool) {i l : Fin n}
    (h : (σ i).1 ≠ (σ l).1) : A.legBelow σ i l = decide ((σ i).1 < (σ l).1) := by
  simp [legBelow, legTable, h]

/-- With the roles exchanged the leg below changes. -/
theorem legBelow_comm (A : L.DescendingArcs c r m) (σ : Fin n ≃ Fin m × Bool) {i l : Fin n}
    (h : i ≠ l) : A.legBelow σ l i = !A.legBelow σ i l := by
  by_cases ha : (σ i).1 = (σ l).1
  · have hb := (eq_or_flag σ ha.symm).resolve_left h.symm
    simp only [legBelow, legTable, ha, lt_self_iff_false, decide_false, Bool.false_or, decide_true,
      Bool.true_and, hb]
    cases decide (A.dir (σ l).1 = 1) <;> cases (σ i).2 <;> rfl
  · rw [legBelow_of_arc_ne A σ ha, legBelow_of_arc_ne A σ (Ne.symm ha)]
    rcases lt_or_gt_of_ne ha with g | g <;> simp [g, g.not_gt]

/-- **Arcs that lie alike in levels have common slots.** -/
theorem exists_commonSlots_of_alike (A : L.DescendingArcs c r m) (A' : L'.DescendingArcs c r m)
    (σ : Fin n ≃ Fin m × Bool) : ∃ p, CommonSlots A A' σ σ p := by
  obtain ⟨p, hp⟩ := exists_slotPerm (fun i => ((σ i).1 : ℕ)) (Q := id) injective_id
  have hu : IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ) :=
    isUnlinked_of_levels (μ := fun j => (j : ℕ)) hp (fun _ => rfl)
      fun i i' l l' h _ _ hne => absurd (Fin.ext h).symm hne
  refine ⟨p, hu, hu, fun i l hil hswap => ?_⟩
  have ha : (σ i).1 ≠ (σ l).1 := fun e => by
    rw [hp] at hswap
    simp only [e, lt_self_iff_false, true_and, false_or, id] at hswap
    rcases lt_or_gt_of_ne hil with g | g
    exacts [(hswap.1 g).asymm g, (hswap.2 g).asymm g]
  rw [legBelow_of_arc_ne A σ ha, legBelow_of_arc_ne A' σ ha]

/-- The arcs in another order and read in other directions, where this leaves them descending:
arcs that change their order have apart shadows and arcs read backwards are simple. -/
@[simps]
def reorder (A : L.DescendingArcs c r m) (π : Equiv.Perm (Fin m)) (d : Fin m → ℝ)
    (hd : ∀ j, d j = 1 ∨ d j = -1)
    (hπ : ∀ j j', j < j' → π j < π j' ∨ ∀ s ∈ Icc (A.lo (π j)) (A.hi (π j)),
      ∀ u ∈ Icc (A.lo (π j')) (A.hi (π j')),
        L.shadow (A.comp (π j)) s ≠ L.shadow (A.comp (π j')) u)
    (hsimple : ∀ j, d j = A.dir (π j) ∨
      InjOn (L.shadow (A.comp (π j))) (Icc (A.lo (π j)) (A.hi (π j))) ∧
        ∀ s ∈ Icc (A.lo (π j)) (A.hi (π j)), deriv (L.shadow (A.comp (π j))) s ≠ 0) :
    L.DescendingArcs c r m where
  comp j := A.comp (π j)
  lo j := A.lo (π j)
  hi j := A.hi (π j)
  dir := d
  dir_eq := hd
  radius_pos := A.radius_pos
  lo_lt j := A.lo_lt (π j)
  hi_lt j := A.hi_lt (π j)
  cover i s hs := by
    obtain ⟨j, hj, hk⟩ := A.cover i s hs
    exact ⟨π.symm j, by simpa using hj, by simpa using hk⟩
  inj j j' s hs u hu h := (A.inj _ _ s hs u hu h).imp_left fun e => π.injective e
  mem_open j := A.mem_open (π j)
  sqDist_lo j := A.sqDist_lo (π j)
  sqDist_hi j := A.sqDist_hi (π j)
  speed_lo j := A.speed_lo (π j)
  speed_hi j := A.speed_hi (π j)
  rim_injective j j' s hs u hu h :=
    (A.rim_injective _ _ s hs u hu h).imp_left fun e => π.injective e
  later_higher j j' s hs u hu hord h := by
    rcases hord with g | ⟨rfl, g⟩
    · rcases hπ j j' g with f | f
      · exact A.later_higher _ _ s hs u hu (.inl f) h
      · exact absurd h (f s hs u hu)
    · rcases hsimple j with f | f
      · exact A.later_higher _ _ s hs u hu (.inr ⟨rfl, f ▸ g⟩) h
      · exact absurd (f.1 hs hu h ▸ g) (lt_irrefl _)
  steady j s hs := by
    rcases hsimple j with f | f
    · exact (f ▸ A.steady (π j) s hs)
    · exact .inl (f.2 s hs)

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin
  QuickDecide.forallFunSucc QuickDecide.forallFunZero

set_option synthInstance.maxSize 1000 in
/-- Four slots for a saddle: in the order `q` the pairs of equal sides and those of `β` are both
unlinked, and the pairs out of order have one end in common and the other on the other side. -/
private def goodSlots (s : Fin 4 → Bool) (β q : Fin 4 → Fin 4) : Bool :=
  decide (∀ x y, q x = q y → x = y) &&
  decide (∀ x x', x' ≠ x → s x' = s x → ∀ y, s y ≠ s x → ∀ y', y' ≠ y → s y' = s y →
    (Between (fun z => (q z : ℕ)) x x' y ↔ Between (fun z => (q z : ℕ)) x x' y')) &&
  decide (∀ x y, y ≠ x → y ≠ β x →
    (Between (fun z => (q z : ℕ)) x (β x) y ↔ Between (fun z => (q z : ℕ)) x (β x) (β y))) &&
  decide (∃ M, ∀ x y, x < y → q y < q x → x = M ∧ s y ≠ s M ∨ y = M ∧ s x ≠ s M)

private theorem exists_goodSlots : ∀ (β : Fin 4 → Fin 4), (∀ x, β (β x) = x) →
    ∀ s : Fin 4 → Bool, (∀ x, s (β x) ≠ s x) → ¬ (s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 2 ≠ s 3) →
      ∃ q ∈ [![0, 1, 2, 3], ![0, 3, 1, 2], ![2, 0, 1, (3 : Fin 4)]],
        goodSlots s β q = true := by
  decide +kernel

/-- Arcs in levels, two of them in one: with legs in different levels the lower is below. -/
private theorem legBelow_of_level (A : L.DescendingArcs c r m) {σ : Fin n ≃ Fin m × Bool}
    {key : Fin n → ℕ} {μ : Fin m → ℕ} {k : ℕ} (hμ : ∀ i, key i = μ (σ i).1)
    (hlt : ∀ i j, i < j → μ i < μ j ∨ μ i = k ∧ μ j = k) {i l : Fin n} (h : key i ≠ key l) :
    A.legBelow σ i l = decide (key i < key l) := by
  rw [hμ, hμ] at h ⊢
  rw [legBelow_of_arc_ne A σ fun e => h (congrArg μ e)]
  rcases lt_or_gt_of_ne fun e : (σ i).1 = (σ l).1 => h (congrArg μ e) with g | g <;>
    rcases hlt _ _ g with e | ⟨e, e'⟩
  · simp [g, e]
  · exact absurd (e.trans e'.symm) h
  · simp [g.not_gt, e.not_gt]
  · exact absurd (e'.trans e.symm) h

/-- **The two sides of a saddle in levels have common slots**, the pair that is kept apart in a
suitable order and one arc of the other pair in a suitable direction. -/
theorem exists_commonSlots_of_pair (A : L.DescendingArcs c r m) (A' : L'.DescendingArcs c r m')
    {σ : Fin n ≃ Fin m × Bool} {σ' : Fin n ≃ Fin m' × Bool} {key : Fin n → ℕ} {k : ℕ}
    {μ : Fin m → ℕ} {μ' : Fin m' → ℕ} (hμ : ∀ i, key i = μ (σ i).1)
    (hμ' : ∀ i, key i = μ' (σ' i).1)
    (hlt : ∀ i j, i < j → μ i < μ j ∨ μ i = k ∧ μ j = k)
    (hlt' : ∀ i j, i < j → μ' i < μ' j ∨ μ' i = k ∧ μ' j = k) {a b : Fin m} {a' b' : Fin m'}
    (hab : a ≠ b) (ha : ∀ j, μ j = k ↔ j = a ∨ j = b) (ha' : ∀ j, μ' j = k ↔ j = a' ∨ j = b')
    (hsep : ∀ s ∈ Icc (A.lo a) (A.hi a), ∀ u ∈ Icc (A.lo b) (A.hi b),
      L.shadow (A.comp a) s ≠ L.shadow (A.comp b) u)
    (hinj : ∀ j, μ' j = k → InjOn (L'.shadow (A'.comp j)) (Icc (A'.lo j) (A'.hi j)) ∧
      ∀ s ∈ Icc (A'.lo j) (A'.hi j), deriv (L'.shadow (A'.comp j)) s ≠ 0)
    (side : Fin n → Bool)
    (hside : ∀ i l, key i = k → key l = k → (side i = side l ↔ (σ i).1 = (σ l).1))
    (hside' : ∀ i l, key i = k → (σ' l).1 = (σ' i).1 → l ≠ i → side l ≠ side i)
    (hcirc : ∀ ι : Fin 4 → Fin n, StrictMono ι → (∀ x, key (ι x) = k) →
      ¬ (side (ι 0) ≠ side (ι 1) ∧ side (ι 1) ≠ side (ι 2) ∧ side (ι 2) ≠ side (ι 3))) :
    ∃ (A₂ : L.DescendingArcs c r m) (σ₂ : Fin n ≃ Fin m × Bool)
      (A'₂ : L'.DescendingArcs c r m') (p : Equiv.Perm (Fin n)),
      (∀ i, A₂.comp (σ₂ i).1 = A.comp (σ i).1 ∧ A₂.endParam (σ₂ i) = A.endParam (σ i) ∧
        (σ₂ i).2 = (σ i).2) ∧
      (∀ i l, (σ₂ i).1 = (σ₂ l).1 ↔ (σ i).1 = (σ l).1) ∧
      (∀ i, A'₂.comp (σ' i).1 = A'.comp (σ' i).1 ∧ A'₂.endParam (σ' i) = A'.endParam (σ' i)) ∧
      CommonSlots A₂ A'₂ σ₂ σ' p := by
  classical
  -- the four ends in the level
  set S := Finset.univ.filter fun i => key i = k with hS
  have hmem : ∀ {i}, i ∈ S ↔ key i = k := by simp [hS]
  have hcard : S.card = 4 := by
    have : S = (({a, b} : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)).image σ.symm := by
      ext i
      simp [hS, hμ, ha, Equiv.symm_apply_eq]
    rw [this, Finset.card_image_of_injective _ σ.symm.injective, Finset.card_product,
      Finset.card_pair hab]
    rfl
  let ι : Fin 4 → Fin n := fun x => S.orderIsoOfFin hcard x
  have hι : StrictMono ι := fun x y h => (S.orderIsoOfFin hcard).strictMono h
  have hιk : ∀ x, key (ι x) = k := fun x => hmem.1 (S.orderIsoOfFin hcard x).2
  have hsurj : ∀ i, key i = k → ∃ x, ι x = i := fun i h =>
    ⟨(S.orderIsoOfFin hcard).symm ⟨i, hmem.2 h⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨i, hmem.2 h⟩)⟩
  let mate' : Fin n → Fin n := fun i => σ'.symm ((σ' i).1, !(σ' i).2)
  have hmate : ∀ i, key (mate' i) = key i := fun i => by simp [mate', hμ']
  have hmate_ne : ∀ i, mate' i ≠ i := fun i h => by
    have := congrArg (fun i => (σ' i).2) h
    simp [mate'] at this
  choose β hβ using fun x => hsurj (mate' (ι x)) ((hmate _).trans (hιk x))
  have hββ : ∀ x, β (β x) = x := fun x => hι.injective (by simp [hβ, mate'])
  obtain ⟨q, -, hq⟩ := exists_goodSlots β hββ (fun x => side (ι x))
    (fun x => by
      rw [hβ]
      exact hside' _ _ (hιk x) (by simp [mate']) (hmate_ne _))
    (hcirc ι hι hιk)
  simp only [goodSlots, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hq
  obtain ⟨hqinj, hqA, hqB, x₀, hM⟩ := hq
  let Q : Fin n → Fin n := fun i => if h : key i = k then ι (q (hsurj i h).choose) else i
  have hQ : ∀ x, Q (ι x) = ι (q x) := fun x => by
    simp only [Q, dif_pos (hιk x)]
    rw [hι.injective (hsurj (ι x) (hιk x)).choose_spec]
  have hQinj : Injective Q := fun i l h => by
    by_cases hi : key i = k <;> by_cases hl : key l = k
    · obtain ⟨x, rfl⟩ := hsurj i hi
      obtain ⟨y, rfl⟩ := hsurj l hl
      rw [hQ, hQ] at h
      rw [hqinj x y (hι.injective h)]
    · obtain ⟨x, rfl⟩ := hsurj i hi
      exact absurd (by rw [← hιk (q x), ← hQ, h]; simp [Q, hl]) hl
    · obtain ⟨y, rfl⟩ := hsurj l hl
      exact absurd (by rw [← hιk (q y), ← hQ, ← h]; simp [Q, hi]) hi
    · simpa [Q, hi, hl] using h
  obtain ⟨p, hp⟩ := exists_slotPerm key hQinj
  have hQle : ∀ x y, (Q (ι x) : ℕ) ≤ Q (ι y) ↔ (q x : ℕ) ≤ q y := fun x y => by
    rw [hQ, hQ, Fin.val_fin_le, hι.le_iff_le, Fin.val_fin_le]
  -- the moving end, the other arcs and the leg below
  set M := ι x₀ with hMdef
  obtain ⟨o, hoM, ho⟩ : ∃ o, o ≠ (σ M).1 ∧ ∀ j, μ j = k → j = (σ M).1 ∨ j = o := by
    rcases (ha _).1 ((hμ M).symm.trans (hιk x₀)) with e | e
    · exact ⟨b, by rw [e]; exact hab.symm, fun j hj => by rw [e]; exact (ha j).1 hj⟩
    · exact ⟨a, by rw [e]; exact hab, fun j hj => by rw [e]; exact ((ha j).1 hj).symm⟩
  obtain ⟨o', ho'⟩ : ∃ o', ∀ j, μ' j = k → j = (σ' M).1 ∨ j = o' := by
    rcases (ha' _).1 ((hμ' M).symm.trans (hιk x₀)) with e | e
    · exact ⟨b', fun j hj => by rw [e]; exact (ha' j).1 hj⟩
    · exact ⟨a', fun j hj => by rw [e]; exact ((ha' j).1 hj).symm⟩
  set X := decide ((σ' M).1 < o') with hX
  set π : Equiv.Perm (Fin m) :=
    if decide ((σ M).1 < o) = X then 1 else Equiv.swap (σ M).1 o with hπdef
  have hok : μ o = k := by
    have hMk : μ (σ M).1 = k := (hμ M).symm.trans (hιk x₀)
    rcases (ha _).1 hMk with e | e
    · exact (ho b ((ha b).2 (.inr rfl))).elim (fun h => absurd (h.trans e) hab.symm)
        fun h => h ▸ (ha b).2 (.inr rfl)
    · exact (ho a ((ha a).2 (.inl rfl))).elim (fun h => absurd (h.trans e) hab)
        fun h => h ▸ (ha a).2 (.inl rfl)
  have hμπ : ∀ j, μ (π j) = μ j := fun j => by
    rw [hπdef]
    split_ifs
    · rfl
    · rcases eq_or_ne j (σ M).1 with rfl | h₁
      · rw [Equiv.swap_apply_left, hok, ← hμ, hιk]
      rcases eq_or_ne j o with rfl | h₂
      · rw [Equiv.swap_apply_right, hok, ← hμ, hιk]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  let A₂ := reorder A π (fun j => A.dir (π j)) (fun j => A.dir_eq _) (fun j j' g => by
    rcases lt_trichotomy (π j) (π j') with f | f | f
    · exact .inl f
    · exact absurd (π.injective f) g.ne
    · refine .inr ?_
      rcases hlt j j' g with e | ⟨e, e'⟩
      · rcases hlt _ _ f with f' | ⟨f₁, f₂⟩
        · exact absurd f' (by rw [hμπ, hμπ]; exact e.not_gt)
        · rw [hμπ] at f₁ f₂
          exact absurd (f₂.trans f₁.symm) e.ne
      · rw [← hμπ] at e e'
        rcases (ha _).1 e with h₁ | h₁ <;> rcases (ha _).1 e' with h₂ | h₂ <;> rw [h₁, h₂]
        · exact absurd (h₁.trans h₂.symm) (π.injective.ne g.ne)
        · exact hsep
        · exact fun s hs u hu => (hsep u hu s hs).symm
        · exact absurd (h₁.trans h₂.symm) (π.injective.ne g.ne))
    fun j => .inl rfl
  let σ₂ : Fin n ≃ Fin m × Bool := σ.trans (π.symm.prodCongr (Equiv.refl Bool))
  have hμ₂ : ∀ i, key i = μ (σ₂ i).1 := fun i => by
    rw [hμ i, ← hμπ (σ₂ i).1]
    simp [σ₂]
  let d : Fin m' → ℝ := update A'.dir (σ' M).1 (if X = !(σ' M).2 then 1 else -1)
  let A'₂ := reorder A' 1 d (fun j => by
      simp only [d, update_apply]; split_ifs <;> first | exact A'.dir_eq j | simp)
    (fun j j' g => .inl g) fun j => by
      rcases eq_or_ne j (σ' M).1 with rfl | h
      · exact .inr (hinj _ ((hμ' M).symm.trans (hιk x₀)))
      · exact .inl (by simp [d, h])
  -- at the moving end and the other side one leg is below
  have hA : ∀ y, key y = k → side y ≠ side M → A₂.legBelow σ₂ M y = X := fun y hy hys => by
    have hne : (σ y).1 ≠ (σ M).1 := fun e => hys ((hside y M hy (hιk x₀)).2 e)
    have hyo : (σ y).1 = o := (ho _ ((hμ y).symm.trans hy)).resolve_left hne
    rw [legBelow_of_arc_ne A₂ σ₂ (by simpa [σ₂] using hne.symm)]
    simp only [σ₂, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, hyo, hπdef]
    by_cases g : decide ((σ M).1 < o) = X
    · rw [if_pos g, ← g]
      exact decide_eq_decide.2 Iff.rfl
    · rw [if_neg g, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      revert g
      rcases lt_or_gt_of_ne hoM with f | f <;> cases X <;> simp [f, f.not_gt]
  have hA' : ∀ y, key y = k → side y ≠ side M → A'₂.legBelow σ' M y = X := fun y hy hys => by
    by_cases g : (σ' y).1 = (σ' M).1
    · have hb := (eq_or_flag σ' g).resolve_left fun e => hys (by rw [e])
      simp only [legBelow, legTable, g, lt_self_iff_false, decide_false, Bool.false_or,
        decide_true, Bool.true_and, hb, A'₂, reorder_dir, d, update_self]
      split_ifs with f
      · simp [f]
      · revert f
        cases X <;> cases (σ' M).2 <;> norm_num
    · rw [legBelow_of_arc_ne A'₂ σ' (Ne.symm g)]
      rw [(ho' _ ((hμ' y).symm.trans hy)).resolve_left g]
  refine ⟨A₂, σ₂, A'₂, p, fun i => ?_, fun i l => by simp [σ₂], fun i => ?_, ?_, ?_,
    fun i l hil hswap => ?_⟩
  · simp [A₂, σ₂, Canon.Link.DescendingArcs.endParam]
  · simp [A'₂, Canon.Link.DescendingArcs.endParam]
  · refine isUnlinked_of_levels hp hμ₂ fun i i' l l' hkey hi hne hl hl' hne' => ?_
    have hi' : key i' = key i := by rw [hμ₂, hμ₂, hi]
    have hl'' : key l' = key l := by rw [hμ₂, hμ₂, hl']
    by_cases hik : key i = k
    · obtain ⟨x, rfl⟩ := hsurj i hik
      obtain ⟨x', rfl⟩ := hsurj i' (hi'.trans hik)
      obtain ⟨y, rfl⟩ := hsurj l (hkey.symm.trans hik)
      obtain ⟨y', rfl⟩ := hsurj l' (hl''.trans (hkey.symm.trans hik))
      have hs : ∀ u v, side (ι u) = side (ι v) ↔ (σ₂ (ι u)).1 = (σ₂ (ι v)).1 := fun u v => by
        rw [hside _ _ (hιk u) (hιk v)]
        simp [σ₂]
      simp only [Between, hQle]
      exact hqA x x' (fun e => hne (congrArg ι e)) ((hs x' x).2 hi) y
        (fun e => hl ((hs y x).1 e)) y' (fun e => hne' (congrArg ι e)) ((hs y' y).2 hl')
    · exfalso
      rcases lt_or_gt_of_ne hl with g | g <;>
        rcases hlt _ _ g with e | ⟨e, e'⟩ <;> simp only [← hμ₂] at *
      exacts [e.ne hkey.symm, hik e', e.ne hkey, hik e]
  · refine isUnlinked_of_levels hp hμ' fun i i' l l' hkey hi hne hl hl' hne' => ?_
    have hmate' : ∀ {u v}, (σ' v).1 = (σ' u).1 → v ≠ u → v = mate' u := fun {u v} e e' =>
      σ'.injective (by
        rw [Equiv.apply_symm_apply]
        exact Prod.ext e ((eq_or_flag σ' e).resolve_left e'))
    obtain rfl := hmate' hi hne
    obtain rfl := hmate' hl' hne'
    by_cases hik : key i = k
    · obtain ⟨x, rfl⟩ := hsurj i hik
      obtain ⟨y, rfl⟩ := hsurj l (hkey.symm.trans hik)
      rw [← hβ, ← hβ]
      simp only [Between, hQle]
      exact hqB x y (fun e => hl (by rw [e])) fun e => hl (by rw [e, hβ]; exact hi)
    · exfalso
      rcases lt_or_gt_of_ne hl with g | g <;>
        rcases hlt' _ _ g with e | ⟨e, e'⟩ <;> simp only [← hμ'] at *
      exacts [e.ne hkey.symm, hik e', e.ne hkey, hik e]
  · by_cases hkey : key i = key l
    · rw [hp] at hswap
      simp only [hkey, lt_self_iff_false, true_and, false_or] at hswap
      by_cases hik : key i = k
      · obtain ⟨x, rfl⟩ := hsurj i hik
        obtain ⟨y, rfl⟩ := hsurj l (hkey.symm.trans hik)
        rw [hQ, hQ, hι.lt_iff_lt, hι.lt_iff_lt] at hswap
        rcases lt_or_gt_of_ne (fun e => hil (congrArg ι e)) with g | g
        · have hq' : q y < q x := lt_of_le_of_ne (not_lt.1 fun f => g.asymm (hswap.1 f))
            fun f => g.ne (hqinj _ _ f).symm
          rcases hM x y g hq' with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
          · rw [hA _ (hιk y) hy, hA' _ (hιk y) hy]
          · rw [legBelow_comm A₂ σ₂ hil.symm, legBelow_comm A'₂ σ' hil.symm, hA _ (hιk x) hx,
              hA' _ (hιk x) hx]
        · rcases hM y x g (hswap.2 g) with ⟨rfl, hx⟩ | ⟨rfl, hy⟩
          · rw [legBelow_comm A₂ σ₂ hil.symm, legBelow_comm A'₂ σ' hil.symm, hA _ (hιk x) hx,
              hA' _ (hιk x) hx]
          · rw [hA _ (hιk y) hy, hA' _ (hιk y) hy]
      · have hl : ¬ key l = k := hkey ▸ hik
        simp only [Q, dif_neg hik, dif_neg hl] at hswap
        rcases lt_or_gt_of_ne hil with g | g
        exacts [absurd (hswap.1 g) g.asymm, absurd (hswap.2 g) g.asymm]
    · rw [legBelow_of_level A₂ hμ₂ hlt hkey, legBelow_of_level A'₂ hμ' hlt' hkey]

end FloerLinks.HeldLayered

end
