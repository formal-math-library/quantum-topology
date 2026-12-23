/-
Counting the orbits of a permutation followed by exchanges of pairs.
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Relation
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod

/-!
# Orbits after exchanging pairs of points

A permutation of a finite set is followed by exchanges of disjoint pairs of points, each point
lying over a part that the permutation keeps.  The number of orbits changes by one at each
exchange, and falls when the exchange joins two parts.  This is the combinatorics of the genus
when oriented surfaces are glued along intervals of their boundaries.  Chains of a relation that
has at most one successor and one predecessor give the ends of glued arcs.

## Main results

* `ClarkMorrisonWalker.exists_natCard_orbits_eq`: the count of orbits after the exchanges.
* `ClarkMorrisonWalker.exists_chain_end`: a chain with a beginning has exactly one end.
-/

namespace ClarkMorrisonWalker

variable {X P ι : Type}

/-- Quotients by two relations that generate the same equivalence have equally many points. -/
theorem natCard_quot_congr {r s : X → X → Prop}
    (hrs : ∀ x y, r x y → Quot.mk s x = Quot.mk s y)
    (hsr : ∀ x y, s x y → Quot.mk r x = Quot.mk r y) :
    Nat.card (Quot r) = Nat.card (Quot s) :=
  Nat.card_congr ⟨Quot.lift (Quot.mk s) hrs, Quot.lift (Quot.mk r) hsr,
    fun q => Quot.inductionOn q fun _ => rfl, fun q => Quot.inductionOn q fun _ => rfl⟩

/-- The classes over one value of a function that a relation preserves are the classes of the
relation on the points with that value. -/
theorem natCard_quot_subtype {r : X → X → Prop} (φ : X → P) (hφ : ∀ x y, r x y → φ x = φ y)
    (c : P) :
    Nat.card (Quot fun x y : {x // φ x = c} => r x.1 y.1) =
      Nat.card {q : Quot r // Quot.lift φ hφ q = c} := by
  let f : (Quot fun x y : {x // φ x = c} => r x.1 y.1) → {q : Quot r // Quot.lift φ hφ q = c} :=
    Quot.lift (fun x => ⟨Quot.mk r x.1, x.2⟩) fun _ _ h => Subtype.ext (Quot.sound h)
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    replace h := Quot.eqvGen_exact (congrArg Subtype.val h)
    suffices ∀ a b, Relation.EqvGen r a b → φ a = φ b ∧ ∀ (ha : φ a = c) (hb : φ b = c),
        Quot.mk (fun x y : {x // φ x = c} => r x.1 y.1) ⟨a, ha⟩ = Quot.mk _ ⟨b, hb⟩ from
      (this _ _ h).2 x.2 y.2
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨hφ a b h, fun ha hb => Quot.sound h⟩
    | refl a => exact ⟨rfl, fun _ _ => rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun ha hb => (ih.2 hb ha).symm⟩
    | trans a b d _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun ha hd =>
        (ih.2 ha (ih.1.symm.trans ha)).trans (ih'.2 (ih.1.symm.trans ha) hd)⟩
  · rintro ⟨⟨x⟩, hx⟩
    exact ⟨Quot.mk _ ⟨x, hx⟩, rfl⟩

/-- Joining two classes leaves their number or lowers it by one. -/
theorem natCard_quot_or_eq [Finite X] (r : X → X → Prop) (a b : X) :
    (Quot.mk r a = Quot.mk r b →
      Nat.card (Quot fun x y => r x y ∨ (x = a ∧ y = b)) = Nat.card (Quot r)) ∧
    (Quot.mk r a ≠ Quot.mk r b →
      Nat.card (Quot fun x y => r x y ∨ (x = a ∧ y = b)) + 1 = Nat.card (Quot r)) := by
  classical
  refine ⟨fun h => natCard_quot_congr ?_ fun x y hxy => Quot.sound (Or.inl hxy), fun h => ?_⟩
  · rintro x y (hxy | ⟨rfl, rfl⟩)
    exacts [Quot.sound hxy, h]
  · let f : (Quot fun x y => r x y ∨ (x = a ∧ y = b)) → {q : Quot r // q ≠ Quot.mk r b} :=
      Quot.lift (fun x => if hx : Quot.mk r x = Quot.mk r b then ⟨Quot.mk r a, h⟩
        else ⟨Quot.mk r x, hx⟩) (by
          rintro x y (hxy | ⟨rfl, rfl⟩)
          · simp only [Quot.sound hxy]
          · simp [h])
    let g : Quot r → Quot fun x y => r x y ∨ (x = a ∧ y = b) :=
      Quot.lift (Quot.mk _) fun x y hxy => Quot.sound (Or.inl hxy)
    have e : (Quot fun x y => r x y ∨ (x = a ∧ y = b)) ≃ {q : Quot r // q ≠ Quot.mk r b} :=
      { toFun := f
        invFun := fun q => g q.1
        left_inv := fun q => Quot.inductionOn q fun x => by
          by_cases hx : Quot.mk r x = Quot.mk r b
          · simp only [f, dif_pos hx]
            exact (show g (Quot.mk r a) = g (Quot.mk r b) from Quot.sound (Or.inr ⟨rfl, rfl⟩)).trans
              (congrArg g hx).symm
          · simp only [f, dif_neg hx]
            rfl
        right_inv := fun ⟨q, hq⟩ => by
          induction q using Quot.ind with
          | mk x => exact dif_neg hq }
    rw [Nat.card_congr e]
    have := Fintype.ofFinite (Quot r)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    have : 0 < Fintype.card (Quot r) := Fintype.card_pos_iff.2 ⟨Quot.mk r a⟩
    omega

/-- The orbits of a permutation. -/
abbrev Orbit (π : Equiv.Perm X) : Type := Quot fun x y => π x = y

/-- A point outside a closed path is in another orbit. -/
theorem orbit_ne_of_periodic (g : Equiv.Perm X) {a b : X} {k : ℕ}
    (hk : (g ^ (k + 1)) b = b) (ha : ∀ j ≤ k, (g ^ j) b ≠ a) :
    Quot.mk (fun x y => g x = y) b ≠ Quot.mk _ a := by
  intro h
  let A : X → Prop := fun x => ∃ j ≤ k, (g ^ j) b = x
  have hA : ∀ x, A x ↔ A (g x) := by
    intro x
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases hj.eq_or_lt with rfl | hj
      · exact ⟨0, Nat.zero_le _, by rw [pow_zero, ← Equiv.Perm.mul_apply g, ← pow_succ', hk]; rfl⟩
      · exact ⟨j + 1, hj, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    · rintro ⟨j, hj, hx⟩
      rcases j with _ | j
      · refine ⟨k, le_rfl, g.injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hk]
        simpa using hx
      · exact ⟨j, by omega, g.injective (by rw [← hx, pow_succ', Equiv.Perm.mul_apply])⟩
  have key := congrArg (Quot.lift A fun x y (hxy : g x = y) => propext (hxy ▸ hA x)) h
  obtain ⟨j, hj, hja⟩ : A a := (iff_of_eq key).1 ⟨0, Nat.zero_le _, rfl⟩
  exact ha j hj hja

/-- Exchanging two points joins their orbits if they differ and parts them if not. -/
theorem natCard_orbit_swap_mul [Finite X] [DecidableEq X] (π : Equiv.Perm X) {a b : X}
    (hab : a ≠ b) :
    (Quot.mk (fun x y => π x = y) a = Quot.mk _ b →
      Nat.card (Orbit (Equiv.swap a b * π)) = Nat.card (Orbit π) + 1) ∧
    (Quot.mk (fun x y => π x = y) a ≠ Quot.mk _ b →
      Nat.card (Orbit (Equiv.swap a b * π)) + 1 = Nat.card (Orbit π)) := by
  set π' := Equiv.swap a b * π
  set join := fun (g : Equiv.Perm X) x y => g x = y ∨ (x = a ∧ y = b)
  have along : ∀ (g : Equiv.Perm X) x, Quot.mk (join g) x = Quot.mk _ (g x) :=
    fun g x => Quot.sound (Or.inl rfl)
  have pair : ∀ g : Equiv.Perm X, Quot.mk (join g) a = Quot.mk _ b :=
    fun g => Quot.sound (Or.inr ⟨rfl, rfl⟩)
  have hswap : ∀ (g : Equiv.Perm X) x,
      Quot.mk (join g) (Equiv.swap a b x) = Quot.mk (join g) x := by
    intro g x
    rcases eq_or_ne x a with rfl | hxa
    · rw [Equiv.swap_apply_left]
      exact (pair g).symm
    · rcases eq_or_ne x b with rfl | hxb
      · rw [Equiv.swap_apply_right]
        exact pair g
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hjoin : Nat.card (Quot (join π')) = Nat.card (Quot (join π)) := by
    refine natCard_quot_congr ?_ ?_
    · rintro x y (rfl | ⟨rfl, rfl⟩)
      · exact (along π x).trans (hswap π (π x)).symm
      · exact pair π
    · rintro x y (rfl | ⟨rfl, rfl⟩)
      · exact (along π' x).trans (hswap π' (π x))
      · exact pair π'
  obtain ⟨same, diff⟩ := natCard_quot_or_eq (fun x y => π x = y) a b
  obtain ⟨same', diff'⟩ := natCard_quot_or_eq (fun x y => π' x = y) a b
  -- follow the orbit of b until it first meets a or b again
  have hex : ∃ k : ℕ, (π ^ (k + 1)) b = a ∨ (π ^ (k + 1)) b = b :=
    ⟨orderOf π - 1, Or.inr (by
      rw [Nat.sub_add_cancel (orderOf_pos π), pow_orderOf_eq_one]; rfl)⟩
  classical
  set k := Nat.find hex
  have before : ∀ j ≤ k, (π' ^ j) b = (π ^ j) b := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hmin := not_or.1 (Nat.find_min hex (Nat.lt_of_succ_le hj))
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply π, ← pow_succ', Equiv.swap_apply_of_ne_of_ne hmin.1 hmin.2]
  have path : ∀ (g : Equiv.Perm X) j,
      Quot.mk (fun x y => g x = y) b = Quot.mk _ ((g ^ j) b) := by
    intro g j
    induction j with
    | zero => rfl
    | succ j ih =>
      refine ih.trans (Quot.sound ?_)
      rw [pow_succ', Equiv.Perm.mul_apply]
  have last : (π' ^ (k + 1)) b = Equiv.swap a b ((π ^ (k + 1)) b) := by
    rw [pow_succ', Equiv.Perm.mul_apply, before k le_rfl, pow_succ', Equiv.Perm.mul_apply]
    rfl
  have avoid : ∀ j ≤ k, (π ^ j) b ≠ a := by
    intro j hj
    rcases j with _ | j
    · exact hab.symm
    · exact (not_or.1 (Nat.find_min hex (Nat.lt_of_succ_le hj))).1

  rcases Nat.find_spec hex with hk | hk
  · have h := (path π (k + 1)).trans (congrArg (Quot.mk _) hk)
    have h' : Quot.mk (fun x y => π' x = y) b ≠ Quot.mk _ a :=
      orbit_ne_of_periodic π' (by rw [last, hk, Equiv.swap_apply_left]) fun j hj => by
        rw [before j hj]; exact avoid j hj
    have e1 := same h.symm
    have e2 := diff' h'.symm
    exact ⟨fun _ => by simp only [Orbit, join] at *; omega, fun hne => absurd h.symm hne⟩
  · have h : Quot.mk (fun x y => π x = y) b ≠ Quot.mk _ a := orbit_ne_of_periodic π hk avoid
    have h' : Quot.mk (fun x y => π' x = y) b = Quot.mk _ a :=
      (path π' (k + 1)).trans (congrArg _ (by rw [last, hk, Equiv.swap_apply_right]))
    have e1 := diff h.symm
    have e2 := same' h'.symm
    exact ⟨fun heq => absurd heq h.symm, fun _ => by simp only [Orbit, join] at *; omega⟩

/-- Following a permutation by exchanges of disjoint pairs: the orbits grow by the number of
pairs less two for each part that is lost, and by a further even amount. -/
theorem exists_natCard_orbits_eq [Finite X] [Finite P] [Finite ι] (π σ : Equiv.Perm X)
    (a b : ι → X) (hinj : Function.Injective (Sum.elim a b)) (ha : ∀ j, σ (a j) = b j)
    (hb : ∀ j, σ (b j) = a j) (hσ : ∀ x, (∀ j, x ≠ a j ∧ x ≠ b j) → σ x = x)
    (ρ : X → P) (hρ : ∀ x, ρ (π x) = ρ x) :
    ∃ h : ℕ, Nat.card (Orbit π) + Nat.card ι +
        2 * Nat.card (Quot fun p q => ∃ j, p = ρ (a j) ∧ q = ρ (b j)) =
      Nat.card (Orbit (σ * π)) + 2 * Nat.card P + 2 * h := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ (τ : Equiv.Perm X) (h : ℕ),
      (∀ j ∈ s, τ (a j) = b j ∧ τ (b j) = a j) ∧
      (∀ x, (∀ j ∈ s, x ≠ a j ∧ x ≠ b j) → τ x = x) ∧
      Nat.card (Orbit π) + s.card +
          2 * Nat.card (Quot fun p q => ∃ j ∈ s, p = ρ (a j) ∧ q = ρ (b j)) =
        Nat.card (Orbit (τ * π)) + 2 * Nat.card P + 2 * h by
    obtain ⟨τ, h, hτ, hτ', e⟩ := key Finset.univ
    have hτσ : τ = σ := by
      refine Equiv.ext fun x => ?_
      by_cases hx : ∃ j, x = a j ∨ x = b j
      · obtain ⟨j, rfl | rfl⟩ := hx
        · rw [(hτ j (Finset.mem_univ j)).1, ha]
        · rw [(hτ j (Finset.mem_univ j)).2, hb]
      · simp only [not_exists, not_or] at hx
        rw [hτ' x fun j _ => hx j, hσ x hx]
    subst hτσ
    refine ⟨h, ?_⟩
    rw [Finset.card_univ] at e
    rw [Nat.card_eq_fintype_card (α := ι)]
    simpa using e
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, by simp, fun _ _ => rfl, ?_⟩
    rw [one_mul, Finset.card_empty]
    have hP : Nat.card (Quot fun p q : P => ∃ j ∈ (∅ : Finset ι), p = ρ (a j) ∧ q = ρ (b j)) =
        Nat.card P :=
      Nat.card_congr ⟨Quot.lift id (by simp), Quot.mk _,
        fun q => Quot.inductionOn q fun _ => rfl, fun _ => rfl⟩
    erw [hP]
    omega
  | insert i s hi ih =>
    obtain ⟨τ, h, hτ, hτ', e⟩ := ih
    have hai : ∀ j, j ≠ i → a j ≠ a i ∧ a j ≠ b i ∧ b j ≠ a i ∧ b j ≠ b i := fun j hj =>
      ⟨fun e => hj (Sum.inl.inj (hinj (a₁ := .inl j) (a₂ := .inl i) e)),
        fun e => Sum.inl_ne_inr (hinj (a₁ := .inl j) (a₂ := .inr i) e),
        fun e => Sum.inr_ne_inl (hinj (a₁ := .inr j) (a₂ := .inl i) e),
        fun e => hj (Sum.inr.inj (hinj (a₁ := .inr j) (a₂ := .inr i) e))⟩
    have hfix : τ (a i) = a i ∧ τ (b i) = b i := by
      constructor <;> refine hτ' _ fun j hj => ?_ <;>
        obtain ⟨h1, h2, h3, h4⟩ := hai j (fun e => hi (e ▸ hj))
      exacts [⟨h1.symm, h3.symm⟩, ⟨h2.symm, h4.symm⟩]
    have hne : a i ≠ b i := fun e => Sum.inl_ne_inr (hinj (a₁ := .inl i) (a₂ := .inr i) e)
    refine ⟨Equiv.swap (a i) (b i) * τ, ?_⟩
    have hτi : ∀ j ∈ insert i s, (Equiv.swap (a i) (b i) * τ) (a j) = b j ∧
        (Equiv.swap (a i) (b i) * τ) (b j) = a j := by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp [hfix]
      · obtain ⟨h1, h2, h3, h4⟩ := hai j fun e => hi (e ▸ hj)
        simp [hτ j hj, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    have hτi' : ∀ x, (∀ j ∈ insert i s, x ≠ a j ∧ x ≠ b j) →
        (Equiv.swap (a i) (b i) * τ) x = x := by
      intro x hx
      obtain ⟨h1, h2⟩ := hx i (Finset.mem_insert_self i s)
      rw [Equiv.Perm.mul_apply, hτ' x fun j hj => hx j (Finset.mem_insert_of_mem hj),
        Equiv.swap_apply_of_ne_of_ne h1 h2]
    set R := fun p q => ∃ j ∈ s, p = ρ (a j) ∧ q = ρ (b j)
    have hR : Nat.card (Quot fun p q => ∃ j ∈ insert i s, p = ρ (a j) ∧ q = ρ (b j)) =
        Nat.card (Quot fun p q => R p q ∨ (p = ρ (a i) ∧ q = ρ (b i))) := by
      refine natCard_quot_congr ?_ ?_
      · rintro p q ⟨j, hj, hpq⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [Quot.sound (Or.inr hpq), Quot.sound (Or.inl ⟨j, hj, hpq⟩)]
      · rintro p q (⟨j, hj, hpq⟩ | hpq)
        exacts [Quot.sound ⟨j, Finset.mem_insert_of_mem hj, hpq⟩,
          Quot.sound ⟨i, Finset.mem_insert_self i s, hpq⟩]
    -- the part of a point is kept along the permutation so far
    have hkeep : ∀ x, Quot.mk R (ρ ((τ * π) x)) = Quot.mk R (ρ x) := by
      intro x
      rw [← hρ x, Equiv.Perm.mul_apply]
      by_cases hx : ∃ j ∈ s, π x = a j ∨ π x = b j
      · obtain ⟨j, hj, hxj | hxj⟩ := hx
        · rw [hxj, (hτ j hj).1]
          exact (Quot.sound ⟨j, hj, rfl, rfl⟩).symm
        · rw [hxj, (hτ j hj).2]
          exact Quot.sound ⟨j, hj, rfl, rfl⟩
      · simp only [not_exists, not_and, not_or] at hx
        rw [hτ' _ hx]
    obtain ⟨psame, pdiff⟩ := natCard_quot_or_eq R (ρ (a i)) (ρ (b i))
    obtain ⟨osame, odiff⟩ := natCard_orbit_swap_mul (τ * π) hne
    rw [← mul_assoc] at osame odiff
    by_cases hp : Quot.mk R (ρ (a i)) = Quot.mk R (ρ (b i))
    · have hpc := psame hp
      by_cases ho : Quot.mk (fun x y => (τ * π) x = y) (a i) = Quot.mk _ (b i)
      · have hoc := osame ho
        exact ⟨h, hτi, hτi', by rw [hR, hpc, Finset.card_insert_of_notMem hi]; omega⟩
      · have hoc := odiff ho
        exact ⟨h + 1, hτi, hτi', by rw [hR, hpc, Finset.card_insert_of_notMem hi]; omega⟩
    · have hpc := pdiff hp
      have hoc := odiff fun e => hp (congrArg (Quot.lift (fun x => Quot.mk R (ρ x))
        fun x y (hxy : (τ * π) x = y) => hxy ▸ (hkeep x).symm) e)
      exact ⟨h, hτi, hτi', by rw [hR, Finset.card_insert_of_notMem hi]; omega⟩

/-- In a finite set with a relation of at most one successor and one predecessor, the class of a
point without predecessor has it as the only such point and has exactly one without successor. -/
theorem exists_chain_end [Finite X] (N : X → X → Prop) (hs : ∀ x y z, N x y → N x z → y = z)
    (hp : ∀ x y z, N x z → N y z → x = y) {x₀ : X} (h₀ : ∀ x, ¬N x x₀) :
    (∀ y, Quot.mk N y = Quot.mk N x₀ → (∀ x, ¬N x y) → y = x₀) ∧
      ∃ e, Quot.mk N e = Quot.mk N x₀ ∧ (∀ y, ¬N e y) ∧
        ∀ y, Quot.mk N y = Quot.mk N x₀ → (∀ z, ¬N y z) → y = e := by
  let A := Relation.ReflTransGen N x₀
  have back : ∀ x y, N x y → A y → A x := fun x y hxy hy => by
    rcases hy.cases_tail with rfl | ⟨z, hz, hzy⟩
    · exact absurd hxy (h₀ x)
    · exact hp z x y hzy hxy ▸ hz
  have mem : ∀ y, Quot.mk N y = Quot.mk N x₀ → A y := fun y hy =>
    (iff_of_eq (congrArg (Quot.lift A fun x y hxy =>
      propext ⟨fun hx => hx.tail hxy, back x y hxy⟩) hy)).2 Relation.ReflTransGen.refl
  have mk : ∀ y, A y → Quot.mk N y = Quot.mk N x₀ := fun y hy => by
    induction hy with
    | refl => rfl
    | tail _ h ih => exact (Quot.sound h).symm.trans ih
  have first : ∀ y, Quot.mk N y = Quot.mk N x₀ → (∀ x, ¬N x y) → y = x₀ := fun y hy hy' => by
    rcases (mem y hy).cases_tail with e | ⟨x, -, hx⟩
    exacts [e, absurd hx (hy' x)]
  refine ⟨first, ?_⟩
  obtain ⟨e, he, hend⟩ : ∃ e, A e ∧ ∀ y, ¬N e y := by
    by_contra hno
    simp only [not_exists, not_and, not_forall, not_not] at hno
    choose next hnext using fun y : {y // A y} => hno y.1 y.2
    let f : {y // A y} → {y // A y} := fun y => ⟨next y, y.2.tail (hnext y)⟩
    have hf : Function.Injective f := fun x y e =>
      Subtype.ext (hp _ _ (next x) (hnext x) (by
        have e' : next x = next y := congrArg Subtype.val e
        rw [e']
        exact hnext y))
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf ⟨x₀, Relation.ReflTransGen.refl⟩
    have hy' : next y = x₀ := congrArg Subtype.val hy
    exact h₀ y.1 (hy' ▸ hnext y)
  refine ⟨e, mk e he, hend, fun y hy hy' => ?_⟩
  rcases Relation.ReflTransGen.total_of_right_unique (fun x y z => hs x y z) (mem y hy) he with
    h | h <;> rcases h.cases_head with rfl | ⟨z, hz, -⟩
  exacts [rfl, absurd hz (hy' z), rfl, absurd hz (hend z)]

end ClarkMorrisonWalker
