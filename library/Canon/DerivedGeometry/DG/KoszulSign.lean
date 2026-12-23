import Canon.InfinityCat.FinPointed
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Koszul signs of pointed maps

The exponents of the signs that appear when homogeneous inputs, placed in the order of their
positions, are regrouped along a pointed map `α` of finite sets.  Signs only depend on exponents
modulo two, so all identities here are congruences modulo two.

## Main definitions

* `DerivedGeometry.Koszul.fibre α j`: the positions sent to `j`;
* `DerivedGeometry.Koszul.before S a d`: the total degree of the positions of `S` before `a`;
* `DerivedGeometry.Koszul.crossing α S d`: the exponent of the sign of regrouping along `α`.
-/

universe w

open CategoryTheory InfinityCat

namespace DerivedGeometry.Koszul

variable {p q r : ℕ}

/-- The positions that a pointed map sends to `j`. -/
def fibre (α : Fin p → Option (Fin q)) (j : Fin q) : Finset (Fin p) :=
  Finset.univ.filter fun a => α a = some j

@[simp] lemma mem_fibre {α : Fin p → Option (Fin q)} {j : Fin q} {a : Fin p} :
    a ∈ fibre α j ↔ α a = some j := by
  simp [fibre]

/-- The total degree of the members of `S` before the position `a`. -/
def before (S : Finset (Fin p)) (a : Fin p) (d : Fin p → ℤ) : ℤ :=
  ∑ b ∈ S, if b < a then d b else 0

/-- Two positions `a < b` cross under `α` if their images are in the other order. -/
def Crosses (α : Fin p → Option (Fin q)) (a b : Fin p) : Prop :=
  a < b ∧ ∃ j j' : Fin q, α a = some j ∧ α b = some j' ∧ j' < j

instance (α : Fin p → Option (Fin q)) (a b : Fin p) : Decidable (Crosses α a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma crosses_iff {α : Fin p → Option (Fin q)} {a b : Fin p} {j j' : Fin q} (ha : α a = some j)
    (hb : α b = some j') : Crosses α a b ↔ a < b ∧ j' < j := by
  refine ⟨fun ⟨h, i, i', hi, hi', h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, j, j', ha, hb, h'⟩⟩
  obtain rfl := Option.some_injective _ (ha.symm.trans hi)
  obtain rfl := Option.some_injective _ (hb.symm.trans hi')
  exact h'

/-- The exponent of the Koszul sign of regrouping the members of `S` along `α`: the sum of the
products of the degrees of the crossing pairs. -/
def crossing (α : Fin p → Option (Fin q)) (S : Finset (Fin p)) (d : Fin p → ℤ) : ℤ :=
  ∑ a ∈ S, ∑ b ∈ S, if Crosses α a b then d a * d b else 0

/-- A finset `S` is the preimage of `T` along `α`. -/
def IsPreimage (α : Fin p → Option (Fin q)) (T : Finset (Fin q)) (S : Finset (Fin p)) : Prop :=
  ∀ a, a ∈ S ↔ ∃ j ∈ T, α a = some j

lemma isPreimage_fibre {m n l : FinPtd.{w}} (α : m ⟶ n) (β : n ⟶ l) (i : Fin l.card) :
    IsPreimage α (fibre β i) (fibre (α ≫ β : m ⟶ l) i) := by
  intro a
  simp only [mem_fibre]
  change (α a).bind β = some i ↔ _
  cases α a with
  | none => simp
  | some j => simp

lemma isPreimage_id {n : FinPtd.{w}} (S : Finset (Fin n.card)) :
    IsPreimage (𝟙 n : n ⟶ n) S S := by
  intro a
  change a ∈ S ↔ ∃ j ∈ S, some a = some j
  simp

lemma IsPreimage.mem {α : Fin p → Option (Fin q)} {T : Finset (Fin q)} {S : Finset (Fin p)}
    (h : IsPreimage α T S) {a : Fin p} {j : Fin q} (hj : j ∈ T) (ha : α a = some j) : a ∈ S :=
  (h a).2 ⟨j, hj, ha⟩

/-- Sums over a preimage are sums of sums over fibres. -/
lemma IsPreimage.sum {α : Fin p → Option (Fin q)} {T : Finset (Fin q)} {S : Finset (Fin p)}
    (h : IsPreimage α T S) {G : Type*} [AddCommMonoid G] (F : Fin p → G) :
    ∑ j ∈ T, ∑ a ∈ fibre α j, F a = ∑ a ∈ S, F a := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp [h a]
  · intro j _ j' _ hjj
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    rw [mem_fibre] at ha ha'
    exact hjj (Option.some_injective _ (ha.symm.trans ha'))

/-- Equal signs from equal exponents modulo two. -/
lemma sign_congr {m n : ℤ} (h : (m : ZMod 2) = (n : ZMod 2)) :
    (m.negOnePow : ℤ) = (n.negOnePow : ℤ) := by
  rw [(Int.negOnePow_eq_iff m n).2]
  rw [even_iff_two_dvd]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m - n) 2).1 (by push_cast; rw [h, sub_self])

/-- Signs multiply as their exponents add. -/
lemma sign_smul_smul {G : Type*} [AddCommGroup G] (m n : ℤ) (x : G) :
    (m.negOnePow : ℤ) • ((n.negOnePow : ℤ) • x) = ((m + n).negOnePow : ℤ) • x := by
  rw [smul_smul, Int.negOnePow_add, Units.val_mul]

lemma crossing_eq_zero {α : Fin p → Option (Fin q)} {S : Finset (Fin p)} (d : Fin p → ℤ)
    (h : ∀ a ∈ S, ∀ b ∈ S, ¬ Crosses α a b) : crossing α S d = 0 :=
  Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg (h a ha b hb)

/-- Changing the degree at `a` by `e` changes the exponent by `e` times the total degree of the
positions that cross with `a`. -/
lemma crossing_update (α : Fin p → Option (Fin q)) {S : Finset (Fin p)} {a : Fin p} (ha : a ∈ S)
    (d : Fin p → ℤ) (e : ℤ) :
    crossing α S (Function.update d a (e + d a)) = crossing α S d +
      e * ∑ b ∈ S, ((if Crosses α a b then d b else 0) + (if Crosses α b a then d b else 0)) := by
  have haa : ¬ Crosses α a a := fun h => lt_irrefl a h.1
  have hupd : ∀ b, Function.update d a (e + d a) b = d b + (if b = a then e else 0) := by
    intro b
    rcases eq_or_ne b a with rfl | h
    · simp [add_comm]
    · simp [h]
  have key : ∀ b c, (if Crosses α b c then
        Function.update d a (e + d a) b * Function.update d a (e + d a) c else 0) =
      (if Crosses α b c then d b * d c else 0) +
        ((if b = a then (if Crosses α a c then e * d c else 0) else 0) +
          (if c = a then (if Crosses α b a then e * d b else 0) else 0)) := by
    intro b c
    rcases eq_or_ne b a with rfl | hb
    · rcases eq_or_ne c b with rfl | hc
      · simp [haa]
      · by_cases h : Crosses α b c <;> simp [h, hc]; ring
    · rcases eq_or_ne c a with rfl | hc
      · by_cases h : Crosses α b c <;> simp [h, hb]; ring
      · simp [hb, hc]
  simp only [crossing, key, Finset.sum_add_distrib, Finset.sum_ite_eq', ha, if_true]
  rw [Finset.sum_eq_single_of_mem (f := fun b => ∑ c ∈ S,
      if b = a then (if Crosses α a c then e * d c else 0) else 0) a ha
    (fun b _ hb => Finset.sum_eq_zero fun c _ => if_neg hb)]
  simp only [if_true, mul_add, Finset.mul_sum, mul_ite, mul_zero]

/-- The sign rule of a regrouped multilinear map: moving a scalar to the front through the
regrouped positions gives the same sign as moving it through the positions in their order. -/
lemma crossing_add_before {α : Fin p → Option (Fin q)} {T : Finset (Fin q)}
    {S : Finset (Fin p)} (hS : IsPreimage α T S) {a : Fin p} {j : Fin q} (hj : j ∈ T)
    (ha : α a = some j) (d : Fin p → ℤ) (e : ℤ) :
    ((crossing α S (Function.update d a (e + d a)) + e * before (fibre α j) a d +
        e * before T j (fun i => ∑ b ∈ fibre α i, d b) : ℤ) : ZMod 2) =
      ((crossing α S d + e * before S a d : ℤ) : ZMod 2) := by
  rw [crossing_update α (hS.mem hj ha)]
  have h1 : before (fibre α j) a d = ∑ b ∈ S, if α b = some j ∧ b < a then d b else 0 := by
    rw [before, ← hS.sum (G := ℤ)]
    rw [Finset.sum_eq_single_of_mem (s := T) j hj]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [mem_fibre] at hb
      simp [hb]
    · refine fun i _ hi => Finset.sum_eq_zero fun b hb => ?_
      rw [mem_fibre] at hb
      exact if_neg fun h => hi (Option.some_injective _ (hb.symm.trans h.1))
  have h2 : before T j (fun i => ∑ b ∈ fibre α i, d b) =
      ∑ b ∈ S, if ∃ i, α b = some i ∧ i < j then d b else 0 := by
    rw [before, ← hS.sum (G := ℤ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i < j
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [mem_fibre] at hb
      exact (if_pos ⟨i, hb, h⟩).symm
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      rw [mem_fibre] at hb
      exact if_neg fun ⟨i', hi', h'⟩ => h (Option.some_injective _ (hb.symm.trans hi') ▸ h')
  rw [h1, h2]
  push_cast
  rw [before]
  push_cast
  rw [add_assoc, add_assoc]
  congr 1
  rw [← mul_add, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨i, -, hi⟩ := (hS b).1 hb
  simp only [crosses_iff ha hi, crosses_iff hi ha, hi, Option.some.injEq, exists_eq_left']
  rcases lt_trichotomy b a with h | rfl | h <;> rcases lt_trichotomy i j with h' | rfl | h' <;>
    simp_all [lt_asymm, ne_of_lt, ne_of_gt, CharTwo.add_self_eq_zero]

/-- The exponents of two successive regroupings agree with those of regrouping at once. -/
lemma crossing_comp {m n l : FinPtd.{w}} (α : m ⟶ n) (β : n ⟶ l) {U : Finset (Fin l.card)}
    {T : Finset (Fin n.card)} {S : Finset (Fin m.card)} (hT : IsPreimage β U T)
    (hS : IsPreimage α T S) (d : Fin m.card → ℤ) :
    ((crossing α S d + crossing β T (fun j => ∑ a ∈ fibre α j, d a) : ℤ) : ZMod 2) =
      ((crossing (α ≫ β : m ⟶ l) S d + ∑ i ∈ U, crossing α (fibre (α ≫ β : m ⟶ l) i) d : ℤ) :
        ZMod 2) := by
  have hSU : IsPreimage (α ≫ β : m ⟶ l) U S := by
    intro a
    rw [hS a]
    constructor
    · rintro ⟨j, hj, haj⟩
      obtain ⟨i, hi, hji⟩ := (hT j).1 hj
      exact ⟨i, hi, by change (α a).bind β = some i; rw [haj]; exact hji⟩
    · rintro ⟨i, hi, hai⟩
      obtain ⟨j, haj, hji⟩ := Option.bind_eq_some_iff.1 hai
      exact ⟨j, (hT j).2 ⟨i, hi, hji⟩, haj⟩
  let F : Fin m.card → Fin m.card → ℤ := fun a b =>
    if ∃ j j', α a = some j ∧ α b = some j' ∧ Crosses β j j' then d a * d b else 0
  let G : Fin m.card → Fin m.card → ℤ := fun a b =>
    if (α ≫ β : m ⟶ l) a = (α ≫ β : m ⟶ l) b ∧ Crosses α a b then d a * d b else 0
  have h1 : crossing β T (fun j => ∑ a ∈ fibre α j, d a) = ∑ a ∈ S, ∑ b ∈ S, F a b := by
    rw [crossing, ← hS.sum (G := ℤ)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm (s := fibre α j)]
    rw [← hS.sum (G := ℤ)]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm (s := fibre α j')]
    by_cases h : Crosses β j j'
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      rw [mem_fibre] at ha hb
      exact (if_pos ⟨j, j', ha, hb, h⟩).symm
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_).symm
      rw [mem_fibre] at ha hb
      refine if_neg fun ⟨i, i', hi, hi', h'⟩ => h ?_
      rw [Option.some_injective _ (ha.symm.trans hi), Option.some_injective _ (hb.symm.trans hi')]
      exact h'
  have h2 : ∑ i ∈ U, crossing α (fibre (α ≫ β : m ⟶ l) i) d = ∑ a ∈ S, ∑ b ∈ S, G a b := by
    rw [← hSU.sum (G := ℤ)]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a ha => ?_
    rw [mem_fibre] at ha
    rw [← hSU.sum (G := ℤ)]
    rw [Finset.sum_eq_single_of_mem (s := U) i hi]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [mem_fibre] at hb
      simp [G, ha, hb]
    · refine fun i' _ hi' => Finset.sum_eq_zero fun b hb => ?_
      rw [mem_fibre] at hb
      exact if_neg fun h => hi' (Option.some_injective _ ((hb.symm.trans h.1.symm).trans ha))
  rw [h1, h2]
  simp only [crossing, ← Finset.sum_add_distrib]
  push_cast
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun z _ => (z.2, z.1)) ?_ ?_ (fun z hz => ?_) (fun z _ => rfl)
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hz
    obtain ⟨j, -, hj⟩ := (hS a).1 ha
    obtain ⟨j', hj', hb'⟩ := (hS b).1 hb
    obtain ⟨i, -, hi⟩ := (hSU a).1 ha
    obtain ⟨i', -, hi'⟩ := (hSU b).1 hb
    have e : β j = some i := by simpa [hj] using (show (α a).bind β = some i from hi)
    have e' : β j' = some i' := by simpa [hb'] using (show (α b).bind β = some i' from hi')
    have hjj : j = j' → i = i' := fun h => Option.some_injective _ (e.symm.trans (h ▸ e'))
    have hf : ∀ (a b : Fin m.card) (j j' : Fin n.card), α a = some j → α b = some j' →
        F a b = if Crosses β j j' then d a * d b else 0 := by
      intro a b j j' hj hj'
      simp [F, hj, hj']
    simp only [G, hf a b j j' hj hb', hf b a j' j hb' hj, crosses_iff hj hb', crosses_iff hb' hj,
      crosses_iff hi hi', crosses_iff hi' hi, crosses_iff e e', crosses_iff e' e, hi, hi',
      Option.some.injEq]
    rcases lt_trichotomy a b with h | rfl | h <;> rcases lt_trichotomy j j' with h' | rfl | h' <;>
      rcases lt_trichotomy i i' with h'' | rfl | h'' <;>
      simp_all [lt_asymm, ne_of_lt, ne_of_gt, mul_comm, CharTwo.add_self_eq_zero]
  · rintro ⟨a, b⟩ _ hne heq
    apply hne
    obtain rfl : b = a := (Prod.ext_iff.1 heq).1
    have hnc : ∀ j j', α b = some j → α b = some j' → ¬ Crosses β j j' := fun j j' hj hj' h =>
      lt_irrefl j ((Option.some_injective _ (hj.symm.trans hj')).symm ▸ h.1)
    have hF : F b b = 0 := if_neg fun ⟨j, j', hj, hj', h⟩ => hnc j j' hj hj' h
    simp [hF, G, Crosses]
  · exact Finset.mem_product.2 ⟨(Finset.mem_product.1 hz).2, (Finset.mem_product.1 hz).1⟩

end DerivedGeometry.Koszul
