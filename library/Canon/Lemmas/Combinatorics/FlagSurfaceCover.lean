/-
Cochains on the sides of a surface given by flags, by their coverings.
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed cochains of a surface given by flags

A cochain gives a value to every side read from one end to the other.  It is closed when its sum
round every polygon vanishes.  It then defines a covering of the surface with the group as fibre,
and a component of the covering with `d` sheets has `d` times the Euler characteristic, so at
most two.  Hence few periods are left when the Euler characteristic is positive.

* `FlagSurface.isExact_of_eulerChar_eq_two`: on a sphere closed cochains in a finite group are
  exact.
* `FlagSurface.isExact_rat_of_one_le_eulerChar`: with positive Euler characteristic closed
  rational cochains are exact.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace FlagSurface

variable {Φ : Type*} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A map of flags, lifted to sheets that it shifts by `u`. -/
def liftPerm (r : Perm Φ) (u : Φ → G) : Perm (Φ × G) where
  toFun x := (r x.1, x.2 + u x.1)
  invFun x := (r.symm x.1, x.2 - u (r.symm x.1))
  left_inv x := by simp
  right_inv x := by simp

/-- The lift of a map, on a flag of a sheet. -/
@[simp]
theorem liftPerm_apply (r : Perm Φ) (u : Φ → G) (x : Φ × G) :
    liftPerm r u x = (r x.1, x.2 + u x.1) := rfl

/-- The values on a side read from its two ends are opposite, and those of its two polygons
agree. -/
structure IsCochain (r₀ r₂ : Perm Φ) (c : Φ → G) : Prop where
  /-- The other end gives the opposite value. -/
  apply₀ : ∀ φ, c (r₀ φ) = -c φ
  /-- The other polygon gives the same value. -/
  apply₂ : ∀ φ, c (r₂ φ) = c φ

/-- The sum round every polygon vanishes: the polygon lifts to every sheet. -/
def IsClosed (r₀ r₁ : Perm Φ) (c : Φ → G) : Prop :=
  ∀ φ s s', circleSetoid (liftPerm r₀ c) (liftPerm r₁ (0 : Φ → G)) (φ, s) (φ, s') → s = s'

/-- The cochain is the difference of a function of the points. -/
def IsExact (r₀ r₁ r₂ : Perm Φ) (c : Φ → G) : Prop :=
  ∃ P : Φ → G, (∀ φ, P (r₁ φ) = P φ) ∧ (∀ φ, P (r₂ φ) = P φ) ∧ ∀ φ, c φ = P (r₀ φ) - P φ

/-- The flags and sheets that the lifted involutions join. -/
def coverSetoid (r₀ r₁ r₂ : Perm Φ) (c : Φ → G) : Setoid (Φ × G) :=
  flagSetoid (liftPerm r₀ c) (liftPerm r₁ 0) (liftPerm r₂ 0)

/-- The end changed, on the sheets. -/
theorem coverSetoid_step₀ (r₀ r₁ r₂ : Perm Φ) (c : Φ → G) (φ : Φ) (s : G) :
    coverSetoid r₀ r₁ r₂ c (φ, s) (r₀ φ, s + c φ) :=
  flagSetoid_apply₀ _ _ _ (φ, s)

/-- The side changed, on the sheets. -/
theorem coverSetoid_step₁ (r₀ r₁ r₂ : Perm Φ) (c : Φ → G) (φ : Φ) (s : G) :
    coverSetoid r₀ r₁ r₂ c (φ, s) (r₁ φ, s) := by
  have := flagSetoid_apply₁ (liftPerm r₀ c) (liftPerm r₁ 0) (liftPerm r₂ 0) (φ, s)
  rwa [liftPerm_apply, Pi.zero_apply, add_zero] at this

/-- The polygon changed, on the sheets. -/
theorem coverSetoid_step₂ (r₀ r₁ r₂ : Perm Φ) (c : Φ → G) (φ : Φ) (s : G) :
    coverSetoid r₀ r₁ r₂ c (φ, s) (r₂ φ, s) := by
  have := flagSetoid_apply₂ (liftPerm r₀ c) (liftPerm r₁ 0) (liftPerm r₂ 0) (φ, s)
  rwa [liftPerm_apply, Pi.zero_apply, add_zero] at this

/-- A difference on every polygon is closed. -/
theorem isClosed_of_exists {r₀ r₁ : Perm Φ} {c P : Φ → G} (hP : ∀ φ, P (r₁ φ) = P φ)
    (hc : ∀ φ, c φ = P (r₀ φ) - P φ) : IsClosed r₀ r₁ c := by
  intro φ s s' h
  have hle : circleSetoid (liftPerm r₀ c) (liftPerm r₁ (0 : Φ → G)) ≤
      Setoid.ker fun x : Φ × G => x.2 - P x.1 := by
    refine circleSetoid_le (fun x => ?_) fun x => ?_ <;> rw [Setoid.ker_def]
    · simp only [liftPerm_apply, hc]
      abel
    · simp [hP]
  simpa [Setoid.ker_def] using hle h

/-- A path below lifts, from either of its ends. -/
theorem exists_lift {Ψ : Type*} (π : Ψ → Φ) {A B : Perm Ψ} {a b : Perm Φ}
    (ha : ∀ x, π (A x) = a (π x)) (hb : ∀ x, π (B x) = b (π x)) {φ ψ : Φ}
    (h : circleSetoid a b φ ψ) :
    (∀ x, π x = φ → ∃ y, π y = ψ ∧ circleSetoid A B x y) ∧
      ∀ y, π y = ψ → ∃ x, π x = φ ∧ circleSetoid A B x y := by
  induction h with
  | rel φ ψ hφψ =>
    rcases hφψ with rfl | rfl
    · refine ⟨fun x hx => ⟨A x, by rw [ha, hx], circleSetoid_left A B x⟩, fun y hy =>
        ⟨A.symm y, a.injective ?_, ?_⟩⟩
      · rw [← ha, Equiv.apply_symm_apply, hy]
      · simpa using circleSetoid_left A B (A.symm y)
    · refine ⟨fun x hx => ⟨B x, by rw [hb, hx], circleSetoid_right A B x⟩, fun y hy =>
        ⟨B.symm y, b.injective ?_, ?_⟩⟩
      · rw [← hb, Equiv.apply_symm_apply, hy]
      · simpa using circleSetoid_right A B (B.symm y)
  | refl φ =>
    exact ⟨fun x hx => ⟨x, hx, Setoid.refl' _ x⟩, fun y hy => ⟨y, hy, Setoid.refl' _ y⟩⟩
  | symm φ ψ _ ih =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, e⟩ := ih.2 x hx
      exact ⟨y, hy, Setoid.symm' _ e⟩
    · obtain ⟨x, hx, e⟩ := ih.1 y hy
      exact ⟨x, hx, Setoid.symm' _ e⟩
  | trans φ χ ψ _ _ ih ih' =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨z, hz, e⟩ := ih.1 x hx
      obtain ⟨y, hy, e'⟩ := ih'.1 z hz
      exact ⟨y, hy, Setoid.trans' _ e e'⟩
    · obtain ⟨z, hz, e'⟩ := ih'.2 y hy
      obtain ⟨x, hx, e⟩ := ih.2 z hz
      exact ⟨x, hx, Setoid.trans' _ e e'⟩

/-- Orbits that project one to one are as many as the sheets times those below. -/
theorem numCircles_eq_mul [Finite Φ] {Ψ : Type*} [Finite Ψ] (π : Ψ → Φ) {A B : Perm Ψ}
    {a b : Perm Φ} (ha : ∀ x, π (A x) = a (π x)) (hb : ∀ x, π (B x) = b (π x))
    (hinj : ∀ x y, circleSetoid A B x y → π x = π y → x = y) {d : ℕ}
    (hfib : ∀ φ, Nat.card {x // π x = φ} = d) : numCircles A B = d * numCircles a b := by
  classical
  cases nonempty_fintype Φ
  cases nonempty_fintype Ψ
  have hproj : circleSetoid A B ≤ Setoid.comap π (circleSetoid a b) :=
    circleSetoid_le
      (fun x => show circleSetoid a b (π x) (π (A x)) from ha x ▸ circleSetoid_left a b _)
      fun x => show circleSetoid a b (π x) (π (B x)) from hb x ▸ circleSetoid_right a b _
  let f : (Σ q : Quotient (circleSetoid a b), {x // π x = q.out}) → Quotient (circleSetoid A B) :=
    fun p => Quotient.mk _ p.2.1
  have hf : Function.Bijective f := by
    refine ⟨?_, fun q => ?_⟩
    · rintro ⟨q, x, hx⟩ ⟨q', y, hy⟩ e
      have e' : circleSetoid A B x y := Quotient.exact e
      have hq : circleSetoid a b (π x) (π y) := hproj e'
      rw [hx, hy] at hq
      obtain rfl : q = q' := by
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        exact Quotient.sound hq
      obtain rfl := hinj x y e' (hx.trans hy.symm)
      rfl
    · induction q using Quotient.inductionOn with
      | _ y =>
        obtain ⟨x, hx, e⟩ :=
          (exists_lift π ha hb (Quotient.mk_out (s := circleSetoid a b) (π y))).2 y rfl
        exact ⟨⟨_, x, hx⟩, Quotient.sound e⟩
  rw [numCircles, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma,
    Finset.sum_congr rfl fun q _ => hfib q.out, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    numCircles, Nat.card_eq_fintype_card (α := Quotient (circleSetoid a b)), mul_comm]

variable {r₀ r₁ r₂ : Perm Φ} {c : Φ → G}

/-- The lifts of a flag surface are one. -/
theorem IsFlagSurface.cover (h : IsFlagSurface r₀ r₁ r₂) (hc : IsCochain r₀ r₂ c) :
    IsFlagSurface (liftPerm r₀ c) (liftPerm r₁ 0) (liftPerm r₂ 0) where
  invol₀ x := by simp [h.invol₀, hc.apply₀]
  invol₁ x := by simp [h.invol₁]
  invol₂ x := by simp [h.invol₂]
  ne₀ x e := h.ne₀ x.1 (congrArg Prod.fst e)
  ne₁ x e := h.ne₁ x.1 (congrArg Prod.fst e)
  ne₂ x e := h.ne₂ x.1 (congrArg Prod.fst e)
  comm x := by simp [h.comm, hc.apply₂]
  ne₀₂ x e := h.ne₀₂ x.1 (congrArg Prod.fst e)

/-- The classes of sheets are the same after a shift. -/
theorem coverSetoid_add {φ ψ : Φ} {s t : G} (h : coverSetoid r₀ r₁ r₂ c (φ, s) (ψ, t)) (k : G) :
    coverSetoid r₀ r₁ r₂ c (φ, s + k) (ψ, t + k) := by
  have hle : coverSetoid r₀ r₁ r₂ c ≤
      Setoid.comap (fun x : Φ × G => (x.1, x.2 + k)) (coverSetoid r₀ r₁ r₂ c) := by
    refine flagSetoid_le (fun x => ?_) (fun x => ?_) fun x => ?_
    all_goals rw [Setoid.comap_rel]
    · simpa [add_right_comm] using coverSetoid_step₀ r₀ r₁ r₂ c x.1 (x.2 + k)
    · simpa using coverSetoid_step₁ r₀ r₁ r₂ c x.1 (x.2 + k)
    · simpa using coverSetoid_step₂ r₀ r₁ r₂ c x.1 (x.2 + k)
  exact hle h

/-- Every flag is reached on some sheet. -/
theorem exists_coverSetoid (hconn : IsConnected r₀ r₁ r₂) (c : Φ → G) (φ ψ : Φ) (s : G) :
    ∃ t, coverSetoid r₀ r₁ r₂ c (φ, s) (ψ, t) := by
  let T : Setoid Φ := ⟨fun φ ψ => ∀ s, ∃ t, coverSetoid r₀ r₁ r₂ c (φ, s) (ψ, t),
    fun φ s => ⟨s, Setoid.refl' _ _⟩, ?_, ?_⟩
  · refine (flagSetoid_le (r := T) ?_ ?_ ?_ : flagSetoid r₀ r₁ r₂ ≤ T) (hconn φ ψ) s
    · exact fun φ s => ⟨_, coverSetoid_step₀ r₀ r₁ r₂ c φ s⟩
    · exact fun φ s => ⟨_, coverSetoid_step₁ r₀ r₁ r₂ c φ s⟩
    · exact fun φ s => ⟨_, coverSetoid_step₂ r₀ r₁ r₂ c φ s⟩
  · intro φ ψ h t
    obtain ⟨t₀, ht₀⟩ := h 0
    have := coverSetoid_add ht₀ (t - t₀)
    rw [zero_add, add_sub_cancel] at this
    exact ⟨_, Setoid.symm' _ this⟩
  · intro φ χ ψ h h' s
    obtain ⟨u, hu⟩ := h s
    obtain ⟨t, ht⟩ := h' u
    exact ⟨t, Setoid.trans' _ hu ht⟩

/-- A cochain without periods is exact. -/
theorem isExact_of_forall_period (hconn : IsConnected r₀ r₁ r₂) (φ₀ : Φ)
    (h : ∀ s, coverSetoid r₀ r₁ r₂ c (φ₀, 0) (φ₀, s) → s = 0) : IsExact r₀ r₁ r₂ c := by
  choose P hP using fun φ => exists_coverSetoid hconn c φ₀ φ (0 : G)
  have huniq : ∀ φ t, coverSetoid r₀ r₁ r₂ c (φ₀, 0) (φ, t) → t = P φ := by
    intro φ t ht
    have := coverSetoid_add (hP φ) (t - P φ)
    rw [zero_add, add_sub_cancel] at this
    exact sub_eq_zero.1 (h _ (Setoid.trans' _ ht (Setoid.symm' _ this)))
  refine ⟨P, fun φ => ?_, fun φ => ?_, fun φ => ?_⟩
  · exact (huniq _ _ (Setoid.trans' _ (hP φ) (coverSetoid_step₁ r₀ r₁ r₂ c φ (P φ)))).symm
  · exact (huniq _ _ (Setoid.trans' _ (hP φ) (coverSetoid_step₂ r₀ r₁ r₂ c φ (P φ)))).symm
  · rw [← huniq _ _ (Setoid.trans' _ (hP φ) (coverSetoid_step₀ r₀ r₁ r₂ c φ (P φ))),
      add_sub_cancel_left]

/-- **The periods bound the Euler characteristic.** -/
theorem card_periods_mul_eulerChar_le [Finite Φ] [Finite G] (h : IsFlagSurface r₀ r₁ r₂)
    (hconn : IsConnected r₀ r₁ r₂) (hc : IsCochain r₀ r₂ c) (hcl : IsClosed r₀ r₁ c) (φ₀ : Φ) :
    (Nat.card {s : G // coverSetoid r₀ r₁ r₂ c (φ₀, 0) (φ₀, s)} : ℤ) * eulerChar r₀ r₁ r₂ ≤ 2 := by
  classical
  set S := coverSetoid r₀ r₁ r₂ c
  have hiff : ∀ {x y : Φ × G}, S x y → (S (φ₀, 0) y ↔ S (φ₀, 0) x) := fun e =>
    ⟨fun e' => Setoid.trans' _ e' (Setoid.symm' _ e), fun e' => Setoid.trans' _ e' e⟩
  have hC := h.cover hc
  let A₀ : Perm {x // S (φ₀, 0) x} := (liftPerm r₀ c).subtypePerm fun x =>
    hiff (flagSetoid_apply₀ _ _ _ x)
  let A₁ : Perm {x // S (φ₀, 0) x} := (liftPerm r₁ (0 : Φ → G)).subtypePerm fun x =>
    hiff (flagSetoid_apply₁ _ _ _ x)
  let A₂ : Perm {x // S (φ₀, 0) x} := (liftPerm r₂ (0 : Φ → G)).subtypePerm fun x =>
    hiff (flagSetoid_apply₂ _ _ _ x)
  have hΨ : IsFlagSurface A₀ A₁ A₂ :=
    { invol₀ := fun x => Subtype.ext (hC.invol₀ x.1)
      invol₁ := fun x => Subtype.ext (hC.invol₁ x.1)
      invol₂ := fun x => Subtype.ext (hC.invol₂ x.1)
      ne₀ := fun x e => hC.ne₀ x.1 (congrArg Subtype.val e)
      ne₁ := fun x e => hC.ne₁ x.1 (congrArg Subtype.val e)
      ne₂ := fun x e => hC.ne₂ x.1 (congrArg Subtype.val e)
      comm := fun x => Subtype.ext (hC.comm x.1)
      ne₀₂ := fun x e => hC.ne₀₂ x.1 (congrArg Subtype.val e) }
  have hΨc : IsConnected A₀ A₁ A₂ := by
    intro u v
    let T : Setoid (Φ × G) := ⟨fun x y => S x y ∧
        ∀ hx hy, flagSetoid A₀ A₁ A₂ ⟨x, hx⟩ ⟨y, hy⟩,
      fun x => ⟨Setoid.refl' _ x, fun _ _ => Setoid.refl' _ _⟩,
      fun e => ⟨Setoid.symm' _ e.1, fun hx hy => Setoid.symm' _ (e.2 hy hx)⟩,
      fun e e' => ⟨Setoid.trans' _ e.1 e'.1, fun hx hz => Setoid.trans' _
        (e.2 hx ((hiff e.1).2 hx)) (e'.2 _ hz)⟩⟩
    refine (?_ : S ≤ T) (Setoid.trans' _ (Setoid.symm' _ u.2) v.2) |>.2 u.2 v.2
    exact flagSetoid_le
      (fun x => ⟨flagSetoid_apply₀ _ _ _ x, fun hx _ => flagSetoid_apply₀ A₀ A₁ A₂ ⟨x, hx⟩⟩)
      (fun x => ⟨flagSetoid_apply₁ _ _ _ x, fun hx _ => flagSetoid_apply₁ A₀ A₁ A₂ ⟨x, hx⟩⟩)
      fun x => ⟨flagSetoid_apply₂ _ _ _ x, fun hx _ => flagSetoid_apply₂ A₀ A₁ A₂ ⟨x, hx⟩⟩
  let π : {x // S (φ₀, 0) x} → Φ := fun x => x.1.1
  have hfib : ∀ φ, Nat.card {x // π x = φ} = Nat.card {s : G // S (φ₀, 0) (φ₀, s)} := by
    intro φ
    obtain ⟨t, ht⟩ := exists_coverSetoid hconn c φ₀ φ (0 : G)
    refine (Nat.card_congr ?_).symm
    exact
      { toFun := fun s => ⟨⟨(φ, t + s.1), Setoid.trans' S s.2 (by
          simpa [add_comm] using coverSetoid_add ht s.1)⟩, rfl⟩
        invFun := fun x => ⟨x.1.1.2 - t, Setoid.trans' S x.1.2 (Setoid.symm' S (by
          have := coverSetoid_add ht (x.1.1.2 - t)
          rw [zero_add, add_sub_cancel] at this
          rwa [show x.1.1 = (φ, x.1.1.2) from Prod.ext x.2 rfl]))⟩
        left_inv := fun s => Subtype.ext (add_sub_cancel_left t s.1)
        right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext x.2.symm (add_sub_cancel t _))) }
  have key : ∀ x y : {x // S (φ₀, 0) x}, π x = π y → x.1.2 = y.1.2 → x = y :=
    fun x y e e' => Subtype.ext (Prod.ext e e')
  have hF := numCircles_eq_mul π (A := A₀) (B := A₁) (a := r₀) (b := r₁) (fun _ => rfl)
    (fun _ => rfl) (fun x y e e' => key x y e' <| by
      have hle : circleSetoid A₀ A₁ ≤ Setoid.comap Subtype.val
          (circleSetoid (liftPerm r₀ c) (liftPerm r₁ (0 : Φ → G))) :=
        circleSetoid_le (fun x => circleSetoid_left (liftPerm r₀ c) (liftPerm r₁ 0) x.1)
          fun x => circleSetoid_right (liftPerm r₀ c) (liftPerm r₁ 0) x.1
      refine hcl x.1.1 _ _ ?_
      have hy : y.1 = (x.1.1, y.1.2) := Prod.ext e'.symm rfl
      rw [← hy]
      exact hle e) hfib
  have hV := numCircles_eq_mul π (A := A₁) (B := A₂) (a := r₁) (b := r₂) (fun _ => rfl)
    (fun _ => rfl) (fun x y e e' => key x y e' <|
      (circleSetoid_le (r := Setoid.ker fun z : {x // S (φ₀, 0) x} => z.1.2)
        (fun z => (add_zero z.1.2).symm) fun z => (add_zero z.1.2).symm) e) hfib
  have hE := numCircles_eq_mul π (A := A₀) (B := A₂) (a := r₀) (b := r₂) (fun _ => rfl)
    (fun _ => rfl) (fun x y e e' => by
      rcases (hΨ.circleSetoid₀₂_iff x y).1 e with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd e'.symm (h.ne₀ _)
      · exact absurd e'.symm (h.ne₂ _)
      · exact absurd ((congrArg r₀ e').trans (h.invol₀ _)) (h.ne₀₂ _)) hfib
  have := hΨ.eulerChar_le_two hΨc
  rw [eulerChar, hV, hE, hF] at this
  rw [eulerChar]
  push_cast at this
  linarith

/-- A homomorphism keeps classes of sheets. -/
theorem coverSetoid_map (f : G →+ H) {x y : Φ × G} (h : coverSetoid r₀ r₁ r₂ c x y) :
    coverSetoid r₀ r₁ r₂ (f ∘ c) (x.1, f x.2) (y.1, f y.2) := by
  have hle : coverSetoid r₀ r₁ r₂ c ≤
      Setoid.comap (fun z : Φ × G => (z.1, f z.2)) (coverSetoid r₀ r₁ r₂ (f ∘ c)) := by
    refine flagSetoid_le (fun z => ?_) (fun z => ?_) fun z => ?_
    all_goals rw [Setoid.comap_rel]
    · simpa using coverSetoid_step₀ r₀ r₁ r₂ (f ∘ c) z.1 (f z.2)
    · simpa using coverSetoid_step₁ r₀ r₁ r₂ (f ∘ c) z.1 (f z.2)
    · simpa using coverSetoid_step₂ r₀ r₁ r₂ (f ∘ c) z.1 (f z.2)
  exact hle h

/-- The image of a closed cochain is closed. -/
theorem IsClosed.map (h : IsClosed r₀ r₁ c) (f : G →+ H) : IsClosed r₀ r₁ (f ∘ c) := by
  intro φ s s' e
  set C := circleSetoid (liftPerm r₀ (f ∘ c)) (liftPerm r₁ (0 : Φ → H)) with hC
  have hle : C ≤ Setoid.comap (fun z : Φ × H => (z.1, z.2 - s)) C := by
    refine circleSetoid_le (fun z => ?_) fun z => ?_
    all_goals rw [Setoid.comap_rel]
    · simpa [add_sub_right_comm] using
        circleSetoid_left (liftPerm r₀ (f ∘ c)) (liftPerm r₁ (0 : Φ → H)) (z.1, z.2 - s)
    · simpa using
        circleSetoid_right (liftPerm r₀ (f ∘ c)) (liftPerm r₁ (0 : Φ → H)) (z.1, z.2 - s)
  have e0 : C (φ, 0) (φ, s' - s) := by simpa [Setoid.comap_rel] using hle e
  obtain ⟨⟨φ', t⟩, ht, e1⟩ := (exists_lift (fun z : Φ × G => (z.1, f z.2))
    (A := liftPerm r₀ c) (B := liftPerm r₁ 0) (fun z => by simp) (fun z => by simp) e0).1
    (φ, 0) (by simp)
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, ht⟩ := ht
  rw [← h φ' 0 t e1, map_zero] at ht
  exact (sub_eq_zero.1 ht.symm).symm

/-- An injective homomorphism reflects closed cochains. -/
theorem IsClosed.of_map {f : G →+ H} (hf : Function.Injective f)
    (h : IsClosed r₀ r₁ (f ∘ c)) : IsClosed r₀ r₁ c := by
  intro φ s s' e
  have hle : circleSetoid (liftPerm r₀ c) (liftPerm r₁ (0 : Φ → G)) ≤
      Setoid.comap (fun z : Φ × G => (z.1, f z.2))
        (circleSetoid (liftPerm r₀ (f ∘ c)) (liftPerm r₁ (0 : Φ → H))) := by
    refine circleSetoid_le (fun z => ?_) fun z => ?_
    all_goals rw [Setoid.comap_rel]
    · simpa using circleSetoid_left (liftPerm r₀ (f ∘ c)) (liftPerm r₁ (0 : Φ → H)) (z.1, f z.2)
    · simpa using circleSetoid_right (liftPerm r₀ (f ∘ c)) (liftPerm r₁ (0 : Φ → H)) (z.1, f z.2)
  exact hf (h φ _ _ (hle e))

/-- **On a sphere a closed cochain in a finite group is exact.** -/
theorem isExact_of_eulerChar_eq_two [Finite Φ] [Finite G] (h : IsFlagSurface r₀ r₁ r₂)
    (hconn : IsConnected r₀ r₁ r₂) (hc : IsCochain r₀ r₂ c) (hcl : IsClosed r₀ r₁ c)
    (hχ : eulerChar r₀ r₁ r₂ = 2) : IsExact r₀ r₁ r₂ c := by
  rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨φ₀⟩⟩
  · exact ⟨0, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hle := card_periods_mul_eulerChar_le h hconn hc hcl φ₀
  rw [hχ] at hle
  refine isExact_of_forall_period hconn φ₀ fun s hs => ?_
  have := (Finite.card_le_one_iff_subsingleton.1
    (show Nat.card {s : G // coverSetoid r₀ r₁ r₂ c (φ₀, 0) (φ₀, s)} ≤ 1 by omega)).elim
    ⟨s, hs⟩ ⟨0, Setoid.refl' _ _⟩
  exact congrArg Subtype.val this

/-- **With positive Euler characteristic a closed integral cochain is exact.** -/
theorem isExact_int_of_one_le_eulerChar [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (hconn : IsConnected r₀ r₁ r₂) {c : Φ → ℤ} (hc : IsCochain r₀ r₂ c) (hcl : IsClosed r₀ r₁ c)
    (hχ : 1 ≤ eulerChar r₀ r₁ r₂) : IsExact r₀ r₁ r₂ c := by
  classical
  rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨φ₀⟩⟩
  · exact ⟨0, isEmptyElim, isEmptyElim, isEmptyElim⟩
  refine isExact_of_forall_period hconn φ₀ fun k hk => ?_
  by_contra hk0
  set m : ℕ := 3 * k.natAbs
  have : NeZero m := ⟨by have := Int.natAbs_ne_zero.2 hk0; omega⟩
  let f : ℤ →+ ZMod m := Int.castAddHom _
  have hfc : IsCochain r₀ r₂ (f ∘ c) :=
    ⟨fun φ => by simp [hc.apply₀], fun φ => by simp [hc.apply₂]⟩
  have hle := card_periods_mul_eulerChar_le h hconn hfc (hcl.map f) φ₀
  have hk2 : coverSetoid r₀ r₁ r₂ c (φ₀, 0) (φ₀, k + k) :=
    Setoid.trans' _ hk (by simpa using coverSetoid_add hk k)
  have hne : ∀ j : ℤ, j = 1 ∨ j = 2 → f (j * k) ≠ 0 := by
    intro j hj e
    have h1 : (m : ℤ) ∣ j * k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (mul_ne_zero (by omega) hk0))
      (Int.natCast_dvd.1 h1)
    rw [Int.natAbs_mul] at h2
    rcases hj with rfl | rfl <;> simp only [m, Int.reduceAbs] at h2 <;> omega
  let p : Fin 3 → {s : ZMod m // coverSetoid r₀ r₁ r₂ (f ∘ c) (φ₀, 0) (φ₀, s)} :=
    ![⟨0, Setoid.refl' _ _⟩,
      ⟨f k, by simpa using coverSetoid_map f hk⟩,
      ⟨f (k + k), by simpa using coverSetoid_map f hk2⟩]
  have h1 := hne 1 (Or.inl rfl)
  have h2 := hne 2 (Or.inr rfl)
  rw [one_mul] at h1
  rw [two_mul] at h2
  have hp : Function.Injective p := by
    intro i j e
    have e' := congrArg Subtype.val e
    rw [map_add] at h2
    fin_cases i <;> fin_cases j <;> simp [p, eq_comm (a := (0 : ZMod m))] at e' ⊢ <;>
      simp_all
  have h3 := Nat.card_le_card_of_injective p hp
  simp only [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at h3
  nlinarith

/-- **With positive Euler characteristic a closed rational cochain is exact.** -/
theorem isExact_rat_of_one_le_eulerChar [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (hconn : IsConnected r₀ r₁ r₂) {c : Φ → ℚ} (hc : IsCochain r₀ r₂ c) (hcl : IsClosed r₀ r₁ c)
    (hχ : 1 ≤ eulerChar r₀ r₁ r₂) : IsExact r₀ r₁ r₂ c := by
  classical
  cases nonempty_fintype Φ
  set N : ℕ := ∏ φ, (c φ).den with hN
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun φ _ => (c φ).den_nz)
  have hint : ∀ φ, ∃ z : ℤ, (N : ℚ) * c φ = z := fun φ => by
    refine ⟨(∏ ψ ∈ Finset.univ.erase φ, (c ψ).den : ℕ) * (c φ).num, ?_⟩
    rw [hN, ← Finset.mul_prod_erase _ _ (Finset.mem_univ φ), Nat.cast_mul, Int.cast_mul,
      Int.cast_natCast, ← Rat.mul_den_eq_num (c φ)]
    ring
  choose z hz using hint
  have hzc : IsCochain r₀ r₂ z := by
    refine ⟨fun φ => ?_, fun φ => ?_⟩ <;> apply Int.cast_injective (α := ℚ)
    · rw [Int.cast_neg, ← hz, ← hz, hc.apply₀, mul_neg]
    · rw [← hz, ← hz, hc.apply₂]
  have hzcl : IsClosed r₀ r₁ z := IsClosed.of_map (f := Int.castAddHom ℚ) Int.cast_injective <| by
    convert hcl.map (AddMonoidHom.mulLeft (N : ℚ)) using 1
    exact funext fun φ => (hz φ).symm
  obtain ⟨P, h1, h2, h3⟩ := isExact_int_of_one_le_eulerChar h hconn hzc hzcl hχ
  refine ⟨fun φ => P φ / N, fun φ => by simp [h1], fun φ => by simp [h2], fun φ => ?_⟩
  rw [← sub_div, eq_div_iff hN0, mul_comm, hz, ← Int.cast_sub, ← h3]

end FlagSurface
