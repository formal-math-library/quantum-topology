/-
Closed surfaces given by three involutions of their flags.
-/
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.StateCircles.TwoCycles

/-!
# Surfaces given by flags

A closed surface cut into polygons has as flags the triples of a polygon, one of its sides and an
end of that side.  Three involutions change the end, the side and the polygon.  The points, sides
and polygons are the orbits of the pairs of involutions, so they are counted by
`StateCircles.numCircles`.

* `FlagSurface.IsFlagSurface`: the three involutions.
* `FlagSurface.IsFlagSurface.eulerChar_le_two`: a connected surface has Euler characteristic at
  most two.
* `FlagSurface.IsFlagSurface.even_eulerChar`: an oriented one has an even one.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace FlagSurface

variable {Φ : Type*}

/-- The involutions of the flags of a closed surface: `r₀` changes the end, `r₁` the side and
`r₂` the polygon. -/
structure IsFlagSurface (r₀ r₁ r₂ : Perm Φ) : Prop where
  /-- Changing the end twice does nothing. -/
  invol₀ : ∀ φ, r₀ (r₀ φ) = φ
  /-- Changing the side twice does nothing. -/
  invol₁ : ∀ φ, r₁ (r₁ φ) = φ
  /-- Changing the polygon twice does nothing. -/
  invol₂ : ∀ φ, r₂ (r₂ φ) = φ
  /-- A side has two ends. -/
  ne₀ : ∀ φ, r₀ φ ≠ φ
  /-- A point of a polygon has two sides. -/
  ne₁ : ∀ φ, r₁ φ ≠ φ
  /-- A side has two polygons. -/
  ne₂ : ∀ φ, r₂ φ ≠ φ
  /-- Changing the polygon and the end commute. -/
  comm : ∀ φ, r₀ (r₂ φ) = r₂ (r₀ φ)
  /-- The other polygon sees the same end. -/
  ne₀₂ : ∀ φ, r₀ φ ≠ r₂ φ

/-- The number of points less that of sides plus that of polygons. -/
noncomputable def eulerChar (r₀ r₁ r₂ : Perm Φ) : ℤ :=
  (numCircles r₁ r₂ : ℤ) - numCircles r₀ r₂ + numCircles r₀ r₁

/-- The flags that the three involutions join. -/
def flagSetoid (r₀ r₁ r₂ : Perm Φ) : Setoid Φ :=
  circleSetoid r₀ r₁ ⊔ circleSetoid r₁ r₂

/-- The surface is connected. -/
def IsConnected (r₀ r₁ r₂ : Perm Φ) : Prop :=
  ∀ φ ψ, flagSetoid r₀ r₁ r₂ φ ψ

/-- An involution moves a flag within its class. -/
theorem flagSetoid_apply₀ (r₀ r₁ r₂ : Perm Φ) (φ : Φ) : flagSetoid r₀ r₁ r₂ φ (r₀ φ) :=
  (le_sup_left : circleSetoid r₀ r₁ ≤ _) (circleSetoid_left r₀ r₁ φ)

/-- An involution moves a flag within its class. -/
theorem flagSetoid_apply₁ (r₀ r₁ r₂ : Perm Φ) (φ : Φ) : flagSetoid r₀ r₁ r₂ φ (r₁ φ) :=
  (le_sup_left : circleSetoid r₀ r₁ ≤ _) (circleSetoid_right r₀ r₁ φ)

/-- An involution moves a flag within its class. -/
theorem flagSetoid_apply₂ (r₀ r₁ r₂ : Perm Φ) (φ : Φ) : flagSetoid r₀ r₁ r₂ φ (r₂ φ) :=
  (le_sup_right : circleSetoid r₁ r₂ ≤ _) (circleSetoid_right r₁ r₂ φ)

/-- An equivalence that holds along the three involutions holds on every class. -/
theorem flagSetoid_le {r₀ r₁ r₂ : Perm Φ} {r : Setoid Φ} (h₀ : ∀ φ, r φ (r₀ φ))
    (h₁ : ∀ φ, r φ (r₁ φ)) (h₂ : ∀ φ, r φ (r₂ φ)) : flagSetoid r₀ r₁ r₂ ≤ r :=
  sup_le (circleSetoid_le h₀ h₁) (circleSetoid_le h₁ h₂)

namespace IsFlagSurface

variable {r₀ r₁ r₂ : Perm Φ}

/-- The flags of one side. -/
theorem circleSetoid₀₂_iff (h : IsFlagSurface r₀ r₁ r₂) (φ ψ : Φ) :
    circleSetoid r₀ r₂ φ ψ ↔ ψ = φ ∨ ψ = r₀ φ ∨ ψ = r₂ φ ∨ ψ = r₀ (r₂ φ) := by
  constructor
  · intro hφψ
    induction hφψ with
    | rel a b hab => rcases hab with rfl | rfl <;> simp
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl | rfl | rfl <;> simp [h.invol₀, h.invol₂, h.comm]
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | rfl | rfl | rfl <;> rcases ih' with rfl | rfl | rfl | rfl <;>
        simp [h.invol₀, h.invol₂, h.comm]
  · rintro (rfl | rfl | rfl | rfl)
    · exact Setoid.refl' _ _
    · exact circleSetoid_left r₀ r₂ _
    · exact circleSetoid_right r₀ r₂ _
    · exact Setoid.trans' _ (circleSetoid_right r₀ r₂ φ) (circleSetoid_left r₀ r₂ _)

/-- **Every side has four flags.** -/
theorem card_eq_four_mul [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂) :
    Nat.card Φ = 4 * numCircles r₀ r₂ := by
  classical
  cases nonempty_fintype Φ
  let s := circleSetoid r₀ r₂
  have hfib : ∀ q : Quotient s,
      (Finset.univ.filter fun φ => (Quotient.mk s φ) = q).card = 4 := by
    intro q
    induction q using Quotient.inductionOn with
    | _ φ =>
      have hset : (Finset.univ.filter fun ψ => Quotient.mk s ψ = Quotient.mk s φ) =
          {φ, r₀ φ, r₂ φ, r₀ (r₂ φ)} := by
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← h.circleSetoid₀₂_iff]
        exact ⟨fun e => Setoid.symm' s e, fun e => Setoid.symm' s e⟩
      have h1 := h.ne₀ φ
      have h2 := h.ne₂ φ
      have h3 := h.ne₀₂ φ
      have h4 : r₀ (r₂ φ) ≠ φ := fun e => h3 (by
        calc r₀ φ = r₀ (r₀ (r₂ φ)) := by rw [e]
          _ = r₂ φ := h.invol₀ _)
      have h5 : r₀ (r₂ φ) ≠ r₀ φ := fun e => h2 (r₀.injective e)
      have h6 : r₀ (r₂ φ) ≠ r₂ φ := h.ne₀ _
      rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [h1.symm, h2.symm, h3, h4.symm, h5.symm, h6.symm]
  rw [numCircles, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Quotient.mk s) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun q _ => hfib q, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    mul_comm]

/-- **A connected surface has Euler characteristic at most two.** -/
theorem eulerChar_le_two [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂) :
    eulerChar r₀ r₁ r₂ ≤ 2 := by
  classical
  obtain ⟨g, hg⟩ := Perm.exists_genus (r₂ * r₁) (r₁ * r₀)
  have hab : r₂ * r₁ * (r₁ * r₀) = r₂ * r₀ := by
    ext φ; simp [h.invol₁]
  rw [hab, card_sameCycle_quotient h.invol₁ h.ne₁ h.invol₂ h.ne₂,
    card_sameCycle_quotient h.invol₀ h.ne₀ h.invol₁ h.ne₁,
    card_sameCycle_quotient h.invol₀ h.ne₀ h.invol₂ h.ne₂, h.card_eq_four_mul] at hg
  set R := Perm.SameCycle.setoid (r₂ * r₁) ⊔ Perm.SameCycle.setoid (r₁ * r₀) with hR
  have ha : ∀ {u v : Φ}, (r₂ * r₁).SameCycle u v → R u v := fun huv =>
    (le_sup_left : Perm.SameCycle.setoid (r₂ * r₁) ≤ R) huv
  have hb : ∀ {u v : Φ}, (r₁ * r₀).SameCycle u v → R u v := fun huv =>
    (le_sup_right : Perm.SameCycle.setoid (r₁ * r₀) ≤ R) huv
  have h0 : ∀ φ, R (r₁ φ) (r₀ φ) := fun φ =>
    Setoid.symm' R (hb ⟨1, by simp [h.invol₀]⟩)
  have h2 : ∀ φ, R (r₁ φ) (r₂ φ) := fun φ => ha ⟨1, by simp [h.invol₁]⟩
  have hflip : R ≤ Setoid.comap r₁ R := by
    refine sup_le (fun u v huv => ?_) fun u v huv => ?_
    · exact ha ((sameCycle_alpha_iff h.invol₁ h.invol₂ u v).2 huv)
    · have h1 := hb ((sameCycle_alpha_iff h.invol₀ h.invol₁ u v).2 huv)
      exact Setoid.trans' R (h0 u) (Setoid.trans' R h1 (Setoid.symm' R (h0 v)))
  have hclass : Nat.card (Quotient R) ≤ 2 := by
    rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨φ₀⟩⟩
    · simp [Nat.card_of_isEmpty]
    let f : Bool → Quotient R := fun b => Quotient.mk R (if b then r₁ φ₀ else φ₀)
    have hf : Function.Surjective f := by
      have hflip' : ∀ {u v : Φ}, R u v → R (r₁ u) (r₁ v) := fun huv => hflip huv
      let S : Setoid Φ := ⟨fun φ ψ => R φ ψ ∨ R (r₁ φ) ψ,
        fun φ => Or.inl (Setoid.refl' R φ), ?_, ?_⟩
      · have hle : flagSetoid r₀ r₁ r₂ ≤ S :=
          flagSetoid_le (fun φ => Or.inr (h0 φ)) (fun φ => Or.inr (Setoid.refl' R _))
            fun φ => Or.inr (h2 φ)
        intro q
        induction q using Quotient.inductionOn with
        | _ ψ =>
          rcases hle (hc φ₀ ψ) with e | e
          · exact ⟨false, Quotient.sound e⟩
          · exact ⟨true, Quotient.sound e⟩
      · rintro φ ψ (e | e)
        · exact Or.inl (Setoid.symm' R e)
        · exact Or.inr (Setoid.symm' R (by simpa [h.invol₁] using hflip' e))
      · rintro φ ψ χ (e | e) (e' | e')
        · exact Or.inl (Setoid.trans' R e e')
        · exact Or.inr (Setoid.trans' R (hflip' e) e')
        · exact Or.inr (Setoid.trans' R e e')
        · exact Or.inl (Setoid.trans' R (by simpa [h.invol₁] using hflip' e) e')
    simpa using Nat.card_le_card_of_surjective f hf
  unfold eulerChar
  omega

/-- Flags of one sign stand for the classes of two involutions that change the sign. -/
theorem card_sameCycle_half [Finite Φ] {α τ : Perm Φ} (hα : ∀ φ, α (α φ) = φ)
    (hτ : ∀ φ, τ (τ φ) = φ) {ε : Φ → Bool} (hεα : ∀ φ, ε (α φ) = !ε φ)
    (hετ : ∀ φ, ε (τ φ) = !ε φ) (f : Perm {φ // ε φ = true}) (hf : ∀ φ, (f φ : Φ) = τ (α φ)) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = numCircles α τ := by
  have hpow : ∀ (k : ℕ) φ, ((f ^ k) φ : Φ) = ((τ * α) ^ k) φ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro φ; simp [pow_succ', Perm.mul_apply, ih, hf]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' Subtype.val fun u v huv => ?_) ⟨?_, ?_⟩)
  · obtain ⟨k, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq huv
    exact (circleSetoid_iff_sameCycle hα hτ _ _).2 (Or.inl ⟨k, by simp [hpow]⟩)
  · intro p q
    induction p using Quotient.inductionOn with
    | _ u =>
      induction q using Quotient.inductionOn with
      | _ v =>
        intro e
        rcases (circleSetoid_iff_sameCycle hα hτ _ _).1 (Quotient.exact e) with e | e
        · obtain ⟨k, hk⟩ := e.exists_nat_pow_eq
          exact Quotient.sound ⟨k, Subtype.ext (by simp [hpow, hk])⟩
        · have hne : ε (α u) = ε v :=
            (Perm.sameCycle_setoid_le_of_step _ (Setoid.ker ε)
              (fun φ => show ε φ = ε ((τ * α) φ) by simp [hεα, hετ])) e
          rw [hεα, u.2, v.2] at hne
          exact absurd hne Bool.false_ne_true
  · intro q
    induction q using Quotient.inductionOn with
    | _ φ =>
      cases hφ : ε φ
      · exact ⟨Quotient.mk _ ⟨α φ, by simp [hεα, hφ]⟩,
          Quotient.sound (Setoid.symm' _ (circleSetoid_left α τ φ))⟩
      · exact ⟨Quotient.mk _ ⟨φ, hφ⟩, rfl⟩

/-- **An oriented connected surface has an even Euler characteristic.**  The orientation is a
sign of the flags that all three involutions change. -/
theorem even_eulerChar [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂)
    {ε : Φ → Bool} (hε₀ : ∀ φ, ε (r₀ φ) = !ε φ) (hε₁ : ∀ φ, ε (r₁ φ) = !ε φ)
    (hε₂ : ∀ φ, ε (r₂ φ) = !ε φ) : Even (eulerChar r₀ r₁ r₂) := by
  classical
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · have h0 : ∀ (α τ : Perm Φ), numCircles α τ = 0 := fun α τ => by
      simp [numCircles, Nat.card_of_isEmpty]
    simp [eulerChar, h0]
  let a : Perm {φ // ε φ = true} :=
    (r₂ * r₁).subtypePerm fun φ => by simp [hε₁, hε₂]
  let b : Perm {φ // ε φ = true} :=
    (r₁ * r₀).subtypePerm fun φ => by simp [hε₁, hε₀]
  obtain ⟨g, hg⟩ := Perm.exists_genus a b
  rw [card_sameCycle_half h.invol₁ h.invol₂ hε₁ hε₂ a fun _ => rfl,
    card_sameCycle_half h.invol₀ h.invol₁ hε₀ hε₁ b fun _ => rfl,
    card_sameCycle_half h.invol₀ h.invol₂ hε₀ hε₂ (a * b)
      fun φ => (congrArg r₂ (h.invol₁ _) : (r₂ (r₁ (r₁ (r₀ φ.1))) : Φ) = r₂ (r₀ φ.1))] at hg
  have hhalf : Nat.card Φ = 2 * Nat.card {φ // ε φ = true} := by
    rw [two_mul, ← Nat.card_sum]
    exact Nat.card_congr
      { toFun := fun φ => if hφ : ε φ = true then .inl ⟨φ, hφ⟩
          else .inr ⟨r₁ φ, by simp [hε₁, Bool.eq_false_iff.2 hφ]⟩
        invFun := Sum.elim Subtype.val fun φ => r₁ φ.1
        left_inv := fun φ => by by_cases hφ : ε φ = true <;> simp [hφ, h.invol₁]
        right_inv := by
          rintro (⟨φ, hφ⟩ | ⟨φ, hφ⟩) <;> simp [hφ, hε₁, h.invol₁] }
  have hone : Nat.card (Quotient (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b)) = 1 := by
    set R := Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b with hR
    let top : Φ → {φ // ε φ = true} := fun φ => if hφ : ε φ = true then ⟨φ, hφ⟩
      else ⟨r₁ φ, by simp [hε₁, Bool.eq_false_iff.2 hφ]⟩
    have ha : ∀ u, R u (a u) := fun u =>
      (le_sup_left : Perm.SameCycle.setoid a ≤ R) ⟨1, by simp⟩
    have hb : ∀ u, R u (b u) := fun u =>
      (le_sup_right : Perm.SameCycle.setoid b ≤ R) ⟨1, by simp⟩
    have hle : flagSetoid r₀ r₁ r₂ ≤ Setoid.comap top R := by
      refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_
      · change R (top φ) (top (r₀ φ))
        cases hφ : ε φ
        · convert Setoid.symm' R (hb (top (r₀ φ))) using 1
          exact Subtype.ext (by simp [top, b, hφ, hε₀, h.invol₀])
        · convert hb (top φ) using 1
          exact Subtype.ext (by simp [top, b, hφ, hε₀])
      · change R (top φ) (top (r₁ φ))
        rw [show top (r₁ φ) = top φ from Subtype.ext (by
          cases hφ : ε φ <;> simp [top, hφ, hε₁, h.invol₁])]
      · change R (top φ) (top (r₂ φ))
        cases hφ : ε φ
        · convert ha (top φ) using 1
          exact Subtype.ext (by simp [top, a, hφ, hε₂, h.invol₁])
        · convert Setoid.symm' R (ha (top (r₂ φ))) using 1
          exact Subtype.ext (by simp [top, a, hφ, hε₂, h.invol₁, h.invol₂])
    obtain ⟨φ₀⟩ := hΦ
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk R (top φ₀)⟩⟩
    induction p using Quotient.inductionOn with
    | _ u =>
      induction q using Quotient.inductionOn with
      | _ v =>
        refine Quotient.sound ?_
        have := hle (hc u.1 v.1)
        simpa [Setoid.comap_rel, top, u.2, v.2] using this
  rw [hone] at hg
  have h4 := h.card_eq_four_mul
  refine ⟨1 - (g : ℤ), ?_⟩
  unfold eulerChar
  omega

end IsFlagSurface

end FlagSurface
