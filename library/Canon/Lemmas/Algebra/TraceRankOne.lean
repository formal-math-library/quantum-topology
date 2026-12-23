/-
Idempotents of rank one for a trace form.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Idempotents of rank one for a trace form

Let `A` be an algebra over a field `k` with a trace `tr : A →ₗ[k] k`, a linear functional with
`tr (a * b) = tr (b * a)`. An element `a` is *negligible* when `tr (a * g) = 0` for every `g`;
the negligible elements form a two-sided ideal. An element `p` has *rank one* for `tr` when it
is not negligible and every `p * f * p` is a multiple of `p` up to a negligible element: in the
quotient of `A` by the negligible elements `p ≠ 0` and `p A p = k p`.

* `TraceRankOne.IsRankOne.of_exact`: an element with `tr p ≠ 0` and `p A p = k p` has rank one.
* `TraceRankOne.IsRankOne.of_conj`: rank one passes from `p'` to `p` when
  `p = p u p' u' p` and `p' = v p v'`.
* `TraceRankOne.IsRankOne.map_algEquiv_iff`: isomorphisms of algebras with traces preserve
  rank one.
* `TraceRankOne.IsRankOne.of_extension`: **descent**. Let `ι : A → B` be a homomorphism of
  algebras with traces, `p` an idempotent of `A` and `P` an idempotent of `B` under `ι p` that
  commutes with `ι (p A p)` and has rank one, and let `tr (ι a * P)` be a constant multiple of
  `tr a` for `a` in `p A p`. Then `p` has rank one.
* `TraceRankOne.tr_map_mul_eq`: the constant multiple, from a partial trace `y` of `P`
  with `p * y * p` a multiple of `p`.
-/

namespace TraceRankOne

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- An element `a` is negligible for the functional `tr` when `tr (a * g) = 0` for every `g`. -/
def Negligible (tr : A →ₗ[k] k) (a : A) : Prop :=
  ∀ g : A, tr (a * g) = 0

/-- An element `p` has rank one for the functional `tr` when it is not negligible and every
`p * f * p` is a multiple of `p` up to a negligible element. -/
def IsRankOne (tr : A →ₗ[k] k) (p : A) : Prop :=
  ¬ Negligible tr p ∧ ∀ f : A, ∃ c : k, Negligible tr (p * f * p - c • p)

namespace Negligible

variable {tr : A →ₗ[k] k}

/-- Zero is negligible. -/
theorem zero : Negligible tr (0 : A) := fun g => by rw [zero_mul, map_zero]

/-- A negligible element has trace zero. -/
theorem tr_eq_zero {a : A} (ha : Negligible tr a) : tr a = 0 := by
  have h := ha 1
  rwa [mul_one] at h

/-- A right multiple of a negligible element is negligible. -/
theorem mul_right {a : A} (ha : Negligible tr a) (b : A) : Negligible tr (a * b) :=
  fun g => by rw [mul_assoc]; exact ha (b * g)

/-- A left multiple of a negligible element is negligible, for a trace. -/
theorem mul_left (htr : ∀ a b : A, tr (a * b) = tr (b * a)) {a : A} (ha : Negligible tr a)
    (b : A) : Negligible tr (b * a) :=
  fun g => by
    rw [mul_assoc, htr, mul_assoc]
    exact ha (g * b)

end Negligible

namespace IsRankOne

variable {tr : A →ₗ[k] k}

/-- An idempotent of rank one for a trace has nonzero trace. -/
theorem tr_ne_zero (htr : ∀ a b : A, tr (a * b) = tr (b * a)) {p : A} (hp : p * p = p)
    (h : IsRankOne tr p) : tr p ≠ 0 := by
  intro h0
  refine h.1 fun g => ?_
  obtain ⟨c, hc⟩ := h.2 g
  have h1 := hc.tr_eq_zero
  rw [map_sub, map_smul, h0, smul_zero, sub_zero] at h1
  have h2 : tr (p * g * p) = tr (p * g) := by
    rw [htr, ← mul_assoc, hp]
  rw [← h2, h1]

/-- An element `p` with `tr p ≠ 0` all of whose compressions `p * f * p` are multiples of `p`
has rank one. -/
theorem of_exact {p : A} (hp : tr p ≠ 0) (h : ∀ f : A, ∃ c : k, p * f * p = c • p) :
    IsRankOne tr p := by
  refine ⟨fun hn => hp hn.tr_eq_zero, fun f => ?_⟩
  obtain ⟨c, hc⟩ := h f
  exact ⟨c, by rw [hc, sub_self]; exact Negligible.zero⟩

/-- Rank one passes from `p'` to `p` when `p = p u p' u' p` and `p' = v p v'`. -/
theorem of_conj (htr : ∀ a b : A, tr (a * b) = tr (b * a)) {p p' : A} (h : IsRankOne tr p')
    (u u' v v' : A) (h₁ : p * u * p' * u' * p = p) (h₂ : v * p * v' = p') : IsRankOne tr p := by
  refine ⟨fun hn => h.1 ?_, fun f => ?_⟩
  · rw [← h₂]
    exact (hn.mul_left htr v).mul_right v'
  · obtain ⟨c, hc⟩ := h.2 (u' * p * f * p * u)
    refine ⟨c, ?_⟩
    have e : p * f * p - c • p =
        p * u * (p' * (u' * p * f * p * u) * p' - c • p') * (u' * p) := by
      have e1 : p * u * (p' * (u' * p * f * p * u) * p' - c • p') * (u' * p) =
          (p * u * p' * u' * p) * f * (p * u * p' * u' * p) - c • (p * u * p' * u' * p) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [e1, h₁]
    rw [e]
    exact ((hc.mul_left htr (p * u)).mul_right (u' * p))

/-- An isomorphism of algebras that preserves the functionals preserves negligible elements. -/
theorem _root_.TraceRankOne.Negligible.map_algEquiv_iff {trA : A →ₗ[k] k} {trB : B →ₗ[k] k}
    (e : A ≃ₐ[k] B) (he : ∀ a : A, trB (e a) = trA a) (a : A) :
    Negligible trB (e a) ↔ Negligible trA a := by
  constructor
  · intro h g
    rw [← he, map_mul]
    exact h (e g)
  · intro h g
    obtain ⟨g, rfl⟩ := e.surjective g
    rw [← map_mul, he]
    exact h g

/-- An isomorphism of algebras that preserves the functionals preserves rank one. -/
theorem map_algEquiv_iff {trA : A →ₗ[k] k} {trB : B →ₗ[k] k} (e : A ≃ₐ[k] B)
    (he : ∀ a : A, trB (e a) = trA a) (p : A) :
    IsRankOne trB (e p) ↔ IsRankOne trA p := by
  have key : ∀ (f : A) (c : k), Negligible trB (e p * e f * e p - c • e p) ↔
      Negligible trA (p * f * p - c • p) := fun f c => by
    rw [← Negligible.map_algEquiv_iff e he, map_sub, map_mul, map_mul, map_smul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((Negligible.map_algEquiv_iff e he p).2 h), fun f => ?_⟩
    obtain ⟨c, hc⟩ := h2 (e f)
    exact ⟨c, (key f c).1 hc⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((Negligible.map_algEquiv_iff e he p).1 h), fun f => ?_⟩
    obtain ⟨f, rfl⟩ := e.surjective f
    obtain ⟨c, hc⟩ := h2 f
    exact ⟨c, (key f c).2 hc⟩

/-- **Descent of rank one.** Let `ι : A → B` be a homomorphism of algebras with traces, `p` an
idempotent of `A`, and `P` an idempotent of `B` with `ι p * P = P` that commutes with the
elements `ι (p * f * p)` and has rank one. If the trace of `ι a * P` is a constant multiple of
the trace of `a` for the elements `a = p * f * p`, then `p` has rank one. -/
theorem of_extension {trA : A →ₗ[k] k} {trB : B →ₗ[k] k}
    (htrA : ∀ a b : A, trA (a * b) = trA (b * a)) (htrB : ∀ a b : B, trB (a * b) = trB (b * a))
    (ι : A →ₐ[k] B) {p : A} {P : B} (hp : p * p = p) (hP : P * P = P) (hpP : ι p * P = P)
    (hcomm : ∀ f : A, ι (p * f * p) * P = P * ι (p * f * p)) (hR : IsRankOne trB P)
    (w : k) (hw : ∀ f : A, trB (ι (p * f * p) * P) = w * trA (p * f * p)) :
    IsRankOne trA p := by
  have hP0 : trB P ≠ 0 := hR.tr_ne_zero htrB hP
  -- the scalar by which `ι (p f p)` acts on `P`, up to negligible elements
  have key : ∀ f : A, Negligible trB (ι (p * f * p) * P - (w * trA (p * f * p) / trB P) • P) := by
    intro f
    obtain ⟨c, hc⟩ := hR.2 (ι (p * f * p))
    have e : P * ι (p * f * p) * P = ι (p * f * p) * P := by
      rw [← hcomm, mul_assoc, hP]
    rw [e] at hc
    have h1 := hc.tr_eq_zero
    rw [map_sub, map_smul, hw, smul_eq_mul] at h1
    have hc' : c = w * trA (p * f * p) / trB P := by
      field_simp
      linear_combination -h1
    rw [← hc']
    exact hc
  have hpp : p * 1 * p = p := by rw [mul_one, hp]
  -- the scalar of `p` is one
  have hw1 : w * trA p = trB P := by
    have h1 := (key 1).tr_eq_zero
    rw [hpp, hpP, map_sub, map_smul, smul_eq_mul] at h1
    field_simp at h1
    linear_combination -h1
  have hA0 : trA p ≠ 0 := fun h0 => hP0 (by rw [← hw1, h0, mul_zero])
  have hw0 : w ≠ 0 := fun h0 => hP0 (by rw [← hw1, h0, zero_mul])
  -- the trace is multiplicative on `p A p`, up to the factor `tr p`
  have hmul : ∀ f g : A, trA (p * f * p * (p * g * p)) * trA p =
      trA (p * f * p) * trA (p * g * p) := by
    intro f g
    have e1 : p * f * p * (p * g * p) = p * (f * p * g) * p := by
      simp only [mul_assoc]
      rw [← mul_assoc p p, hp]
    have e2 : ι (p * f * p) * ι (p * g * p) * P =
        ι (p * f * p) * P * (ι (p * g * p) * P) := by
      have e3 : P * (ι (p * g * p) * P) = ι (p * g * p) * P := by
        rw [← mul_assoc, ← hcomm, mul_assoc, hP]
      rw [mul_assoc (ι (p * f * p)) P, e3, mul_assoc]
    have h1 := hw (f * p * g)
    rw [← e1, map_mul ι, e2] at h1
    have h2 := key f (ι (p * g * p) * P)
    rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul] at h2
    have e4 : P * (ι (p * g * p) * P) = ι (p * g * p) * P := by
      rw [← mul_assoc, ← hcomm, mul_assoc, hP]
    rw [e4, hw g] at h2
    have h3 : trB (ι (p * f * p) * P * (ι (p * g * p) * P)) =
        w * trA (p * f * p) / trB P * (w * trA (p * g * p)) := by
      linear_combination h2
    rw [h3, ← hw1] at h1
    field_simp at h1
    linear_combination -h1
  refine ⟨fun hn => hA0 hn.tr_eq_zero, fun f => ⟨trA (p * f * p) / trA p, fun g => ?_⟩⟩
  have e1 : trA (p * f * p * g) = trA (p * f * p * (p * g * p)) := by
    have e : p * f * p * (p * g * p) = p * f * (p * p) * g * p := by
      simp only [mul_assoc]
    rw [e, hp, htrA (p * f * p * g) p, ← mul_assoc, ← mul_assoc, ← mul_assoc, hp]
  have e2 : trA (p * g) = trA (p * g * p) := by
    rw [htrA (p * g) p, ← mul_assoc, hp]
  have h1 := hmul f g
  rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul, e1, e2]
  field_simp
  linear_combination h1

/-- **Descent of rank one**, for an idempotent `P = ι p * Q` with `Q` commuting with the image
of `ι`. -/
theorem of_extension_mul {trA : A →ₗ[k] k} {trB : B →ₗ[k] k}
    (htrA : ∀ a b : A, trA (a * b) = trA (b * a)) (htrB : ∀ a b : B, trB (a * b) = trB (b * a))
    (ι : A →ₐ[k] B) {p : A} {P : B} (hp : p * p = p) (hP : P * P = P) (Q : B)
    (hPQ : P = ι p * Q) (hQ : ∀ g : A, Q * ι g = ι g * Q) (hR : IsRankOne trB P)
    (w : k) (hw : ∀ f : A, trB (ι (p * f * p) * P) = w * trA (p * f * p)) :
    IsRankOne trA p := by
  refine of_extension htrA htrB ι hp hP ?_ (fun f => ?_) hR w hw
  · rw [hPQ, ← mul_assoc, ← map_mul, hp]
  · have e1 : ι (p * f * p) * (ι p * Q) = ι (p * f * p) * Q := by
      rw [← mul_assoc, ← map_mul, mul_assoc (p * f), hp]
    have e2 : ι p * Q * ι (p * f * p) = ι (p * f * p) * Q := by
      rw [mul_assoc, hQ, ← mul_assoc, ← map_mul, ← mul_assoc, ← mul_assoc, hp]
    rw [hPQ, e1, e2]

end IsRankOne

/-- The trace of `ι (p f p) * P` from a partial trace of `P`: if `tr (ι a * P) = tr (a * y)` for
all `a` and `p * y * p = c • p` for an idempotent `p`, then
`tr (ι (p * f * p) * P) = c * tr (p * f * p)`. -/
theorem tr_map_mul_eq {trA : A →ₗ[k] k} {trB : B →ₗ[k] k}
    (htrA : ∀ a b : A, trA (a * b) = trA (b * a)) (ι : A →ₐ[k] B) {p : A} {P : B}
    (hp : p * p = p) (y : A) (hy : ∀ a : A, trB (ι a * P) = trA (a * y)) (c : k)
    (hc : p * y * p = c • p) (f : A) :
    trB (ι (p * f * p) * P) = c * trA (p * f * p) := by
  have e1 : p * f * p * y = p * (f * (p * y)) := by simp only [mul_assoc]
  have e2 : f * (p * y) * p = f * (p * y * p) := by simp only [mul_assoc]
  have e3 : f * p = f * p * p := by rw [mul_assoc, hp]
  rw [hy, e1, htrA, e2, hc, mul_smul_comm, map_smul, smul_eq_mul, e3, ← htrA, ← mul_assoc]

end TraceRankOne
