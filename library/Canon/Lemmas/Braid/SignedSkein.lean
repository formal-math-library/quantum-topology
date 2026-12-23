import Canon.Lemmas.Braid.PureGenerators
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.Braid.SkeinUniqueness
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Signs in a skein relation

Let a Markov invariant of braids satisfy Conway's skein relation up to one sign at each crossing,
and let that sign depend only on the permutations of the two braids around the crossing.  If the
invariant does not vanish on the unknot and its value on `σ³` is not that of the relation with
`z²` replaced by `-z²`, the signs are a coboundary: a sign for each braid, depending only on the
permutation and invariant under Markov moves, makes the relation exact.

Every permutation has a braid on which the invariant does not vanish.  So two orders at two
crossings give a square relation between the signs; the product of the two signs at a
transposition and back is then one constant, which `σ³` evaluates; and when it is one the signs
define an action of the braid group which factors through the permutations.

## Main definitions

* `Braid.SignedSkein`: a Markov invariant with a skein relation up to signs.

## Main results

* `Braid.SignedSkein.exists_normalisation`: the signs are a coboundary.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- A transposition of neighbours is its own inverse. -/
theorem adjSwap_mul_adjSwap_self (i : Fin (n - 1)) : adjSwap n i * adjSwap n i = 1 :=
  Equiv.swap_mul_self _ _

/-- A transposition of neighbours cancels itself on the left. -/
theorem adjSwap_mul_cancel_left (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) :
    adjSwap n i * (adjSwap n i * π) = π := by
  rw [← mul_assoc, adjSwap_mul_adjSwap_self, one_mul]

/-- Any two generators are conjugate. -/
theorem exists_conj_σ (i j : Fin (n - 1)) : ∃ δ : BraidGroup n, δ * σ j * δ⁻¹ = σ i := by
  suffices h : ∀ k (hk : k < n - 1), ∃ δ : BraidGroup n,
      δ * σ ⟨0, by omega⟩ * δ⁻¹ = σ ⟨k, hk⟩ by
    obtain ⟨a, ha⟩ := h i i.isLt
    obtain ⟨b, hb⟩ := h j j.isLt
    refine ⟨a * b⁻¹, ?_⟩
    rw [← hb, ← ha]
    group
  intro k
  induction k with
  | zero => exact fun hk => ⟨1, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨δ, hδ⟩ := ih (by omega)
    refine ⟨σ ⟨k, by omega⟩ * σ ⟨k + 1, hk⟩ * δ, ?_⟩
    calc _ = σ ⟨k, by omega⟩ * σ ⟨k + 1, hk⟩ * (δ * σ ⟨0, by omega⟩ * δ⁻¹) *
          (σ ⟨k + 1, hk⟩)⁻¹ * (σ ⟨k, by omega⟩)⁻¹ := by group
      _ = _ := by
        rw [hδ, σ_braid (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl]
        group

/-- The permutation after adding a strand depends only on the permutation. -/
theorem toPerm_inclSucc_congr {β β' : BraidGroup n} (h : toPerm n β = toPerm n β') :
    toPerm (n + 1) (inclSucc n β) = toPerm (n + 1) (inclSucc n β') := by
  refine Equiv.ext fun x => ?_
  induction x using Fin.lastCases with
  | last => rw [toPerm_inclSucc_last, toPerm_inclSucc_last]
  | cast x => rw [toPerm_inclSucc_castSucc, toPerm_inclSucc_castSucc, h]

/-- A homomorphism which kills the squares of the generators kills the pure braids. -/
theorem eq_one_of_forall_σ_sq {G : Type*} [Group G] (φ : BraidGroup n →* G)
    (h : ∀ i, φ (σ i ^ 2) = 1) {β : BraidGroup n} (hβ : toPerm n β = 1) : φ β = 1 := by
  have hmem : β ∈ PureBraidGroup n := PureBraidGroup.mem_iff.2 hβ
  rw [← PureBraidGroup.closure_A_of_lt] at hmem
  have hle : Subgroup.closure {x : BraidGroup n | ∃ s t : Fin n, s < t ∧
      x = PureBraidGroup.A s t} ≤ φ.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨s, t, hst, rfl⟩
    exact PureBraidGroup.A_induction (C := fun _ _ x => φ x = 1) h
      (fun _ _ _ _ x hx => by simp [hx]) hst
  exact hle hmem

/-- A function of braids which does not change when one crossing is changed depends only on the
permutation. -/
theorem eq_of_toPerm_eq_of_crossing_change {X : Type*} {f : BraidGroup n → X}
    (h : ∀ (x y : BraidGroup n) (j : Fin (n - 1)), f (x * σ j * y) = f (x * (σ j)⁻¹ * y))
    {β β' : BraidGroup n} (hβ : toPerm n β = toPerm n β') : f β = f β' := by
  let N : Subgroup (BraidGroup n) :=
    { carrier := {g | ∀ x y, f (x * g * y) = f (x * y)}
      one_mem' := fun x y => by rw [mul_one]
      mul_mem' := fun {a b} ha hb x y => by
        rw [show x * (a * b) * y = x * a * (b * y) by group, ha, ← mul_assoc, hb]
      inv_mem' := fun {a} ha x y => by
        rw [← ha (x * a⁻¹) y, show x * a⁻¹ * a * y = x * y by group] }
  have : N.Normal := ⟨fun a ha g x y => by
    rw [show x * (g * a * g⁻¹) * y = x * g * a * (g⁻¹ * y) by group, ha,
      show x * g * (g⁻¹ * y) = x * y by group]⟩
  have hker := eq_one_of_forall_σ_sq (QuotientGroup.mk' N) (fun j => ?_)
    (show toPerm n (β⁻¹ * β') = 1 by simp [hβ])
  · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hker
    simpa using (hker β 1).symm
  · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    intro x y
    rw [show x * σ j ^ 2 * y = x * σ j * (σ j * y) by simp only [pow_two, mul_assoc], h, mul_assoc x, inv_mul_cancel_left]

end BraidGroup

open BraidGroup

/-- A Markov invariant, non-zero on the unknot, with Conway's skein relation up to a sign which
depends only on the permutations around the crossing. -/
structure SignedSkein (R : Type*) [CommRing R] where
  /-- The invariant. -/
  value : (Σ n, BraidGroup n) → R
  /-- The coefficient of the relation. -/
  z : R
  /-- The sign of a crossing. -/
  sign : ∀ n, Equiv.Perm (Fin n) → Fin (n - 1) → Equiv.Perm (Fin n) → ℤˣ
  markov : ∀ x y, MarkovEquiv x y → value x = value y
  z_ne_zero : z ≠ 0
  value_unknot_ne_zero : value ⟨1, 1⟩ ≠ 0
  skein : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
    value ⟨n, α * σ i * γ⟩ - value ⟨n, α * (σ i)⁻¹ * γ⟩ =
      (((sign n (toPerm n α) i (toPerm n γ) : ℤˣ) : ℤ) : R) * z * value ⟨n, α * γ⟩

namespace SignedSkein

variable {R : Type*} [CommRing R] (S : SignedSkein R) {n : ℕ}

/-- Every permutation has a braid on which the invariant does not vanish. -/
theorem exists_value_ne_zero [IsDomain R] (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    ∃ β : BraidGroup n, toPerm n β = π ∧ S.value ⟨n, β⟩ ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hunknot : ∀ m, ∃ β : BraidGroup (m + 1), S.value ⟨m + 1, β⟩ ≠ 0 := by
    intro m
    induction m with
    | zero => exact ⟨1, S.value_unknot_ne_zero⟩
    | succ m ih =>
      obtain ⟨β, hβ⟩ := ih
      refine ⟨inclSucc (m + 1) β * σ (n := m + 2) (Fin.last m), ?_⟩
      rwa [← S.markov _ _ (.rel _ _ (MarkovMove.stab β))]
  by_contra h
  simp only [not_exists, not_and, ne_eq, not_not] at h
  -- a vanishing class stays one after a transposition
  have hstep : ∀ (π : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1 - 1)),
      (∀ β, toPerm _ β = π → S.value ⟨m + 1, β⟩ = 0) →
      ∀ β, toPerm _ β = π * adjSwap _ i → S.value ⟨m + 1, β⟩ = 0 := by
    intro π i hπ β hβ
    have e := S.skein (m + 1) β 1 i
    rw [hπ _ (by simp [hβ, mul_assoc, adjSwap_mul_adjSwap_self]),
      hπ _ (by simp [hβ, mul_assoc, adjSwap_mul_adjSwap_self]), mul_one, sub_zero] at e
    rw [map_one] at e
    rcases Int.units_eq_one_or (S.sign (m + 1) (toPerm _ β) i 1) with hu | hu <;>
      simpa [hu, S.z_ne_zero] using e.symm
  obtain ⟨β₀, hβ₀⟩ := hunknot m
  refine hβ₀ ?_
  obtain ⟨δ, hδ⟩ : ∃ δ : BraidGroup (m + 1), toPerm _ β₀ = π * toPerm _ δ :=
    ⟨(toPerm_surjective _ (π⁻¹ * toPerm _ β₀)).choose, by
      rw [(toPerm_surjective _ (π⁻¹ * toPerm _ β₀)).choose_spec, mul_inv_cancel_left]⟩
  clear hunknot
  revert β₀
  induction δ using BraidGroup.induction_left generalizing π with
  | one =>
    intro β₀ _ hβ₀
    exact h β₀ (by simpa using hβ₀)
  | mul i x ih =>
    intro β₀ hne hβ₀
    refine ih (π * adjSwap _ i) (hstep π i h) β₀ hne ?_
    rw [hβ₀, map_mul, toPerm_σ, mul_assoc]
  | inv_mul i x ih =>
    intro β₀ hne hβ₀
    refine ih (π * adjSwap _ i) (hstep π i h) β₀ hne ?_
    rw [hβ₀, map_mul, toPerm_σ_inv, mul_assoc]

variable [IsDomain R] [CharZero R]

omit [IsDomain R] in
private theorem units_eq {u v : ℤˣ} (h : (((u : ℤ)) : R) = ((v : ℤ) : R)) : u = v :=
  Units.ext (Int.cast_injective h)

/-- Two crossings with the same values on the three braids, the smoothing not zero, have the same
sign. -/
theorem sign_eq_of_value_eq {n m : ℕ} {α γ : BraidGroup n} {α' γ' : BraidGroup m}
    {i : Fin (n - 1)} {j : Fin (m - 1)}
    (hp : S.value ⟨n, α * σ i * γ⟩ = S.value ⟨m, α' * σ j * γ'⟩)
    (hm : S.value ⟨n, α * (σ i)⁻¹ * γ⟩ = S.value ⟨m, α' * (σ j)⁻¹ * γ'⟩)
    (h0 : S.value ⟨n, α * γ⟩ = S.value ⟨m, α' * γ'⟩) (hne : S.value ⟨n, α * γ⟩ ≠ 0) :
    S.sign n (toPerm n α) i (toPerm n γ) = S.sign m (toPerm m α') j (toPerm m γ') := by
  have e := S.skein n α γ i
  rw [hp, hm, S.skein m α' γ' j, h0] at e
  exact (units_eq (mul_right_cancel₀ S.z_ne_zero (mul_right_cancel₀ (h0 ▸ hne) e))).symm

private theorem pos_of_fin (i : Fin (n - 1)) : 0 < n := by
  have := i.isLt
  omega

/-- The sign is invariant under conjugation. -/
theorem sign_conj (g a c : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    S.sign n (g * a) i (c * g⁻¹) = S.sign n a i c := by
  obtain ⟨δ, rfl⟩ := toPerm_surjective n g
  obtain ⟨α, rfl⟩ := toPerm_surjective n a
  obtain ⟨β, hβ, hne⟩ := S.exists_value_ne_zero (pos_of_fin i) (toPerm n α * c)
  have hc : c = toPerm n (α⁻¹ * β) := by simp [hβ]
  rw [hc, ← map_inv, ← map_mul, ← map_mul]
  have hconj : ∀ x : BraidGroup n, S.value ⟨n, δ * x * δ⁻¹⟩ = S.value ⟨n, x⟩ := fun x =>
    (S.markov _ _ (.rel _ _ (MarkovMove.conj' δ x))).symm
  refine S.sign_eq_of_value_eq ?_ ?_ ?_ ?_
  · rw [← hconj (α * σ i * (α⁻¹ * β))]
    congr 2
    group
  · rw [← hconj (α * (σ i)⁻¹ * (α⁻¹ * β))]
    congr 2
    group
  · rw [← hconj (α * (α⁻¹ * β))]
    congr 2
    group
  · rw [show δ * α * (α⁻¹ * β * δ⁻¹) = δ * β * δ⁻¹ by group, hconj]
    exact hne

/-- **The square relation**: two orders at two crossings. -/
theorem sign_square (a b c : Equiv.Perm (Fin n)) (i j : Fin (n - 1)) :
    S.sign n a i (b * adjSwap n j * c) * S.sign n (a * b) j c =
      S.sign n (a * adjSwap n i * b) j c * S.sign n a i (b * c) := by
  obtain ⟨α, rfl⟩ := toPerm_surjective n a
  obtain ⟨β, rfl⟩ := toPerm_surjective n b
  obtain ⟨δ, hδ, hne⟩ := S.exists_value_ne_zero (pos_of_fin i) (toPerm n α * toPerm n β * c)
  obtain ⟨γ, rfl, rfl⟩ : ∃ γ, toPerm n γ = c ∧ δ = α * β * γ :=
    ⟨(α * β)⁻¹ * δ, by simp [hδ, mul_assoc], by group⟩
  have h1 := S.skein n α (β * σ j * γ) i
  have h1' := S.skein n α (β * (σ j)⁻¹ * γ) i
  have h2 := S.skein n (α * β) γ j
  have h3 := S.skein n (α * σ i * β) γ j
  have h3' := S.skein n (α * (σ i)⁻¹ * β) γ j
  have h4 := S.skein n α (β * γ) i
  simp only [map_mul, toPerm_σ, toPerm_σ_inv, mul_assoc] at h1 h1' h2 h3 h3' h4 hne ⊢
  refine units_eq (R := R) (mul_right_cancel₀ S.z_ne_zero (mul_right_cancel₀ S.z_ne_zero
    (mul_right_cancel₀ hne ?_)))
  push_cast
  linear_combination h3 - h3' - h1 + h1' -
    ((S.sign n (toPerm n α) i (toPerm n β * (adjSwap n j * toPerm n γ)) : ℤ) : R) * S.z * h2 +
    ((S.sign n (toPerm n α * (adjSwap n i * toPerm n β)) j (toPerm n γ) : ℤ) : R) * S.z * h4

/-- The sign of a transposition of neighbours before a permutation. -/
def edgeSign (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) : ℤˣ :=
  S.sign n 1 i π

/-- A sign is that of its conjugate which begins with the crossing. -/
theorem sign_eq_edgeSign (a c : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    S.sign n a i c = S.edgeSign i (c * a) := by
  simpa [edgeSign] using (S.sign_conj a⁻¹ a c i).symm

/-- The product of the signs at a transposition and back. -/
def loopSign (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) : ℤˣ :=
  S.edgeSign i π * S.edgeSign i (adjSwap n i * π)

/-- The product at a transposition and back does not change along a transposition. -/
theorem loopSign_adjSwap_mul (i j : Fin (n - 1)) (π : Equiv.Perm (Fin n)) :
    S.loopSign i (adjSwap n j * π) = S.loopSign i π := by
  have h1 := S.sign_square 1 1 π i j
  have h2 := S.sign_square 1 (adjSwap n i) π i j
  simp only [one_mul, adjSwap_mul_adjSwap_self] at h1 h2
  simp only [mul_one, mul_assoc] at h1 h2
  simp only [loopSign, edgeSign]
  set A := S.sign n 1 i (adjSwap n j * π)
  set B := S.sign n 1 i (adjSwap n i * (adjSwap n j * π))
  set C := S.sign n (adjSwap n i) j π
  set D := S.sign n 1 j π
  set E := S.sign n 1 i π
  set G := S.sign n 1 i (adjSwap n i * π)
  calc A * B = A * D * (B * C) * (C * D) := by
        rw [show A * D * (B * C) * (C * D) = A * B * (C * C) * (D * D) by ac_rfl,
          Int.units_mul_self, Int.units_mul_self, mul_one, mul_one]
    _ = C * E * (D * G) * (C * D) := by rw [h1, h2]
    _ = E * G * (C * C) * (D * D) := by ac_rfl
    _ = E * G := by rw [Int.units_mul_self, Int.units_mul_self, mul_one, mul_one]

/-- The product at a transposition and back is the same at all permutations. -/
theorem loopSign_eq_one_perm (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) :
    S.loopSign i π = S.loopSign i 1 := by
  obtain ⟨β, rfl⟩ := toPerm_surjective n π
  induction β using BraidGroup.induction_left with
  | one => rw [map_one]
  | mul j x ih => rw [map_mul, toPerm_σ, S.loopSign_adjSwap_mul, ih]
  | inv_mul j x ih => rw [map_mul, toPerm_σ_inv, S.loopSign_adjSwap_mul, ih]

/-- The product at a transposition and back is the same at all transpositions. -/
theorem loopSign_congr (i j : Fin (n - 1)) : S.loopSign i 1 = S.loopSign j 1 := by
  obtain ⟨δ, hδ⟩ := exists_conj_σ i j
  have hs : adjSwap n i = toPerm n δ * adjSwap n j * (toPerm n δ)⁻¹ := by
    rw [← toPerm_σ i, ← hδ, map_mul, map_mul, map_inv, toPerm_σ]
  have key : ∀ x, S.edgeSign i x = S.edgeSign j ((toPerm n δ)⁻¹ * x * toPerm n δ) := by
    intro x
    obtain ⟨β, rfl, hne⟩ := S.exists_value_ne_zero (pos_of_fin i) x
    have h := S.sign_eq_of_value_eq (α := 1) (γ := β) (α' := δ) (γ' := δ⁻¹ * β) (i := i)
      (j := j) (by rw [← hδ]; congr 2; group) (by rw [← hδ]; congr 2; group)
      (by congr 2; group) (by simpa using hne)
    rw [map_one] at h
    rw [edgeSign, h, S.sign_eq_edgeSign, map_mul, map_inv]
  rw [loopSign, loopSign, key, key, hs]
  simp [mul_assoc]

/-- A stabilised crossing has the same sign. -/
theorem sign_stabilise {m : ℕ} (i : Fin (m + 1 - 1)) (β : BraidGroup (m + 1)) :
    S.edgeSign (n := m + 2) ⟨i, by omega⟩
        (toPerm (m + 2) (inclSucc (m + 1) β * σ (n := m + 2) (Fin.last m))) =
      S.edgeSign i (toPerm (m + 1) β) := by
  obtain ⟨β', hβ', hne⟩ := S.exists_value_ne_zero (pos_of_fin i) (toPerm (m + 1) β)
  rw [map_mul, toPerm_inclSucc_congr hβ'.symm, ← map_mul, ← hβ', edgeSign, edgeSign,
    ← map_one (toPerm (m + 2)), ← map_one (toPerm (m + 1))]
  have hstab : ∀ x : BraidGroup (m + 1), S.value ⟨m + 1, x⟩ =
      S.value ⟨m + 2, inclSucc (m + 1) x * σ (n := m + 2) (Fin.last m)⟩ := fun x =>
    S.markov _ _ (.rel _ _ (MarkovMove.stab x))
  refine (S.sign_eq_of_value_eq ?_ ?_ ?_ (by simpa using hne)).symm
  · simp [hstab, mul_assoc]
  · simp [hstab, mul_assoc]
  · simp [hstab]

/-- The invariant is zero on the closure of the trivial braid on two strands. -/
theorem value_two_one : S.value ⟨2, 1⟩ = 0 := by
  have h := S.skein 2 1 1 (0 : Fin 1)
  simp only [one_mul, mul_one] at h
  have hp : S.value ⟨2, σ (0 : Fin 1)⟩ = S.value ⟨1, 1⟩ := by
    rw [S.markov _ _ (.rel _ _ (MarkovMove.stab (1 : BraidGroup 1))), map_one, one_mul]
    rfl
  have hm : S.value ⟨2, (σ (0 : Fin 1))⁻¹⟩ = S.value ⟨1, 1⟩ := by
    rw [S.markov _ _ (.rel _ _ (MarkovMove.stab_inv (1 : BraidGroup 1))), map_one, one_mul]
    rfl
  rw [hp, hm, sub_self] at h
  simpa [S.z_ne_zero] using h.symm

variable (hanchor : S.value ⟨2, σ (0 : Fin 1) ^ 3⟩ ≠ (1 - S.z ^ 2) * S.value ⟨1, 1⟩)

include hanchor

/-- On two strands the product at the transposition and back is one. -/
theorem loopSign_two : S.loopSign (n := 2) (0 : Fin 1) 1 = 1 := by
  refine (Int.units_eq_one_or _).resolve_right fun hw => hanchor ?_
  have key : ∀ s : BraidGroup 2, s = σ (0 : Fin 1) →
      S.value ⟨2, s ^ 3⟩ = (1 - S.z ^ 2) * S.value ⟨1, 1⟩ := by
    intro s hs
    have hsq : toPerm 2 (s * s) = 1 := by
      rw [hs, map_mul, toPerm_σ, adjSwap_mul_adjSwap_self]
    have h3 := S.skein 2 1 (s * s) (0 : Fin 1)
    have h2 := S.skein 2 1 s (0 : Fin 1)
    rw [← hs] at h3 h2
    simp only [one_mul, map_one, hsq, inv_mul_cancel_left] at h3
    simp only [one_mul, map_one, inv_mul_cancel, S.value_two_one, sub_zero] at h2
    rw [show toPerm 2 s = adjSwap 2 (0 : Fin 1) from hs ▸ toPerm_σ _] at h2
    have hp : S.value ⟨2, s⟩ = S.value ⟨1, 1⟩ := by
      rw [hs, S.markov _ _ (.rel _ _ (MarkovMove.stab (1 : BraidGroup 1))), map_one, one_mul]
      rfl
    rw [loopSign, edgeSign, edgeSign, mul_one] at hw
    have hw' := congrArg (fun u : ℤˣ => ((u : ℤ) : R)) hw
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
      Int.cast_one] at hw'
    rw [pow_three]
    linear_combination h3 + ((S.sign 2 1 (0 : Fin 1) 1 : ℤ) : R) * S.z * h2 +
      S.z ^ 2 * S.value ⟨2, s⟩ * hw' + (1 - S.z ^ 2) * hp
  exact key _ rfl

/-- **The product at a transposition and back is one.** -/
theorem loopSign_eq_one (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) : S.loopSign i π = 1 := by
  rw [S.loopSign_eq_one_perm]
  suffices h : ∀ m, S.loopSign (n := m + 2) (0 : Fin (m + 1)) 1 = 1 by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := i.isLt; omega⟩
    rw [S.loopSign_congr i (0 : Fin (m + 1))]
    exact h m
  intro m
  induction m with
  | zero => exact S.loopSign_two hanchor
  | succ m ih =>
    set s : Equiv.Perm (Fin (m + 3)) := toPerm (m + 3) (σ (n := m + 3) (Fin.last (m + 1)))
    rw [← S.loopSign_eq_one_perm _ s]
    rw [← ih, loopSign, loopSign, mul_one]
    have h1 := S.sign_stabilise (m := m + 1) (0 : Fin (m + 1)) 1
    have h2 := S.sign_stabilise (m := m + 1) (0 : Fin (m + 1)) (σ (0 : Fin (m + 1)))
    rw [map_one (inclSucc (m + 2)), one_mul, map_one (toPerm (m + 2))] at h1
    rw [inclSucc_σ, map_mul, toPerm_σ (n := m + 3) ⟨(0 : Fin (m + 1)).val, by omega⟩,
      toPerm_σ (n := m + 2)] at h2
    exact congrArg₂ (· * ·) h1 h2

/-- Crossing twice at one place brings the sign back. -/
theorem edgeSign_adjSwap_mul (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) :
    S.edgeSign i (adjSwap n i * π) = S.edgeSign i π := by
  have h := S.loopSign_eq_one hanchor i π
  rw [loopSign, mul_eq_one_iff_inv_eq, Int.units_inv_eq_self] at h
  exact h.symm

/-- A transposition of neighbours on permutations with a sign. -/
def edgePerm (i : Fin (n - 1)) : Equiv.Perm (Equiv.Perm (Fin n) × ℤˣ) :=
  Function.Involutive.toPerm (fun x => (adjSwap n i * x.1, x.2 * S.edgeSign i x.1)) fun x => by
    simp only [adjSwap_mul_cancel_left, S.edgeSign_adjSwap_mul hanchor, mul_assoc,
      Int.units_mul_self, mul_one]

theorem edgePerm_apply (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) (u : ℤˣ) :
    S.edgePerm hanchor i (π, u) = (adjSwap n i * π, u * S.edgeSign i π) :=
  rfl

theorem edgePerm_comm {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    S.edgePerm hanchor i * S.edgePerm hanchor j =
      S.edgePerm hanchor j * S.edgePerm hanchor i := by
  refine Equiv.ext fun ⟨π, u⟩ => ?_
  simp only [Equiv.Perm.mul_apply, edgePerm_apply, Prod.mk.injEq]
  refine ⟨by rw [← mul_assoc, adjSwap_comm n i j h, mul_assoc], ?_⟩
  have h1 := S.sign_square 1 1 π i j
  simp only [one_mul, mul_one] at h1
  have h2 : S.sign n (adjSwap n i) j π = S.edgeSign j (adjSwap n i * π) := by
    rw [S.sign_eq_edgeSign]
    refine (S.sign_eq_edgeSign _ _ _).symm.trans ?_
    obtain ⟨β, hβ, hne⟩ := S.exists_value_ne_zero (pos_of_fin i) (adjSwap n i * π)
    have := S.sign_eq_of_value_eq (α := σ i) (γ := (σ i)⁻¹ * β) (α' := 1) (γ' := β) (i := j)
      (j := j) (by rw [σ_comm h]; congr 2; group)
      (by rw [(Commute.inv_right (σ_comm h : Commute (σ i) (σ j))).eq]; congr 2; group)
      (by congr 2; group) (by rwa [mul_inv_cancel_left])
    simpa [edgeSign, hβ, adjSwap_mul_cancel_left] using this
  rw [h2] at h1
  simp only [edgeSign] at h1 ⊢
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [mul_comm (S.sign n 1 j π), h1, mul_comm]

omit hanchor in
/-- The two ways round a braid relation carry the same sign. -/
theorem sign_adjSwap_eq {i j : Fin (n - 1)} (h : i.val + 1 = j.val) (π : Equiv.Perm (Fin n)) :
    S.sign n (adjSwap n i) j (adjSwap n i * π) = S.sign n (adjSwap n j) i (adjSwap n j * π) := by
  obtain ⟨β, rfl, hne⟩ := S.exists_value_ne_zero (pos_of_fin i) π
  have hb := σ_braid h
  have e : σ i * σ j * (σ i)⁻¹ = (σ j)⁻¹ * σ i * σ j :=
    calc σ i * σ j * (σ i)⁻¹ = (σ j)⁻¹ * (σ j * σ i * σ j) * (σ i)⁻¹ := by group
      _ = (σ j)⁻¹ * (σ i * σ j * σ i) * (σ i)⁻¹ := by rw [hb]
      _ = _ := by group
  have e' : σ i * (σ j)⁻¹ * (σ i)⁻¹ = (σ j)⁻¹ * (σ i)⁻¹ * σ j := by
    simpa [mul_assoc] using congrArg (fun x : BraidGroup n => x⁻¹) e
  have := S.sign_eq_of_value_eq (α := σ i) (γ := (σ i)⁻¹ * β) (α' := (σ j)⁻¹) (γ' := σ j * β)
    (i := j) (j := i) (by rw [← mul_assoc, ← mul_assoc, e])
    (by rw [← mul_assoc, ← mul_assoc, e']) (by congr 2; group) (by rwa [mul_inv_cancel_left])
  simpa [toPerm_σ_inv] using this

theorem edgePerm_braid {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    S.edgePerm hanchor i * S.edgePerm hanchor j * S.edgePerm hanchor i =
      S.edgePerm hanchor j * S.edgePerm hanchor i * S.edgePerm hanchor j := by
  refine Equiv.ext fun ⟨π, u⟩ => ?_
  simp only [Equiv.Perm.mul_apply, edgePerm_apply, Prod.mk.injEq]
  refine ⟨by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, adjSwap_braid n i j h], ?_⟩
  have h1 := S.sign_square 1 1 (adjSwap n i * π) i j
  have h2 := S.sign_square 1 1 (adjSwap n j * π) j i
  simp only [one_mul, mul_one] at h1 h2
  rw [S.sign_adjSwap_eq h] at h1
  change S.edgeSign i (adjSwap n j * (adjSwap n i * π)) * S.edgeSign j (adjSwap n i * π) =
    _ * S.edgeSign i (adjSwap n i * π) at h1
  change S.edgeSign j (adjSwap n i * (adjSwap n j * π)) * S.edgeSign i (adjSwap n j * π) =
    _ * S.edgeSign j (adjSwap n j * π) at h2
  rw [S.edgeSign_adjSwap_mul hanchor] at h1 h2
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  congr 1
  calc S.edgeSign i π * (S.edgeSign j (adjSwap n i * π) *
        S.edgeSign i (adjSwap n j * (adjSwap n i * π)))
      = S.edgeSign i π * (S.sign n (adjSwap n j) i (adjSwap n j * π) * S.edgeSign i π) := by
        rw [← h1, mul_comm (S.edgeSign j _)]
    _ = S.sign n (adjSwap n j) i (adjSwap n j * π) := by
        rw [mul_left_comm, Int.units_mul_self, mul_one]
    _ = S.edgeSign j π * (S.sign n (adjSwap n j) i (adjSwap n j * π) * S.edgeSign j π) := by
        rw [mul_left_comm, Int.units_mul_self, mul_one]
    _ = _ := by rw [← h2, mul_comm (S.edgeSign i (adjSwap n j * π))]

/-- The braids act on permutations with a sign. -/
def action (n : ℕ) : BraidGroup n →* Equiv.Perm (Equiv.Perm (Fin n) × ℤˣ) :=
  lift (S.edgePerm hanchor) (fun _ _ h => S.edgePerm_comm hanchor h)
    fun _ _ h => S.edgePerm_braid hanchor h

/-- The sign of a braid: that to which the action carries one. -/
def potential (n : ℕ) (β : BraidGroup n) : ℤˣ :=
  (S.action hanchor n β (1, 1)).2

theorem action_apply_one (β : BraidGroup n) :
    S.action hanchor n β (1, 1) = (toPerm n β, S.potential hanchor n β) := by
  refine Prod.ext ?_ rfl
  induction β using BraidGroup.induction_left with
  | one => simp
  | mul i x ih =>
    rw [map_mul, Equiv.Perm.mul_apply, action, lift_σ, map_mul, toPerm_σ]
    exact congrArg (adjSwap n i * ·) ih
  | inv_mul i x ih =>
    rw [map_mul, Equiv.Perm.mul_apply, map_inv, action, lift_σ, map_mul, toPerm_σ_inv]
    exact congrArg (adjSwap n i * ·) ih

theorem potential_σ_mul (i : Fin (n - 1)) (β : BraidGroup n) :
    S.potential hanchor n (σ i * β) =
      S.potential hanchor n β * S.edgeSign i (toPerm n β) := by
  rw [potential, map_mul, Equiv.Perm.mul_apply, S.action_apply_one hanchor, action, lift_σ,
    edgePerm_apply]

theorem potential_eq_of_toPerm_eq {β β' : BraidGroup n} (h : toPerm n β = toPerm n β') :
    S.potential hanchor n β = S.potential hanchor n β' := by
  have hk : S.action hanchor n (β'⁻¹ * β) = 1 := by
    refine eq_one_of_forall_σ_sq _ (fun i => Equiv.ext fun x => ?_) (by simp [h])
    rw [map_pow, pow_two, Equiv.Perm.mul_apply, action, lift_σ]
    exact Function.Involutive.toPerm_involutive _ x
  rw [map_mul, map_inv, inv_mul_eq_one] at hk
  rw [potential, potential, hk]

theorem potential_σ_inv_mul (i : Fin (n - 1)) (β : BraidGroup n) :
    S.potential hanchor n ((σ i)⁻¹ * β) =
      S.potential hanchor n β * S.edgeSign i (toPerm n β) := by
  rw [← S.potential_σ_mul hanchor]
  exact S.potential_eq_of_toPerm_eq hanchor (by simp)

theorem potential_one : S.potential hanchor n 1 = 1 := by
  simp [potential]

theorem potential_conj_σ (j : Fin (n - 1)) (β : BraidGroup n) :
    S.potential hanchor n (σ j * β * (σ j)⁻¹) = S.potential hanchor n β := by
  have step : ∀ (i : Fin (n - 1)) (x : BraidGroup n),
      S.potential hanchor n (σ j * x * (σ j)⁻¹) = S.potential hanchor n x →
      S.potential hanchor n (σ j * (σ i * x) * (σ j)⁻¹) = S.potential hanchor n (σ i * x) := by
    intro i x ih
    rw [show σ j * (σ i * x) * (σ j)⁻¹ = σ j * (σ i * ((σ j)⁻¹ * (σ j * x * (σ j)⁻¹))) by group]
    simp only [S.potential_σ_mul hanchor, S.potential_σ_inv_mul hanchor]
    rw [ih]
    simp only [map_mul, map_inv, toPerm_σ, mul_assoc]
    set Y : Equiv.Perm (Fin n) := adjSwap n j * (toPerm n x * (adjSwap n j)⁻¹)
    congr 1
    have hY : (adjSwap n j)⁻¹ * Y = adjSwap n j * Y := by
      rw [adjSwap, Equiv.swap_inv]
    have h1 := S.sign_square 1 1 (adjSwap n j * Y) j i
    simp only [one_mul, mul_one] at h1
    change S.edgeSign j (adjSwap n i * (adjSwap n j * Y)) * S.edgeSign i (adjSwap n j * Y) =
      _ * S.edgeSign j (adjSwap n j * Y) at h1
    rw [S.edgeSign_adjSwap_mul hanchor, S.sign_eq_edgeSign] at h1
    rw [hY, mul_comm (S.edgeSign i (adjSwap n j * Y)), h1, mul_left_comm, Int.units_mul_self,
      mul_one]
    congr 1
    simp [Y, adjSwap, Equiv.swap_inv, mul_assoc]
  induction β using BraidGroup.induction_left with
  | one => simp
  | mul i x ih => exact step i x ih
  | inv_mul i x ih =>
    refine Eq.trans (S.potential_eq_of_toPerm_eq hanchor ?_)
      ((step i x ih).trans (S.potential_eq_of_toPerm_eq hanchor ?_)) <;>
    simp

/-- The potential is invariant under conjugation. -/
theorem potential_conj (δ β : BraidGroup n) :
    S.potential hanchor n (δ * β * δ⁻¹) = S.potential hanchor n β := by
  induction δ using BraidGroup.induction_left generalizing β with
  | one => simp
  | mul j x ih =>
    rw [show σ j * x * β * (σ j * x)⁻¹ = σ j * (x * β * x⁻¹) * (σ j)⁻¹ by group]
    refine Eq.trans ?_ (ih β)
    exact S.potential_conj_σ hanchor j _
  | inv_mul j x ih =>
    rw [show (σ j)⁻¹ * x * β * ((σ j)⁻¹ * x)⁻¹ = (σ j)⁻¹ * (x * β * x⁻¹) * σ j by group]
    refine Eq.trans ?_ (ih β)
    refine Eq.trans ?_ (S.potential_conj_σ hanchor j _)
    exact S.potential_eq_of_toPerm_eq hanchor (by simp)

/-- A sign is the product of the potentials of the smoothing and of the crossing. -/
theorem sign_eq_potential (α γ : BraidGroup n) (i : Fin (n - 1)) :
    S.sign n (toPerm n α) i (toPerm n γ) =
      S.potential hanchor n (α * γ) * S.potential hanchor n (α * σ i * γ) := by
  rw [← S.potential_conj hanchor α⁻¹ (α * γ), ← S.potential_conj hanchor α⁻¹ (α * σ i * γ),
    show α⁻¹ * (α * σ i * γ) * α⁻¹⁻¹ = σ i * (γ * α) by group,
    show α⁻¹ * (α * γ) * α⁻¹⁻¹ = γ * α by group, S.potential_σ_mul hanchor, ← mul_assoc,
    Int.units_mul_self, one_mul, S.sign_eq_edgeSign, map_mul]

/-- A braid with unknotted closure on each number of strands. -/
def unknotBraid : ∀ n, BraidGroup n
  | 0 => 1
  | 1 => 1
  | m + 2 => inclSucc (m + 1) (unknotBraid (m + 1)) * σ (n := m + 2) (Fin.last m)

theorem potential_stabilise_mul_potential {m : ℕ} (β : BraidGroup (m + 1)) :
    S.potential hanchor (m + 2) (inclSucc (m + 1) β * σ (n := m + 2) (Fin.last m)) *
        S.potential hanchor (m + 1) β =
      S.potential hanchor (m + 2) (σ (n := m + 2) (Fin.last m)) := by
  induction β using BraidGroup.induction_left with
  | one => simp [S.potential_one hanchor]
  | mul i x ih =>
    rw [map_mul, inclSucc_σ, mul_assoc, S.potential_σ_mul hanchor, S.potential_σ_mul hanchor,
      S.sign_stabilise, mul_mul_mul_comm, Int.units_mul_self, mul_one, ih]
  | inv_mul i x ih =>
    rw [map_mul, map_inv, inclSucc_σ, mul_assoc, S.potential_σ_inv_mul hanchor,
      S.potential_σ_inv_mul hanchor, S.sign_stabilise, mul_mul_mul_comm, Int.units_mul_self,
      mul_one, ih]

/-- **The signs are a coboundary**: a Markov invariant sign, one on the unknot, which is the same
on both sides of a crossing and makes the skein relation exact. -/
theorem exists_normalisation :
    ∃ η : (Σ n, BraidGroup n) → ℤˣ, (∀ x y, MarkovEquiv x y → η x = η y) ∧ η ⟨1, 1⟩ = 1 ∧
      ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
        η ⟨n, α * (σ i)⁻¹ * γ⟩ = η ⟨n, α * σ i * γ⟩ ∧
        S.sign n (toPerm n α) i (toPerm n γ) = η ⟨n, α * γ⟩ * η ⟨n, α * σ i * γ⟩ := by
  set η : (Σ n, BraidGroup n) → ℤˣ := fun x =>
    S.potential hanchor x.1 x.2 * S.potential hanchor x.1 (unknotBraid x.1) with hη
  refine ⟨η, ?_, ?_, fun n α γ i => ⟨?_, ?_⟩⟩
  · have hstab : ∀ {x y : Σ n, BraidGroup n}, IsStabilisation x y → η x = η y := by
      intro x y h
      obtain ⟨n, γ⟩ := x
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
        have : 0 < n := h.fst_pos
        omega⟩
      have key : η ⟨m + 1, γ⟩ =
          η ⟨m + 2, inclSucc (m + 1) γ * σ (n := m + 2) (Fin.last m)⟩ := by
        have h1 := S.potential_stabilise_mul_potential hanchor γ
        have h2 := S.potential_stabilise_mul_potential hanchor (unknotBraid (m + 1))
        rw [← h2, ← eq_mul_inv_iff_mul_eq, Int.units_inv_eq_self] at h1
        simp only [hη, show unknotBraid (m + 2) =
          inclSucc (m + 1) (unknotBraid (m + 1)) * σ (n := m + 2) (Fin.last m) from rfl, h1]
        rcases Int.units_eq_one_or (S.potential hanchor (m + 2)
          (inclSucc (m + 1) (unknotBraid (m + 1)) * σ (n := m + 2) (Fin.last m))) with e | e <;>
          simp [e, mul_comm]
      rcases (isStabilisation_succ_iff γ y).1 h with rfl | rfl
      · exact key
      · refine key.trans ?_
        simp only [hη]
        rw [S.potential_eq_of_toPerm_eq hanchor]
        simp [map_mul]
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with ⟨α, rfl⟩ | h | h
      · simp only [hη]
        rw [show α⁻¹ * x.2 * α = α⁻¹ * x.2 * α⁻¹⁻¹ by group, S.potential_conj hanchor]
      · exact hstab h
      · exact (hstab h).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · simp [hη, unknotBraid, S.potential_one hanchor]
  · simp only [hη]
    rw [S.potential_eq_of_toPerm_eq hanchor (β := α * (σ i)⁻¹ * γ) (β' := α * σ i * γ)]
    simp [map_mul]
  · simp only [hη]
    rw [S.sign_eq_potential hanchor, mul_mul_mul_comm, Int.units_mul_self, mul_one]

end SignedSkein

end Braid
