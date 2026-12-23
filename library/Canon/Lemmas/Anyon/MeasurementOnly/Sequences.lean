import Canon.Anyon.MeasurementOnly.Teleportation

/-!
# Sequences of measurements and their records

## Main results

* `Anyon.AdaptiveProtocol.applyHistory_eq_prod`: a record acts by the product of the operators of
  its outcomes.
* `Anyon.AdaptiveProtocol.exists_eq_ofList_iff`: the protocols that are finite sequences of
  measurements.
* `Anyon.forcedMeasurement_complete_iff`: the complete records of a forced measurement.
-/

universe v u u₁ u₂ u₃

open CategoryTheory MonoidalCategory TensorCat

namespace Anyon

namespace AdaptiveProtocol

variable {V : Type u₁} [AddCommGroup V] [Module ℂ V] {M : Type u₂} {O : Type u₃}

/-- **A record acts by the product of the operators of its outcomes**, the first acting first. Here
the protocol measures `m₁, …, mₙ` on the way and `oᵢ` are the recorded outcomes. -/
theorem applyHistory_eq_prod (P : M → O → V →ₗ[ℂ] V) (p : AdaptiveProtocol M O) {n : ℕ}
    (m : Fin n → M) (o : Fin n → O)
    (hm : ∀ i : Fin n, p.next ((List.ofFn o).take i) = some (m i)) (ψ : V) :
    p.applyHistory (fun m o => P m o) (List.ofFn o) ψ =
      (List.ofFn fun i => P (m i) (o i)).reverse.prod ψ := by
  induction n generalizing p ψ with
  | zero => simp [applyHistory]
  | succ n ih =>
    have h0 : p.next [] = some (m 0) := by simpa using hm 0
    rw [List.ofFn_succ, applyHistory, h0, Option.elim_some, List.ofFn_succ, List.reverse_cons,
      List.prod_append, List.prod_singleton, Module.End.mul_apply]
    exact ih (p.afterFirst (o 0)) (fun i => m i.succ) (fun i => o i.succ)
      (fun i => by simpa [afterFirst, List.ofFn_succ] using hm i.succ) _

/-- **The finite sequences of measurements are the protocols that do not listen to the outcomes.**
A protocol makes the measurements of a fixed list exactly when its next measurement depends on the
number of outcomes alone, it halts at some time, and nothing follows a halt. -/
theorem exists_eq_ofList_iff [Nonempty O] (p : AdaptiveProtocol M O) :
    (∃ s : List M, p = ofList s) ↔
      (∀ h h' : List O, h.length = h'.length → p.next h = p.next h') ∧
        (∃ h, p.next h = none) ∧ ∀ h o, p.next h = none → p.next (h ++ [o]) = none := by
  classical
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨fun h h' e => by simp [ofList, e],
      ⟨List.replicate s.length (Classical.arbitrary O), by simp [ofList]⟩, fun h o hn => ?_⟩
    simp only [ofList, List.getElem?_eq_none_iff, List.length_append, List.length_singleton] at hn ⊢
    omega
  · rintro ⟨hlen, ⟨h₀, hh₀⟩, hstop⟩
    let r (k : ℕ) : List O := List.replicate k (Classical.arbitrary O)
    have hr (h : List O) : p.next h = p.next (r h.length) := hlen _ _ (by simp [r])
    have hex : ∃ k, p.next (r k) = none := ⟨h₀.length, (hr h₀).symm.trans hh₀⟩
    have hmono (k : ℕ) : p.next (r (Nat.find hex + k)) = none := by
      induction k with
      | zero => exact Nat.find_spec hex
      | succ k ih =>
        rw [← Nat.add_assoc, show r (Nat.find hex + k + 1) = r (Nat.find hex + k) ++ [_] from
          List.replicate_succ']
        exact hstop _ _ ih
    have hsome (i : Fin (Nat.find hex)) : (p.next (r i)).isSome :=
      Option.isSome_iff_ne_none.2 (Nat.find_min hex i.2)
    refine ⟨List.ofFn fun i : Fin (Nat.find hex) => (p.next (r i)).get (hsome i), ?_⟩
    obtain ⟨next⟩ := p
    refine congrArg AdaptiveProtocol.mk (funext fun h => (hr h).trans ?_)
    by_cases hlt : h.length < Nat.find hex
    · rw [List.getElem?_eq_getElem (by simpa using hlt)]
      simp
    · rw [List.getElem?_eq_none (by simpa using hlt)]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
      rw [hk]
      exact hmono k

end AdaptiveProtocol

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

/-- **The complete records of a forced measurement** are the strings `f₁, e₂, f₂, …, eₙ, fₙ` in
which `fₙ` is the first vacuum outcome among the `f`: the odd places are measurements of the
wanted pair, the even ones of the other pair. -/
theorem forcedMeasurement_complete_iff (h : List (SimpleClass C)) :
    ((forcedMeasurement C).next h = none ∧
        ∀ k < h.length, (forcedMeasurement C).next (h.take k) = some (decide (k % 2 = 0))) ↔
      ∃ n, h.length = 2 * n + 1 ∧ ∀ j ≤ n, h[2 * j]? = some (SimpleClass.unit ℂ C) ↔ j = n := by
  classical
  have htake (k : ℕ) (hk : 2 * k < h.length) :
      (forcedMeasurement C).next (h.take (2 * k + 1)) =
        if h[2 * k]? = some (SimpleClass.unit ℂ C) then none else some false := by
    have hl : (h.take (2 * k + 1)).length = 2 * k + 1 := by simp; omega
    have hlast : (h.take (2 * k + 1)).getLast? = h[2 * k]? := by
      rw [List.getLast?_take, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel,
        List.getElem?_eq_getElem hk]
      rfl
    simp [forcedMeasurement, hl, hlast]
  constructor
  · rintro ⟨hn, hk⟩
    obtain ⟨n, hl⟩ : ∃ n, h.length = 2 * n + 1 := by
      by_contra hc
      have he : h.length % 2 = 0 := by
        by_contra hodd
        exact hc ⟨h.length / 2, by omega⟩
      simp [forcedMeasurement, he] at hn
    refine ⟨n, hl, fun j hj => ⟨fun hu => ?_, ?_⟩⟩
    · by_contra hne
      have h1 := hk (2 * j + 1) (by omega)
      rw [htake j (by omega), if_pos hu] at h1
      simp at h1
    · rintro rfl
      have h1 := htake j (by omega)
      rw [List.take_of_length_le (by omega), hn] at h1
      by_contra hu
      rw [if_neg hu] at h1
      simp at h1
  · rintro ⟨n, hl, hn⟩
    refine ⟨?_, fun k hk => ?_⟩
    · have h1 := htake n (by omega)
      rwa [List.take_of_length_le (by omega), if_pos ((hn n le_rfl).2 rfl)] at h1
    · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · have : (h.take (2 * j)).length = 2 * j := by simp; omega
        simp [forcedMeasurement, this]
      · rw [htake j (by omega), if_neg fun hu => by have := (hn j (by omega)).1 hu; omega]
        simp

end Anyon
