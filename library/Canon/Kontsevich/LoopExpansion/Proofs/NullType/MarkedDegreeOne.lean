/-
Null type: the term of degree one at a component with framing and linking numbers zero.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.DegreeOne
import Canon.LMO.Invariant
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.Wheels.Unknot

/-!
# No chord at a component with framing and linking numbers zero

If a component of a framed link has framing zero and linking number zero with every other
component, the term of degree one of the integral of the link has no chord with a foot on it,
whatever the other framings and linking numbers are.

## Main results

* `SkeinStructure.NullType.finalFramedIntegral_marked`: the final integral.
* `SkeinStructure.NullType.chordCount_modifiedIntegral_one_eq_zero`: the modified integral.
-/

open scoped Manifold
open Jacobi ChordDiagram Kontsevich StrandChord

noncomputable section

namespace SkeinStructure.NullType

open LoopExpansion

variable {n : ℕ}

/-- A connected sum with a series that begins with one keeps a coefficient of degree one when the
series has no term of degree one or the functional vanishes on feet on its circle only. -/
theorem feetValue_connectedSum_one_of_zero_or {R : Type*} [CommRing R] {g : (Fin n → ℕ) → R}
    {a : Space.Completed R 1} {x : Space.Completed R n} (ha : (a 0 : Space R 1) = 1)
    (hx : (x 0 : Space R n) = Space.ofWords R fun _ => []) (i : Fin n)
    (h : (a 1 : Space R 1) = 0 ∨ ∀ ν : Fin n → ℕ, (∀ c, c ≠ i → ν c = 0) → g ν = 0) :
    feetValue R g (Space.Completed.connectedSum i a x 1 : Space R n) =
      feetValue R g (x 1 : Space R n) := by
  have hempty : IsCode (fun _ : Fin n => ([] : List ℕ)) := fun _ _ ha => absurd ha List.not_mem_nil
  rw [Space.Completed.connectedSum_apply, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_add, ha, Space.one_eq_of,
    Space.connectedSum_of_empty, hx, zero_add]
  refine add_eq_left.2 ?_
  rcases h with h | h
  · rw [h, map_zero, LinearMap.zero_apply, map_zero]
  · refine LinearMap.congr_fun (f := (feetValue R g).comp
      ((Space.connectedSum i).flip (Space.ofWords R fun _ => []))) (g := 0)
      (Space.hom_ext fun D => ?_) _
    obtain ⟨u, hu, rfl⟩ := D.exists_mk
    rw [LinearMap.comp_apply, LinearMap.flip_apply, Space.ofWords_of_isCode R hempty,
      Space.connectedSum_of_mk, feetValue_ofWords R g (hu.sumWords i hempty),
      LinearMap.zero_apply]
    refine h _ fun c hc => ?_
    rw [sumWords, spliceWords, prependAt_of_ne _ hc, List.map_nil, List.length_nil]

/-- The same along the circles of a list. -/
theorem feetValue_foldr_connectedSum_one_of_zero_or {R : Type*} [CommRing R]
    {g : (Fin n → ℕ) → R} {a : Fin n → Space.Completed R 1} {x : Space.Completed R n}
    (ha : ∀ i, (a i 0 : Space R 1) = 1) (hx : (x 0 : Space R n) = Space.ofWords R fun _ => [])
    (h : ∀ i, (a i 1 : Space R 1) = 0 ∨ ∀ ν : Fin n → ℕ, (∀ c, c ≠ i → ν c = 0) → g ν = 0)
    (l : List (Fin n)) :
    ((l.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x) 0 : Space R n) =
        Space.ofWords R (fun _ => []) ∧
      feetValue R g ((l.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x) 1 :
        Space R n) = feetValue R g (x 1 : Space R n) := by
  induction l with
  | nil => exact ⟨hx, rfl⟩
  | cons i l ih =>
    refine ⟨Space.Completed.connectedSum_apply_zero_of_one (ha i) ih.1 i, ?_⟩
    rw [List.foldr_cons, feetValue_connectedSum_one_of_zero_or (ha i) ih.1 i (h i), ih.2]

variable {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.toLink.IsMorse)
  {a : Fin n}

include hL in
/-- The final integral begins with the diagram without chords, and at a component of framing zero
without linking it has no chord in degree one. -/
theorem finalFramedIntegral_marked (hf : L.framing a = 0)
    (hl : ∀ b, b ≠ a → L.toLink.linkingNumber a b = 0) (b : Fin n) :
    (finalFramedIntegral L.toLink L.framing 0 : Space ℂ n) = Space.ofWords ℂ (fun _ => []) ∧
      feetValue ℂ (Pi.single (TangleSpace.chordFeet a b) (1 : ℂ))
        (finalFramedIntegral L.toLink L.framing 1 : Space ℂ n) = 0 := by
  have hexp0 : ∀ i, ((framedIntegral.expTheta ((L.framing i : ℂ) / 2)) 0 : Space ℂ 1) = 1 :=
    fun i => by
      change ((((L.framing i : ℂ) / 2) ^ 0 / ((0 : ℕ).factorial : ℂ))) • _ ^ 0 = (1 : _)
      rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  rw [finalFramedIntegral_eq_foldr_toFramed, ← finalIntegral_of_isMorse hL]
  by_cases hab : a = b
  · subst hab
    have hz : (framedIntegral.toFramed (finalIntegral L.toLink) 0 : Space ℂ n) =
        Space.ofWords ℂ (fun _ => []) := by
      by_cases hn : ∃ c : Fin n, c ≠ a
      · obtain ⟨c, hc⟩ := hn
        exact (Aarhus.feetValue_toFramed_finalIntegral_one L hc).1
      · obtain rfl : n = 1 := by
          push Not at hn
          have := Fintype.card_le_one_iff.2 fun x y : Fin n => (hn x).trans (hn y).symm
          rw [Fintype.card_fin] at this
          have := a.pos
          omega
        rw [finalIntegral_of_isMorse hL]
        have h := finalFramedIntegral_apply_zero L.toLink (fun _ => (0 : ℤ))
        rw [finalFramedIntegral_eq_foldr_toFramed] at h
        refine Eq.trans ?_ (h.trans ?_)
        · simp [List.finRange_succ, framedIntegral.expTheta_zero,
            Space.Completed.connectedSum_one]
        · rw [Space.one_eq_of, ← Space.ofWords_of_isCode]
    have hv : feetValue ℂ (Pi.single (TangleSpace.chordFeet a a) (1 : ℂ))
        (framedIntegral.toFramed (finalIntegral L.toLink) 1 : Space ℂ n) = 0 := by
      obtain ⟨y, hy⟩ := Space.toReduced_surjective (R := ℂ) (k := n)
        (finalIntegral L.toLink 1 : ReducedSpace ℂ n)
      show feetValue ℂ _ (unframedSection ℂ n (finalIntegral L.toLink 1 : ReducedSpace ℂ n)) = 0
      rw [← hy, unframedSection_toReduced]
      exact feetValue_deframe_chordFeet_self a y
    refine (fun h' => ⟨h'.1, h'.2.trans hv⟩)
      (feetValue_foldr_connectedSum_one_of_zero_or hexp0 hz (fun i => ?_) (List.finRange n))
    by_cases hi : i = a
    · subst hi
      rw [hf]
      simp [framedIntegral.expTheta_zero, Space.Completed.one_apply]
    · refine Or.inr fun ν hν => Pi.single_eq_of_ne (fun e => ?_) _
      have := congrFun e a
      simp [hν a (Ne.symm hi), TangleSpace.chordFeet] at this
  · obtain ⟨hz, hv⟩ := Aarhus.feetValue_toFramed_finalIntegral_one L hab
    rw [hl b (Ne.symm hab), Int.cast_zero] at hv
    rw [show (Pi.single (TangleSpace.chordFeet a b) (1 : ℂ) : (Fin n → ℕ) → ℂ) =
      Aarhus.crossValue a b from funext fun ν => Pi.single_apply _ _ ν]
    exact (fun h' => ⟨h'.1, h'.2.trans hv⟩)
      (feetValue_foldr_connectedSum_one_of_zero_or hexp0 hz
        (fun i => Or.inr fun ν hν => Aarhus.crossValue_eq_zero_of_only hab i ν hν)
        (List.finRange n))

include hL in
/-- **No chord in degree one at a component with framing and linking numbers zero**, in the
modified integral. -/
theorem chordCount_modifiedIntegral_one_eq_zero (hf : L.framing a = 0)
    (hl : ∀ b, b ≠ a → L.toLink.linkingNumber a b = 0) (b : Fin n) :
    TangleSpace.chordCount ℂ (fun _ : Fin n => SiteKind.circle) a b
      (circleClass ℂ n (LMO.modifiedIntegral L 1 : Space ℂ n)) = 0 := by
  rw [chordCount_circleClass, FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL]
  exact ((feetValue_foldr_connectedSum_one_of_zero_or
    (fun _ => inverse_framedIntegral_hump_apply_zero) (finalFramedIntegral_marked hL hf hl b).1
    (fun _ => Or.inl inverse_framedIntegral_hump_apply_one) (List.finRange n)).2).trans
      (finalFramedIntegral_marked hL hf hl b).2

end SkeinStructure.NullType

end
