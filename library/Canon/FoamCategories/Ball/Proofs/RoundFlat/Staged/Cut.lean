/-
Cobordisms cut into dyadic cells.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.StretchMaps
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# Stacks of cells

A cobordism that is still at the points of a dyadic grid, in links with regular projections, and
whose parts during the cells are staged is isotopic to a staged one with the same slices.

## Main results

* `FloerLinks.EventValues.exists_isStaged_of_cells`.
-/

noncomputable section

open FoamCat Set GlFoam Canon Canon.LinkCobordism
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {V : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- **A stack of dyadic cells.** -/
theorem exists_isStaged_of_cells (k : ℕ) {n m : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (S : Knot.LinkCobordism K L)
    (hseam : ∀ j : ℕ, 0 < j → j < 2 ^ k →
      ∃ (l : ℕ) (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
        S.toSlab.IsStillAt ((j : ℝ) / 2 ^ k) M.toPeriodOne ∧
          ∃ P : Diagram.PlaneDiagram l, P.IsProjectionOf M)
    (hcell : ∀ j : ℕ, j < 2 ^ k → ∀ (p q : ℕ) (A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p)
      (B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q) (Q : Knot.LinkCobordism A B),
        Q.toSlab.IsPart S.toSlab ((j : ℝ) / 2 ^ k) ((j + 1) / 2 ^ k) → IsStaged V z₀ Q) :
    ∃ S' : Knot.LinkCobordism K L, S.IsotopicB S' ∧ IsStaged V z₀ S' ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x, τ) ∈ S'.carrier ↔ (x, τ) ∈ S.carrier := by
  induction k generalizing n m K L with
  | zero =>
    refine ⟨S, (show Knot.LinkCobordism.SameFrames S S from fun _ _ _ => Iff.rfl).isotopicB,
      hcell 0 one_pos _ _ _ _ S ?_,
      fun _ _ _ => Iff.rfl⟩
    simpa using isPart_self S.toSlab
  | succ k ih =>
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    have hk' : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
    have hkN : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right one_lt_two k.lt_succ_self
    obtain ⟨l, M, hM, hMP⟩ := hseam (2 ^ k) (Nat.two_pow_pos k) hkN
    rw [show ((2 ^ k : ℕ) : ℝ) / 2 ^ (k + 1) = 1 / 2 by push_cast; rw [hk']; field_simp] at hM
    obtain ⟨S₁, S₂, h₁, h₂, hcut⟩ :=
      S.exists_cut (L := M) (c := 1 / 2) ⟨by norm_num, by norm_num⟩ hM
    -- the seams and cells of the halves
    have key : ∀ {p q : ℕ} {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
        {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q} (P : Knot.LinkCobordism A B)
        (o : ℕ), o ≤ 1 → P.toSlab.IsPart S.toSlab ((o : ℝ) / 2) (((o : ℝ) + 1) / 2) →
        ∃ P' : Knot.LinkCobordism A B, P.IsotopicB P' ∧ IsStaged V z₀ P' ∧
          ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x, τ) ∈ P'.carrier ↔
            (x, (o : ℝ) / 2 + τ / 2) ∈ S.carrier := by
      intro p q A B P o ho hP
      have hlt : (o : ℝ) / 2 < ((o : ℝ) + 1) / 2 := by linarith
      have ho' : (o : ℝ) ≤ 1 := by exact_mod_cast ho
      have hsub : Icc ((o : ℝ) / 2) (((o : ℝ) + 1) / 2) ⊆ Icc 0 1 :=
        Icc_subset_Icc (by positivity) (by linarith)
      have hoj : ∀ j < 2 ^ k, o * 2 ^ k + j < 2 ^ (k + 1) := fun j hj => by
        rw [pow_succ]
        nlinarith [Nat.two_pow_pos k]
      have htime : ∀ j : ℕ, (o : ℝ) / 2 + (j : ℝ) / 2 ^ k * (((o : ℝ) + 1) / 2 - (o : ℝ) / 2) =
          ((o * 2 ^ k + j : ℕ) : ℝ) / 2 ^ (k + 1) := fun j => by
        push_cast
        rw [hk']
        field_simp
        ring
      obtain ⟨P', hiso, hst, hcar⟩ := ih P
        (fun j hj0 hj => by
          obtain ⟨l', M', hM', hMP'⟩ := hseam (o * 2 ^ k + j) (by omega) (hoj j hj)
          rw [← htime j] at hM'
          exact ⟨l', M', isStillAt_of_isPart hP hlt hsub hM', hMP'⟩)
        (fun j hj _ _ C D Q hQ => by
          have hj1 : ((j : ℝ) + 1) / 2 ^ k ≤ 1 := (div_le_one hk).2 (by exact_mod_cast hj)
          refine hcell (o * 2 ^ k + j) (hoj j hj) _ _ _ _ Q ?_
          convert hQ.trans hP (div_le_div_of_nonneg_right (by linarith) hk.le) (by positivity) hj1
            using 1
          · exact (htime j).symm
          · rw [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, htime (j + 1)]
            push_cast
            ring)
      refine ⟨P', hiso, hst, fun τ hτ x => (hcar τ hτ x).trans ?_⟩
      have h := hP.mem_iff hlt.ne hτ (x := x)
      rw [show (o : ℝ) / 2 + τ * (((o : ℝ) + 1) / 2 - (o : ℝ) / 2) = (o : ℝ) / 2 + τ / 2 by
        ring] at h
      exact ⟨fun hx => (h.1 ⟨hx, hτ⟩).1,
        fun hx => (h.2 ⟨hx, by linarith [hτ.1, (o.cast_nonneg : (0 : ℝ) ≤ o)],
          by linarith [hτ.2]⟩).1⟩
    obtain ⟨T₁, hT₁, hs₁, hc₁⟩ := key S₁ 0 zero_le_one (by simpa using h₁)
    obtain ⟨T₂, hT₂, hs₂, hc₂⟩ := key S₂ 1 le_rfl (by norm_num; exact h₂)
    refine ⟨T₁.stack T₂, hcut.comp ((hT₁.stack_left S₂).comp
      (Knot.LinkCobordism.IsotopicB.stack_right T₁ hT₂)), .stack hMP hs₁ hs₂, fun τ hτ x => ?_⟩
    have e₁ : τ ≤ 1 / 2 → ((x, 2 * τ) ∈ T₁.carrier ↔ (x, τ) ∈ S.carrier) := fun h => by
      convert hc₁ (2 * τ) ⟨by linarith [hτ.1], by linarith⟩ x using 3
      push_cast
      ring
    have e₂ : 1 / 2 ≤ τ → ((x, 2 * τ - 1) ∈ T₂.carrier ↔ (x, τ) ∈ S.carrier) := fun h => by
      convert hc₂ (2 * τ - 1) ⟨by linarith, by linarith [hτ.2]⟩ x using 3
      push_cast
      ring
    refine ⟨?_, fun hx => ?_⟩
    · rintro (⟨h, hx⟩ | ⟨h, hx⟩)
      exacts [(e₁ h).1 hx, (e₂ h).1 hx]
    · rcases le_total τ (1 / 2) with h | h
      exacts [.inl ⟨h, (e₁ h).2 hx⟩, .inr ⟨h, (e₂ h).2 hx⟩]

end FloerLinks.EventValues

end
