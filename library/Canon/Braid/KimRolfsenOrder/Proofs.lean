import Canon.Braid.KimRolfsenOrder.Statements
import Canon.Lemmas.Braid.Combing.PositiveOrder

/-!
# Proofs of the bi-orderability of the pure braid groups

Route: combing gives every pure braid exactly one form `β_0 β_1 ⋯ β_(n-1)` with `β_j` in the
free subgroup of the strand `j`; the Magnus ordering of each free group is bi-invariant and is
preserved by Artin's action of the pure braids on fewer strands, which sends each letter to a
conjugate of itself, so the lexicographic order of the forms is bi-invariant.
-/

namespace Braid

namespace PureBraidGroup

open FreeGroup in
/-- The Magnus ordering is the comparison of the Magnus expansions at their first differing
word. -/
theorem magnusLT_iff_seriesLT {X : Type*} [LinearOrder X] (u v : FreeGroup X) :
    MagnusLT u v ↔ SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val := by
  have h : ∀ w w' : List X, List.Shortlex (· < ·) w w' ↔ WordPrecedes w w' :=
    fun w w' => List.shortlex_def
  simp only [MagnusLT, SeriesLT, h]

/-- The ordering of Kim and Rolfsen is the lexicographic comparison of the forms with the factor
of the first strand first. -/
theorem kimRolfsenLT_iff {n : ℕ} (β β' : ↥(PureBraidGroup n)) :
    KimRolfsenLT β β' ↔ CombedLT magnusOrd β β' := by
  constructor
  · rintro ⟨b, b', hb, hb', m, hlt, hm⟩
    have e : incForm n β = b := by rw [← hb]; exact incForm_incProd b
    have e' : incForm n β' = b' := by rw [← hb']; exact incForm_incProd b'
    refine ⟨m, ?_⟩
    rw [e, e']
    exact ⟨hlt, (magnusLT_iff_seriesLT _ _).mp hm⟩
  · rintro ⟨m, hlt, hm⟩
    exact ⟨incForm n β, incForm n β', incProd_incForm β, incProd_incForm β', m, hlt,
      (magnusLT_iff_seriesLT _ _).mpr hm⟩

/-- The ordering of Kim and Rolfsen is a strict total order invariant under multiplication on
both sides. -/
theorem kimRolfsenLT_biInvariant (n : ℕ) :
    IsStrictTotalOrder ↥(PureBraidGroup n) KimRolfsenLT ∧
      ∀ β β' γ δ : ↥(PureBraidGroup n),
        KimRolfsenLT β β' → KimRolfsenLT (γ * β * δ) (γ * β' * δ) := by
  have h : (KimRolfsenLT : ↥(PureBraidGroup n) → _ → Prop) = CombedLT magnusOrd :=
    funext₂ fun β β' => propext (kimRolfsenLT_iff β β')
  rw [h]
  exact ⟨(combedLT_magnusOrd n).1, fun β β' γ δ => (combedLT_magnusOrd n).2 γ δ β β'⟩

/-- Every pure braid group is bi-orderable.

Route: by Artin combing (`Braid.combing`) the pure braid group is an iterated semidirect product of
free groups. Free groups are bi-orderable by their Magnus expansions
(`Braid.isStrictTotalOrder_magnusOrd`, `FreeGroup.magnus_seriesLT_mul_left`,
`FreeGroup.magnus_seriesLT_mul_right`). Artin's action sends each letter to a conjugate of itself
(`Braid.pureArtin_conj`) and preserves this order (`FreeGroup.magnus_seriesLT_map`), so the
lexicographic order of Kim and Rolfsen is bi-invariant (`Braid.combedLT_magnusOrd`). -/
theorem pureBraidGroup_biOrderable_proved (n : ℕ) : Group.BiOrderable ↥(PureBraidGroup n) := by
  obtain ⟨lt, h, hl, hr⟩ := exists_biInvariant_pureBraidGroup n
  exact ⟨lt, h, hl, hr⟩

/-- The bi-ordering of the pure braid group by combing and the Magnus ordering.

Route: Artin combing (`Braid.existsUnique_incProd`) into the free subgroups of the strands
(`Braid.PureBraidGroup.range_strandHom`). Free groups are bi-orderable by their Magnus expansions
(`Braid.isStrictTotalOrder_magnusOrd`, `FreeGroup.magnus_seriesLT_mul_left`,
`FreeGroup.magnus_seriesLT_mul_right`). Automorphisms that send each letter to a conjugate of itself
preserve this order (`FreeGroup.magnus_seriesLT_map`), so the order of Kim and Rolfsen on the combed
forms is bi-invariant (`Braid.combedLT_magnusOrd`). -/
theorem combing_magnus_biOrdering_proved (n : ℕ) (_hn : 2 ≤ n) :
    (∀ j : Fin n, ∃ e : FreeGroup (Fin j) ≃* ↥(Subgroup.closure
          {x : ↥(PureBraidGroup n) | ∃ i : Fin n, i < j ∧ (x : BraidGroup n) = A i j}),
        ∀ i : Fin j, ((e (FreeGroup.of i) : ↥(PureBraidGroup n)) : BraidGroup n) =
          A (Fin.castLE j.isLt.le i) j) ∧
      (∀ β : ↥(PureBraidGroup n), ∃! c : Fin n → ↥(PureBraidGroup n),
        (∀ j, c j ∈ Subgroup.closure
          {x : ↥(PureBraidGroup n) | ∃ i : Fin n, i < j ∧ (x : BraidGroup n) = A i j}) ∧
        ((List.finRange n).map c).prod = β) ∧
      Function.Bijective (combedProduct n) ∧
      IsStrictTotalOrder ↥(PureBraidGroup n) KimRolfsenLT ∧
      ∀ β β' γ δ : ↥(PureBraidGroup n),
        KimRolfsenLT β β' → KimRolfsenLT (γ * β * δ) (γ * β' * δ) := by
  refine ⟨fun j => ⟨(MonoidHom.ofInjective (strandHom_injective j)).trans
    (MulEquiv.subgroupCongr (range_strandHom j)), fun i => ?_⟩,
    existsUnique_incProd, incProd_bijective n, kimRolfsenLT_biInvariant n⟩
  show ((strandHom n j (FreeGroup.of i) : ↥(PureBraidGroup n)) : BraidGroup n) = _
  rw [strandHom, FreeGroup.lift_apply_of]

/-- The positive pure braids are well ordered by the ordering of Kim and Rolfsen.

Route: the order comes from Artin combing (`Braid.incProd_bijective`) and the Magnus expansion of
free groups, which is injective (`FreeGroup.magnus_injective`). It is bi-invariant
(`Braid.combedLT_magnusOrd`), since pure braids act on the free groups by automorphisms that
preserve the Magnus order (`FreeGroup.magnus_seriesLT_map`). The least element is found by
induction on the number of strands (`Braid.exists_least_combedLT_of_positive`). The exponents of the
letters in the factor of the last strand are natural numbers for a positive braid and decide the
Magnus comparison in degree one; once they are least, only finitely many positive braids remain. -/
theorem positive_pure_wellOrdered_proved (n : ℕ) (_hn : 2 ≤ n) :
    (∀ k : ℕ, Function.Injective (FreeGroup.magnus ℤ (Fin k))) ∧
      Function.Bijective (combedProduct n) ∧
      IsStrictTotalOrder ↥(PureBraidGroup n) KimRolfsenLT ∧
      (∀ β β' γ δ : ↥(PureBraidGroup n),
        KimRolfsenLT β β' → KimRolfsenLT (γ * β * δ) (γ * β' * δ)) ∧
      ∀ S : Set ↥(PureBraidGroup n), S.Nonempty →
        (∀ β ∈ S, (β : BraidGroup n) ∈ positiveSubmonoid n) →
          ∃ b ∈ S, ∀ c ∈ S, c ≠ b → KimRolfsenLT b c := by
  refine ⟨fun k => FreeGroup.magnus_injective ℤ (Fin k), incProd_bijective n,
    (kimRolfsenLT_biInvariant n).1, (kimRolfsenLT_biInvariant n).2, fun S hne hS => ?_⟩
  obtain ⟨b, hb, hmin⟩ := exists_least_combedLT_of_positive n S hne hS
  exact ⟨b, hb, fun c hc hcb => (kimRolfsenLT_iff b c).mpr (hmin c hc hcb)⟩

end PureBraidGroup

end Braid
