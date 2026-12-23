import Canon.Lemmas.Braid.Combing.Increasing
import Canon.Lemmas.GroupTheory.MagnusOrder

/-!
# Lexicographic orders on pure braid groups

Two pure braids are compared at the first strand where their forms `β_0 β_1 ⋯ β_{m-1}` differ,
by given relations on the free groups of the strands.  If these relations are strict total
orders invariant under multiplication on both sides and under Artin's action of the pure braids
on fewer strands, the result is a strict total order on the pure braid group invariant under
multiplication on both sides.  The comparison of Magnus expansions at their first differing word
has these properties, because Artin's action of a pure braid sends every letter to a conjugate
of itself.

## Main definitions

* `Braid.CombedLT ord β β'`: the lexicographic comparison.
* `Braid.magnusOrd k`: the comparison of Magnus expansions on the free group on `k` letters.

## Main results

* `Braid.combedLT_magnusOrd`: the comparison is a bi-invariant strict total order on `P_m`.
* `Braid.exists_biInvariant_pureBraidGroup`: the pure braid group has such an order.
-/

namespace Braid

open PureBraidGroup (strandHom inclSucc)
open Combing

variable {m : ℕ}

/-- Two pure braids are compared at the first strand where their forms differ. -/
def CombedLT (ord : ∀ k : ℕ, FreeGroup (Fin k) → FreeGroup (Fin k) → Prop)
    (β β' : ↥(PureBraidGroup m)) : Prop :=
  ∃ j : Fin m, (∀ i < j, incForm m β i = incForm m β' i) ∧
    ord j (incForm m β j) (incForm m β' j)

/-- Two braids on `m + 1` strands: compare the braids on the first `m` strands, then the factor
of the last strand. -/
theorem combedLT_inclSucc_mul_iff (ord : ∀ k : ℕ, FreeGroup (Fin k) → FreeGroup (Fin k) → Prop)
    (r r' : ↥(PureBraidGroup m)) (u u' : FreeGroup (Fin m)) :
    CombedLT ord (inclSucc m r * strandHom (m + 1) (Fin.last m) u)
        (inclSucc m r' * strandHom (m + 1) (Fin.last m) u') ↔
      CombedLT ord r r' ∨ r = r' ∧ ord m u u' := by
  constructor
  · rintro ⟨j, hlt, hj⟩
    induction j using Fin.lastCases with
    | last =>
      rw [incForm_inclSucc_mul_strandHom_last, incForm_inclSucc_mul_strandHom_last] at hj
      refine Or.inr ⟨(incForm m).injective (funext fun i => ?_), hj⟩
      have := hlt i.castSucc (Fin.castSucc_lt_last i)
      rwa [incForm_inclSucc_mul_strandHom_castSucc, incForm_inclSucc_mul_strandHom_castSucc] at this
    | cast j =>
      rw [incForm_inclSucc_mul_strandHom_castSucc, incForm_inclSucc_mul_strandHom_castSucc] at hj
      refine Or.inl ⟨j, fun i hi => ?_, hj⟩
      have := hlt i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hi)
      rwa [incForm_inclSucc_mul_strandHom_castSucc, incForm_inclSucc_mul_strandHom_castSucc] at this
  · rintro (⟨j, hlt, hj⟩ | ⟨rfl, hu⟩)
    · refine ⟨j.castSucc, fun i hi => ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last => exact absurd hi (not_lt_of_gt (Fin.castSucc_lt_last j))
        | cast i =>
          rw [incForm_inclSucc_mul_strandHom_castSucc, incForm_inclSucc_mul_strandHom_castSucc]
          exact hlt i (Fin.castSucc_lt_castSucc_iff.mp hi)
      · rw [incForm_inclSucc_mul_strandHom_castSucc, incForm_inclSucc_mul_strandHom_castSucc]
        exact hj
    · refine ⟨Fin.last m, fun i hi => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
        rw [incForm_inclSucc_mul_strandHom_castSucc, incForm_inclSucc_mul_strandHom_castSucc]
      · rw [incForm_inclSucc_mul_strandHom_last, incForm_inclSucc_mul_strandHom_last]
        exact hu

/-- A lexicographic comparison by strict total orders is a strict total order. -/
theorem isStrictTotalOrder_combedLT {ord : ∀ k : ℕ, FreeGroup (Fin k) → FreeGroup (Fin k) → Prop}
    (hord : ∀ k, IsStrictTotalOrder (FreeGroup (Fin k)) (ord k)) :
    IsStrictTotalOrder ↥(PureBraidGroup m) (CombedLT ord) where
  trichotomous β β' h1 h2 := by
    refine (incForm m).injective (funext fun j => ?_)
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      exact Std.Trichotomous.trichotomous (r := ord j) _ _ (fun h => h1 ⟨j, ih, h⟩)
        (fun h => h2 ⟨j, fun i hi => (ih i hi).symm, h⟩)
  irrefl β := fun ⟨j, _, hj⟩ => Std.Irrefl.irrefl (r := ord j) _ hj
  trans := by
    rintro α β γ ⟨j, hj, hlt⟩ ⟨k, hk, hlt'⟩
    rcases lt_trichotomy j k with h | h | h
    · exact ⟨j, fun i hi => (hj i hi).trans (hk i (hi.trans h)), hk j h ▸ hlt⟩
    · subst h
      exact ⟨j, fun i hi => (hj i hi).trans (hk i hi), IsTrans.trans _ _ _ hlt hlt'⟩
    · exact ⟨k, fun i hi => (hj i (hi.trans h)).trans (hk i hi), (hj k h).symm ▸ hlt'⟩

/-- Moving a braid on fewer strands to the left past a braid of the last strand. -/
theorem strandHom_last_mul_inclSucc (r : ↥(PureBraidGroup m)) (u : FreeGroup (Fin m)) :
    strandHom (m + 1) (Fin.last m) u * inclSucc m r =
      inclSucc m r * strandHom (m + 1) (Fin.last m) ((pureArtin m r)⁻¹ u) := by
  apply (combing m).injective
  rw [combing_inclSucc_mul_strandHom, MulAut.apply_inv_self, ← MulEquiv.eq_symm_apply]
  refine Subtype.ext ?_
  rw [combing_symm_apply, Subgroup.coe_mul, PureBraidGroup.strandHom_last]
  rfl

/-- A lexicographic comparison by orders invariant on both sides and under Artin's action is
invariant on both sides. -/
theorem combedLT_mul {ord : ∀ k : ℕ, FreeGroup (Fin k) → FreeGroup (Fin k) → Prop}
    (hl : ∀ k (g u v : FreeGroup (Fin k)), ord k u v → ord k (g * u) (g * v))
    (hr : ∀ k (g u v : FreeGroup (Fin k)), ord k u v → ord k (u * g) (v * g))
    (hact : ∀ k (p : ↥(PureBraidGroup k)) (u v : FreeGroup (Fin k)),
      ord k u v → ord k (pureArtin k p u) (pureArtin k p v)) :
    ∀ (γ δ β β' : ↥(PureBraidGroup m)), CombedLT ord β β' →
      CombedLT ord (γ * β * δ) (γ * β' * δ) := by
  induction m with
  | zero => exact fun _ _ _ _ ⟨j, _⟩ => j.elim0
  | succ m ih =>
    intro γ δ β β'
    obtain ⟨s, v, rfl⟩ := exists_inclSucc_mul_strandHom γ
    obtain ⟨t, w, rfl⟩ := exists_inclSucc_mul_strandHom δ
    obtain ⟨r, u, rfl⟩ := exists_inclSucc_mul_strandHom β
    obtain ⟨r', u', rfl⟩ := exists_inclSucc_mul_strandHom β'
    have key : ∀ (r : ↥(PureBraidGroup m)) (u : FreeGroup (Fin m)),
        inclSucc m s * strandHom (m + 1) (Fin.last m) v *
          (inclSucc m r * strandHom (m + 1) (Fin.last m) u) *
            (inclSucc m t * strandHom (m + 1) (Fin.last m) w) =
        inclSucc m (s * r * t) * strandHom (m + 1) (Fin.last m)
          ((pureArtin m t)⁻¹ ((pureArtin m r)⁻¹ v * u) * w : FreeGroup (Fin m)) := by
      intro r u
      obtain ⟨S, hS⟩ : ∃ S : FreeGroup (Fin m) →* ↥(PureBraidGroup (m + 1)),
          ∀ x, S x = strandHom (m + 1) (Fin.last m) x :=
        ⟨strandHom (m + 1) (Fin.last m), fun _ => rfl⟩
      have hswap : ∀ p x, S x * inclSucc m p = inclSucc m p * S ((pureArtin m p)⁻¹ x) :=
        fun p x => by rw [hS, hS]; exact strandHom_last_mul_inclSucc p x
      rw [← hS, ← hS, ← hS, ← hS]
      calc _ = inclSucc m s * (S v * inclSucc m r) * S u * inclSucc m t * S w := by
            simp only [mul_assoc]
        _ = inclSucc m (s * r) * (S ((pureArtin m r)⁻¹ v * u) * inclSucc m t) * S w := by
          rw [hswap, map_mul, map_mul]
          simp only [mul_assoc]
        _ = _ := by
          rw [hswap, map_mul S _ w, map_mul (inclSucc m) (s * r) t]
          simp only [mul_assoc]
    rw [combedLT_inclSucc_mul_iff, key, key, combedLT_inclSucc_mul_iff]
    rintro (h | ⟨rfl, h⟩)
    · exact Or.inl (ih s t r r' h)
    · refine Or.inr ⟨rfl, hr _ _ _ _ ?_⟩
      rw [← map_inv (pureArtin m) t]
      exact hact _ _ _ _ (hl _ _ _ _ h)

/-- The comparison of Magnus expansions at the first word where they differ, on the free group
on `k` letters. -/
def magnusOrd (k : ℕ) (u v : FreeGroup (Fin k)) : Prop :=
  FreeGroup.SeriesLT (FreeGroup.magnus ℤ (Fin k) u).val (FreeGroup.magnus ℤ (Fin k) v).val

/-- The comparison of Magnus expansions is a strict total order on the free group. -/
theorem isStrictTotalOrder_magnusOrd (k : ℕ) :
    IsStrictTotalOrder (FreeGroup (Fin k)) (magnusOrd k) where
  trichotomous u v h1 h2 :=
    ((FreeGroup.magnus_seriesLT_trichotomy u v).resolve_left h1).resolve_right h2
  irrefl _ := FreeGroup.seriesLT_irrefl _
  trans _ _ _ h1 h2 := h1.trans h2

/-- The lexicographic comparison of Magnus expansions along the combing is a strict total order
on the pure braid group, invariant under multiplication on both sides. -/
theorem combedLT_magnusOrd (m : ℕ) :
    IsStrictTotalOrder ↥(PureBraidGroup m) (CombedLT magnusOrd) ∧
      ∀ γ δ β β' : ↥(PureBraidGroup m), CombedLT magnusOrd β β' →
        CombedLT magnusOrd (γ * β * δ) (γ * β' * δ) :=
  ⟨isStrictTotalOrder_combedLT isStrictTotalOrder_magnusOrd,
    combedLT_mul (fun _ g _ _ h => FreeGroup.magnus_seriesLT_mul_left g h)
      (fun _ g _ _ h => FreeGroup.magnus_seriesLT_mul_right g h)
      fun _ p _ _ h => FreeGroup.magnus_seriesLT_map
        (φ := (pureArtin _ p).toMonoidHom) (fun i => pureArtin_conj p i) h⟩

/-- Every pure braid group has a strict total order invariant under multiplication on both
sides. -/
theorem exists_biInvariant_pureBraidGroup (m : ℕ) :
    ∃ lt : ↥(PureBraidGroup m) → ↥(PureBraidGroup m) → Prop,
      IsStrictTotalOrder ↥(PureBraidGroup m) lt ∧
        (∀ f g h, lt g h → lt (f * g) (f * h)) ∧ ∀ f g h, lt g h → lt (g * f) (h * f) := by
  obtain ⟨h, hinv⟩ := combedLT_magnusOrd m
  refine ⟨CombedLT magnusOrd, h, fun f g h' hlt => ?_, fun f g h' hlt => ?_⟩
  · simpa using hinv f 1 g h' hlt
  · simpa using hinv 1 f g h' hlt

end Braid
