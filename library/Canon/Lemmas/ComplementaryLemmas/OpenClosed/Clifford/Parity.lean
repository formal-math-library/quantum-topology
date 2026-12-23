/-
The parity of the amplitude of an open-closed surface.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Amplitude
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Orbit
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The parity of an amplitude

The amplitude of a surface is even or odd, according to the number of its incoming open strings and
to the sign of the run of its boundary. It is even if there is one outgoing string and all open
strings lie on the boundary circle of this string.

## Main results

* `ComplementaryLemmas.Clifford.IsAmplitude.exists_parity`: the parity.
* `ComplementaryLemmas.Clifford.IsAmplitude.allSign_of_circle`: open strings on one boundary circle.
* `ComplementaryLemmas.Clifford.IsAmplitude.even`: one boundary circle with one outgoing string.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

theorem sgn_natCast (k : ℕ) : sgn k = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, sgn_add, ih, sgn_one, pow_succ]

/-- The sign of a permutation with a single cycle. -/
theorem sign_eq_sgn {T : Type*} [Fintype T] [DecidableEq T] {π : Equiv.Perm T} {s : T}
    (h : ∀ t, π.SameCycle s t) : ((Equiv.Perm.sign π : ℤ) : ℂ) = sgn (Fintype.card T + 1) := by
  by_cases hs : π s = s
  · have h1 : ∀ t, t = s := fun t => ((h t).eq_of_left hs).symm
    have : Unique T := ⟨⟨s⟩, h1⟩
    rw [Subsingleton.elim π 1, Equiv.Perm.sign_one, Fintype.card_unique, Nat.cast_one, add_self]
    simp
  · have h1 : ∀ t, π t ≠ t := fun t ht => hs (((h t).eq_of_right ht) ▸ ht)
    have h2 : π.IsCycle := ⟨s, hs, fun t _ => h t⟩
    have h3 : π.support = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun t => Equiv.Perm.mem_support.2 (h1 t)
    rw [h2.sign, h3, Finset.card_univ, sgn_add, sgn_natCast, sgn_one]
    push_cast
    ring

variable {L : Type*} {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
  {S : OpenClosedBorderedSurface.{0} L} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
  {K : Kernel (Open a) (Open b)}

/-- The sign of all states multiplies the amplitude by a sign. -/
theorem IsAmplitude.allSign_eq {π : Equiv.Perm (Open a ⊕ Open b)}
    (hπ : ∀ s t, Runs S inc out s t ↔ π s = t) (hK : IsAmplitude S inc out K) :
    allSign K = (sgn (Fintype.card (Open a)) * (Equiv.Perm.sign π : ℤ)) • K := by
  obtain ⟨K₀, -, -, h0, hu⟩ := exists_kernel π
  obtain ⟨r, rfl⟩ := hu K fun s => hK.leave_eq s _ ((hπ s _).2 rfl)
  rw [map_smul, h0, smul_comm]
  congr!

/-- If the sign of all states multiplies a kernel by the sign of `δ`, it has the parity `δ`. -/
theorem sum_eq_of_allSign {δ : ZMod 2} (h : allSign K = sgn δ • K) {x : Open a → ZMod 2}
    {y : Open b → ZMod 2} (hxy : K (x, y) ≠ 0) : ∑ i, x i + ∑ j, y j = δ := by
  by_contra hne
  have h1 := congrFun h (x, y)
  rw [allSign, shift_apply, add_zero, Pi.smul_apply, smul_eq_mul, sgn_eq_neg hne] at h1
  exact (mul_ne_zero (sgn_ne_zero δ) hxy) (self_eq_neg.1 (h1.symm.trans (neg_mul _ _)))

/-- The amplitude of a surface has a parity. -/
theorem IsAmplitude.exists_parity (h : IsEnumeration S a b inc out) (hK : IsAmplitude S inc out K) :
    ∃ δ : ZMod 2, allSign K = sgn δ • K := by
  obtain ⟨π, hπ, -⟩ := exists_run h
  rw [hK.allSign_eq hπ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
  · exact ⟨Fintype.card (Open a), by rw [h1]; simp⟩
  · exact ⟨Fintype.card (Open a) + 1, by rw [h1, sgn_add]; simp⟩

/-- **One boundary circle.** If all open strings lie on one boundary circle, the amplitude is odd
for an even number of outgoing open strings, and even for an odd number. -/
theorem IsAmplitude.allSign_of_circle (h : IsEnumeration S a b inc out)
    (hK : IsAmplitude S inc out K)
    (s : Open a ⊕ Open b) (hS : ∀ t : Open a ⊕ Open b, ∃ C ⊆ (𝓡∂ 2).boundary S.W, IsPreconnected C ∧
      (S.piece (stringOf inc out s)).carrier ⊆ C ∧ (S.piece (stringOf inc out t)).carrier ⊆ C) :
    allSign K = sgn (Fintype.card (Open b) + 1) • K := by
  obtain ⟨π, hπ, -⟩ := exists_run h
  have hall : ∀ t, π.SameCycle s t := fun t => by
    obtain ⟨C, hC, hC', h0, h1⟩ := hS t
    refine (mem_orbit h hπ hC' hC ?_ ?_).sameCycle h
    · rw [inter_eq_right.2 h0]
      exact (isConnected_carrier S _).nonempty
    · rw [inter_eq_right.2 h1]
      exact (isConnected_carrier S _).nonempty
  rw [hK.allSign_eq hπ, sign_eq_sgn hall, Fintype.card_sum, Nat.cast_add, ← sgn_add, add_assoc,
    ← add_assoc, add_self, zero_add]

/-- If there is one outgoing string and all open strings lie on its boundary circle, the amplitude
is even. -/
theorem IsAmplitude.even {b : Fin 1 → Option (L × L)} {out : Fin 1 → Fin S.n}
    {K : Kernel (Open a) (Open b)} (h : IsEnumeration S a b inc out) (hK : IsAmplitude S inc out K)
    (hS : ∀ k, (S.label k = none ∧ (S.piece k).ends = ∅) ∨
      ∃ C ⊆ (𝓡∂ 2).boundary S.W, IsPreconnected C ∧ (S.piece (out 0)).carrier ⊆ C ∧
        (S.piece k).carrier ⊆ C) : allSign K = K := by
  obtain ⟨lo, hi, -, -, hs⟩ := exists_lo_hi h
  -- an open string lies on the boundary circle of the outgoing string
  have hcyc : ∀ s : Open a ⊕ Open b, ∃ C ⊆ (𝓡∂ 2).boundary S.W, IsPreconnected C ∧
      (S.piece (out 0)).carrier ⊆ C ∧ (S.piece (stringOf inc out s)).carrier ⊆ C := fun s =>
    (hS (stringOf inc out s)).resolve_left fun he => (hs s).2.1.ne_empty he.2
  rcases isEmpty_or_nonempty (Open a ⊕ Open b) with he | ⟨⟨s⟩⟩
  · obtain ⟨π, hπ, -⟩ := exists_run h
    have : IsEmpty (Open a) := (isEmpty_sum.1 he).1
    rw [hK.allSign_eq hπ, Subsingleton.elim π 1]
    simp
  -- the outgoing string is open
  have hb : (b 0).isSome := by
    obtain ⟨π, hπ, -⟩ := exists_run h
    obtain ⟨C, hC, hC', h0, h1⟩ := hcyc s
    have hne : ∀ k, (S.piece k).carrier ⊆ C → (C ∩ (S.piece k).carrier).Nonempty := fun k hk => by
      rw [inter_eq_right.2 hk]
      exact (isConnected_carrier S _).nonempty
    have h2 := (mem_orbit h hπ hC' hC (hne _ h1) (hne _ h0)).ends_nonempty h
    by_contra hb
    rw [Option.not_isSome_iff_eq_none] at hb
    have h3 := (h.2.2.2.1 0).2.2
    rw [hb] at h3
    exact h2.ne_empty h3
  have hcard : Fintype.card (Open b) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨0, hb⟩, fun j => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [hK.allSign_of_circle h (.inr ⟨0, hb⟩) hcyc, hcard, Nat.cast_one, add_self, sgn_zero, one_smul]

end ComplementaryLemmas.Clifford
