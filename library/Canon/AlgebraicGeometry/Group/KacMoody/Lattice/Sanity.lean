import Canon.Lemmas.ComplementaryLemmas.KacMoody.Commute
import Canon.Lemmas.ComplementaryLemmas.KacMoody.RankOne
import Canon.Lemmas.ComplementaryLemmas.KacMoody.StandardLattice

/-!
# Tests for integrable lattices
-/

namespace ComplementaryLemmas

open Finsupp

section

variable {I X : Type} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X} (M : IntegrableLattice D)

/-- The root groups of two orthogonal simple roots commute, over every ring. -/
theorem commute_rootEnd_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (h : D.cartan i j = 0) (s : ℤˣ)
    (R : Type) [CommRing R] (a b : Multiplicative R) :
    Commute (M.rootEnd R s i a) (M.rootEnd R s j b) :=
  M.commute_rootEnd_of_cartan_eq_zero hij h s R a b

/-- The values of a simple coroot on the weights are symmetric about zero, as the simple reflection
permutes the weights. -/
theorem exists_coroot_weight_eq_neg (i : I) (b : M.basis) :
    ∃ b', D.coroot i (M.weight b') = -D.coroot i (M.weight b) := by
  have h1 : IsUnit (M.weylEnd ℤ i 1) :=
    (((Group.isUnit _).map _).mul ((Group.isUnit _).map _)).mul ((Group.isUnit _).map _)
  rw [M.weylEnd_one, IntegrableLattice.baseChange_int, Module.End.isUnit_iff] at h1
  have h := h1.injective.ne (single_ne_zero.2 one_ne_zero : single b (1 : ℤ) ≠ 0)
  rw [map_zero] at h
  obtain ⟨b', hb'⟩ := Finsupp.ne_iff.1 h
  exact ⟨b', (M.weight_of_weylOp_ne_zero hb').1⟩

/-- On a lattice of rank one all coroots vanish: a single weight vector that is not fixed by the
simple reflections does not make an integrable lattice. -/
theorem coroot_weight_eq_zero [Subsingleton M.basis] (i : I) (b : M.basis) :
    D.coroot i (M.weight b) = 0 := by
  obtain ⟨b', hb'⟩ := exists_coroot_weight_eq_neg M i b
  rw [Subsingleton.elim b' b] at hb'
  omega

end

/-- On the standard lattice of `SL₂` the root group acts by the unipotent matrices. -/
theorem rootEnd_standard (R : Type*) [CommRing R] (a : R) :
    TypeA1.standard.rootEnd R 1 () (.ofAdd a) (single 0 1) = single 0 1 ∧
      TypeA1.standard.rootEnd R 1 () (.ofAdd a) (single 1 1) = single 0 a + single 1 1 := by
  have h (b : Fin 2) : TypeA1.standard.rootEnd R 1 () (.ofAdd a) (single b 1) =
      single b 1 + a • IntegrableLattice.ofInt R (TypeA1.shift 1 (single b 1)) := by
    refine (TypeA1.standard.rootAction_apply 1 () a (N := 2) fun n hn ↦ ?_).trans ?_
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (IntegrableLattice.baseChange_single _ _).trans (map_zero _)
    · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one,
        TypeA1.standard.divPow_zero, IntegrableLattice.baseChange_id,
        IntegrableLattice.baseChange_single]
      rfl
  rw [h, h, TypeA1.shift_one]
  simp [IntegrableLattice.ofInt, add_comm]

end ComplementaryLemmas
