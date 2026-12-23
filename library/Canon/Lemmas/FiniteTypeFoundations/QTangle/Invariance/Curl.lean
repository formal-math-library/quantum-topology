/-
Curls on one strand.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Same
import Canon.Lemmas.Tangle.MorseWord

/-!
# Curls on one strand

A positive curl twists a strand by the exponential of half a chord, so a strand with `n` curls
has the value of the straight strand with the `n`-th power of that series summed on.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_curls`: strands with curls.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Kontsevich
open StrandChord.CompletedChordAlgebra (pull glue)
open Relations (strand curlRight frame twistValue_curlRight)

namespace QTangleDecomposition

theorem pull_singleStrand_fin_one {R : Type*} [CommRing R] (a : CompletedChordAlgebra R (Fin 1))
    (i : Fin 1) : pull R (singleStrand i) a = a := by
  rw [show singleStrand i = (some : Fin 1 → Option (Fin 1)) from funext fun j => by
    simp [singleStrand, Subsingleton.elim j i, Fin.eq_zero i], CompletedChordAlgebra.pull_some]

variable {R : Type*} [Field R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

theorem slabWord_curlRight (x : Bool) :
    (curlRight true x).slabWord = TangleB.twistSlabs 1 (!x) [] [] := by
  cases x <;> rfl

theorem entryPlace_strand (x : Bool) (y : Fin 1) : (strand x).entryPlace y = (!x, 0) := by
  cases x <;> rfl

/-- **Curls on a strand**: the value of the straight strand with the power of the series. -/
theorem exists_curls (hΦ : IsAssociator R Φ) (hG : IsGroupLike Φ) (x : Bool) (n : ℕ) :
    ∃ (m : ℕ) (K : QTangleDecomposition (Fin m)), K.slabWord = TangleB.twistSlabs n (!x) [] [] ∧
      TwistValue Φ (fun _ => frame true ^ n) (strand x) K := by
  induction n with
  | zero => exact ⟨1, strand x, rfl, by
      simpa [Pi.one_def] using (SameValue.refl (strand x)).twistValue⟩
  | succ n ih =>
    obtain ⟨m, K, hK, hv⟩ := ih
    obtain ⟨c, hc⟩ := exists_isLinkedStack (D := strand x) (A := strand x) (B := strand x) rfl rfl
      rfl rfl
    obtain ⟨k, E, hl, ht, hb⟩ := exists_of_levels (curlRight true x).top K.bottom
      ((curlRight true x).levels ++ K.levels) (by
        rw [List.map_append, List.map_append, List.append_assoc, K.joins,
          show K.top = (curlRight true x).bottom from hv.top.symm,
          ← List.singleton_append, ← List.append_assoc, (curlRight true x).joins, List.cons_append])
    obtain ⟨c', hc'⟩ := exists_isLinkedStack (D := E) (A := curlRight true x) (B := K) hl ht
      (show (curlRight true x).bottom = K.top from hv.top) hb
    refine ⟨k, E, ?_, ?_⟩
    · rw [slabWord, hl, List.map_append, List.reverse_append, List.flatten_append,
        ← slabWord, ← slabWord, hK, slabWord_curlRight]
      rcases n with _ | n
      · simp [TangleB.twistSlabs]
      · simp [TangleB.twistSlabs, List.replicate_succ', List.flatten_append,
          show ((n : ℤ) + 1 + 1).natAbs = n + 1 + 1 by omega,
          show ((n : ℤ) + 1).natAbs = n + 1 by omega,
          show (0 : ℤ) < (n : ℤ) + 1 + 1 by omega, show (0 : ℤ) < (n : ℤ) + 1 by omega]
    · have h := (twistValue_curlRight hΦ hG true x).stack hc hc' hv
      convert h using 2 with y
      have hperm : (c y).Perm [.inl 0, .inr 0] := by
        refine (List.perm_ext_iff_of_nodup (hc.joining.toIsCutting.nodup y) (by simp)).mpr
          fun t => iff_of_true ?_ ?_
        · obtain ⟨y', hy'⟩ := hc.joining.toIsCutting.cover t
          rwa [Subsingleton.elim y y']
        · rcases t with i | i <;> simp [Fin.eq_zero i]
      rw [pow_succ', (hperm.map _).prod_eq' (List.pairwise_of_forall_mem_list fun u _ w _ => by
        rw [← pull_singleStrand_fin_one u 0]
        exact commute_completed_pull_single _ _ _)]
      simp

end QTangleDecomposition

end FiniteTypeFoundations

end
