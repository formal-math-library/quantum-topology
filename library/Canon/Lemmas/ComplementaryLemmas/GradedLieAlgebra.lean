/-
The lower central series of a graded Lie algebra that is generated in degree one.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Nilpotent

/-!
# Lie algebras generated in degree one

Let `L` be a Lie algebra which is the direct sum of submodules `L_n`, for `n` a natural number, with
`[L_i, L_j] ⊆ L_{i+j}` and `L_0 = 0`, and suppose that `L_1` generates `L`.  Then the `m`-th term of
the lower central series, counted from `L` itself at `m = 0`, is the sum of the `L_n` with `n > m`.

## Main results

* `ComplementaryLemmas.GradedLieAlgebra.le_lowerCentralSeries`: the part of degree `n + 1` lies in the
  `n`-th term of the lower central series.
* `ComplementaryLemmas.GradedLieAlgebra.lowerCentralSeries_eq_iSup`: the `m`-th term of the lower central
  series is the sum of the parts of degree greater than `m`.
-/

namespace ComplementaryLemmas.GradedLieAlgebra

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]

/-- A submodule which contains a generating set `s` of `L` and is mapped into itself by the bracket
with each element of `s` is all of `L`. -/
theorem eq_top_of_lieSpan_eq_top {s : Set L} (hs : LieSubalgebra.lieSpan k L s = ⊤)
    {T : Submodule k L} (hT : s ⊆ T) (hsT : ∀ x ∈ s, ∀ y ∈ T, ⁅x, y⁆ ∈ T) : T = ⊤ := by
  let N : LieSubalgebra k L :=
    { carrier := {x | ∀ y ∈ T, ⁅x, y⁆ ∈ T}
      add_mem' := fun ha hb y hy => by rw [add_lie]; exact T.add_mem (ha y hy) (hb y hy)
      zero_mem' := fun y _ => by rw [zero_lie]; exact T.zero_mem
      smul_mem' := fun c x hx y hy => by rw [smul_lie]; exact T.smul_mem c (hx y hy)
      lie_mem' := fun {a b} ha hb y hy => by
        rw [lie_lie]; exact T.sub_mem (ha _ (hb y hy)) (hb _ (ha y hy)) }
  have hN : N = ⊤ := top_le_iff.1 (hs ▸ LieSubalgebra.lieSpan_le.2 hsT)
  let S : LieSubalgebra k L :=
    { T with
      lie_mem' := fun {a b} _ hb => by
        have ha : a ∈ N := hN ▸ LieSubalgebra.mem_top a
        exact ha b hb }
  have hS : S = ⊤ := top_le_iff.1 (hs ▸ LieSubalgebra.lieSpan_le.2 hT)
  exact top_le_iff.1 fun x _ => show x ∈ S from hS ▸ LieSubalgebra.mem_top x

variable {𝓛 : ℕ → Submodule k L}

/-- In a graded Lie algebra generated in degree one, the part of degree `n + 1` lies in the `n`-th
term of the lower central series. -/
theorem le_lowerCentralSeries (hint : DirectSum.IsInternal 𝓛)
    (hlie : ∀ i j, ∀ x ∈ 𝓛 i, ∀ y ∈ 𝓛 j, ⁅x, y⁆ ∈ 𝓛 (i + j))
    (hgen : LieSubalgebra.lieSpan k L (𝓛 1 : Set L) = ⊤) (n : ℕ) :
    𝓛 (n + 1) ≤ (LieModule.lowerCentralSeries k L L n).toSubmodule := by
  -- the parts of `𝓛 i` that lie in the term of index `i - 1` already add up to all of `L`
  let M : ℕ → Submodule k L := fun i =>
    𝓛 i ⊓ (LieModule.lowerCentralSeries k L L (i - 1)).toSubmodule
  have hM : (⨆ i, M i) = ⊤ := by
    refine top_le_iff.1 ((eq_top_of_lieSpan_eq_top (T := ⨆ i, M (i + 1)) hgen (fun x hx => ?_)
      fun x hx y hy => ?_).ge.trans (iSup_le fun i => le_iSup M (i + 1)))
    · exact Submodule.mem_iSup_of_mem 0 ⟨hx, by simp⟩
    · refine Submodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ ⨆ i, M (i + 1)) hy
        (fun i y hy => ?_) (by simp) fun y z hy hz => by rw [lie_add]; exact add_mem hy hz
      refine Submodule.mem_iSup_of_mem (i + 1) ⟨?_, ?_⟩
      · rw [add_comm (i + 1) 1]
        exact hlie 1 (i + 1) x hx y hy.1
      · change ⁅x, y⁆ ∈ LieModule.lowerCentralSeries k L L (i + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy.2
  have h := (hint.submodule_iSupIndep.le_iff_eq_of_iSup_eq_top hM).1 fun i => inf_le_left
  exact (congrFun h (n + 1)).ge.trans inf_le_right

/-- In a graded Lie algebra generated in degree one, with nothing in degree zero, the `m`-th term of
the lower central series is the sum of the parts of degree greater than `m`. -/
theorem lowerCentralSeries_eq_iSup (hint : DirectSum.IsInternal 𝓛)
    (hlie : ∀ i j, ∀ x ∈ 𝓛 i, ∀ y ∈ 𝓛 j, ⁅x, y⁆ ∈ 𝓛 (i + j)) (hzero : 𝓛 0 = ⊥)
    (hgen : LieSubalgebra.lieSpan k L (𝓛 1 : Set L) = ⊤) (m : ℕ) :
    (LieModule.lowerCentralSeries k L L m).toSubmodule = ⨆ (n : ℕ) (_ : m < n), 𝓛 n := by
  have hpos : ∀ x : L, x ∈ ⨆ (n : ℕ) (_ : 0 < n), 𝓛 n := fun x => by
    refine (hint.submodule_iSup_eq_top.ge.trans (iSup_le fun n => ?_)) (Submodule.mem_top (x := x))
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [hzero]; exact bot_le
    · exact le_iSup₂_of_le n hn le_rfl
  refine le_antisymm ?_ (iSup₂_le fun n hn => ?_)
  · induction m with
    | zero => exact fun x _ => hpos x
    | succ m ih =>
      have h : Submodule.map₂ (LieModule.toEnd k L L : L →ₗ[k] L →ₗ[k] L)
          (⨆ (n : ℕ) (_ : 0 < n), 𝓛 n) (⨆ (n : ℕ) (_ : m < n), 𝓛 n) ≤
          ⨆ (n : ℕ) (_ : m + 1 < n), 𝓛 n := by
        simp only [Submodule.map₂_iSup_left, Submodule.map₂_iSup_right, iSup_le_iff,
          Submodule.map₂_le]
        exact fun j hj i hi x hx y hy => Submodule.mem_iSup_of_mem (i + j)
          (Submodule.mem_iSup_of_mem (by omega) (hlie i j x hx y hy))
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨x, -, y, hy, rfl⟩
      exact h (Submodule.apply_mem_map₂ _ (hpos x) (ih hy))
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (m.zero_le.trans_lt hn))
    exact (le_lowerCentralSeries hint hlie hgen n).trans
      (LieModule.antitone_lowerCentralSeries k L L (Nat.lt_succ_iff.1 hn))

end ComplementaryLemmas.GradedLieAlgebra
