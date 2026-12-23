/-
The entries of the twist of the complex of cyclic words.
-/
import Canon.Lemmas.ChainFactorization.CircleResolution.Resolution

/-!
# The entries of the twist of the complex of cyclic words

The entries of the twist are combinations of composites of permutations of intervals and of discs
that merge intervals.

* `ChainFactorization.CircleResolution.twistMat_mem_of`
-/

universe u

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
  {S : ∀ X Y : Open K d L, Submodule K (X ⟶ Y)}

section Words

variable {N : LeftModule.{u, u, u, u} K (Open K d L)}
  {T : ∀ W : ClosedWord L, Submodule K (N.obj (wordObject W))}

variable (T) in
/-- The values at all words with components in given submodules. -/
def wordsIn : Submodule K (Words N) := ⨅ W, (T W).comap (component N W)

theorem mem_wordsIn {x : Words N} : x ∈ wordsIn T ↔ ∀ W, component N W x ∈ T W := by
  simp only [wordsIn, Submodule.mem_iInf, Submodule.mem_comap]

theorem incl_mem_wordsIn {W : ClosedWord L} {x : N.obj (wordObject W)} (hx : x ∈ T W) :
    incl N W x ∈ wordsIn T :=
  mem_wordsIn.2 fun V => by
    rcases eq_or_ne W V with rfl | h
    · rwa [component_incl_self]
    · rw [component_incl_of_ne _ h]
      exact zero_mem _

theorem map_wordsIn {F : Module.End K (Words N)} (h : ∀ W, ∀ x ∈ T W, F (incl N W x) ∈ wordsIn T)
    {x : Words N} (hx : x ∈ wordsIn T) : F x ∈ wordsIn T := by
  classical
  rw [← DirectSum.sum_support_of x, map_sum]
  exact sum_mem fun W _ => h W _ (mem_wordsIn.1 hx W)

/-- The merging part of the cyclic bar differential keeps families of submodules that the rotations
and the discs that merge letters keep. -/
theorem mergeSum_mem_wordsIn (hr : ∀ W, ∀ x ∈ T W, N.act (rotHom W) x ∈ T W.rot)
    (hm : ∀ W i s h, ∀ x ∈ T W, N.act (mergeHom W i s h) x ∈ T (W.merge i s h.2)) (n : ℕ)
    {x : Words N} (hx : x ∈ wordsIn T) : mergeSum N n x ∈ wordsIn T := by
  have hr' (j : ℕ) : (rotate N ^ j) x ∈ wordsIn T := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine map_wordsIn (fun W x hx => ?_) ih
      rw [rotate, onWords_incl]
      exact incl_mem_wordsIn (hr W x hx)
  simp only [mergeSum, LinearMap.sum_apply, CyclicBar.slotSum_apply]
  refine sum_mem fun s _ => sum_mem fun p _ => map_wordsIn (fun W x hx => ?_) (hr' _)
  change mergeAt N _ _ _ ∈ _
  rw [mergeAt, onWords_incl]
  split_ifs with h
  · exact incl_mem_wordsIn (hm W _ _ h x hx)
  · exact zero_mem _

end Words

/-- The entries of the twist belong to every linear subcategory that contains the permutations of
intervals and the discs that merge intervals. -/
theorem twistMat_mem_of (hid : ∀ X, 𝟙 X ∈ S X X)
    (hcomp : ∀ {X Y Z : Open K d L} {f : X ⟶ Y} {g : Y ⟶ Z}, f ∈ S X Y → g ∈ S Y Z → f ≫ g ∈ S X Z)
    (hperm : ∀ {α β : List (L × L)} (σ : IntervalPerm α β),
      (permHom σ : (openObject α : Open K d L) ⟶ openObject β) ∈ S _ _)
    (hdisc : ∀ l hl A,
      (discHom (.mult l hl) A : (openObject _ : Open K d L) ⟶ openObject _) ∈ S _ _)
    (W V : ClosedWord L) : twistMat K d L W V ∈ S (wordObject W) (wordObject V) := by
  let T (V : ClosedWord L) : Submodule K ((representable (wordObject W : Open K d L)).obj
    (wordObject V)) := S (wordObject W) (wordObject V)
  have h : incl _ W (reprId (wordObject W : Open K d L)) ∈ wordsIn T :=
    incl_mem_wordsIn (hid (wordObject W))
  rw [twistMat, toRow_apply]
  refine mem_wordsIn.1 (mergeSum_mem_wordsIn (fun U x hx => ?_) (fun U i s h x hx => ?_) _ h) V
  · exact hcomp hx (zsmul_mem (hperm _) _)
  · exact hcomp hx (zsmul_mem (hcomp (hperm _) (hcomp (hcomp (hperm _) (hcomp
      (Submodule.smul_mem _ _ (hdisc _ _ _)) (hperm _))) (hperm _))) _)

end ChainFactorization.CircleResolution
