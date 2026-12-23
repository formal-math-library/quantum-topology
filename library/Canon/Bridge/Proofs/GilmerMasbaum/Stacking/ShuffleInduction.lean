/-
Unshuffling the legs of a layered link.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.LayerStep
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingWord

/-!
# Unshuffling

Exchanging one neighbouring pair at a time turns a layered link into side-by-side ones: its class
is that of the two matchings side by side, followed by a word of resolved crossings and by the
middle tangle.

## Main results

* `Canon.BHMVPlanar.exists_word_of_isShuffle`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open TL (diagram crossingWord crossingAt wordPerm)

/-- A shuffle other than the identity has a leg of the upper block just right of one of the lower
block. -/
lemma IsShuffle.exists_descent {n n' : ℕ} {e : Equiv.Perm (Fin (n + n'))} (he : IsShuffle e)
    (h1 : e ≠ 1) :
    ∃ (k k' : Fin (n + n')) (i : Fin n') (j : Fin n),
      (k' : ℕ) = k + 1 ∧ e (Fin.natAdd n i) = k ∧ e (Fin.castAdd n' j) = k' := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  refine h1 ?_
  rcases Nat.eq_zero_or_pos (n + n') with hN | hN
  · exact Equiv.ext fun p => absurd p.isLt (by omega)
  · obtain ⟨N, hN⟩ : ∃ N, n + n' = N + 1 := ⟨n + n' - 1, by omega⟩
    have hstep : ∀ p q : Fin (n + n'), (q : ℕ) = p + 1 → e.symm p < e.symm q := by
      intro p q hpq
      have hne : e.symm p ≠ e.symm q := fun h => by
        rw [e.symm.injective h] at hpq
        omega
      have hlt : p < q := Fin.lt_def.2 (by omega)
      refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) hne
      obtain ⟨x, rfl⟩ := e.surjective p
      obtain ⟨x', rfl⟩ := e.surjective q
      rw [e.symm_apply_apply, e.symm_apply_apply] at h
      induction x using Fin.addCases with
      | left r =>
        induction x' using Fin.addCases with
        | left r' =>
          exact (he.1 (Fin.lt_def.2 (by simp only [Fin.lt_def, Fin.val_castAdd] at h; omega) : r' < r)).not_gt hlt
        | right r' =>
          simp [Fin.lt_def] at h
          omega
      | right r =>
        induction x' using Fin.addCases with
        | left r' => exact hno _ _ r r' hpq rfl rfl
        | right r' =>
          exact (he.2 (Fin.lt_def.2 (by simp only [Fin.lt_def, Fin.val_natAdd] at h; omega) : r' < r)).not_gt hlt
    have hm : StrictMono (fun p : Fin (N + 1) => e.symm (Fin.cast hN.symm p)) :=
      Fin.strictMono_iff_lt_succ.2 fun p => hstep _ _ (by simp)
    have hid : (fun p : Fin (N + 1) => e.symm (Fin.cast hN.symm p)) = Fin.cast hN.symm :=
      (StrictMono.range_inj hm (Fin.cast_strictMono _)).1 (by
        rw [Function.Surjective.range_eq (fun q => ⟨Fin.cast hN (e q), by simp⟩),
          Function.Surjective.range_eq (fun q => ⟨Fin.cast hN q, by simp⟩)])
    refine Equiv.ext fun q => ?_
    have := congrFun hid (Fin.cast hN q)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    conv_lhs => rw [← this]
    simp

variable {g n n' : ℕ} {R : Type*} [CommRing R] {A : Rˣ} {δ : R}

/-- **Unshuffling.** For every shuffle there is a word of crossings carrying the strands by it,
such that the class of a layered link with the legs in this order is the value of the matchings
side by side followed by the word and the middle tangle. -/
theorem exists_word_of_isShuffle {y : Fin (n + n') → ℝ} {Q : PlanarMatching (n + n') 0}
    (val : (TLCat.of δ 0 ⟶ TLCat.of δ (n + n')) →ₗ[R]
      SkeinModule (standardHandlebodyOrientation [g]) R A)
    (hval : ∀ P c L, IsBandedNet y P Q c 0 L →
      SkeinModule.mk (standardHandlebodyOrientation [g]) R A L = δ ^ c • val (diagram δ P))
    {e : Equiv.Perm (Fin (n + n'))} (he : IsShuffle e) :
    ∃ w : List (Fin (n + n' - 1)), wordPerm w = e ∧
      ∀ (D : PlanarMatching 0 n) (D' : PlanarMatching 0 n') (z : Fin (n + n') → ℝ) (b : ℝ)
        (μ : ℝ → ℝ) (T : Set (ℝ × ℝ)) (G : PlanarMatching (n + n') (n + n')) (c : ℕ)
        (V : Set (ℝ × ℝ)) (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
        IsTop g y Q V → IsLayering D D' y V e z b μ T G c L →
          SkeinModule.mk (standardHandlebodyOrientation [g]) R A L =
            δ ^ c • val ((diagram δ (D.tensor D') : TLCat.of δ 0 ⟶ TLCat.of δ (n + n')) ≫
              crossingWord A δ w ≫ diagram δ G) := by
  induction hM : ∑ r : Fin n, ((e (Fin.castAdd n' r) : Fin (n + n')) : ℕ) using Nat.strong_induction_on
    generalizing e with
  | _ M ih =>
    by_cases h1 : e = 1
    · subst h1
      refine ⟨[], rfl, fun D D' z b μ T G c V L hV h => ?_⟩
      rw [h.mk_eq_of_one hV (fun P => val (diagram δ P)) hval, TL.crossingWord_nil,
        Category.id_comp, TL.diagram_comp, map_smul, smul_smul, ← pow_add]
    obtain ⟨k, k', i, j, hk, hi, hj⟩ := he.exists_descent h1
    have hlt : ∑ r : Fin n, (((Equiv.swap k k' * e) (Fin.castAdd n' r) : Fin (n + n')) : ℕ) < M := by
      rw [← hM]
      refine Finset.sum_lt_sum (fun r _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · rcases eq_or_ne r j with rfl | hr
        · simp [hj]; omega
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun h => ?_) fun h =>
            hr (Fin.castAdd_injective n n' (e.injective (h.trans hj.symm)))]
          have := congrArg Fin.val (e.injective (h.trans hi.symm))
          simp at this
          omega
      · simp [hj]; omega
    obtain ⟨w, hw, hrec⟩ := ih _ hlt (he.swap hk hi hj) rfl
    set κ : Fin (n + n' - 1) := ⟨k, by omega⟩
    refine ⟨w ++ [κ], ?_, fun D D' z b μ T G c V L hV h => ?_⟩
    · rw [TL.wordPerm_concat, hw, show (⟨κ, by omega⟩ : Fin (n + n')) = k from rfl,
        show (⟨(κ : ℕ) + 1, by omega⟩ : Fin (n + n')) = k' from Fin.ext hk.symm, ← mul_assoc,
        Equiv.swap_mul_self, one_mul]
    obtain ⟨z', b', μ', TA, TB, LA, LB, hA, hB, hmk⟩ :=
      h.exists_step (R := R) (A := A) hV hk hi hj he
    rw [hmk, hrec _ _ _ _ _ _ _ _ _ _ hV hA, hrec _ _ _ _ _ _ _ _ _ _ hV hB, TL.crossingWord_concat,
      crossingAt]
    simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, Category.id_comp, map_add, map_smul, smul_add, TL.diagram_comp, pow_add,
      smul_smul]
    congr 1 <;> congr 1 <;> ring

end Canon.BHMVPlanar

end
