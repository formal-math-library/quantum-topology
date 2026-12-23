import Canon.HigherCat.SegalFunctor
import Canon.Lemmas.HigherCat.GammaSmashPair

/-!
# The points of a smash product of finite pointed sets

A point of `⟨a⟩` and a point of `⟨b⟩` give a point of `⟨a⟩ ∧ ⟨b⟩ = ⟨a b⟩`, the base point when one
of them is the base point.  The smash product of pointed maps acts entry by entry on these, and
the steps of a simplex are the non-constant maps into `⦋1⦌`.

## Main definitions

* `CobordismSingularities.Looping.smashPoint x y`: the point given by a pair.

## Main results

* `CobordismSingularities.Looping.smash_map_smashPoint`: the action of the maps.
* `CobordismSingularities.Looping.exists_forall_eq_of_cutIndex_eq_zero`,
  `CobordismSingularities.Looping.exists_cutIndex_eq`: the maps into `⦋1⦌` by their steps.
-/

open CategoryTheory HigherCat InfinityCat

namespace CobordismSingularities.Looping

variable {a a' b b' l : ℕ}

/-- The point of `⟨a⟩ ∧ ⟨b⟩` given by a point of each factor. -/
def smashPoint (x : Fin (a + 1)) (y : Fin (b + 1)) : Fin (a * b + 1) :=
  if hx : x = 0 then 0 else if hy : y = 0 then 0 else (finProdFinEquiv (x.pred hx, y.pred hy)).succ

/-- The pairs with first entry the base point give the base point. -/
@[simp]
theorem smashPoint_zero_left (y : Fin (b + 1)) : smashPoint (0 : Fin (a + 1)) y = 0 :=
  dif_pos rfl

/-- The pairs with second entry the base point give the base point. -/
@[simp]
theorem smashPoint_zero_right (x : Fin (a + 1)) : smashPoint x (0 : Fin (b + 1)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, smashPoint_zero_left]
  · rw [smashPoint, dif_neg hx, dif_pos rfl]

/-- The other pairs are numbered lexicographically. -/
theorem smashPoint_succ (x : Fin a) (y : Fin b) :
    smashPoint x.succ y.succ = (finProdFinEquiv (x, y)).succ := by
  rw [smashPoint, dif_neg (Fin.succ_ne_zero x), dif_neg (Fin.succ_ne_zero y)]
  simp

/-- A pair gives the base point exactly when one of its entries is the base point. -/
theorem smashPoint_eq_zero_iff {x : Fin (a + 1)} {y : Fin (b + 1)} :
    smashPoint x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h => ?_, fun h => h.elim (· ▸ smashPoint_zero_left y) (· ▸ smashPoint_zero_right x)⟩
  by_contra hxy
  rw [not_or] at hxy
  rw [smashPoint, dif_neg hxy.1, dif_neg hxy.2] at h
  exact Fin.succ_ne_zero _ h

/-- Away from the base point a pair is determined by the point it gives. -/
theorem smashPoint_injective {x x' : Fin (a + 1)} {y y' : Fin (b + 1)}
    (h : smashPoint x y = smashPoint x' y') (h₀ : smashPoint x y ≠ 0) : x = x' ∧ y = y' := by
  have h₀' : smashPoint x' y' ≠ 0 := h ▸ h₀
  simp only [ne_eq, smashPoint_eq_zero_iff, not_or] at h₀ h₀'
  rw [smashPoint, smashPoint, dif_neg h₀.1, dif_neg h₀.2, dif_neg h₀'.1, dif_neg h₀'.2] at h
  obtain ⟨hx, hy⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.succ_injective _ h))
  exact ⟨Fin.pred_inj.1 hx, Fin.pred_inj.1 hy⟩

/-- Every point comes from a pair. -/
theorem smashPoint_surjective (z : Fin (a * b + 1)) :
    ∃ (x : Fin (a + 1)) (y : Fin (b + 1)), smashPoint x y = z := by
  cases z using Fin.cases with
  | zero => exact ⟨0, 0, smashPoint_zero_left 0⟩
  | succ z =>
    exact ⟨(finProdFinEquiv.symm z).1.succ, (finProdFinEquiv.symm z).2.succ, by
      rw [smashPoint_succ, Prod.mk.eta, Equiv.apply_symm_apply]⟩

/-- The smash product of pointed maps acts on pairs entry by entry. -/
theorem smash_map_smashPoint (f : @Quiver.Hom SegalGamma _ a a')
    (g : @Quiver.Hom SegalGamma _ b b') (x : Fin (a + 1)) (y : Fin (b + 1)) :
    (SegalGamma.smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ))) (f, g)).hom.toFun
        (smashPoint x y) = smashPoint (f.hom.toFun x) (g.hom.toFun y) := by
  let F := SegalGamma.smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ))) (f, g)
  have hF : F.hom.toFun 0 = 0 := F.hom.map_point
  have hf : f.hom.toFun 0 = 0 := f.hom.map_point
  have hg : g.hom.toFun 0 = 0 := g.hom.map_point
  cases x using Fin.cases with
  | zero =>
    exact (congrArg F.hom.toFun (smashPoint_zero_left y)).trans (hF.trans
      ((congrArg (smashPoint · _) hf).trans (smashPoint_zero_left _)).symm)
  | succ x =>
    cases y using Fin.cases with
    | zero =>
      exact (congrArg F.hom.toFun (smashPoint_zero_right x.succ)).trans (hF.trans
        ((congrArg (smashPoint _) hg).trans (smashPoint_zero_right _)).symm)
    | succ y =>
      refine (congrArg F.hom.toFun (smashPoint_succ x y)).trans
        ((SegalGamma.smash_map_hom_toFun_succ f g x y).trans ?_)
      obtain hx | ⟨x', hx⟩ := Fin.eq_zero_or_eq_succ (f.hom.toFun x.succ)
      · rw [FinPtd.ofGamma_map_apply_of_eq_zero f x hx, hx, smashPoint_zero_left]
        rfl
      · rw [FinPtd.ofGamma_map_apply_of_eq_succ f x x' hx, hx]
        obtain hy | ⟨y', hy⟩ := Fin.eq_zero_or_eq_succ (g.hom.toFun y.succ)
        · rw [FinPtd.ofGamma_map_apply_of_eq_zero g y hy, hy, smashPoint_zero_right]
          rfl
        · rw [FinPtd.ofGamma_map_apply_of_eq_succ g y y' hy, hy, smashPoint_succ]
          rfl

/-- A constant map covers no step. -/
theorem cutIndex_of_forall_eq {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (v : Fin (m + 1))
    (h : ∀ i, f i = v) (j : Fin (m + 1)) : cutIndex f j = 0 := by
  by_cases hj : v < j
  · have e : (Finset.univ.filter fun i => f i < j) = Finset.univ :=
      Finset.filter_eq_self.2 fun i _ => (h i).symm ▸ hj
    apply Fin.ext
    simp [cutIndex, e]
  · have e : (Finset.univ.filter fun i => f i < j) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun {i} _ => (h i).symm ▸ hj
    apply Fin.ext
    simp [cutIndex, e]

/-- A map into `⦋1⦌` covers no step only when it is constant. -/
theorem exists_forall_eq_of_cutIndex_eq_zero (f : Fin (l + 1) →o Fin 2) (h : cutIndex f 1 = 0) :
    ∃ v, ∀ i, f i = v := by
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun i => f i < 1).card with hc | hc
  · refine ⟨1, fun i => ?_⟩
    have := (lt_iff_val_lt_card f 1 i).1
    rw [hc] at this
    exact le_antisymm (Fin.le_last _) (not_lt.1 fun hi => Nat.not_lt_zero _ (this hi))
  · refine ⟨0, fun i => ?_⟩
    have hle : (Finset.univ.filter fun i => f i < 1).card ≤ l + 1 := by
      simpa using Finset.card_filter_le Finset.univ fun i => f i < 1
    have hv := congrArg Fin.val h
    simp only [cutIndex, Fin.val_ofNat, Fin.val_zero] at hv
    have hall : (Finset.univ.filter fun i => f i < 1).card = l + 1 :=
      le_antisymm hle (Nat.le_of_dvd hc (Nat.dvd_of_mod_eq_zero hv))
    have hi := (lt_iff_val_lt_card f 1 i).2 (hall.symm ▸ i.isLt)
    rw [Fin.lt_def, Fin.val_one] at hi
    exact Fin.ext (by simpa using hi)

/-- Every step is covered by a map into `⦋1⦌`. -/
theorem exists_cutIndex_eq (g : Fin (l + 1)) :
    ∃ f : Fin (l + 1) →o Fin 2, cutIndex f 1 = g := by
  refine ⟨⟨fun i => if i < g then 0 else 1, fun i j hij => ?_⟩, ?_⟩
  · dsimp only
    split_ifs with h₁ h₂ <;> simp_all
    exact absurd (hij.trans_lt ‹j < g›) (not_lt.2 h₁)
  · have e : (Finset.univ.filter fun i : Fin (l + 1) =>
        (if i < g then (0 : Fin 2) else 1) < 1) = Finset.Iio g := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      split_ifs with h <;> simp [h]
    apply Fin.ext
    show (Finset.univ.filter fun i : Fin (l + 1) =>
      (if i < g then (0 : Fin 2) else 1) < 1).card % (l + 1) = g.val
    rw [e, Fin.card_Iio, Nat.mod_eq_of_lt g.isLt]

end CobordismSingularities.Looping
