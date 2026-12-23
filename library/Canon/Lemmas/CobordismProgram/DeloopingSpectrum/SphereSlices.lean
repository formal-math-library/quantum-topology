import Canon.Lemmas.CobordismProgram.Assembly.SphereCoordinates

/-!
# The slices of the simplicial spheres

The inclusion of the slice at a simplex `e` of the interval carries an element `a` of `S^n` to the
base point of `S^(n+1)` exactly when `a` is the base point or `e` lies in the boundary, and away
from these the slice and the element are determined by the image: as every element lies in a
slice, `S^(n+1)` is the smash product of `S^n` with `Δ[1]/∂Δ[1]`.

## Main results

* `CobordismProgram.sliceMap_eq_zero_iff`: what a slice collapses.
* `CobordismProgram.eq_of_sliceMap_eq`: the slices are apart outside the collapsed part.
* `CobordismProgram.existsUnique_sliceMap_eq`: every element of `S^(n+1)` other than the base
  point lies in exactly one slice, once.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismProgram

open Assembly (indexPair indexPair_eq_zero_iff indexPair_sliceMap)

variable {n : ℕ} {k : SimplexCategoryᵒᵖ}

/-- The step of a simplex of the interval is the base point exactly on the boundary. -/
theorem cutIndex_eq_zero_iff_mem_boundary (e : (Δ[1] : SSet.{0}).obj k) :
    cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1 = 0 ↔
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k := by
  let f := (SSet.stdSimplex.objEquiv e).toOrderHom
  let c := (Finset.univ.filter fun i => f i < 1).card
  have hc : c ≤ k.unop.len + 1 := by
    simpa [c] using Finset.card_filter_le Finset.univ fun i => f i < 1
  have h0 : 0 < c ↔ ∃ i, f i = 0 := by
    refine ⟨fun h => ⟨0, ?_⟩, ?_⟩
    · exact (Fin.lt_one_iff _).1 ((lt_iff_val_lt_card f 1 0).2 h)
    · rintro ⟨i, hi⟩
      exact (Nat.zero_le _).trans_lt ((lt_iff_val_lt_card f 1 i).1 (hi ▸ Fin.zero_lt_one))
  have h1 : c < k.unop.len + 1 ↔ ∃ i, f i = 1 := by
    refine ⟨fun h => ⟨Fin.last _, ?_⟩, ?_⟩
    · exact Fin.eq_one_of_ne_zero _ fun h' => absurd
        ((lt_iff_val_lt_card f 1 (Fin.last _)).1 ((Fin.lt_one_iff _).2 h'))
        (not_lt.2 (Nat.le_of_lt_succ h))
    · rintro ⟨i, hi⟩
      have : ¬ (i : ℕ) < c := fun h =>
        (hi ▸ (lt_iff_val_lt_card f 1 i).2 h : (1 : Fin 2) < 1).false
      omega
  have hcut : cutIndex f 1 = 0 ↔ c = 0 ∨ c = k.unop.len + 1 := by
    rw [Fin.ext_iff]
    change c % (k.unop.len + 1) = 0 ↔ _
    rcases hc.lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · simp [h]
  change cutIndex f 1 = 0 ↔ ¬ Function.Surjective f
  rw [hcut, Function.Surjective, Fin.forall_fin_two, ← h0, ← h1]
  omega

/-- A slice sends an element to the base point exactly when the element is the base point or the
simplex of the interval lies in the boundary. -/
theorem sliceMap_eq_zero_iff (e : (Δ[1] : SSet.{0}).obj k)
    (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)) :
    (show Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1) from
        (sliceMap n e).hom.toFun a) = 0 ↔
      a = 0 ∨ e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k := by
  rw [← cutIndex_eq_zero_iff_mem_boundary, (indexPair_eq_zero_iff _).1, indexPair_sliceMap]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun ha => h (Or.inl ha)) h

/-- A simplex of the interval outside the boundary is the step at its cut. -/
theorem indexSimplex_cutIndex_eq (e : (Δ[1] : SSet.{0}).obj k)
    (he : e ∉ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k) :
    Assembly.indexSimplex (cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1) = e := by
  let f := (SSet.stdSimplex.objEquiv e).toOrderHom
  have hc : (Finset.univ.filter fun i => f i < 1).card < k.unop.len + 1 := by
    rcases (Nat.lt_or_eq_of_le (show (Finset.univ.filter fun i => f i < 1).card ≤
        k.unop.len + 1 by
      simpa using Finset.card_filter_le Finset.univ fun i => f i < 1)) with h | h
    · exact h
    · refine absurd ((cutIndex_eq_zero_iff_mem_boundary e).1 ?_) he
      apply Fin.ext
      change (Finset.univ.filter fun i => f i < 1).card % (k.unop.len + 1) = 0
      rw [h, Nat.mod_self]
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  change (if cutIndex f 1 ≤ i then (1 : Fin 2) else 0) = f i
  have h := lt_iff_val_lt_card f 1 i
  have hcut : ((cutIndex f 1 : Fin (k.unop.len + 1)) : ℕ) =
      (Finset.univ.filter fun i => f i < 1).card := Nat.mod_eq_of_lt hc
  split_ifs with hi
  · rw [Fin.le_def, hcut] at hi
    exact (Fin.eq_one_of_ne_zero _ fun h' =>
      absurd (h.1 ((Fin.lt_one_iff _).2 h')) (not_lt.2 hi)).symm
  · rw [Fin.le_def, hcut] at hi
    exact ((Fin.lt_one_iff _).1 (h.2 (not_le.1 hi))).symm

/-- Outside the collapsed part the image under a slice determines the element and the slice. -/
theorem eq_of_sliceMap_eq {e e' : (Δ[1] : SSet.{0}).obj k}
    {a a' : Fin ((show ℕ from (sphereIndex n).obj k) + 1)}
    (he : e ∉ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k) (ha : a ≠ 0)
    (h : (sliceMap n e).hom.toFun a = (sliceMap n e').hom.toFun a') : a = a' ∧ e = e' := by
  have hne : ¬ (a' = 0 ∨ e' ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k) := fun h' =>
    ((sliceMap_eq_zero_iff e a).1 (h.trans ((sliceMap_eq_zero_iff e' a').2 h'))).elim ha he
  have hp := congrArg (indexPair (m := (show ℕ from (sphereIndex n).obj k)) (j := k.unop.len)) h
  rw [indexPair_sliceMap, indexPair_sliceMap,
    if_neg (by rw [cutIndex_eq_zero_iff_mem_boundary]; tauto),
    if_neg (by rw [cutIndex_eq_zero_iff_mem_boundary]; exact hne), Prod.ext_iff] at hp
  refine ⟨hp.1, ?_⟩
  have h2 : cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1 =
      cutIndex (SSet.stdSimplex.objEquiv e').toOrderHom 1 := hp.2
  rw [← indexSimplex_cutIndex_eq e he, h2, indexSimplex_cutIndex_eq e' fun h' => hne (Or.inr h')]

/-- The cut of the step at an element of `⟨k⟩` is the element. -/
theorem cutIndex_indexSimplex (b : Fin (k.unop.len + 1)) :
    cutIndex (SSet.stdSimplex.objEquiv (Assembly.indexSimplex b)).toOrderHom 1 = b := by
  have h : (Finset.univ.filter fun i : Fin (k.unop.len + 1) =>
      (SSet.stdSimplex.objEquiv (Assembly.indexSimplex b)).toOrderHom i < 1) = Finset.Iio b := by
    ext i
    change i ∈ Finset.filter (fun i => (if b ≤ i then (1 : Fin 2) else 0) < 1) _ ↔ _
    by_cases hi : b ≤ i <;> simp [hi, not_le.1, not_lt.2]
  apply Fin.ext
  change (Finset.univ.filter _).card % (k.unop.len + 1) = (b : ℕ)
  rw [h, Fin.card_Iio, Nat.mod_eq_of_lt b.isLt]

/-- Every element of `S^(n+1)` other than the base point is the image, under exactly one slice, of
exactly one element of `S^n`: in each degree the non-base part of `S^(n+1)` is the product of
those of `S^n` and of the circle. -/
theorem existsUnique_sliceMap_eq (j : Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1))
    (hj : j ≠ 0) :
    ∃! p : Fin ((show ℕ from (sphereIndex n).obj k) + 1) × (Δ[1] : SSet.{0}).obj k,
      (show Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1) from
        (sliceMap n p.2).hom.toFun p.1) = j := by
  have h₁ : (indexPair j).1 ≠ 0 := fun h => hj ((indexPair_eq_zero_iff j).1.2 h)
  have h₂ : (indexPair j).2 ≠ 0 := fun h => hj ((indexPair_eq_zero_iff j).2.2 h)
  refine ⟨((indexPair j).1, Assembly.indexSimplex (indexPair j).2), ?_, fun p hp => ?_⟩
  · refine Assembly.indexPair_injective ((indexPair_sliceMap n _ _).trans ?_)
    rw [cutIndex_indexSimplex, if_neg (not_or.2 ⟨h₁, h₂⟩)]
  · have hne := mt (sliceMap_eq_zero_iff p.2 p.1).2 fun h => hj (hp.symm.trans h)
    rw [not_or] at hne
    have hp' := congrArg (indexPair (m := (show ℕ from (sphereIndex n).obj k))) hp
    rw [indexPair_sliceMap,
      if_neg (by rw [cutIndex_eq_zero_iff_mem_boundary]; tauto)] at hp'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp'
    refine Prod.ext h1 ((indexSimplex_cutIndex_eq p.2 hne.2).symm.trans ?_)
    exact congrArg Assembly.indexSimplex h2

end CobordismProgram
