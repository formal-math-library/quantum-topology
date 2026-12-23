import Canon.DefectTQFT.AGS.MappingClassAction

/-!
# The loops around the punctures in the free group

In the free group on the loops of the standard graph the loops around two punctures are not
conjugate to powers of one element, and they are not conjugate to powers of the element around the
cilium, but for the sphere with one puncture.  An automorphism that fixes the element around the
cilium and carries the loops around the punctures to powers of such loops, up to conjugation,
permutes them.

## Main results

* `DefectTQFT.AGS.eq_zero_of_isConj_zpow`
* `DefectTQFT.AGS.eq_of_isConj_zpow`
* `DefectTQFT.AGS.exists_perm_of_isConj_zpow`
-/

open Function

namespace DefectTQFT.AGS

variable {g m : ℕ}

/-- In a commutative group the element around the cilium is the product of the loops around the
punctures. -/
theorem map_markedBoundaryWord {A : Type*} [CommGroup A] (g : ℕ) : ∀ (m : ℕ)
    (φ : FreeGroup (Fin (2 * g + m)) →* A),
    φ (markedBoundaryWord g m) = ∏ j, φ (FreeGroup.of (Fin.natAdd (2 * g) j))
  | 0, φ => by
    rw [markedBoundaryWord, boundaryWord, map_list_prod, Fintype.prod_empty]
    refine List.prod_eq_one fun x hx => ?_
    simp only [List.mem_map] at hx
    obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := hx
    simp
  | m + 1, φ => by
    rw [markedBoundaryWord, map_mul, Fin.prod_univ_castSucc]
    exact congrArg₂ _ ((map_markedBoundaryWord g m (φ.comp (FreeGroup.map Fin.castSucc))).trans
      (by simp)) rfl

/-- A homomorphism that kills the loops around the punctures. -/
theorem map_markedBoundaryWord_of_eq_one {G : Type*} [Group G] (g : ℕ) : ∀ (m : ℕ)
    (φ : FreeGroup (Fin (2 * g + m)) →* G),
    (∀ j, φ (FreeGroup.of (Fin.natAdd (2 * g) j)) = 1) →
      φ (markedBoundaryWord g m) = φ (FreeGroup.map (Fin.castAdd m) (boundaryWord g))
  | 0, φ, _ => by
    rw [show (Fin.castAdd 0 : Fin (2 * g) → Fin (2 * g + 0)) = id from rfl, FreeGroup.map.id]
    rfl
  | m + 1, φ, h => by
    rw [markedBoundaryWord, map_mul]
    have h1 := map_markedBoundaryWord_of_eq_one g m (φ.comp (FreeGroup.map Fin.castSucc))
      fun j => by simpa using h j.castSucc
    simp only [MonoidHom.comp_apply, FreeGroup.map.comp] at h1
    rw [h1, show φ (FreeGroup.of (Fin.last (2 * g + m))) = 1 from h (Fin.last m), mul_one]
    rfl

/-- The number of turns around the puncture `i`. -/
def turns (g : ℕ) {m : ℕ} (i : Fin m) : FreeGroup (Fin (2 * g + m)) →* Multiplicative ℤ :=
  FreeGroup.lift fun x => if x = Fin.natAdd (2 * g) i then Multiplicative.ofAdd 1 else 1

theorem turns_of (i j : Fin m) : turns g i (FreeGroup.of (Fin.natAdd (2 * g) j)) =
    if j = i then Multiplicative.ofAdd 1 else 1 := by
  simp [turns]

theorem turns_markedBoundaryWord (i : Fin m) :
    turns g i (markedBoundaryWord g m) = Multiplicative.ofAdd 1 := by
  simp [map_markedBoundaryWord, turns_of]

theorem turns_of_isConj_zpow {x u : FreeGroup (Fin (2 * g + m))} {k : ℤ} (h : IsConj x (u ^ k))
    (i : Fin m) : (turns g i x).toAdd = k * (turns g i u).toAdd := by
  rw [isConj_iff_eq.1 ((turns g i).map_isConj h), map_zpow, toAdd_zpow, smul_eq_mul]

/-- The loops around two punctures are not conjugate to powers of one element. -/
theorem eq_of_isConj_zpow {i j : Fin m} {u : FreeGroup (Fin (2 * g + m))} {k l : ℤ}
    (hi : IsConj (FreeGroup.of (Fin.natAdd (2 * g) i)) (u ^ k))
    (hj : IsConj (FreeGroup.of (Fin.natAdd (2 * g) j)) (u ^ l)) : i = j := by
  by_contra hij
  have h1 := turns_of_isConj_zpow hi i
  have h2 := turns_of_isConj_zpow hi j
  have h3 := turns_of_isConj_zpow hj j
  rw [turns_of, if_pos rfl, toAdd_ofAdd] at h1 h3
  rw [turns_of, if_neg hij, toAdd_one] at h2
  rcases mul_eq_zero.1 h2.symm with h | h
  · simp [h] at h1
  · simp [h] at h3

/-- Only on the sphere with one puncture is the loop around a puncture conjugate to a power of the
element around the cilium. -/
theorem eq_zero_of_isConj_zpow {j : Fin m} {k : ℤ}
    (h : IsConj (FreeGroup.of (Fin.natAdd (2 * g) j)) (markedBoundaryWord g m ^ k)) :
    g = 0 ∧ m = 1 := by
  have hk : k = 1 := by
    have := turns_of_isConj_zpow h j
    rw [turns_of, if_pos rfl, turns_markedBoundaryWord, toAdd_ofAdd, mul_one] at this
    exact this.symm
  subst hk
  constructor
  · by_contra hg
    obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
    let φ : FreeGroup (Fin (2 * (g + 1) + m)) →* Equiv.Perm (Fin 3) := FreeGroup.lift fun x =>
      if x.val = 0 then Equiv.swap 0 1 else if x.val = 1 then Equiv.swap 1 2 else 1
    have h1 (j : Fin m) : φ (FreeGroup.of (Fin.natAdd (2 * (g + 1)) j)) = 1 := by
      rw [FreeGroup.lift_apply_of, if_neg, if_neg] <;> rw [Fin.val_natAdd] <;> omega
    have h3 (v : ℕ) (hv : v < 2 * (g + 1)) : φ (FreeGroup.map (Fin.castAdd m)
        (FreeGroup.of ⟨v, hv⟩)) = if v = 0 then Equiv.swap 0 1 else if v = 1 then Equiv.swap 1 2
          else 1 := by
      rw [FreeGroup.map.of, FreeGroup.lift_apply_of]
      rfl
    have h2 := φ.map_isConj h
    rw [h1, zpow_one, map_markedBoundaryWord_of_eq_one _ _ _ h1, isConj_one_right, boundaryWord,
      List.finRange_succ, List.map_cons, List.prod_cons, map_mul, map_mul, map_list_prod,
      map_list_prod, List.prod_eq_one (l := List.map φ _)] at h2
    · simp only [map_mul, map_inv, h3, Fin.val_zero] at h2
      exact absurd h2 (by decide)
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨_, ⟨_, ⟨_, ⟨i, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
      simp only [map_mul, map_inv, h3, Fin.val_succ]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  · by_contra hm
    have := Fin.nontrivial_iff_two_le.2 (by have := j.pos; omega : 2 ≤ m)
    obtain ⟨i, hi⟩ := exists_ne j
    have := turns_of_isConj_zpow h i
    rw [turns_of, if_neg hi.symm, turns_markedBoundaryWord] at this
    simp at this

/-- **The loops around the punctures are permuted** up to conjugation. -/
theorem exists_perm_of_isConj_zpow {τ : MulAut (FreeGroup (Fin (2 * g + m)))}
    (hτ : τ (markedBoundaryWord g m) = markedBoundaryWord g m)
    (h : ∀ j : Fin m, ∃ (i : Fin m) (u : FreeGroup (Fin (2 * g + m))) (k l : ℤ),
      IsConj (τ (FreeGroup.of (Fin.natAdd (2 * g) j))) (u ^ k) ∧
        IsConj (FreeGroup.of (Fin.natAdd (2 * g) i)) (u ^ l)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j, IsConj (τ (FreeGroup.of (Fin.natAdd (2 * g) j)))
      (FreeGroup.of (Fin.natAdd (2 * g) (σ j))) := by
  choose s u k l hk hl using h
  have hn (j : Fin m) : IsConj (τ (FreeGroup.of (Fin.natAdd (2 * g) j)))
      (FreeGroup.of (Fin.natAdd (2 * g) (s j)) ^ (l j * k j)) := by
    have h1 := turns_of_isConj_zpow (hl j) (s j)
    rw [turns_of, if_pos rfl, toAdd_ofAdd] at h1
    have h2 : l j * l j = 1 := Int.isUnit_mul_self (IsUnit.of_mul_eq_one _ h1.symm)
    obtain ⟨c, hc⟩ := isConj_iff.1 (hl j)
    have h3 : u j ^ k j = c * FreeGroup.of (Fin.natAdd (2 * g) (s j)) ^ (l j * k j) * c⁻¹ := by
      rw [← conj_zpow, hc, ← zpow_mul, ← mul_assoc, h2, one_mul]
    exact (hk j).trans (h3 ▸ (isConj_iff.2 ⟨c, rfl⟩).symm)
  have hsum (i : Fin m) : ∏ j, (if s j = i then Multiplicative.ofAdd (l j * k j) else 1) =
      Multiplicative.ofAdd 1 := by
    refine (Finset.prod_congr rfl fun j _ => ?_).trans ((map_markedBoundaryWord g m
      ((turns g i).comp τ.toMonoidHom)).symm.trans ((congrArg (turns g i) hτ).trans
        (turns_markedBoundaryWord i)))
    refine Eq.trans ?_ (isConj_iff_eq.1 ((turns g i).map_isConj (hn j))).symm
    rw [map_zpow, turns_of]
    split_ifs
    · rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    · rw [one_zpow]
  have hsurj : Surjective s := fun i => by
    by_contra! hi
    have := hsum i
    rw [Finset.prod_eq_one fun j _ => if_neg (hi j)] at this
    exact absurd this (by decide)
  have hinj := Finite.injective_iff_surjective.2 hsurj
  refine ⟨Equiv.ofBijective s ⟨hinj, hsurj⟩, fun j => ?_⟩
  have := hsum (s j)
  simp only [hinj.eq_iff, Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
  have h := hn j
  rwa [Multiplicative.ofAdd.injective this, zpow_one] at h

end DefectTQFT.AGS
