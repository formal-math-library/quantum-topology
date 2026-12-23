/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ConjugatorProduct
import Canon.Lemmas.Braid.WordPower

/-!
# The Artin relators of the reversed braid word

The group presented by the generators `x_0, …, x_{n-1}` and the relators `x_k⁻¹ * w(x_k)` of a
braid word `w` is the group of the closed braid of `w`. Reading the word backwards (the letters
in the opposite order, not inverted) gives an isomorphic group, and the isomorphism carries every
generator to a conjugate of the inverse of the same generator.

The isomorphism is induced by the involution `Braid.prefixFlip` of the free group that maps
`x_p` to `P_p * x_p⁻¹ * P_p⁻¹`, where `P_p = x_0 * ⋯ * x_{p-1}`: it conjugates the automorphism
of a letter to its inverse, hence the automorphism of the reversed word to the inverse of the
automorphism of the word.

## Main results

* `Braid.prefixFlip_prefixFlip`: the map `x_p ↦ P_p * x_p⁻¹ * P_p⁻¹` is an involution.
* `Braid.prefixFlip_artinWordEquiv_reverse`: it intertwines the automorphism of the reversed word
  and the inverse of the automorphism of the word.
* `Braid.exists_mulEquiv_presentedGroup_reverse`: the isomorphism between the groups presented by
  the Artin relators of the reversed word and of the word.
-/

namespace Braid

variable {n : ℕ}

/-- The product `x_0 * ⋯ * x_{k-1}` of the first `k` generators of the free group on
`x_0, …, x_{n-1}`; the product of all of them when `k ≥ n`. -/
def initialProd (n : ℕ) : ℕ → FreeGroup (Fin n)
  | 0 => 1
  | k + 1 => initialProd n k * if h : k < n then FreeGroup.of ⟨k, h⟩ else 1

/-- The empty product of generators. -/
@[simp]
theorem initialProd_zero : initialProd n 0 = 1 :=
  rfl

/-- The product of the first `k + 1` generators, when there is a generator `x_k`. -/
theorem initialProd_succ_of_lt {k : ℕ} (h : k < n) :
    initialProd n (k + 1) = initialProd n k * FreeGroup.of ⟨k, h⟩ := by
  rw [initialProd, dif_pos h]

/-- The product of the first `k + 1` generators, when there is no generator `x_k`. -/
theorem initialProd_succ_of_le {k : ℕ} (h : n ≤ k) : initialProd n (k + 1) = initialProd n k := by
  rw [initialProd, dif_neg (not_lt.2 h), mul_one]

/-- The product of the generators up to `x_p`. -/
theorem initialProd_succ_val (p : Fin n) :
    initialProd n (p.val + 1) = initialProd n p.val * FreeGroup.of p :=
  initialProd_succ_of_lt p.isLt

/-- The endomorphism of the free group on `x_0, …, x_{n-1}` that maps `x_p` to
`P_p * x_p⁻¹ * P_p⁻¹`, where `P_p = x_0 * ⋯ * x_{p-1}`. -/
def prefixFlip (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun p : Fin n =>
    initialProd n p.val * (FreeGroup.of p)⁻¹ * (initialProd n p.val)⁻¹

/-- The value of `prefixFlip` on a generator. -/
@[simp]
theorem prefixFlip_of (p : Fin n) :
    prefixFlip n (FreeGroup.of p) =
      initialProd n p.val * (FreeGroup.of p)⁻¹ * (initialProd n p.val)⁻¹ := by
  simp [prefixFlip]

/-- The map `prefixFlip` inverts the products `x_0 * ⋯ * x_{k-1}`. -/
theorem prefixFlip_initialProd (k : ℕ) :
    prefixFlip n (initialProd n k) = (initialProd n k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : k < n
    · rw [initialProd_succ_of_lt h, map_mul, ih, prefixFlip_of]
      group
    · rw [initialProd_succ_of_le (not_lt.1 h), ih]

/-- The map `prefixFlip` is an involution. -/
theorem prefixFlip_prefixFlip (g : FreeGroup (Fin n)) : prefixFlip n (prefixFlip n g) = g := by
  have h : (prefixFlip n).comp (prefixFlip n) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun p => ?_
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, prefixFlip_of, map_mul, map_mul, map_inv,
      map_inv, prefixFlip_initialProd, prefixFlip_of]
    group
  exact DFunLike.congr_fun h g

/-- The inverse Artin endomorphism of two neighbouring generators `x_a`, `x_{a+1}` fixes the
products `x_0 * ⋯ * x_{k-1}` that contain both of them or none. -/
theorem artinInvHom_initialProd {a b : Fin n} (hb : b.val = a.val + 1) {k : ℕ}
    (hk : k ≤ a.val ∨ a.val + 2 ≤ k) :
    FreeGroup.artinInvHom a b (initialProd n k) = initialProd n k := by
  have hab : a ≠ b := fun h => by simp [h] at hb
  have h1 : ∀ k, k ≤ a.val → FreeGroup.artinInvHom a b (initialProd n k) = initialProd n k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkn : k < n := by have := a.isLt; omega
      rw [initialProd_succ_of_lt hkn, map_mul, ih (by omega),
        FreeGroup.artinInvHom_of_ne (fun h => by simp [← h] at hk)
          (fun h => by simp [← h] at hb; omega)]
  have h2 : FreeGroup.artinInvHom a b (initialProd n (a.val + 2)) = initialProd n (a.val + 2) := by
    have e : initialProd n (a.val + 2) = initialProd n a.val * FreeGroup.of a * FreeGroup.of b := by
      have hbn : a.val + 1 < n := by have := b.isLt; omega
      rw [initialProd_succ_of_lt hbn, initialProd_succ_val]
      congr 2
      exact Fin.ext hb.symm
    rw [e, map_mul, map_mul, h1 _ le_rfl, FreeGroup.artinInvHom_of_left,
      FreeGroup.artinInvHom_of_right hab]
    group
  rcases hk with hk | hk
  · exact h1 k hk
  · induction k, hk using Nat.le_induction with
    | base => exact h2
    | succ k hk ih =>
      by_cases hkn : k < n
      · rw [initialProd_succ_of_lt hkn, map_mul, ih,
          FreeGroup.artinInvHom_of_ne (fun h => by simp [← h] at hk)
            (fun h => by simp [← h] at hb; omega)]
      · rw [initialProd_succ_of_le (not_lt.1 hkn), ih]

/-- The map `prefixFlip` conjugates the Artin endomorphism of two neighbouring generators to
its inverse. -/
theorem prefixFlip_artinHom {a b : Fin n} (hb : b.val = a.val + 1) (g : FreeGroup (Fin n)) :
    prefixFlip n (FreeGroup.artinHom a b g) = FreeGroup.artinInvHom a b (prefixFlip n g) := by
  have hab : a ≠ b := fun h => by simp [h] at hb
  have hPb : initialProd n b.val = initialProd n a.val * FreeGroup.of a := by
    rw [hb, initialProd_succ_val]
  have h : (prefixFlip n).comp (FreeGroup.artinHom a b) =
      (FreeGroup.artinInvHom a b).comp (prefixFlip n) := by
    refine FreeGroup.ext_hom _ _ fun p => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    by_cases hpa : p = a
    · subst hpa
      rw [FreeGroup.artinHom_of_left, map_mul, map_mul, map_inv, prefixFlip_of, prefixFlip_of,
        hPb, map_mul, map_mul, map_inv, map_inv, artinInvHom_initialProd hb (Or.inl le_rfl),
        FreeGroup.artinInvHom_of_left]
      group
    · by_cases hpb : p = b
      · subst hpb
        rw [FreeGroup.artinHom_of_right hab, prefixFlip_of, prefixFlip_of, hPb, map_mul, map_mul,
          map_mul, map_inv, map_inv, map_mul, artinInvHom_initialProd hb (Or.inl le_rfl),
          FreeGroup.artinInvHom_of_left, FreeGroup.artinInvHom_of_right hab]
        group
      · have hk : p.val ≤ a.val ∨ a.val + 2 ≤ p.val := by
          have h1 : p.val ≠ a.val := fun h => hpa (Fin.ext h)
          have h2 : p.val ≠ b.val := fun h => hpb (Fin.ext h)
          omega
        rw [FreeGroup.artinHom_of_ne hpa hpb, prefixFlip_of, map_mul, map_mul, map_inv, map_inv,
          artinInvHom_initialProd hb hk, FreeGroup.artinInvHom_of_ne hpa hpb]
  exact DFunLike.congr_fun h g

/-- The map `prefixFlip` conjugates the inverse Artin endomorphism of two neighbouring
generators to the Artin endomorphism. -/
theorem prefixFlip_artinInvHom {a b : Fin n} (hb : b.val = a.val + 1) (g : FreeGroup (Fin n)) :
    prefixFlip n (FreeGroup.artinInvHom a b g) = FreeGroup.artinHom a b (prefixFlip n g) := by
  have hab : a ≠ b := fun h => by simp [h] at hb
  apply FreeGroup.artinInvHom_injective hab
  rw [← prefixFlip_artinHom hb]
  have h1 := DFunLike.congr_fun (FreeGroup.artinHom_comp_artinInvHom hab) g
  have h2 := DFunLike.congr_fun (FreeGroup.artinInvHom_comp_artinHom hab) (prefixFlip n g)
  rw [MonoidHom.comp_apply, MonoidHom.id_apply] at h1 h2
  rw [h1, h2]

/-- The map `prefixFlip` conjugates the automorphism of a letter to its inverse. -/
theorem prefixFlip_artinLetterEquiv (a : Fin (n - 1) × Bool) (g : FreeGroup (Fin n)) :
    prefixFlip n (artinLetterEquiv a g) = (artinLetterEquiv a).symm (prefixFlip n g) := by
  obtain ⟨i, b⟩ := a
  cases b
  · exact prefixFlip_artinInvHom (n := n) (a := ⟨i.val, by have := i.isLt; omega⟩)
      (b := ⟨i.val + 1, by have := i.isLt; omega⟩) rfl g
  · exact prefixFlip_artinHom (n := n) (a := ⟨i.val, by have := i.isLt; omega⟩)
      (b := ⟨i.val + 1, by have := i.isLt; omega⟩) rfl g

/-- The map `prefixFlip` intertwines the automorphism of the reversed word and the inverse of
the automorphism of the word. -/
theorem prefixFlip_artinWordEquiv_reverse (w : List (Fin (n - 1) × Bool))
    (g : FreeGroup (Fin n)) :
    prefixFlip n (artinWordEquiv w.reverse g) = (artinWordEquiv w).symm (prefixFlip n g) := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, artinWordEquiv_append, artinWordEquiv_cons, artinWordEquiv_nil,
      prefixFlip_artinLetterEquiv, ih]
    rfl

/-- The map `prefixFlip` intertwines the automorphism of a word and the inverse of the
automorphism of the reversed word. -/
theorem prefixFlip_artinWordEquiv (w : List (Fin (n - 1) × Bool)) (g : FreeGroup (Fin n)) :
    prefixFlip n (artinWordEquiv w g) = (artinWordEquiv w.reverse).symm (prefixFlip n g) := by
  have h := prefixFlip_artinWordEquiv_reverse w.reverse g
  rwa [List.reverse_reverse] at h

/-- In the group presented by the Artin relators of a braid word `w`, the class of a word of the
free group is not changed by the inverse of the automorphism of `w`. -/
theorem mk_artinWordEquiv_symm (w : List (Fin (n - 1) × Bool)) (g : FreeGroup (Fin n)) :
    PresentedGroup.mk (Set.range (artinRelator w)) ((artinWordEquiv w).symm g) =
      PresentedGroup.mk (Set.range (artinRelator w)) g := by
  rw [← mk_artinWordEquiv w ((artinWordEquiv w).symm g), MulEquiv.apply_symm_apply]

/-- If `prefixFlip` intertwines the automorphism of `w'` and the inverse of the automorphism of
`w`, then it maps the Artin relators of `w'` to relations of the group presented by the Artin
relators of `w`. -/
theorem lift_mk_prefixFlip_eq_one (w w' : List (Fin (n - 1) × Bool))
    (h : ∀ g, prefixFlip n (artinWordEquiv w' g) = (artinWordEquiv w).symm (prefixFlip n g)) :
    ∀ r ∈ Set.range (artinRelator w'),
      FreeGroup.lift (fun p : Fin n => PresentedGroup.mk (Set.range (artinRelator w))
        (prefixFlip n (FreeGroup.of p))) r = 1 := by
  have hl : FreeGroup.lift (fun p : Fin n => PresentedGroup.mk (Set.range (artinRelator w))
        (prefixFlip n (FreeGroup.of p))) =
      (PresentedGroup.mk (Set.range (artinRelator w))).comp (prefixFlip n) :=
    FreeGroup.ext_hom _ _ fun p => by
      rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply]
  rintro _ ⟨k, rfl⟩
  rw [hl, MonoidHom.comp_apply, artinRelator, map_mul, map_inv, map_mul, map_inv, h,
    mk_artinWordEquiv_symm, inv_mul_cancel]

/-- The homomorphism induced by `prefixFlip` from the group presented by the Artin relators of
`w'` to the group presented by those of `w`, when `prefixFlip` intertwines the automorphism of
`w'` and the inverse of the automorphism of `w`. -/
def prefixFlipHom (w w' : List (Fin (n - 1) × Bool))
    (h : ∀ g, prefixFlip n (artinWordEquiv w' g) = (artinWordEquiv w).symm (prefixFlip n g)) :
    PresentedGroup (Set.range (artinRelator w')) →* PresentedGroup (Set.range (artinRelator w)) :=
  PresentedGroup.toGroup (lift_mk_prefixFlip_eq_one w w' h)

/-- The homomorphism induced by `prefixFlip` on the class of a word of the free group. -/
theorem prefixFlipHom_mk (w w' : List (Fin (n - 1) × Bool))
    (h : ∀ g, prefixFlip n (artinWordEquiv w' g) = (artinWordEquiv w).symm (prefixFlip n g))
    (g : FreeGroup (Fin n)) :
    prefixFlipHom w w' h (PresentedGroup.mk (Set.range (artinRelator w')) g) =
      PresentedGroup.mk (Set.range (artinRelator w)) (prefixFlip n g) := by
  have e : (prefixFlipHom w w' h).comp (PresentedGroup.mk (Set.range (artinRelator w'))) =
      (PresentedGroup.mk (Set.range (artinRelator w))).comp (prefixFlip n) :=
    FreeGroup.ext_hom _ _ fun p => PresentedGroup.toGroup.of (lift_mk_prefixFlip_eq_one w w' h)
  exact DFunLike.congr_fun e g

/-- The homomorphisms induced by `prefixFlip` in the two directions are inverse to each other. -/
theorem prefixFlipHom_prefixFlipHom (w w' : List (Fin (n - 1) × Bool))
    (h : ∀ g, prefixFlip n (artinWordEquiv w' g) = (artinWordEquiv w).symm (prefixFlip n g))
    (h' : ∀ g, prefixFlip n (artinWordEquiv w g) = (artinWordEquiv w').symm (prefixFlip n g))
    (x : PresentedGroup (Set.range (artinRelator w))) :
    prefixFlipHom w w' h (prefixFlipHom w' w h' x) = x := by
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [prefixFlipHom_mk, prefixFlipHom_mk, prefixFlip_prefixFlip]

/-- **The group of the reversed word.**  The group presented by the Artin relators of the
reversed word is isomorphic to the group presented by the Artin relators of the word, by an
isomorphism that carries every generator to a conjugate of the inverse of the same generator. -/
theorem exists_mulEquiv_presentedGroup_reverse {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ E : PresentedGroup (Set.range (Braid.artinRelator w.reverse)) ≃*
        PresentedGroup (Set.range (Braid.artinRelator w)),
      ∀ p : Fin n, ∃ g : PresentedGroup (Set.range (Braid.artinRelator w)),
        E (PresentedGroup.of p) = g * (PresentedGroup.of p)⁻¹ * g⁻¹ := by
  refine ⟨
    { toFun := prefixFlipHom w w.reverse (prefixFlip_artinWordEquiv_reverse w)
      invFun := prefixFlipHom w.reverse w (prefixFlip_artinWordEquiv w)
      left_inv := fun x => prefixFlipHom_prefixFlipHom w.reverse w (prefixFlip_artinWordEquiv w)
        (prefixFlip_artinWordEquiv_reverse w) x
      right_inv := fun x => prefixFlipHom_prefixFlipHom w w.reverse
        (prefixFlip_artinWordEquiv_reverse w) (prefixFlip_artinWordEquiv w) x
      map_mul' := map_mul _ },
    fun p => ⟨PresentedGroup.mk _ (initialProd n p.val), ?_⟩⟩
  have e := prefixFlipHom_mk w w.reverse (prefixFlip_artinWordEquiv_reverse w) (FreeGroup.of p)
  rw [prefixFlip_of, map_mul, map_mul, map_inv, map_inv] at e
  exact e

end Braid
