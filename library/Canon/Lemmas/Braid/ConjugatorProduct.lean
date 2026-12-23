/-
The conjugators of a braid word and their product along a cycle of strands.
-/
import Canon.Lemmas.Burau.Fox
import Canon.Lemmas.GroupTheory.FreeGroup.GeneratorCentraliser
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Mathlib.GroupTheory.PresentedGroup

/-!
# Conjugators of a braid word and their product along the strands

A braid word `w` on `n` strands acts on the free group on `x_0, …, x_{n-1}` and sends every
generator `x_k` to a conjugate `U_k * x_{σ k} * U_k⁻¹` of the generator of the point `σ k` at
which the strand from `k` ends. If the strand from `k` returns to `k` after `N` turns, the
`N`-th power of the automorphism sends `x_k` to a conjugate of itself, and the centraliser of a
generator of a free group is cyclic: so in the group presented by the Artin relators
`x_k⁻¹ * w(x_k)` every conjugator of `x_k` to its image under that power is the product
`U_k * U_{σ k} * ⋯` of the conjugators along the strand, up to a power of `x_k`. This is the
algebra behind the longitude of a closed braid: the meridian is `x_k`, and the longitude is the
product of the conjugators corrected by a power of the meridian, which the exponent sum fixes.

## Main statements

* `FreeGroup.exists_eq_mul_zpow_of_conj_eq`: two elements that conjugate a generator to the same
  element differ by a power of the generator.
* `SemiconjBy.list_prod_map_iterate`, `Commute.list_prod_map_iterate`: products along the orbit
  of a map `σ`, for elements with `u k * g (σ k) = g k * u k`.
* `Braid.artinExponentSum`: the exponent sum on the group presented by the Artin relators.
* `Braid.zpowers_abelianization_of_eq_top`: if the strands form one cycle, a generator generates
  the abelianisation of the presented group.
* `Braid.exists_zpow_mul_mk_prod_eq_of_iterate`: a conjugator of `x_k` to its image under the
  power of the automorphism that brings the strand back is the product of the conjugators up to
  a power of `x_k`.
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- Two elements of a free group that conjugate a generator `x` to the same element differ by a
power of `x` on the right. -/
theorem exists_eq_mul_zpow_of_conj_eq {A U : FreeGroup α} {x : α}
    (h : A * of x * A⁻¹ = U * of x * U⁻¹) : ∃ j : ℤ, A = U * of x ^ j := by
  have hc : Commute (U⁻¹ * A) (of x) := by
    have h1 : A * of x = U * of x * U⁻¹ * A := by
      rw [← h, inv_mul_cancel_right]
    change U⁻¹ * A * of x = of x * (U⁻¹ * A)
    rw [mul_assoc, h1]
    group
  obtain ⟨j, hj⟩ := exists_zpow_eq_of_commute_of hc
  exact ⟨j, by rw [← hj, mul_inv_cancel_left]⟩

end FreeGroup

section Orbit

variable {G ι : Type*}

/-- The product of `N + 1` factors along the orbit of `k` under `σ` is the first factor times the
product of `N` factors along the orbit of `σ k`. -/
theorem List.prod_map_iterate_succ [Monoid G] (u : ι → G) (σ : ι → ι) (k : ι) (N : ℕ) :
    ((List.range (N + 1)).map fun i => u (σ^[i] k)).prod =
      u k * ((List.range N).map fun i => u (σ^[i] (σ k))).prod := by
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  rfl

/-- If `u k * g (σ k) = g k * u k` for all `k`, then the product of the `u`'s along `N` steps of
the orbit of `k` under `σ` moves `g (σ^[N] k)` to `g k`. -/
theorem SemiconjBy.list_prod_map_iterate [Monoid G] {g u : ι → G} {σ : ι → ι}
    (h : ∀ k, SemiconjBy (u k) (g (σ k)) (g k)) (k : ι) (N : ℕ) :
    SemiconjBy ((List.range N).map fun i => u (σ^[i] k)).prod (g (σ^[N] k)) (g k) := by
  induction N generalizing k with
  | zero => exact SemiconjBy.one_left _
  | succ N ih =>
    rw [List.prod_map_iterate_succ, Function.iterate_succ_apply]
    exact (h k).mul_left (ih (σ k))

/-- If `u k * g (σ k) = g k * u k` for all `k` and `k` returns to itself after `N` steps of `σ`,
then `g k` commutes with the product of the `u`'s along these `N` steps. -/
theorem Commute.list_prod_map_iterate [Monoid G] {g u : ι → G} {σ : ι → ι}
    (h : ∀ k, SemiconjBy (u k) (g (σ k)) (g k)) {k : ι} {N : ℕ} (hN : σ^[N] k = k) :
    Commute ((List.range N).map fun i => u (σ^[i] k)).prod (g k) := by
  have h1 := SemiconjBy.list_prod_map_iterate h k N
  rw [hN] at h1
  exact h1

end Orbit

namespace Braid

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- In the group presented by the Artin relators of a braid word `w`, the class of the word
`w(x_k)` is the generator `x_k`. -/
theorem mk_artinWordEquiv_of (k : Fin n) :
    PresentedGroup.mk (Set.range (artinRelator w)) (artinWordEquiv w (FreeGroup.of k)) =
      PresentedGroup.of k := by
  have h : PresentedGroup.mk (Set.range (artinRelator w)) (artinRelator w k) = 1 :=
    PresentedGroup.one_of_mem ⟨k, rfl⟩
  rw [artinRelator, map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm

/-- The exponent sum on the group presented by the Artin relators of a braid word: the
homomorphism to the integers that sends every generator to `1`. It exists because the
automorphism of the word does not change the exponent sum of a word of the free group. -/
def artinExponentSum : PresentedGroup (Set.range (artinRelator w)) →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro _ ⟨k, rfl⟩
    rw [artinRelator, map_mul, map_inv, lift_const_artinWordEquiv, inv_mul_cancel])

/-- The exponent sum of a generator is `1`. -/
@[simp]
theorem artinExponentSum_of (k : Fin n) :
    artinExponentSum w (PresentedGroup.of k) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of _

/-- A homomorphism from the group presented by the Artin relators of a braid word to a
commutative group takes the same value on all generators of one cycle of strands. -/
theorem apply_of_eq_of_sameCycle {A : Type*} [CommGroup A]
    (χ : PresentedGroup (Set.range (artinRelator w)) →* A) {k j : Fin n}
    (h : (strandPerm w).SameCycle k j) : χ (PresentedGroup.of j) = χ (PresentedGroup.of k) := by
  have h1 : ∀ l : Fin n, χ (PresentedGroup.of (strandPerm w l)) = χ (PresentedGroup.of l) :=
    fun l => Burau.apply_of_eq_of_artinRelator w (χ.comp (PresentedGroup.mk _))
      (fun l => by
        rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_range_self l), map_one]) l
  have h2 : ∀ l : Fin n, χ (PresentedGroup.of ((strandPerm w)⁻¹ l)) = χ (PresentedGroup.of l) :=
    fun l => by
      have h3 : strandPerm w ((strandPerm w)⁻¹ l) = l := (strandPerm w).apply_symm_apply l
      rw [← h1 ((strandPerm w)⁻¹ l), h3]
  obtain ⟨i, rfl⟩ := h
  induction i with
  | zero => rw [zpow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h1]
    exact ih
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, h2]
    exact ih

/-- If the strands of a braid word form one cycle, the class of a generator generates the
abelianisation of the group presented by the Artin relators. -/
theorem zpowers_abelianization_of_eq_top {k : Fin n} (hk : ∀ j, (strandPerm w).SameCycle k j) :
    Subgroup.zpowers (Abelianization.of
      (PresentedGroup.of k : PresentedGroup (Set.range (artinRelator w)))) = ⊤ := by
  have key : ∀ g : FreeGroup (Fin n),
      Abelianization.of (PresentedGroup.mk (Set.range (artinRelator w)) g) ∈
        Subgroup.zpowers (Abelianization.of
          (PresentedGroup.of k : PresentedGroup (Set.range (artinRelator w)))) := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 =>
      rw [map_one, map_one]
      exact one_mem _
    | of j =>
      have h := apply_of_eq_of_sameCycle w Abelianization.of (hk j)
      change Abelianization.of (PresentedGroup.of j) ∈ _
      rw [h]
      exact Subgroup.mem_zpowers _
    | inv_of j hj =>
      rw [map_inv, map_inv]
      exact inv_mem hj
    | mul x y hx hy =>
      rw [map_mul, map_mul]
      exact mul_mem hx hy
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective _ y
  exact key g

/-- A conjugator `U` of a braid word, `w(x_k) = U * x_j * U⁻¹`, moves `x_j` to `x_k` in the
group presented by the Artin relators: `U * x_j = x_k * U`. -/
theorem semiconjBy_mk_of_artinWordEquiv_of_eq {k j : Fin n} {U : FreeGroup (Fin n)}
    (hU : artinWordEquiv w (FreeGroup.of k) = U * FreeGroup.of j * U⁻¹) :
    SemiconjBy (PresentedGroup.mk (Set.range (artinRelator w)) U) (PresentedGroup.of j)
      (PresentedGroup.of k) := by
  have h := mk_artinWordEquiv_of w k
  rw [hU, map_mul, map_mul, map_inv] at h
  change _ * _ = _ * _
  rw [← h, inv_mul_cancel_right]
  rfl

/-- In the group presented by the Artin relators of a braid word `w`, the class of a word of the
free group is not changed by the automorphism of `w`. -/
theorem mk_artinWordEquiv (g : FreeGroup (Fin n)) :
    PresentedGroup.mk (Set.range (artinRelator w)) (artinWordEquiv w g) =
      PresentedGroup.mk (Set.range (artinRelator w)) g := by
  have h : (PresentedGroup.mk (Set.range (artinRelator w))).comp
      (artinWordEquiv w).toMonoidHom = PresentedGroup.mk (Set.range (artinRelator w)) :=
    FreeGroup.ext_hom _ _ fun k => mk_artinWordEquiv_of w k
  exact DFunLike.congr_fun h g

/-- In the group presented by the Artin relators of a braid word `w`, the class of a word of the
free group is not changed by the powers of the automorphism of `w`. -/
theorem mk_iterate_artinWordEquiv (N : ℕ) (g : FreeGroup (Fin n)) :
    PresentedGroup.mk (Set.range (artinRelator w)) ((artinWordEquiv w)^[N] g) =
      PresentedGroup.mk (Set.range (artinRelator w)) g := by
  induction N generalizing g with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, ih, mk_artinWordEquiv]

/-- The `N`-th power of the automorphism of a braid word with conjugators `U` sends `x_k` to a
conjugate `P * x_{σ^N k} * P⁻¹`, where the class of `P` in the group presented by the Artin
relators is the product `U k * U (σ k) * ⋯` of `N` conjugators along the strands. -/
theorem exists_iterate_artinWordEquiv_of_eq {σ : Fin n → Fin n} {U : Fin n → FreeGroup (Fin n)}
    (hU : ∀ k, artinWordEquiv w (FreeGroup.of k) = U k * FreeGroup.of (σ k) * (U k)⁻¹)
    (k : Fin n) (N : ℕ) :
    ∃ P : FreeGroup (Fin n),
      (artinWordEquiv w)^[N] (FreeGroup.of k) = P * FreeGroup.of (σ^[N] k) * P⁻¹ ∧
      PresentedGroup.mk (Set.range (artinRelator w)) P =
        PresentedGroup.mk (Set.range (artinRelator w))
          ((List.range N).map fun i => U (σ^[i] k)).prod := by
  induction N generalizing k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨P, hP, hmk⟩ := ih (σ k)
    refine ⟨(artinWordEquiv w)^[N] (U k) * P, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hU k, iterate_map_mul, iterate_map_mul, iterate_map_inv,
        hP, Function.iterate_succ_apply]
      group
    · rw [map_mul, mk_iterate_artinWordEquiv, hmk, List.prod_map_iterate_succ, map_mul]

/-- **A conjugator of a generator to its image under a power of the automorphism of a braid
word is the product of the conjugators along the strands, up to a power of the generator.** Let
`w(x_k) = U k * x_{σ k} * (U k)⁻¹` for every `k`, let `k` return to itself after `N` steps of
`σ`, and let `b` be any word with `w^N(x_k) = b * x_k * b⁻¹`. Then in the group presented by the
Artin relators of `w`, the class of `b` is a power of `x_k` times `U k * U (σ k) * ⋯`, with `N`
factors. -/
theorem exists_zpow_mul_mk_prod_eq_of_iterate {σ : Fin n → Fin n}
    {U : Fin n → FreeGroup (Fin n)}
    (hU : ∀ k, artinWordEquiv w (FreeGroup.of k) = U k * FreeGroup.of (σ k) * (U k)⁻¹)
    {k : Fin n} {N : ℕ} (hN : σ^[N] k = k) {b : FreeGroup (Fin n)}
    (hb : (artinWordEquiv w)^[N] (FreeGroup.of k) = b * FreeGroup.of k * b⁻¹) :
    ∃ j : ℤ, PresentedGroup.mk (Set.range (artinRelator w)) b =
      PresentedGroup.of k ^ j * PresentedGroup.mk (Set.range (artinRelator w))
        ((List.range N).map fun i => U (σ^[i] k)).prod := by
  obtain ⟨P, hP, hmk⟩ := exists_iterate_artinWordEquiv_of_eq w hU k N
  rw [hN] at hP
  obtain ⟨j, hj⟩ := FreeGroup.exists_eq_mul_zpow_of_conj_eq (hb.symm.trans hP)
  have hc := Commute.list_prod_map_iterate
    (g := fun k => (PresentedGroup.of k : PresentedGroup (Set.range (artinRelator w))))
    (u := fun k => PresentedGroup.mk (Set.range (artinRelator w)) (U k)) (σ := σ)
    (fun k => semiconjBy_mk_of_artinWordEquiv_of_eq w (hU k)) hN
  refine ⟨j, ?_⟩
  rw [hj, map_mul, map_zpow, hmk, map_list_prod, List.map_map]
  exact (hc.zpow_right j).eq

end Braid
