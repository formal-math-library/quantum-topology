/-
Tests for the cup product of group cochains.
-/
import Canon.FurtherTheory.GroupCup
import Canon.GroupCohomology.TrivialCup.Sanity
import Canon.Lemmas.FurtherTheory.GroupCupReversal
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Tests for the cup product of group cochains

The cup product is tested against Mathlib's complex of inhomogeneous cochains.  Brown's coboundary
of a `p`-cochain `u` is `δ u = (-1) ^ (p + 1) u ∘ ∂`, that is `(-1) ^ (p + 1)` times Mathlib's
differential, and the product obeys the Leibniz rule `δ (u ∪ v) = δ u ∪ v + (-1) ^ p u ∪ δ v`
(`coboundary_groupCup`).  So the product of cocycles is a cocycle whose class depends only on the
classes of the factors.  In degree zero it is the tensor product, the constant `1` is a unit, the
product is associative, natural in the coefficients and in the group, and commutative up to the sign
`(-1) ^ (p * q)` and coboundaries (`groupCup_comm`).

Examples: on the group `ℤ²` of the torus the product of the two coordinates is `-1` on the
fundamental cycle, hence no coboundary (`groupCup_torus`), and the product of the three coordinates
of `ℤ³` is `-1` there too; on the group of order two the square of the class of degree one modulo
two is not a coboundary, nor is that of the class with coefficients in `ℤ`, on which the group acts
by the sign (`groupCup_sign`).  With trivial coefficients the product is `(-1) ^ (p * q)` times
the library's product `groupCohomology.trivialCup`, which has no sign (`groupCup_trivial`).
-/

namespace FurtherTheory.GroupCupSanity

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

variable {k Γ : Type u} [CommRing k] [Group Γ] (A B C : Rep.{u} k Γ) {p q r : ℕ}

/-! ### Values -/

/-- The value on a front face `s` followed by a back face `t`. -/
theorem groupCup_append (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B) (s : Fin p → Γ)
    (t : Fin q → Γ) :
    groupCup A B u v (Fin.append s t) =
      (-1 : k) ^ (p * q) • u s ⊗ₜ[k] B.ρ (List.ofFn s).prod (v t) := by
  simp [groupCup]

/-- Value: in degree zero the cup product is the tensor product. -/
theorem groupCup_zero_zero (a : A) (b : B) (x : Fin 0 → Γ) :
    groupCup A B (fun _ : Fin 0 → Γ => a) (fun _ : Fin 0 → Γ => b) x = a ⊗ₜ[k] b := by
  simp [groupCup]

/-- Value: for two one-cochains `(u ∪ v) [x|y] = -u [x] ⊗ x v [y]`. -/
theorem groupCup_one_one (u : (Fin 1 → Γ) → A) (v : (Fin 1 → Γ) → B) (x y : Γ) :
    groupCup A B u v ![x, y] = -(u ![x] ⊗ₜ[k] B.ρ x (v ![y])) := by
  rw [show ![x, y] = Fin.append ![x] ![y] by ext i; fin_cases i <;> rfl, groupCup_append]
  simp

/-- Value: for a two-cochain and a one-cochain `(u ∪ v) [x|y|z] = u [x|y] ⊗ x y v [z]`. -/
theorem groupCup_two_one (u : (Fin 2 → Γ) → A) (v : (Fin 1 → Γ) → B) (x y z : Γ) :
    groupCup A B u v ![x, y, z] = u ![x, y] ⊗ₜ[k] B.ρ (x * y) (v ![z]) := by
  rw [show ![x, y, z] = Fin.append ![x, y] ![z] by ext i; fin_cases i <;> rfl, groupCup_append]
  simp

/-! ### Linearity, unit, associativity and naturality -/

/-- Property: the cup product is linear in the first cochain. -/
theorem groupCup_smul_add_left (c : k) (u u' : (Fin p → Γ) → A) (v : (Fin q → Γ) → B) :
    groupCup A B (c • u + u') v = c • groupCup A B u v + groupCup A B u' v := by
  funext x
  simp only [groupCup, Pi.add_apply, Pi.smul_apply, TensorProduct.add_tmul, smul_add,
    ← TensorProduct.smul_tmul', smul_comm c]

/-- Property: the cup product is linear in the second cochain. -/
theorem groupCup_smul_add_right (c : k) (u : (Fin p → Γ) → A) (v v' : (Fin q → Γ) → B) :
    groupCup A B u (c • v + v') = c • groupCup A B u v + groupCup A B u v' := by
  funext x
  simp only [groupCup, Pi.add_apply, Pi.smul_apply, map_add, map_smul, TensorProduct.tmul_add,
    smul_add, TensorProduct.tmul_smul, smul_comm c]

/-- Property: the constant `1` of degree zero is a unit on the left. -/
theorem groupCup_one_left (v : (Fin q → Γ) → B) (x : Fin (0 + q) → Γ) :
    (λ_ B).hom.hom (groupCup (𝟙_ (Rep.{u} k Γ)) B (fun _ : Fin 0 → Γ => (1 : k)) v x) =
      v fun j => x (j.cast (zero_add q).symm) := by
  simp [groupCup]

/-- Property: the constant `1` of degree zero is a unit on the right. -/
theorem groupCup_one_right (u : (Fin p → Γ) → A) (x : Fin p → Γ) :
    (ρ_ A).hom.hom (groupCup A (𝟙_ (Rep.{u} k Γ)) u (fun _ : Fin 0 → Γ => (1 : k)) x) = u x := by
  simp [groupCup]

/-- Property: the cup product is associative. -/
theorem groupCup_assoc (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B) (w : (Fin r → Γ) → C)
    (x : Fin (p + q + r) → Γ) :
    (α_ A B C).hom.hom (groupCup (A ⊗ B) C (groupCup A B u v) w x) =
      groupCup A (B ⊗ C) u (groupCup B C v w) fun i => x (i.cast (add_assoc p q r).symm) := by
  let s (i : Fin p) : Γ := x ⟨i, by omega⟩
  let t (i : Fin q) : Γ := x ⟨p + i, by omega⟩
  let y (i : Fin r) : Γ := x ⟨p + q + i, by omega⟩
  have h1 : (α_ A B C).hom.hom (groupCup (A ⊗ B) C (groupCup A B u v) w x) =
      (-1 : k) ^ ((p + q) * r) • (-1 : k) ^ (p * q) • u s ⊗ₜ[k] (B.ρ (List.ofFn s).prod (v t) ⊗ₜ[k]
        C.ρ (List.ofFn fun i : Fin (p + q) => x (Fin.castAdd r i)).prod (w y)) := by
    rw [groupCup, groupCup, ← TensorProduct.smul_tmul', map_smul, map_smul]
    rfl
  have hy : (fun j : Fin r => x ((Fin.natAdd p (Fin.natAdd q j)).cast (add_assoc p q r).symm)) =
      y := by
    funext j
    exact congrArg x (Fin.ext (by simp [add_assoc]))
  have h2 : groupCup A (B ⊗ C) u (groupCup B C v w)
        (fun i => x (i.cast (add_assoc p q r).symm)) =
      (-1 : k) ^ (p * (q + r)) • (-1 : k) ^ (q * r) • u s ⊗ₜ[k] (B.ρ (List.ofFn s).prod (v t) ⊗ₜ[k]
        C.ρ (List.ofFn s).prod (C.ρ (List.ofFn t).prod (w y))) := by
    rw [groupCup, groupCup, map_smul, TensorProduct.tmul_smul, hy]
    rfl
  have h3 : (List.ofFn fun i : Fin (p + q) => x (Fin.castAdd r i)).prod =
      (List.ofFn s).prod * (List.ofFn t).prod := by
    rw [List.ofFn_add, List.prod_append]
    rfl
  rw [h1, h2, h3, map_mul, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 2
  ring

/-- Property: the cup product is natural in the coefficients. -/
theorem map_groupCup {A B} {A' B' : Rep.{u} k Γ} (f : A ⟶ A') (g : B ⟶ B')
    (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B) (x : Fin (p + q) → Γ) :
    (f ⊗ₘ g).hom (groupCup A B u v x) =
      groupCup A' B' (fun s => f.hom (u s)) (fun t => g.hom (v t)) x := by
  rw [groupCup, groupCup, map_smul, ← Rep.hom_comm_apply]
  rfl

/-- Property: the cup product is natural in the group. -/
theorem groupCup_comp {Δ : Type u} [Group Δ] (φ : Δ →* Γ) (u : (Fin p → Γ) → A)
    (v : (Fin q → Γ) → B) (x : Fin (p + q) → Δ) :
    groupCup A B u v (φ ∘ x) =
      groupCup (Rep.res φ A) (Rep.res φ B) (fun s => u (φ ∘ s)) (fun t => v (φ ∘ t)) x := by
  simp only [groupCup, map_list_prod, List.map_ofFn]
  rfl

/-! ### The Leibniz rule -/

/-- Property, **the Leibniz rule**: with Brown's coboundary `δ u = (-1) ^ (p + 1) u ∘ ∂` of a
`p`-cochain one has `δ (u ∪ v) = δ u ∪ v + (-1) ^ p u ∪ δ v`. -/
theorem coboundary_groupCup (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B)
    (x : Fin (p + q + 1) → Γ) :
    (-1 : k) ^ (p + q + 1) • inhomogeneousCochains.d (A ⊗ B) (p + q) (groupCup A B u v) x =
      groupCup A B (fun s => (-1 : k) ^ (p + 1) • inhomogeneousCochains.d A p u s) v
          (fun i : Fin (p + 1 + q) => x (i.cast (by omega))) +
        (-1 : k) ^ p • groupCup A B u
          (fun t => (-1 : k) ^ (q + 1) • inhomogeneousCochains.d B q v t) x := by
  have h : (-1 : k) ^ q * (-1 : k) ^ q = 1 := by rw [← pow_add, Even.neg_one_pow ⟨q, rfl⟩]
  rw [d_groupCup, smul_add]
  simp only [groupCup, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  congr 2
  · linear_combination (-1 : k) ^ (p + 1) * (-1 : k) ^ ((p + 1) * q) * h
  · ring

/-- Property: the cup product of two cocycles is a cocycle. -/
theorem d_groupCup_eq_zero (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B)
    (hu : inhomogeneousCochains.d A p u = 0) (hv : inhomogeneousCochains.d B q v = 0) :
    inhomogeneousCochains.d (A ⊗ B) (p + q) (groupCup A B u v) = 0 :=
  FurtherTheory.d_groupCup_eq_zero A B u v hu hv

/-- Property: the cup product of a cocycle and a coboundary is a coboundary. -/
theorem groupCup_d_right (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B)
    (hu : inhomogeneousCochains.d A p u = 0) :
    groupCup A B u (inhomogeneousCochains.d B q v) =
      inhomogeneousCochains.d (A ⊗ B) (p + q) (groupCup A B u v) :=
  FurtherTheory.groupCup_d_right A B u v hu

/-- Property: the cup product of a coboundary and a cocycle is a coboundary. -/
theorem groupCup_d_left (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B)
    (hv : inhomogeneousCochains.d B q v = 0) (x : Fin (p + 1 + q) → Γ) :
    groupCup A B (inhomogeneousCochains.d A p u) v x =
      (-1 : k) ^ q • inhomogeneousCochains.d (A ⊗ B) (p + q) (groupCup A B u v)
        fun i => x (i.cast (by omega)) :=
  FurtherTheory.groupCup_d_left A B u v hv x

/-- Property: the cup product is commutative up to the sign `(-1) ^ (p * q)` and coboundaries. -/
theorem groupCup_comm {n : ℕ} (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B)
    (hu : inhomogeneousCochains.d A p u = 0) (hv : inhomogeneousCochains.d B q v = 0)
    (h : p + q = n + 1) :
    ∃ c, ∀ x : Fin (n + 1) → Γ, inhomogeneousCochains.d (A ⊗ B) n c x =
      groupCup A B u v (fun i => x (i.cast h)) -
        (-1 : k) ^ (p * q) • TensorProduct.comm k B A
          (groupCup B A v u fun i => x (i.cast ((add_comm q p).trans h))) :=
  GroupCupReversal.exists_d_eq_groupCup_sub_comm hu hv h

/-- Mathlib's differential in degree one. -/
theorem d_one (f : (Fin 1 → Γ) → A) (x y : Γ) :
    inhomogeneousCochains.d A 1 f ![x, y] = A.ρ x (f ![y]) - f ![x * y] + f ![x] := by
  have h1 : Fin.contractNth (0 : Fin 2) (· * ·) ![x, y] = ![x * y] := by
    ext i; fin_cases i; rfl
  have h2 : Fin.contractNth (1 : Fin 2) (· * ·) ![x, y] = ![x] := by
    ext i; fin_cases i; rfl
  have h3 : (fun i : Fin 1 => (![x, y] : Fin 2 → Γ) i.succ) = ![y] := by
    ext i; fin_cases i; rfl
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two, h1, h2, h3]
  simp [sub_eq_add_neg, add_assoc]

/-! ### Examples -/

/-- The standard generators of `ℤⁿ`, the group of the `n`-torus. -/
def gen {n : ℕ} (i : Fin n) : Multiplicative (Fin n → ℤ) := .ofAdd (Pi.single i 1)

/-- The coordinates of `ℤⁿ`, as one-cochains with values in `ℤ`. -/
def coord {n : ℕ} (i : Fin n) (s : Fin 1 → Multiplicative (Fin n → ℤ)) : ℤ := (s 0).toAdd i

/-- Example, the torus: on the fundamental cycle `[a|b] - [b|a]` of the group `ℤ²` the cup product
of the two coordinates is `-1`, so it is not a coboundary. -/
theorem groupCup_torus :
    let Z : Rep ℤ (Multiplicative (Fin 2 → ℤ)) := .trivial ℤ _ ℤ
    let w := groupCup Z Z (coord 0) (coord 1)
    w ![gen 0, gen 1] - w ![gen 1, gen 0] = -(1 ⊗ₜ 1) ∧
      ∀ f, w ≠ inhomogeneousCochains.d (Z ⊗ Z) 1 f := by
  intro Z w
  have h : w ![gen 0, gen 1] - w ![gen 1, gen 0] = -(1 ⊗ₜ 1) := by
    simp [w, groupCup, coord, gen]
  refine ⟨h, fun f hf => ?_⟩
  have ht (g : Multiplicative (Fin 2 → ℤ)) (t : (Z ⊗ Z : Rep _ _)) : (Z ⊗ Z).ρ g t = t :=
    LinearMap.congr_fun (TensorProduct.map_id (R := ℤ) (M := ℤ) (N := ℤ)) t
  rw [hf, d_one, d_one, mul_comm (gen 1), ht, ht, sub_eq_zero_of_eq (by abel)] at h
  simpa using congrArg (TensorProduct.lid ℤ ℤ) h

/-- Example, the three-torus: on the simplices `[gen (σ 0)|gen (σ 1)|gen (σ 2)]` of the fundamental
cycle of `ℤ³` the product of the three coordinates is `-1` for the identity `σ` and `0` for the
other permutations. -/
theorem groupCup_torus_three (σ : Equiv.Perm (Fin 3)) :
    groupCup (.trivial ℤ (Multiplicative (Fin 3 → ℤ)) ℤ) (.trivial ℤ _ (ℤ ⊗[ℤ] ℤ)) (coord 0)
        (groupCup (.trivial ℤ _ ℤ) (.trivial ℤ _ ℤ) (coord 1) (coord 2))
        (fun i : Fin 3 => gen (σ i)) =
      if σ = 1 then -(1 ⊗ₜ (1 ⊗ₜ 1)) else 0 := by
  by_cases h : σ = 1
  · subst h
    simp [groupCup, coord, gen, TensorProduct.tmul_neg]
  · have h' : σ 0 ≠ 0 ∨ σ 1 ≠ 1 ∨ σ 2 ≠ 2 := by
      by_contra hn
      push Not at hn
      exact h (Equiv.ext fun i => by fin_cases i <;> simp [hn])
    rw [if_neg h]
    rcases h' with h' | h' | h' <;>
      simp [groupCup, coord, gen, Pi.single_apply, h'.symm, Fin.natAdd, Fin.castAdd]

/-- Example, the group of order two: the identity is a one-cocycle `x` modulo two, and `x ∪ x` is
not a coboundary. -/
theorem groupCup_order_two :
    let F : Rep (ZMod 2) (Multiplicative (ZMod 2)) := .trivial (ZMod 2) _ (ZMod 2)
    let x : (Fin 1 → Multiplicative (ZMod 2)) → F := fun s => (s 0).toAdd
    inhomogeneousCochains.d F 1 x = 0 ∧
      ∀ f, groupCup F F x x ≠ inhomogeneousCochains.d (F ⊗ F) 1 f := by
  intro F x
  refine ⟨?_, fun f hf => ?_⟩
  · funext s
    obtain ⟨a, b, rfl⟩ : ∃ a b, s = ![a, b] := ⟨s 0, s 1, by ext i; fin_cases i <;> rfl⟩
    rw [d_one]
    change b.toAdd - (a * b).toAdd + a.toAdd = 0
    rw [toAdd_mul]
    ring
  · have ht (g : Multiplicative (ZMod 2)) (t : (F ⊗ F : Rep _ _)) : (F ⊗ F).ρ g t = t :=
      LinearMap.congr_fun (TensorProduct.map_id (R := ZMod 2) (M := ZMod 2) (N := ZMod 2)) t
    have h1 := congrFun hf ![1, 1]
    have h2 := congrFun hf ![.ofAdd 1, .ofAdd 1]
    rw [d_one, ht, mul_one, sub_self, zero_add] at h1
    rw [d_one, ht, show (Multiplicative.ofAdd (1 : ZMod 2) * .ofAdd 1) = 1 from rfl, ← h1] at h2
    have h3 : f ![.ofAdd 1] + f ![.ofAdd 1] = 0 := by
      rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
    simp [groupCup, x, F, h3] at h2
    simpa using congrArg (TensorProduct.lid (ZMod 2) (ZMod 2)) h2

/-- The crossed homomorphism `-1 ↦ 1` of the group `{1, -1}` for its action on `ℤ` by the sign. -/
def signCochain (s : Fin 1 → ℤˣ) : ℤ := if s 0 = 1 then 0 else 1

/-- Example, an action by signs: for the group `{1, -1}` acting on `ℤ` by the sign, the square of
the crossed homomorphism `-1 ↦ 1` is `1` on `[-1|-1]`, where the action turns the sign of the
second factor, and it is not a coboundary. -/
theorem groupCup_sign :
    let S : Rep ℤ ℤˣ := .of (.ofDistribMulAction ℤ ℤˣ ℤ)
    inhomogeneousCochains.d S 1 signCochain = 0 ∧
      groupCup S S signCochain signCochain ![-1, -1] = 1 ⊗ₜ 1 ∧
        ∀ f, groupCup S S signCochain signCochain ≠ inhomogeneousCochains.d (S ⊗ S) 1 f := by
  intro S
  have h1 : groupCup S S signCochain signCochain ![-1, -1] = 1 ⊗ₜ 1 := by
    rw [groupCup_one_one]
    simp [signCochain, S, TensorProduct.tmul_neg]
  refine ⟨?_, h1, fun f hf => ?_⟩
  · funext s
    obtain ⟨a, b, rfl⟩ : ∃ a b, s = ![a, b] := ⟨s 0, s 1, by ext i; fin_cases i <;> rfl⟩
    rw [d_one]
    change a • signCochain ![b] - signCochain ![a * b] + signCochain ![a] = 0
    revert a b
    decide
  · have h2 : groupCup S S signCochain signCochain ![1, 1] = 0 := by
      rw [groupCup_one_one]
      simp [signCochain]
    have h3 (t : ℤ ⊗[ℤ] ℤ) : TensorProduct.map (S.ρ (-1)) (S.ρ (-1)) t = t := by
      induction t with
      | zero => rfl
      | tmul x y => simp [S, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      | add x y hx hy => rw [map_add, hx, hy]
    rw [hf, d_one] at h1 h2
    simp [h3] at h1 h2
    rw [h2] at h1
    have h4 := congrArg (TensorProduct.lid ℤ ℤ) h1
    simp at h4
    omega

/-- Example, a group that is not commutative: the permutations of three letters act on the letters,
and the constant cochain `1` of degree two times the letter `0` is the letter
`(0 1) (1 2) 0 = 1` on `[(0 1)|(1 2)]`. -/
theorem groupCup_perm :
    groupCup (.trivial ℤ (Equiv.Perm (Fin 3)) ℤ) (.ofMulAction ℤ (Equiv.Perm (Fin 3)) (Fin 3))
      (fun _ : Fin 2 → _ => (1 : ℤ)) (fun _ : Fin 0 → _ => MonoidAlgebra.single 0 1)
      ![Equiv.swap 0 1, Equiv.swap 1 2] = 1 ⊗ₜ MonoidAlgebra.single 1 1 := by
  simp [groupCup, show Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 0) = 1 from rfl]

/-! ### The product without the sign -/

open groupCohomology in
/-- Compatibility: with coefficients in `k` with trivial action the class of `z ∪ w` is
`(-1) ^ (p * q)` times the product `groupCohomology.trivialCup` of the classes, which has no
sign. -/
theorem groupCup_trivial (z : cocycles (Rep.trivial k Γ k) p) (w : cocycles (Rep.trivial k Γ k) q)
    (t : cocycles (Rep.trivial k Γ k) (p + q))
    (ht : ∀ x, iCocycles _ (p + q) t x =
      TensorProduct.lid k k (groupCup (.trivial k Γ k) (.trivial k Γ k) (iCocycles _ p z)
        (iCocycles _ q w) x)) :
    π _ (p + q) t = (-1 : k) ^ (p * q) • trivialCup p q (π _ p z) (π _ q w) := by
  have h : (-1 : k) ^ (p * q) * (-1 : k) ^ (p * q) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [TrivialCupSanity.trivialCup_π z w ((-1 : k) ^ (p * q) • t) fun x => ?_, map_smul, smul_smul,
    h, one_smul]
  rw [map_smul]
  change (-1 : k) ^ (p * q) * iCocycles _ (p + q) t x = _
  rw [ht, groupCup, map_smul, TensorProduct.lid_tmul, smul_eq_mul, ← mul_assoc, h, one_mul]
  rfl

end FurtherTheory.GroupCupSanity
