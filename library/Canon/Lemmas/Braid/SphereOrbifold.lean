/-
The orbifold group of the sphere with cone points of order two as an amalgamated product.
-/
import Canon.Lemmas.Braid.InvolutionProduct
import Canon.Lemmas.GroupTheory.PushoutCentraliser
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The orbifold group of the sphere with cone points of order two

The quotient `Δ` of the free product of `n` groups of order two by the relation
`(x_0 ⋯ x_{n-1}) ^ 2 = 1` is the orbifold group of the sphere with `n + 1` cone points of order
two.  Cutting the sphere between the first three cone points and the others makes it an
amalgamated product of two free products of groups of order two over an infinite cyclic group.

## Main definitions

* `InvolutionProduct.allProd`, `InvolutionProduct.parity`, `InvolutionProduct.coord`.
* `SphereOrbifold n`: the group `Δ`.

## Main results

* `SphereOrbifold.eq_one_or_eq_last_of_commute`: the last involution is its own centraliser.
* `SphereOrbifold.eq_one_of_commute_even`: nothing but `1` commutes with the even elements.
* `SphereOrbifold.eq_of_isConj`: the `n + 1` involutions are pairwise not conjugate.
-/

open Monoid

noncomputable section

namespace InvolutionProduct

variable {α : Type*}

/-- The product of all generators, in their order. -/
def allProd (k : ℕ) : InvolutionProduct (Fin k) := (List.ofFn gen).prod

/-- The parity of the length of a word. -/
def parity : InvolutionProduct α →* Multiplicative (ZMod 2) :=
  lift (fun _ => Multiplicative.ofAdd 1) fun _ => by decide

/-- The value of the parity on a generator. -/
@[simp]
theorem parity_gen (a : α) : parity (gen a) = Multiplicative.ofAdd 1 := lift_gen _ _ a

variable [DecidableEq α]

/-- The parity of the number of occurrences of the generator `i`. -/
def coord (i : α) : InvolutionProduct α →* Multiplicative (ZMod 2) :=
  lift (fun a => Multiplicative.ofAdd (if a = i then 1 else 0)) fun a => by
    split <;> decide

/-- The value of `coord` on a generator. -/
theorem coord_gen (i a : α) :
    coord i (gen a) = Multiplicative.ofAdd (if a = i then (1 : ZMod 2) else 0) := lift_gen _ _ a

/-- Every generator occurs once in the product of all. -/
@[simp]
theorem coord_allProd {k : ℕ} (i : Fin k) : coord i (allProd k) = Multiplicative.ofAdd 1 := by
  have : ∀ f : Fin k → ZMod 2,
      (List.ofFn fun j => Multiplicative.ofAdd (f j)).prod = Multiplicative.ofAdd (∑ j, f j) :=
    fun f => by rw [Fin.prod_ofFn, ofAdd_sum]
  rw [allProd, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, coord_gen]
  rw [this fun j => if j = i then 1 else 0]
  simp

/-- The infinite dihedral action on the integers of the generators `i` and `j`, the others
acting trivially. -/
def dihedral (i j : α) : InvolutionProduct α →* Equiv.Perm ℤ :=
  lift (fun a => if a = i then Equiv.neg ℤ else if a = j then Equiv.subLeft 1 else 1) fun a => by
    by_cases hi : a = i
    · rw [if_pos hi]
      exact Equiv.ext fun t => by simp
    · rw [if_neg hi]
      by_cases hj : a = j
      · rw [if_pos hj]
        exact Equiv.ext fun t => by simp
      · rw [if_neg hj, mul_one]

/-- The value of the dihedral action on a generator. -/
theorem dihedral_gen (i j a : α) :
    dihedral i j (gen a) =
      if a = i then Equiv.neg ℤ else if a = j then Equiv.subLeft 1 else 1 :=
  lift_gen _ _ a

/-- The dihedral action of the first two generators carries the product of all generators to
the translation by `-1`. -/
theorem dihedral_allProd (k : ℕ) :
    dihedral (0 : Fin (k + 2)) 1 (allProd (k + 2)) = Equiv.addRight (-1 : ℤ) := by
  have hrest : ∀ x ∈ List.ofFn fun j : Fin k =>
      dihedral (0 : Fin (k + 2)) 1 (gen j.succ.succ), x = 1 := fun x hx => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    dsimp only
    rw [dihedral_gen, if_neg (Fin.succ_ne_zero _), if_neg fun h => Fin.succ_ne_zero j
      (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))]
  rw [allProd, map_list_prod, List.map_ofFn, List.ofFn_succ, List.ofFn_succ, List.prod_cons,
    List.prod_cons]
  simp only [Function.comp_def]
  rw [List.prod_eq_one hrest, dihedral_gen, if_pos rfl, dihedral_gen, if_neg (by simp),
    if_pos Fin.succ_zero_eq_one, mul_one]
  exact Equiv.ext fun t => by simp [sub_eq_add_neg]

/-- The powers of the translation by `-1` at the origin. -/
theorem zpow_addRight_zero (m : ℤ) : (Equiv.addRight (-1 : ℤ) ^ m) 0 = -m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm, zpow_add, Equiv.Perm.mul_apply, ih, zpow_one, Equiv.coe_addRight]
    ring
  | pred m ih =>
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ih, zpow_neg_one]
    simp

/-- A product of at least two generators has infinite order. -/
theorem zpow_allProd_eq_one {k : ℕ} (hk : 2 ≤ k) {z : ℤ} (h : allProd k ^ z = 1) : z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h2 := congrArg (fun g => dihedral (0 : Fin (k + 2)) 1 g 0) h
  simp only [map_zpow, dihedral_allProd, map_one, Equiv.Perm.coe_one, id_eq] at h2
  rw [zpow_addRight_zero] at h2
  omega

end InvolutionProduct

/-- The product of all generators, cut after the first `k`. -/
theorem InvolutionProduct.allProd_add (k m : ℕ) :
    allProd (k + m) = (List.ofFn fun i : Fin k => gen (Fin.castAdd m i)).prod *
      (List.ofFn fun j : Fin m => gen (Fin.natAdd k j)).prod := by
  rw [allProd, List.ofFn_add, List.prod_append]
  rfl

open InvolutionProduct Multiplicative

/-- The orbifold group of the sphere with `n + 1` cone points of order two: the free product of
`n` groups of order two with the square of the product of their generators killed. -/
abbrev SphereOrbifold (n : ℕ) : Type :=
  InvolutionProduct (Fin n) ⧸ Subgroup.normalClosure {allProd n * allProd n}

namespace SphereOrbifold

variable {n : ℕ}

/-- The projection of the free product. -/
def mk : InvolutionProduct (Fin n) →* SphereOrbifold n := QuotientGroup.mk' _

/-- The projection is onto. -/
theorem mk_surjective : Function.Surjective (mk : InvolutionProduct (Fin n) → SphereOrbifold n) :=
  QuotientGroup.mk'_surjective _

/-- The last involution, the product of all the others. -/
def last (n : ℕ) : SphereOrbifold n := mk (allProd n)

/-- The last involution is an involution. -/
@[simp]
theorem last_mul_last : last n * last n = 1 := by
  rw [last, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)

/-- The last involution is its own inverse. -/
@[simp]
theorem last_inv : (last n)⁻¹ = last n := inv_eq_of_mul_eq_one_left last_mul_last

/-- A homomorphism of the free product that squares the product of all generators to `1`
descends. -/
def descend {G : Type*} [Group G] (f : InvolutionProduct (Fin n) →* G)
    (hf : f (allProd n) * f (allProd n) = 1) : SphereOrbifold n →* G :=
  QuotientGroup.lift _ f (Subgroup.normalClosure_le_normal (by
    rintro _ rfl
    rwa [SetLike.mem_coe, MonoidHom.mem_ker, map_mul]))

/-- The value of a descended homomorphism. -/
@[simp]
theorem descend_mk {G : Type*} [Group G] (f : InvolutionProduct (Fin n) →* G)
    (hf : f (allProd n) * f (allProd n) = 1) (g : InvolutionProduct (Fin n)) :
    descend f hf (mk g) = f g := rfl

/-- The value of a descended homomorphism on the last involution. -/
@[simp]
theorem descend_last {G : Type*} [Group G] (f : InvolutionProduct (Fin n) →* G)
    (hf : f (allProd n) * f (allProd n) = 1) : descend f hf (last n) = f (allProd n) := rfl

/-- The parity of a class. -/
def parity : SphereOrbifold n →* Multiplicative (ZMod 2) :=
  descend InvolutionProduct.parity (by
    rw [← ofAdd_toAdd (InvolutionProduct.parity (allProd n)), ← ofAdd_add, CharTwo.add_self_eq_zero,
      ofAdd_zero])

/-- The parity of the projection. -/
@[simp]
theorem parity_mk (g : InvolutionProduct (Fin n)) :
    parity (mk g) = InvolutionProduct.parity g := rfl

/-- With an odd number of factors the last involution is odd. -/
theorem parity_last (hn : Odd n) : parity (last n) = ofAdd 1 := by
  rw [last, parity_mk, allProd, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, InvolutionProduct.parity_gen]
  rw [List.ofFn_const, List.prod_replicate, ← ofAdd_nsmul]
  obtain ⟨m, rfl⟩ := hn
  simp [mul_comm 2 m, CharTwo.two_eq_zero]

/-- The parity of the number of occurrences of the generator `i`. -/
def coord (i : Fin n) : SphereOrbifold n →* Multiplicative (ZMod 2) :=
  descend (InvolutionProduct.coord i) (by rw [coord_allProd]; decide)

/-- The `n + 1` involutions are pairwise not conjugate: the generators. -/
theorem eq_of_isConj {i j : Fin n} (h : IsConj (mk (gen i)) (mk (gen j))) : i = j := by
  have h2 := MonoidHom.map_isConj (coord i) h
  rw [isConj_iff_eq, coord, descend_mk, descend_mk, coord_gen, coord_gen, if_pos rfl] at h2
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h2
  exact one_ne_zero (ofAdd.injective h2)

/-- The `n + 1` involutions are pairwise not conjugate: a generator and the last one. -/
theorem not_isConj_last (hn : 2 ≤ n) (i : Fin n) : ¬ IsConj (mk (gen i)) (last n) := by
  intro h
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  have h2 := MonoidHom.map_isConj (coord j) h
  rw [isConj_iff_eq, coord, descend_mk, descend_last, coord_gen, coord_allProd,
    if_neg (Ne.symm hj)] at h2
  exact zero_ne_one (ofAdd.injective h2)

/-! ### The amalgam -/

/-- The number of generators on the two sides of the cut, for `n = 3 + m`. -/
abbrev size (m : ℕ) : Bool → ℕ
  | false => 3
  | true => m + 1

/-- The inclusions of the infinite cyclic group of the cut. -/
def cut (m : ℕ) : ∀ b, Multiplicative ℤ →* InvolutionProduct (Fin (size m b))
  | false => zpowersHom _ (allProd 3)
  | true => zpowersHom _ (allProd (m + 1))⁻¹

/-- The inclusions of the cut are injective. -/
theorem cut_injective {m : ℕ} (hm : 1 ≤ m) : ∀ b, Function.Injective (cut m b) := by
  intro b
  rw [injective_iff_map_eq_one]
  intro z hz
  cases b with
  | false => exact toAdd_eq_zero.1 (zpow_allProd_eq_one (k := 3) (by omega) hz)
  | true =>
    refine toAdd_eq_zero.1 (zpow_allProd_eq_one (k := m + 1) (by omega) ?_)
    rw [← inv_inj, inv_one, ← inv_zpow]
    simpa [cut] using hz

/-- An element on which two of the parities `coord` differ is not conjugate into the cut. -/
theorem conj_notMem_range {m : ℕ} {b : Bool} {i j : Fin (size m b)}
    {a : InvolutionProduct (Fin (size m b))}
    (h : InvolutionProduct.coord i a ≠ InvolutionProduct.coord j a)
    (g : InvolutionProduct (Fin (size m b))) : g * a * g⁻¹ ∉ (cut m b).range := by
  rintro ⟨z, hz⟩
  refine h ?_
  have key : ∀ i : Fin (size m b), InvolutionProduct.coord i (g * a * g⁻¹) =
      InvolutionProduct.coord i a := fun i => by
    rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [← key i, ← key j, ← hz]
  cases b <;> simp [cut, map_zpow]

/-- The amalgamated product across the cut. -/
abbrev Amalgam (m : ℕ) : Type := PushoutI (cut m)

/-- The map of the free product to the amalgam. -/
def toAmalgamHom (m : ℕ) : InvolutionProduct (Fin (3 + m)) →* Amalgam m :=
  InvolutionProduct.lift
    (Fin.addCases (fun i => PushoutI.of (φ := cut m) false (gen i))
      (fun j => PushoutI.of (φ := cut m) true (gen j.castSucc)))
    (Fin.addCases (fun i => by rw [Fin.addCases_left, ← map_mul, gen_mul_gen, map_one])
      (fun j => by rw [Fin.addCases_right, ← map_mul, gen_mul_gen, map_one]))

/-- The map of the free product to the amalgam sends the product of all generators to the last
involution of the second factor. -/
theorem toAmalgamHom_allProd (m : ℕ) :
    toAmalgamHom m (allProd (3 + m)) = PushoutI.of (φ := cut m) true (gen (Fin.last m)) := by
  have h : allProd (m + 1) = (List.ofFn fun j : Fin m =>
      (gen j.castSucc : InvolutionProduct (Fin (m + 1)))).prod * gen (Fin.last m) := by
    rw [allProd, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  have h3 : PushoutI.of (φ := cut m) false (allProd 3) =
      PushoutI.of (φ := cut m) true (allProd (m + 1))⁻¹ := by
    have e1 := PushoutI.of_apply_eq_base (cut m) false (ofAdd 1)
    have e2 := PushoutI.of_apply_eq_base (cut m) true (ofAdd 1)
    simp only [cut, zpowersHom_apply, toAdd_ofAdd, zpow_one] at e1 e2
    exact e1.trans e2.symm
  rw [allProd_add, map_mul, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, toAmalgamHom, lift_gen, Fin.addCases_left, Fin.addCases_right]
  have hA : (List.ofFn fun i : Fin 3 => PushoutI.of (φ := cut m) false (gen i)).prod =
      PushoutI.of (φ := cut m) false (allProd 3) := by
    rw [allProd, map_list_prod, List.map_ofFn]; rfl
  have hB : (List.ofFn fun j : Fin m => PushoutI.of (φ := cut m) true (gen j.castSucc)).prod =
      PushoutI.of (φ := cut m) true (allProd (m + 1) * gen (Fin.last m)) := by
    rw [h, mul_assoc, gen_mul_gen, mul_one, map_list_prod, List.map_ofFn]; rfl
  rw [hA, hB, h3, ← map_mul, inv_mul_cancel_left]

/-- The map of `Δ` to the amalgam. -/
def toAmalgam (m : ℕ) : SphereOrbifold (3 + m) →* Amalgam m :=
  descend (toAmalgamHom m) (by rw [toAmalgamHom_allProd, ← map_mul, gen_mul_gen, map_one])

/-- The values on the two factors of the map back from the amalgam. -/
def factorHom (m : ℕ) : ∀ b, InvolutionProduct (Fin (size m b)) →* SphereOrbifold (3 + m)
  | false => InvolutionProduct.lift (fun i => mk (gen (Fin.castAdd m i)))
      fun i => by rw [← map_mul, gen_mul_gen, map_one]
  | true => InvolutionProduct.lift
      (Fin.lastCases (last (3 + m)) fun j => mk (gen (Fin.natAdd 3 j)))
      (Fin.lastCases (by rw [Fin.lastCases_last, last_mul_last])
        fun j => by rw [Fin.lastCases_castSucc, ← map_mul, gen_mul_gen, map_one])

/-- The map back from the amalgam. -/
def ofAmalgam (m : ℕ) : Amalgam m →* SphereOrbifold (3 + m) :=
  PushoutI.lift (factorHom m) (zpowersHom _ (factorHom m false (allProd 3))) fun b => by
    refine MonoidHom.ext_mint ?_
    have hT : factorHom m false (allProd 3) =
        mk ((List.ofFn fun i : Fin 3 => gen (Fin.castAdd m i)).prod) := by
      show factorHom m false (List.ofFn gen).prod = _
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      rfl
    cases b with
    | false => simp [cut]
    | true =>
      simp only [MonoidHom.comp_apply, cut, zpowersHom_apply, toAdd_ofAdd, zpow_one, map_inv]
      rw [hT, inv_eq_iff_mul_eq_one]
      show factorHom m true (List.ofFn (gen : Fin (m + 1) → InvolutionProduct (Fin (m + 1)))).prod
        * _ = _
      rw [List.ofFn_succ', List.concat_eq_append,
        List.prod_append, List.prod_singleton, map_mul, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, factorHom, lift_gen, Fin.lastCases_castSucc,
        Fin.lastCases_last]
      set A := (List.ofFn fun i : Fin 3 =>
        (gen (Fin.castAdd m i) : InvolutionProduct (Fin (3 + m)))).prod
      set B := (List.ofFn fun j : Fin m =>
        (gen (Fin.natAdd 3 j) : InvolutionProduct (Fin (3 + m)))).prod with hB
      have hAB : last (3 + m) = mk A * mk B :=
        (congrArg mk (allProd_add 3 m)).trans (map_mul mk A B)
      have hl : (List.ofFn fun j : Fin m => mk (gen (Fin.natAdd 3 j))).prod = mk B := by
        rw [hB, map_list_prod, List.map_ofFn]; rfl
      rw [hl, mul_assoc, ← mul_left_cancel_iff (a := mk A), ← mul_assoc, ← hAB, ← mul_assoc,
        last_mul_last, one_mul, mul_one]

/-- The map to the amalgam is injective. -/
theorem ofAmalgam_toAmalgam (m : ℕ) (g : SphereOrbifold (3 + m)) :
    ofAmalgam m (toAmalgam m g) = g := by
  obtain ⟨g, rfl⟩ := mk_surjective g
  refine DFunLike.congr_fun (InvolutionProduct.hom_ext
    (f := (ofAmalgam m).comp ((toAmalgam m).comp mk)) (g := mk) fun i => ?_) g
  induction i using Fin.addCases with
  | left i => simp [toAmalgam, toAmalgamHom, ofAmalgam, factorHom]
  | right j => simp [toAmalgam, toAmalgamHom, ofAmalgam, factorHom]

/-- **The last involution is its own centraliser.** -/
theorem eq_one_or_eq_last_of_commute (hn : 5 ≤ n) {g : SphereOrbifold n}
    (h : Commute g (last n)) : g = 1 ∨ g = last n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  have h2 := h.map (toAmalgam m)
  have himg : toAmalgam m (last (3 + m)) = PushoutI.of (φ := cut m) true (gen (Fin.last m)) :=
    toAmalgamHom_allProd m
  rw [himg] at h2
  have hne : (0 : Fin (m + 1)) ≠ Fin.last m := by
    rw [Ne, Fin.ext_iff]; simp; omega
  obtain ⟨a, ha⟩ := PushoutI.mem_range_of_commute (cut_injective (by omega))
    (conj_notMem_range (m := m) (b := true) (i := (0 : Fin (m + 1))) (j := Fin.last m)
      (by simp [coord_gen, hne.symm]; decide)) h2
  have h3 : Commute a (gen (Fin.last m)) := by
    refine PushoutI.of_injective (cut_injective (by omega)) true ?_
    rw [map_mul, map_mul, ha]
    exact h2
  rw [← ofAmalgam_toAmalgam m g, ← ofAmalgam_toAmalgam m (last (3 + m)), himg, ← ha]
  rcases eq_one_or_eq_gen_of_commute h3 with rfl | rfl
  · exact .inl (by rw [map_one, map_one])
  · exact .inr rfl

/-- **Nothing commutes with all even elements but `1`.** -/
theorem eq_one_of_commute_even (hn : 5 ≤ n) (hodd : Odd n) {g : SphereOrbifold n}
    (h : ∀ u, parity u = 1 → Commute g u) : g = 1 := by
  have hp := parity_last hodd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  have hm : 2 ≤ m := by omega
  have hinj := cut_injective (show 1 ≤ m by omega)
  have hh : ∀ x y : Multiplicative (ZMod 2), x = ofAdd 1 → y = ofAdd 1 →
      x * y = 1 := by
    rintro _ _ rfl rfl
    decide
  -- the two test elements
  set a : InvolutionProduct (Fin 3) := gen 0 * gen 1
  set b : InvolutionProduct (Fin (m + 1)) := gen 0 * gen (Fin.last m)
  have hA : toAmalgam m (mk (gen (Fin.castAdd m 0) * gen (Fin.castAdd m 1))) =
      PushoutI.of (φ := cut m) false a := by
    simp [toAmalgam, toAmalgamHom, a]
  have hB : toAmalgam m (mk (gen (Fin.natAdd 3 (⟨0, by omega⟩ : Fin m))) * last (3 + m)) =
      PushoutI.of (φ := cut m) true b := by
    rw [map_mul, show toAmalgam m (last (3 + m)) = _ from toAmalgamHom_allProd m,
      toAmalgam, descend_mk, toAmalgamHom, lift_gen, Fin.addCases_right, ← map_mul]
    rfl
  have hcA := (h (mk (gen (Fin.castAdd m 0) * gen (Fin.castAdd m 1)))
    (by rw [map_mul, map_mul]; exact hh _ _ (by simp) (by simp))).map (toAmalgam m)
  have hcB := (h (mk (gen (Fin.natAdd 3 (⟨0, by omega⟩ : Fin m))) * last (3 + m))
    (by rw [map_mul]; exact hh _ _ (by simp) hp)).map (toAmalgam m)
  rw [hA] at hcA
  rw [hB] at hcB
  have ha : ∀ u, u * a * u⁻¹ ∉ (cut m false).range :=
    conj_notMem_range (m := m) (b := false) (i := (0 : Fin 3)) (j := 2) (by simp [a, coord_gen])
  have h1 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by rw [Ne, Fin.ext_iff]; simp; omega
  have h0 : (0 : Fin (m + 1)) ≠ Fin.last m := by rw [Ne, Fin.ext_iff]; simp; omega
  have hb : ∀ u, u * b * u⁻¹ ∉ (cut m true).range :=
    conj_notMem_range (m := m) (b := true) (i := (0 : Fin (m + 1))) (j := (⟨1, by omega⟩ : Fin (m + 1)))
      (by simp [b, coord_gen, h1.symm, h0.symm, Fin.ext_iff])
  have hmem : toAmalgam m g ∈
      (PushoutI.of (φ := cut m) false).range ⊓ (PushoutI.of (φ := cut m) true).range :=
    ⟨PushoutI.mem_range_of_commute hinj (i := false) ha hcA,
      PushoutI.mem_range_of_commute hinj (i := true) hb hcB⟩
  rw [PushoutI.inf_of_range_eq_base_range hinj Bool.false_ne_true] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hza : Commute (cut m false z) a := by
    rw [← hz, ← PushoutI.of_apply_eq_base (cut m) false] at hcA
    exact PushoutI.of_injective hinj false
      (((map_mul _ _ _).trans hcA.eq).trans (map_mul _ _ _).symm)
  have hz0 : z = 1 := by
    have hP2 : (([0, 1] : List (Fin 3)).map gen).prod = a := by simp [a]
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute
      (P := [(0 : Fin 3), 1]) (by decide) le_rfl (g := cut m false z) (hP2.symm ▸ hza))
    rw [hP2] at hl
    -- killing the first generator leaves a translation and a reflection
    have hP : dihedral (1 : Fin 3) 2 (allProd 3) = Equiv.addRight (-1 : ℤ) := by
      rw [allProd, map_list_prod, List.map_ofFn]
      exact Equiv.ext fun t => by simp [List.ofFn_succ, dihedral_gen, sub_eq_add_neg]
    have hA1 : dihedral (1 : Fin 3) 2 a = Equiv.neg ℤ := by
      simp [a, dihedral_gen]
    have h12 := congrArg (fun u => dihedral (1 : Fin 3) 2 u 0) hl
    simp only [cut, zpowersHom_apply, map_zpow, hP, hA1] at h12
    have hfix : (Equiv.neg ℤ ^ l) (0 : ℤ) = 0 :=
      Function.IsFixedPt.perm_zpow (e := Equiv.neg ℤ) (x := (0 : ℤ)) neg_zero l
    rw [hfix, zpow_addRight_zero] at h12
    exact toAdd_eq_zero.1 (by omega)
  rw [← ofAmalgam_toAmalgam m g, ← hz, hz0, map_one, map_one]

end SphereOrbifold
