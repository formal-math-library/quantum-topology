/-
The half twists of the orbifold group of the sphere with six cone points of order two.
-/
import Canon.Lemmas.Braid.SphereOrbifold
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Half twists on the orbifold group of the sphere with six cone points

`Δ = SphereOrbifold 5` has six involutions `x_0, …, x_5` with product `1`, here indexed
periodically by all natural numbers, and an automorphism of order six shifting them.  The half
twist of the pair `(x_{k-1}, x_k)` maps `x_{k-1} ↦ x_{k-1} x_k x_{k-1}`, `x_k ↦ x_{k-1}` and
fixes the other four; all six half twists are carried into each other by the shift.  They satisfy
the relations of the spherical braid group in the form in which they hold for automorphisms.

## Main definitions

* `SphereOrbifold.point`: the six involutions.
* `SphereOrbifold.rot`: the shift.
* `SphereOrbifold.halfTwist`: the half twists.
* `SphereOrbifold.edge`: the even elements `a k = x_{k-1} x_k`.

## Main results

* `SphereOrbifold.halfTwist_braid`, `SphereOrbifold.commute_halfTwist`: the braid relations.
* `SphereOrbifold.descending_mul_ascending`, `SphereOrbifold.ascending_pow_six`,
  `SphereOrbifold.ascendingFour_pow_five`, `SphereOrbifold.halfTwist_zero_mul_ascending`: the
  values of the distinguished products.
* `SphereOrbifold.eq_conj_of_eqOn_even`: a map that is a conjugation on the even elements is one.
* `SphereOrbifold.eq_one_of_halfTwist_fixed`: the even elements fixed by four half twists.
-/

noncomputable section

namespace SphereOrbifold

open InvolutionProduct Multiplicative

/-! ### The six involutions -/

/-- The product of the five generators, written out. -/
theorem allProd_five :
    allProd 5 = gen 0 * (gen 1 * (gen 2 * (gen 3 * gen (4 : Fin 5)))) := by
  simp [allProd, List.ofFn_succ]

/-- The six involutions, indexed periodically: `x_k` for `k % 6 < 5`, and the last one. -/
def point (k : ℕ) : SphereOrbifold 5 :=
  if h : k % 6 < 5 then mk (gen ⟨k % 6, h⟩) else last 5

/-- The involutions are periodic of period six. -/
theorem point_mod (k : ℕ) : point (k % 6) = point k := by simp [point]

/-- The involutions are periodic of period six, one step. -/
theorem point_add_six (k : ℕ) : point (k + 6) = point k := by simp [point]

/-- The involution depends on the index modulo six. -/
theorem point_congr {a b : ℕ} (h : a % 6 = b % 6) : point a = point b := by
  rw [← point_mod a, h, point_mod]

/-- The first five involutions are the generators. -/
theorem point_val (i : Fin 5) : point i.val = mk (gen i) := by
  have : i.val % 6 = i.val := Nat.mod_eq_of_lt (by omega)
  simp [point, this, i.isLt]

/-- The sixth involution is the last one. -/
theorem point_five : point 5 = last 5 := by simp [point]

/-- An involution squares to one. -/
@[simp]
theorem point_mul_self (k : ℕ) : point k * point k = 1 := by
  rw [point]
  split
  · rw [← map_mul, gen_mul_gen, map_one]
  · exact last_mul_last

/-- An involution is its own inverse. -/
@[simp]
theorem point_inv (k : ℕ) : (point k)⁻¹ = point k := inv_eq_of_mul_eq_one_right (point_mul_self k)

/-- Two equal involutions cancel. -/
@[simp]
theorem point_mul_cancel_left (k : ℕ) (y : SphereOrbifold 5) : point k * (point k * y) = y := by
  rw [← mul_assoc, point_mul_self, one_mul]

/-- The involutions are odd. -/
@[simp]
theorem parity_point (k : ℕ) : parity (point k) = ofAdd 1 := by
  rw [point]
  split
  · simp
  · exact parity_last (by decide)

/-- The last involution is the product of the others. -/
theorem point_five_eq : point 5 = point 0 * (point 1 * (point 2 * (point 3 * point 4))) := by
  refine point_five.trans ((congrArg mk allProd_five).trans ?_)
  simp [point]

/-- The product of the last five involutions is the first. -/
theorem point_one_mul : point 1 * (point 2 * (point 3 * (point 4 * point 5))) = point 0 := by
  have h := point_five_eq
  calc _ = point 0 * (point 0 * (point 1 * (point 2 * (point 3 * point 4))) * point 5) := by
        simp [mul_assoc]
    _ = point 0 := by rw [← h, point_mul_self, mul_one]

/-- Homomorphisms that agree on the first five involutions are equal. -/
theorem hom_ext_point {G : Type*} [Group G] {f g : SphereOrbifold 5 →* G}
    (h : ∀ k < 5, f (point k) = g (point k)) : f = g := by
  refine MonoidHom.ext fun y => ?_
  obtain ⟨y, rfl⟩ := mk_surjective y
  refine DFunLike.congr_fun (InvolutionProduct.hom_ext (f := f.comp mk) (g := g.comp mk)
    fun i => ?_) y
  simpa [point_val] using h i.val i.isLt

/-- Automorphisms that agree on the first five involutions are equal. -/
theorem mulAut_ext_point {f g : MulAut (SphereOrbifold 5)}
    (h : ∀ k < 5, f (point k) = g (point k)) : f = g :=
  MulEquiv.toMonoidHom_injective (hom_ext_point (f := f.toMonoidHom) (g := g.toMonoidHom) h)

/-- The six involutions are pairwise not conjugate. -/
theorem point_eq_of_isConj {a b : ℕ} (h : IsConj (point a) (point b)) : a % 6 = b % 6 := by
  unfold point at h
  split_ifs at h with ha hb hb
  · exact congrArg Fin.val (eq_of_isConj h)
  · exact absurd h (not_isConj_last (by norm_num) _)
  · exact absurd h.symm (not_isConj_last (by norm_num) _)
  · omega

/-! ### The shift -/

/-- The shift `x_k ↦ x_{k+1}` as a homomorphism. -/
def rotHom : SphereOrbifold 5 →* SphereOrbifold 5 :=
  descend (InvolutionProduct.lift (fun i => point (i.val + 1)) fun _ => point_mul_self _) (by
    have h : InvolutionProduct.lift (fun i : Fin 5 => point (i.val + 1))
        (fun _ => point_mul_self _) (allProd 5) = point 0 := by
      refine (congrArg _ allProd_five).trans ?_
      simp [point_one_mul]
    exact (congrArg₂ (· * ·) h h).trans (point_mul_self 0))

/-- The values of the shift. -/
theorem rotHom_point (k : ℕ) : rotHom (point k) = point (k + 1) := by
  have hk : k % 6 < 5 ∨ k % 6 = 5 := by omega
  rcases hk with hk | hk
  · rw [← point_mod k, ← point_mod (k + 1), show (k + 1) % 6 = k % 6 + 1 by omega]
    conv_lhs => rw [show point (k % 6) = mk (gen ⟨k % 6, hk⟩) by simp [point, hk]]
    simp [rotHom]
  · rw [← point_mod k, ← point_mod (k + 1), hk, show (k + 1) % 6 = 0 by omega, point_five_eq]
    simp only [map_mul]
    rw [show rotHom (point 0) = point 1 by simp [rotHom, point],
      show rotHom (point 1) = point 2 by simp [rotHom, point],
      show rotHom (point 2) = point 3 by simp [rotHom, point],
      show rotHom (point 3) = point 4 by simp [rotHom, point],
      show rotHom (point 4) = point 5 by simp [rotHom, point]]
    exact point_one_mul

/-- The shift `x_k ↦ x_{k+1}`. -/
def rot : MulAut (SphereOrbifold 5) :=
  MonoidHom.toMulEquiv rotHom (rotHom.comp (rotHom.comp (rotHom.comp (rotHom.comp rotHom))))
    (hom_ext_point fun k _ => by simp [rotHom_point, point_add_six])
    (hom_ext_point fun k _ => by simp [rotHom_point, point_add_six])

/-- The value of the shift. -/
@[simp]
theorem rot_point (k : ℕ) : rot (point k) = point (k + 1) := rotHom_point k

/-- The values of the powers of the shift. -/
@[simp]
theorem rot_pow_point (j k : ℕ) : (rot ^ j) (point k) = point (k + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', MulAut.mul_apply, ih, rot_point, add_assoc]

/-- The shift has order six. -/
theorem rot_pow_six : rot ^ 6 = 1 :=
  mulAut_ext_point fun k _ => by rw [rot_pow_point, point_add_six, MulAut.one_apply]

/-! ### The half twists -/

/-- The half twist of the first pair as a homomorphism, in either direction. -/
def firstTwistHom (a b : Fin 5) (h : twist a b (allProd 5) = allProd 5) :
    SphereOrbifold 5 →* SphereOrbifold 5 :=
  descend (mk.comp (twist a b)) (by rw [MonoidHom.comp_apply, h]; exact last_mul_last)

/-- The half twist of `(x_0, x_1)`. -/
def firstTwist : MulAut (SphereOrbifold 5) :=
  MonoidHom.toMulEquiv
    (firstTwistHom 0 1 (by rw [allProd_five]; simp [twist, mul_assoc]))
    (firstTwistHom 1 0 (by rw [allProd_five]; simp [twist, mul_assoc]))
    (hom_ext_point fun k hk => by
      rw [show point k = mk (gen ⟨k, hk⟩) from point_val ⟨k, hk⟩]
      simp [firstTwistHom, twist_twist (show (0 : Fin 5) ≠ 1 by decide)])
    (hom_ext_point fun k hk => by
      rw [show point k = mk (gen ⟨k, hk⟩) from point_val ⟨k, hk⟩]
      simp [firstTwistHom, twist_twist (show (1 : Fin 5) ≠ 0 by decide)])

/-- The values of the half twist of the first pair. -/
theorem firstTwist_point {i : ℕ} (hi : i < 6) :
    firstTwist (point i) =
      if i = 0 then point 0 * point 1 * point 0 else if i = 1 then point 0 else point i := by
  have h5 : ∀ k (hk : k < 5), firstTwist (point k) = mk (twist 0 1 (gen ⟨k, hk⟩)) := fun k hk => by
    rw [show point k = mk (gen ⟨k, hk⟩) from point_val ⟨k, hk⟩]
    rfl
  have hp : ∀ (k : ℕ) (hk : k < 5), mk (gen (⟨k, hk⟩ : Fin 5)) = point k := fun k hk =>
    (point_val ⟨k, hk⟩).symm
  interval_cases i
  · rw [h5 0 (by norm_num)]
    simp [twist, ← hp]
  · rw [h5 1 (by norm_num)]
    simp [twist, ← hp]
  · rw [h5 2 (by norm_num)]
    simp [twist, ← hp]
  · rw [h5 3 (by norm_num)]
    simp [twist, ← hp]
  · rw [h5 4 (by norm_num)]
    simp [twist, ← hp]
  · rw [point_five]
    show mk (twist (0 : Fin 5) 1 (allProd 5)) = _
    have h : twist (0 : Fin 5) 1 (allProd 5) = allProd 5 := by
      rw [allProd_five]; simp [twist, mul_assoc]
    exact congrArg mk h

/-- The half twist of the pair `(x_{k-1}, x_k)`, indices modulo six. -/
def halfTwist (k : ℕ) : MulAut (SphereOrbifold 5) :=
  rot ^ (k + 5) * firstTwist * (rot ^ (k + 5))⁻¹

/-- Shifting by `j` carries the half twist `k` to the half twist `k + j`. -/
theorem halfTwist_add (k j : ℕ) :
    halfTwist (k + j) = MulAut.conj (rot ^ j) (halfTwist k) := by
  rw [MulAut.conj_apply, halfTwist, halfTwist, show k + j + 5 = j + (k + 5) by omega, pow_add]
  simp [mul_assoc]

/-- The half twists are periodic of period six. -/
theorem halfTwist_add_six (k : ℕ) : halfTwist (k + 6) = halfTwist k := by
  simp [halfTwist_add, rot_pow_six]

/-- The values of the half twists. -/
theorem halfTwist_point (k m : ℕ) :
    halfTwist k (point m) =
      if m % 6 = (k + 5) % 6 then point (m % 6) * point ((m + 1) % 6) * point (m % 6)
      else if m % 6 = k % 6 then point ((m + 5) % 6) else point (m % 6) := by
  simp only [point_mod]
  obtain ⟨i, hi, hm⟩ : ∃ i < 6, point m = (rot ^ (k + 5)) (point i) :=
    ⟨(m + 5 * (k + 5)) % 6, Nat.mod_lt _ (by norm_num), by
      rw [rot_pow_point, ← point_mod m, ← point_mod (_ + (k + 5))]
      congr 1
      omega⟩
  have hmi : m % 6 = (i + (k + 5)) % 6 := by
    rw [rot_pow_point] at hm
    exact point_eq_of_isConj (hm ▸ IsConj.refl _)
  have h1 : point (m + 1) = point (i + 1 + (k + 5)) := by
    rw [← point_mod, ← point_mod (i + 1 + _)]
    congr 1
    omega
  have h2 : point (m + 5) = point (i + 5 + (k + 5)) := by
    rw [← point_mod, ← point_mod (i + 5 + _)]
    congr 1
    omega
  rw [hm, halfTwist, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self,
    firstTwist_point hi, h1, h2]
  split_ifs <;> first | omega | skip
  all_goals subst_vars
  all_goals simp only [map_mul, rot_pow_point]
  all_goals first | rfl | exact point_congr (by omega)

/-- A half twist permutes the six classes of involutions by a transposition. -/
theorem isConj_halfTwist_point (k m : ℕ) :
    IsConj (halfTwist k (point m)) (point
      (if m % 6 = (k + 5) % 6 then k else if m % 6 = k % 6 then k + 5 else m)) := by
  rw [halfTwist_point]
  simp only [point_mod]
  split_ifs with h h'
  · refine isConj_iff.2 ⟨point m, ?_⟩
    simp only [point_inv, mul_assoc, point_mul_cancel_left, point_mul_self, mul_one]
    rw [← point_mod, ← point_mod k]
    congr 1
    omega
  · rw [← point_mod, ← point_mod (k + 5), show (m + 5) % 6 = (k + 5) % 6 by omega]
  · exact IsConj.refl _

/-- The first four half twists are the substitutions of neighbouring pairs of generators. -/
theorem halfTwist_mk (i : Fin 4) (g : InvolutionProduct (Fin 5)) :
    halfTwist (i.val + 1) (mk g) = mk (twist i.castSucc i.succ g) := by
  suffices h : ∀ j, halfTwist (i.val + 1) (mk (gen j)) = mk (twist i.castSucc i.succ (gen j)) by
    have e := InvolutionProduct.hom_ext
      (f := (halfTwist (i.val + 1)).toMonoidHom.comp mk) (g := mk.comp (twist i.castSucc i.succ))
      fun j => by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        exact h j
    have e' := DFunLike.congr_fun e g
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at e'
    exact e' 
  intro j
  have hi := i.isLt
  have hj := j.isLt
  rw [← point_val, halfTwist_point]
  by_cases ha : j = i.castSucc
  · subst ha
    rw [twist_left, map_mul, map_mul, ← point_val, ← point_val, if_pos (by simp; omega)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (point_congr (by simp))
      (point_congr (by simp))) (point_congr (by simp))
  by_cases hb : j = i.succ
  · subst hb
    rw [twist_right (Fin.castSucc_lt_succ (i := i)).ne, ← point_val, if_neg (by simp; omega),
      if_pos (by simp)]
    exact point_congr (by simp; omega)
  · rw [twist_of_ne ha hb, ← point_val]
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at ha hb
    rw [if_neg (by omega), if_neg (by omega)]
    exact point_congr (by omega)

/-! ### The relations -/

/-- Neighbouring half twists braid. -/
theorem halfTwist_braid (k : ℕ) :
    halfTwist k * halfTwist (k + 1) * halfTwist k =
      halfTwist (k + 1) * halfTwist k * halfTwist (k + 1) := by
  have h : halfTwist 1 * halfTwist 2 * halfTwist 1 = halfTwist 2 * halfTwist 1 * halfTwist 2 :=
    mulAut_ext_point fun j hj => by
      interval_cases j <;> simp -implicitDefEqProofs [halfTwist_point, mul_assoc]
  have := congrArg (MulAut.conj (rot ^ (k + 5))) h
  rw [map_mul, map_mul, map_mul, map_mul, ← halfTwist_add, ← halfTwist_add,
    show 1 + (k + 5) = k + 6 by omega, show 2 + (k + 5) = k + 1 + 6 by omega,
    halfTwist_add_six, halfTwist_add_six] at this
  exact this

/-- Half twists of disjoint pairs commute. -/
theorem commute_halfTwist (k j : ℕ) (h2 : 2 ≤ j) (h4 : j ≤ 4) :
    Commute (halfTwist k) (halfTwist (k + j)) := by
  have h : Commute (halfTwist 1) (halfTwist (1 + j)) := mulAut_ext_point fun i hi => by
    interval_cases j <;> interval_cases i <;> simp -implicitDefEqProofs [halfTwist_point, mul_assoc]
  have := h.map (MulAut.conj (rot ^ (k + 5)))
  rwa [← halfTwist_add, ← halfTwist_add, show 1 + (k + 5) = k + 6 by omega,
    show 1 + j + (k + 5) = k + j + 6 by omega, halfTwist_add_six, halfTwist_add_six] at this

/-- The ascending product of the five half twists is the shift followed by a conjugation. -/
theorem ascending_eq :
    halfTwist 1 * halfTwist 2 * halfTwist 3 * halfTwist 4 * halfTwist 5 =
      MulAut.conj (point 0) * rot :=
  mulAut_ext_point fun k hk => by interval_cases k <;> simp -implicitDefEqProofs [halfTwist_point, mul_assoc]

/-- The descending product of the five half twists is the inverse of the shift. -/
theorem descending_eq :
    halfTwist 5 * halfTwist 4 * halfTwist 3 * halfTwist 2 * halfTwist 1 = rot⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (mulAut_ext_point fun k hk => by interval_cases k <;> simp -implicitDefEqProofs [halfTwist_point, mul_assoc])

/-- The hyperelliptic product is conjugation by the last involution. -/
theorem descending_mul_ascending :
    halfTwist 5 * halfTwist 4 * halfTwist 3 * halfTwist 2 * halfTwist 1 *
        (halfTwist 1 * halfTwist 2 * halfTwist 3 * halfTwist 4 * halfTwist 5) =
      MulAut.conj (last 5) := by
  rw [ascending_eq, descending_eq, ← point_five]
  refine mulAut_ext_point fun k _ => rot.injective ?_
  simp -implicitDefEqProofs [point_add_six]

/-- The sixth power of the ascending product is the identity. -/
theorem ascending_pow_six :
    (halfTwist 1 * halfTwist 2 * halfTwist 3 * halfTwist 4 * halfTwist 5) ^ 6 = 1 := by
  rw [ascending_eq]
  have key : ∀ j, (MulAut.conj (point 0) * rot) ^ j =
      MulAut.conj ((List.range j).map point).prod * rot ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      refine mulAut_ext_point fun k _ => ?_
      rw [pow_succ, ih]
      simp -implicitDefEqProofs [List.range_succ, mul_assoc, add_assoc, add_comm 1 j]
  rw [key, rot_pow_six, mul_one]
  have : ((List.range 6).map point).prod = 1 := by
    simp -implicitDefEqProofs [List.range_succ]
    rw [point_one_mul, point_mul_self]
  rw [this, map_one]

/-- The fifth power of the product of the first four half twists is conjugation by the last
involution. -/
theorem ascendingFour_pow_five :
    (halfTwist 1 * halfTwist 2 * halfTwist 3 * halfTwist 4) ^ 5 = MulAut.conj (last 5) := by
  refine mulAut_ext_point fun k hk => ?_
  rw [← point_five, MulAut.conj_apply]
  conv_rhs => rw [point_five_eq]
  interval_cases k <;> simp -implicitDefEqProofs [halfTwist_point, pow_succ, mul_assoc]

/-- The half twist of the pair `(x_5, x_0)` is carried to the fifth one by the ascending product,
up to an even inner automorphism. -/
theorem halfTwist_zero_mul_ascending :
    halfTwist 0 * (halfTwist 1 * halfTwist 2 * halfTwist 3 * halfTwist 4 * halfTwist 5) =
      MulAut.conj (point 5 * point 0) *
        (halfTwist 1 * halfTwist 2 * halfTwist 3 * halfTwist 4 * halfTwist 5 * halfTwist 5) := by
  rw [ascending_eq]
  refine mulAut_ext_point fun k hk => ?_
  interval_cases k <;>
    simp -implicitDefEqProofs [halfTwist_point, mul_assoc,
      show point 6 = point 0 from point_congr rfl]

/-- A homomorphism that is conjugation by `g` on the even elements is conjugation by `g`. -/
theorem eq_conj_of_eqOn_even {f : SphereOrbifold 5 →* SphereOrbifold 5} {g : SphereOrbifold 5}
    (h : ∀ u, parity u = 1 → f u = g * u * g⁻¹) (y : SphereOrbifold 5) :
    f y = g * y * g⁻¹ := by
  have key : y⁻¹ * (g⁻¹ * f y * g) = 1 := by
    refine eq_one_of_commute_even le_rfl (by decide) fun u hu => ?_
    have h1 := h (y * u * y⁻¹) (by simp -implicitDefEqProofs [hu, mul_comm (parity y)])
    rw [map_mul, map_mul, map_inv, h u hu] at h1
    show y⁻¹ * (g⁻¹ * f y * g) * u = u * (y⁻¹ * (g⁻¹ * f y * g))
    calc y⁻¹ * (g⁻¹ * f y * g) * u
        = y⁻¹ * g⁻¹ * (f y * (g * u * g⁻¹) * (f y)⁻¹) * f y * g := by group
      _ = y⁻¹ * g⁻¹ * (g * (y * u * y⁻¹) * g⁻¹) * f y * g := by rw [h1]
      _ = u * (y⁻¹ * (g⁻¹ * f y * g)) := by group
  calc f y = g * y * (y⁻¹ * (g⁻¹ * f y * g)) * g⁻¹ := by group
    _ = g * y * g⁻¹ := by rw [key, mul_one]

/-! ### The even elements -/

/-- The even element `a k = x_{k-1} x_k`. -/
def edge (k : ℕ) : SphereOrbifold 5 := point ((k + 5) % 6) * point (k % 6)

/-- The element `a k` is even. -/
@[simp]
theorem parity_edge (k : ℕ) : parity (edge k) = 1 := by
  simp -implicitDefEqProofs [edge, ← ofAdd_add, CharTwo.add_self_eq_zero]

/-- The elements `a k` are periodic of period six. -/
theorem edge_mod (k : ℕ) : edge (k % 6) = edge k := by simp -implicitDefEqProofs [edge]

/-- The half twists are periodic of period six. -/
theorem halfTwist_mod (k : ℕ) : halfTwist (k % 6) = halfTwist k := by
  conv_rhs => rw [← Nat.mod_add_div k 6]
  induction k / 6 with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, halfTwist_add_six, ← ih]

/-- A half twist multiplies the following `a` by its own. -/
theorem halfTwist_edge_succ (k : ℕ) : halfTwist k (edge (k + 1)) = edge k * edge (k + 1) := by
  rw [← halfTwist_mod, ← edge_mod k, ← edge_mod (k + 1), Nat.add_mod k 1 6]
  have := Nat.mod_lt k (show 6 > 0 by norm_num)
  interval_cases k % 6 <;> simp -implicitDefEqProofs [edge, halfTwist_point, mul_assoc]

/-- A half twist multiplies the preceding `a` by the inverse of its own. -/
theorem halfTwist_succ_edge (k : ℕ) :
    halfTwist (k + 1) (edge k) = edge k * (edge (k + 1))⁻¹ := by
  rw [← halfTwist_mod, ← edge_mod k, ← edge_mod (k + 1), Nat.add_mod k 1 6]
  have := Nat.mod_lt k (show 6 > 0 by norm_num)
  interval_cases k % 6 <;> simp -implicitDefEqProofs [edge, halfTwist_point, mul_assoc]

/-- The other `a` are fixed, the own one included. -/
theorem halfTwist_edge_of_ne {k m : ℕ} (h1 : m % 6 ≠ (k + 1) % 6) (h5 : m % 6 ≠ (k + 5) % 6) :
    halfTwist k (edge m) = edge m := by
  rw [← halfTwist_mod, ← edge_mod m]
  rw [Nat.add_mod] at h1 h5
  have := Nat.mod_lt k (show 6 > 0 by norm_num)
  have := Nat.mod_lt m (show 6 > 0 by norm_num)
  interval_cases k % 6 <;> interval_cases m % 6 <;>
    first | omega | simp -implicitDefEqProofs [edge, halfTwist_point, mul_assoc]

/-- **An even element fixed by the first four half twists is trivial.** -/
theorem eq_one_of_halfTwist_fixed {g : SphereOrbifold 5} (hg : parity g = 1)
    (h : ∀ k, 1 ≤ k → k ≤ 4 → halfTwist k g = g) : g = 1 := by
  have hq : (halfTwist 1 * halfTwist 2 * halfTwist 3 * halfTwist 4) g = g := by
    simp -implicitDefEqProofs [h 1, h 2, h 3, h 4]
  have h5 : ∀ j : ℕ, ((halfTwist 1 * halfTwist 2 * halfTwist 3 * halfTwist 4) ^ j) g = g :=
    fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, MulAut.mul_apply, hq, ih]
  have hc := h5 5
  rw [ascendingFour_pow_five, MulAut.conj_apply, last_inv] at hc
  have hcomm : Commute g (last 5) := by
    show g * last 5 = last 5 * g
    conv_lhs => rw [← hc]
    simp -implicitDefEqProofs [mul_assoc]
  rcases eq_one_or_eq_last_of_commute le_rfl hcomm with h' | h'
  · exact h'
  · exact absurd (h' ▸ hg) (by rw [parity_last (by decide)]; decide)

end SphereOrbifold
