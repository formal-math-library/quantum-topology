import Canon.Lemmas.Braid.Dehornoy.Order
import Canon.Lemmas.OrderedGroup.ConeConstructions
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Uncountably many left-orderings of the braid groups

For `n ≥ 3` the braid group `B_n` has uncountably many strict total orders that are invariant
under multiplication on the left (`Braid.BraidGroup.not_countable_leftInvariant`). The proof has
three steps.

## A family of positive cones of the braid group on three strands

The braid group on three strands acts on the plane `ℤ × ℤ` by affine maps: `σ 0` acts by the
automorphism `(x, y) ↦ (-y, x + y)` of order six, and `σ 1` by the same automorphism followed by
the translation by `(1, 0)`. The braids of exponent sum zero act by translations, and every
translation occurs. Comparing braids first by their exponent sum, then, for a real number `t`, by
the value `x + t * y` of a linear form on the translation `(x, y)`, and last by the Dehornoy
ordering gives a positive cone of the group for every `t`, and the cones of different numbers are
different.

## The braid group on three strands inside the braid group on `n` strands

The last two Artin generators of `B_n` satisfy the braid relation, so they define a homomorphism
`Braid.BraidGroup.shift` from `B_3` to `B_n`. On words it adds `n - 3` to the index of every
letter. It is injective, because it sends a `σ_i`-positive word to a `σ`-positive word, which
does not represent the trivial braid. Its image is convex for the Dehornoy ordering: the
product, on either side, of a `σ`-positive braid outside the image with a braid of the image is
`σ`-positive.

## Replacing the cone on the image

So the positive cone of the Dehornoy ordering may be changed inside the image of the shift:
replacing it there by the image of any positive cone of `B_3` gives a positive cone of `B_n`. The
cones `Braid.BraidGroup.threeCone t` of `B_3`, for `t` real, are pairwise distinct, and so are
the cones of `B_n` that they give.

## Main definitions and results

* `Braid.BraidGroup.toAffine`: the action on the plane, as a homomorphism to a semidirect
  product of `ℤ × ℤ` with the integers.
* `Braid.BraidGroup.threeCone t`: the positive cone of the real number `t`.
* `Braid.BraidGroup.threeCone_mul`, `Braid.BraidGroup.one_notMem_threeCone`,
  `Braid.BraidGroup.threeCone_total`: it is closed under products, does not contain the trivial
  braid, and contains every other braid or its inverse.
* `Braid.BraidGroup.threeCone_injective`: different numbers give different cones.
* `Braid.BraidGroup.shift`: the homomorphism from `B_3` to `B_n` onto the subgroup of the last
  two generators, with `Braid.BraidGroup.shift_injective` and
  `Braid.BraidGroup.mul_pos_of_notMem_range_shift`.
* `Braid.BraidGroup.not_countable_leftInvariant`: the left-orderings of `B_n`, `n ≥ 3`, form an
  uncountable set.

Words are lists of letters; the letter `(j, true)` is the generator `σ j` and the letter
`(j, false)` is its inverse.
-/

namespace Braid

namespace BraidGroup

/-! ### A family of positive cones of the braid group on three strands -/

/-- The automorphism `(x, y) ↦ (-y, x + y)` of `ℤ × ℤ`, of order six. -/
def rotSix : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun v := (-v.2, v.1 + v.2)
  invFun v := (v.1 + v.2, -v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' v w := by ext <;> simp <;> ring

/-- The action of the integers on `ℤ × ℤ` by the powers of `rotSix`. -/
def rotSixHom : Multiplicative ℤ →* MulAut (Multiplicative (ℤ × ℤ)) :=
  zpowersHom _ (AddEquiv.toMultiplicative rotSix)

/-- The generator of the integers acts on `ℤ × ℤ` by `(x, y) ↦ (-y, x + y)`. -/
theorem rotSixHom_ofAdd_one (v : ℤ × ℤ) :
    rotSixHom (Multiplicative.ofAdd 1) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (-v.2, v.1 + v.2) := by
  simp [rotSixHom, zpowersHom_apply]
  rfl

/-- The product of an element with second component the generator with any element, in the
semidirect product of `ℤ × ℤ` with the integers acting by the powers of `rotSix`. -/
theorem mk_ofAdd_one_mul (v w : ℤ × ℤ) (k : Multiplicative ℤ) :
    (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd 1⟩ :
        Multiplicative (ℤ × ℤ) ⋊[rotSixHom] Multiplicative ℤ) * ⟨Multiplicative.ofAdd w, k⟩ =
      ⟨Multiplicative.ofAdd (v.1 - w.2, v.2 + (w.1 + w.2)), Multiplicative.ofAdd 1 * k⟩ := by
  refine SemidirectProduct.ext ?_ rfl
  rw [SemidirectProduct.mul_left, rotSixHom_ofAdd_one, ← ofAdd_add]
  congr 1

/-- The homomorphism from the braid group on three strands to the semidirect product of `ℤ × ℤ`
with the integers acting by the powers of `rotSix`, that sends `σ 0` to `((0, 0), 1)` and `σ 1`
to `((1, 0), 1)`: the braid group acts on the plane by affine maps with linear parts the powers
of a rotation of order six. -/
def toAffine : BraidGroup 3 →* Multiplicative (ℤ × ℤ) ⋊[rotSixHom] Multiplicative ℤ :=
  lift (fun i => ⟨Multiplicative.ofAdd ((i.val : ℤ), 0), Multiplicative.ofAdd 1⟩)
    (fun i j h => absurd h (by have := j.isLt; omega))
    (fun i j h => by
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : j.val = 1 := by omega
      rw [mul_assoc, mul_assoc, mk_ofAdd_one_mul, mk_ofAdd_one_mul, mk_ofAdd_one_mul,
        mk_ofAdd_one_mul, hi, hj]
      simp)

/-- The image of an Artin generator: `σ i` goes to `((i, 0), 1)`. -/
theorem toAffine_σ (i : Fin (3 - 1)) :
    toAffine (σ i) = ⟨Multiplicative.ofAdd ((i.val : ℤ), 0), Multiplicative.ofAdd 1⟩ :=
  lift_σ _ _ _ i

/-- The product of a translation with any element, in the semidirect product of `ℤ × ℤ` with the
integers acting by the powers of `rotSix`. -/
theorem inl_ofAdd_mul (v w : ℤ × ℤ) (k : Multiplicative ℤ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd v) :
        Multiplicative (ℤ × ℤ) ⋊[rotSixHom] Multiplicative ℤ) * ⟨Multiplicative.ofAdd w, k⟩ =
      ⟨Multiplicative.ofAdd (v + w), k⟩ := by
  refine SemidirectProduct.ext ?_ ?_
  · simp [ofAdd_add]
  · simp

/-- The braid `σ 1 * (σ 0)⁻¹` acts as the translation by `(1, 0)`. -/
theorem toAffine_σ_one_mul_inv :
    toAffine (σ 1 * (σ 0)⁻¹) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) := by
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, toAffine_σ, toAffine_σ, inl_ofAdd_mul]
  simp

/-- The braid `σ 0 * σ 1 * (σ 0)⁻¹ * (σ 0)⁻¹` acts as the translation by `(0, 1)`. -/
theorem toAffine_σ_zero_mul_σ_one_mul_inv_mul_inv :
    toAffine (σ 0 * σ 1 * (σ 0)⁻¹ * (σ 0)⁻¹) =
      SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by
  rw [map_mul, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul,
    toAffine_σ, toAffine_σ, inl_ofAdd_mul, mk_ofAdd_one_mul, mk_ofAdd_one_mul]
  simp

/-- The braid `(σ 1 * (σ 0)⁻¹) ^ a * (σ 0 * σ 1 * (σ 0)⁻¹ * (σ 0)⁻¹) ^ b` acts as the
translation by `(a, b)`. -/
theorem toAffine_zpow_mul_zpow (a b : ℤ) :
    toAffine ((σ 1 * (σ 0)⁻¹) ^ a * (σ 0 * σ 1 * (σ 0)⁻¹ * (σ 0)⁻¹) ^ b) =
      SemidirectProduct.inl (Multiplicative.ofAdd (a, b)) := by
  rw [map_mul, map_zpow, map_zpow, toAffine_σ_one_mul_inv,
    toAffine_σ_zero_mul_σ_one_mul_inv_mul_inv, ← MonoidHom.map_zpow, ← MonoidHom.map_zpow,
    ← MonoidHom.map_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  simp

/-- The homomorphism from the braid group on three strands to the integers that is the second
component of `toAffine`; it sends both Artin generators to `1`. -/
def toAffineRight : BraidGroup 3 →* Multiplicative ℤ :=
  SemidirectProduct.rightHom.comp toAffine

/-- The value at a braid `g` of the linear form `(x, y) ↦ x + t * y` on the translation part
`(x, y)` of `toAffine g`. -/
noncomputable def slopeValue (t : ℝ) (g : BraidGroup 3) : ℝ :=
  ((Multiplicative.toAdd (toAffine g).left).1 : ℝ) +
    t * ((Multiplicative.toAdd (toAffine g).left).2 : ℝ)

/-- The linear form `slopeValue t` is additive on the kernel of `toAffineRight`: there the braids
act by translations. -/
theorem slopeValue_mul (t : ℝ) (g h : BraidGroup 3) (hg : toAffineRight g = 1)
    (_ : toAffineRight h = 1) : slopeValue t (g * h) = slopeValue t g + slopeValue t h := by
  have hg' : (toAffine g).right = 1 := hg
  simp only [slopeValue, map_mul, SemidirectProduct.mul_left, hg', map_one, MulAut.one_apply,
    toAdd_mul, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- The value of `slopeValue t` at the braid acting as the translation by `(a, b)`. -/
theorem slopeValue_zpow_mul_zpow (t : ℝ) (a b : ℤ) :
    slopeValue t ((σ 1 * (σ 0)⁻¹) ^ a * (σ 0 * σ 1 * (σ 0)⁻¹ * (σ 0)⁻¹) ^ b) = a + t * b := by
  rw [slopeValue, toAffine_zpow_mul_zpow]
  rfl

/-- The braid acting as the translation by `(a, b)` is in the kernel of `toAffineRight`. -/
theorem toAffineRight_zpow_mul_zpow (a b : ℤ) :
    toAffineRight ((σ 1 * (σ 0)⁻¹) ^ a * (σ 0 * σ 1 * (σ 0)⁻¹ * (σ 0)⁻¹) ^ b) = 1 := by
  rw [toAffineRight, MonoidHom.comp_apply, toAffine_zpow_mul_zpow]
  rfl

/-- A family of positive cones of the braid group on three strands, indexed by the real
numbers: a braid is in the cone of `t` when its exponent sum is positive, or its exponent sum is
zero, so that it acts through `toAffine` as a translation by some `(x, y)`, and `x + t * y` is
positive, or its exponent sum and `x + t * y` are zero and it is `σ`-positive. -/
noncomputable def threeCone (t : ℝ) : Set (BraidGroup 3) :=
  LeftInvariantOrder.lexCone {β | β.IsSigmaPositive} toAffineRight (slopeValue t)

/-- The cone `threeCone t` is closed under products. -/
theorem threeCone_mul (t : ℝ) : ∀ a ∈ threeCone t, ∀ b ∈ threeCone t, a * b ∈ threeCone t :=
  LeftInvariantOrder.lexCone_mul (fun _ ha _ hb => IsSigmaPositive.mul ha hb) (slopeValue_mul t)

/-- The cone `threeCone t` does not contain the trivial braid. -/
theorem one_notMem_threeCone (t : ℝ) : (1 : BraidGroup 3) ∉ threeCone t :=
  LeftInvariantOrder.one_notMem_lexCone not_isSigmaPositive_one (slopeValue_mul t)

/-- The cone `threeCone t` contains every nontrivial braid or its inverse. -/
theorem threeCone_total (t : ℝ) :
    ∀ g : BraidGroup 3, g ≠ 1 → g ∈ threeCone t ∨ g⁻¹ ∈ threeCone t :=
  LeftInvariantOrder.lexCone_total
    (fun g hg => (isSigmaPositive_or_isSigmaNegative_or_eq_one g).elim Or.inl
      fun h => h.elim Or.inr fun h => absurd h hg)
    (slopeValue_mul t)

/-- The cones of two different real numbers are different: a translation by `(-p, q)` with
`p / q` between the two numbers is in one and not in the other. -/
theorem threeCone_ne_of_lt {t t' : ℝ} (h : t < t') : threeCone t ≠ threeCone t' := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, lt_div_iff₀ hden] at hq
  rw [Rat.cast_def, div_lt_iff₀ hden] at hq'
  intro heq
  have hmem : (σ 1 * (σ 0)⁻¹) ^ (-q.num) * (σ 0 * σ 1 * (σ 0)⁻¹ * (σ 0)⁻¹) ^ (q.den : ℤ) ∈
      threeCone t' := by
    refine Or.inr (Or.inl ⟨toAffineRight_zpow_mul_zpow _ _, ?_⟩)
    rw [slopeValue_zpow_mul_zpow]
    push_cast
    linarith
  rw [← heq] at hmem
  rcases hmem with h1 | ⟨-, h1⟩ | ⟨-, h1, -⟩
  · rw [toAffineRight_zpow_mul_zpow] at h1
    exact lt_irrefl _ h1
  · rw [slopeValue_zpow_mul_zpow] at h1
    push_cast at h1
    linarith
  · rw [slopeValue_zpow_mul_zpow] at h1
    push_cast at h1
    linarith

/-- The family of cones `threeCone` is injective. -/
theorem threeCone_injective : Function.Injective threeCone := by
  intro t t' h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact threeCone_ne_of_lt h' h
  · exact threeCone_ne_of_lt h' h.symm

/-! ### The braid group on three strands inside the braid group on `n` strands -/

variable {n : ℕ}

/-- The index of the generator of `B_n` to which the shift sends the generator `σ i` of `B_3`:
the index `i + (n - 3)`, so that the two generators of `B_3` go to the last two of `B_n`. -/
def shiftIndex (n : ℕ) (hn : 3 ≤ n) (i : Fin (3 - 1)) : Fin (n - 1) :=
  ⟨i.val + (n - 3), by have := i.isLt; omega⟩

/-- The homomorphism from `B_3` to `B_n`, for `n ≥ 3`, that sends the two Artin generators of
`B_3` to the last two Artin generators `σ (n - 3)` and `σ (n - 2)` of `B_n`. -/
def shift (n : ℕ) (hn : 3 ≤ n) : BraidGroup 3 →* BraidGroup n :=
  lift (fun i => σ (shiftIndex n hn i))
    (fun i j h => by have := i.isLt; have := j.isLt; omega)
    (fun i j h => σ_braid (by simp only [shiftIndex]; omega))

/-- The shift sends an Artin generator of `B_3` to the Artin generator of `B_n` with the shifted
index. -/
@[simp]
theorem shift_σ (hn : 3 ≤ n) (i : Fin (3 - 1)) : shift n hn (σ i) = σ (shiftIndex n hn i) :=
  lift_σ _ _ _ i

/-- The shift of the braid of a word is the braid of the word with shifted indices. -/
theorem shift_mk_mk (hn : 3 ≤ n) (w : List (Fin (3 - 1) × Bool)) :
    shift n hn (mk 3 (FreeGroup.mk w)) =
      mk n (FreeGroup.mk (w.map fun p => (shiftIndex n hn p.1, p.2))) := by
  have h : (shift n hn).comp (mk 3) = (mk n).comp (FreeGroup.map (shiftIndex n hn)) :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of]
      exact shift_σ hn i
  have h1 := DFunLike.congr_fun h (FreeGroup.mk w)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.mk] at h1
  exact h1

/-- The shift of a braid represented by a `σ_i`-positive word is not trivial. -/
theorem shift_mk_mk_ne_one (hn : 3 ≤ n) {i : Fin (3 - 1)} {w : List (Fin (3 - 1) × Bool)}
    (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) (hge : ∀ p ∈ w, i ≤ p.1) :
    shift n hn (mk 3 (FreeGroup.mk w)) ≠ 1 := by
  rw [shift_mk_mk]
  refine mk_mk_ne_one_of_pos (i := shiftIndex n hn i) ?_ ?_ ?_
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    have h1 : i.val ≤ p.1.val := hge p hp
    exact Fin.mk_le_mk.2 (by omega)
  · exact List.mem_map.2 ⟨(i, true), hpos, rfl⟩
  · intro hl
    obtain ⟨⟨j, e⟩, hp, h2⟩ := List.mem_map.1 hl
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h3, rfl⟩ := h2
    have h4 : j.val + (n - 3) = i.val + (n - 3) := congrArg Fin.val h3
    obtain rfl : j = i := Fin.ext (by omega)
    exact hneg hp

/-- The shift is injective: the braid group on three strands embeds in the braid group on `n`
strands, for `n ≥ 3`, as the subgroup generated by the last two Artin generators. -/
theorem shift_injective (n : ℕ) (hn : 3 ≤ n) : Function.Injective (shift n hn) := by
  refine (injective_iff_map_eq_one (shift n hn)).2 fun β hβ => ?_
  rcases eq_one_or_exists_pos β with h | ⟨i, w, hpos, hneg, hge, h⟩ | ⟨i, w, hpos, hneg, hge, h⟩
  · exact h
  · rw [← h] at hβ
    exact absurd hβ (shift_mk_mk_ne_one hn hpos hneg hge)
  · have h1 : shift n hn β⁻¹ = 1 := by rw [map_inv, hβ, inv_one]
    rw [← h] at h1
    exact absurd h1 (shift_mk_mk_ne_one hn hpos hneg hge)

/-- A braid of `B_n` represented by a word whose letters all have index at least `n - 3` lies in
the image of the shift. -/
theorem mk_mk_mem_range_shift (hn : 3 ≤ n) {w : List (Fin (n - 1) × Bool)}
    (hw : ∀ p ∈ w, n - 3 ≤ p.1.val) : mk n (FreeGroup.mk w) ∈ (shift n hn).range := by
  let u : Fin (n - 1) → Fin (3 - 1) := fun j => ⟨j.val - (n - 3), by have := j.isLt; omega⟩
  refine ⟨mk 3 (FreeGroup.mk (w.map fun p => (u p.1, p.2))), ?_⟩
  rw [shift_mk_mk, List.map_map]
  congr 2
  conv_rhs => rw [← List.map_id w]
  refine List.map_congr_left fun p hp => ?_
  have h1 := hw p hp
  refine Prod.ext (Fin.ext ?_) rfl
  change p.1.val - (n - 3) + (n - 3) = p.1.val
  omega

/-- The product, on either side, of a `σ`-positive braid of `B_n` that does not lie in the image
of the shift with a braid that does is `σ`-positive: the image of the shift is convex for the
Dehornoy ordering. -/
theorem mul_pos_of_notMem_range_shift (hn : 3 ≤ n) {g s : BraidGroup n}
    (hg : g.IsSigmaPositive) (hgS : g ∉ (shift n hn).range) (hs : s ∈ (shift n hn).range) :
    (s * g).IsSigmaPositive ∧ (g * s).IsSigmaPositive := by
  obtain ⟨i, w, ⟨hpos, hneg, hge⟩, rfl⟩ := isSigmaPositive_iff_exists_mk.1 hg
  have hi : i.val < n - 3 := by
    by_contra hi
    exact hgS (mk_mk_mem_range_shift hn fun p hp => le_trans (not_lt.1 hi) (hge p hp))
  obtain ⟨s₀, rfl⟩ := hs
  obtain ⟨f, rfl⟩ := mk_surjective 3 s₀
  obtain ⟨v, rfl⟩ := Quot.exists_rep f
  have hv : ∀ p ∈ v.map fun p => (shiftIndex n hn p.1, p.2), i < p.1 := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact Fin.lt_def.2 (by simp only [shiftIndex]; omega)
  change (shift n hn (mk 3 (FreeGroup.mk v)) * _).IsSigmaPositive ∧
    (_ * shift n hn (mk 3 (FreeGroup.mk v))).IsSigmaPositive
  rw [shift_mk_mk, ← mk_mk_append, ← mk_mk_append]
  refine ⟨isSigmaPositive_iff_exists_mk.2 ⟨i, _, ⟨List.mem_append_right _ hpos, ?_, ?_⟩, rfl⟩,
    isSigmaPositive_iff_exists_mk.2 ⟨i, _, ⟨List.mem_append_left _ hpos, ?_, ?_⟩, rfl⟩⟩
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact lt_irrefl _ (hv _ hm)
    · exact hneg hm
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact (hv p hp).le
    · exact hge p hp
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hneg hm
    · exact lt_irrefl _ (hv _ hm)
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hge p hp
    · exact (hv p hp).le

/-! ### Uncountably many left-orderings -/

open LeftInvariantOrder in
/-- For `n ≥ 3` the braid group `B_n` has uncountably many strict total orders invariant under
multiplication on the left. -/
theorem not_countable_leftInvariant (hn : 3 ≤ n) :
    ¬Set.Countable {lt : BraidGroup n → BraidGroup n → Prop |
      IsStrictTotalOrder (BraidGroup n) lt ∧
        ∀ α β β' : BraidGroup n, lt β β' → lt (α * β) (α * β')} := by
  have hPmul : ∀ a ∈ {g : BraidGroup n | g.IsSigmaPositive},
      ∀ b ∈ {g : BraidGroup n | g.IsSigmaPositive},
        a * b ∈ {g : BraidGroup n | g.IsSigmaPositive} := fun a ha b hb => ha.mul hb
  have hPtot : ∀ g : BraidGroup n, g ≠ 1 →
      g ∈ {g : BraidGroup n | g.IsSigmaPositive} ∨
        g⁻¹ ∈ {g : BraidGroup n | g.IsSigmaPositive} := by
    intro g hg
    rcases isSigmaPositive_or_isSigmaNegative_or_eq_one g with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hg
  have hQS : ∀ t, shift n hn '' threeCone t ⊆ ((shift n hn).range : Set (BraidGroup n)) := by
    rintro t _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have hQmul : ∀ t, ∀ a ∈ shift n hn '' threeCone t, ∀ b ∈ shift n hn '' threeCone t,
      a * b ∈ shift n hn '' threeCone t := by
    rintro t _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, threeCone_mul t x hx y hy, map_mul _ _ _⟩
  have hQone : ∀ t, (1 : BraidGroup n) ∉ shift n hn '' threeCone t := by
    rintro t ⟨x, hx, h⟩
    rw [shift_injective n hn (h.trans (map_one _).symm)] at hx
    exact one_notMem_threeCone t hx
  have hQtot : ∀ t, ∀ s ∈ (shift n hn).range, s ≠ 1 →
      s ∈ shift n hn '' threeCone t ∨ s⁻¹ ∈ shift n hn '' threeCone t := by
    rintro t _ ⟨x, rfl⟩ hs
    have hx : x ≠ 1 := by
      rintro rfl
      exact hs (map_one _)
    rcases threeCone_total t x hx with h | h
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨x⁻¹, h, map_inv _ _⟩
  refine not_countable_of_injective_cones
    (fun t => replaceCone {g : BraidGroup n | g.IsSigmaPositive} (shift n hn).range
      (shift n hn '' threeCone t)) ?_
    (fun t => replaceCone_mul hPmul not_isSigmaPositive_one
      (fun g hg hgS s hs => mul_pos_of_notMem_range_shift hn hg hgS hs) (hQS t) (hQmul t))
    (fun t => one_notMem_replaceCone (hQone t))
    (fun t => replaceCone_total hPtot (hQtot t))
  intro t t' h
  have h1 : shift n hn '' threeCone t = shift n hn '' threeCone t' := by
    rw [← replaceCone_inter (P := {g : BraidGroup n | g.IsSigmaPositive}) (hQS t),
      ← replaceCone_inter (P := {g : BraidGroup n | g.IsSigmaPositive}) (hQS t')]
    exact congrArg (· ∩ ((shift n hn).range : Set (BraidGroup n))) h
  exact threeCone_injective (Set.image_injective.2 (shift_injective n hn) h1)

end BraidGroup

end Braid
