import Canon.GroupCohomology.AbelianCohomology
import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.AbelianCocycle.EilenbergMacLane
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for abelian coboundaries and abelian cohomology

* The coboundaries are the pairs of the other usual form, with the inverse associator and
  `c a b = κ a b * (κ b a)⁻¹`; every cochain gives one, also one that is not normalised or not
  symmetric, and their braiding need not be trivial.
* The class of an abelian 3-cocycle is trivial exactly for coboundaries; two classes agree
  exactly when the cocycles differ by a coboundary.
* Classes have well-defined twist scalars `c a a` and double braiding scalars `c a b * c b a`;
  the semion and the fermion with values in the units of `ZMod 5` are therefore no coboundaries,
  and the class of the semion has order `4`.
* An abelian 3-cocycle is a coboundary exactly when all its twist scalars are trivial.
* The braiding of a coboundary with `ω a b d = κ b d / κ (a * b) d * κ a (b * d) / κ a b` is
  `κ b a / κ a b`; with the inverse braiding the pair need not be an abelian cocycle.
* An alternating bicharacter gives a coboundary with trivial associator.
* Over the trivial group the cohomology is trivial.
-/

namespace groupCohomology

namespace AbelianCohomologySanity

section General

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- An abelian 3-cocycle is a coboundary exactly when it is of the form
`((κ b d)⁻¹ κ (a b) d (κ a (b d))⁻¹ κ a b, κ a b (κ b a)⁻¹)`. -/
theorem mem_coboundaries_iff (x : mulAbelianCocycles₃ G A) :
    x ∈ mulAbelianCoboundaries₃ G A ↔ ∃ κ : G → G → A,
      (∀ a b d, x.1.1 a b d = (κ b d)⁻¹ * κ (a * b) d * (κ a (b * d))⁻¹ * κ a b) ∧
        ∀ a b, x.1.2 a b = κ a b * (κ b a)⁻¹ := by
  constructor
  · rintro ⟨κ, rfl⟩
    refine ⟨κ⁻¹, fun a b d => ?_, fun a b => ?_⟩
    · change κ b d / κ (a * b) d * κ a (b * d) / κ a b = _
      simp only [Pi.inv_apply, inv_inv, div_eq_mul_inv]
    · change κ b a / κ a b = _
      simp only [Pi.inv_apply, inv_inv, div_eq_mul_inv, mul_comm]
  · rintro ⟨κ, h1, h2⟩
    refine ⟨κ⁻¹, Subtype.ext (Prod.ext (funext fun a => funext fun b => funext fun d => ?_)
      (funext fun a => funext fun b => ?_))⟩
    · rw [h1 a b d]
      change (κ⁻¹) b d / (κ⁻¹) (a * b) d * (κ⁻¹) a (b * d) / (κ⁻¹) a b = _
      simp only [Pi.inv_apply, inv_inv, div_eq_mul_inv]
    · rw [h2 a b]
      change (κ⁻¹) b a / (κ⁻¹) a b = _
      simp only [Pi.inv_apply, inv_inv, div_eq_mul_inv, mul_comm]

/-- The class of an abelian 3-cocycle is trivial exactly when it is such a pair. -/
theorem mk_eq_one_iff (x : mulAbelianCocycles₃ G A) :
    (QuotientGroup.mk x : mulAbelianCohomology₃ G A) = 1 ↔ ∃ κ : G → G → A,
      (∀ a b d, x.1.1 a b d = (κ b d)⁻¹ * κ (a * b) d * (κ a (b * d))⁻¹ * κ a b) ∧
        ∀ a b, x.1.2 a b = κ a b * (κ b a)⁻¹ :=
  (QuotientGroup.eq_one_iff x).trans (mem_coboundaries_iff x)

/-- Two abelian 3-cocycles have the same class exactly when their quotient is such a pair. -/
theorem mk_eq_mk_iff (x y : mulAbelianCocycles₃ G A) :
    (QuotientGroup.mk x : mulAbelianCohomology₃ G A) = QuotientGroup.mk y ↔
      ∃ κ : G → G → A,
        (∀ a b d, y.1.1 a b d =
          x.1.1 a b d * ((κ b d)⁻¹ * κ (a * b) d * (κ a (b * d))⁻¹ * κ a b)) ∧
          ∀ a b, y.1.2 a b = x.1.2 a b * (κ a b * (κ b a)⁻¹) := by
  rw [QuotientGroup.eq, mem_coboundaries_iff]
  refine exists_congr fun κ => and_congr (forall₃_congr fun a b d => ?_)
    (forall₂_congr fun a b => ?_) <;>
  exact inv_mul_eq_iff_eq_mul

/-- The twist scalars of a coboundary are trivial. -/
theorem twist_eq_one {x : mulAbelianCocycles₃ G A} (hx : x ∈ mulAbelianCoboundaries₃ G A)
    (a : G) : x.1.2 a a = 1 := by
  obtain ⟨κ, -, h2⟩ := (mem_coboundaries_iff x).1 hx
  rw [h2, mul_inv_cancel]

/-- The double braiding scalars of a coboundary are trivial. -/
theorem pairing_eq_one {x : mulAbelianCocycles₃ G A} (hx : x ∈ mulAbelianCoboundaries₃ G A)
    (a b : G) : x.1.2 a b * x.1.2 b a = 1 := by
  obtain ⟨κ, -, h2⟩ := (mem_coboundaries_iff x).1 hx
  rw [h2, h2]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- The twist scalar depends only on the class. -/
theorem twist_eq_of_mk_eq {x y : mulAbelianCocycles₃ G A}
    (h : (QuotientGroup.mk x : mulAbelianCohomology₃ G A) = QuotientGroup.mk y) (a : G) :
    x.1.2 a a = y.1.2 a a := by
  obtain ⟨κ, -, h2⟩ := (mk_eq_mk_iff x y).1 h
  rw [h2, mul_inv_cancel, mul_one]

/-- An abelian 3-cocycle is a coboundary exactly when all its twist scalars are trivial. -/
theorem mem_iff_twist_eq_one (x : mulAbelianCocycles₃ G A) :
    x ∈ mulAbelianCoboundaries₃ G A ↔ ∀ a, x.1.2 a a = 1 := by
  refine ⟨twist_eq_one, fun h => ?_⟩
  obtain ⟨κ, hω, hc⟩ := (exists_coboundary_iff_diag_eq_one x.2).2 h
  refine (mem_coboundaries_iff x).2 ⟨κ⁻¹, fun a b d => ?_, fun a b => ?_⟩
  · simp only [hω a b d, Pi.inv_apply, inv_inv]
  · simp only [hc a b, Pi.inv_apply, inv_inv, mul_comm]

/-- Over the trivial group every class is trivial. -/
theorem subsingleton_of_subsingleton [Subsingleton G] (x : mulAbelianCohomology₃ G A) : x = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  refine (mk_eq_one_iff x).2 ⟨fun _ _ => 1, fun a b d => ?_, fun a b => ?_⟩
  · have h := x.2.1 1 1 1 1
    simp only [mul_one] at h
    simp only [Subsingleton.elim a 1, Subsingleton.elim b 1, Subsingleton.elim d 1, inv_one,
      mul_one]
    exact mul_eq_left.mp (mul_left_cancel ((mul_assoc _ _ _).symm.trans h.symm))
  · have h := x.2.2.1 1 1 1
    simp only [mul_one] at h
    simp only [Subsingleton.elim a 1, Subsingleton.elim b 1, inv_one, mul_one]
    apply Additive.ofMul.injective
    have h := congrArg Additive.ofMul h
    have h' := congrArg Additive.ofMul (x.2.1 1 1 1 1)
    simp only [mul_one, ofMul_mul, ofMul_one] at h h' ⊢
    linear_combination (norm := abel) -h - h'

end General

section Two

open mulAbelianCocycles₃

/-- The generator of the group with two elements. -/
def gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The square root `2` of `-1` in the units of `ZMod 5`. -/
def imag : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The semion with values in the units of `ZMod 5`. -/
def semion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  cyclic (n := 2) imag (by decide) (by decide)

/-- The fermion: trivial associator and `-1` on the pair of generators. -/
def fermion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  cyclic (n := 2) (-1) (by decide) (by decide)

/-- The semion is not a coboundary. -/
theorem semion_not_mem : semion ∉ mulAbelianCoboundaries₃ _ _ := fun h => by
  have h1 := twist_eq_one h gen
  revert h1
  decide

/-- The fermion, whose associator is trivial, is not a coboundary. -/
theorem fermion_not_mem :
    (∀ a b d, fermion.1.1 a b d = 1) ∧ fermion ∉ mulAbelianCoboundaries₃ _ _ := by
  refine ⟨by decide, fun h => ?_⟩
  have h1 := twist_eq_one h gen
  revert h1
  decide

/-- The class of the semion has order four. -/
theorem orderOf_semion_class :
    orderOf (QuotientGroup.mk semion :
      mulAbelianCohomology₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ) = 4 := by
  refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h => ?_) ?_
  · have h1 := twist_eq_of_mk_eq (y := 1)
      (show (QuotientGroup.mk (semion ^ (2 ^ 1)) : mulAbelianCohomology₃ _ _) = QuotientGroup.mk 1
        from h) gen
    revert h1
    decide
  · have e : semion ^ (2 ^ (1 + 1)) = 1 := Subtype.ext (Prod.ext
      (funext fun a => funext fun b => funext fun d => by revert a b d; decide)
      (funext fun a => funext fun b => by revert a b; decide))
    rw [← QuotientGroup.mk_pow, e, QuotientGroup.mk_one]

/-- A cochain that is neither symmetric nor normalised. -/
def kappa (a b : Multiplicative (ZMod 2)) : (ZMod 5)ˣ :=
  if a = gen ∧ b = 1 then imag else 1

/-- A coboundary may have a non-trivial associator and a non-trivial braiding: such a pair,
with `ω (gen, 1, 1) = 3` and `c (gen, 1) = 2`, is one, so its class is trivial. -/
theorem exists_coboundary_ne_one :
    ∃ x ∈ mulAbelianCoboundaries₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ,
      x.1.2 gen 1 ≠ 1 ∧ x.1.2 1 gen ≠ 1 ∧ (∃ a b d, x.1.1 a b d ≠ 1) ∧
        (QuotientGroup.mk x : mulAbelianCohomology₃ _ _) = 1 := by
  have hc : IsAbelianMulCocycle₃
      (fun a b d => (kappa b d)⁻¹ * kappa (a * b) d * (kappa a (b * d))⁻¹ * kappa a b)
      (fun a b => kappa a b * (kappa b a)⁻¹) := by
    unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
    decide
  refine ⟨⟨((fun a b d => (kappa b d)⁻¹ * kappa (a * b) d * (kappa a (b * d))⁻¹ * kappa a b),
      (fun a b => kappa a b * (kappa b a)⁻¹)), hc⟩,
    (mem_coboundaries_iff _).2 ⟨kappa, fun _ _ _ => rfl, fun _ _ => rfl⟩,
    (by decide : kappa gen 1 * (kappa 1 gen)⁻¹ ≠ 1),
    (by decide : kappa 1 gen * (kappa gen 1)⁻¹ ≠ 1),
    (by decide : ∃ a b d,
      (kappa b d)⁻¹ * kappa (a * b) d * (kappa a (b * d))⁻¹ * kappa a b ≠ 1),
    (mk_eq_one_iff _).2 ⟨kappa, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The coboundary of `kappa` has `ω (gen, 1, 1) = 3` and braiding `c (gen, 1) = 3`,
`c (1, gen) = 2`. -/
theorem exists_coboundary_values :
    ∃ x ∈ mulAbelianCoboundaries₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ,
      (∀ a b d, x.1.1 a b d = kappa b d / kappa (a * b) d * kappa a (b * d) / kappa a b) ∧
        ((x.1.1 gen 1 1 : (ZMod 5)ˣ) : ZMod 5) = 3 ∧ ((x.1.2 gen 1 : (ZMod 5)ˣ) : ZMod 5) = 3 ∧
          ((x.1.2 1 gen : (ZMod 5)ˣ) : ZMod 5) = 2 := by
  refine ⟨⟨(fun a b d => kappa b d / kappa (a * b) d * kappa a (b * d) / kappa a b,
      fun a b => kappa b a / kappa a b), isAbelianMulCocycle₃_coboundary kappa⟩,
    (mem_coboundaries_iff _).2 ⟨fun a b => (kappa a b)⁻¹, ?_, ?_⟩, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

/-- The same associator with the inverse braiding, `c a b = κ a b / κ b a`, is not an abelian
cocycle for `κ = kappa`. -/
theorem not_isAbelianMulCocycle₃_inverse_braiding :
    ¬ IsAbelianMulCocycle₃
      (fun a b d => kappa b d / kappa (a * b) d * kappa a (b * d) / kappa a b)
      (fun a b => kappa a b / kappa b a) := by
  unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
  decide

end Two

section Klein

open mulAbelianCocycles₃

/-- The group `(ℤ/2)²`, written multiplicatively. -/
abbrev Klein : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The alternating bicharacter `(-1) ^ (a₁ b₂ + a₂ b₁)` on `(ℤ/2)²`. -/
def alternating (a b : Klein) : (ZMod 5)ˣ :=
  (-1) ^ (a.toAdd.1 * b.toAdd.2 + a.toAdd.2 * b.toAdd.1).val

/-- The pair of trivial associator and a non-trivial alternating bicharacter is a coboundary. -/
theorem alternating_mem :
    ∃ x ∈ mulAbelianCoboundaries₃ Klein (ZMod 5)ˣ, x.1 = (1, alternating) ∧
      alternating ≠ 1 :=
  ⟨ofBicharacter alternating (by decide) (by decide),
    (mem_iff_twist_eq_one _).2 (by decide), rfl, by decide⟩

end Klein

end AbelianCohomologySanity

end groupCohomology
