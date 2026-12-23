/-
Tests for 3-cocycles of a group as maps on the triples of its elements.
-/
import Canon.GroupCohomology.Cocycle3OnProd
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Abel
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Tests for 3-cocycles as maps on triples

The equation in its printed form, and the link with `groupCohomology.IsMulCocycle₃B` and with the
group `groupCohomology.mulCocycles₃` of functions of three arguments.

Examples: coboundaries of maps on pairs, the maps `(a, b, c) ↦ φ (b * c) * (φ (a * b))⁻¹`, the
sign cocycle of the group with two elements (not a coboundary), characters read on the first
or on the last entry.  Non-examples: constant maps other than `1`, non-trivial characters read
on the middle entry, and on the dihedral group of order six a map whose mirror image is a
3-cocycle while the map is not.

Properties: the value at `(1, 1, 1)`, the relation between the values at `(g, 1, h)`,
`(g, 1, 1)` and `(1, 1, h)`, products, inverses and pull-backs.

Link with Mathlib: the equation is the vanishing of the differential in degree three of the
complex of inhomogeneous cochains of the trivial representation.
-/

namespace groupCohomology

namespace CocycleOnProdSanity

section Fixtures

/-- The coboundary of a map `f` on the pairs of elements of a group, with values in a
commutative group: `(a, b, c) ↦ f (b, c) * (f (a * b, c))⁻¹ * f (a, b * c) * (f (a, b))⁻¹`. -/
def coboundary {G A : Type*} [Group G] [CommGroup A] (f : G × G → A) (p : G × G × G) : A :=
  f (p.2.1, p.2.2) * (f (p.1 * p.2.1, p.2.2))⁻¹ * f (p.1, p.2.1 * p.2.2) * (f (p.1, p.2.1))⁻¹

/-- The map on the triples of elements of the group with two elements that is `-1` at the
triple of the non-trivial element and `1` elsewhere. -/
def signCocycle
    (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : ℤˣ :=
  if p.1 = Multiplicative.ofAdd 1 ∧ p.2.1 = Multiplicative.ofAdd 1 ∧
    p.2.2 = Multiplicative.ofAdd 1 then -1 else 1

/-- The map `(a, b, c) ↦ φ (b * c) * (φ (a * b))⁻¹` attached to a function `φ` on a group. -/
def shiftQuotient {G A : Type*} [Group G] [CommGroup A] (φ : G → A) (p : G × G × G) : A :=
  φ (p.2.1 * p.2.2) * (φ (p.1 * p.2.1))⁻¹

/-- The function on the dihedral group of order six that is `-1` at the reflection `sr 1` and
`1` elsewhere. -/
def reflectionSign (x : DihedralGroup 3) : ℤˣ :=
  if x = DihedralGroup.sr 1 then -1 else 1

end Fixtures

section Equation

/-- The equation in the form in which it is printed. -/
theorem isMulCocycle₃OnProd_iff_equation : ∀ (G A : Type*) [Group G] [CommGroup A]
    (ω : G × G × G → A),
    IsMulCocycle₃OnProd ω ↔ ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂, g₃, g₄) * ω (g₁, g₂, g₃ * g₄) =
        ω (g₁, g₂, g₃) * ω (g₁, g₂ * g₃, g₄) * ω (g₂, g₃, g₄) :=
  fun _ _ _ _ _ => isMulCocycle₃OnProd_iff

/-- A function of three arguments satisfies `IsMulCocycle₃B` exactly when the map that it
defines on triples is a 3-cocycle. -/
theorem isMulCocycle₃OnProd_uncurry_iff : ∀ (G A : Type*) [Group G] [CommGroup A]
    (ω : G → G → G → A),
    IsMulCocycle₃OnProd (fun p : G × G × G => ω p.1 p.2.1 p.2.2) ↔ IsMulCocycle₃B ω :=
  fun _ _ _ _ _ => Iff.rfl

/-- The 3-cocycles on triples are the elements of the group `mulCocycles₃ G A`, read as maps on
triples. -/
theorem isMulCocycle₃OnProd_iff_mem_mulCocycles₃ : ∀ (G A : Type*) [Group G] [CommGroup A]
    (ω : G × G × G → A),
    IsMulCocycle₃OnProd ω ↔ (fun a b c => ω (a, b, c)) ∈ mulCocycles₃ G A :=
  fun _ _ _ _ _ => mem_mulCocycles₃.symm

end Equation

section Examples

theorem isMulCocycle₃OnProd_one : ∀ (G A : Type*) [Group G] [CommGroup A],
    IsMulCocycle₃OnProd (1 : G × G × G → A) := by
  intro G A _ _
  exact isMulCocycle₃_one

/-- A constant map is a 3-cocycle only when its value is `1`. -/
theorem isMulCocycle₃OnProd_const_iff : ∀ (G A : Type*) [Group G] [CommGroup A] (c : A),
    IsMulCocycle₃OnProd (fun _ : G × G × G => c) ↔ c = 1 := by
  intro G A _ _ c
  rw [isMulCocycle₃OnProd_iff]
  constructor
  · intro h
    have h1 : c * c = c * c * c := h 1 1 1 1
    exact mul_left_cancel (a := c * c) (h1.symm.trans (mul_one (c * c)).symm)
  · rintro rfl g₁ g₂ g₃ g₄
    simp

theorem not_isMulCocycle₃OnProd_const_neg_one : ∀ (G : Type*) [Group G],
    ¬ IsMulCocycle₃OnProd (fun _ : G × G × G => (-1 : ℤˣ)) := by
  intro G _ h
  exact absurd ((isMulCocycle₃OnProd_const_iff G ℤˣ (-1)).mp h) (by decide)

/-- The coboundary of a map on pairs is a 3-cocycle. -/
theorem isMulCocycle₃OnProd_coboundary : ∀ (G A : Type*) [Group G] [CommGroup A]
    (f : G × G → A), IsMulCocycle₃OnProd (coboundary f) := by
  intro G A _ _ f
  rw [isMulCocycle₃OnProd_iff]
  intro g₁ g₂ g₃ g₄
  simp only [coboundary, mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- For every function `φ` on a group the map `(a, b, c) ↦ φ (b * c) * (φ (a * b))⁻¹` is a
3-cocycle: it is the coboundary of `(a, b) ↦ φ (a * b)`. -/
theorem isMulCocycle₃OnProd_shiftQuotient : ∀ (G A : Type*) [Group G] [CommGroup A]
    (φ : G → A), IsMulCocycle₃OnProd (shiftQuotient φ) := by
  intro G A _ _ φ
  rw [isMulCocycle₃OnProd_iff]
  intro g₁ g₂ g₃ g₄
  simp only [shiftQuotient, mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The order of the three entries matters, also up to reversal: on the dihedral group of order
six the mirror image `(a, b, c) ↦ φ (b * a) * (φ (c * b))⁻¹` of a 3-cocycle of the form above is
not a 3-cocycle. -/
theorem not_isMulCocycle₃OnProd_mirror_shiftQuotient :
    ¬ IsMulCocycle₃OnProd
      (fun p : DihedralGroup 3 × DihedralGroup 3 × DihedralGroup 3 =>
        shiftQuotient reflectionSign (p.2.2, p.2.1, p.1)) := by
  intro h
  have h1 := isMulCocycle₃OnProd_iff.1 h 1 (DihedralGroup.sr 0) (DihedralGroup.r 1)
    (DihedralGroup.sr 1)
  revert h1
  simp only [shiftQuotient, reflectionSign]
  decide

theorem isMulCocycle₃OnProd_signCocycle : IsMulCocycle₃OnProd signCocycle := by
  rw [isMulCocycle₃OnProd_iff]
  unfold signCocycle
  decide

/-- The sign cocycle is not a coboundary: on a coboundary the product of the values at
`(g, g, g)` and `(g, 1, g)` is `1`. -/
theorem signCocycle_ne_coboundary :
    IsMulCocycle₃OnProd signCocycle ∧
      ∀ f : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℤˣ,
        signCocycle ≠ coboundary f := by
  refine ⟨isMulCocycle₃OnProd_signCocycle, fun f h => ?_⟩
  have h1 := congrFun h (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  have h2 := congrFun h (Multiplicative.ofAdd 1, 1, Multiplicative.ofAdd 1)
  have e : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have e1 : signCocycle (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
      = -1 := by decide
  have e2 : signCocycle (Multiplicative.ofAdd 1, 1, Multiplicative.ofAdd 1) = 1 := by decide
  rw [e1] at h1
  rw [e2] at h2
  simp only [coboundary, e, mul_one, one_mul] at h1 h2
  have key : ∀ x y z : ℤˣ, (x * y⁻¹ * z * x⁻¹) * (y * x⁻¹ * x * z⁻¹) = 1 := by
    intro x y z
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  have h3 := key (f (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1))
    (f (1, Multiplicative.ofAdd 1)) (f (Multiplicative.ofAdd 1, 1))
  rw [← h1, ← h2] at h3
  revert h3
  decide

/-- A character, read on the first entry, is a 3-cocycle. -/
theorem isMulCocycle₃OnProd_character_fst : ∀ (G A : Type*) [Group G] [CommGroup A]
    (χ : G →* A), IsMulCocycle₃OnProd (fun p : G × G × G => χ p.1) := by
  intro G A _ _ χ
  rw [isMulCocycle₃OnProd_iff]
  intro g₁ g₂ g₃ g₄
  simp only [map_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- A character, read on the last entry, is a 3-cocycle. -/
theorem isMulCocycle₃OnProd_character_thd : ∀ (G A : Type*) [Group G] [CommGroup A]
    (χ : G →* A), IsMulCocycle₃OnProd (fun p : G × G × G => χ p.2.2) := by
  intro G A _ _ χ
  rw [isMulCocycle₃OnProd_iff]
  intro g₁ g₂ g₃ g₄
  simp only [map_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- A character, read on the middle entry, is a 3-cocycle only when it is trivial. -/
theorem isMulCocycle₃OnProd_character_snd_iff : ∀ (G A : Type*) [Group G] [CommGroup A]
    (χ : G →* A), IsMulCocycle₃OnProd (fun p : G × G × G => χ p.2.1) ↔ χ = 1 := by
  intro G A _ _ χ
  rw [isMulCocycle₃OnProd_iff]
  constructor
  · intro h
    ext g
    have h1 := h 1 g 1 1
    simp only [mul_one, map_one, one_mul] at h1
    have h2 : χ g * 1 = χ g * χ g := by rw [mul_one]; exact h1
    exact (mul_left_cancel h2).symm
  · rintro rfl g₁ g₂ g₃ g₄
    simp

end Examples

section Properties

/-- A 3-cocycle takes the value `1` at `(1, 1, 1)`. -/
theorem IsMulCocycle₃OnProd.apply_one_one_one : ∀ (G A : Type*) [Group G] [CommGroup A]
    (ω : G × G × G → A), IsMulCocycle₃OnProd ω → ω (1, 1, 1) = 1 := by
  intro G A _ _ ω h
  exact IsMulCocycle₃B.map_one_one_one h

/-- The relation that the triangle axiom asks of the associativity constraint twisted by a
3-cocycle follows from the cocycle equation. -/
theorem IsMulCocycle₃OnProd.apply_one_mid : ∀ (G A : Type*) [Group G] [CommGroup A]
    (ω : G × G × G → A), IsMulCocycle₃OnProd ω →
      ∀ g h : G, ω (g, 1, h) = ω (g, 1, 1) * ω (1, 1, h) := by
  intro G A _ _ ω h
  exact IsMulCocycle₃B.map_one_mid h

/-- 3-cocycles are closed under pointwise products and inverses. -/
theorem IsMulCocycle₃OnProd.mul_inv : ∀ (G A : Type*) [Group G] [CommGroup A]
    (ω ω' : G × G × G → A), IsMulCocycle₃OnProd ω → IsMulCocycle₃OnProd ω' →
      IsMulCocycle₃OnProd (fun p => ω p * (ω' p)⁻¹) := by
  intro G A _ _ ω ω' h h'
  exact IsMulCocycle₃B.mul h (IsMulCocycle₃B.inv h')

/-- 3-cocycles pull back along group homomorphisms. -/
theorem IsMulCocycle₃OnProd.comp_hom : ∀ (G H A : Type*) [Group G] [Group H] [CommGroup A]
    (φ : H →* G) (ω : G × G × G → A), IsMulCocycle₃OnProd ω →
      IsMulCocycle₃OnProd (fun p : H × H × H => ω (φ p.1, φ p.2.1, φ p.2.2)) := by
  intro G H A _ _ _ φ ω h
  rw [isMulCocycle₃OnProd_iff] at h ⊢
  intro g₁ g₂ g₃ g₄
  simpa only [map_mul] using h (φ g₁) (φ g₂) (φ g₃) (φ g₄)

/-- On the trivial group the only 3-cocycle is the trivial one. -/
theorem isMulCocycle₃OnProd_punit_iff : ∀ (A : Type*) [CommGroup A]
    (ω : Unit × Unit × Unit → A), IsMulCocycle₃OnProd ω ↔ ω ((), (), ()) = 1 := by
  intro A _ ω
  constructor
  · intro h
    exact IsMulCocycle₃B.map_one_one_one h
  · intro h
    rw [isMulCocycle₃OnProd_iff]
    intro g₁ g₂ g₃ g₄
    simp [h]

end Properties

section MathlibLink

/-- A map on the triples of elements of `G` with values in a multiplicative commutative group
`M`, as a 3-cochain of Mathlib's complex of inhomogeneous cochains of the trivial representation
of `G` on `M` written additively. -/
def toCochain₃ {G M : Type} [Group G] [CommGroup M] (ω : G × G × G → M) :
    (Fin 3 → G) → (Rep.trivial ℤ G (Additive M)) :=
  fun g => Additive.ofMul (ω (g 0, g 1, g 2))

/-- The differential from 3-cochains to 4-cochains of Mathlib's complex of inhomogeneous
cochains, on a map on triples. -/
theorem d_toCochain₃ : ∀ {G M : Type} [Group G] [CommGroup M] (ω : G × G × G → M)
    (g : Fin 4 → G),
    (inhomogeneousCochains.d (Rep.trivial ℤ G (Additive M)) 3).hom (toCochain₃ ω) g =
      Additive.ofMul (ω (g 1, g 2, g 3) * (ω (g 0 * g 1, g 2, g 3))⁻¹ *
        ω (g 0, g 1 * g 2, g 3) * (ω (g 0, g 1, g 2 * g 3))⁻¹ * ω (g 0, g 1, g 2)) := by
  intro G M _ _ ω g
  rw [inhomogeneousCochains.d_hom_apply]
  simp [Fin.sum_univ_four, Fin.contractNth, pow_succ, toCochain₃]
  abel

/-- A map on triples is a 3-cocycle exactly when the differential from 3-cochains to 4-cochains
of Mathlib's complex of inhomogeneous cochains, which computes group cohomology, vanishes on
it, for the trivial representation of `G` on `M` written additively. -/
theorem isMulCocycle₃OnProd_iff_d_eq_zero : ∀ {G M : Type} [Group G] [CommGroup M]
    (ω : G × G × G → M),
    IsMulCocycle₃OnProd ω ↔
      (inhomogeneousCochains.d (Rep.trivial ℤ G (Additive M)) 3).hom (toCochain₃ ω) = 0 := by
  intro G M _ _ ω
  have h : ∀ a b c d e : M, a * b⁻¹ * c * d⁻¹ * e = 1 ↔ b * d = e * c * a := by
    intro a b c d e
    rw [show a * b⁻¹ * c * d⁻¹ * e = e * c * a * (b * d)⁻¹ by
      rw [mul_inv]; ac_rfl, mul_inv_eq_one, eq_comm]
  rw [isMulCocycle₃OnProd_iff]
  constructor
  · intro hω
    funext g
    rw [d_toCochain₃]
    exact congrArg Additive.ofMul ((h _ _ _ _ _).2 (hω (g 0) (g 1) (g 2) (g 3)))
  · intro hd g₁ g₂ g₃ g₄
    have := congrFun hd ![g₁, g₂, g₃, g₄]
    rw [d_toCochain₃] at this
    exact (h _ _ _ _ _).1 (Additive.ofMul.injective this)

end MathlibLink

end CocycleOnProdSanity

end groupCohomology
