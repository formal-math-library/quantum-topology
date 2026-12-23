import Canon.BMW.MinusForm
import Canon.Lemmas.BMW.MinusForm
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.BMW.MinusBracket
import Canon.Lemmas.BMW.MinusPlus
import Canon.Lemmas.BMW.MinusTower
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Complex.Basic

/-!
# Tests for the Birman–Wenzl–Murakami algebra `BWMAlgebra` and the braid group in it

* The relations (1) to (7) of the source hold between the generators, and the algebra has the
  universal property of the presentation (`existsUnique_algHom`).
* The condition `λ⁻¹ - λ = z (δ - 1)` of the source: without it the `e i` are torsion
  (`param_smul_e`); with it `e` is not zero on two strands (`e_ne_zero_of_two`).
* On two strands the algebra is spanned by `1`, `g`, `e` (`exists_eq_of_two`), and over `ℚ`, for
  `λ = 3`, `δ = 25 / 9`, `z = -3 / 2`, it is free of rank three on them (`bijective_two_rat`).
* The homomorphism `ψ = ofBraid`: its values on the generators and their inverses, uniqueness,
  the braid of the longest permutation on three strands, the composition with the character
  `g ↦ q`, `e ↦ 0` (the exponent sum), infinite order of `ψ (σ i)` in the example over `ℚ`,
  where `ψ` is not the mirror homomorphism `σ i ↦ (g i)⁻¹` and `e` is not in its image.
* More strands: for the parameters `λ = -q³`, `δ = d`, `z = q⁻¹ - q` of the Kauffman bracket, with
  `q² + q⁻² + d = 0`, the algebra maps to the Temperley–Lieb algebra, so no `e i` vanishes on any
  number of strands; for `q = 2` over `ℚ` neighbouring generators satisfy `e g e = -8 e` and not
  `e g e = -e / 8`.
* The isomorphism of the source from `W_n(λ, z, δ)` to `W_n(λ⁻¹, -z, δ)` that inverts the
  crossings (`exists_invertCrossings`), and the ideal of `e 0` contains all `e i`
  (`e_mem_of_e_zero_mem`).
* On every number of strands: over `ℂ`, for `λ = -I`, `δ = -1`, `z = -I`, the character
  `g ↦ I`, `e ↦ -1` (`exists_scalarChar_complex`), in
  which every `e i` is nonzero.
* The symmetries of the presentation: the anti-automorphism `α` that fixes the generators
  (`exists_antiAutomorphism`), the reversal `ϱ` of the strands (`exists_reverse`), the standard
  map to one more strand and the shift made from it and `ϱ` (`exists_incl_shift`); modulo the
  `e i` the algebra is the Hecke algebra `g² = 1 - z g` (`existsUnique_algHom_of_hecke`).
* Three strands, with the order of the factors seen: `g i g j e i = e j g i g j`
  (`g_g_e_eq_e_g_g`) and the representation by two by two matrices over `ℚ`, in which `e 0` and
  `e 1` do not commute (`exists_matrixRep`, `e_mul_e_ne`).
* The plus form: over a ring with a unit `j` of square `-1`, `BWMAlgebra` for the parameters
  `j⁻¹ * a`, `-delta a z`, `j⁻¹ * z` is `BMWAlgebraB R a z n`, with `g ↦ j • g` and `e ↦ -e`
  (`plusFormEquiv_g`, `plusFormEquiv_e`), and `ψ (σ i)` corresponds to `j` times the image of
  `σ i` under `BMWAlgebraB.ofBraid` (`plusFormEquiv_ofBraid_σ`).
-/

namespace BWMAlgebra.MinusFormSanity

open Braid

section general

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-! ### The relations of the source -/

/-- Relation (2): `e i * e i = δ e i`. -/
theorem e_mul_e (i : Fin (n - 1)) : e lam δ z i * e lam δ z i = δ • e lam δ z i :=
  (relations lam δ z).e_mul_e i

/-- Relation (3): the braid relation between neighbouring crossings. -/
theorem g_braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (g lam δ z i : BWMAlgebra R lam δ z n) * g lam δ z j * g lam δ z i =
      g lam δ z j * g lam δ z i * g lam δ z j :=
  (relations lam δ z).braid i j h

/-- Relation (3): distant crossings commute. -/
theorem g_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (g lam δ z i : BWMAlgebra R lam δ z n) * g lam δ z j = g lam δ z j * g lam δ z i :=
  (relations lam δ z).g_comm i j h

/-- Relation (4): a crossing commutes with a distant `e j`, on either side of it. -/
theorem g_e_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    (g lam δ z i : BWMAlgebra R lam δ z n) * e lam δ z j = e lam δ z j * g lam δ z i :=
  (relations lam δ z).g_e_comm i j (by unfold Nat.dist; omega)

/-- Relation (4): distant `e i`, `e j` commute. -/
theorem e_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    e lam δ z i * e lam δ z j = e lam δ z j * e lam δ z i :=
  (relations lam δ z).e_comm i j h

/-- Relation (5), the tangle relations for neighbours `j = i ± 1`. -/
theorem tangle (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e lam δ z i * e lam δ z j * e lam δ z i = e lam δ z i ∧
    (g lam δ z i : BWMAlgebra R lam δ z n) * g lam δ z j * e lam δ z i =
      e lam δ z j * e lam δ z i ∧
    e lam δ z i * (g lam δ z j : BWMAlgebra R lam δ z n) * g lam δ z i =
      e lam δ z i * e lam δ z j := by
  have hd : Nat.dist i.val j.val = 1 := by unfold Nat.dist; omega
  exact ⟨(relations lam δ z).e_e_e i j hd, (relations lam δ z).g_g_e i j hd,
    (relations lam δ z).e_g_g i j hd⟩

/-- Relation (6), the Kauffman skein relation `g - g⁻¹ = z (e - 1)`. -/
theorem skein (i : Fin (n - 1)) :
    (g lam δ z i : BWMAlgebra R lam δ z n) - ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) =
      z • (e lam δ z i - 1) :=
  (relations lam δ z).skein i

/-- Relation (7), untwisting: `g i * e i = e i * g i = λ⁻¹ e i`. -/
theorem untwist (i : Fin (n - 1)) :
    (g lam δ z i : BWMAlgebra R lam δ z n) * e lam δ z i = ((lam⁻¹ : Rˣ) : R) • e lam δ z i ∧
    e lam δ z i * (g lam δ z i : BWMAlgebra R lam δ z n) = ((lam⁻¹ : Rˣ) : R) • e lam δ z i :=
  ⟨(relations lam δ z).g_mul_e i, (relations lam δ z).e_mul_g i⟩

/-- Relation (7), untwisting: `e i * g j * e i = λ e i` for neighbours `j = i ± 1`. -/
theorem e_g_e (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e lam δ z i * (g lam δ z j : BWMAlgebra R lam δ z n) * e lam δ z i =
      (lam : R) • e lam δ z i :=
  (relations lam δ z).e_g_e i j (by unfold Nat.dist; omega)

/-- The square of a crossing, from the skein relation and untwisting:
`g² = 1 - z g + z λ⁻¹ e`. -/
theorem g_mul_g (i : Fin (n - 1)) :
    (g lam δ z i : BWMAlgebra R lam δ z n) * g lam δ z i =
      1 - z • (g lam δ z i : BWMAlgebra R lam δ z n) +
        (z * ((lam⁻¹ : Rˣ) : R)) • e lam δ z i :=
  BWMAlgebra.g_mul_g lam δ z i

/-! ### The universal property -/

/-- Units `G i` and elements `E i` of an `R`-algebra with the relations of the source are the
images of the generators under exactly one algebra map. -/
theorem existsUnique_algHom {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ)
    (E : Fin (n - 1) → A) (h : Relations lam δ z G E) :
    ∃! φ : BWMAlgebra R lam δ z n →ₐ[R] A,
      (∀ i, φ (g lam δ z i : BWMAlgebra R lam δ z n) = G i) ∧ ∀ i, φ (e lam δ z i) = E i :=
  ⟨lift h, ⟨lift_g h, lift_e h⟩, fun _ hφ =>
    algHom_ext (fun i => (hφ.1 i).trans (lift_g h i).symm)
      fun i => (hφ.2 i).trans (lift_e h i).symm⟩

/-- With at most one strand there is no generator, and the algebra is the ground ring. -/
theorem algebraMap_bijective_of_le_one (hn : n ≤ 1) :
    Function.Bijective (algebraMap R (BWMAlgebra R lam δ z n)) := by
  have hempty : ∀ i : Fin (n - 1), False := fun i => by have := i.isLt; omega
  constructor
  · have hrel : Relations lam δ z (A := R) (fun i : Fin (n - 1) => (hempty i).elim)
        (fun i : Fin (n - 1) => (hempty i).elim) :=
      ⟨fun i => (hempty i).elim, fun i => (hempty i).elim, fun i => (hempty i).elim,
        fun i => (hempty i).elim, fun i => (hempty i).elim, fun i => (hempty i).elim,
        fun i => (hempty i).elim, fun i => (hempty i).elim, fun i => (hempty i).elim,
        fun i => (hempty i).elim, fun i => (hempty i).elim, fun i => (hempty i).elim⟩
    intro r s hrs
    have h := congrArg (lift hrel) hrs
    simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply] using h
  · exact algebraMap_surjective_of_le_one lam δ z hn

/-! ### The condition `λ⁻¹ - λ = z (δ - 1)` -/

/-- Without the source's condition on the parameters the generators `e i` are torsion: they
are killed by `λ⁻¹ - λ - z (δ - 1)`. -/
theorem param_smul_e (i : Fin (n - 1)) :
    (((lam⁻¹ : Rˣ) : R) - lam - z * (δ - 1)) • e lam δ z i = 0 :=
  smul_e_eq_zero lam δ z i

/-- Under the source's condition, on two strands, the generator `e` is not zero as soon as
`δ ≠ 0`: the closed loop has the value `δ`. -/
theorem e_ne_zero_of_two (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) (hδ : δ ≠ 0)
    (i : Fin (2 - 1)) : e lam δ z i ≠ 0 := fun h0 =>
  hδ (by simpa using congrArg (loopChar lam δ z h) h0)

/-! ### Two strands: the algebra has rank three -/

/-- On two strands every element is a combination of `1`, `g` and `e`. -/
theorem exists_eq_of_two (i : Fin (2 - 1)) (x : BWMAlgebra R lam δ z 2) :
    ∃ a b c : R, x = a • (1 : BWMAlgebra R lam δ z 2) +
      b • (g lam δ z i : BWMAlgebra R lam δ z 2) + c • e lam δ z i :=
  BWMAlgebra.exists_eq_of_two lam δ z i x

end general

/-! ### The homomorphism `ψ` from the braid group -/

section braid

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-- The defining property: `ψ (σ i) = g i`. -/
theorem ofBraid_σ (i : Fin (n - 1)) : ofBraid lam δ z n (BraidGroup.σ i) = g lam δ z i :=
  BraidGroup.lift_σ _ _ _ i

/-- `ψ` is the only homomorphism from the braid group to the units of `W_n` which sends every
`σ i` to `g i`. -/
theorem existsUnique_ofBraid :
    ∃! ψ : BraidGroup n →* (BWMAlgebra R lam δ z n)ˣ,
      ∀ i, ψ (BraidGroup.σ i) = g lam δ z i :=
  ⟨ofBraid lam δ z n, ofBraid_σ lam δ z, fun _ hψ =>
    BraidGroup.hom_ext fun i => (hψ i).trans (ofBraid_σ lam δ z i).symm⟩

/-- The image of the inverse of a generator, by the skein relation:
`ψ (σ i)⁻¹ = g i - z (e i - 1)`. -/
theorem ofBraid_σ_inv (i : Fin (n - 1)) :
    ((ofBraid lam δ z n (BraidGroup.σ i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) :
      BWMAlgebra R lam δ z n) =
      (g lam δ z i : BWMAlgebra R lam δ z n) - z • (e lam δ z i - 1) := by
  rw [map_inv, ofBraid_σ, g_inv_eq]

/-- The skein relation between the images of a generator and of its inverse. -/
theorem ofBraid_skein (i : Fin (n - 1)) :
    ((ofBraid lam δ z n (BraidGroup.σ i) : (BWMAlgebra R lam δ z n)ˣ) :
      BWMAlgebra R lam δ z n) -
      (ofBraid lam δ z n (BraidGroup.σ i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) =
      z • (e lam δ z i - 1) := by
  rw [map_inv, ofBraid_σ, skein]

/-- The example of the source, the image of a positive permutation braid: on three strands the
braid `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` of the longest permutation goes to `g₁ g₂ g₁ = g₂ g₁ g₂`. -/
theorem ofBraid_longest_three :
    ofBraid lam δ z 3 (BraidGroup.σ ⟨0, by norm_num⟩ * BraidGroup.σ ⟨1, by norm_num⟩ *
        BraidGroup.σ ⟨0, by norm_num⟩) =
      g lam δ z ⟨0, by norm_num⟩ * g lam δ z ⟨1, by norm_num⟩ * g lam δ z ⟨0, by norm_num⟩ ∧
    ofBraid lam δ z 3 (BraidGroup.σ ⟨0, by norm_num⟩ * BraidGroup.σ ⟨1, by norm_num⟩ *
        BraidGroup.σ ⟨0, by norm_num⟩) =
      g lam δ z ⟨1, by norm_num⟩ * g lam δ z ⟨0, by norm_num⟩ * g lam δ z ⟨1, by norm_num⟩ := by
  have h : ofBraid lam δ z 3 (BraidGroup.σ ⟨0, by norm_num⟩ * BraidGroup.σ ⟨1, by norm_num⟩ *
        BraidGroup.σ ⟨0, by norm_num⟩) =
      g lam δ z ⟨0, by norm_num⟩ * g lam δ z ⟨1, by norm_num⟩ * g lam δ z ⟨0, by norm_num⟩ := by
    rw [map_mul, map_mul, ofBraid_σ, ofBraid_σ]
  exact ⟨h, h.trans (g_mul_g_mul_g lam δ z _ _ rfl)⟩

/-- The character `g ↦ q`, `e ↦ 0` sends the image of a braid to `q` to the power the exponent
sum of the braid. -/
theorem heckeChar_ofBraid (q : Rˣ) (hq : (q : R) - ((q⁻¹ : Rˣ) : R) = -z) (β : BraidGroup n) :
    heckeChar lam δ z q hq n (ofBraid lam δ z n β : BWMAlgebra R lam δ z n) =
      ((q ^ Multiplicative.toAdd (BraidGroup.exponentSum n β) : Rˣ) : R) := by
  have h : (Units.map (heckeChar lam δ z q hq n : BWMAlgebra R lam δ z n →* R)).comp
      (ofBraid lam δ z n) = (zpowersHom Rˣ q).comp (BraidGroup.exponentSum n) := by
    refine BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ofBraid_σ, BraidGroup.exponentSum_σ,
      Units.coe_map, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    exact heckeChar_g lam δ z q hq i
  have h2 := congrArg Units.val (DFunLike.congr_fun h β)
  rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, Units.coe_map, zpowersHom_apply] at h2

/-- With at most one strand, at the edge of the source's range and outside it, `ψ` is the
trivial homomorphism. -/
theorem ofBraid_eq_one_of_le_one (hn : n ≤ 1) : ofBraid lam δ z n = 1 :=
  BraidGroup.hom_ext fun i => absurd i.isLt (by omega)

/-- Something that is not a value of `ψ`: when the character `g ↦ q`, `e ↦ 0` exists, no `e i`
is a unit, so no `e i` is the image of a braid. -/
theorem ofBraid_ne_e [Nontrivial R] (q : Rˣ) (hq : (q : R) - ((q⁻¹ : Rˣ) : R) = -z)
    (i : Fin (n - 1)) (β : BraidGroup n) :
    (ofBraid lam δ z n β : BWMAlgebra R lam δ z n) ≠ e lam δ z i := by
  intro h
  have h1 := congrArg (heckeChar lam δ z q hq n) h
  rw [heckeChar_ofBraid, heckeChar_e] at h1
  exact Units.ne_zero _ h1

end braid

/-! ### A real example over the rational numbers -/

section rational

/-- The unit `3` of `ℚ`. -/
def three : ℚˣ := Units.mk0 3 (by norm_num)

/-- The unit `2` of `ℚ`. -/
def two : ℚˣ := Units.mk0 2 (by norm_num)

/-- The unit `-1 / 2` of `ℚ`. -/
def negHalf : ℚˣ := Units.mk0 (-1 / 2) (by norm_num)

/-- The parameters `λ = 3`, `δ = 25 / 9`, `z = -3 / 2` satisfy the source's condition. -/
theorem param_rat : ((three⁻¹ : ℚˣ) : ℚ) - three = -3 / 2 * (25 / 9 - 1) := by
  show (3 : ℚ)⁻¹ - 3 = -3 / 2 * (25 / 9 - 1)
  norm_num

/-- The unit `2` is a root of `q - q⁻¹ = -z` for `z = -3 / 2`. -/
theorem two_sub_inv : ((two : ℚˣ) : ℚ) - ((two⁻¹ : ℚˣ) : ℚ) = -(-3 / 2) := by
  show (2 : ℚ) - 2⁻¹ = -(-3 / 2)
  norm_num

/-- The unit `-1 / 2` is the other root of `q - q⁻¹ = -z` for `z = -3 / 2`. -/
theorem negHalf_sub_inv : ((negHalf : ℚˣ) : ℚ) - ((negHalf⁻¹ : ℚˣ) : ℚ) = -(-3 / 2) := by
  show (-1 / 2 : ℚ) - (-1 / 2)⁻¹ = -(-3 / 2)
  norm_num

/-- A real example: over `ℚ`, for `λ = 3`, `δ = 25 / 9`, `z = -3 / 2`, the algebra on two
strands is free of rank three on `1`, `g`, `e`, the rank `(2n - 1)!!` of the
Birman–Wenzl–Murakami algebra for `n = 2`. -/
theorem bijective_two_rat (i : Fin (2 - 1)) :
    Function.Bijective fun p : ℚ × ℚ × ℚ =>
      p.1 • (1 : BWMAlgebra ℚ three (25 / 9) (-3 / 2) 2) +
        p.2.1 • (g three (25 / 9) (-3 / 2) i : BWMAlgebra ℚ three (25 / 9) (-3 / 2) 2) +
        p.2.2 • e three (25 / 9) (-3 / 2) i := by
  constructor
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    have h1 := congrArg (loopChar three (25 / 9) (-3 / 2) param_rat) h
    have h2 := congrArg (heckeChar three (25 / 9) (-3 / 2) two two_sub_inv 2) h
    have h3 := congrArg (heckeChar three (25 / 9) (-3 / 2) negHalf negHalf_sub_inv 2) h
    simp only [map_add, map_smul, map_one, loopChar_g, loopChar_e, heckeChar_g, heckeChar_e,
      smul_eq_mul, mul_one, mul_zero, add_zero] at h1 h2 h3
    have e1 : ((three⁻¹ : ℚˣ) : ℚ) = 1 / 3 := by show (3 : ℚ)⁻¹ = 1 / 3; norm_num
    have e2 : ((two : ℚˣ) : ℚ) = 2 := rfl
    have e3 : ((negHalf : ℚˣ) : ℚ) = -1 / 2 := rfl
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show a = a'
      linear_combination (1 / 5 : ℚ) * h2 + (4 / 5 : ℚ) * h3
    · show b = b'
      linear_combination (2 / 5 : ℚ) * h2 - (2 / 5 : ℚ) * h3
    · show c = c'
      linear_combination (9 / 25 : ℚ) * h1 - (3 / 25 : ℚ) * h2 - (6 / 25 : ℚ) * h3
  · intro x
    obtain ⟨a, b, c, rfl⟩ := exists_eq_of_two three (25 / 9) (-3 / 2) i x
    exact ⟨(a, b, c), rfl⟩

/-- In the example over `ℚ`, on any number of strands, `ψ` is injective on the powers of a
generator: the image of `σ i` has infinite order. -/
theorem ofBraid_σ_zpow_injective_rat (n : ℕ) (i : Fin (n - 1)) :
    Function.Injective fun k : ℤ =>
      ofBraid three (25 / 9 : ℚ) (-3 / 2) n (BraidGroup.σ i ^ k) := by
  intro k l h
  have h1 := congrArg (fun u : (BWMAlgebra ℚ three (25 / 9) (-3 / 2) n)ˣ =>
    heckeChar three (25 / 9) (-3 / 2) two two_sub_inv n
      (u : BWMAlgebra ℚ three (25 / 9) (-3 / 2) n)) h
  simp only [heckeChar_ofBraid, BraidGroup.toAdd_exponentSum_σ_zpow] at h1
  have h2 : (2 : ℚ) ^ k = 2 ^ l := by
    simpa only [Units.val_zpow_eq_zpow_val, show ((two : ℚˣ) : ℚ) = 2 from rfl] using h1
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h2

/-- In the example over `ℚ` the homomorphism `ψ` is not its mirror image `σ i ↦ (g i)⁻¹`. -/
theorem ofBraid_σ_ne_inv_rat (n : ℕ) (i : Fin (n - 1)) :
    ofBraid three (25 / 9 : ℚ) (-3 / 2) n (BraidGroup.σ i) ≠
      (g three (25 / 9 : ℚ) (-3 / 2) i)⁻¹ := by
  intro h
  have h1 : ofBraid three (25 / 9 : ℚ) (-3 / 2) n (BraidGroup.σ i ^ (1 : ℤ)) =
      ofBraid three (25 / 9 : ℚ) (-3 / 2) n (BraidGroup.σ i ^ (-1 : ℤ)) := by
    rw [zpow_one, zpow_neg_one, map_inv, ofBraid_σ]
    rwa [ofBraid_σ] at h
  exact absurd (ofBraid_σ_zpow_injective_rat n i h1) (by norm_num)

end rational

/-! ### More strands: the parameters of the Kauffman bracket -/

section bracket

open TemperleyLiebB

/-- For the parameters `λ = -q³`, `δ = d`, `z = q⁻¹ - q` of the Kauffman bracket, with
`q² + q⁻² + d = 0` and `d ≠ 0`, a multiple `c • e i` vanishes only for `c = 0`, on any number of
strands: the closure of `e_i` in the Temperley–Lieb algebra has `n - 1` loops. -/
theorem eq_zero_of_smul_e_bracket {K : Type*} [Field K] {n : ℕ} (q : Kˣ) (d : K)
    (hS : (q : K) ^ 2 + (q : K)⁻¹ ^ 2 + d = 0) (hd : d ≠ 0) (c : K) (i : Fin (n - 1))
    (h : c • e (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) i = 0) : c = 0 := by
  have h1 := congrArg (fun x => markovTrace K d n (toTL q d hS n x)) h
  simp only [map_smul, map_zero, toTL_e, markovTrace_gen, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hd)

/-- The parameters `q = 2`, `d = -17 / 4` satisfy `q² + q⁻² + d = 0`. -/
theorem param_bracket_rat :
    ((two : ℚˣ) : ℚ) ^ 2 + ((two : ℚˣ) : ℚ)⁻¹ ^ 2 + (-17 / 4) = 0 := by
  show (2 : ℚ) ^ 2 + (2 : ℚ)⁻¹ ^ 2 + (-17 / 4) = 0
  norm_num

/-- On any number of strands, over `ℚ` for `λ = -8`, `δ = -17 / 4`, `z = 2⁻¹ - 2`, neighbouring
generators have `e g e ≠ λ⁻¹ e` (they satisfy `e g e = λ e`, by `e_g_e`). -/
theorem e_g_e_ne_inv_rat {n : ℕ} (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) i *
        (g (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) j :
          BWMAlgebra ℚ (-two ^ 3) (-17 / 4) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) n) *
        e (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) i ≠
      (((-two ^ 3)⁻¹ : ℚˣ) : ℚ) •
        e (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) i := by
  intro hc
  rw [e_g_e _ _ _ i j h, ← sub_eq_zero, ← sub_smul] at hc
  have h1 := eq_zero_of_smul_e_bracket two (-17 / 4) param_bracket_rat (by norm_num) _ i hc
  rw [Units.val_inv_eq_inv_val, val_neg_cube] at h1
  norm_num [show ((two : ℚˣ) : ℚ) = 2 from rfl] at h1

end bracket

/-! ### Inverting the crossings -/

section invert

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The inverses of the crossings and the same `e i` satisfy the relations for the parameters
`λ⁻¹`, `δ`, `-z`. -/
theorem relations_inv (lam lam' : Rˣ) (δ z z' : R) (hl : lam' = lam⁻¹) (hz : z' = -z) :
    Relations lam δ z (fun i : Fin (n - 1) => (g lam' δ z' i)⁻¹)
      (e lam' δ z' (n := n)) := by
  subst hl hz
  have hr := relations lam⁻¹ δ (-z) (n := n)
  refine ⟨hr.e_mul_e, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, hr.e_comm, hr.e_e_e,
    fun i j h => ?_, fun i j h => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j h => ?_⟩
  · have hb := congrArg (·⁻¹) (g_mul_g_mul_g lam⁻¹ δ (-z) i j h)
    simp only [mul_inv_rev, ← mul_assoc] at hb
    exact congrArg Units.val hb
  · exact congrArg Units.val
      (Commute.inv_inv (show Commute _ _ from g_mul_g_comm lam⁻¹ δ (-z) i j h)).eq
  · exact (Commute.units_inv_left (show Commute _ _ from hr.g_e_comm i j h)).eq
  · rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, hr.g_g_e j i (by rwa [Nat.dist_comm]), hr.e_e_e i j h]
  · rw [Units.mul_inv_eq_iff_eq_mul, Units.mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc,
      ← mul_assoc (e lam⁻¹ δ (-z) j), hr.e_g_g j i (by rwa [Nat.dist_comm]), ← mul_assoc,
      hr.e_e_e i j h]
  · rw [inv_inv, ← neg_sub, hr.skein i, neg_smul, neg_neg]
  · rw [Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, hr.g_mul_e i, inv_inv, smul_smul,
      Units.inv_mul, one_smul]
  · rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, hr.e_mul_g i, inv_inv, smul_smul,
      Units.inv_mul, one_smul]
  · rw [g_inv_eq, mul_sub, sub_mul, hr.e_g_e i j h, mul_smul_comm, smul_mul_assoc, mul_sub,
      mul_one, sub_mul, hr.e_e_e i j h, hr.e_mul_e i]
    have hk := smul_e_eq_zero lam⁻¹ δ (-z) i
    rw [inv_inv] at hk
    linear_combination (norm := module) (-1 : R) • hk

/-- The source's isomorphism from `W_n(λ, z, δ)` to `W_n(λ⁻¹, -z, δ)`: it sends each crossing to
the inverse crossing and fixes each `e i`. -/
theorem exists_invertCrossings (lam : Rˣ) (δ z : R) :
    ∃ β : BWMAlgebra R lam δ z n ≃ₐ[R] BWMAlgebra R lam⁻¹ δ (-z) n,
      (∀ i, β (g lam δ z i : BWMAlgebra R lam δ z n) =
        (((g lam⁻¹ δ (-z) i)⁻¹ : (BWMAlgebra R lam⁻¹ δ (-z) n)ˣ) :
          BWMAlgebra R lam⁻¹ δ (-z) n)) ∧
      ∀ i, β (e lam δ z i) = e lam⁻¹ δ (-z) i := by
  let f := lift (relations_inv (n := n) lam lam⁻¹ δ z (-z) rfl rfl)
  let f' := lift (relations_inv (n := n) lam⁻¹ lam δ (-z) z (inv_inv lam).symm (neg_neg z).symm)
  refine ⟨AlgEquiv.ofAlgHom f f' (algHom_ext (fun i => ?_) fun i => ?_)
    (algHom_ext (fun i => ?_) fun i => ?_), fun i => lift_g _ i, fun i => lift_e _ i⟩
  · rw [AlgHom.comp_apply, lift_g, AlgHom.id_apply]
    exact (lift_g_inv _ i).trans (congrArg Units.val (inv_inv _))
  · rw [AlgHom.comp_apply, lift_e, lift_e, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, lift_g, AlgHom.id_apply]
    exact (lift_g_inv _ i).trans (congrArg Units.val (inv_inv _))
  · rw [AlgHom.comp_apply, lift_e, lift_e, AlgHom.id_apply]

/-- By the tangle relations every `e i` lies in each two-sided ideal that contains `e 0`. -/
theorem e_mem_of_e_zero_mem (lam : Rˣ) (δ z : R) (I : TwoSidedIdeal (BWMAlgebra R lam δ z n))
    (h0 : ∀ i : Fin (n - 1), i.val = 0 → e lam δ z i ∈ I) (i : Fin (n - 1)) :
    e lam δ z i ∈ I := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact h0 _ rfl
  | succ k ih =>
    rw [← (relations lam δ z).e_e_e ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩
      (by unfold Nat.dist; simp)]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (ih _))

end invert

/-! ### A character on every number of strands -/

section scalar

/-- The unit `I` of `ℂ`. -/
noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The parameters `λ = -I`, `δ = -1`, `z = -I` satisfy the source's condition. -/
theorem param_complex :
    (((-unitI)⁻¹ : ℂˣ) : ℂ) - ((-unitI : ℂˣ) : ℂ) = -Complex.I * (-1 - 1) := by
  simp [unitI, Complex.inv_I]
  ring

/-- On any number of strands the algebra over `ℂ` for `λ = -I`, `δ = -1`, `z = -I` has the
character `g i ↦ I`, `e i ↦ -1`. -/
theorem exists_scalarChar_complex (n : ℕ) :
    ∃ χ : BWMAlgebra ℂ (-unitI) (-1) (-Complex.I) n →ₐ[ℂ] ℂ,
      (∀ i : Fin (n - 1), χ (g (-unitI) (-1) (-Complex.I) i :
        BWMAlgebra ℂ (-unitI) (-1) (-Complex.I) n) = Complex.I) ∧
      ∀ i : Fin (n - 1), χ (e (-unitI) (-1) (-Complex.I) i) = -1 := by
  refine ⟨lift (lam := -unitI) (δ := (-1 : ℂ)) (z := -Complex.I) (G := fun _ => unitI)
    (E := fun _ => -1) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun i => lift_g _ i, fun i => lift_e _ i⟩ <;> intros <;>
    (simp [unitI, Complex.inv_I, Complex.I_mul_I]; try ring)

end scalar

/-! ### Symmetries of the presentation and the quotient by the `e i` -/

section symmetry

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-- A pair of neighbouring crossings carries `e i` to its neighbour: from relation (5),
`g i g j e i = e j g i g j` for `j = i ± 1`. -/
theorem g_g_e_eq_e_g_g (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g lam δ z i : BWMAlgebra R lam δ z n) * g lam δ z j * e lam δ z i =
      e lam δ z j * g lam δ z i * g lam δ z j :=
  (tangle lam δ z i j h).2.1.trans (tangle lam δ z j i h.symm).2.2.symm

/-- The crossing as a unit of the opposite algebra. -/
def gOp (i : Fin (n - 1)) : (BWMAlgebra R lam δ z n)ᵐᵒᵖˣ where
  val := MulOpposite.op (g lam δ z i : BWMAlgebra R lam δ z n)
  inv := MulOpposite.op (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n)
  val_inv := by rw [← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one]
  inv_val := by rw [← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one]

/-- The presentation reads the same from right to left. -/
theorem relations_op :
    Relations lam δ z (gOp lam δ z (n := n)) (fun i => MulOpposite.op (e lam δ z i)) where
  e_mul_e i := by
    rw [← MulOpposite.op_mul, (relations lam δ z).e_mul_e, MulOpposite.op_smul]
  braid i j h := MulOpposite.unop_injective <| by
    simpa only [gOp, MulOpposite.unop_mul, MulOpposite.unop_op, ← mul_assoc] using
      (relations lam δ z).braid i j h
  g_comm i j h := MulOpposite.unop_injective <| by
    simpa only [gOp, MulOpposite.unop_mul, MulOpposite.unop_op] using
      ((relations lam δ z).g_comm i j h).symm
  g_e_comm i j h := MulOpposite.unop_injective <| by
    simpa only [gOp, MulOpposite.unop_mul, MulOpposite.unop_op] using
      ((relations lam δ z).g_e_comm i j h).symm
  e_comm i j h := MulOpposite.unop_injective <| by
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      ((relations lam δ z).e_comm i j h).symm
  e_e_e i j h := MulOpposite.unop_injective <| by
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, ← mul_assoc] using
      (relations lam δ z).e_e_e i j h
  g_g_e i j h := MulOpposite.unop_injective <| by
    simpa only [gOp, MulOpposite.unop_mul, MulOpposite.unop_op, ← mul_assoc] using
      (relations lam δ z).e_g_g i j h
  e_g_g i j h := MulOpposite.unop_injective <| by
    simpa only [gOp, MulOpposite.unop_mul, MulOpposite.unop_op, ← mul_assoc] using
      (relations lam δ z).g_g_e i j h
  skein i := MulOpposite.unop_injective <| by
    simpa only [gOp, Units.inv_mk, MulOpposite.unop_sub, MulOpposite.unop_smul,
      MulOpposite.unop_op, MulOpposite.unop_one] using (relations lam δ z).skein i
  g_mul_e i := MulOpposite.unop_injective <| by
    simpa only [gOp, MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op] using
      (relations lam δ z).e_mul_g i
  e_mul_g i := MulOpposite.unop_injective <| by
    simpa only [gOp, MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op] using
      (relations lam δ z).g_mul_e i
  e_g_e i j h := MulOpposite.unop_injective <| by
    simpa only [gOp, MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op,
      ← mul_assoc] using (relations lam δ z).e_g_e i j h

/-- The source's anti-automorphism `α`: a linear involution that reverses products and fixes
every `g i` and every `e i`. -/
theorem exists_antiAutomorphism :
    ∃ α : BWMAlgebra R lam δ z n →ₗ[R] BWMAlgebra R lam δ z n,
      α 1 = 1 ∧ (∀ x y, α (x * y) = α y * α x) ∧ (∀ x, α (α x) = x) ∧
      (∀ i : Fin (n - 1), α (g lam δ z i : BWMAlgebra R lam δ z n) = g lam δ z i) ∧
      ∀ i : Fin (n - 1), α (e lam δ z i) = e lam δ z i := by
  let f := lift (relations_op lam δ z (n := n))
  have hg : ∀ i : Fin (n - 1), MulOpposite.unop (f (g lam δ z i : BWMAlgebra R lam δ z n)) = g lam δ z i :=
    fun i => congrArg MulOpposite.unop (lift_g (relations_op lam δ z) i)
  have he : ∀ i : Fin (n - 1), MulOpposite.unop (f (e lam δ z i)) = e lam δ z i :=
    fun i => congrArg MulOpposite.unop (lift_e (relations_op lam δ z) i)
  refine ⟨(MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ f.toLinearMap,
    congrArg MulOpposite.unop (map_one f),
    fun x y => congrArg MulOpposite.unop (map_mul f x y), fun x => ?_, hg, he⟩
  change MulOpposite.unop (f (MulOpposite.unop (f x))) = x
  induction x using BWMAlgebra.induction with
  | halg r => simp [AlgHom.commutes]
  | hg i => rw [hg, hg]
  | hginv i =>
    have h : MulOpposite.unop (f (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) :
        BWMAlgebra R lam δ z n)) = ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) :=
      congrArg MulOpposite.unop (lift_g_inv (relations_op lam δ z) i)
    rw [h, h]
  | he i => rw [he, he]
  | hadd x y hx hy => rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, hx, hy]
  | hmul x y hx hy => rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, hx, hy]

/-- The presentation reads the same with the strands counted from the other side. -/
theorem relations_rev :
    Relations lam δ z (fun i : Fin (n - 1) => g lam δ z i.rev) (fun i => e lam δ z i.rev) := by
  have hr := relations lam δ z (n := n)
  have hd : ∀ i j : Fin (n - 1), Nat.dist i.rev.val j.rev.val = Nat.dist i.val j.val := fun i j => by
    have hi := i.isLt; have hj := j.isLt
    simp only [Fin.val_rev, Nat.dist]; omega
  have hs : ∀ i j : Fin (n - 1), ∀ c : ℕ, i.val + c + 1 = j.val + 1 →
      j.rev.val + c = i.rev.val := fun i j c h => by
    have hi := i.isLt; have hj := j.isLt
    simp only [Fin.val_rev]; omega
  exact ⟨fun i => hr.e_mul_e _, fun i j h => (hr.braid _ _ (hs i j 1 (by omega))).symm,
    fun i j h => hr.g_comm_of_dist _ _ (by rw [hd]; unfold Nat.dist; omega),
    fun i j h => hr.g_e_comm _ _ (by rwa [hd]),
    fun i j h => hr.e_comm_of_dist _ _ (by rw [hd]; unfold Nat.dist; omega),
    fun i j h => hr.e_e_e _ _ (by rwa [hd]), fun i j h => hr.g_g_e _ _ (by rwa [hd]),
    fun i j h => hr.e_g_g _ _ (by rwa [hd]), fun i => hr.skein _, fun i => hr.g_mul_e _,
    fun i => hr.e_mul_g _, fun i j h => hr.e_g_e _ _ (by rwa [hd])⟩

/-- The source's automorphism `ϱ`, an involution: it sends `g i`, `e i` to the generators of the
same pair counted from the other side. -/
theorem exists_reverse :
    ∃ ρ : BWMAlgebra R lam δ z n ≃ₐ[R] BWMAlgebra R lam δ z n,
      (∀ i : Fin (n - 1), ρ (g lam δ z i : BWMAlgebra R lam δ z n) = g lam δ z i.rev) ∧
      ∀ i : Fin (n - 1), ρ (e lam δ z i) = e lam δ z i.rev := by
  let f := lift (relations_rev lam δ z (n := n))
  have hff : f.comp f = AlgHom.id R _ := algHom_ext
    (fun i => by rw [AlgHom.comp_apply, lift_g, lift_g, Fin.rev_rev, AlgHom.id_apply])
    fun i => by rw [AlgHom.comp_apply, lift_e, lift_e, Fin.rev_rev, AlgHom.id_apply]
  exact ⟨AlgEquiv.ofAlgHom f f hff hff, fun i => lift_g _ i, fun i => lift_e _ i⟩

/-- The source's standard map `ι` to one more strand, which keeps the index of every generator,
and its shift `S`, which raises every index by one. -/
theorem exists_incl_shift :
    ∃ ι S : BWMAlgebra R lam δ z n →ₐ[R] BWMAlgebra R lam δ z (n + 1),
      (∀ i : Fin (n - 1), ∀ j k : Fin (n + 1 - 1), j.val = i.val → k.val = i.val + 1 →
        ι (g lam δ z i : BWMAlgebra R lam δ z n) = g lam δ z j ∧
        ι (e lam δ z i) = e lam δ z j ∧
        S (g lam δ z i : BWMAlgebra R lam δ z n) = g lam δ z k ∧
        S (e lam δ z i) = e lam δ z k) := by
  obtain ⟨ρ, hρg, hρe⟩ := exists_reverse lam δ z (n := n)
  obtain ⟨ρ', hρg', hρe'⟩ := exists_reverse lam δ z (n := n + 1)
  refine ⟨incl lam δ z (Nat.le_succ n),
    ρ'.toAlgHom.comp ((incl lam δ z (Nat.le_succ n)).comp ρ.toAlgHom), fun i j k hj hk => ?_⟩
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [incl_g]
    congr 2
    exact Fin.ext hj.symm
  · rw [incl_e]
    congr 1
    exact Fin.ext hj.symm
  · change ρ' (incl lam δ z _ (ρ (g lam δ z i : BWMAlgebra R lam δ z n))) = _
    rw [hρg, incl_g, hρg']
    congr 2
    refine Fin.ext ?_
    simp [Fin.val_rev]
    omega
  · change ρ' (incl lam δ z _ (ρ (e lam δ z i))) = _
    rw [hρe, incl_e, hρe']
    congr 1
    refine Fin.ext ?_
    simp [Fin.val_rev]
    omega

/-- Modulo the `e i` the algebra is the Hecke algebra: units with the braid relations and
`G² = 1 - z G` are the images of the `g i` under exactly one algebra map that kills every
`e i`. -/
theorem existsUnique_algHom_of_hecke {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → (G i : A) * G j * G i = G j * G i * G j)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (G i : A) * G j = G j * G i)
    (hquad : ∀ i, (G i : A) * G i = 1 - z • (G i : A)) :
    ∃! φ : BWMAlgebra R lam δ z n →ₐ[R] A,
      (∀ i, φ (g lam δ z i : BWMAlgebra R lam δ z n) = G i) ∧ ∀ i, φ (e lam δ z i) = 0 := by
  refine existsUnique_algHom lam δ z G (fun _ => 0) ⟨?_, hbraid, hcomm, ?_, ?_, ?_, ?_, ?_,
    fun i => ?_, ?_, ?_, ?_⟩
  all_goals try (intros; simp)
  have h : (((G i)⁻¹ : Aˣ) : A) = (G i : A) + z • 1 :=
    Units.inv_eq_of_mul_eq_one_right (by rw [mul_add, hquad, mul_smul_comm, mul_one, sub_add_cancel])
  rw [h]
  module

/-- Two by two matrices with the Temperley–Lieb relations for the loop value `-17 / 4`. -/
def matE : Fin (3 - 1) → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![-17 / 4, 1; 0, 0], !![0, 0; 1, -17 / 4]]

/-- The unit `2 + E / 2`. -/
def matG (i : Fin (3 - 1)) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := (2 : ℚ) • 1 + (1 / 2 : ℚ) • matE i
  inv := (1 / 2 : ℚ) • 1 + (2 : ℚ) • matE i
  val_inv := by
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [matE, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  inv_val := by
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [matE, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- On three strands, for the parameters `λ = -8`, `δ = -17 / 4`, `z = 1 / 2 - 2` of the bracket
at `q = 2`, the algebra acts on the plane by `e 0 ↦ (δ, 1; 0, 0)`, `e 1 ↦ (0, 0; 1, δ)`,
`g i ↦ 2 + e i / 2`. -/
theorem exists_matrixRep :
    ∃ φ : BWMAlgebra ℚ (-two ^ 3) (-17 / 4) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) 3 →ₐ[ℚ]
        Matrix (Fin 2) (Fin 2) ℚ,
      (∀ i, φ (g (n := 3) (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) i :
          BWMAlgebra ℚ (-two ^ 3) (-17 / 4) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) 3) =
        (2 : ℚ) • 1 + (1 / 2 : ℚ) •
          (![!![-17 / 4, 1; 0, 0], !![0, 0; 1, -17 / 4]] :
            Fin (3 - 1) → Matrix (Fin 2) (Fin 2) ℚ) i) ∧
      ∀ i, φ (e (n := 3) (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) i) =
        (![!![-17 / 4, 1; 0, 0], !![0, 0; 1, -17 / 4]] :
          Fin (3 - 1) → Matrix (Fin 2) (Fin 2) ℚ) i := by
  have h2 : ((two : ℚˣ) : ℚ) = 2 := rfl
  have hd : ∀ i j : Fin (3 - 1), ¬ 2 ≤ Nat.dist i.val j.val := fun i j => by
    have := i.isLt; have := j.isLt; unfold Nat.dist; omega
  have h : Relations (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) matG matE := by
    refine Relations.of_temperleyLieb (-two ^ 3) (-17 / 4) ((two : ℚˣ) : ℚ) ((two : ℚˣ) : ℚ)⁻¹
      (mul_inv_cancel₀ (Units.ne_zero _)) param_bracket_rat (val_neg_cube two)
      (val_inv_neg_cube two) matE (fun i => ?_) (fun i j hij => ?_)
      (fun i j hij => absurd hij (hd i j)) matG (fun i => by simp [matG, h2])
      fun i => by simp [matG, h2]
    · ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [matE, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [Nat.dist] at hij <;>
        ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [matE, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨lift h, fun i => lift_g h i, fun i => lift_e h i⟩

/-- On three strands `e 0 e 1` differs from `e 1 e 0`. -/
theorem e_mul_e_ne :
    e (n := 3) (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) ⟨0, by norm_num⟩ *
        e (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) ⟨1, by norm_num⟩ ≠
      e (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) ⟨1, by norm_num⟩ *
        e (-two ^ 3) (-17 / 4 : ℚ) (((two : ℚˣ) : ℚ)⁻¹ - (two : ℚˣ)) ⟨0, by norm_num⟩ := by
  obtain ⟨φ, -, hφ⟩ := exists_matrixRep
  intro h
  have h1 := congrFun (congrFun (congrArg φ h) 0) 0
  rw [map_mul, map_mul, hφ, hφ] at h1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1

end symmetry

/-! ### The plus form of Birman and Wenzl -/

section plusForm

variable {R : Type*} [CommRing R] (a z j : Rˣ) {n : ℕ}

/-- The parameters `λ = j⁻¹ * a`, `δ = -delta a z` and `j⁻¹ * z` satisfy the source's
condition `λ⁻¹ - λ = z (δ - 1)`. -/
theorem plusForm_param (hj : (j : R) * j = -1) :
    (((j⁻¹ * a)⁻¹ : Rˣ) : R) - ((j⁻¹ * a : Rˣ) : R) =
      ((j⁻¹ * z : Rˣ) : R) * (-BMWAlgebraB.delta a z - 1) := by
  rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, Units.val_mul,
    val_inv_of_mul_self j hj, BMWAlgebraB.delta]
  linear_combination (-((j : R) * ((a : R) + ((a⁻¹ : Rˣ) : R)))) * Units.mul_inv z

/-- Over a ring with a unit `j` of square `-1` the algebra of this file is the algebra
`BMWAlgebraB` of Birman and Wenzl: the isomorphism sends `g i` to `j • g i`. -/
theorem plusFormEquiv_g (hj : (j : R) * j = -1) (i : Fin (n - 1)) :
    plusFormEquiv a z j hj n
      (g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i :
        BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) =
      (j : R) • (BMWAlgebraB.g a z i : BMWAlgebraB R a z n) :=
  toPlus_g a z j hj i

/-- The isomorphism with the algebra of Birman and Wenzl sends `e i` to `-e i`. -/
theorem plusFormEquiv_e (hj : (j : R) * j = -1) (i : Fin (n - 1)) :
    plusFormEquiv a z j hj n (e (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i) =
      -BMWAlgebraB.e a z i :=
  toPlus_e a z j hj i

/-- Under the isomorphism the image `ψ (σ i)` of an Artin generator corresponds to `j` times its
image under the homomorphism `BMWAlgebraB.ofBraid` of the plus form. -/
theorem plusFormEquiv_ofBraid_σ (hj : (j : R) * j = -1) (i : Fin (n - 1)) :
    plusFormEquiv a z j hj n
      (ofBraid (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n (BraidGroup.σ i) :
        BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) =
      (j : R) • (BMWAlgebraB.ofBraid a z n (BraidGroup.σ i) : BMWAlgebraB R a z n) := by
  rw [ofBraid_σ, plusFormEquiv_g, BMWAlgebraB.ofBraid, BraidGroup.lift_σ]

end plusForm

end BWMAlgebra.MinusFormSanity
