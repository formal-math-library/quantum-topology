import Canon.BMW.Complex
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.BMW.Legacy
import Canon.Lemmas.BMW.SmallStrands
import Canon.Lemmas.Braid.Basic

/-!
# Tests for the Birman–Murakami–Wenzl algebra with complex parameters

* The generators `G_i` satisfy the relations (a), (b), (c) of the source, and the algebra is
  universal for them: units `γ_i` of a complex algebra that satisfy these relations are the
  images of the `G_i` under exactly one algebra map.
* The algebra is `BMWAlgebraB` over `ℂ`, and the quotient `BirmanWenzlAlgebra` of the group
  algebra of the braid group, by isomorphisms that match the generators; the braid group maps
  to its units by `σ_i ↦ G_i`.
* Values: the algebra on at most one strand is `ℂ`; on `n` strands the dimension is
  `1 · 3 · 5 ⋯ (2 n - 1)`; on two strands `1`, `G_1`, `E_1` are linearly independent, `G_1` is
  a root of `(X - l⁻¹) (X² - m X + 1)`, and the algebra has a character for each root.
* What fails: `E_1` is neither zero nor invertible, the quadratic relation of the Hecke algebra
  fails for `G_1`, the untwisting relation fails with `l` in place of `l⁻¹` or with `m` in place
  of `l`, and the two generators on three strands do not commute.
-/

namespace ComplexBMWAlgebraSanity

open ComplexBMWAlgebra

/-- The element `m⁻¹ (γ + γ⁻¹) - 1` attached to a unit `γ` of a complex algebra. -/
def cupCap {A : Type*} [Ring A] [Algebra ℂ A] (m : ℂˣ) (γ : Aˣ) : A :=
  ((m⁻¹ : ℂˣ) : ℂ) • ((γ : A) + ((γ⁻¹ : Aˣ) : A)) - 1

/-- The relations (a), (b), (c) of the source for a family of units `γ i` of a complex algebra,
where `E_i` is read as `cupCap m (γ i)`. -/
structure Relations {A : Type*} [Ring A] [Algebra ℂ A] (l m : ℂˣ) {n : ℕ}
    (γ : Fin (n - 1) → Aˣ) : Prop where
  comm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (γ i : A) * γ j = γ j * γ i
  braid : ∀ i j : Fin (n - 1), j.val = i.val + 1 → (γ i : A) * γ j * γ i = γ j * γ i * γ j
  e_e_e : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    cupCap m (γ i) * cupCap m (γ j) * cupCap m (γ i) = cupCap m (γ i)
  g_g_e : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    (γ j : A) * γ i * cupCap m (γ j) = cupCap m (γ i) * cupCap m (γ j)
  e_g_g : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    cupCap m (γ i) * γ j * γ i = cupCap m (γ i) * cupCap m (γ j)
  g_e_g : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    (γ j : A) * cupCap m (γ i) * γ j = ((γ i)⁻¹ : Aˣ) * cupCap m (γ j) * ((γ i)⁻¹ : Aˣ)
  g_e_e : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    (γ j : A) * cupCap m (γ i) * cupCap m (γ j) = ((γ i)⁻¹ : Aˣ) * cupCap m (γ j)
  e_e_g : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    cupCap m (γ j) * cupCap m (γ i) * γ j = cupCap m (γ j) * ((γ i)⁻¹ : Aˣ)
  e_g_e : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
    cupCap m (γ i) * γ j * cupCap m (γ i) = (l : ℂ) • cupCap m (γ i)
  g_mul_e : ∀ i, (γ i : A) * cupCap m (γ i) = ((l⁻¹ : ℂˣ) : ℂ) • cupCap m (γ i)
  e_mul_g : ∀ i, cupCap m (γ i) * γ i = ((l⁻¹ : ℂˣ) : ℂ) • cupCap m (γ i)
  e_mul_e : ∀ i, cupCap m (γ i) * cupCap m (γ i) =
    (((m⁻¹ : ℂˣ) : ℂ) * ((l : ℂ) + ((l⁻¹ : ℂˣ) : ℂ)) - 1) • cupCap m (γ i)
  g_mul_g : ∀ i, (γ i : A) * γ i =
    (m : ℂ) • ((γ i : A) + ((l⁻¹ : ℂˣ) : ℂ) • cupCap m (γ i)) - 1

variable (l m : ℂˣ) {n : ℕ}

/-! ### The presentation -/

/-- The element `E_i` is the element `m⁻¹ (G_i + G_i⁻¹) - 1`, so `G_i + G_i⁻¹ = m (1 + E_i)`. -/
theorem G_add_inv (i : Fin (n - 1)) :
    (G l m i : ComplexBMWAlgebra l m n) + ((G l m i)⁻¹ : (ComplexBMWAlgebra l m n)ˣ) =
      (m : ℂ) • (1 + E l m i) := by
  rw [E, add_sub_cancel, smul_smul, Units.mul_inv, one_smul]

/-- The generators `G_i` satisfy the relations (a), (b), (c) of the source. -/
theorem relations_G : Relations l m (G l m (n := n)) := by
  have hE : ∀ i : Fin (n - 1), cupCap m (G l m i) = BMWAlgebraB.e l m i := fun i =>
    (BMWAlgebraB.e_eq l m i).symm
  have hδ : BMWAlgebraB.delta l m = ((m⁻¹ : ℂˣ) : ℂ) * ((l : ℂ) + ((l⁻¹ : ℂˣ) : ℂ)) - 1 := by
    rw [BMWAlgebraB.delta, mul_comm]
  refine ⟨BMWAlgebraB.g_comm l m, BMWAlgebraB.g_braid l m, fun i j h => ?_, fun i j h => ?_,
    fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hE, hE]
    exact BMWAlgebraB.e_e_e l m i j h
  · rw [hE, hE]
    exact BMWAlgebraB.g_g_e l m j i h.symm
  · rw [hE, hE]
    exact BMWAlgebraB.e_g_g l m i j h
  · rw [hE, hE]
    exact BMWAlgebraB.g_e_g l m i j h
  · rw [hE, hE]
    exact BMWAlgebraB.g_e_e l m i j h
  · rw [hE, hE]
    exact BMWAlgebraB.e_e_g l m i j h
  · rw [hE]
    exact BMWAlgebraB.e_g_e l m i j h
  · rw [hE]
    exact BMWAlgebraB.g_mul_e l m i
  · rw [hE]
    exact BMWAlgebraB.e_mul_g l m i
  · rw [hE, ← hδ]
    exact BMWAlgebraB.e_mul_e l m i
  · rw [hE]
    exact BMWAlgebraB.g_mul_g l m i

/-- The untwisting relations of (c): `G_i E_i = E_i G_i = l⁻¹ E_i`. -/
theorem G_mul_E (i : Fin (n - 1)) :
    (G l m i : ComplexBMWAlgebra l m n) * E l m i = ((l⁻¹ : ℂˣ) : ℂ) • E l m i ∧
      E l m i * (G l m i : ComplexBMWAlgebra l m n) = ((l⁻¹ : ℂˣ) : ℂ) • E l m i :=
  ⟨(relations_G l m).g_mul_e i, (relations_G l m).e_mul_g i⟩

/-- The loop relation of (c): `E_i² = (m⁻¹ (l + l⁻¹) - 1) E_i`. -/
theorem E_mul_E (i : Fin (n - 1)) :
    E l m i * E l m i = (((m⁻¹ : ℂˣ) : ℂ) * ((l : ℂ) + ((l⁻¹ : ℂˣ) : ℂ)) - 1) • E l m i :=
  (relations_G l m).e_mul_e i

/-- The last relation of (b): `E_i G_j E_i = l E_i` for neighbours `i`, `j`. -/
theorem E_G_E (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    E l m i * (G l m j : ComplexBMWAlgebra l m n) * E l m i = (l : ℂ) • E l m i :=
  (relations_G l m).e_g_e i j h

/-- The algebra is universal for the relations: units `γ i` of a complex algebra that satisfy
them are the images of the generators under exactly one map of algebras. -/
theorem existsUnique_algHom {A : Type*} [Ring A] [Algebra ℂ A] (γ : Fin (n - 1) → Aˣ)
    (hγ : Relations l m γ) :
    ∃! f : ComplexBMWAlgebra l m n →ₐ[ℂ] A, ∀ i, f (G l m i) = γ i := by
  refine BMWAlgebraB.existsUnique_algHom_of_crossings l m γ hγ.braid hγ.g_mul_e hγ.e_g_e
    (fun i j h => ?_) hγ.comm
  have hinv : (((γ j)⁻¹ : Aˣ) : A) = (m : ℂ) • (1 + cupCap m (γ j)) - (γ j : A) := by
    rw [cupCap, add_sub_cancel, smul_smul, Units.mul_inv, one_smul, add_sub_cancel_left]
  have hm : (m : ℂ) * ((m⁻¹ : ℂˣ) : ℂ) = 1 := m.mul_inv
  change cupCap m (γ i) * (((γ j)⁻¹ : Aˣ) : A) * cupCap m (γ i) =
    ((l⁻¹ : ℂˣ) : ℂ) • cupCap m (γ i)
  rw [hinv, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
    hγ.e_mul_e, hγ.e_e_e i j h, hγ.e_g_e i j h, smul_add, smul_smul, ← add_smul, ← sub_smul]
  congr 1
  linear_combination ((l : ℂ) + ((l⁻¹ : ℂˣ) : ℂ)) * hm

/-- The algebra is the algebra `BMWAlgebraB` over the complex numbers with `a = l` and `z = m`:
an isomorphism of algebras matches the generators `G_i`, `E_i` with `g i`, `e i`. -/
theorem exists_algEquiv_BMWAlgebraB :
    ∃ φ : ComplexBMWAlgebra l m n ≃ₐ[ℂ] BMWAlgebraB ℂ l m n,
      (∀ i : Fin (n - 1), φ (G l m i) = (BMWAlgebraB.g l m i : BMWAlgebraB ℂ l m n)) ∧
        ∀ i, φ (E l m i) = BMWAlgebraB.e l m i :=
  ⟨AlgEquiv.refl, fun _ => rfl, fun i => (BMWAlgebraB.e_eq l m i).symm⟩

/-- The algebra is also the quotient `BirmanWenzlAlgebra` of the group algebra of the braid
group, by an isomorphism of algebras that matches the generators. -/
theorem exists_algEquiv_BirmanWenzlAlgebra :
    ∃ φ : ComplexBMWAlgebra l m n ≃ₐ[ℂ] BirmanWenzlAlgebra ℂ l m n,
      ∀ i : Fin (n - 1), φ (G l m i) = BirmanWenzlAlgebra.g i :=
  ⟨(BMWAlgebraB.legacyEquiv ℂ l m n).symm, fun i => BMWAlgebraB.legacyEquiv_symm_g l m i⟩

/-- By the relations (a), exactly one homomorphism from the braid group on `n` strands to the
units of the algebra sends the Artin generators `σ_i` to the generators `G_i`. -/
theorem existsUnique_monoidHom_braidGroup :
    ∃! ρ : Braid.BraidGroup n →* (ComplexBMWAlgebra l m n)ˣ,
      ∀ i, ρ (Braid.BraidGroup.σ i) = G l m i := by
  have h := relations_G l m (n := n)
  refine ⟨Braid.BraidGroup.lift (G l m)
    (fun i j hij => Units.ext (by simpa only [Units.val_mul] using h.comm i j hij))
    (fun i j hij => Units.ext (by simpa only [Units.val_mul] using h.braid i j hij.symm)),
    fun i => Braid.BraidGroup.lift_σ _ _ _ i, fun ρ hρ => Braid.BraidGroup.hom_ext fun i => ?_⟩
  rw [hρ i, Braid.BraidGroup.lift_σ]

/-! ### Values -/

/-- The dimension of the algebra on `n` strands is `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem finrank_eq (n : ℕ) :
    Module.finrank ℂ (ComplexBMWAlgebra l m n) = Nat.doubleFactorial (2 * n - 1) :=
  BMWAlgebraB.finrank_eq l m n

/-- The algebra on two strands has dimension `3`, the algebra on three strands dimension `15`. -/
theorem finrank_two_three :
    Module.finrank ℂ (ComplexBMWAlgebra l m 2) = 3 ∧
      Module.finrank ℂ (ComplexBMWAlgebra l m 3) = 15 :=
  ⟨BMWAlgebraB.finrank_eq l m 2, BMWAlgebraB.finrank_eq l m 3⟩

/-- On at most one strand there is no generator and the algebra is the field of complex
numbers. -/
theorem algebraMap_bijective_of_le_one (hn : n ≤ 1) :
    Function.Bijective (algebraMap ℂ (ComplexBMWAlgebra l m n)) := by
  have h1 : Module.finrank ℂ (ComplexBMWAlgebra l m n) = 1 :=
    (BMWAlgebraB.finrank_eq l m n).trans (by interval_cases n <;> rfl)
  have : Nontrivial (ComplexBMWAlgebra l m n) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  refine ⟨(algebraMap ℂ _).injective, fun x => ?_⟩
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' (1 : ComplexBMWAlgebra l m n) one_ne_zero).1 h1 x
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, hc]⟩

/-- On two strands the elements `1`, `G_1` and `E_1` are linearly independent; by the dimension
they are a basis. -/
theorem linearIndependent_two :
    LinearIndependent ℂ
      ![(1 : ComplexBMWAlgebra l m 2), (G l m (n := 2) 0 : ComplexBMWAlgebra l m 2), E l m 0] := by
  have hE : E l m (0 : Fin (2 - 1)) = BMWAlgebraB.e l m 0 := (BMWAlgebraB.e_eq l m 0).symm
  rw [hE]
  exact BMWAlgebraB.linearIndependent_one_g_e l m

/-- Every generator is a root of the polynomial `(X - l⁻¹) (X² - m X + 1)`. -/
theorem cubic (i : Fin (n - 1)) :
    ((G l m i : ComplexBMWAlgebra l m n) - ((l⁻¹ : ℂˣ) : ℂ) • 1) *
      ((G l m i : ComplexBMWAlgebra l m n) * G l m i - (m : ℂ) • (G l m i : ComplexBMWAlgebra l m n)
        + 1) = 0 := by
  have h := relations_G l m (n := n)
  have h2 : (G l m i : ComplexBMWAlgebra l m n) * G l m i -
      (m : ℂ) • (G l m i : ComplexBMWAlgebra l m n) + 1 =
      ((m : ℂ) * ((l⁻¹ : ℂˣ) : ℂ)) • cupCap m (G l m i) := by
    rw [h.g_mul_g i, smul_add, smul_smul]
    abel
  rw [h2, mul_smul_comm, sub_mul, h.g_mul_e i, smul_mul_assoc, one_mul, sub_self, smul_zero]

/-- On two strands the algebra has the character `G_1 ↦ l⁻¹`, `E_1 ↦ m⁻¹ (l + l⁻¹) - 1`. -/
theorem exists_character_two :
    ∃ χ : ComplexBMWAlgebra l m 2 →ₐ[ℂ] ℂ, χ (G l m (n := 2) 0) = ((l⁻¹ : ℂˣ) : ℂ) ∧
      χ (E l m 0) = ((m⁻¹ : ℂˣ) : ℂ) * ((l : ℂ) + ((l⁻¹ : ℂˣ) : ℂ)) - 1 := by
  have hl : (l : ℂ) * ((l⁻¹ : ℂˣ) : ℂ) = 1 := l.mul_inv
  have hm : (m : ℂ) * ((m⁻¹ : ℂˣ) : ℂ) = 1 := m.mul_inv
  have hadj : ∀ i j : Fin (2 - 1), ¬ (j.val = i.val + 1 ∨ i.val = j.val + 1) := fun i j => by
    have := i.isLt
    have := j.isLt
    omega
  have hc : cupCap m (l⁻¹ : ℂˣ) = ((m⁻¹ : ℂˣ) : ℂ) * ((l : ℂ) + ((l⁻¹ : ℂˣ) : ℂ)) - 1 := by
    rw [cupCap, inv_inv, smul_eq_mul, add_comm]
  obtain ⟨χ, hχ, -⟩ := existsUnique_algHom l m (n := 2) (fun _ => (l⁻¹ : ℂˣ))
    ⟨fun i j h => by have := i.isLt; have := j.isLt; omega,
      fun i j h => by have := i.isLt; have := j.isLt; omega,
      fun i j h => absurd h (hadj i j), fun i j h => absurd h (hadj i j),
      fun i j h => absurd h (hadj i j), fun i j h => absurd h (hadj i j),
      fun i j h => absurd h (hadj i j), fun i j h => absurd h (hadj i j),
      fun i j h => absurd h (hadj i j), fun _ => rfl, fun _ => mul_comm _ _, fun _ => by
        rw [smul_eq_mul, hc], fun _ => by
        rw [hc, smul_eq_mul, smul_eq_mul]
        linear_combination (-(((l⁻¹ : ℂˣ) : ℂ) * (l : ℂ) +
          ((l⁻¹ : ℂˣ) : ℂ) * ((l⁻¹ : ℂˣ) : ℂ))) * hm - hl⟩
  refine ⟨χ, hχ 0, ?_⟩
  have hli : (((l⁻¹ : ℂˣ) : ℂ))⁻¹ = (l : ℂ) := by rw [← Units.val_inv_eq_inv_val, inv_inv]
  rw [E, map_sub, map_smul, map_add, map_one, map_units_inv, hχ 0, hli, smul_eq_mul, add_comm]

/-- On two strands the algebra has, for each root `r` of `X² - m X + 1`, the character
`G_1 ↦ r`, `E_1 ↦ 0`. -/
theorem exists_character_two_of_root (r : ℂˣ) (hr : (r : ℂ) * r - m * r + 1 = 0) :
    ∃ χ : ComplexBMWAlgebra l m 2 →ₐ[ℂ] ℂ, χ (G l m (n := 2) 0) = r ∧ χ (E l m 0) = 0 := by
  have hm : (m : ℂ) * ((m⁻¹ : ℂˣ) : ℂ) = 1 := m.mul_inv
  have hrr : (r : ℂ) * ((r⁻¹ : ℂˣ) : ℂ) = 1 := r.mul_inv
  have hadj : ∀ i j : Fin (2 - 1), ¬ (j.val = i.val + 1 ∨ i.val = j.val + 1) := fun i j => by
    have := i.isLt
    have := j.isLt
    omega
  have hc : cupCap m r = (0 : ℂ) := by
    rw [cupCap, smul_eq_mul]
    linear_combination (((m⁻¹ : ℂˣ) : ℂ) * ((r⁻¹ : ℂˣ) : ℂ)) * hr -
      (((m⁻¹ : ℂˣ) : ℂ) * ((r : ℂ) - (m : ℂ))) * hrr + hm
  obtain ⟨χ, hχ, -⟩ := existsUnique_algHom l m (n := 2) (fun _ => r)
    ⟨fun i j h => by have := i.isLt; have := j.isLt; omega,
      fun i j h => by have := i.isLt; have := j.isLt; omega,
      fun i j h => absurd h (hadj i j), fun i j h => absurd h (hadj i j),
      fun i j h => absurd h (hadj i j), fun i j h => absurd h (hadj i j),
      fun i j h => absurd h (hadj i j), fun i j h => absurd h (hadj i j),
      fun i j h => absurd h (hadj i j), fun _ => by rw [hc, mul_zero, smul_zero],
      fun _ => by rw [hc, zero_mul, smul_zero], fun _ => by rw [hc, mul_zero, smul_zero],
      fun _ => by
        rw [hc, smul_zero, add_zero, smul_eq_mul]
        linear_combination hr⟩
  refine ⟨χ, hχ 0, ?_⟩
  have hri : ((r : ℂ))⁻¹ = ((r⁻¹ : ℂˣ) : ℂ) := (Units.val_inv_eq_inv_val r).symm
  rw [E, map_sub, map_smul, map_add, map_one, map_units_inv, hχ 0, hri]
  exact hc

/-! ### What fails -/

/-- On two strands the element `E_1` is not zero. -/
theorem E_ne_zero_two : E l m (0 : Fin (2 - 1)) ≠ 0 := by
  have hE : E l m (0 : Fin (2 - 1)) = BMWAlgebraB.e l m 0 := (BMWAlgebraB.e_eq l m 0).symm
  rw [hE]
  exact BMWAlgebraB.e_ne_zero_two l m

/-- On two strands the element `E_1` is not invertible. -/
theorem not_isUnit_E_two : ¬ IsUnit (E l m (0 : Fin (2 - 1))) := by
  have hE : E l m (0 : Fin (2 - 1)) = BMWAlgebraB.e l m 0 := (BMWAlgebraB.e_eq l m 0).symm
  rw [hE]
  exact BMWAlgebraB.not_isUnit_e_two l m

/-- The quadratic relation `G² = m G - 1` of the Hecke algebra fails on two strands. -/
theorem G_mul_G_ne_two :
    (G l m (n := 2) 0 : ComplexBMWAlgebra l m 2) * G l m (n := 2) 0 ≠
      (m : ℂ) • (G l m (n := 2) 0 : ComplexBMWAlgebra l m 2) - 1 := by
  intro h
  have h2 := (relations_G l m (n := 2)).g_mul_g 0
  have h3 : ((m : ℂ) * ((l⁻¹ : ℂˣ) : ℂ)) • cupCap m (G l m (n := 2) 0) = 0 := by
    calc ((m : ℂ) * ((l⁻¹ : ℂˣ) : ℂ)) • cupCap m (G l m (n := 2) 0)
        = ((m : ℂ) • ((G l m (n := 2) 0 : ComplexBMWAlgebra l m 2) +
            ((l⁻¹ : ℂˣ) : ℂ) • cupCap m (G l m (n := 2) 0)) - 1) -
          ((m : ℂ) • (G l m (n := 2) 0 : ComplexBMWAlgebra l m 2) - 1) := by
          rw [smul_add, smul_smul]
          abel
      _ = 0 := by rw [← h2, ← h, sub_self]
  exact E_ne_zero_two l m
    ((smul_eq_zero.1 h3).resolve_left (mul_ne_zero m.ne_zero (Units.ne_zero _)))

/-- On two strands `G_1 E_1` is the multiple of `E_1` by `l⁻¹` and by no other number: the
untwisting relation fails with `l`, unless `l² = 1`, and with `m⁻¹`, unless `l = m`. -/
theorem G_mul_E_eq_smul_iff_two (c : ℂ) :
    (G l m (n := 2) 0 : ComplexBMWAlgebra l m 2) * E l m 0 = c • E l m 0 ↔
      c = ((l⁻¹ : ℂˣ) : ℂ) := by
  have h := (relations_G l m (n := 2)).g_mul_e 0
  change (G l m (n := 2) 0 : ComplexBMWAlgebra l m 2) * E l m 0 = _ • E l m 0 at h
  rw [h]
  refine ⟨fun hc => ?_, fun hc => by rw [hc]⟩
  have h0 : (((l⁻¹ : ℂˣ) : ℂ) - c) • E l m (0 : Fin (2 - 1)) = 0 := by
    rw [sub_smul, hc, sub_self]
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right (E_ne_zero_two l m))).symm

/-- On three strands the two generators do not commute. -/
theorem G_zero_mul_G_one_ne :
    (G l m (n := 3) 0 : ComplexBMWAlgebra l m 3) * G l m (n := 3) 1 ≠
      G l m (n := 3) 1 * G l m (n := 3) 0 :=
  BMWAlgebraB.g_zero_mul_g_one_ne l m

end ComplexBMWAlgebraSanity
