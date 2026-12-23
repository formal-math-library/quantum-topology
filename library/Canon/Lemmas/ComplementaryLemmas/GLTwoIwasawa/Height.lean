/-
The height of the decomposition of `GL₂` into unipotent, diagonal and compact factors.
-/
import Canon.Lemmas.ComplementaryLemmas.GLTwoIwasawa.Content
import Canon.NumberTheory.Automorphic.EisensteinSeries.GLTwo

/-!
# The height

Let `K` be a compact subgroup of `GL₂(A)` with `GL₂(A) = N D K`.  A continuous homomorphism from the
upper triangular matrices to the reals is trivial on those that lie in `K`, so that
`n(x) d(a₁, a₂) k ↦ ℓ(a₁) - ℓ(a₂)` is well defined for a continuous homomorphism `ℓ` from the units.
It is continuous, because the product of a closed set and a compact one is closed.

## Main results

* `ComplementaryLemmas.GLTwoIwasawa.existsUnique_height`: existence and uniqueness for any `ℓ`.
* `ComplementaryLemmas.GLTwoIwasawa.existsUnique_height_log`: the case of the logarithm of the content.
-/

open Matrix Matrix.GeneralLinearGroup MeasureTheory
open scoped Pointwise

noncomputable section

namespace ComplementaryLemmas.GLTwoIwasawa

variable {A : Type*} [CommRing A]

/-- The upper left entry of a product with an upper triangular matrix. -/
theorem mul_apply_zero_zero {g b : GL (Fin 2) A} (hb : b 1 0 = 0) :
    (g * b) 0 0 = g 0 0 * b 0 0 := by
  rw [GeneralLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, hb, mul_zero, add_zero]

/-- The lower right entry of a product with an upper triangular matrix. -/
theorem mul_apply_one_one {g b : GL (Fin 2) A} (hg : g 1 0 = 0) :
    (g * b) 1 1 = g 1 1 * b 1 1 := by
  rw [GeneralLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, hg, zero_mul, zero_add]

/-- The upper left entry of an upper triangular matrix, as a unit. -/
def upperLeft : borelGLTwo A →* Aˣ where
  toFun b := ⟨(b : GL (Fin 2) A) 0 0, (b : GL (Fin 2) A)⁻¹ 0 0,
    (mul_apply_zero_zero (b⁻¹).2).symm.trans
      (congrArg (fun g : GL (Fin 2) A => g 0 0) (mul_inv_cancel (b : GL (Fin 2) A))),
    (mul_apply_zero_zero b.2).symm.trans
      (congrArg (fun g : GL (Fin 2) A => g 0 0) (inv_mul_cancel (b : GL (Fin 2) A)))⟩
  map_one' := rfl
  map_mul' _ c := Units.ext (mul_apply_zero_zero c.2)

/-- The lower right entry of an upper triangular matrix, as a unit. -/
def lowerRight : borelGLTwo A →* Aˣ where
  toFun b := ⟨(b : GL (Fin 2) A) 1 1, (b : GL (Fin 2) A)⁻¹ 1 1,
    (mul_apply_one_one b.2).symm.trans
      (congrArg (fun g : GL (Fin 2) A => g 1 1) (mul_inv_cancel (b : GL (Fin 2) A))),
    (mul_apply_one_one (b⁻¹).2).symm.trans
      (congrArg (fun g : GL (Fin 2) A => g 1 1) (inv_mul_cancel (b : GL (Fin 2) A)))⟩
  map_one' := rfl
  map_mul' b _ := Units.ext (mul_apply_one_one b.2)

/-- An upper triangular matrix is the product of a unipotent and a diagonal one. -/
theorem exists_eq_upperRightHom_mul (b : borelGLTwo A) : ∃ x : A, (b : GL (Fin 2) A) =
    upperRightHom x * diagonalOfUnits A (upperLeft b) (lowerRight b) := by
  refine ⟨(b : GL (Fin 2) A) 0 1 * (lowerRight b)⁻¹, Units.ext (Matrix.ext fun i j => ?_)⟩
  have hb : (b : GL (Fin 2) A) 1 0 = 0 := b.2
  fin_cases i <;> fin_cases j <;> simp [upperRightHom, diagonalOfUnits, hb] <;> rfl

/-- The product of a unipotent and a diagonal matrix is upper triangular. -/
theorem upperRightHom_mul_mem (x : A) (a₁ a₂ : Aˣ) :
    upperRightHom x * diagonalOfUnits A a₁ a₂ ∈ borelGLTwo A := by
  change (upperRightHom x * diagonalOfUnits A a₁ a₂ : GL (Fin 2) A) 1 0 = 0
  simp [upperRightHom, diagonalOfUnits]

/-- The upper left entry of `n(x) d(a₁, a₂)` is `a₁`. -/
theorem upperLeft_mk (x : A) (a₁ a₂ : Aˣ) :
    upperLeft ⟨_, upperRightHom_mul_mem x a₁ a₂⟩ = a₁ := Units.ext <| by
  change (upperRightHom x * diagonalOfUnits A a₁ a₂ : GL (Fin 2) A) 0 0 = _
  simp [upperRightHom, diagonalOfUnits]

/-- The lower right entry of `n(x) d(a₁, a₂)` is `a₂`. -/
theorem lowerRight_mk (x : A) (a₁ a₂ : Aˣ) :
    lowerRight ⟨_, upperRightHom_mul_mem x a₁ a₂⟩ = a₂ := Units.ext <| by
  change (upperRightHom x * diagonalOfUnits A a₁ a₂ : GL (Fin 2) A) 1 1 = _
  simp [upperRightHom, diagonalOfUnits]

section Topology

variable [TopologicalSpace A]

/-- The entries of an invertible matrix are continuous. -/
theorem continuous_apply_apply (i j : Fin 2) : Continuous fun g : GL (Fin 2) A => g i j :=
  (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) A)).matrix_elem i j

/-- The entries of the inverse of an invertible matrix are continuous. -/
theorem continuous_inv_apply_apply (i j : Fin 2) : Continuous fun g : GL (Fin 2) A => g⁻¹ i j :=
  (Units.continuous_coe_inv (M := Matrix (Fin 2) (Fin 2) A)).matrix_elem i j

/-- The upper left entry is a continuous unit. -/
theorem continuous_upperLeft : Continuous (upperLeft : borelGLTwo A →* Aˣ) :=
  Units.continuous_iff.2 ⟨(continuous_apply_apply 0 0).comp continuous_subtype_val,
    (continuous_inv_apply_apply 0 0).comp continuous_subtype_val⟩

/-- The lower right entry is a continuous unit. -/
theorem continuous_lowerRight : Continuous (lowerRight : borelGLTwo A →* Aˣ) :=
  Units.continuous_iff.2 ⟨(continuous_apply_apply 1 1).comp continuous_subtype_val,
    (continuous_inv_apply_apply 1 1).comp continuous_subtype_val⟩

/-- The upper triangular matrices are closed. -/
theorem isClosed_borelGLTwo [T1Space A] : IsClosed (borelGLTwo A : Set (GL (Fin 2) A)) :=
  isClosed_singleton.preimage (continuous_apply_apply 1 0)

variable [T2Space A] {K : Subgroup (GL (Fin 2) A)}

/-- A continuous homomorphism to the reals is trivial on the upper triangular matrices that lie in
a compact subgroup. -/
theorem eq_one_of_mem_compact (hK : IsCompact (K : Set (GL (Fin 2) A)))
    {χ : borelGLTwo A →* Multiplicative ℝ} (hχ : Continuous χ) {b : borelGLTwo A}
    (hb : (b : GL (Fin 2) A) ∈ K) : χ b = 1 := by
  have hc : IsCompact ((Subtype.val : borelGLTwo A → GL (Fin 2) A) ⁻¹' K) :=
    isClosed_borelGLTwo.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  obtain ⟨C, hC⟩ := (hc.image (continuous_toAdd.comp hχ)).isBounded.exists_norm_le
  by_contra h
  have h0 : 0 < |(χ b).toAdd| := abs_pos.2 fun h' => h h'
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |(χ b).toAdd|)
  have := hC _ ⟨b ^ n, K.pow_mem hb n, rfl⟩
  rw [Function.comp_apply, map_pow, toAdd_pow, nsmul_eq_mul, norm_mul, Real.norm_natCast,
    Real.norm_eq_abs, ← le_div_iff₀ h0] at this
  exact absurd hn this.not_gt

/-- **The height** of the decomposition `G = N D K` exists and is unique: for a compact subgroup `K`
and a continuous homomorphism `ℓ` from the units to the reals there is one continuous function on
`GL₂` with `n(x) d(a₁, a₂) g ↦ ℓ(a₁) - ℓ(a₂) + h(g)` that vanishes on `K`. -/
theorem existsUnique_height [IsTopologicalRing A] (hK : IsCompact (K : Set (GL (Fin 2) A)))
    (hG : ∀ g, ∃ (x : A) (a₁ a₂ : Aˣ), ∃ k ∈ K,
      g = upperRightHom x * diagonalOfUnits A a₁ a₂ * k)
    {ℓ : Aˣ →* Multiplicative ℝ} (hℓ : Continuous ℓ) :
    ∃! h : GL (Fin 2) A → ℝ, Continuous h ∧ (∀ x a₁ a₂ g,
      h (upperRightHom x * diagonalOfUnits A a₁ a₂ * g) =
        (ℓ a₁).toAdd - (ℓ a₂).toAdd + h g) ∧ ∀ k ∈ K, h k = 0 := by
  let χ : borelGLTwo A →* Multiplicative ℝ := ℓ.comp upperLeft / ℓ.comp lowerRight
  have hχ : Continuous χ :=
    (hℓ.comp continuous_upperLeft).div' (hℓ.comp continuous_lowerRight)
  have hG' (g : GL (Fin 2) A) : ∃ b : borelGLTwo A, (b : GL (Fin 2) A)⁻¹ * g ∈ K := by
    obtain ⟨x, a₁, a₂, k, hk, rfl⟩ := hG g
    exact ⟨⟨_, upperRightHom_mul_mem x a₁ a₂⟩, by rwa [inv_mul_cancel_left]⟩
  choose β hβ using hG'
  have key (b : borelGLTwo A) {g : GL (Fin 2) A} (hg : (b : GL (Fin 2) A)⁻¹ * g ∈ K) :
      χ (β g) = χ b := by
    have h : ((b⁻¹ * β g : borelGLTwo A) : GL (Fin 2) A) ∈ K := by
      have := K.mul_mem hg (K.inv_mem (hβ g))
      simpa [mul_assoc] using this
    have := eq_one_of_mem_compact hK hχ h
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
  refine ⟨fun g => (χ (β g)).toAdd, ⟨continuous_iff_isClosed.2 fun s hs => ?_, fun x a₁ a₂ g => ?_,
    fun k hk => ?_⟩, fun h ⟨_, h1, h2⟩ => funext fun g => ?_⟩
  · have e : (fun g => (χ (β g)).toAdd) ⁻¹' s =
        (Subtype.val '' {b : borelGLTwo A | (χ b).toAdd ∈ s}) * (K : Set (GL (Fin 2) A)) := by
      ext g
      refine ⟨fun hg => ⟨_, ⟨β g, hg, rfl⟩, _, hβ g, mul_inv_cancel_left _ _⟩, ?_⟩
      rintro ⟨_, ⟨b, hb, rfl⟩, k, hk, rfl⟩
      change (χ _).toAdd ∈ s
      rwa [key b (by rwa [inv_mul_cancel_left])]
    rw [e]
    exact (isClosed_borelGLTwo.isClosedMap_subtype_val _
      (hs.preimage (continuous_toAdd.comp hχ))).mul_right_of_isCompact hK
  · let b : borelGLTwo A := ⟨_, upperRightHom_mul_mem x a₁ a₂⟩
    change (χ _).toAdd = _ + (χ _).toAdd
    rw [key (b * β g), map_mul, toAdd_mul, ← toAdd_div]
    · congr 2
      exact congrArg₂ (fun a a' => ℓ a / ℓ a') (upperLeft_mk x a₁ a₂) (lowerRight_mk x a₁ a₂)
    · rw [Subgroup.coe_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact hβ g
  · change (χ _).toAdd = 0
    rw [key 1 (by simpa using hk), map_one, toAdd_one]
  · obtain ⟨x, hx⟩ := exists_eq_upperRightHom_mul (β g)
    have := h1 x (upperLeft (β g)) (lowerRight (β g)) ((β g : GL (Fin 2) A)⁻¹ * g)
    rw [← hx, mul_inv_cancel_left, h2 _ (hβ g), add_zero] at this
    exact this

/-- The height for `ℓ(a) = log |a|`, where `|a|` is the factor by which `a` scales the Haar measure
of `A`. -/
theorem existsUnique_height_log [IsTopologicalRing A] [LocallyCompactSpace A]
    (hK : IsCompact (K : Set (GL (Fin 2) A)))
    (hG : ∀ g, ∃ (x : A) (a₁ a₂ : Aˣ), ∃ k ∈ K,
      g = upperRightHom x * diagonalOfUnits A a₁ a₂ * k) :
    ∃! h : GL (Fin 2) A → ℝ, Continuous h ∧ (∀ x a₁ a₂ g,
      h (upperRightHom x * diagonalOfUnits A a₁ a₂ * g) =
        Real.log (distribHaarChar A a₁) - Real.log (distribHaarChar A a₂) + h g) ∧
      ∀ k ∈ K, h k = 0 :=
  have h0 (a : Aˣ) : (distribHaarChar A a : ℝ) ≠ 0 := (NNReal.coe_pos.2 distribHaarChar_pos).ne'
  existsUnique_height hK hG
    (ℓ := { toFun a := .ofAdd (Real.log (distribHaarChar A a))
            map_one' := by simp
            map_mul' a b := by
              rw [map_mul, NNReal.coe_mul, Real.log_mul (h0 a) (h0 b), ofAdd_add] })
    (continuous_ofAdd.comp (continuous_distribHaarChar.log h0))

end Topology

end ComplementaryLemmas.GLTwoIwasawa
