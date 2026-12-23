import Canon.AlgebraicTopology.Bordism.TwistedStructure

universe u

open ContinuousMap Matrix Kronecker unitInterval TwistedProduct

noncomputable section

namespace TwistedStructureSanity

section Pullback

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The projection `Y ×ʰ_X Z → Y`. -/
def pbFst (p : C(Y, X)) (q : C(Z, X)) : C(HomotopyPullback p q, Y) :=
  ⟨fun x => x.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- The projection `Y ×ʰ_X Z → Z`. -/
def pbSnd (p : C(Y, X)) (q : C(Z, X)) : C(HomotopyPullback p q, Z) :=
  ⟨fun x => x.1.2.2, continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- The square of a homotopy pullback commutes up to the path-coordinate homotopy. -/
theorem pb_comm (p : C(Y, X)) (q : C(Z, X)) :
    (p.comp (pbFst p q)).Homotopic (q.comp (pbSnd p q)) :=
  ⟨{ toFun := fun tx => tx.2.1.1 tx.1
     continuous_toFun := continuous_eval.comp
       ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)
     map_zero_left := fun x => x.2.1
     map_one_left := fun x => x.2.2 }⟩

end Pullback

/-- The generator `a` of `H¹(ℝP^∞; ℤ/2)` in `[ℝP^∞, P]`, truncated to `H¹ = H² = ℤ/2`. -/
abbrev gen : Classes (AddMonoidHom.mul : ZMod 2 →+ ZMod 2 →+ ZMod 2) := ⟨1, 0⟩

/-- Test (Whitney sum on `ℝP^∞`): `(a, 0)(a, 0) = (0, a²)`, i.e. `w(L ⊕ L) = (0, a²)` for the
tautological line `L`; the untwisted law would give `(0, 0)`.
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
theorem gen_mul_gen : gen * gen = ⟨0, 1⟩ := Classes.ext (by decide) (by decide)

/-- `(a, 0)` has order exactly `4` (`w(2L) ≠ 1`, `w(4L) = 1`), so `[ℝP^∞, P] ≠ ℤ/2 × ℤ/2`.
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
theorem gen_order_four : gen * gen ≠ 1 ∧ gen * gen * gen * gen = 1 :=
  ⟨fun h => absurd (congrArg Classes.snd h) (by decide), Classes.ext (by decide) (by decide)⟩

/-- The coordinate line `ℝ eᵢ ⊂ ℝ²`, a point of `Gr_1(ℝ²)`. -/
def line (i : Fin 2) : grassmannian (Fin 2) 1 :=
  ⟨single i i 1, by ext a b; simp [single_apply, and_comm],
    by show _ * _ = _; rw [single_mul_single_same, mul_one], by simp [trace_single_eq_same]⟩

/-- Degenerate case (`L` trivial, `L ⊗ W = W`): `(e₀ ⊗ Q)_{(0,a),(0,b)} = Q_{ab}`; the swapped
convention `Q ⊗ e₀` gives `Q₀₀ (e₀)_{ab}` instead.
Catalogue: qt-con-the-equivalence-bo-1-bso-3-bo-3-and-stiefel-whitney-notation. -/
theorem grassmannianKronecker_line_zero (Q : grassmannian (Fin 2) 1) (a b : Fin 2) :
    (grassmannianKronecker (Fin 2) 1 1 (line 0, Q)).1 (0, a) (0, b) = Q.1 a b := by
  change (single 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * Q.1 a b = Q.1 a b
  simp

/-- Non-instance: the map does not ignore the line: `e₁ ⊗ e₁ ≠ e₀ ⊗ e₁`.
Catalogue: qt-con-the-equivalence-bo-1-bso-3-bo-3-and-stiefel-whitney-notation. -/
theorem grassmannianKronecker_ne :
    grassmannianKronecker (Fin 2) 1 1 (line 1, line 1) ≠
      grassmannianKronecker (Fin 2) 1 1 (line 0, line 1) := by
  intro h
  have : (single 1 1 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * single 1 1 1 1 1 =
      (single 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * single 1 1 1 1 1 :=
    congrArg (fun x => x.1 (1, 1) (1, 1)) h
  simp at this

section Inhabitants

/-- Test (content of the pairing of `gen`): `μ = ·` on `H¹(ℝP^∞; ℤ/2) = ℤ/2` is not zero,
`a · a = a² = 1 ∈ H²`; the model `gen` is not the untwisted group `ℤ/2 × ℤ/2` (`gen_order_four`).
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
theorem mul_one_one : (AddMonoidHom.mul : ZMod 2 →+ ZMod 2 →+ ZMod 2) 1 1 = 1 := by simp

/-- The cup product `H¹ × H¹ → H²` of `ℝP^∞ × ℝP^∞` with `ℤ/2` coefficients in the bases `a, b`
of `H¹ = (ℤ/2)²` and `a², ab, b²` of `H² = (ℤ/2)³`:
`(x₁ a + x₂ b)(y₁ a + y₂ b) = x₁ y₁ a² + (x₁ y₂ + x₂ y₁) ab + x₂ y₂ b²`.
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
def cupTwo : (ZMod 2 × ZMod 2) →+ (ZMod 2 × ZMod 2) →+ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun x :=
    { toFun := fun y => (x.1 * y.1, x.1 * y.2 + x.2 * y.1, x.2 * y.2)
      map_zero' := by revert x; decide
      map_add' := by intro a b; revert x a b; decide }
  map_zero' := AddMonoidHom.ext fun y => by revert y; decide
  map_add' := by intro a b; apply AddMonoidHom.ext; intro y; revert a b y; decide

/-- `cupTwo` is the cup product on the basis: `a · b = ab` (the middle basis vector).
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
theorem cupTwo_a_b : cupTwo (1, 0) (0, 1) = (0, 1, 0) := by decide

/-- The class `(a, 0) ∈ [ℝP^∞ × ℝP^∞, P]`: `w(L₁)` for the tautological line of the first factor,
a model of `Classes` on the rank-two carrier `H¹ = (ℤ/2)²`.
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
def genA : Classes cupTwo := ⟨(1, 0), 0⟩

/-- The class `(b, 0) ∈ [ℝP^∞ × ℝP^∞, P]`: `w(L₂)` for the tautological line of the second
factor.
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
def genB : Classes cupTwo := ⟨(0, 1), 0⟩

/-- Test (Whitney sum on `ℝP^∞ × ℝP^∞`): `(a, 0)(b, 0) = (a + b, ab)`, i.e.
`w(L₁ ⊕ L₂) = (a + b, ab)`; the untwisted law would give `(a + b, 0)`.
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
theorem genA_mul_genB : genA * genB = ⟨(1, 1), (0, 1, 0)⟩ :=
  Classes.ext (by decide) (by decide)

/-- `(a, 0)(a, 0) = (0, a²)`, and `(a, 0)(b, 0)` has non-zero second coordinate: the twist
is visible on the rank-two carrier, and `[ℝP^∞ × ℝP^∞, P]` is not `H¹ × H²` with the product law.
Catalogue: qt-def-the-twisted-product-space-p-k-z-2-1-k-z-2-2. -/
theorem genA_mul_genA : genA * genA = ⟨0, (1, 0, 0)⟩ ∧ (genA * genB).snd ≠ 0 :=
  ⟨Classes.ext (by decide) (by decide), by decide⟩

end Inhabitants

end TwistedStructureSanity
