/-
Frames twisted by matrices, and first-order matrices.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameChange
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Twists of frames and matrices `1 + X`

* `ClassicalLanglands.BunG.TwoChartTorsor.twistFrame`: a matrix times a family of sections, with
  its behaviour under products and maps of families.
* `ClassicalLanglands.BunG.oneAddInr`: the invertible matrix `1 + X` over a square-zero extension
  `k ⊕ W` for a matrix `X` with entries in `W`; these are all that reduce to `1`.
* `ClassicalLanglands.BunG.pointAlgHom`: the map to `k ⊕ W` of a rational point and a pointed
  derivation with values in `W`; these are all that reduce to the point.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}

namespace TwoChartTorsor

variable (T : TwoChartTorsor H C R) {T' : TwoChartTorsor H C R'} {a : ℕ}

variable (c) in
/-- A matrix times a family of sections. -/
def twistFrame (U : Matrix (Fin a) (Fin a) R) (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    Fin a → T.P₀.rows c × T.P₁.rows c :=
  fun i ↦ ∑ j, T.baseSMul c (U i j) (v j)

variable {T}

attribute [local instance] AffineTorsor.rowsModule in
/-- Twisting twice multiplies the matrices. -/
theorem twistFrame_twistFrame (U V : Matrix (Fin a) (Fin a) R)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    T.twistFrame c U (T.twistFrame c V v) = T.twistFrame c (U * V) v := by
  have h : ∀ (A : Matrix (Fin a) (Fin a) R) (x : Fin a → T.P₀.rows c × T.P₁.rows c),
      T.twistFrame c A x = fun i ↦ Fintype.linearCombination R x (A i) := fun _ _ ↦ rfl
  rw [h, h, h]
  exact funext fun i ↦ (Fintype.linearCombination_linearCombination V (U i)).trans rfl

attribute [local instance] AffineTorsor.rowsModule in
/-- The identity matrix changes nothing. -/
theorem twistFrame_one (v : Fin a → T.P₀.rows c × T.P₁.rows c) : T.twistFrame c 1 v = v := by
  funext i
  show Fintype.linearCombination R v ((1 : Matrix (Fin a) (Fin a) R) i) = v i
  rw [show (1 : Matrix (Fin a) (Fin a) R) i = Pi.single i 1 from
    funext fun j ↦ Matrix.one_eq_pi_single, Fintype.linearCombination_apply_single, one_smul]

/-- A map of families is semilinear on pairs of sections. -/
theorem Hom.mapPair_baseSMul {f : R →ₐ[k] R'} (h : Hom f T T') (r : R)
    (x : T.P₀.rows c × T.P₁.rows c) :
    h.mapPair (T.baseSMul c r x) = T'.baseSMul c (f r) (h.mapPair x) :=
  Prod.ext ((h.hom₀.mapRows_smul _ x.1).trans (by simp [baseSMul, mapPair]))
    ((h.hom₁.mapRows_smul _ x.2).trans (by simp [baseSMul, mapPair]))

/-- A map of families carries a twist to the twist by the image matrix. -/
theorem Hom.mapPair_twistFrame {f : R →ₐ[k] R'} (h : Hom f T T') (U : Matrix (Fin a) (Fin a) R)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    h.mapPair ∘ T.twistFrame c U v = T'.twistFrame c (U.map f) (h.mapPair ∘ v) :=
  funext fun i ↦ by simp [twistFrame, h.mapPair_baseSMul]

end TwoChartTorsor

section FirstOrder

variable {W W' : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
  [AddCommGroup W'] [Module k W'] [Module kᵐᵒᵖ W'] [IsCentralScalar k W'] {a : ℕ}

omit [IsCentralScalar k W] in
/-- The product of two matrices with entries in `W` over `k ⊕ W` vanishes. -/
theorem map_inr_mul_map_inr (X Y : Matrix (Fin a) (Fin a) W) :
    (X.map TrivSqZeroExt.inr : Matrix (Fin a) (Fin a) (TrivSqZeroExt k W)) *
      Y.map TrivSqZeroExt.inr = 0 := by
  ext i j <;> simp [Matrix.mul_apply]

variable (k) in
/-- The matrix `1 + X` over `k ⊕ W`. -/
def oneAddInr (X : Matrix (Fin a) (Fin a) W) : (Matrix (Fin a) (Fin a) (TrivSqZeroExt k W))ˣ where
  val := 1 + X.map TrivSqZeroExt.inr
  inv := 1 - X.map TrivSqZeroExt.inr
  val_inv := by
    rw [mul_sub, add_mul, add_mul, map_inr_mul_map_inr]
    simp
  inv_val := by
    rw [sub_mul, mul_add, mul_add, map_inr_mul_map_inr]
    simp

/-- `(1 + X) (1 + Y) = 1 + (X + Y)`. -/
theorem oneAddInr_mul (X Y : Matrix (Fin a) (Fin a) W) :
    oneAddInr k X * oneAddInr k Y = oneAddInr k (X + Y) := by
  refine Units.ext ?_
  rw [Units.val_mul, oneAddInr, oneAddInr, oneAddInr, Units.val_mk, Units.val_mk, Units.val_mk,
    add_mul, mul_add, mul_add, map_inr_mul_map_inr, Matrix.map_add _ (TrivSqZeroExt.inr_add k)]
  simp only [one_mul, mul_one, add_zero]
  abel

/-- `1 + 0 = 1`. -/
theorem oneAddInr_zero : oneAddInr k (0 : Matrix (Fin a) (Fin a) W) = 1 :=
  Units.ext (by ext i j <;> simp [oneAddInr, Matrix.one_apply, apply_ite])

/-- The image of `1 + X` along a map of the square-zero ideals. -/
theorem map_oneAddInr (l : W →ₗ[k] W') (X : Matrix (Fin a) (Fin a) W) :
    (oneAddInr k X : Matrix (Fin a) (Fin a) (TrivSqZeroExt k W)).map (TrivSqZeroExt.map l) =
      oneAddInr k (X.map l) := by
  ext i j <;> by_cases hij : i = j <;> simp [oneAddInr, hij]

/-- `1 + X` reduces to `1`. -/
theorem map_fst_oneAddInr (X : Matrix (Fin a) (Fin a) W) :
    (oneAddInr k X : Matrix (Fin a) (Fin a) (TrivSqZeroExt k W)).map
      (TrivSqZeroExt.fstHom k k W) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [oneAddInr, Matrix.one_apply, hij]

/-- A matrix that reduces to `1` is `1 + X`. -/
theorem eq_oneAddInr_of_map_fst {U : Matrix (Fin a) (Fin a) (TrivSqZeroExt k W)}
    (hU : U.map (TrivSqZeroExt.fstHom k k W) = 1) :
    U = oneAddInr k (U.map TrivSqZeroExt.snd) := by
  ext i j
  · have h := congr_fun (congr_fun hU i) j
    by_cases hij : i = j <;> simp_all [oneAddInr, Matrix.one_apply]
  · by_cases hij : i = j <;> simp [oneAddInr, hij]

/-- `X ↦ 1 + X` is injective. -/
theorem oneAddInr_injective :
    Function.Injective (oneAddInr k : Matrix (Fin a) (Fin a) W → _) := fun X Y h ↦ by
  ext i j
  have h' := congrArg (fun U : (Matrix (Fin a) (Fin a) (TrivSqZeroExt k W))ˣ ↦
    TrivSqZeroExt.snd ((U : Matrix (Fin a) (Fin a) (TrivSqZeroExt k W)) i j)) h
  by_cases hij : i = j <;> simpa [oneAddInr, hij] using h'

variable {B : Type u} [CommRing B] [Algebra k B]

/-- The map to `k ⊕ W` of a point and a pointed derivation. -/
def pointAlgHom (χ : B →ₐ[k] k) (δ : B →ₗ[k] W)
    (hδ : ∀ x y, δ (x * y) = χ x • δ y + χ y • δ x) : B →ₐ[k] TrivSqZeroExt k W :=
  AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k k W).toLinearMap ∘ₗ χ.toLinearMap +
      ((TrivSqZeroExt.inrHom k W).restrictScalars k) ∘ₗ δ)
    (by
      have h1 : δ 1 = 0 := by simpa using hδ 1 1
      simp [h1])
    fun x y ↦ TrivSqZeroExt.ext (by simp) (by simp [hδ])

/-- The components of the map of a point and a pointed derivation. -/
theorem pointAlgHom_apply (χ : B →ₐ[k] k) (δ : B →ₗ[k] W)
    (hδ : ∀ x y, δ (x * y) = χ x • δ y + χ y • δ x) (x : B) :
    (pointAlgHom χ δ hδ x).fst = χ x ∧ (pointAlgHom χ δ hδ x).snd = δ x := by
  simp [pointAlgHom]

/-- The second component of a map reducing to a point is a pointed derivation. -/
theorem snd_map_mul {χ : B →ₐ[k] k} {ψ : B →ₐ[k] TrivSqZeroExt k W}
    (hψ : ∀ x, (ψ x).fst = χ x) (x y : B) :
    (ψ (x * y)).snd = χ x • (ψ y).snd + χ y • (ψ x).snd := by
  simp [hψ]

end FirstOrder

end ClassicalLanglands.BunG
