/-
The quantum moment map of a quiver satisfies the reflection equation.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentKernel
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.GaugePairs

/-!
# The reflection equation of the moment map

The braided exchange rule of two arrows passes to products, sums and inverses of their matrices,
so to their moment matrices; a reflection matrix times one that exchanges with it is a reflection
matrix, and so is the commutator of a loop.  Hence the quantum moment map of every finite quiver
satisfies the reflection equation at every vertex and is invertible.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

section Group

variable {G : Type*} [Group G] {h a d : G}

/-- A loop matrix commutes with the braided commutator of the loop. -/
theorem commute_loopCommutator_left (haa : h * a * h * a = a * h * a * h)
    (hda : h * d * h * a = a * h * d * h⁻¹) :
    Commute a (h * (d * a⁻¹ * d⁻¹ * a) * h) := by
  set X := d * a⁻¹ * d⁻¹ * a
  have da' : d⁻¹ * h⁻¹ * a * h = h * a * h * d⁻¹ := by
    have e : d * (h * a * h) = h⁻¹ * a * h * d :=
      calc d * (h * a * h) = h⁻¹ * (h * d * h * a) * h := by group
        _ = h⁻¹ * a * h * d := by rw [hda]; group
    calc d⁻¹ * h⁻¹ * a * h = d⁻¹ * (h⁻¹ * a * h * d) * d⁻¹ := by group
      _ = h * a * h * d⁻¹ := by rw [← e]; group
  have e : h * a * h * a⁻¹ = a⁻¹ * h * a * h :=
    calc h * a * h * a⁻¹ = a⁻¹ * (a * h * a * h) * a⁻¹ := by group
      _ = a⁻¹ * h * a * h := by rw [← haa]; group
  show a * (h * X * h) = h * X * h * a
  calc a * (h * X * h) = (a * h * d * h⁻¹) * h * a⁻¹ * d⁻¹ * a * h := by simp only [X]; group
    _ = h * d * (h * a * h * a⁻¹) * d⁻¹ * a * h := by rw [← hda]; group
    _ = h * d * a⁻¹ * (h * a * h * d⁻¹) * a * h := by rw [e]; group
    _ = h * d * a⁻¹ * d⁻¹ * h⁻¹ * (a * h * a * h) := by rw [← da']; group
    _ = h * X * h * a := by rw [← haa]; simp only [X]; group

/-- The other loop matrix commutes with it too. -/
theorem commute_loopCommutator_right (hdd : h * d * h * d = d * h * d * h)
    (hda : h * d * h * a = a * h * d * h⁻¹) :
    Commute d (h * (d * a⁻¹ * d⁻¹ * a) * h) := by
  set X := d * a⁻¹ * d⁻¹ * a
  have e : a⁻¹ * h * d * h = h * d * h⁻¹ * a⁻¹ :=
    calc a⁻¹ * h * d * h = a⁻¹ * (h * d * h * a) * a⁻¹ := by group
      _ = h * d * h⁻¹ * a⁻¹ := by rw [hda]; group
  show d * (h * X * h) = h * X * h * d
  calc d * (h * X * h) = (d * h * d * h) * h⁻¹ * a⁻¹ * d⁻¹ * a * h := by simp only [X]; group
    _ = h * d * (h * d * h⁻¹ * a⁻¹) * d⁻¹ * a * h := by rw [← hdd]; group
    _ = h * d * a⁻¹ * d⁻¹ * (d * h * d * h) * d⁻¹ * a * h := by rw [← e]; group
    _ = h * d * a⁻¹ * d⁻¹ * (h * d * h * a) * h := by rw [← hdd]; group
    _ = h * X * h * d := by rw [hda]; simp only [X]; group

/-- The group identity behind the reflection equation of a commutator. -/
theorem commute_loopCommutator (haa : h * a * h * a = a * h * a * h)
    (hdd : h * d * h * d = d * h * d * h) (hda : h * d * h * a = a * h * d * h⁻¹) :
    Commute (d * a⁻¹ * d⁻¹ * a) (h * (d * a⁻¹ * d⁻¹ * a) * h) :=
  (((commute_loopCommutator_right hdd hda).mul_left
    (commute_loopCommutator_left haa hda).inv_left).mul_left
    (commute_loopCommutator_right hdd hda).inv_left).mul_left (commute_loopCommutator_left haa hda)

end Group

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

section Legs

variable {N : ℕ}

/-- The flip squares to the identity. -/
theorem flipMat_mul_self : flipMat B N N * flipMat B N N = 1 := by
  ext x y
  simp [Matrix.mul_apply, flipMat, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff, ite_and]

/-- The flip cancels against itself. -/
theorem flipMat_mul_cancel (Z : Matrix (Fin N × Fin N) (Fin N × Fin N) B) :
    flipMat B N N * (flipMat B N N * Z) = Z := by
  rw [← Matrix.mul_assoc, flipMat_mul_self, Matrix.one_mul]

/-- The flip exchanges the two legs of the R-matrix. -/
theorem rMat21_eq_flip_conj :
    (rMat21 q N : Matrix _ _ B) = flipMat B N N * rMat q N * flipMat B N N := by
  ext x y
  simp [Matrix.mul_apply, flipMat, Fintype.sum_prod_type, ite_and]
  rfl

/-- The braiding `R P` as a unit. -/
def braidUnit (q : kˣ) (B : Type*) [Ring B] [Algebra k B] (N : ℕ) :
    (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
  ⟨rMat q N * flipMat B N N, flipMat B N N * rMat q⁻¹ N,
    by rw [Matrix.mul_assoc, flipMat_mul_cancel, rMat_mul_inv],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rMat q⁻¹ N), rMat_inv_mul, Matrix.one_mul,
      flipMat_mul_self]⟩

theorem braidUnit_val : (braidUnit q B N).val = rMat q N * flipMat B N N := rfl

theorem braidUnit_inv_val : (braidUnit q B N)⁻¹.val = flipMat B N N * rMat q⁻¹ N := rfl

/-- A matrix on the second leg is the conjugate by the flip of that on the first. -/
theorem legTwo_eq_flip_conj (A : Matrix (Fin N) (Fin N) B) :
    legTwo N A = flipMat B N N * legOne A N * flipMat B N N := by
  rw [Matrix.mul_assoc, legOne_mul_flipMat, ← Matrix.mul_assoc, flipMat_mul_self, Matrix.one_mul]

/-- The reflection equation is the commutation of `A₁` with `Ř A₁ Ř`. -/
theorem isReflection_iff_braid (A : Matrix (Fin N) (Fin N) B) :
    IsReflection q A ↔
      (braidUnit q B N).val * legOne A N * (braidUnit q B N).val * legOne A N =
        legOne A N * (braidUnit q B N).val * legOne A N * (braidUnit q B N).val := by
  rw [IsReflection, rMat21_eq_flip_conj, legTwo_eq_flip_conj, braidUnit_val]
  simp only [Matrix.mul_assoc, flipMat_mul_cancel]
  constructor
  · intro h
    have h' := congrArg (fun Z => flipMat B N N * Z * flipMat B N N) h
    simpa only [Matrix.mul_assoc, flipMat_mul_cancel, flipMat_mul_self, Matrix.mul_one] using h'
  · intro h
    have h' := congrArg (fun Z => flipMat B N N * Z * flipMat B N N) h
    simpa only [Matrix.mul_assoc, flipMat_mul_cancel, flipMat_mul_self, Matrix.mul_one] using h'

/-- The relation between the two matrices of a loop in braid form. -/
theorem loop_braid {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D) :
    (braidUnit q B N).val * legOne D N * (braidUnit q B N).val * legOne A N =
      legOne A N * (braidUnit q B N).val * legOne D N * (braidUnit q B N)⁻¹.val := by
  have e := h.da
  rw [rMat21_eq_flip_conj, rMat21_eq_flip_conj] at e
  rw [braidUnit_val, braidUnit_inv_val]
  rw [show ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ A) = flipMat B N N * legOne A N * flipMat B N N from
    legTwo_eq_flip_conj A] at e
  have h' := congrArg (fun Z => flipMat B N N * Z * flipMat B N N) e
  simpa only [Matrix.mul_assoc, flipMat_mul_cancel, flipMat_mul_self, Matrix.mul_one] using h'

/-- A matrix on a leg as a unit. -/
def legUnit (A : (Matrix (Fin N) (Fin N) B)ˣ) : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
  ⟨legOne A.val N, legOne A⁻¹.val N, by rw [kronecker_one_mul, A.mul_inv, one_kronecker_one],
    by rw [kronecker_one_mul, A.inv_mul, one_kronecker_one]⟩

/-- The commutator `D A⁻¹ D⁻¹ A` of a loop pair is a reflection matrix. -/
theorem isReflection_loopCommutator (A D : (Matrix (Fin N) (Fin N) B)ˣ)
    (h : IsLoopPair q A.val D.val) : IsReflection q (D * A⁻¹ * D⁻¹ * A).val := by
  have hc := commute_loopCommutator (h := braidUnit q B N) (a := legUnit A) (d := legUnit D)
    (Units.ext ((isReflection_iff_braid A.val).1 h.aa))
    (Units.ext ((isReflection_iff_braid D.val).1 h.dd)) (Units.ext (loop_braid h))
  rw [isReflection_iff_braid]
  have e : legOne (D * A⁻¹ * D⁻¹ * A).val N =
      (legUnit D * (legUnit A)⁻¹ * (legUnit D)⁻¹ * legUnit A).val := by
    simp only [legUnit, Units.val_mul, Units.inv_mk, kronecker_one_mul]
  rw [e]
  have := congrArg Units.val hc.eq
  simp only [Units.val_mul, mul_assoc] at this ⊢
  exact this.symm

/-- A reflection matrix times one that exchanges with it is a reflection matrix. -/
theorem isReflection_mul {A A' : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A)
    (hA' : IsReflection q A')
    (hx : rMat q N * legTwo N A' * rMat q⁻¹ N * legOne A N =
      legOne A N * (rMat q N * legTwo N A' * rMat q⁻¹ N)) :
    IsReflection q (A' * A) := by
  rw [isReflection_iff_braid] at hA hA' ⊢
  set H := braidUnit q B N
  set U := legOne A N
  set U' := legOne A' N
  have hK : rMat q N * legTwo N A' * rMat q⁻¹ N = H.val * U' * H⁻¹.val := by
    rw [legTwo_eq_flip_conj, braidUnit_val, braidUnit_inv_val]
    simp only [Matrix.mul_assoc]
    rfl
  rw [hK] at hx
  have hm : H.val * U' * U = (H.val * U' * H⁻¹.val) * (H.val * U) := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  have hswap : U * H.val * U' = H.val * U' * H⁻¹.val * U * H.val := by
    calc U * H.val * U' = U * (H.val * U' * H⁻¹.val) * H.val := by
          simp only [mul_assoc, Units.inv_mul, mul_one]
      _ = _ := by rw [← hx]
  rw [show legOne (A' * A) N = U' * U from (kronecker_one_mul A' A).symm]
  have lhs : H.val * (U' * U) * H.val * (U' * U) =
      U' * H.val * U' * (U * H.val * U) :=
    calc H.val * (U' * U) * H.val * (U' * U) = H.val * U' * (U * H.val * U') * U := by
          simp only [mul_assoc]
      _ = (H.val * U' * H.val * U') * H⁻¹.val * U * H.val * U := by
          rw [hswap]; simp only [mul_assoc]
      _ = _ := by rw [hA']; simp only [mul_assoc, Units.mul_inv_cancel_left]
  have rhs : U' * U * H.val * (U' * U) * H.val = U' * H.val * U' * (U * H.val * U) :=
    calc U' * U * H.val * (U' * U) * H.val = U' * (U * H.val * U') * (U * H.val) := by
          simp only [mul_assoc]
      _ = U' * (H.val * U' * H⁻¹.val) * (U * H.val * U * H.val) := by
          rw [hswap]; simp only [mul_assoc]
      _ = _ := by rw [← hA]; simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [lhs, rhs]

/-- The identity is a reflection matrix. -/
theorem isReflection_one : IsReflection q (1 : Matrix (Fin N) (Fin N) B) := by
  rw [isReflection_iff_braid]
  simp only [legOne, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

end Legs

section Exchange

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The matrix `R P'₂ R⁻¹` through which `P₁` exchanges with `P'`. -/
def braidConj (q : kˣ) (d : V → ℕ) (r : V) {r' c' : V}
    (P' : Matrix (Fin (d r')) (Fin (d c')) B) :
    Matrix (Fin (d r) × Fin (d r')) (Fin (d r) × Fin (d c')) B :=
  vertexRMatrix q d r r' * legTwo (d r) P' * vertexRMatrix q⁻¹ d r c'

theorem isBraidPair_iff {r c r' c' : V} (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (P' : Matrix (Fin (d r')) (Fin (d c')) B) :
    IsBraidPair q d P P' ↔
      braidConj q d r P' * legOne P (d c') = legOne P (d r') * braidConj q d c P' := by
  simp only [IsBraidPair, braidConj, Matrix.mul_assoc]

theorem braidConj_mul (r : V) {r' c' c₂' : V} (P' : Matrix (Fin (d r')) (Fin (d c')) B)
    (P₂' : Matrix (Fin (d c')) (Fin (d c₂')) B) :
    braidConj q d r (P' * P₂') = braidConj q d r P' * braidConj q d r P₂' := by
  calc braidConj q d r (P' * P₂') = vertexRMatrix q d r r' * (legTwo (d r) P' *
        (vertexRMatrix q⁻¹ d r c' * vertexRMatrix q d r c') * legTwo (d r) P₂') *
        vertexRMatrix q⁻¹ d r c₂' := by
        rw [vertexRMatrix_inv_mul, Matrix.mul_one, braidConj]
        rw [show legTwo (d r) (P' * P₂') = legTwo (d r) P' * legTwo (d r) P₂' from
          (one_kronecker_mul P' P₂').symm]
    _ = _ := by simp only [braidConj, Matrix.mul_assoc]

theorem braidConj_one (r w : V) :
    braidConj q d r (1 : Matrix (Fin (d w)) (Fin (d w)) B) = 1 := by
  rw [braidConj, show legTwo (d r) (1 : Matrix (Fin (d w)) (Fin (d w)) B) = 1 from
    one_kronecker_one, Matrix.mul_one, vertexRMatrix_mul_inv]

theorem braidConj_one_add_smul (r : V) {w : V} (a : k) (P : Matrix (Fin (d w)) (Fin (d w)) B) :
    braidConj q d r (1 + a • P) = 1 + a • braidConj q d r P := by
  rw [braidConj, legTwo_one_add_smul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    vertexRMatrix_mul_inv, braidConj]

/-- The exchange rule passes to a product on the smaller side. -/
theorem IsBraidPair.mul_left {r c c₂ r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P₂ : Matrix (Fin (d c)) (Fin (d c₂)) B} {P' : Matrix (Fin (d r')) (Fin (d c')) B}
    (h : IsBraidPair q d P P') (h₂ : IsBraidPair q d P₂ P') : IsBraidPair q d (P * P₂) P' := by
  rw [isBraidPair_iff] at h h₂ ⊢
  calc braidConj q d r P' * legOne (P * P₂) (d c') =
        braidConj q d r P' * legOne P (d c') * legOne P₂ (d c') := by
        rw [Matrix.mul_assoc, kronecker_one_mul]
    _ = legOne P (d r') * (legOne P₂ (d r') * braidConj q d c₂ P') := by
        rw [h, Matrix.mul_assoc, h₂]
    _ = _ := by rw [← Matrix.mul_assoc, kronecker_one_mul]

/-- The exchange rule passes to a product on the larger side. -/
theorem IsBraidPair.mul_right {r c r' c' c₂' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} {P₂' : Matrix (Fin (d c')) (Fin (d c₂')) B}
    (h : IsBraidPair q d P P') (h₂ : IsBraidPair q d P P₂') : IsBraidPair q d P (P' * P₂') := by
  rw [isBraidPair_iff] at h h₂ ⊢
  rw [braidConj_mul, braidConj_mul, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- The identity on the smaller side exchanges with everything. -/
theorem isBraidPair_one_left (v : V) {r' c' : V} (P' : Matrix (Fin (d r')) (Fin (d c')) B) :
    IsBraidPair q d (1 : Matrix (Fin (d v)) (Fin (d v)) B) P' := by
  simp [IsBraidPair, Matrix.mul_assoc]

/-- The identity on the larger side exchanges with everything. -/
theorem isBraidPair_one_right {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) (w : V) :
    IsBraidPair q d P (1 : Matrix (Fin (d w)) (Fin (d w)) B) := by
  rw [isBraidPair_iff, braidConj_one, braidConj_one, Matrix.one_mul, Matrix.mul_one]

/-- The exchange rule passes to `1 + a P` on the smaller side. -/
theorem IsBraidPair.one_add_smul_left {r r' c' : V} {P : Matrix (Fin (d r)) (Fin (d r)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d P P') (a : k) :
    IsBraidPair q d (1 + a • P) P' := by
  rw [isBraidPair_iff] at h ⊢
  rw [legOne_one_add_smul, legOne_one_add_smul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, h]

/-- The exchange rule passes to `1 + a P'` on the larger side. -/
theorem IsBraidPair.one_add_smul_right {r c r' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d r')) B} (h : IsBraidPair q d P P') (a : k) :
    IsBraidPair q d P (1 + a • P') := by
  rw [isBraidPair_iff] at h ⊢
  simp only [braidConj_one_add_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, h]

/-- The exchange rule passes to an inverse on the smaller side. -/
theorem IsBraidPair.inv_left {r r' c' : V} {P S : Matrix (Fin (d r)) (Fin (d r)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d P P') (h1 : P * S = 1)
    (h2 : S * P = 1) : IsBraidPair q d S P' := by
  rw [isBraidPair_iff] at h ⊢
  calc braidConj q d r P' * legOne S (d c') =
        legOne S (d r') * (legOne P (d r') * braidConj q d r P') * legOne S (d c') := by
        rw [← Matrix.mul_assoc (legOne S (d r')), kronecker_one_mul, h2, one_kronecker_one,
          Matrix.one_mul]
    _ = legOne S (d r') * braidConj q d r P' * (legOne P (d c') * legOne S (d c')) := by
        rw [← h]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [kronecker_one_mul, h1, one_kronecker_one, Matrix.mul_one]

/-- The exchange rule passes to an inverse on the larger side. -/
theorem IsBraidPair.inv_right {r c r' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' S : Matrix (Fin (d r')) (Fin (d r')) B} (h : IsBraidPair q d P P') (h1 : P' * S = 1)
    (h2 : S * P' = 1) : IsBraidPair q d P S := by
  rw [isBraidPair_iff] at h ⊢
  calc braidConj q d r S * legOne P (d r') =
        braidConj q d r S * (legOne P (d r') * braidConj q d c P') * braidConj q d c S := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← braidConj_mul, h1, braidConj_one,
          Matrix.mul_one]
    _ = _ := by
        rw [← h, ← Matrix.mul_assoc, ← braidConj_mul, h2, braidConj_one, Matrix.one_mul]

end Exchange

section Quiver

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}
  {G : Q.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

/-- Reading the matrix of a loop at one vertex keeps exchange rules on the smaller side. -/
theorem IsBraidPair.cast_left {r c r' c' : Q.I₀} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d P P') (e : r = c) :
    IsBraidPair q d (P.submatrix id (Fin.cast (congrArg d e))) P' := by
  subst e
  exact h

/-- Reading the matrix of a loop at one vertex keeps exchange rules on the larger side. -/
theorem IsBraidPair.cast_right {r c r' c' : Q.I₀} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d P P') (e : r' = c') :
    IsBraidPair q d P (P'.submatrix id (Fin.cast (congrArg d e))) := by
  subst e
  exact h

/-- Reading a square matrix at an equal vertex keeps exchange rules on the smaller side. -/
theorem IsBraidPair.atVertex_left {x v r' c' : Q.I₀} {M : Matrix (Fin (d x)) (Fin (d x)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d M P') (e : x = v) :
    IsBraidPair q d (atVertexMatrix e M) P' := by
  subst e
  exact h

/-- Reading a square matrix at an equal vertex keeps exchange rules on the larger side. -/
theorem IsBraidPair.atVertex_right {r c x v : Q.I₀} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {M : Matrix (Fin (d x)) (Fin (d x)) B} (h : IsBraidPair q d P M) (e : x = v) :
    IsBraidPair q d P (atVertexMatrix e M) := by
  subst e
  exact h

/-- The factors of an arrow exchange with what both of its matrices exchange with. -/
theorem isBraidPair_factors_left {e : Q.I₁} {r' c' : Q.I₀} (P' : Matrix (Fin (d r')) (Fin (d c')) B)
    (hX : IsBraidPair q d (G (.inl e)) P') (hD : IsBraidPair q d (G (.inr e)) P') :
    IsBraidPair q d (sourceFactor ((q : k) - ↑q⁻¹) G e) P' ∧
      IsBraidPair q d (targetFactor ((q : k) - ↑q⁻¹) G e) P' := by
  unfold sourceFactor targetFactor
  split_ifs with he
  · exact ⟨hX.cast_left he, hD.cast_left he.symm⟩
  · exact ⟨(hX.mul_left hD).one_add_smul_left _, (hD.mul_left hX).one_add_smul_left _⟩

/-- The factors of an arrow exchange with what both of its matrices exchange with. -/
theorem isBraidPair_factors_right {e : Q.I₁} {r c : Q.I₀} (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (hX : IsBraidPair q d P (G (.inl e))) (hD : IsBraidPair q d P (G (.inr e))) :
    IsBraidPair q d P (sourceFactor ((q : k) - ↑q⁻¹) G e) ∧
      IsBraidPair q d P (targetFactor ((q : k) - ↑q⁻¹) G e) := by
  unfold sourceFactor targetFactor
  split_ifs with he
  · exact ⟨hX.cast_right he, hD.cast_right he.symm⟩
  · exact ⟨(hX.mul_right hD).one_add_smul_right _, (hD.mul_right hX).one_add_smul_right _⟩

omit [DecidableEq Q.I₀] in
/-- A reflection matrix read at an equal vertex is one. -/
theorem isReflection_atVertex {x v : Q.I₀} {M : Matrix (Fin (d x)) (Fin (d x)) B}
    (h : IsReflection q M ∧ IsUnit M) (e : x = v) :
    IsReflection q (atVertexMatrix e M) ∧ IsUnit (atVertexMatrix e M) := by
  subst e
  exact h

/-- What exchanges with the factors of an arrow and their inverses exchanges with its moment
matrix, on the larger side. -/
theorem isBraidPair_arrowMoment_right {r c : Q.I₀} {P : Matrix (Fin (d r)) (Fin (d c)) B} {a : k}
    {e : Q.I₁} (hS : IsBraidPair q d P (sourceFactor a G e))
    (hT : IsBraidPair q d P (targetFactor a G e)) (hS' : IsBraidPair q d P (Gs e))
    (hT' : IsBraidPair q d P (Gt e)) (v : Q.I₀) :
    IsBraidPair q d P (arrowMoment a G Gs Gt v e) := by
  unfold arrowMoment
  split_ifs with hs ht ht
  · exact (((hT.atVertex_right ht).mul_right (hS'.atVertex_right hs)).mul_right
      (hT'.atVertex_right ht)).mul_right (hS.atVertex_right hs)
  · exact hS'.atVertex_right hs
  · exact hT.atVertex_right ht
  · exact isBraidPair_one_right _ _

/-- What exchanges with the factors of an arrow and their inverses exchanges with its moment
matrix, on the smaller side. -/
theorem isBraidPair_arrowMoment_left {r' c' : Q.I₀} {P' : Matrix (Fin (d r')) (Fin (d c')) B}
    {a : k} {e : Q.I₁} (hS : IsBraidPair q d (sourceFactor a G e) P')
    (hT : IsBraidPair q d (targetFactor a G e) P') (hS' : IsBraidPair q d (Gs e) P')
    (hT' : IsBraidPair q d (Gt e) P') (v : Q.I₀) :
    IsBraidPair q d (arrowMoment a G Gs Gt v e) P' := by
  unfold arrowMoment
  split_ifs with hs ht ht
  · exact (((hT.atVertex_left ht).mul_left (hS'.atVertex_left hs)).mul_left
      (hT'.atVertex_left ht)).mul_left (hS.atVertex_left hs)
  · exact hS'.atVertex_left hs
  · exact hT.atVertex_left ht
  · exact isBraidPair_one_left _ _

variable [LinearOrder Q.I₁]

/-- The moment matrices of two arrows at a vertex exchange, that of the smaller arrow first. -/
theorem isBraidPair_arrowMoment (h : IsLocalizedFamily q G Gs Gt) {e e' : Q.I₁} (he : e < e')
    (v : Q.I₀) :
    IsBraidPair q d (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e)
      (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e') := by
  have hr : ∀ x, Sum.elim id id x < e' →
      IsBraidPair q d (G x) (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e') := by
    intro x hx
    obtain ⟨hS, hT⟩ :=
      isBraidPair_factors_right (G x) (h.braid x (.inl e') hx) (h.braid x (.inr e') hx)
    exact isBraidPair_arrowMoment_right hS hT (hS.inv_right (h.source_mul e') (h.mul_source e'))
      (hT.inv_right (h.target_mul e') (h.mul_target e')) v
  obtain ⟨hS, hT⟩ := isBraidPair_factors_left _ (hr (.inl e) he) (hr (.inr e) he)
  exact isBraidPair_arrowMoment_left hS hT (hS.inv_left (h.source_mul e) (h.mul_source e))
    (hT.inv_left (h.target_mul e) (h.mul_target e)) v

/-- The moment matrix of one arrow is a reflection matrix and invertible. -/
theorem isReflection_arrowMoment (h : IsLocalizedFamily q G Gs Gt) (v : Q.I₀) (e : Q.I₁) :
    IsReflection q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e) ∧
      IsUnit (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e) := by
  have h1 := h.source_mul e
  have h2 := h.mul_source e
  have h3 := h.target_mul e
  have h4 := h.mul_target e
  unfold arrowMoment
  split_ifs with hs ht ht
  · subst hs
    have he : Q.s e = Q.t e := ht.symm
    let A : (Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)ˣ := ⟨_, Gs e, h1, h2⟩
    have cm : ∀ M M' : Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B,
        atVertexMatrix ht M * atVertexMatrix ht M' = atVertexMatrix ht (M * M') := fun M M' =>
      Matrix.submatrix_mul_equiv M M' _ (finCongr (congrArg d ht.symm)) _
    have c1 : atVertexMatrix ht (1 : Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) = 1 :=
      Matrix.submatrix_one_equiv (finCongr (congrArg d ht.symm))
    let D : (Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)ˣ :=
      ⟨atVertexMatrix ht (targetFactor ((q : k) - ↑q⁻¹) G e), atVertexMatrix ht (Gt e),
        by rw [cm, h3, c1], by rw [cm, h4, c1]⟩
    have hp : IsLoopPair q A.val D.val := by
      have hA : A.val = (G (.inl e)).submatrix id (Fin.cast (congrArg d he)) := by
        simp only [A, sourceFactor, dif_pos he]
        rfl
      have hD : D.val = (G (.inr e)).submatrix (Fin.cast (congrArg d he)) id := by
        simp only [D, atVertexMatrix, targetFactor, dif_pos he]
        rfl
      rw [hA, hD]
      exact h.loop e he
    exact ⟨isReflection_loopCommutator A D hp, (D * A⁻¹ * D⁻¹ * A).isUnit⟩
  · refine isReflection_atVertex ?_ hs
    have he : Q.s e ≠ Q.t e := fun x => ht (x.symm.trans hs)
    have hE := h.edge e he
    rw [sourceFactor, dif_neg he] at h1 h2
    exact ⟨hE.momentFactor_inv_reflection h1 h2, isUnit_iff_exists.2 ⟨_, h2, h1⟩⟩
  · refine isReflection_atVertex ?_ ht
    have he : Q.s e ≠ Q.t e := fun x => hs (x.trans ht)
    have hE := h.edge e he
    refine ⟨?_, isUnit_iff_exists.2 ⟨_, h3, h4⟩⟩
    rw [targetFactor, dif_neg he]
    exact hE.coFactor_reflection
  · exact ⟨isReflection_one, isUnit_one⟩

variable [Fintype Q.I₁]

/-- **The moment map of a localised family satisfies the reflection equation and is invertible**,
at every vertex of any finite quiver. -/
theorem isReflection_momentProduct (h : IsLocalizedFamily q G Gs Gt) (v : Q.I₀) :
    IsReflection q (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v) ∧
      IsUnit (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v) := by
  unfold momentProduct
  set f := arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v
  have hl : ((Finset.univ : Finset Q.I₁).sort.reverse).Pairwise (fun a b => b < a) :=
    List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  revert hl
  generalize (Finset.univ : Finset Q.I₁).sort.reverse = l
  intro hl
  suffices IsReflection q (l.map f).prod ∧ IsUnit (l.map f).prod ∧
      ∀ a, (∀ b ∈ l, b < a) → IsBraidPair q d (l.map f).prod (f a) from ⟨this.1, this.2.1⟩
  induction l with
  | nil => exact ⟨isReflection_one, isUnit_one, fun a _ => isBraidPair_one_left _ _⟩
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.pairwise_cons.1 hl
    obtain ⟨h1, h2, h3⟩ := ih hl'
    simp only [List.map_cons, List.prod_cons]
    refine ⟨isReflection_mul h1 (isReflection_arrowMoment h v x).1 ?_,
      (isReflection_arrowMoment h v x).2.mul h2, fun a ha => ?_⟩
    · have := h3 x hx
      simp only [IsBraidPair, vertexRMatrix_self] at this
      simpa only [Matrix.mul_assoc] using this
    · exact (isBraidPair_arrowMoment h (ha x List.mem_cons_self) v).mul_left
        (h3 a fun b hb => ha b (List.mem_cons_of_mem _ hb))

end Quiver

end QuantumGroup.QuiverFrobenius

end
