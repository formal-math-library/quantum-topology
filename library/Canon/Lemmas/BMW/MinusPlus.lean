import Canon.Lemmas.BMW.MinusForm
import Canon.BMW.Braid

/-!
# The two forms of the Birman–Wenzl–Murakami algebra

Goodman and Hauschild's algebra `BWMAlgebra`, with the skein relation `g - g⁻¹ = z (e - 1)`, and
the algebra `BMWAlgebraB` of Birman and Wenzl, with `g + g⁻¹ = z (1 + e)`, are the same algebra
over a ring with a unit `j` of square `-1`: the generators `g i`, `e i` of the first, for the
parameters `λ = j⁻¹ * a`, `δ = -delta a z` and `j⁻¹ * z`, correspond to `j • g i` and `-e i` in
the second.

## Main results

* `BWMAlgebra.toPlus`, `BWMAlgebra.ofPlus`: the two algebra maps.
* `BWMAlgebra.plusFormEquiv`: the isomorphism of algebras.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] (a z : Rˣ) (j : Rˣ) {n : ℕ}

/-- The inverse of a unit of square `-1` is its negative. -/
theorem val_inv_of_mul_self (hj : (j : R) * j = -1) : ((j⁻¹ : Rˣ) : R) = -(j : R) :=
  Units.inv_eq_of_mul_eq_one_right (by rw [mul_neg, hj, neg_neg])

/-- In the algebra of Birman and Wenzl the elements `j • g i` and `-e i` satisfy the relations of
Goodman and Hauschild for `λ = j⁻¹ * a`, `δ = -delta a z` and `j⁻¹ * z`. -/
theorem relations_plus (hj : (j : R) * j = -1) :
    Relations (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R)
      (fun i : Fin (n - 1) => j • BMWAlgebraB.g a z i) (fun i => -BMWAlgebraB.e a z i) := by
  have hinv := val_inv_of_mul_self j hj
  have hG : ∀ i : Fin (n - 1), ((j • BMWAlgebraB.g a z i : (BMWAlgebraB R a z n)ˣ) :
      BMWAlgebraB R a z n) = (j : R) • (BMWAlgebraB.g a z i : BMWAlgebraB R a z n) := fun i => by
    rw [Units.val_smul, Units.smul_def]
  have hGinv : ∀ i : Fin (n - 1), (((j • BMWAlgebraB.g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) :
      BMWAlgebraB R a z n) =
      -(j : R) • (((BMWAlgebraB.g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) :=
    fun i => by rw [Units.smul_inv, Units.val_smul, Units.smul_def, hinv]
  have hlam : (((j⁻¹ * a)⁻¹ : Rˣ) : R) = (j : R) * ((a⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
  have hlam' : ((j⁻¹ * a : Rˣ) : R) = -(j : R) * (a : R) := by rw [Units.val_mul, hinv]
  have hz : ((j⁻¹ * z : Rˣ) : R) = -(j : R) * (z : R) := by rw [Units.val_mul, hinv]
  refine ⟨fun i => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_,
    fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i k h => ?_⟩
  · rw [neg_mul_neg, BMWAlgebraB.e_mul_e]
    module
  · simp only [hG, smul_mul_assoc, mul_smul_comm, BMWAlgebraB.g_braid a z i k h.symm]
  · simp only [hG, smul_mul_assoc, mul_smul_comm, BMWAlgebraB.g_comm a z i k h]
  · have hc : (BMWAlgebraB.g a z i : BMWAlgebraB R a z n) * BMWAlgebraB.e a z k =
        BMWAlgebraB.e a z k * BMWAlgebraB.g a z i :=
      (BMWAlgebraB.two_le_dist_iff.1 h).elim (BMWAlgebraB.g_e_comm a z i k)
        fun h' => (BMWAlgebraB.e_g_comm a z k i h').symm
    simp only [hG, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_neg, hc]
  · rw [neg_mul_neg, neg_mul_neg, BMWAlgebraB.e_comm a z i k h]
  · rw [neg_mul_neg, mul_neg, BMWAlgebraB.e_e_e a z i k (BMWAlgebraB.dist_eq_one_iff.1 h)]
  · simp only [hG, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_smul, hj, neg_neg,
      BMWAlgebraB.g_g_e a z i k (BMWAlgebraB.dist_eq_one_iff.1 h)]
    module
  · simp only [hG, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_smul, hj, neg_neg,
      BMWAlgebraB.e_g_g a z i k (BMWAlgebraB.dist_eq_one_iff.1 h)]
    module
  · rw [hG, hGinv, hz, neg_smul, sub_neg_eq_add, ← smul_add, BMWAlgebraB.skein]
    module
  · rw [hG, hlam, smul_mul_assoc, mul_neg, BMWAlgebraB.g_mul_e]
    module
  · rw [hG, hlam, mul_smul_comm, neg_mul, BMWAlgebraB.e_mul_g]
    module
  · rw [hG, hlam', mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul_neg,
      BMWAlgebraB.e_g_e a z i k (BMWAlgebraB.dist_eq_one_iff.1 h)]
    module

/-- The algebra map from Goodman and Hauschild's algebra for the parameters `λ = j⁻¹ * a`,
`δ = -delta a z`, `j⁻¹ * z` to the algebra of Birman and Wenzl which sends `g i` to `j • g i` and
`e i` to `-e i`, for a unit `j` of square `-1`. -/
def toPlus (hj : (j : R) * j = -1) (n : ℕ) :
    BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n →ₐ[R]
      BMWAlgebraB R a z n :=
  lift (relations_plus a z j hj)

/-- The map `toPlus` sends the generator `g i` of Goodman and Hauschild's algebra to `j • g i` in
the algebra of Birman and Wenzl. -/
@[simp]
theorem toPlus_g (hj : (j : R) * j = -1) (i : Fin (n - 1)) :
    toPlus a z j hj n (g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i :
      BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) =
      (j : R) • (BMWAlgebraB.g a z i : BMWAlgebraB R a z n) := by
  rw [toPlus, lift_g, Units.val_smul, Units.smul_def]

/-- The map `toPlus` sends the generator `e i` of Goodman and Hauschild's algebra to `-e i` in the
algebra of Birman and Wenzl. -/
@[simp]
theorem toPlus_e (hj : (j : R) * j = -1) (i : Fin (n - 1)) :
    toPlus a z j hj n (e (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i) =
      -BMWAlgebraB.e a z i := by
  rw [toPlus, lift_e]

/-- In Goodman and Hauschild's algebra for the parameters `λ = j⁻¹ * a`, `δ = -delta a z`,
`j⁻¹ * z`, the units `j⁻¹ • g i` and the elements `-e i` satisfy the relations which the
universal property of the algebra of Birman and Wenzl asks for; this is the map out of it. -/
def ofPlus (hj : (j : R) * j = -1) (n : ℕ) :
    BMWAlgebraB R a z n →ₐ[R]
      BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n :=
  have hinv := val_inv_of_mul_self j hj
  have hr := relations (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) (n := n)
  have hG : ∀ i : Fin (n - 1),
      ((j⁻¹ • g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i :
        (BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n)ˣ) :
        BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) =
      -(j : R) • (g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i :
        BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) := fun i => by
    rw [Units.val_smul, Units.smul_def, hinv]
  have hGinv : ∀ i : Fin (n - 1),
      (((j⁻¹ • g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i)⁻¹ :
        (BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n)ˣ) :
        BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) =
      (j : R) • (((g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i)⁻¹ :
        (BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n)ˣ) :
        BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) := fun i => by
    rw [Units.smul_inv, inv_inv, Units.val_smul, Units.smul_def]
  have hlam : (((j⁻¹ * a)⁻¹ : Rˣ) : R) = (j : R) * ((a⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
  have hlam' : ((j⁻¹ * a : Rˣ) : R) = -(j : R) * (a : R) := by rw [Units.val_mul, hinv]
  have hz : ((j⁻¹ * z : Rˣ) : R) = -(j : R) * (z : R) := by rw [Units.val_mul, hinv]
  have hjj : -(j : R) * -(j : R) = -1 := by rw [neg_mul_neg, hj]
  BMWAlgebraB.lift a z
    (fun i => j⁻¹ • g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i)
    (fun i => -e (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i)
    (fun i => by
      rw [hG, hGinv, neg_smul, neg_add_eq_sub, ← neg_sub, ← smul_sub, hr.skein i, hz, smul_smul,
        ← mul_assoc, mul_neg, hj]
      module)
    (fun i k h => by
      simp only [hG, smul_mul_assoc, mul_smul_comm, hr.braid i k h.symm])
    (fun i k h => by simp only [hG, smul_mul_assoc, mul_smul_comm, hr.g_comm i k h])
    (fun i k h => by rw [neg_mul_neg, mul_neg, hr.e_e_e i k (BMWAlgebraB.dist_eq_one_iff.2 h)])
    (fun i k h => by
      simp only [hG, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_smul, hjj, neg_neg,
        hr.g_g_e i k (BMWAlgebraB.dist_eq_one_iff.2 h)]
      module)
    (fun i k h => by
      simp only [hG, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_smul, hjj, neg_neg,
        hr.e_g_g i k (BMWAlgebraB.dist_eq_one_iff.2 h)]
      module)
    (fun i => by
      rw [hG, smul_mul_assoc, mul_neg, hr.g_mul_e i, hlam, smul_neg, smul_neg, smul_smul,
        ← mul_assoc, neg_mul, hj]
      module)
    (fun i => by
      rw [hG, mul_smul_comm, neg_mul, hr.e_mul_g i, hlam, smul_neg, smul_neg, smul_smul,
        ← mul_assoc, neg_mul, hj]
      module)
    (fun i k h => by
      rw [hG, mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul_neg,
        hr.e_g_e i k (BMWAlgebraB.dist_eq_one_iff.2 h), hlam', smul_smul, ← mul_assoc, hjj]
      module)

/-- The map `ofPlus` sends the generator `g i` of the algebra of Birman and Wenzl to `-j • g i` in
Goodman and Hauschild's algebra. -/
@[simp]
theorem ofPlus_g (hj : (j : R) * j = -1) (i : Fin (n - 1)) :
    ofPlus a z j hj n (BMWAlgebraB.g a z i : BMWAlgebraB R a z n) =
      -(j : R) • (g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i :
        BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) := by
  rw [ofPlus, BMWAlgebraB.lift_g, Units.val_smul, Units.smul_def, val_inv_of_mul_self j hj]

/-- The map `ofPlus` sends the generator `e i` of the algebra of Birman and Wenzl to `-e i` in
Goodman and Hauschild's algebra. -/
@[simp]
theorem ofPlus_e (hj : (j : R) * j = -1) (i : Fin (n - 1)) :
    ofPlus a z j hj n (BMWAlgebraB.e a z i) =
      -e (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i := by
  rw [ofPlus, BMWAlgebraB.lift_e]

/-- Over a ring with a unit `j` of square `-1`, Goodman and Hauschild's algebra for the
parameters `λ = j⁻¹ * a`, `δ = -delta a z`, `j⁻¹ * z` is the algebra of Birman and Wenzl for
`a` and `z`: the isomorphism sends `g i` to `j • g i` and `e i` to `-e i`. -/
def plusFormEquiv (hj : (j : R) * j = -1) (n : ℕ) :
    BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n ≃ₐ[R]
      BMWAlgebraB R a z n :=
  AlgEquiv.ofAlgHom (toPlus a z j hj n) (ofPlus a z j hj n)
    (BMWAlgebraB.algHom_ext a z
      (fun i => by
        rw [AlgHom.comp_apply, ofPlus_g, map_smul, toPlus_g, smul_smul, neg_mul, hj, neg_neg,
          one_smul, AlgHom.id_apply])
      fun i => by rw [AlgHom.comp_apply, ofPlus_e, map_neg, toPlus_e, neg_neg, AlgHom.id_apply])
    (algHom_ext
      (fun i => by
        rw [AlgHom.comp_apply, toPlus_g, map_smul, ofPlus_g, smul_smul, mul_neg, hj, neg_neg,
          one_smul, AlgHom.id_apply])
      fun i => by rw [AlgHom.comp_apply, toPlus_e, map_neg, ofPlus_e, neg_neg, AlgHom.id_apply])

/-- The isomorphism `plusFormEquiv` agrees with the map `toPlus` on every element. -/
@[simp]
theorem plusFormEquiv_apply (hj : (j : R) * j = -1)
    (x : BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) :
    plusFormEquiv a z j hj n x = toPlus a z j hj n x :=
  rfl

end BWMAlgebra
