import Canon.Lemmas.BMW.MinusForm

/-!
# The tower of Birman–Wenzl–Murakami algebras

The generators `g i`, `e i` of `BWMAlgebra R lam δ z n` with index below `m - 1`, for `m ≤ n`,
satisfy the relations of the algebra on `m` strands.  This gives the standard maps
`BWMAlgebra.incl` of the tower, which send each generator to the generator with the same index.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- The first `m - 1` generators of each kind of the algebra on `n ≥ m` strands satisfy the
relations of the algebra on `m` strands. -/
theorem relations_castLE {m n : ℕ} (h : m ≤ n) :
    Relations lam δ z
      (fun i : Fin (m - 1) => g lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i : Fin (n - 1)))
      (fun i : Fin (m - 1) => e lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i)) where
  e_mul_e _ := (relations lam δ z).e_mul_e _
  braid _ _ hij := (relations lam δ z).braid _ _ hij
  g_comm _ _ hij := (relations lam δ z).g_comm _ _ hij
  g_e_comm _ _ hij := (relations lam δ z).g_e_comm _ _ hij
  e_comm _ _ hij := (relations lam δ z).e_comm _ _ hij
  e_e_e _ _ hij := (relations lam δ z).e_e_e _ _ hij
  g_g_e _ _ hij := (relations lam δ z).g_g_e _ _ hij
  e_g_g _ _ hij := (relations lam δ z).e_g_g _ _ hij
  skein _ := (relations lam δ z).skein _
  g_mul_e _ := (relations lam δ z).g_mul_e _
  e_mul_g _ := (relations lam δ z).e_mul_g _
  e_g_e _ _ hij := (relations lam δ z).e_g_e _ _ hij

/-- The standard map from the Birman–Wenzl–Murakami algebra on `m` strands to the one on `n ≥ m`
strands: the algebra map which sends each generator `g i` to `g i` and each `e i` to `e i`, with
the same index. -/
def incl {m n : ℕ} (h : m ≤ n) : BWMAlgebra R lam δ z m →ₐ[R] BWMAlgebra R lam δ z n :=
  lift (G := fun i : Fin (m - 1) => g lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (E := fun i : Fin (m - 1) => e lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (relations_castLE lam δ z h)

variable {m n : ℕ}

/-- The standard map sends `g i` to the generator `g i` of the larger algebra. -/
@[simp]
theorem incl_g (h : m ≤ n) (i : Fin (m - 1)) :
    incl lam δ z h (g lam δ z i : BWMAlgebra R lam δ z m) =
      g lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i) :=
  lift_g _ i

/-- The standard map sends the inverse of `g i` to the inverse of the generator `g i` of the
larger algebra. -/
@[simp]
theorem incl_g_inv (h : m ≤ n) (i : Fin (m - 1)) :
    incl lam δ z h (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z m)ˣ) : BWMAlgebra R lam δ z m) =
      ((g lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i))⁻¹ : (BWMAlgebra R lam δ z n)ˣ) :=
  lift_g_inv _ i

/-- The standard map sends `e i` to the generator `e i` of the larger algebra. -/
@[simp]
theorem incl_e (h : m ≤ n) (i : Fin (m - 1)) :
    incl lam δ z h (e lam δ z i) = e lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i) :=
  lift_e _ i

end BWMAlgebra
