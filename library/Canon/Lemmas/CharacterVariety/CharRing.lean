import Canon.CharacterVariety.CharRing

/-!
# The universal representation ring and its conjugation endomorphisms: first lemmas

The universal property of the universal representation ring as a bijection, the formula for
the endomorphisms attached to the matrices of `GL₂(k)`, and the fact that they compose as the
matrices multiply.

## Main results

* `CharacterVariety.RepRing.lift`: homomorphisms `Γ →* SL₂(B)` correspond to `k`-algebra maps
  `RepRing k Γ →ₐ[k] B`.
* `CharacterVariety.RepRing.map_conjHom_univMatrix`: `conjHom k Γ P` carries the universal
  matrix `X(γ)` to `P⁻¹ * X(γ) * P`.
* `CharacterVariety.RepRing.conjHom_mul`: `conjHom k Γ (P * Q)` is `conjHom k Γ P` after
  `conjHom k Γ Q`.
* `CharacterVariety.RepRing.conjHom_eq_of_smul`: proportional matrices give the same
  endomorphism.
-/

namespace CharacterVariety

namespace RepRing

variable (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]

section lift

variable {k Γ} {B : Type*} [CommRing B] [Algebra k B]

/-- The universal property of the universal representation ring: homomorphisms from `Γ` to
`SL₂(B)`, for a commutative `k`-algebra `B`, correspond to `k`-algebra maps from `RepRing k Γ` to
`B`. The map attached to `ρ` sends the class of `x (γ, i, j)` to the `(i, j)` entry of `ρ γ`; the
representation attached to `f` is the universal representation followed by `f` on entries. -/
noncomputable def lift :
    (Γ →* Matrix.SpecialLinearGroup (Fin 2) B) ≃ (RepRing k Γ →ₐ[k] B) where
  toFun ρ := liftHom ρ
  invFun f := (Matrix.SpecialLinearGroup.map (f : RepRing k Γ →+* B)).comp (univRep k Γ)
  left_inv ρ := by
    ext γ i j
    exact congrFun (congrFun (map_liftHom_univMatrix (k := k) ρ γ) i) j
  right_inv f := by
    refine (AlgHom.cancel_right (mk_surjective k Γ)).1 (MvPolynomial.algHom_ext fun x => ?_)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, liftHom_mk, evalPoly, MvPolynomial.aeval_X]
    rfl

/-- A `k`-algebra map out of the universal representation ring carries a matrix with entries
in `k` to the same matrix. -/
theorem map_map_algebraMap (f : RepRing k Γ →ₐ[k] B) (M : Matrix (Fin 2) (Fin 2) k) :
    (M.map (algebraMap k (RepRing k Γ))).map f = M.map (algebraMap k B) := by
  ext i j
  simp

end lift

section conj

/-- The endomorphism attached to `P` carries each universal matrix `X(γ)` to
`P⁻¹ * X(γ) * P`. -/
theorem map_conjHom_univMatrix (P : Matrix.GeneralLinearGroup (Fin 2) k) (γ : Γ) :
    (univMatrix k Γ γ).map (conjHom k Γ P)
      = (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ γ
        * P.1.map (algebraMap k (RepRing k Γ)) :=
  map_liftHom_univMatrix (conjRep k Γ P) γ

variable {k Γ} in
/-- A `k`-algebra map `f` to `B` composed with the endomorphism attached to `P` carries each
universal matrix to the conjugate by `P` of its image under `f`. -/
theorem map_comp_conjHom_univMatrix {B : Type*} [CommRing B] [Algebra k B]
    (f : RepRing k Γ →ₐ[k] B) (P : Matrix.GeneralLinearGroup (Fin 2) k) (γ : Γ) :
    (univMatrix k Γ γ).map (f.comp (conjHom k Γ P))
      = (P⁻¹).1.map (algebraMap k B) * (univMatrix k Γ γ).map f * P.1.map (algebraMap k B) := by
  have h : (univMatrix k Γ γ).map (f.comp (conjHom k Γ P))
      = ((univMatrix k Γ γ).map (conjHom k Γ P)).map f := by
    ext i j
    rfl
  rw [h, map_conjHom_univMatrix, Matrix.map_mul, Matrix.map_mul, map_map_algebraMap,
    map_map_algebraMap]

/-- The endomorphisms attached to the matrices of `GL₂(k)` compose as the matrices multiply. -/
theorem conjHom_mul (P Q : Matrix.GeneralLinearGroup (Fin 2) k) :
    conjHom k Γ (P * Q) = (conjHom k Γ P).comp (conjHom k Γ Q) := by
  refine algHom_ext_univMatrix k Γ fun γ => ?_
  rw [map_comp_conjHom_univMatrix, map_conjHom_univMatrix, map_conjHom_univMatrix,
    _root_.mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
  simp only [mul_assoc]

/-- Two invertible matrices that differ by a scalar factor give the same endomorphism. -/
theorem conjHom_eq_of_smul (P Q : Matrix.GeneralLinearGroup (Fin 2) k) (c : k)
    (h : P.1 = c • Q.1) : conjHom k Γ P = conjHom k Γ Q := by
  have hinv : c • (P⁻¹).1 = (Q⁻¹).1 := by
    refine Units.eq_inv_of_mul_eq_one_right ?_
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine algHom_ext_univMatrix k Γ fun γ => ?_
  rw [map_conjHom_univMatrix, map_conjHom_univMatrix, h, ← hinv]
  rw [Matrix.map_smul _ c (fun a => by rw [smul_eq_mul, map_mul, Algebra.smul_def]),
    Matrix.map_smul _ c (fun a => by rw [smul_eq_mul, map_mul, Algebra.smul_def]),
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]

end conj

end RepRing

end CharacterVariety
