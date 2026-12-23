import Canon.CharacterVariety.RepRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The universal `SL₂` character ring of a group

For a commutative ring `k` and a group `Γ`, the universal matrices `X(γ)` over the universal
representation ring `RepRing k Γ` form a representation of `Γ` in `SL₂(RepRing k Γ)`, and every
representation of `Γ` in `SL₂(B)`, for a commutative `k`-algebra `B`, comes from it by a unique
`k`-algebra map `RepRing k Γ → B`. In particular every `P` in `GL₂(k)` gives the `k`-algebra
endomorphism of `RepRing k Γ` that conjugates the universal matrices by `P`. The universal
character ring `CharRing k Γ` is the subalgebra of the elements fixed by all of them; it contains
the traces of the universal matrices.

## Main definitions

* `CharacterVariety.RepRing.univRep k Γ`: the universal representation `Γ →* SL₂(RepRing k Γ)`.
* `CharacterVariety.RepRing.liftHom ρ`: the `k`-algebra map `RepRing k Γ →ₐ[k] B` attached to a
  representation `ρ : Γ →* SL₂(B)`.
* `CharacterVariety.RepRing.conjHom k Γ P`: the endomorphism of `RepRing k Γ` that sends the
  entries of `X(γ)` to those of `P⁻¹ * X(γ) * P`, for `P` in `GL₂(k)`.
* `CharacterVariety.CharRing k Γ`: the subalgebra of the elements fixed by every `conjHom k Γ P`.
* `CharacterVariety.CharRing.tr k Γ γ`: the trace of the universal matrix of `γ`, an element of
  `CharRing k Γ`.
-/

namespace CharacterVariety

variable (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]

namespace RepRing

theorem univMatrix_mul (γ δ : Γ) :
    univMatrix k Γ (γ * δ) = univMatrix k Γ γ * univMatrix k Γ δ := by
  ext i j
  have h := mk_eq_zero k Γ (p := (genericMatrix k Γ γ * genericMatrix k Γ δ
    - genericMatrix k Γ (γ * δ)) i j) (Or.inl ⟨γ, δ, i, j, rfl⟩)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
  rw [univMatrix, univMatrix, univMatrix, ← Matrix.map_mul, Matrix.map_apply, Matrix.map_apply, h]

theorem det_univMatrix (γ : Γ) : (univMatrix k Γ γ).det = 1 := by
  have h := mk_eq_zero k Γ (p := (genericMatrix k Γ γ).det - 1) (Or.inr ⟨γ, rfl⟩)
  rw [map_sub, map_one, sub_eq_zero] at h
  rw [← h, univMatrix, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem univMatrix_one : univMatrix k Γ (1 : Γ) = 1 := by
  have h := univMatrix_mul k Γ 1 1
  rw [mul_one] at h
  have hu : IsUnit (univMatrix k Γ (1 : Γ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_univMatrix]; exact isUnit_one)
  exact (hu.mul_left_cancel (by rw [mul_one]; exact h)).symm

/-- The universal representation of `Γ`: it sends `γ` to the matrix in `SL₂(RepRing k Γ)` whose
`(i, j)` entry is the class of the indeterminate `x (γ, i, j)`. -/
noncomputable def univRep : Γ →* Matrix.SpecialLinearGroup (Fin 2) (RepRing k Γ) where
  toFun γ := ⟨univMatrix k Γ γ, det_univMatrix k Γ γ⟩
  map_one' := Subtype.ext (univMatrix_one k Γ)
  map_mul' γ δ := Subtype.ext (univMatrix_mul k Γ γ δ)

section lift

variable {k Γ} {B : Type*} [CommRing B] [Algebra k B]
  (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) B)

/-- The `k`-algebra map from the polynomial ring that evaluates the indeterminate `x (γ, i, j)`
at the `(i, j)` entry of `ρ γ`. -/
noncomputable def evalPoly : MvPolynomial (Γ × Fin 2 × Fin 2) k →ₐ[k] B :=
  MvPolynomial.aeval fun x : Γ × Fin 2 × Fin 2 => (ρ x.1).1 x.2.1 x.2.2

theorem map_evalPoly_genericMatrix (γ : Γ) :
    (genericMatrix k Γ γ).map (evalPoly (k := k) ρ) = (ρ γ).1 := by
  ext i j
  simp [genericMatrix, evalPoly]

theorem evalPoly_eq_zero (p : MvPolynomial (Γ × Fin 2 × Fin 2) k)
    (hp : p ∈ Ideal.span (repRelations k Γ)) : evalPoly ρ p = 0 := by
  have hle : Ideal.span (repRelations k Γ) ≤ RingHom.ker (evalPoly (k := k) ρ).toRingHom := by
    rw [Ideal.span_le]
    rintro q (⟨γ, δ, i, j, rfl⟩ | ⟨γ, rfl⟩)
    · have h1 : ((genericMatrix k Γ γ * genericMatrix k Γ δ - genericMatrix k Γ (γ * δ)).map
          (evalPoly (k := k) ρ)) i j = 0 := by
        rw [Matrix.map_sub (evalPoly (k := k) ρ) (map_sub _), Matrix.map_mul,
          map_evalPoly_genericMatrix, map_evalPoly_genericMatrix, map_evalPoly_genericMatrix,
          map_mul, Matrix.SpecialLinearGroup.coe_mul, sub_self, Matrix.zero_apply]
      exact h1
    · have h2 : evalPoly (k := k) ρ ((genericMatrix k Γ γ).det) = 1 := by
        rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
          AlgHom.coe_toRingHom, map_evalPoly_genericMatrix]
        exact (ρ γ).2
      show evalPoly (k := k) ρ ((genericMatrix k Γ γ).det - 1) = 0
      rw [map_sub, h2, map_one, sub_self]
  exact hle hp

/-- The `k`-algebra map out of the universal representation ring attached to a representation
`ρ` of `Γ` in `SL₂(B)`: it sends the class of `x (γ, i, j)` to the `(i, j)` entry of `ρ γ`. -/
noncomputable def liftHom : RepRing k Γ →ₐ[k] B :=
  Ideal.Quotient.liftₐ (Ideal.span (repRelations k Γ)) (evalPoly ρ) (evalPoly_eq_zero ρ)

theorem liftHom_mk (p : MvPolynomial (Γ × Fin 2 × Fin 2) k) :
    liftHom ρ (mk k Γ p) = evalPoly ρ p :=
  rfl

/-- The map attached to `ρ` carries the universal matrix of `γ` to `ρ γ`. -/
theorem map_liftHom_univMatrix (γ : Γ) : (univMatrix k Γ γ).map (liftHom ρ) = (ρ γ).1 := by
  ext i j
  rw [Matrix.map_apply, univMatrix, Matrix.map_apply, liftHom_mk,
    ← Matrix.map_apply (f := evalPoly (k := k) ρ), map_evalPoly_genericMatrix]

/-- The map attached to `ρ` carries the trace of the universal matrix of `γ` to the trace of
`ρ γ`. -/
theorem liftHom_trace_univMatrix (γ : Γ) :
    liftHom ρ (univMatrix k Γ γ).trace = (ρ γ).1.trace := by
  rw [← map_liftHom_univMatrix (k := k) ρ γ]
  simp [Matrix.trace]

end lift

section conj

variable (P : Matrix.GeneralLinearGroup (Fin 2) k)

theorem map_inv_mul_map :
    (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * P.1.map (algebraMap k (RepRing k Γ)) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem map_mul_map_inv :
    P.1.map (algebraMap k (RepRing k Γ)) * (P⁻¹).1.map (algebraMap k (RepRing k Γ)) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The universal representation conjugated by `P` in `GL₂(k)`: it sends `γ` to
`P⁻¹ * X(γ) * P`, where `X(γ)` is the universal matrix of `γ` and the entries of `P` and of its
inverse are read in `RepRing k Γ`. -/
noncomputable def conjRep : Γ →* Matrix.SpecialLinearGroup (Fin 2) (RepRing k Γ) where
  toFun γ := ⟨(P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ γ
      * P.1.map (algebraMap k (RepRing k Γ)), by
    rw [Matrix.det_mul, Matrix.det_mul, det_univMatrix, mul_one, ← Matrix.det_mul,
      map_inv_mul_map, Matrix.det_one]⟩
  map_one' := Subtype.ext (by
    show (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ 1
      * P.1.map (algebraMap k (RepRing k Γ)) = 1
    rw [univMatrix_one, mul_one, map_inv_mul_map])
  map_mul' γ δ := Subtype.ext (by
    show (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ (γ * δ)
        * P.1.map (algebraMap k (RepRing k Γ))
      = (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ γ
        * P.1.map (algebraMap k (RepRing k Γ))
        * ((P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ δ
          * P.1.map (algebraMap k (RepRing k Γ)))
    rw [univMatrix_mul]
    calc (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * (univMatrix k Γ γ * univMatrix k Γ δ)
          * P.1.map (algebraMap k (RepRing k Γ))
        = (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ γ * 1
          * (univMatrix k Γ δ * P.1.map (algebraMap k (RepRing k Γ))) := by
          simp only [mul_one, mul_assoc]
      _ = _ := by rw [← map_mul_map_inv k Γ P]; simp only [mul_assoc])

theorem trace_conjRep (γ : Γ) : (conjRep k Γ P γ).1.trace = (univMatrix k Γ γ).trace := by
  show ((P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ γ
    * P.1.map (algebraMap k (RepRing k Γ))).trace = (univMatrix k Γ γ).trace
  rw [Matrix.trace_mul_comm, ← mul_assoc, map_mul_map_inv, one_mul]

/-- The `k`-algebra endomorphism of the universal representation ring attached to `P` in
`GL₂(k)`: it sends the entries of the universal matrix `X(γ)` to those of `P⁻¹ * X(γ) * P`. -/
noncomputable def conjHom : RepRing k Γ →ₐ[k] RepRing k Γ :=
  liftHom (conjRep k Γ P)

theorem conjHom_one : conjHom k Γ 1 = AlgHom.id k (RepRing k Γ) := by
  refine algHom_ext_univMatrix k Γ fun γ => (map_liftHom_univMatrix _ γ).trans ?_
  ext i j
  simp [conjRep]
  rfl

/-- Conjugation fixes the trace of every universal matrix. -/
theorem conjHom_trace_univMatrix (γ : Γ) :
    conjHom k Γ P (univMatrix k Γ γ).trace = (univMatrix k Γ γ).trace :=
  (liftHom_trace_univMatrix (conjRep k Γ _) γ).trans (trace_conjRep k Γ _ γ)

end conj

end RepRing

/-- The universal `SL₂` character ring of `Γ` over `k`: the subalgebra of the universal
representation ring `RepRing k Γ` made of the elements fixed by `RepRing.conjHom k Γ P` for every
`P` in `GL₂(k)`, where `RepRing.conjHom k Γ P` is the `k`-algebra endomorphism that sends the
entries of each universal matrix `X(γ)` to the entries of `P⁻¹ * X(γ) * P`.

See more: sikora-sln-character-varieties-graphs p.4
See more: przytycki-sikora p.29
See more: sikora-character-varieties p.21
Convention: the case of 2 by 2 matrices; the invariants are those of the group `GL₂(k)` of `k`-points, as in the first two sources; over an algebraically closed field these are also the invariants of `SL₂(k)`, the group of the third source. -/
def CharRing : Subalgebra k (RepRing k Γ) where
  carrier := {x | ∀ P : Matrix.GeneralLinearGroup (Fin 2) k, RepRing.conjHom k Γ P x = x}
  mul_mem' hx hy P := by rw [map_mul, hx P, hy P]
  add_mem' hx hy P := by rw [map_add, hx P, hy P]
  algebraMap_mem' r P := AlgHom.commutes _ r

namespace CharRing

/-- The trace of every universal matrix lies in the universal character ring. -/
theorem trace_univMatrix_mem (γ : Γ) : (RepRing.univMatrix k Γ γ).trace ∈ CharRing k Γ :=
  fun P => RepRing.conjHom_trace_univMatrix k Γ P γ

/-- The trace function of `γ` in the universal character ring: the trace of the universal
matrix of `γ`, that is the class of `x (γ, 0, 0) + x (γ, 1, 1)`, which conjugation fixes.

See more: przytycki-sikora p.29
See more: detcherry-kalfagianni-sikora-small-manifolds p.14 -/
noncomputable def tr (γ : Γ) : CharRing k Γ :=
  ⟨(RepRing.univMatrix k Γ γ).trace, trace_univMatrix_mem k Γ γ⟩

end CharRing

end CharacterVariety
