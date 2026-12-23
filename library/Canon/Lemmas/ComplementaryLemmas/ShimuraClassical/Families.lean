import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.AlgebraFamily

/-!
# Families of algebras by extension of scalars

The families `A ⊗ R`, `A ⊗_F (F ⊗ R)` and their matrix algebras, of which the classical groups are
groups of units.
-/

open TensorProduct CategoryTheory

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

namespace AlgebraFamily

/-- The family `R ↦ A ⊗ R`. -/
def tensor (A : Type) [Ring A] [Algebra ℚ A] : AlgebraFamily fun R => A ⊗[ℚ] R where
  map f := (Algebra.TensorProduct.map (AlgHom.id ℚ A) f.hom).toRingHom
  map_id R x := by
    change Algebra.TensorProduct.map (AlgHom.id ℚ A) (AlgHom.id ℚ R) x = x
    rw [Algebra.TensorProduct.map_id]
    rfl
  map_comp f g x := by
    change Algebra.TensorProduct.map (AlgHom.id ℚ A) (g.hom.comp f.hom) x =
      Algebra.TensorProduct.map (AlgHom.id ℚ A) g.hom
        (Algebra.TensorProduct.map (AlgHom.id ℚ A) f.hom x)
    rw [Algebra.TensorProduct.map_id_comp]
    rfl
  scalar R := (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] A ⊗[ℚ] R).toRingHom
  scalar_comm R r x := by
    let := Algebra.TensorProduct.rightAlgebra (R := ℚ) (A := A) (B := R)
    exact Algebra.commutes r x
  map_scalar f r := by
    change Algebra.TensorProduct.map (AlgHom.id ℚ A) f.hom (1 ⊗ₜ r) = 1 ⊗ₜ f.hom r
    rw [Algebra.TensorProduct.map_tmul, map_one]

/-- The maps of the family `A ⊗ R` on a pure tensor. -/
@[simp]
theorem tensor_map_tmul (A : Type) [Ring A] [Algebra ℚ A] {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S)
    (a : A) (r : R) : (tensor A).map f (a ⊗ₜ r) = a ⊗ₜ f.hom r :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- The family `R ↦ A ⊗_F (F ⊗ R)`, on which restriction of scalars from `F` to `ℚ` is built. -/
def restriction (F A : Type) [Field F] [CharZero F] [Ring A] [Algebra F A] :
    AlgebraFamily fun R => A ⊗[F] (F ⊗[ℚ] R) where
  map f := (Algebra.TensorProduct.map (AlgHom.id F A)
    (Algebra.TensorProduct.map (AlgHom.id F F) f.hom)).toRingHom
  map_id R x := by
    change Algebra.TensorProduct.map (AlgHom.id F A)
      (Algebra.TensorProduct.map (AlgHom.id F F) (AlgHom.id ℚ R)) x = x
    have h : Algebra.TensorProduct.map (AlgHom.id F F) (AlgHom.id ℚ R) = AlgHom.id F (F ⊗[ℚ] R) :=
      Algebra.TensorProduct.map_id
    rw [h, Algebra.TensorProduct.map_id]
    rfl
  map_comp f g x := by
    change Algebra.TensorProduct.map (AlgHom.id F A)
      (Algebra.TensorProduct.map (AlgHom.id F F) (g.hom.comp f.hom)) x =
        Algebra.TensorProduct.map (AlgHom.id F A) (Algebra.TensorProduct.map (AlgHom.id F F) g.hom)
          (Algebra.TensorProduct.map (AlgHom.id F A)
            (Algebra.TensorProduct.map (AlgHom.id F F) f.hom) x)
    rw [Algebra.TensorProduct.map_id_comp, Algebra.TensorProduct.map_id_comp]
    rfl
  scalar R := (Algebra.TensorProduct.includeRight : F ⊗[ℚ] R →ₐ[F] A ⊗[F] (F ⊗[ℚ] R)).toRingHom.comp
    (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] F ⊗[ℚ] R).toRingHom
  scalar_comm R r x := by
    let := Algebra.TensorProduct.rightAlgebra (R := F) (A := A) (B := F ⊗[ℚ] R)
    exact Algebra.commutes ((1 : F) ⊗ₜ[ℚ] r) x
  map_scalar f r := by
    change Algebra.TensorProduct.map (AlgHom.id F A)
      (Algebra.TensorProduct.map (AlgHom.id F F) f.hom) (1 ⊗ₜ (1 ⊗ₜ r)) = 1 ⊗ₜ (1 ⊗ₜ f.hom r)
    rw [Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.map_tmul, map_one]

/-- The matrix algebras over a family of algebras. -/
def matrix {M : CommAlgCat.{0} ℚ → Type} [∀ R, Ring (M R)] (𝒜 : AlgebraFamily M) (n : Type)
    [Fintype n] [DecidableEq n] : AlgebraFamily fun R => Matrix n n (M R) where
  map f := (𝒜.map f).mapMatrix
  map_id R x := Matrix.ext fun i j => 𝒜.map_id R _
  map_comp f g x := Matrix.ext fun i j => 𝒜.map_comp f g _
  scalar R := (Matrix.scalar n).comp (𝒜.scalar R)
  scalar_comm R r x := Matrix.scalar_commute _ (fun y => 𝒜.scalar_comm R r y) x
  map_scalar f r := by
    ext i j
    simp [Matrix.diagonal_apply, apply_ite (𝒜.map f), 𝒜.map_scalar]

end AlgebraFamily

end ComplementaryLemmas.ShimuraClassical
