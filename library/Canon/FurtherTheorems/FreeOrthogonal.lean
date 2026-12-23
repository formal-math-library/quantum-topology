import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Intertwiner
import Canon.QuantumGroup.Corepresentation
import Canon.QuantumGroup.Woronowicz

/-!
# Monoidal equivalence and isomorphism of compact quantum groups

A compact quantum group `(A, Δ)` need not have a finite-dimensional corepresentation that generates
it.  Its finite-dimensional unitary corepresentations form a `ℂ`-linear monoidal dagger category all
the same, and two compact quantum groups are compared through these categories or through their
Hopf `*`-algebras of matrix coefficients.  For compact matrix quantum groups these notions are
`UnitaryCorep`, `CompactMatrixQuantumGroup.IsMonoidallyEquivalent` and
`CompactMatrixQuantumGroup.IsIsomorphic`.

## Main definitions

* `FdCorep Δ`: the category of finite-dimensional unitary corepresentations of `(A, Δ)`.
* `IsMonoidallyEquivalent Δ Δ'`: unitary monoidal equivalence of these categories.
* `IsIsomorphic Δ Δ'`: isomorphism of the Hopf `*`-algebras of matrix coefficients.
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix CompactMatrixQuantumGroup

universe u v

namespace FurtherTheorems.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A]

/-- A finite-dimensional unitary corepresentation of `(A, Δ)`: a unitary matrix `v` over `A` with
`Δ v_ij = ∑ k, v_ik ⊗ v_kj`.

See more: bdv-ergodic-coactions-with p.5
Convention: a finite-dimensional Hilbert space is taken with an orthonormal basis; dimension 0 is allowed. -/
structure FdCorep (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) where
  /-- The dimension. -/
  dim : ℕ
  /-- The matrix of coefficients. -/
  mat : Matrix (Fin dim) (Fin dim) A
  /-- It is a unitary corepresentation. -/
  isUnitaryCorepMatrix : IsUnitaryCorepMatrix Δ mat

namespace FdCorep

variable {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- Morphisms from `v` to `w` are the intertwiners, the complex matrices `T` with `T v = w T`. -/
instance : Category (FdCorep Δ) where
  Hom V W := FreeOrth.intertwiners V.mat W.mat
  id V := ⟨1, FreeOrth.one_mem_intertwiners V.mat⟩
  comp f g := ⟨g.1 * f.1, FreeOrth.mul_mem_intertwiners g.2 f.2⟩
  id_comp _ := Subtype.ext (Matrix.mul_one _)
  comp_id _ := Subtype.ext (Matrix.one_mul _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _).symm

instance : Preadditive (FdCorep Δ) where
  homGroup V W := inferInstanceAs (AddCommGroup (FreeOrth.intertwiners V.mat W.mat))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul _ _ _)

instance : Linear ℂ (FdCorep Δ) where
  homModule V W := inferInstanceAs (Module ℂ (FreeOrth.intertwiners V.mat W.mat))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

/-- The dagger is the conjugate transpose. -/
instance : TensorCat.DaggerCategory (FdCorep Δ) where
  dagger {V W} :=
    { toFun := fun f => ⟨f.1.conjTranspose, FreeOrth.conjTranspose_mem_intertwiners
        V.isUnitaryCorepMatrix.mem_unitary W.isUnitaryCorepMatrix.mem_unitary f.2⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.conjTranspose_add _ _)
      map_smul' := fun _ _ => Subtype.ext (Matrix.conjTranspose_smul _ _) }
  dagger_comp _ _ := Subtype.ext (Matrix.conjTranspose_mul _ _)
  dagger_dagger _ := Subtype.ext (Matrix.conjTranspose_conjTranspose _)

theorem isUnitaryCorepMatrix_finKron {a b : ℕ} {v : Matrix (Fin a) (Fin a) A}
    {w : Matrix (Fin b) (Fin b) A} (hv : IsUnitaryCorepMatrix Δ v)
    (hw : IsUnitaryCorepMatrix Δ w) : IsUnitaryCorepMatrix Δ (finKron v w) where
  mem_unitary := UnitaryCorep.finKron_mem_unitary hv.mem_unitary hw.mem_unitary
  comul_apply p q := by
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [finKron_apply, map_mul, hv.comul_apply, hw.comul_apply, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
    exact Finset.sum_congr rfl fun r _ => by
      rw [finKron_apply, finKron_apply, CStarMinTensor.tmul_mul_tmul]

/-- The tensor product `v ⊗ w`, with entries `(v ⊗ w)_(i,k),(j,l) = v_ij w_kl`.

See more: bdv-ergodic-coactions-with p.5
Convention: the pairs of indices are numbered row-major. -/
def tensor (V W : FdCorep Δ) : FdCorep Δ where
  dim := V.dim * W.dim
  mat := finKron V.mat W.mat
  isUnitaryCorepMatrix :=
    isUnitaryCorepMatrix_finKron V.isUnitaryCorepMatrix W.isUnitaryCorepMatrix

/-- The trivial corepresentation `1`, of dimension one. -/
def trivial (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) : FdCorep Δ where
  dim := 1
  mat := 1
  isUnitaryCorepMatrix := ⟨one_mem _, fun i j => by
    rw [Subsingleton.elim i j, Fintype.sum_subsingleton _ j]
    simp [CStarMinTensor.tmul_one_one]⟩

theorem finKron_mem_intertwiners {V V' W W' : FdCorep Δ} (f : V ⟶ V') (g : W ⟶ W') :
    finKron f.1 g.1 ∈ FreeOrth.intertwiners (V.tensor W).mat (V'.tensor W').mat :=
  FreeOrth.submatrix_mem_intertwiners finProdFinEquiv.symm finProdFinEquiv.symm
    (FreeOrth.kronecker_mem_intertwiners f.2 g.2)

/-- The isomorphism of two corepresentations whose matrices agree after the dimensions are
identified. -/
def castIso {V W : FdCorep Δ} (h : V.dim = W.dim)
    (hm : V.mat = W.mat.submatrix (Fin.cast h) (Fin.cast h)) : V ≅ W where
  hom := ⟨castMat h, by
    rw [FreeOrth.mem_intertwiners, FreeOrth.scalarMat, castMat_map]
    exact castMat_mul_eq_mul_castMat h h _ _ hm⟩
  inv := ⟨castMat h.symm, by
    rw [FreeOrth.mem_intertwiners, FreeOrth.scalarMat, castMat_map]
    exact castMat_mul_eq_mul_castMat h.symm h.symm _ _ (by
      rw [hm, Matrix.submatrix_submatrix]
      ext i j
      simp)⟩
  hom_inv_id := Subtype.ext ((castMat_mul_castMat h h.symm).trans castMat_rfl)
  inv_hom_id := Subtype.ext ((castMat_mul_castMat h.symm h).trans castMat_rfl)

instance : MonoidalCategoryStruct (FdCorep Δ) where
  tensorObj := tensor
  tensorHom f g := ⟨finKron f.1 g.1, finKron_mem_intertwiners f g⟩
  whiskerLeft V _ _ f := ⟨finKron (𝟙 V : V ⟶ V).1 f.1, finKron_mem_intertwiners (𝟙 V) f⟩
  whiskerRight f V := ⟨finKron f.1 (𝟙 V : V ⟶ V).1, finKron_mem_intertwiners f (𝟙 V)⟩
  tensorUnit := trivial Δ
  associator U V W := castIso (mul_assoc U.dim V.dim W.dim) (finKron_assoc _ _ _)
  leftUnitor V := castIso (one_mul V.dim) (one_finKron _)
  rightUnitor V := castIso (mul_one V.dim) (finKron_one _)

theorem castMat_pentagon (a b c d : ℕ) :
    finKron 1 (castMat (R := ℂ) (mul_assoc b c d)) * castMat (mul_assoc a (b * c) d) *
        finKron (castMat (mul_assoc a b c)) 1 =
      castMat (mul_assoc a b (c * d)) * castMat (mul_assoc (a * b) c d) := by
  rw [← castMat_rfl, ← castMat_rfl, castMat_finKron_castMat, castMat_finKron_castMat,
    castMat_mul_castMat, castMat_mul_castMat, castMat_mul_castMat]

theorem castMat_triangle (a b : ℕ) :
    finKron 1 (castMat (R := ℂ) (one_mul b)) * castMat (mul_assoc a 1 b) =
      finKron (castMat (mul_one a)) 1 := by
  rw [← castMat_rfl, ← castMat_rfl, castMat_finKron_castMat, castMat_finKron_castMat,
    castMat_mul_castMat]

instance : MonoidalCategory (FdCorep Δ) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun V W => Subtype.ext finKron_one_one)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => Subtype.ext
      (finKron_mul_finKron _ _ _ _ fun _ _ _ _ => Commute.all _ _))
    (associator_naturality := fun f₁ f₂ f₃ => Subtype.ext
      (castMat_mul_eq_mul_castMat _ _ _ _ (finKron_assoc _ _ _)))
    (leftUnitor_naturality := fun f => Subtype.ext
      (castMat_mul_eq_mul_castMat _ _ _ _ (one_finKron _)))
    (rightUnitor_naturality := fun f => Subtype.ext
      (castMat_mul_eq_mul_castMat _ _ _ _ (finKron_one _)))
    (pentagon := fun U V W X => Subtype.ext (castMat_pentagon U.dim V.dim W.dim X.dim))
    (triangle := fun V W => Subtype.ext (castMat_triangle V.dim W.dim))

end FdCorep

variable {B : Type v} [CStarAlgebra B]

/-- `(A, Δ)` and `(B, Δ')` are monoidally equivalent when their categories of finite-dimensional
unitary corepresentations are equivalent as C*-tensor categories: by a `ℂ`-linear functor that
preserves adjoints, with unitary tensor structure isomorphisms.

See more: bdv-ergodic-coactions-with p.10
Convention: the source's bijection of irreducibles with linear bijections of intertwiner spaces is given in its equivalent categorical form, as every finite-dimensional corepresentation is a sum of irreducible ones. -/
def IsMonoidallyEquivalent (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (Δ' : B →⋆ₐ[ℂ] CStarMinTensor B B) : Prop :=
  ∃ (F : FdCorep Δ ⥤ FdCorep Δ') (_ : F.Monoidal) (_ : F.Additive),
    F.Linear ℂ ∧ F.IsEquivalence ∧ TensorCat.IsUnitaryMonoidalFunctor F

/-- `(A, Δ)` and `(B, Δ')` are isomorphic compact quantum groups: the `*`-algebras generated by
their matrix coefficients, which are their Hopf `*`-algebras, are isomorphic. That is, a bijective
`*`-algebra map `φ` between them sends `Δ a = ∑ i, b_i ⊗ c_i` to `Δ' (φ a) = ∑ i, φ b_i ⊗ φ c_i`.

See more: bdv-ergodic-coactions-with p.8
See more: bdv-ergodic-coactions-with p.6
Convention: a compact quantum group and its universal and reduced companions, which have the same Hopf *-algebra of coefficients, count as one quantum group, so φ need not extend to the C*-algebras. -/
def IsIsomorphic (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (Δ' : B →⋆ₐ[ℂ] CStarMinTensor B B) : Prop :=
  ∃ φ : StarAlgebra.adjoin ℂ (matrixCoefficients Δ : Set A) ≃⋆ₐ[ℂ]
      StarAlgebra.adjoin ℂ (matrixCoefficients Δ' : Set B),
    ∀ (a : StarAlgebra.adjoin ℂ (matrixCoefficients Δ : Set A)) (k : ℕ)
      (b c : Fin k → StarAlgebra.adjoin ℂ (matrixCoefficients Δ : Set A)),
      Δ a = ∑ i, CStarMinTensor.tmul (b i : A) (c i : A) →
        Δ' (φ a) = ∑ i, CStarMinTensor.tmul (φ (b i) : B) (φ (c i) : B)

end FurtherTheorems.CompactQuantumGroup
