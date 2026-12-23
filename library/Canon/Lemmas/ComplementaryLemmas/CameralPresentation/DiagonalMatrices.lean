import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.ChevalleyQuotient
import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.DiagonalTorus
import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.SymmetricQuotient
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The diagonal matrices in the scheme of `2 × 2` matrices

The diagonal matrices are the fixed points of the diagonal torus, and the normalizer of the torus
permutes the diagonal entries.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj MatrixGroups

namespace ComplementaryLemmas.CameralPresentation

section Monomial

variable {R : Type*} [CommRing R]

/-- An invertible matrix whose only entries are those of the permutation `w`. -/
def IsMonomial (g : GL (Fin 2) R) (w : Equiv.Perm (Fin 2)) : Prop :=
  ∀ i j, w⁻¹ i ≠ j → g i j = 0

/-- A monomial matrix permutes the entries of diagonal matrices. -/
theorem IsMonomial.conj_diagonal {g : GL (Fin 2) R} {w : Equiv.Perm (Fin 2)} (h : IsMonomial g w)
    (x : Fin 2 → R) : conj g (Matrix.diagonal x) = Matrix.diagonal (x ∘ ⇑w⁻¹) := by
  rw [conj_eq_iff]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : w⁻¹ i = j
  · rw [← hij, mul_comm]
    rfl
  · rw [h i j hij, zero_mul, mul_zero]

theorem isMonomial_diagonalGL (t : Fin 2 → Rˣ) : IsMonomial (diagonalGL t) 1 := fun i j h => by
  exact Matrix.diagonal_apply_ne _ (by simpa using h)

/-- The matrix of the permutation `w`. -/
def permutationGL (w : Equiv.Perm (Fin 2)) : GL (Fin 2) R :=
  Matrix.GeneralLinearGroup.mk'' (w⁻¹.permMatrix R) (by
    rw [Matrix.det_permutation]
    exact (Equiv.Perm.sign w⁻¹).isUnit.map (Int.castRingHom R))

theorem isMonomial_permutationGL (w : Equiv.Perm (Fin 2)) :
    IsMonomial (permutationGL (R := R) w) w := fun i j h => by
  change w⁻¹.permMatrix R i j = 0
  exact (PEquiv.toMatrix_apply _ i j).trans (if_neg fun e => h (Option.some_injective _ e))

end Monomial

section Cartan

variable {k : Type u} [CommRing k] {T T' : Over (Spec (.of k))}

/-- The morphism of spectra given by a map of `k`-algebras. -/
def specOverMap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) : specOver k B ⟶ specOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) φ.comp_algebraMap)

theorem comorphism_comp_specOverMap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (φ : A →ₐ[k] B) (f : T ⟶ specOver k B) (a : A) :
    comorphism (f ≫ specOverMap φ) a = comorphism f (φ a) :=
  appTop_comp_specMap f.left φ.toRingHom a

variable (k) in
/-- The scheme of pairs of diagonal entries, over the plane of their sums and products. -/
abbrev cartan : Over (Spec (.of k)) :=
  (Over.map (specOver k (MvPolynomial (Fin 2) k)).hom).obj (symmetricCover k).V

variable (k) in
/-- The scheme of pairs of diagonal entries is an affine plane. -/
def cartanIso : cartan k ≅ specOver k (MvPolynomial (Fin 2) k) :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w (specOverMap (sumProdHom k))).symm)

variable (k) in
/-- The diagonal matrix with given entries. -/
def diagonalMatrices : specOver k (MvPolynomial (Fin 2) k) ⟶ matrices k :=
  ofMatrix (Matrix.diagonal (coords (𝟙 _)))

theorem toMatrix_comp_diagonalMatrices (f : T ⟶ specOver k (MvPolynomial (Fin 2) k)) :
    toMatrix (f ≫ diagonalMatrices k) = Matrix.diagonal (coords f) := by
  have h (i) : coords f i = pullFunctions f (coords (𝟙 _) i) := by
    rw [← coords_comp, Category.comp_id]
  rw [toMatrix_comp, diagonalMatrices, toMatrix_ofMatrix, Matrix.diagonal_map (map_zero _)]
  exact congrArg _ (funext fun i => (h i).symm)

/-- A permutation acts on pairs of diagonal entries. -/
theorem coords_comp_permute (w : Equiv.Perm (Fin 2)) (f : T ⟶ cartan k) :
    coords ((f ≫ (Over.map (specOver k (MvPolynomial (Fin 2) k)).hom).map
      ((symmetricCover k).ρ w)) ≫ (cartanIso k).hom) = coords (f ≫ (cartanIso k).hom) ∘ ⇑w⁻¹ := by
  have h : (Over.map (specOver k (MvPolynomial (Fin 2) k)).hom).map ((symmetricCover k).ρ w) ≫
      (cartanIso k).hom = (cartanIso k).hom ≫ specOverMap (MvPolynomial.rename ⇑w⁻¹) :=
    Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  funext i
  rw [Category.assoc, h, ← Category.assoc, coords, comorphism_comp_specOverMap,
    MvPolynomial.rename_X]
  rfl

variable (k) in
/-- The diagonal matrices in the scheme of matrices. -/
def cartanIncl : cartan k ⟶ matrices k := (cartanIso k).hom ≫ diagonalMatrices k

theorem toMatrix_comp_cartanIncl (f : T ⟶ cartan k) :
    toMatrix (f ≫ cartanIncl k) = Matrix.diagonal (coords (f ≫ (cartanIso k).hom)) := by
  rw [cartanIncl, ← Category.assoc, toMatrix_comp_diagonalMatrices]

/-- A diagonal matrix comes from its diagonal entries. -/
theorem exists_comp_cartanIncl (f : T ⟶ matrices k) (h01 : toMatrix f 0 1 = 0)
    (h10 : toMatrix f 1 0 = 0) : ∃ g, g ≫ cartanIncl k = f := by
  refine ⟨ofCoords ![toMatrix f 0 0, toMatrix f 1 1] ≫ (cartanIso k).inv, toMatrix_injective ?_⟩
  rw [toMatrix_comp_cartanIncl, Category.assoc, Iso.inv_hom_id, Category.comp_id, coords_ofCoords]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10]

theorem cartanIncl_comp_invariants :
    cartanIncl k ≫ invariants k = (cartanIso k).hom ≫ specOverMap (sumProdHom k) := by
  apply coords_injective
  rw [coords_comp_invariants, ← Category.id_comp (cartanIncl k), toMatrix_comp_cartanIncl,
    Category.id_comp]
  funext i
  rw [coords, comorphism_comp_specOverMap]
  fin_cases i <;> simp [sumProdHom, coords]

instance : Mono (cartanIncl k) where
  right_cancellation y z h := by
    rw [← cancel_mono (cartanIso k).hom]
    refine coords_injective (Matrix.diagonal_injective ?_)
    rw [← toMatrix_comp_cartanIncl, ← toMatrix_comp_cartanIncl, h]

instance : IsClosedImmersion (cartanIncl k).left := by
  let a : matrices k ⟶ specOver k (MvPolynomial (Fin 2) k) :=
    ofCoords ![toMatrix (𝟙 _) 0 1, toMatrix (𝟙 _) 1 0]
  let b : matrices k ⟶ specOver k (MvPolynomial (Fin 2) k) := ofCoords 0
  have ha {T : Over (Spec (.of k))} (f : T ⟶ matrices k) :
      coords (f ≫ a) = ![toMatrix f 0 1, toMatrix f 1 0] := by
    have h (i j) : toMatrix f i j = pullFunctions f (toMatrix (𝟙 _) i j) := by
      conv_lhs => rw [← Category.comp_id f, toMatrix_comp]
      rfl
    funext i
    rw [coords_comp, coords_ofCoords, h, h]
    fin_cases i <;> rfl
  have hb {T : Over (Spec (.of k))} (f : T ⟶ matrices k) : coords (f ≫ b) = 0 := by
    funext i
    rw [coords_comp, coords_ofCoords]
    exact map_zero _
  have hs : IsSeparated (specOver k (MvPolynomial (Fin 2) k)).hom :=
    inferInstanceAs (IsSeparated (Spec.map _))
  refine isClosedImmersion_of_equalizes (cartanIncl k) a b (coords_injective ?_) fun f hf => ?_
  · rw [ha, hb, ← Category.id_comp (cartanIncl k), toMatrix_comp_cartanIncl]
    funext i
    fin_cases i <;> simp
  · have h := congrArg coords hf
    rw [ha, hb] at h
    exact exists_comp_cartanIncl f (congrFun h 0) (congrFun h 1)

end Cartan

end ComplementaryLemmas.CameralPresentation
