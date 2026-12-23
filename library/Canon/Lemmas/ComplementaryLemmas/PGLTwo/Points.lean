/-
The points of `PGL₂`.
-/
import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Canon.Lemmas.ComplementaryLemmas.PGLTwo.Split
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# The points of `PGL₂`

* `ComplementaryLemmas.PGLTwo.ofPGL`: over a local ring, in particular over a field, the points of the
  affine group `PGL₂` are the invertible matrices modulo scalars.
* `ComplementaryLemmas.PGLTwo.baseChange`: the points do not depend on the ring of coefficients.
-/

noncomputable section

namespace ComplementaryLemmas.PGLTwo

open Matrix HopfAlgebra WithConv CategoryTheory MatrixGroups

section Matrices

variable (k : Type) [CommRing k] {R : Type} [CommRing R] [Algebra k R]

/-- The matrix `(g ⊗ g) / det g`. -/
def glSquare : GL (Fin 2) R →* Matrix Pair Pair R where
  toFun g := square g.val (g.det⁻¹ : Rˣ)
  map_one' := by
    rw [map_one, inv_one]
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [square_apply]
  map_mul' g h := by rw [square_mul, map_mul, mul_inv, Units.val_mul, Units.val_mul]

/-- It satisfies the equations of `PGL₂`. -/
theorem isSquare_glSquare (g : GL (Fin 2) R) : IsSquare (glSquare g) :=
  isSquare_square (Units.mul_inv g.det)

/-- Scalar matrices give the identity matrix. -/
theorem glSquare_scalar (u : Rˣ) : glSquare (GeneralLinearGroup.scalar (Fin 2) u) = 1 := by
  have h : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
  have h' : (u : R) * u * ↑u⁻¹ ^ 2 = 1 := by linear_combination (u * ↑u⁻¹ + 1 : R) * h
  ext ⟨i, k⟩ ⟨j, l⟩
  change square (GeneralLinearGroup.scalar (Fin 2) u).val _ (i, k) (j, l) = _
  rw [square_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [h']

/-- Only scalar matrices give the identity matrix. -/
theorem exists_scalar_of_glSquare_eq_one {g : GL (Fin 2) R} (h : glSquare g = 1) :
    ∃ u : Rˣ, GeneralLinearGroup.scalar (Fin 2) u = g := by
  have e (i m j l : Fin 2) : g i j * g m l * (g.det⁻¹ : Rˣ) = if (i, m) = (j, l) then 1 else 0 := by
    rw [← Matrix.one_apply, ← h]
    rfl
  have hd : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * (g.det⁻¹ : Rˣ) = 1 := by
    rw [← Matrix.det_fin_two]
    exact Units.mul_inv g.det
  generalize ((g.det⁻¹ : Rˣ) : R) = d at *
  have h₀ := e 0 0 0 0
  have h₁ := e 0 1 0 1
  have h₂ := e 0 0 0 1
  have h₃ := e 0 0 1 1
  have h₄ := e 1 0 0 0
  have h₅ := e 1 1 0 0
  simp at h₀ h₁ h₂ h₃ h₄ h₅
  refine ⟨⟨g 0 0, g 0 0 * d, by linear_combination h₀, by linear_combination h₀⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination g 0 1 * hd - g 1 1 * h₂ + g 1 0 * h₃
  · linear_combination g 1 0 * hd - g 1 1 * h₄ + g 0 1 * h₅
  · linear_combination g 1 1 * h₀ - g 0 0 * h₁

/-- Two invertible matrices give the same matrix only if they differ by a scalar. -/
theorem exists_mul_scalar_of_glSquare_eq {g h : GL (Fin 2) R} (e : glSquare g = glSquare h) :
    ∃ u : Rˣ, g * GeneralLinearGroup.scalar (Fin 2) u = h := by
  obtain ⟨u, hu⟩ := exists_scalar_of_glSquare_eq_one (g := g⁻¹ * h) (by
    rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one])
  exact ⟨u, by rw [hu, mul_inv_cancel_left]⟩

/-- Maps of rings act on the entries. -/
theorem glSquare_map {S : Type} [CommRing S] (φ : R →+* S) (g : GL (Fin 2) R) :
    glSquare (GeneralLinearGroup.map φ g) = (glSquare g).map φ := by
  ext ⟨i, m⟩ ⟨j, l⟩
  change φ (g i j) * φ (g m l) * ((GeneralLinearGroup.map φ g).det⁻¹ : Sˣ) =
    φ (g i j * g m l * (g.det⁻¹ : Rˣ))
  rw [map_mul, map_mul, GeneralLinearGroup.map_det]
  rfl

/-- Over a local ring every matrix that satisfies the equations is `(g ⊗ g) / det g`. -/
theorem IsSquare.exists_glSquare [IsLocalRing R] {N : Matrix Pair Pair R} (hN : IsSquare N) :
    ∃ g : GL (Fin 2) R, glSquare g = N := by
  have h : ∃ j, IsUnit (N (0, 0) (j, j)) := by
    have hs : IsUnit (N (0, 1) (0, 1) + -N (0, 1) (1, 0)) := by
      rw [← sub_eq_add_neg, hN.det]
      exact isUnit_one
    obtain h | h := IsLocalRing.isUnit_or_isUnit_of_isUnit_add hs
    · refine ⟨0, isUnit_of_mul_isUnit_left (y := N (1, 1) (1, 1)) ?_⟩
      rw [← hN.exchange]
      exact h.mul h
    · refine ⟨1, isUnit_of_mul_isUnit_left (y := N (1, 1) (0, 0)) ?_⟩
      rw [← hN.exchange]
      exact ((IsUnit.neg_iff _).1 h).mul ((IsUnit.neg_iff _).1 h)
  obtain ⟨j, hj⟩ := h
  have hd : IsUnit (Matrix.of fun k l => N (0, k) (j, l)).det := by rwa [hN.det_block]
  have e : N (0, 0) (j, j) * ((GeneralLinearGroup.mk'' _ hd).det⁻¹ : Rˣ) = 1 := by
    rw [← hN.det_block]
    exact Units.mul_inv (GeneralLinearGroup.mk'' _ hd).det
  exact ⟨GeneralLinearGroup.mk'' _ hd, (hN.eq_square 0 j e).symm⟩

/-- The point of `PGL₂` that an invertible matrix defines. -/
def ofGL : GL (Fin 2) R →* Points k (Coord k) R where
  toFun g := ofMat k (glSquare g) (isSquare_glSquare g)
  map_one' := ptMat_injective R (by simp only [ptMat_ofMat, map_one])
  map_mul' g h := ptMat_injective R (by simp only [ptMat_ofMat, map_mul])

/-- The matrix of the point of an invertible matrix. -/
theorem ptMat_ofGL (g : GL (Fin 2) R) : ptMat R (ofGL k g) = glSquare g :=
  ptMat_ofMat R _ (isSquare_glSquare g)

/-- Over a local ring, in particular over a field, the points of `PGL₂` are the invertible matrices
modulo scalars. -/
def ofPGL [IsLocalRing R] : PGL(2, R) ≃* Points k (Coord k) R :=
  MulEquiv.ofBijective (ProjGenLinGroup.lift (ofGL k) (MonoidHom.ext fun u => ptMat_injective R
      ((ptMat_ofGL k _).trans ((glSquare_scalar u).trans (map_one (ptMat R)).symm))))
    ⟨(injective_iff_map_eq_one _).2 fun g => by
      induction g using ProjGenLinGroup.induction_on with | mk g =>
      intro h
      obtain ⟨u, rfl⟩ := exists_scalar_of_glSquare_eq_one
        ((ptMat_ofGL k g).symm.trans ((congrArg (ptMat R) h).trans (map_one (ptMat R))))
      exact ProjGenLinGroup.mk_scalar u,
    fun x => by
      obtain ⟨g, hg⟩ := (isSquare_ptMat R x).exists_glSquare
      exact ⟨ProjGenLinGroup.mk g, ptMat_injective R ((ptMat_ofGL k g).trans hg)⟩⟩

/-- The point of the class of a matrix. -/
theorem ofPGL_mk [IsLocalRing R] (g : GL (Fin 2) R) :
    ofPGL k (ProjGenLinGroup.mk g) = ofGL k g := rfl

/-- Maps of rings act on the entries. -/
theorem pointsMap_ofGL {S : Type} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (g : GL (Fin 2) R) :
    pointsMap k (Coord k) φ (ofGL k g) =
      ofGL k (GeneralLinearGroup.map (φ : R →+* S) g) := by
  apply ptMat_injective
  rw [ptMat_pointsMap, ptMat_ofGL, ptMat_ofGL, glSquare_map]
  rfl

/-- The invertible matrix `diag(z, 1)`. -/
def diagonal : Rˣ →* GL (Fin 2) R where
  toFun z := ⟨!![(z : R), 0; 0, 1], !![(↑z⁻¹ : R), 0; 0, 1], by
    simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The determinant of `diag(z, 1)`. -/
theorem det_diagonal (z : Rˣ) : (diagonal z).det = z :=
  Units.ext (by simp [diagonal, Matrix.det_fin_two_of])

/-- The cocharacter `y` takes `z` to `diag(z ^ y, 1)`. -/
theorem torusPoint_cocharacterPoint (y : ℤ) (z : Rˣ) :
    torusPoint (torusAlg k) (cocharacterPoint (rootDatum.toLinearMap.flip y) z) =
      ofGL k (diagonal (z ^ y)) := by
  have e (n : ℤ) : cocharacterPoint (rootDatum.toLinearMap.flip y) z (Multiplicative.ofAdd n) =
      ((z ^ (y * n) : Rˣ) : R) := rfl
  apply ptMat_injective
  rw [ptMat_ofGL, ptMat_torus, e, e, mul_one, mul_neg_one]
  refine congrArg₂ square rfl ?_
  rw [det_diagonal, _root_.zpow_neg]

end Matrices

section BaseChange

variable (k l : Type) [CommRing k] [CommRing l] (R : Type) [CommRing R] [Algebra k R] [Algebra l R]

/-- The points of `PGL₂` are the same over any ring of coefficients. -/
def baseChange : Points k (Coord k) R ≃* Points l (Coord l) R where
  toFun x := ofMat l (ptMat R x) (isSquare_ptMat R x)
  invFun x := ofMat k (ptMat R x) (isSquare_ptMat R x)
  left_inv x := ptMat_injective R (by simp only [ptMat_ofMat])
  right_inv x := ptMat_injective R (by simp only [ptMat_ofMat])
  map_mul' x y := ptMat_injective R (by simp only [ptMat_ofMat, map_mul])

/-- The matrix of a point does not change. -/
theorem ptMat_baseChange (x : Points k (Coord k) R) : ptMat R (baseChange k l R x) = ptMat R x :=
  ptMat_ofMat R _ (isSquare_ptMat R x)

variable {R} in
/-- The point of an invertible matrix does not change. -/
theorem baseChange_ofGL (g : GL (Fin 2) R) : baseChange k l R (ofGL k g) = ofGL l g :=
  ptMat_injective R (by rw [ptMat_baseChange, ptMat_ofGL, ptMat_ofGL])

/-- The identification is natural. -/
theorem baseChange_pointsMap {S : Type} [CommRing S] [Algebra k S] [Algebra l S] (φ : R →ₐ[k] S)
    (ψ : R →ₐ[l] S) (h : ∀ x, φ x = ψ x) (x : Points k (Coord k) R) :
    baseChange k l S (pointsMap k (Coord k) φ x) = pointsMap l (Coord l) ψ (baseChange k l R x) :=
  ptMat_injective S (by
    rw [ptMat_baseChange, ptMat_pointsMap, ptMat_pointsMap, ptMat_baseChange]
    exact congrArg (ptMat R x).map (funext h))

end BaseChange

/-- The group functor of a Hopf algebra is an affine group. -/
def corepresentableBy (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    (convPointsFunctor k H ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k H) where
  homEquiv :=
    { toFun f := Points.ofAlgHom k H f.hom
      invFun x := CommAlgCat.ofHom x.val.ofConv
      left_inv _ := rfl
      right_inv _ := Units.ext rfl }
  homEquiv_comp _ _ := Units.ext rfl

end ComplementaryLemmas.PGLTwo
