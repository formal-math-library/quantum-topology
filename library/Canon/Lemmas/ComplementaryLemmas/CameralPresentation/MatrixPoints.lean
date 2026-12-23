import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.Points
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# The group scheme `GL₂` and the scheme of `2 × 2` matrices

Both are affine schemes over `Spec k`, described by their points: a `T`-point of the scheme of
matrices is a `2 × 2` matrix of functions on `T`, and a `T`-point of `GL₂` is an invertible one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj MatrixGroups

namespace ComplementaryLemmas.CameralPresentation

variable {k : Type u} [CommRing k] {T T' : Over (Spec (.of k))}

section Coordinates

variable {σ : Type}

/-- The coordinates of a `T`-point of an affine space. -/
def coords (f : T ⟶ specOver k (MvPolynomial σ k)) (i : σ) : Γ(T.left, ⊤) :=
  comorphism f (MvPolynomial.X i)

theorem coords_injective : Function.Injective (coords (T := T) (k := k) (σ := σ)) := by
  intro f g h
  refine comorphism_injective (MvPolynomial.ringHom_ext (fun a => ?_) (congrFun h))
  exact (comorphism_algebraMap f a).trans (comorphism_algebraMap g a).symm

/-- The `T`-point of an affine space with given coordinates. -/
def ofCoords (v : σ → Γ(T.left, ⊤)) : T ⟶ specOver k (MvPolynomial σ k) :=
  ofComorphism (MvPolynomial.eval₂Hom (scalars T) v)
    (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ a)

@[simp]
theorem coords_ofCoords (v : σ → Γ(T.left, ⊤)) : coords (ofCoords v) = v := by
  funext i
  rw [coords, ofCoords, comorphism_ofComorphism]
  exact MvPolynomial.eval₂Hom_X' _ _ i

theorem coords_comp (t : T' ⟶ T) (f : T ⟶ specOver k (MvPolynomial σ k)) (i : σ) :
    coords (t ≫ f) i = pullFunctions t (coords f i) :=
  congrArg (fun φ => φ (MvPolynomial.X i)) (comorphism_comp t f)

end Coordinates

section Matrices

variable (k) in
/-- The scheme of `2 × 2` matrices over `Spec k`. -/
def matrices : Over (Spec (.of k)) :=
  specOver k (MvPolynomial (Fin 2 × Fin 2) k)

/-- The matrix of functions of a `T`-point of the scheme of matrices. -/
def toMatrix (f : T ⟶ matrices k) : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤) :=
  .of fun i j => coords f (i, j)

theorem toMatrix_injective : Function.Injective (toMatrix (T := T) (k := k)) := fun _ _ h =>
  coords_injective (funext fun p => congrFun (congrFun h p.1) p.2)

/-- The `T`-point of the scheme of matrices given by a matrix of functions. -/
def ofMatrix (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) : T ⟶ matrices k :=
  ofCoords fun p => m p.1 p.2

@[simp]
theorem toMatrix_ofMatrix (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    toMatrix (ofMatrix m) = m := by
  rw [toMatrix, ofMatrix, coords_ofCoords]
  rfl

theorem toMatrix_comp (t : T' ⟶ T) (f : T ⟶ matrices k) :
    toMatrix (t ≫ f) = (toMatrix f).map (pullFunctions t) := by
  ext i j
  exact coords_comp t f (i, j)

end Matrices

section GeneralLinear

variable (k) in
/-- The determinant of the general matrix, in `k[a, b, c, d]`. -/
abbrev genericDet : MvPolynomial (Fin 2 × Fin 2) k :=
  (Matrix.mvPolynomialX (Fin 2) (Fin 2) k).det

variable (k) in
/-- The scheme `GL₂` over `Spec k`: the spectrum of `k[a, b, c, d]` with the determinant
inverted. -/
def generalLinear : Over (Spec (.of k)) :=
  specOver k (Localization.Away (genericDet k))

/-- The ring map from polynomials to functions given by a `T`-point of `GL₂`. -/
def generalLinearHom (f : T ⟶ generalLinear k) : MvPolynomial (Fin 2 × Fin 2) k →+* Γ(T.left, ⊤) :=
  (comorphism (R := Localization.Away (genericDet k)) f).comp (algebraMap _ _)

/-- The invertible matrix of functions of a `T`-point of `GL₂`. -/
def toGL (f : T ⟶ generalLinear k) : GL (Fin 2) Γ(T.left, ⊤) :=
  Matrix.GeneralLinearGroup.mk'' ((Matrix.mvPolynomialX (Fin 2) (Fin 2) k).map (generalLinearHom f))
    (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (IsLocalization.Away.algebraMap_isUnit (genericDet k)).map (comorphism f))

theorem toGL_apply (f : T ⟶ generalLinear k) (i j : Fin 2) :
    toGL f i j = generalLinearHom f (MvPolynomial.X (i, j)) := rfl

theorem toGL_injective : Function.Injective (toGL (T := T) (k := k)) := by
  intro f g h
  refine comorphism_injective (R := Localization.Away (genericDet k))
    (IsLocalization.ringHom_ext (.powers (genericDet k))
      (MvPolynomial.ringHom_ext (fun a => ?_) fun p => ?_))
  · exact (comorphism_algebraMap (R := Localization.Away (genericDet k)) f a).trans
      (comorphism_algebraMap (R := Localization.Away (genericDet k)) g a).symm
  · exact congrArg (fun m : GL (Fin 2) Γ(T.left, ⊤) => m p.1 p.2) h

/-- The polynomial functions on `T` given by an invertible matrix. -/
def matrixHom (g : GL (Fin 2) Γ(T.left, ⊤)) : MvPolynomial (Fin 2 × Fin 2) k →+* Γ(T.left, ⊤) :=
  MvPolynomial.eval₂Hom (scalars T) fun p => g p.1 p.2

theorem isUnit_matrixHom (g : GL (Fin 2) Γ(T.left, ⊤)) : IsUnit (matrixHom g (genericDet k)) := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have : (Matrix.mvPolynomialX (Fin 2) (Fin 2) k).map (matrixHom g) = g := by
    ext i j
    exact MvPolynomial.eval₂Hom_X' _ _ (i, j)
  rw [this]
  exact (Matrix.GeneralLinearGroup.det g).isUnit

/-- The `T`-point of `GL₂` given by an invertible matrix of functions. -/
def ofGL (g : GL (Fin 2) Γ(T.left, ⊤)) : T ⟶ generalLinear k :=
  ofComorphism (R := Localization.Away (genericDet k))
    (IsLocalization.Away.lift (genericDet k) (isUnit_matrixHom g)) (RingHom.ext fun a => by
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2 × Fin 2) k),
        IsLocalization.Away.lift_eq]
      exact MvPolynomial.eval₂Hom_C _ _ a)

@[simp]
theorem toGL_ofGL (g : GL (Fin 2) Γ(T.left, ⊤)) : toGL (k := k) (ofGL g) = g := by
  ext i j
  rw [toGL_apply, generalLinearHom, ofGL, comorphism_ofComorphism, RingHom.comp_apply,
    IsLocalization.Away.lift_eq]
  exact MvPolynomial.eval₂Hom_X' _ _ (i, j)

theorem toGL_comp (t : T' ⟶ T) (f : T ⟶ generalLinear k) :
    toGL (t ≫ f) = Matrix.GeneralLinearGroup.map (pullFunctions t) (toGL f) := by
  ext i j
  exact congrArg
    (fun φ => φ (algebraMap (MvPolynomial (Fin 2 × Fin 2) k) _ (MvPolynomial.X (i, j))))
    (comorphism_comp (R := Localization.Away (genericDet k)) t f)

variable (k) in
/-- The functor of points of `GL₂`. -/
def generalLinearFunctor : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (GL (Fin 2) Γ(T.unop.left, ⊤))
  map t := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (pullFunctions t.unop))
  map_id _ := rfl
  map_comp s t := GrpCat.hom_ext <| MonoidHom.ext fun g => by
    ext i j
    exact congrArg (fun φ => φ (g i j)) (pullFunctions_comp t.unop s.unop)

variable (k) in
/-- `GL₂` represents its functor of points. -/
def generalLinearRepresentable :
    (generalLinearFunctor k ⋙ forget GrpCat).RepresentableBy (generalLinear k) where
  homEquiv := ⟨toGL, ofGL, fun _ => toGL_injective (toGL_ofGL _), toGL_ofGL⟩
  homEquiv_comp t f := toGL_comp t f

instance : GrpObj (generalLinear k) :=
  GrpObj.ofRepresentableBy _ (generalLinearFunctor k) (generalLinearRepresentable k)

theorem toGL_mul (f g : T ⟶ generalLinear k) : toGL (f * g) = toGL f * toGL g :=
  ((yonedaGrpObjIsoOfRepresentableBy _ (generalLinearFunctor k)
    (generalLinearRepresentable k)).hom.app (.op T)).hom.map_mul f g

theorem toGL_one : toGL (1 : T ⟶ generalLinear k) = 1 :=
  ((yonedaGrpObjIsoOfRepresentableBy _ (generalLinearFunctor k)
    (generalLinearRepresentable k)).hom.app (.op T)).hom.map_one

theorem toGL_inv (f : T ⟶ generalLinear k) : toGL f⁻¹ = (toGL f)⁻¹ :=
  ((yonedaGrpObjIsoOfRepresentableBy _ (generalLinearFunctor k)
    (generalLinearRepresentable k)).hom.app (.op T)).hom.map_inv f

end GeneralLinear

end ComplementaryLemmas.CameralPresentation
