/-
The general linear group of a free module of finite rank as an affine group scheme.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.Lemmas.AffineGroupScheme.Examples
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The general linear group of a free module of finite rank

Let `k` be a commutative ring and `V` a `k`-module with a basis `b` indexed by `Fin n`. For a
commutative `k`-algebra `R` the elements `1 ⊗ b i` form a basis of `R ⊗ V` over `R`, and the
matrix of an automorphism in this basis identifies `Aut_R (R ⊗ V)` with the group of invertible
`n × n` matrices over `R`. The identification commutes with base change along a map `R → S` of
`k`-algebras, which acts on matrices entry by entry.

The invertible `n × n` matrices over `R` are the `k`-algebra maps to `R` from the quotient of
the polynomial ring in the entries of two matrices `X` and `Y` by the entries of `XY - 1` and
`YX - 1`. Hence this quotient corepresents the general linear group of `V`
(`Module.GeneralLinearBasis.corep`), and the general linear group of every free module of finite
rank is an affine group scheme (`Module.GeneralLinearBasis.isCorepresentable`).

The homotheties of ratio `u ^ n` form a morphism from the multiplicative group to the general
linear group, its action of weight `n` on `V` (`Module.GeneralLinearBasis.weightHom`).
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Module.GeneralLinearBasis

variable {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Module.Basis (Fin n) k V)

/-- The matrix, in the basis `1 ⊗ b i`, of an automorphism of `R ⊗ V`: a group isomorphism from
`Aut_R (R ⊗ V)` to the invertible `n × n` matrices over `R`. -/
def matEquiv (R : Type u) [CommRing R] [Algebra k R] :
    (Module.End R (R ⊗[k] V))ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.mapEquiv (LinearMap.toMatrixAlgEquiv (b.baseChange R)).toRingEquiv.toMulEquiv

/-- The `(i, j)` entry of the matrix of `g` is the `i`-th coordinate of `g (1 ⊗ b j)`. -/
theorem matEquiv_apply (R : Type u) [CommRing R] [Algebra k R]
    (g : (Module.End R (R ⊗[k] V))ˣ) (i j : Fin n) :
    ((matEquiv b R g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j =
      (b.baseChange R).repr ((g : Module.End R _) ((1 : R) ⊗ₜ b j)) i := by
  change LinearMap.toMatrixAlgEquiv (b.baseChange R) (g : Module.End R _) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, Module.Basis.baseChange_apply]

/-- The coordinates of `(φ ⊗ 1) w` are the images under `φ` of the coordinates of `w`. -/
theorem repr_rTensor {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (w : R ⊗[k] V) (i : Fin n) :
    (b.baseChange S).repr (φ.toLinearMap.rTensor V w) i = φ ((b.baseChange R).repr w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    rw [LinearMap.rTensor_tmul, Module.Basis.baseChange_repr_tmul,
      Module.Basis.baseChange_repr_tmul, AlgHom.toLinearMap_apply, map_smul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- Base change of an automorphism along `φ` applies `φ` to the entries of its matrix. -/
theorem matEquiv_map {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (g : (Module.End R (R ⊗[k] V))ˣ) :
    matEquiv b S (Units.map (Module.End.baseChangeAlgHom φ) g) =
      Units.map (φ.toRingHom.mapMatrix : Matrix (Fin n) (Fin n) R →+* _).toMonoidHom
        (matEquiv b R g) := by
  apply Units.ext
  ext i j
  rw [matEquiv_apply]
  change _ = φ (((matEquiv b R g : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R) i j)
  rw [matEquiv_apply, ← repr_rTensor]
  simp [Module.End.baseChangeAlgHom]

variable (k n)

/-- The polynomial ring in the entries `x_{ij}` (`false`) and `y_{ij}` (`true`) of two
matrices. -/
abbrev EntryPoly : Type u := MvPolynomial (Bool × Fin n × Fin n) k

/-- The matrices `X = (x_{ij})` (for `false`) and `Y = (y_{ij})` (for `true`) of
indeterminates. -/
def genericMat (c : Bool) : Matrix (Fin n) (Fin n) (EntryPoly k n) :=
  Matrix.of fun i j => MvPolynomial.X (c, i, j)

/-- The entries of `XY - 1` and of `YX - 1`. -/
def relations : Set (EntryPoly k n) :=
  Set.range (fun ij : Fin n × Fin n =>
    (genericMat k n false * genericMat k n true - 1) ij.1 ij.2) ∪
  Set.range (fun ij : Fin n × Fin n =>
    (genericMat k n true * genericMat k n false - 1) ij.1 ij.2)

/-- The coordinate ring `k[x_{ij}, y_{ij}] / (XY - 1, YX - 1)` of the general linear group. -/
abbrev CoordRing : Type u := EntryPoly k n ⧸ Ideal.span (relations k n)

variable {k n}

/-- A map that kills the relations sends `X` and `Y` to matrices inverse to each other. -/
theorem genericMat_map_mul {Y : Type u} [CommRing Y] [Algebra k Y] (g : EntryPoly k n →ₐ[k] Y)
    (hg : ∀ r ∈ relations k n, g r = 0) (c : Bool) :
    (genericMat k n c).map g * (genericMat k n (!c)).map g = 1 := by
  have hc : ∀ i j, ((genericMat k n c * genericMat k n (!c) - 1) i j) ∈ relations k n := by
    intro i j
    cases c
    · exact Or.inl ⟨(i, j), rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have key : g.toRingHom.mapMatrix (genericMat k n c * genericMat k n (!c) - 1) = 0 := by
    ext i j
    exact hg _ (hc i j)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at key
  exact key

/-- Evaluation of the `x_{ij}` at the entries of an invertible matrix and of the `y_{ij}` at
the entries of its inverse. -/
def evalAt {Y : Type u} [CommRing Y] [Algebra k Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    EntryPoly k n →ₐ[k] Y :=
  MvPolynomial.aeval fun x : Bool × Fin n × Fin n =>
    if x.1 then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) x.2.1 x.2.2
    else (U : Matrix (Fin n) (Fin n) Y) x.2.1 x.2.2

/-- Evaluation at `U` sends `X` to `U` and `Y` to the inverse of `U`. -/
theorem evalAt_genericMat {Y : Type u} [CommRing Y] [Algebra k Y]
    (U : (Matrix (Fin n) (Fin n) Y)ˣ) (c : Bool) :
    (evalAt U).toRingHom.mapMatrix (genericMat k n c) =
      if c then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) else U := by
  ext i j
  cases c <;> simp [evalAt, genericMat]

/-- Evaluation at an invertible matrix kills the relations. -/
theorem evalAt_relations {Y : Type u} [CommRing Y] [Algebra k Y]
    (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    Ideal.span (relations k n) ≤ RingHom.ker (evalAt (k := k) U).toRingHom := by
  rw [Ideal.span_le]
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · change (evalAt U).toRingHom ((genericMat k n false * genericMat k n true - 1) i j) = 0
    rw [show (evalAt U).toRingHom ((genericMat k n false * genericMat k n true - 1) i j) =
      ((evalAt U).toRingHom.mapMatrix (genericMat k n false * genericMat k n true - 1)) i j
        from rfl, map_sub, map_mul, map_one, evalAt_genericMat, evalAt_genericMat]
    simp
  · change (evalAt U).toRingHom ((genericMat k n true * genericMat k n false - 1) i j) = 0
    rw [show (evalAt U).toRingHom ((genericMat k n true * genericMat k n false - 1) i j) =
      ((evalAt U).toRingHom.mapMatrix (genericMat k n true * genericMat k n false - 1)) i j
        from rfl, map_sub, map_mul, map_one, evalAt_genericMat, evalAt_genericMat]
    simp

variable (k n) in
/-- The `k`-algebra maps from the coordinate ring to `Y` are the invertible `n × n` matrices
over `Y`: a map goes to the matrix of the images of the `x_{ij}`. -/
def points (Y : Type u) [CommRing Y] [Algebra k Y] :
    (CoordRing k n →ₐ[k] Y) ≃ (Matrix (Fin n) (Fin n) Y)ˣ where
  toFun f :=
    have hg : ∀ r ∈ relations k n, (f.comp (Ideal.Quotient.mkₐ k _)) r = 0 := fun r hr => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)]
    ⟨(genericMat k n false).map (f.comp (Ideal.Quotient.mkₐ k _)),
      (genericMat k n true).map (f.comp (Ideal.Quotient.mkₐ k _)),
      genericMat_map_mul _ hg false, genericMat_map_mul _ hg true⟩
  invFun U := Ideal.Quotient.liftₐ _ (evalAt U) fun r hr => evalAt_relations U hr
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨c, i, j⟩
    cases c
    · exact congrFun (congrFun (evalAt_genericMat _ false) i) j |>.trans (by simp [genericMat])
    · exact congrFun (congrFun (evalAt_genericMat _ true) i) j |>.trans (by simp [genericMat])
  right_inv U := by
    apply Units.ext
    exact evalAt_genericMat U false

/-- The general linear group of a module with a basis of `n` elements is corepresented by the
coordinate ring `k[x_{ij}, y_{ij}] / (XY - 1, YX - 1)`. -/
def corep :
    (Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of k (CoordRing k n)) where
  homEquiv {Y} :=
    { toFun := fun f => (matEquiv b Y).symm (points k n Y f.hom)
      invFun := fun g => CommAlgCat.ofHom ((points k n Y).symm (matEquiv b Y g))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp
      right_inv := fun g => by
        change (matEquiv b Y).symm ((points k n Y) ((points k n Y).symm (matEquiv b Y g))) = g
        rw [Equiv.apply_symm_apply]
        exact (matEquiv b Y).symm_apply_apply (g : (Module.End Y (Y ⊗[k] V))ˣ) }
  homEquiv_comp {Y Y'} f g := by
    apply (matEquiv b Y').injective
    change matEquiv b Y' ((matEquiv b Y').symm _) =
      matEquiv b Y' (Units.map (Module.End.baseChangeAlgHom f.hom) ((matEquiv b Y).symm _))
    rw [matEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

/-- The general linear group of a free module of finite rank is an affine group scheme: in a
basis it is corepresented by the coordinate ring `k[x_{ij}, y_{ij}] / (XY - 1, YX - 1)`. -/
instance isCorepresentable (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] :
    (Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable :=
  (corep ((Module.Free.chooseBasis k V).reindex (Fintype.equivFin _))).isCorepresentable

variable (V) in
/-- The homothety of ratio `u` of `R ⊗ V`, for a unit `u` of `R`, as an automorphism of
`R ⊗ V`. -/
def homothety (R : Type u) [CommRing R] [Algebra k R] : Rˣ →* (Module.End R (R ⊗[k] V))ˣ :=
  Units.map (algebraMap R (Module.End R (R ⊗[k] V))).toMonoidHom

/-- The homothety of ratio `u` multiplies every vector by `u`. -/
theorem homothety_apply (R : Type u) [CommRing R] [Algebra k R] (u : Rˣ) (x : R ⊗[k] V) :
    (Units.val (α := Module.End R (R ⊗[k] V)) (homothety V R u)) x = (u : R) • x :=
  rfl

/-- Base change along `φ` takes the homothety of ratio `u` to the homothety of ratio `φ u`. -/
theorem map_homothety {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (u : Rˣ) :
    Units.map (Module.End.baseChangeAlgHom φ) (homothety V R u) =
      homothety V S (Units.map (φ : R →* S) u) := by
  apply Units.ext
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s v =>
    change LinearMap.liftBaseChange S
      (φ.toLinearMap.rTensor V ∘ₗ
        (Units.val (α := Module.End R (R ⊗[k] V)) (homothety V R u)).restrictScalars k ∘ₗ
          TensorProduct.mk k R V 1) (s ⊗ₜ v) = φ u • (s ⊗ₜ[k] v)
    rw [LinearMap.liftBaseChange_tmul]
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply, mk_apply,
      homothety_apply, smul_tmul', smul_eq_mul, mul_one, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- On the module `k` itself a homothety determines its ratio. -/
theorem homothety_injective (R : Type u) [CommRing R] [Algebra k R] :
    Function.Injective (homothety (k := k) k R) := by
  intro a b h
  have h1 := congrArg (fun g : (Module.End R (R ⊗[k] k))ˣ =>
    TensorProduct.rid k R ((g : Module.End R (R ⊗[k] k)) (1 ⊗ₜ 1))) h
  simp only [homothety_apply, smul_tmul', smul_eq_mul, mul_one, TensorProduct.rid_tmul,
    one_smul] at h1
  exact Units.ext h1

/-- In any basis the matrix of the homothety of ratio `u` is the scalar matrix `u`. -/
theorem matEquiv_homothety (R : Type u) [CommRing R] [Algebra k R] (u : Rˣ) (i j : Fin n) :
    ((matEquiv b R (homothety V R u) : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R) i j = if i = j then (u : R) else 0 := by
  rw [matEquiv_apply, homothety_apply, map_smul, Finsupp.smul_apply,
    Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- The algebra map of an invertible matrix `U` sends `x_{ij}` to the entry `U i j` and `y_{ij}`
to the entry of the inverse of `U`. -/
theorem points_symm_apply (Y : Type u) [CommRing Y] [Algebra k Y]
    (U : (Matrix (Fin n) (Fin n) Y)ˣ) (c : Bool) (i j : Fin n) :
    (points k n Y).symm U (Ideal.Quotient.mk _ (MvPolynomial.X (c, i, j))) =
      if c then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) i j
      else (U : Matrix (Fin n) (Fin n) Y) i j := by
  change evalAt U (MvPolynomial.X (c, i, j)) = _
  simp [evalAt]

/-- The algebra map classifying the homothety of ratio `u` sends `x_{ij}` to `u` when `i = j`
and to `0` otherwise. -/
theorem points_symm_matEquiv_homothety_false (R : Type u) [CommRing R] [Algebra k R] (u : Rˣ)
    (i j : Fin n) :
    (points k n R).symm (matEquiv b R (homothety V R u))
      (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))) = if i = j then (u : R) else 0 := by
  rw [points_symm_apply]
  exact matEquiv_homothety b R u i j

/-- The algebra map classifying the homothety of ratio `u` sends `y_{ij}` to the inverse of `u`
when `i = j` and to `0` otherwise. -/
theorem points_symm_matEquiv_homothety_true (R : Type u) [CommRing R] [Algebra k R] (u : Rˣ)
    (i j : Fin n) :
    (points k n R).symm (matEquiv b R (homothety V R u))
      (Ideal.Quotient.mk _ (MvPolynomial.X (true, i, j))) =
        if i = j then ((u⁻¹ : Rˣ) : R) else 0 := by
  rw [points_symm_apply, ← map_inv, ← map_inv]
  exact matEquiv_homothety b R u⁻¹ i j

variable (k V) in
/-- The action of the multiplicative group on `V` with weight `n`, in which a unit `u` acts as
the homothety of ratio `u ^ n`: a morphism of group functors from the multiplicative group to
the general linear group of `V`. -/
def weightHom (n : ℕ) :
    AlgebraicGeometry.AffineGroupScheme.PointsExample.unitsGroup k ⟶
      Module.generalLinearGroupFunctor k V where
  app R := GrpCat.ofHom ((homothety V R).comp (powMonoidHom n))
  naturality R S φ := by
    refine GrpCat.hom_ext (MonoidHom.ext fun (u : Rˣ) => ?_)
    change homothety V S (Units.map (φ.hom : R →* S) u ^ n) =
      Units.map (Module.End.baseChangeAlgHom φ.hom) (homothety V R (u ^ n))
    simp only [map_homothety, map_pow]

/-- In the action of weight `n`, a unit `u` multiplies every vector by `u ^ n`. -/
theorem weightHom_app_apply (n : ℕ) (R : CommAlgCat.{u} k) (u : Rˣ) (x : R ⊗[k] V) :
    (Units.val (α := Module.End R (R ⊗[k] V)) (((weightHom k V n).app R).hom u)) x =
      (u : R) ^ n • x :=
  (homothety_apply R (u ^ n) x).trans (by rw [Units.val_pow_eq_pow_val])

end Module.GeneralLinearBasis
