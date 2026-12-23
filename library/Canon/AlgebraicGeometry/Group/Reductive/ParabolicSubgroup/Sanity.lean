import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup
import Canon.AlgebraicGeometry.Group.Reductive.Parabolic.Sanity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

universe u

section GL2

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ParabolicSubgroupExample

namespace GL2Model

section GeneralLinear

open AlgebraicGeometry.AffineGroupScheme TensorProduct

variable (K : Type) [Field K] (n : ℕ)

/-- `R ⊗_K Kⁿ ≃ Rⁿ`. -/
def stdEquiv (R : Type) [CommRing R] [Algebra K R] : R ⊗[K] (Fin n → K) ≃ₗ[R] (Fin n → R) :=
  TensorProduct.piScalarRight K R R (Fin n)

/-- `GL(R ⊗_K Kⁿ) ≃ GLₙ(R)`, taking matrices in the standard basis. -/
def glMatEquiv (R : Type) [CommRing R] [Algebra K R] :
    (Module.End R (R ⊗[K] (Fin n → K)))ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.mapEquiv (((stdEquiv K n R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin n)).toRingEquiv).toMulEquiv

/-- The entries of `glMatEquiv`. -/
theorem glMatEquiv_apply (R : Type) [CommRing R] [Algebra K R]
    (g : (Module.End R (R ⊗[K] (Fin n → K)))ˣ) (i j : Fin n) :
    ((glMatEquiv K n R g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j =
      stdEquiv K n R ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp only [glMatEquiv, LinearEquiv.conjRingEquiv, stdEquiv, AddEquiv.toEquiv_eq_coe,
      RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_mulEquiv_trans, Units.coe_mapEquiv,
      MulEquiv.trans_apply, RingEquiv.coe_toMulEquiv, RingEquiv.coe_mk, EquivLike.coe_coe,
      LinearEquiv.arrowCongrAddEquiv_apply, AlgEquiv.toEquiv_eq_coe,
      LinearMap.toMatrixAlgEquiv'_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, piScalarRight_symm_single, piScalarRight_apply]

/-- `stdEquiv` commutes with base change. -/
theorem stdEquiv_rTensor {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (w : R ⊗[K] (Fin n → K)) (i : Fin n) :
    stdEquiv K n S (φ.toLinearMap.rTensor _ w) i = φ (stdEquiv K n R w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul r v => simp only [stdEquiv, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      piScalarRight_apply, piScalarRightHom_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Base change of `GL(R ⊗ Kⁿ)` is the entrywise map on matrices. -/
theorem glMatEquiv_map {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (g : (Module.End R (R ⊗[K] (Fin n → K)))ˣ) :
    glMatEquiv K n S (Units.map (Module.End.baseChangeAlgHom φ) g) =
      Units.map (φ.toRingHom.mapMatrix : Matrix (Fin n) (Fin n) R →+* _).toMonoidHom
        (glMatEquiv K n R g) := by
  apply Units.ext
  ext i j
  rw [glMatEquiv_apply]
  change _ = φ (((glMatEquiv K n R g : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R) i j)
  rw [glMatEquiv_apply, ← stdEquiv_rTensor]
  simp only [Module.End.baseChangeAlgHom, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
      Function.comp_apply, mk_apply, one_smul]

/-- The polynomial ring in the entries `x_{ij}` (`false`) and `y_{ij}` (`true`). -/
abbrev glPoly : Type := MvPolynomial (Bool × Fin n × Fin n) K

/-- The generic matrices `X = (x_{ij})` (`b = false`), `Y = (y_{ij})` (`b = true`). -/
def glMat (b : Bool) : Matrix (Fin n) (Fin n) (glPoly K n) :=
  Matrix.of fun i j => MvPolynomial.X (b, i, j)

/-- The relations `XY = 1`, `YX = 1`. -/
def glRel : Set (glPoly K n) :=
  Set.range (fun ij : Fin n × Fin n => (glMat K n false * glMat K n true - 1) ij.1 ij.2) ∪
  Set.range (fun ij : Fin n × Fin n => (glMat K n true * glMat K n false - 1) ij.1 ij.2)

/-- The coordinate ring `K[x_{ij}, y_{ij}] / (XY - 1, YX - 1)` of `GLₙ`. -/
abbrev glRing : Type := glPoly K n ⧸ Ideal.span (glRel K n)

/-- The generic matrices are mutually inverse modulo the relations. -/
theorem glMat_map_mul {Y : Type} [CommRing Y] [Algebra K Y] (g : glPoly K n →ₐ[K] Y)
    (hg : ∀ r ∈ glRel K n, g r = 0) (b : Bool) :
    (glMat K n b).map g * (glMat K n (!b)).map g = 1 := by
  have hb : ∀ i j, ((glMat K n b * glMat K n (!b) - 1) i j) ∈ glRel K n := by
    intro i j
    cases b
    · exact Or.inl ⟨(i, j), rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have key : g.toRingHom.mapMatrix (glMat K n b * glMat K n (!b) - 1) = 0 := by
    ext i j
    exact hg _ (hb i j)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at key
  exact key

/-- Evaluation of `x_{ij}`, `y_{ij}` at an invertible matrix and its inverse. -/
def glEval {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    glPoly K n →ₐ[K] Y :=
  MvPolynomial.aeval fun x : Bool × Fin n × Fin n =>
    if x.1 then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) x.2.1 x.2.2
    else (U : Matrix (Fin n) (Fin n) Y) x.2.1 x.2.2

/-- `glEval` on the generic matrices. -/
theorem glEval_glMat {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ)
    (b : Bool) : (glEval K n U).toRingHom.mapMatrix (glMat K n b) =
      if b then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) else U := by
  ext i j
  cases b <;> simp only [glEval, Matrix.coe_units_inv, AlgHom.toRingHom_eq_coe, glMat,
      RingHom.mapMatrix_apply, RingHom.coe_coe, Matrix.map_apply, Matrix.of_apply,
      MvPolynomial.aeval_X, Bool.false_eq_true, ↓reduceIte]

/-- `glEval` kills the relations. -/
theorem glEval_rel {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    Ideal.span (glRel K n) ≤ RingHom.ker (glEval K n U).toRingHom := by
  rw [Ideal.span_le]
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · change (glEval K n U).toRingHom ((glMat K n false * glMat K n true - 1) i j) = 0
    rw [show (glEval K n U).toRingHom ((glMat K n false * glMat K n true - 1) i j) =
      ((glEval K n U).toRingHom.mapMatrix (glMat K n false * glMat K n true - 1)) i j from rfl,
      map_sub, map_mul, map_one, glEval_glMat, glEval_glMat]
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.coe_units_inv, Matrix.isUnits_det_units,
        Matrix.mul_nonsing_inv, Matrix.sub_apply, sub_self]
  · change (glEval K n U).toRingHom ((glMat K n true * glMat K n false - 1) i j) = 0
    rw [show (glEval K n U).toRingHom ((glMat K n true * glMat K n false - 1) i j) =
      ((glEval K n U).toRingHom.mapMatrix (glMat K n true * glMat K n false - 1)) i j from rfl,
      map_sub, map_mul, map_one, glEval_glMat, glEval_glMat]
    simp only [↓reduceIte, Matrix.coe_units_inv, Bool.false_eq_true, Matrix.isUnits_det_units,
        Matrix.nonsing_inv_mul, Matrix.sub_apply, sub_self]

/-- `K`-algebra maps `glRing → Y` are the invertible `n × n` matrices over `Y`. -/
def glPoints (Y : Type) [CommRing Y] [Algebra K Y] :
    (glRing K n →ₐ[K] Y) ≃ (Matrix (Fin n) (Fin n) Y)ˣ where
  toFun f :=
    have hg : ∀ r ∈ glRel K n, (f.comp (Ideal.Quotient.mkₐ K _)) r = 0 := fun r hr => by
      simp only [AlgHom.coe_comp, Ideal.Quotient.mkₐ_eq_mk, Function.comp_apply,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr), map_zero]
    ⟨(glMat K n false).map (f.comp (Ideal.Quotient.mkₐ K _)),
      (glMat K n true).map (f.comp (Ideal.Quotient.mkₐ K _)),
      glMat_map_mul K n _ hg false, glMat_map_mul K n _ hg true⟩
  invFun U := Ideal.Quotient.liftₐ _ (glEval K n U) fun r hr => glEval_rel K n U hr
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨b, i, j⟩
    cases b
    · exact congrFun (congrFun (glEval_glMat K n _ false) i) j
      |>.trans (by simp only [Bool.false_eq_true, ↓reduceIte, glMat, AlgHom.coe_comp,
          Ideal.Quotient.mkₐ_eq_mk, Matrix.map_apply, Matrix.of_apply, Function.comp_apply])
    · exact congrFun (congrFun (glEval_glMat K n _ true) i) j |>.trans (by simp only [↓reduceIte,
        glMat, AlgHom.coe_comp, Ideal.Quotient.mkₐ_eq_mk, Units.inv_mk, Matrix.map_apply,
        Matrix.of_apply, Function.comp_apply])
  right_inv U := by
    apply Units.ext
    exact glEval_glMat K n U false

/-- The group functor `GL_{Kⁿ}` of the library is corepresented by `glRing`. -/
def glCorep :
    (Module.generalLinearGroupFunctor K (Fin n → K) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of K (glRing K n)) where
  homEquiv {Y} :=
    { toFun := fun f => (glMatEquiv K n Y).symm (glPoints K n Y f.hom)
      invFun := fun g => CommAlgCat.ofHom ((glPoints K n Y).symm (glMatEquiv K n Y g))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp only [MulEquiv.apply_symm_apply, Equiv.symm_apply_apply, ConcreteCategory.ofHom_hom]
      right_inv := fun g => by
        change (glMatEquiv K n Y).symm ((glPoints K n Y) ((glPoints K n Y).symm
          (glMatEquiv K n Y g))) = g
        rw [Equiv.apply_symm_apply]
        exact (glMatEquiv K n Y).symm_apply_apply (g : (Module.End Y (Y ⊗[K] (Fin n → K)))ˣ) }
  homEquiv_comp {Y Y'} f g := by
    apply (glMatEquiv K n Y').injective
    change glMatEquiv K n Y' ((glMatEquiv K n Y').symm _) =
      glMatEquiv K n Y' (Units.map (Module.End.baseChangeAlgHom f.hom)
        ((glMatEquiv K n Y).symm _))
    rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

instance : (Module.generalLinearGroupFunctor K (Fin n → K) ⋙ forget GrpCat).IsCorepresentable :=
  (glCorep K n).isCorepresentable

/-- The value of `glCorep⁻¹(g)` on a generator. -/
theorem glCorep_symm_apply (Y : CommAlgCat.{0} K)
    (g : (Module.generalLinearGroupFunctor K (Fin n → K) ⋙ forget GrpCat).obj Y)
    (b : Bool) (i j : Fin n) :
    ((glCorep K n).homEquiv.symm g).hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then (((glMatEquiv K n Y g)⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) :
        Matrix (Fin n) (Fin n) Y) i j
      else ((glMatEquiv K n Y g : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix (Fin n) (Fin n) Y) i j := by
  change glEval K n (glMatEquiv K n Y g) (MvPolynomial.X (b, i, j)) = _
  cases b <;> simp only [glEval, Matrix.coe_units_inv, MvPolynomial.aeval_X, Bool.false_eq_true,
      ↓reduceIte]

end GeneralLinear

section ClosedEmbedding

open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

/-- A closed embedding may be tested on any pair of corepresentations. -/
theorem isClosedEmbedding_of_corep {k : Type} [CommRing k] {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    {A B : CommAlgCat.{0} k} (eH : (H ⋙ forget GrpCat).CorepresentableBy A)
    (eG : (G ⋙ forget GrpCat).CorepresentableBy B) (f : H ⟶ G)
    (hs : Function.Surjective (eG.homEquiv.symm ((f.app A).hom (eH.homEquiv (𝟙 A)))).hom) :
    IsClosedEmbedding f := by
  let cH := (H ⋙ forget GrpCat).corepresentableBy
  let cG := (G ⋙ forget GrpCat).corepresentableBy
  let a : _ ⟶ A := cH.homEquiv.symm (eH.homEquiv (𝟙 A))
  let b : A ⟶ _ := eH.homEquiv.symm (cH.homEquiv (𝟙 _))
  let a' : _ ⟶ B := cG.homEquiv.symm (eG.homEquiv (𝟙 B))
  let b' : B ⟶ _ := eG.homEquiv.symm (cG.homEquiv (𝟙 _))
  have hab : a ≫ b = 𝟙 _ := cH.homEquiv.injective (by
    rw [cH.homEquiv_comp, Equiv.apply_symm_apply, ← eH.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply])
  have hba : b' ≫ a' = 𝟙 _ := eG.homEquiv.injective (by
    rw [eG.homEquiv_comp, Equiv.apply_symm_apply, ← cG.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply])
  let c' := eG.homEquiv.symm ((f.app A).hom (eH.homEquiv (𝟙 A)))
  have key : comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ a = a' ≫ c' := by
    apply cG.homEquiv.injective
    have hc : cG.homEquiv (comorphism (Functor.whiskerRight f (forget GrpCat))) =
        (f.app _).hom (cH.homEquiv (𝟙 _)) := Equiv.apply_symm_apply _ _
    rw [cG.homEquiv_comp, hc, cG.homEquiv_comp, Equiv.apply_symm_apply, ← eG.homEquiv_comp,
      Category.id_comp, Equiv.apply_symm_apply]
    have hn := NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) a
      (cH.homEquiv (𝟙 _))
    refine hn.symm.trans ?_
    change (f.app A).hom ((H ⋙ forget GrpCat).map a (cH.homEquiv (𝟙 _))) = _
    rw [← cH.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  intro y
  obtain ⟨w, hw⟩ := hs (a.hom y)
  refine ⟨b'.hom w, ?_⟩
  have h1 := congrArg (fun φ => φ.hom (b'.hom w)) key
  have h2 : a'.hom (b'.hom w) = w := congrArg (fun φ => φ.hom w) hba
  simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply] at h1
  rw [h2, hw] at h1
  have h3 := congrArg b.hom h1
  have h4 : ∀ z, b.hom (a.hom z) = z := fun z => congrArg (fun φ => φ.hom z) hab
  rwa [h4, h4] at h3

/-- A closed embedding is injective on `R`-points. -/
theorem injective_app_of_isClosedEmbedding {k : Type} [CommRing k]
    {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    {f : H ⟶ G} (hf : IsClosedEmbedding f) (R : CommAlgCat.{0} k) :
    Function.Injective (f.app R).hom := by
  have key : ∀ c : ringOfFunctions (H ⋙ forget GrpCat) ⟶ R,
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ c =
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
          ((f.app R).hom ((H ⋙ forget GrpCat).corepresentableBy.homEquiv c)) := by
    intro c
    have h1 : (H ⋙ forget GrpCat).corepresentableBy.homEquiv c =
        (H ⋙ forget GrpCat).map c (H ⋙ forget GrpCat).coreprx := by
      rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
    rw [comorphism, Functor.CorepresentableBy.homEquiv_symm_comp, h1]
    congr 1
    exact (NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) c _).symm
  intro a b hab
  obtain ⟨a', rfl⟩ := (H ⋙ forget GrpCat).corepresentableBy.homEquiv.surjective a
  obtain ⟨b', rfl⟩ := (H ⋙ forget GrpCat).corepresentableBy.homEquiv.surjective b
  have h3 : comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ a' =
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ b' := by
    rw [key, key, hab]
  have h4 : a' = b' := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨y, rfl⟩ := hf x
    exact congrArg (fun φ => φ.hom y) h3)
  rw [h4]

/-- An affine group corepresented by a domain `K[M]` of finite type is smooth. -/
theorem isSmooth_of_corep {K : Type} [Field K] {M : Type} [CommMonoid M]
    [IsDomain (MonoidAlgebra (AlgebraicClosure K) M)] [Algebra.FiniteType K (MonoidAlgebra K M)]
    {H : CommAlgCat.{0} K ⥤ GrpCat.{0}} [(H ⋙ forget GrpCat).IsCorepresentable]
    (e : (H ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (MonoidAlgebra K M))) :
    IsSmooth H := by
  let e' := CommAlgCat.algEquivOfIso e.isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (MonoidAlgebra K M)))
    e', ?_⟩
  have : Algebra.IsGeometricallyReduced K (MonoidAlgebra K M) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K))
      (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)).injective
  exact Algebra.IsGeometricallyReduced.of_injective e'.symm.toAlgHom e'.symm.injective

/-- An affine group corepresented by a domain `K[M]` is connected. -/
theorem isConnected_of_corep {K : Type} [Field K] {M : Type} [CommMonoid M]
    [IsDomain (MonoidAlgebra K M)]
    {H : CommAlgCat.{0} K ⥤ GrpCat.{0}} [(H ⋙ forget GrpCat).IsCorepresentable]
    (e : (H ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (MonoidAlgebra K M))) :
    IsConnected H := by
  let e' := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso e.isoCoreprX).toRingEquiv
  exact e'.connectedSpace_iff.mp inferInstance

end ClosedEmbedding

section Groups

open AlgebraicGeometry.AffineGroupScheme

variable (K : Type) [Field K]

/-- `GL₂ = GL_{K²}` over `K`. -/
abbrev GL2 : CommAlgCat.{0} K ⥤ GrpCat.{0} := Module.generalLinearGroupFunctor K (Fin 2 → K)

/-- An upper triangular invertible matrix has invertible diagonal. -/
theorem isUnit_diag {R : Type} [CommRing R] (g : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 0 0) ∧ IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 1 1) := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h
  exact ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩

/-- The inverse of an upper triangular matrix is upper triangular. -/
theorem inv_upper {R : Type} [CommRing R] (g : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    ((g⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  have h := congrFun (congrFun g.inv_mul 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hg, mul_zero, add_zero,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h
  exact (isUnit_diag g hg).1.mul_left_eq_zero.mp h

/-- The upper triangular invertible `2 × 2` matrices over `R`. -/
def bSub (R : Type) [CommRing R] : Subgroup (Matrix (Fin 2) (Fin 2) R)ˣ where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  one_mem' := by simp only [Fin.isValue, Set.mem_ofPred_eq, Units.val_one, ne_eq, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    rw [ha, hb]
    ring
  inv_mem' := fun {g} hg => inv_upper g hg

/-- The Borel `B ⊆ GL₂` of upper triangular matrices, as a group functor. -/
def bFun : CommAlgCat.{0} K ⥤ GrpCat.{0} where
  obj R := GrpCat.of (bSub R)
  map {R S} φ := GrpCat.ofHom (((Units.map (φ.hom.toRingHom.mapMatrix :
      Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2) (Fin 2) S).toMonoidHom).comp
      (bSub R).subtype).codRestrict (bSub S) fun g => by
        change φ.hom (g.1.1 1 0) = 0
        rw [show g.1.1 1 0 = 0 from g.2, map_zero])
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The monoid `ℤ² × ℕ` of exponents of `a^i d^j b^k`. -/
abbrev BM : Type := Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℕ

/-- The coordinate ring `K[a^±, d^±, b] = K[ℤ² × ℕ]` of `B`. -/
abbrev bRing : Type := MonoidAlgebra K BM

/-- A character of `ℤ² × ℕ` is determined by its values on the three generators. -/
theorem bm_ext {A : Type} [Monoid A] {f g : BM →* A}
    (h1 : f (Multiplicative.ofAdd 1, 1, 1) = g (Multiplicative.ofAdd 1, 1, 1))
    (h2 : f (1, Multiplicative.ofAdd 1, 1) = g (1, Multiplicative.ofAdd 1, 1))
    (h3 : f (1, 1, Multiplicative.ofAdd 1) = g (1, 1, Multiplicative.ofAdd 1)) : f = g := by
  have e1 := MonoidHom.ext_mint (f := f.comp (MonoidHom.inl _ _))
    (g := g.comp (MonoidHom.inl _ _)) h1
  have e2 := MonoidHom.ext_mint (f := f.comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _)))
    (g := g.comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _))) h2
  have e3 := MonoidHom.ext_mnat (f := f.comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _)))
    (g := g.comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _))) h3
  ext ⟨x, y, z⟩
  have hm : ((x, y, z) : BM) = (x, 1, 1) * ((1, y, 1) * (1, 1, z)) := by
      simp only [Prod.mk_mul_mk, mul_one, one_mul]
  rw [hm, map_mul, map_mul, map_mul, map_mul]
  exact congrArg₂ _ (DFunLike.congr_fun e1 x)
    (congrArg₂ _ (DFunLike.congr_fun e2 y) (DFunLike.congr_fun e3 z))

/-- The character `(i, j, k) ↦ a^i d^j b^k` of `ℤ² × ℕ`. -/
def bChar {Y : Type} [CommRing Y] (a d : Yˣ) (b : Y) : BM →* Y where
  toFun m := ((a ^ Multiplicative.toAdd m.1 * d ^ Multiplicative.toAdd m.2.1 : Yˣ) : Y) *
    b ^ Multiplicative.toAdd m.2.2
  map_one' := by simp only [Prod.fst_one, toAdd_one, zpow_ofNat, pow_zero, Prod.snd_one, mul_one,
      Units.val_one]
  map_mul' m m' := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, pow_add, Units.val_mul]
    ring

/-- The upper triangular matrix `[[a, b], [0, d]]` as a unit. -/
def bmat {Y : Type} [CommRing Y] (a d : Yˣ) (b : Y) : (Matrix (Fin 2) (Fin 2) Y)ˣ where
  val := !![(a : Y), b; 0, (d : Y)]
  inv := !![((a⁻¹ : Yˣ) : Y), -b * ((a⁻¹ : Yˣ) : Y) * ((d⁻¹ : Yˣ) : Y); 0, ((d⁻¹ : Yˣ) : Y)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [neg_mul, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
          Units.mul_inv, Matrix.cons_val_one, mul_zero, add_zero, Matrix.one_apply_eq, Fin.mk_one,
          mul_neg, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, zero_mul,
          one_ne_zero, neg_zero, zero_add]
    linear_combination (-b * ((d⁻¹ : Yˣ) : Y)) * a.mul_inv
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [neg_mul, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
          Units.inv_mul, Matrix.cons_val_one, mul_zero, add_zero, Matrix.one_apply_eq, Fin.mk_one,
          Units.inv_mul_cancel_right, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
          zero_mul, one_ne_zero, zero_add]
    ring

/-- The units `a = [1, 0, 0]`, `d = [0, 1, 0]` of `ℤ² × ℕ`. -/
def bmA : BMˣ := ⟨(Multiplicative.ofAdd 1, 1, 1), (Multiplicative.ofAdd (-1), 1, 1),
  by ext <;> simp only [Int.reduceNeg, ofAdd_neg, Prod.mk_mul_mk, mul_inv_cancel, mul_one,
      toAdd_one, Prod.fst_one, Prod.snd_one], by ext <;> simp only [Int.reduceNeg, ofAdd_neg,
      Prod.mk_mul_mk, inv_mul_cancel, mul_one, toAdd_one, Prod.fst_one, Prod.snd_one]⟩

/-- The unit `d` of `ℤ² × ℕ`. -/
def bmD : BMˣ := ⟨(1, Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd (-1), 1),
  by ext <;> simp only [Int.reduceNeg, ofAdd_neg, Prod.mk_mul_mk, mul_one, mul_inv_cancel,
      toAdd_one, Prod.fst_one, Prod.snd_one], by ext <;> simp only [Int.reduceNeg, ofAdd_neg,
      Prod.mk_mul_mk, mul_one, inv_mul_cancel, toAdd_one, Prod.fst_one, Prod.snd_one]⟩

/-- `K[ℤ² × ℕ]` corepresents `B`. -/
def bCorep : (bFun K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (bRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => ⟨bmat (Units.map ((f.hom : bRing K →* Y).comp (MonoidAlgebra.of K BM)) bmA)
          (Units.map ((f.hom : bRing K →* Y).comp (MonoidAlgebra.of K BM)) bmD)
          (f.hom (MonoidAlgebra.of K BM (1, 1, Multiplicative.ofAdd 1))), rfl⟩
      invFun := fun g => CommAlgCat.ofHom (MonoidAlgebra.lift K Y BM
        (bChar ((isUnit_diag g.1 g.2).1.unit) ((isUnit_diag g.1 g.2).2.unit)
          ((g.1 : Matrix (Fin 2) (Fin 2) Y) 0 1)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (MonoidAlgebra.lift K Y BM).apply_symm_apply f.hom]
        congr 1
        refine bm_ext ?_ ?_ ?_ <;> simp only [bChar, bmat, Units.map_comp, MonoidHom.coe_comp,
            Function.comp_apply, Units.coe_map, MonoidAlgebra.of_apply, MonoidHom.coe_coe,
            Units.coe_map_inv, neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Units.val_mul,
            MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_ofNat, pow_one, IsUnit.unit_spec,
            toAdd_one, pow_zero, Units.val_one, mul_one, MonoidAlgebra.lift_symm_apply,
            one_mul] <;> rfl
      right_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp only [bmat, bChar, Fin.isValue, Units.val_mul,
            ConcreteCategory.hom_ofHom, Units.map_comp, bmA, Int.reduceNeg, ofAdd_neg,
            MonoidHom.coe_comp, Function.comp_apply, Units.map_mk, MonoidAlgebra.of_apply,
            MonoidHom.coe_coe, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
            toAdd_ofAdd, zpow_ofNat, pow_one, IsUnit.unit_spec, toAdd_one, pow_zero,
            Units.val_one, mul_one, one_smul, toAdd_inv, zpow_neg, one_mul, bmD, Units.inv_mk,
            Units.mk_val, neg_mul, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.mk_one, Matrix.cons_val_one]
        exact g.2.symm }
  homEquiv_comp f g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (map_zero f.hom).symm

instance : (bFun K ⋙ forget GrpCat).IsCorepresentable :=
  (bCorep K).isCorepresentable

end Groups

section Unipotent

open AlgebraicGeometry.AffineGroupScheme

variable (K : Type) [Field K]

/-- `U ≅ 𝔾_a`, `R ↦ (R, +)`, as a group functor. -/
def uFun : CommAlgCat.{0} K ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.hom : _ →+* _).toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coordinate ring `K[x] = K[ℕ]` of `U`. -/
abbrev uRing : Type := MonoidAlgebra K (Multiplicative ℕ)

/-- `K[ℕ]` corepresents `𝔾_a`. -/
def uCorep : (uFun K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (uRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => Multiplicative.ofAdd
        (f.hom (MonoidAlgebra.of K (Multiplicative ℕ) (Multiplicative.ofAdd 1)))
      invFun := fun x => CommAlgCat.ofHom (MonoidAlgebra.lift K Y _
        (powersHom Y (Multiplicative.toAdd x)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (MonoidAlgebra.lift K Y _).apply_symm_apply f.hom]
        congr 1
        exact MonoidHom.ext_mnat (by simp only [Functor.comp_obj, MonoidAlgebra.of_apply,
            powersHom_apply, toAdd_ofAdd, pow_one, MonoidAlgebra.lift_symm_apply]; rfl)
      right_inv := fun x => by
        simp only [Functor.comp_obj, ConcreteCategory.hom_ofHom, MonoidAlgebra.of_apply,
            MonoidAlgebra.lift_single, powersHom_apply, toAdd_ofAdd, pow_one, one_smul]
        rfl }
  homEquiv_comp _ _ := rfl

instance : (uFun K ⋙ forget GrpCat).IsCorepresentable :=
  (uCorep K).isCorepresentable

/-- `x ↦ [[1, x], [0, 1]]`. -/
def upHom (R : Type) [CommRing R] : Multiplicative R →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun x := bmat 1 1 (Multiplicative.toAdd x)
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp only [bmat,
      Units.val_one, toAdd_one, inv_one, neg_zero, mul_one, Fin.zero_eta, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, Fin.mk_one, Matrix.cons_val_one, Nat.reduceAdd, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne, one_ne_zero])
  map_mul' x y := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [bmat, Units.val_one, toAdd_mul, inv_one,
        neg_add_rev, add_comm, mul_one, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_one, mul_zero, zero_add, Fin.mk_one,
        one_mul, add_zero, zero_mul])

/-- The inclusion `B → GL₂`. -/
def ιB : bFun K ⟶ GL2 K where
  app R := GrpCat.ofHom ((glMatEquiv K 2 R).symm.toMonoidHom.comp (bSub R).subtype)
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv K 2 S).injective (by
      change glMatEquiv K 2 S ((glMatEquiv K 2 S).symm _) =
        glMatEquiv K 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      rfl))

/-- The inclusion `U → GL₂`, `x ↦ [[1, x], [0, 1]]`. -/
def ιU : uFun K ⟶ GL2 K where
  app R := GrpCat.ofHom ((glMatEquiv K 2 R).symm.toMonoidHom.comp (upHom R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv K 2 S).injective (by
      change glMatEquiv K 2 S ((glMatEquiv K 2 S).symm _) =
        glMatEquiv K 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [upHom, bmat, Units.val_one, inv_one, mul_one,
          MonoidHom.coe_mk, OneHom.coe_mk, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, Units.map_mk, MonoidHom.coe_coe,
          RingHom.mapMatrix_apply, RingHom.coe_coe, Matrix.map_apply, map_one, Fin.mk_one,
          Matrix.cons_val_one, map_zero]; rfl))

/-- The matrix of `ιB` is the inclusion. -/
theorem glMatEquiv_ιB (R : CommAlgCat.{0} K) (x : (bFun K).obj R) :
    glMatEquiv K 2 R (((ιB K).app R).hom x) = x.1 :=
  MulEquiv.apply_symm_apply _ _

/-- The matrix of `ιU` is `[[1, x], [0, 1]]`. -/
theorem glMatEquiv_ιU (R : CommAlgCat.{0} K) (x : (uFun K).obj R) :
    glMatEquiv K 2 R (((ιU K).app R).hom x) = upHom R x :=
  MulEquiv.apply_symm_apply _ _

/-- `ℤ² × ℕ` is generated as a monoid by `a^±, d^±, b`. -/
theorem bm_mem {S : Submonoid BM} (ha : (Multiplicative.ofAdd 1, 1, 1) ∈ S)
    (ha' : (Multiplicative.ofAdd (-1), 1, 1) ∈ S) (hd : (1, Multiplicative.ofAdd 1, 1) ∈ S)
    (hd' : (1, Multiplicative.ofAdd (-1), 1) ∈ S) (hb : (1, 1, Multiplicative.ofAdd 1) ∈ S)
    (m : BM) : m ∈ S := by
  obtain ⟨x, y, z⟩ := m
  have hm : ((x, y, z) : BM) = (x, 1, 1) * ((1, y, 1) * (1, 1, z)) := by
      simp only [Prod.mk_mul_mk, mul_one, one_mul]
  rw [hm]
  refine mul_mem ?_ (mul_mem ?_ ?_)
  · obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd x)
    · have : ((x, 1, 1) : BM) = (Multiplicative.ofAdd 1, 1, 1) ^ k := by
        ext <;> simp only [Prod.pow_mk, ← ofAdd_nsmul, Int.nsmul_eq_mul, ← hk, mul_one,
            ofAdd_toAdd, one_pow, toAdd_one]
      exact this ▸ pow_mem ha k
    · have : ((x, 1, 1) : BM) = (Multiplicative.ofAdd (-1), 1, 1) ^ k := by
        ext <;> simp only [hk, Int.reduceNeg, ofAdd_neg, Prod.pow_mk, inv_pow, ← ofAdd_nsmul,
            Int.nsmul_eq_mul, mul_one, one_pow, toAdd_inv, toAdd_ofAdd, toAdd_one]
      exact this ▸ pow_mem ha' k
  · obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd y)
    · have : ((1, y, 1) : BM) = (1, Multiplicative.ofAdd 1, 1) ^ k := by
        ext <;> simp only [toAdd_one, Prod.pow_mk, one_pow, ← ofAdd_nsmul, Int.nsmul_eq_mul, ← hk,
            mul_one, ofAdd_toAdd]
      exact this ▸ pow_mem hd k
    · have : ((1, y, 1) : BM) = (1, Multiplicative.ofAdd (-1), 1) ^ k := by
        ext <;> simp only [toAdd_one, Int.reduceNeg, ofAdd_neg, Prod.pow_mk, one_pow, inv_pow,
            ← ofAdd_nsmul, Int.nsmul_eq_mul, mul_one, hk, toAdd_inv, toAdd_ofAdd]
      exact this ▸ pow_mem hd' k
  · have : ((1, 1, z) : BM) = (1, 1, Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd z) := by
      ext <;> simp only [toAdd_one, Prod.pow_mk, one_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one,
          ofAdd_toAdd]
    exact this ▸ pow_mem hb _

/-- `B → GL₂` is a closed embedding. -/
theorem isClosedEmbedding_ιB : IsClosedEmbedding (ιB K) := by
  refine isClosedEmbedding_of_corep (bCorep K) (glCorep K 2) _ ?_
  set c' := (glCorep K 2).homEquiv.symm (((ιB K).app _).hom ((bCorep K).homEquiv (𝟙 _)))
  let M := bmat (Units.map (MonoidAlgebra.of K BM) bmA) (Units.map (MonoidAlgebra.of K BM) bmD)
    (MonoidAlgebra.of K BM (1, 1, Multiplicative.ofAdd 1))
  have hx : glMatEquiv K 2 _ (((ιB K).app _).hom ((bCorep K).homEquiv (𝟙 _))) = M :=
    glMatEquiv_ιB K _ _
  have hc : ∀ b i j, c'.hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then ((M⁻¹ : (Matrix (Fin 2) (Fin 2) (bRing K))ˣ) : Matrix _ _ _) i j
      else (M : Matrix (Fin 2) (Fin 2) (bRing K)) i j := fun b i j => by
    rw [glCorep_symm_apply K 2 _ _ b i j]
    erw [hx]
  have hS : ∀ m, MonoidAlgebra.of K BM m ∈ c'.hom.range := by
    let S : Submonoid BM :=
      { carrier := {m | MonoidAlgebra.of K BM m ∈ c'.hom.range}
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, map_mul] at *
          exact mul_mem hx hy
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _ }
    refine bm_mem (S := S) ?_ ?_ ?_ ?_ ?_
    · exact ⟨_, (hc false 0 0).trans rfl⟩
    · exact ⟨_, (hc true 0 0).trans rfl⟩
    · exact ⟨_, (hc false 1 1).trans rfl⟩
    · exact ⟨_, (hc true 1 1).trans rfl⟩
    · exact ⟨_, (hc false 0 1).trans rfl⟩
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

/-- `U → GL₂` is a closed embedding. -/
theorem isClosedEmbedding_ιU : IsClosedEmbedding (ιU K) := by
  refine isClosedEmbedding_of_corep (uCorep K) (glCorep K 2) _ ?_
  set c' := (glCorep K 2).homEquiv.symm (((ιU K).app _).hom ((uCorep K).homEquiv (𝟙 _)))
  let M := upHom (uRing K) (Multiplicative.ofAdd
    (MonoidAlgebra.of K (Multiplicative ℕ) (Multiplicative.ofAdd 1)))
  have hx : glMatEquiv K 2 _ (((ιU K).app _).hom ((uCorep K).homEquiv (𝟙 _))) = M :=
    glMatEquiv_ιU K _ _
  have h1 : MonoidAlgebra.of K (Multiplicative ℕ) (Multiplicative.ofAdd 1) ∈ c'.hom.range := by
    refine ⟨_, (glCorep_symm_apply K 2 _ _ false 0 1).trans ?_⟩
    erw [hx]
    rfl
  have hS : ∀ m, MonoidAlgebra.of K (Multiplicative ℕ) m ∈ c'.hom.range := fun m => by
    have : m = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd m := by simp only [← ofAdd_nsmul,
        smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [this, map_pow]
    exact pow_mem h1 _
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

end Unipotent

section NonSolvable

variable {F : Type} [Field F]

/-- `[[1, 0], [y, 1]]`. -/
def lo (y : F) : (Matrix (Fin 2) (Fin 2) F)ˣ where
  val := !![1, 0; y, 1]
  inv := !![1, 0; -y, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Fin.sum_univ_two, mul_one, Matrix.cons_val_one, mul_neg, zero_mul,
      neg_zero, add_zero, Matrix.one_apply_eq, Fin.mk_one, mul_zero, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne, one_mul, add_neg_cancel, one_ne_zero, zero_add]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Fin.sum_univ_two, mul_one, Matrix.cons_val_one, zero_mul, add_zero,
      Matrix.one_apply_eq, Fin.mk_one, mul_zero, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, one_mul, neg_add_cancel, one_ne_zero, zero_add]

/-- `[[1, y], [0, 1]]`. -/
abbrev up (y : F) : (Matrix (Fin 2) (Fin 2) F)ˣ := upHom F (Multiplicative.ofAdd y)

/-- `diag(s, s⁻¹)`. -/
def dg (s : F) (hs : s ≠ 0) : (Matrix (Fin 2) (Fin 2) F)ˣ :=
  bmat (Units.mk0 s hs) (Units.mk0 s hs)⁻¹ 0

/-- `diag(s, s⁻¹)` is a product of root elements (`w(s) w(-1)`). -/
theorem dg_eq (s : F) (hs : s ≠ 0) :
    dg s hs = up s * lo (-s⁻¹) * up s * (up (-1) * lo 1 * up (-1)) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dg, bmat, Units.val_mk0, Units.val_inv_eq_inv_val, neg_zero, zero_mul, inv_inv,
        Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, up, upHom, Units.val_one, inv_one, mul_one, MonoidHom.coe_mk,
        OneHom.coe_mk, toAdd_ofAdd, lo, neg_neg, ofAdd_neg, toAdd_inv, Units.val_mul,
        Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
        one_smul, Matrix.tail_cons, Matrix.smul_cons, smul_eq_mul, mul_neg, Matrix.smul_empty,
        Matrix.empty_vecMul, add_zero, Matrix.add_cons, zero_add, Matrix.empty_add_empty,
        zero_smul, Matrix.empty_mul, Equiv.symm_apply_apply, mul_zero, neg_smul, Matrix.neg_cons,
        Matrix.neg_empty, add_neg_cancel, neg_add_cancel, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.cons_val_one, right_eq_add, mul_eq_zero, Fin.mk_one,
        neg_add_rev] <;> (try field_simp) <;> (try ring_nf) <;> simp only [true_or]

/-- `[diag(s, s⁻¹), u(z)] = u((s² - 1) z)`. -/
theorem comm_up (s : F) (hs : s ≠ 0) (z : F) :
    dg s hs * up z * (dg s hs)⁻¹ * (up z)⁻¹ = up ((s ^ 2 - 1) * z) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dg, bmat, Units.val_mk0, Units.val_inv_eq_inv_val, neg_zero, zero_mul, inv_inv, up,
        upHom, Units.val_one, inv_one, mul_one, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        Fin.zero_eta, Fin.isValue, Units.val_mul, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
        Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons,
        Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.empty_vecMul, Matrix.add_cons,
        Matrix.empty_add_empty, zero_smul, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
        one_mul, Fin.mk_one] <;> field_simp <;> ring

/-- `[diag(s, s⁻¹), l(z)] = l((s⁻² - 1) z)`. -/
theorem comm_lo (s : F) (hs : s ≠ 0) (z : F) :
    dg s hs * lo z * (dg s hs)⁻¹ * (lo z)⁻¹ = lo ((s⁻¹ ^ 2 - 1) * z) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dg, bmat, Units.val_mk0, Units.val_inv_eq_inv_val, neg_zero, zero_mul, inv_inv, lo,
        Fin.zero_eta, Fin.isValue, Units.val_mul, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
        mul_one, Matrix.cons_val_one, add_zero, inv_pow, Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons,
        zero_smul, Matrix.empty_vecMul, Matrix.smul_cons, smul_eq_mul, mul_zero,
        Matrix.smul_empty, Matrix.add_cons, zero_add, Matrix.empty_add_empty, Matrix.empty_mul,
        Equiv.symm_apply_apply, one_mul, Fin.mk_one] <;> field_simp <;> ring

/-- Over an infinite field, a solvable subgroup of `GL₂` containing `B` is contained in
`B`: otherwise it contains both root groups, which lie in every derived subgroup. -/
theorem upper_of_isSolvable [Infinite F] (M : Subgroup (Matrix (Fin 2) (Fin 2) F)ˣ)
    [Group.IsSolvable M] (hB : bSub F ≤ M) (h : (Matrix (Fin 2) (Fin 2) F)ˣ) (hh : h ∈ M) :
    (h : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
  classical
  by_contra hc
  have hup : ∀ y : F, up y ∈ M := fun y => hB (show (up y : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    from rfl)
  have hlo : ∀ z : F, lo z ∈ M := by
    intro z
    obtain ⟨w, hwdef⟩ : ∃ w, w = up (-(h : Matrix (Fin 2) (Fin 2) F) 0 0 /
        (h : Matrix (Fin 2) (Fin 2) F) 1 0) * h *
        up (-(h : Matrix (Fin 2) (Fin 2) F) 1 1 / (h : Matrix (Fin 2) (Fin 2) F) 1 0) := ⟨_, rfl⟩
    have hw : w ∈ M := hwdef ▸ mul_mem (mul_mem (hup _) hh) (hup _)
    have hwv : (w : Matrix (Fin 2) (Fin 2) F) = !![0, -(h : Matrix (Fin 2) (Fin 2) F).det /
        (h : Matrix (Fin 2) (Fin 2) F) 1 0; (h : Matrix (Fin 2) (Fin 2) F) 1 0, 0] := by
      rw [hwdef, Units.val_mul, Units.val_mul]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp only [up, upHom, bmat, Units.val_one, inv_one, mul_one,
          Fin.isValue, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Fin.zero_eta,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          one_mul, Matrix.cons_val_one, mul_zero, add_zero, Matrix.det_fin_two, neg_sub,
          Fin.mk_one, zero_mul, zero_add] <;>
        field_simp <;> ring
    have e : lo z = w * up (-z * ((h : Matrix (Fin 2) (Fin 2) F).det) /
        (h : Matrix (Fin 2) (Fin 2) F) 1 0 ^ 2) * w⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hwv]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp only [lo, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_zero,
          Matrix.cons_val_one, zero_mul, add_zero, up, upHom, bmat, Units.val_one, inv_one,
          mul_one, neg_mul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Fin.mk_one, one_mul,
          zero_add] <;> field_simp
    rw [e]
    exact mul_mem (mul_mem hw (hup _)) (inv_mem hw)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  obtain ⟨hs0, hs1, hs2⟩ := hs
  have hsq : s ^ 2 - 1 ≠ 0 := by
    intro e
    have : (s - 1) * (s + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hs1 (sub_eq_zero.mp h1)
    · exact hs2 (eq_neg_of_add_eq_zero_left h1)
  have hsq' : s⁻¹ ^ 2 - 1 ≠ 0 := by
    intro e
    apply hsq
    have : s⁻¹ ^ 2 = 1 := sub_eq_zero.mp e
    rw [inv_pow, inv_eq_one] at this
    rw [this, sub_self]
  have hdg : dg s hs0 ∈ M :=
    hB (show ((dg s hs0 : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 from rfl)
  have key : ∀ n y, (⟨up y, hup y⟩ : M) ∈ derivedSeries M n ∧
      (⟨lo y, hlo y⟩ : M) ∈ derivedSeries M n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨trivial, trivial⟩
    | succ n ih =>
      intro y
      rw [derivedSeries_succ]
      have hd : (⟨dg s hs0, hdg⟩ : M) ∈ derivedSeries M n := by
        have e : (⟨dg s hs0, hdg⟩ : M) = ⟨up s, hup s⟩ * ⟨lo (-s⁻¹), hlo _⟩ * ⟨up s, hup s⟩ *
            (⟨up (-1), hup _⟩ * ⟨lo 1, hlo 1⟩ * ⟨up (-1), hup _⟩) := Subtype.ext (dg_eq s hs0)
        rw [e]
        exact mul_mem (mul_mem (mul_mem (ih _).1 (ih _).2) (ih _).1)
          (mul_mem (mul_mem (ih _).1 (ih _).2) (ih _).1)
      constructor
      · have e : (⟨up y, hup y⟩ : M) = (⟨dg s hs0, hdg⟩ : M) * ⟨up (y / (s ^ 2 - 1)), hup _⟩ *
            (⟨dg s hs0, hdg⟩ : M)⁻¹ * (⟨up (y / (s ^ 2 - 1)), hup _⟩ : M)⁻¹ := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [comm_up, mul_div_cancel₀ _ hsq]
        rw [e]
        exact Subgroup.commutator_mem_commutator hd (ih _).1
      · have e : (⟨lo y, hlo y⟩ : M) = (⟨dg s hs0, hdg⟩ : M) * ⟨lo (y / (s⁻¹ ^ 2 - 1)), hlo _⟩ *
            (⟨dg s hs0, hdg⟩ : M)⁻¹ * (⟨lo (y / (s⁻¹ ^ 2 - 1)), hlo _⟩ : M)⁻¹ := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [comm_lo, mul_div_cancel₀ _ hsq']
        rw [e]
        exact Subgroup.commutator_mem_commutator hd (ih _).2
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := M)
  have h1 := (key n 1).1
  rw [hn, Subgroup.mem_bot] at h1
  have := congrArg
    (fun x : M => ((x : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) 0 1) h1
  simp only [up, upHom, bmat, Units.val_one, inv_one, mul_one, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, OneMemClass.coe_one, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne, one_ne_zero] at this

/-- The diagonal `B → 𝔾_m × 𝔾_m` on points. -/
def diagHom (R : Type) [CommRing R] : bSub R →* R × R where
  toFun x := ((x.1 : Matrix (Fin 2) (Fin 2) R) 0 0, (x.1 : Matrix (Fin 2) (Fin 2) R) 1 1)
  map_one' := by simp only [OneMemClass.coe_one, Fin.isValue, Units.val_one, Matrix.one_apply_eq,
      Prod.mk_eq_one, and_self]
  map_mul' x y := by
    have hx : (x.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := x.2
    have hy : (y.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := y.2
    ext <;> simp only [Subgroup.coe_mul, Fin.isValue, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_two, hy, mul_zero, add_zero, Prod.mk_mul_mk, hx, zero_mul, zero_add]

/-- `B(F)` is solvable. -/
theorem isSolvable_bSub : Group.IsSolvable (bSub F) := by
  let f : Multiplicative F →* bSub F := (upHom F).codRestrict (bSub F) fun _ => rfl
  refine Group.isSolvable_of_ker_le_range f (diagHom F).toHomUnits ?_
  intro x hx
  have h1 := congrArg (fun u : (F × F)ˣ => (u : F × F)) (MonoidHom.mem_ker.mp hx)
  simp only [MonoidHom.coe_toHomUnits, Units.val_one] at h1
  have ha : (x.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := congrArg Prod.fst h1
  have hd : (x.1 : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := congrArg Prod.snd h1
  have hc : (x.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := x.2
  refine ⟨Multiplicative.ofAdd ((x.1 : Matrix (Fin 2) (Fin 2) F) 0 1), ?_⟩
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [upHom, bmat, Units.val_one, inv_one, mul_one,
      Fin.isValue, MonoidHom.codRestrict_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, ha, f, Fin.mk_one, Matrix.cons_val_one, hc, hd]

end NonSolvable

section Borel

open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints TensorProduct

/-- The Borel subgroup `B ⊆ GL₂` over `𝔽₂`. -/
def borel : ClosedSubgroup (GL2 (ZMod 2)) where
  group := bFun (ZMod 2)
  ι := ιB (ZMod 2)
  isClosedEmbedding := isClosedEmbedding_ιB (ZMod 2)

/-- The unipotent radical `U ⊆ B` over `𝔽₂`. -/
def unipotent : ClosedSubgroup (GL2 (ZMod 2)) where
  group := uFun (ZMod 2)
  ι := ιU (ZMod 2)
  isClosedEmbedding := isClosedEmbedding_ιU (ZMod 2)

/-- `B` is a Borel subgroup of `GL₂` over `𝔽₂`. -/
theorem isBorel_borel : borel.IsBorel := by
  refine ⟨isSmooth_of_corep (bCorep (ZMod 2)), isConnected_of_corep (bCorep (ZMod 2)),
    isSolvable_bSub, ?_⟩
  intro H hHs _ hHsol hle R
  let Kb := AlgebraicClosure (ZMod 2)
  let res := CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) Kb
  let Rb : CommAlgCat Kb := CommAlgCat.of Kb Kb
  let φH : H.group.obj Rb →* (Matrix (Fin 2) (Fin 2) Kb)ˣ :=
    (glMatEquiv (ZMod 2) 2 (res.obj Rb)).toMonoidHom.comp (H.ι.app Rb).hom
  have hsol : Group.IsSolvable φH.range :=
    Group.isSolvable_of_surjective φH.rangeRestrict_surjective
  have hBM : bSub Kb ≤ φH.range := by
    intro x hx
    obtain ⟨y, hy⟩ := hle Rb ⟨⟨x, hx⟩, rfl⟩
    exact ⟨y, by
      change glMatEquiv (ZMod 2) 2 (res.obj Rb) ((H.ι.app Rb).hom y) = x
      rw [hy]
      exact glMatEquiv_ιB (ZMod 2) (res.obj Rb) ⟨x, hx⟩⟩
  have step1 : ∀ h : H.group.obj Rb,
      ((glMatEquiv (ZMod 2) 2 (res.obj Rb) ((H.ι.app Rb).hom h) :
        (Matrix (Fin 2) (Fin 2) (res.obj Rb))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj Rb)) 1 0 = 0 :=
    fun h => upper_of_isSolvable (F := Kb) φH.range hBM (φH h) ⟨h, rfl⟩
  let Fh := H.group ⋙ forget GrpCat
  let c := Fh.corepresentableBy
  let X := Fh.coreprX
  let u : H.group.obj X := c.homEquiv (𝟙 X)
  have hnat : ∀ {Y : CommAlgCat Kb} (φ : X ⟶ Y),
      (H.ι.app Y).hom (c.homEquiv φ) = ((res ⋙ GL2 (ZMod 2)).map φ).hom ((H.ι.app X).hom u) := by
    intro Y φ
    have : c.homEquiv φ = Fh.map φ u := by
      rw [← c.homEquiv_comp, Category.id_comp]
    rw [this]
    exact NatTrans.naturality_apply (Functor.whiskerRight H.ι (forget GrpCat)) φ u
  let z : X := ((glMatEquiv (ZMod 2) 2 (res.obj X) ((H.ι.app X).hom u) :
    (Matrix (Fin 2) (Fin 2) (res.obj X))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj X)) 1 0
  have hmat : ∀ {Y : CommAlgCat Kb} (φ : X ⟶ Y),
      ((glMatEquiv (ZMod 2) 2 (res.obj Y) ((H.ι.app Y).hom (c.homEquiv φ)) :
        (Matrix (Fin 2) (Fin 2) (res.obj Y))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj Y)) 1 0 =
        φ.hom z := by
    intro Y φ
    rw [hnat]
    have := glMatEquiv_map (ZMod 2) 2 ((res.map φ).hom) ((H.ι.app X).hom u)
    exact congrArg (fun g : (Matrix (Fin 2) (Fin 2) (res.obj Y))ˣ =>
      (g : Matrix (Fin 2) (Fin 2) (res.obj Y)) 1 0) this
  have hft : Algebra.FiniteType Kb X := hHs.1
  have hred : IsReduced X := by
    have h2 : IsReduced (AlgebraicClosure Kb ⊗[Kb] X) :=
      (Algebra.isGeometricallyReduced_field_iff _ _).mp hHs.2
    exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := Kb)
      (A := AlgebraicClosure Kb) (B := X))
      (Algebra.TensorProduct.includeRight_injective (algebraMap Kb _).injective)
  have : IsJacobsonRing X := isJacobsonRing_of_finiteType (A := Kb)
  have hmax : ∀ Mx : Ideal X, Mx.IsMaximal → z ∈ Mx := by
    intro Mx hM
    let L := X ⧸ Mx
    let _ : Field L := Ideal.Quotient.field Mx
    have : Module.Finite Kb L := finite_of_finite_type_of_isJacobsonRing _ _
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Kb) (K := L)
    let eL := AlgEquiv.ofBijective (Algebra.ofId Kb L) hbij
    let ψ : X →ₐ[Kb] Kb := eL.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ Mx)
    have h0 := step1 (c.homEquiv (CommAlgCat.ofHom ψ : X ⟶ Rb))
    have h0' : ψ z = 0 := (hmat (Y := Rb) (CommAlgCat.ofHom ψ)).symm.trans h0
    have h4 : Ideal.Quotient.mkₐ Kb Mx z = 0 := by
      have := congrArg eL h0'
      rw [map_zero] at this
      exact (eL.apply_symm_apply _).symm.trans this
    exact (Ideal.Quotient.eq_zero_iff_mem (I := Mx)).mp h4
  have hrad : (⊥ : Ideal X).IsRadical := fun x ⟨k, hk⟩ =>
    Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨k, Ideal.mem_bot.mp hk⟩)
  have hz : z ∈ (⊥ : Ideal X).jacobson := Ideal.mem_sInf.mpr fun M ⟨_, hM⟩ => hmax M hM
  rw [IsJacobsonRing.out this hrad, Ideal.mem_bot] at hz
  rintro _ ⟨y, rfl⟩
  have hy : y = c.homEquiv (c.homEquiv.symm y) := (Equiv.apply_symm_apply _ _).symm
  have h10 : ((glMatEquiv (ZMod 2) 2 (res.obj R) ((H.ι.app R).hom y) :
      (Matrix (Fin 2) (Fin 2) (res.obj R))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj R)) 1 0 = 0 := by
    rw [hy, hmat, hz]
    exact map_zero _
  exact ⟨⟨glMatEquiv (ZMod 2) 2 (res.obj R) ((H.ι.app R).hom y), h10⟩,
    (glMatEquiv (ZMod 2) 2 (res.obj R)).symm_apply_apply _⟩

/-- The identity representation `GL₂ → GL_{𝔽₂²}` is faithful. -/
theorem isFaithful_id :
    Representation.IsFaithful
      (𝟙 (GL2 (ZMod 2)) : Representation (GL2 (ZMod 2)) (Fin 2 → ZMod 2)) := by
  refine isClosedEmbedding_of_corep (glCorep (ZMod 2) 2) (glCorep (ZMod 2) 2) _ ?_
  intro y
  refine ⟨y, ?_⟩
  simp only [Functor.comp_obj, NatTrans.id_app, GrpCat.hom_id, MonoidHom.id_apply,
      Equiv.symm_apply_apply, CommAlgCat.hom_id, AlgHom.coe_id, id_eq]

/-- In an algebra over `𝔽̄₂`, a unipotent element has `2`-power order. -/
theorem exists_pow_eq_one_of_isNilpotent {E : Type} [Ring E]
    [Algebra (AlgebraicClosure (ZMod 2)) E] {x : E} (hx : IsNilpotent (x - 1)) :
    ∃ m : ℕ, x ^ (2 ^ m) = 1 := by
  obtain ⟨N, hN⟩ := hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have : CharP E 2 :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure (ZMod 2)) E).injective 2
  refine ⟨N, ?_⟩
  have hle : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
  have h0 : (x - 1) ^ (2 ^ N) = 0 := pow_eq_zero_of_le hle hN
  rw [sub_pow_char_pow_of_commute 2 N (Commute.one_right x), one_pow, sub_eq_zero] at h0
  exact h0

end Borel

section Smooth

variable (K : Type) [Field K]

/-- The polynomial ring `K[x₀₀, x₀₁, x₁₀, x₁₁]` in the entries. -/
abbrev entPoly : Type := MvPolynomial (Fin 2 × Fin 2) K

/-- The determinant `x₀₀ x₁₁ - x₀₁ x₁₀`. -/
def detPoly : entPoly K :=
  Matrix.det (Matrix.of fun i j => (MvPolynomial.X (i, j) : entPoly K))

/-- The coordinate ring `K[x_{ij}][det⁻¹]` of `GL₂`. -/
abbrev locRing : Type := Localization.Away (detPoly K)

/-- The generic matrix over `K[x_{ij}][det⁻¹]`. -/
def locMat : Matrix (Fin 2) (Fin 2) (locRing K) :=
  Matrix.of fun i j => algebraMap (entPoly K) (locRing K) (MvPolynomial.X (i, j))

/-- An algebra map sends `det` to the determinant of the images. -/
theorem det_map_aeval {Y : Type} [CommRing Y] [Algebra K Y] (f : entPoly K →ₐ[K] Y) :
    f (detPoly K) = (Matrix.of fun i j => f (MvPolynomial.X (i, j))).det := by
  rw [detPoly, AlgHom.map_det]
  rfl

/-- The determinant of the generic matrix. -/
theorem locMat_det : (locMat K).det = algebraMap (entPoly K) (locRing K) (detPoly K) := by
  simp only [detPoly, RingHom.map_det]
  rfl

/-- The generic matrix is invertible. -/
theorem isUnit_det_locMat : IsUnit (locMat K).det := by
  rw [locMat_det]
  exact IsLocalization.Away.algebraMap_isUnit (detPoly K)

/-- Its image under an algebra map is invertible. -/
theorem isUnit_det_map {Y : Type} [CommRing Y] [Algebra K Y] (f : locRing K →ₐ[K] Y) :
    IsUnit (f.toRingHom.mapMatrix (locMat K)).det := by
  rw [← RingHom.map_det]
  exact (isUnit_det_locMat K).map _

/-- `Hom_K(K[x_{ij}][det⁻¹], Y) ≃ GL₂(Y)`. -/
def locPoints (Y : Type) [CommRing Y] [Algebra K Y] :
    (locRing K →ₐ[K] Y) ≃ (Matrix (Fin 2) (Fin 2) Y)ˣ where
  toFun f := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_map K f)).unit
  invFun g := IsLocalization.Away.liftAlgHom (detPoly K)
    (f := MvPolynomial.aeval fun ij => (g : Matrix (Fin 2) (Fin 2) Y) ij.1 ij.2) (by
      rw [det_map_aeval]
      convert (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
      ext i j
      simp only [MvPolynomial.aeval_X, Matrix.of_apply])
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (detPoly K))
    apply MvPolynomial.algHom_ext
    intro ij
    change IsLocalization.lift _ (algebraMap _ _ _) = _
    rw [IsLocalization.lift_eq]
    simp only [AlgHom.toRingHom_eq_coe, locMat, RingHom.mapMatrix_apply, RingHom.coe_coe,
        IsUnit.unit_spec, Matrix.map_apply, Matrix.of_apply, Prod.mk.eta, MvPolynomial.aeval_X,
        AlgHom.coe_comp, Function.comp_apply]
    rfl
  right_inv g := by
    apply Units.ext
    ext i j
    change IsLocalization.lift _ (algebraMap (entPoly K) (locRing K) (MvPolynomial.X (i, j))) = _
    rw [IsLocalization.lift_eq]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]

/-- `det ≠ 0` (it is `1` at the identity). -/
theorem detPoly_ne_zero : detPoly K ≠ 0 := fun h => by
  have h1 := congrArg (MvPolynomial.aeval (R := K) fun ij : Fin 2 × Fin 2 =>
    (1 : Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) h
  rw [det_map_aeval, map_zero] at h1
  simp only [MvPolynomial.aeval_X, Matrix.det_fin_two, Fin.isValue, Matrix.of_apply,
      Matrix.one_apply_eq, mul_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      one_ne_zero, mul_zero, sub_zero] at h1

/-- `K[x_{ij}][det⁻¹]` is a domain. -/
instance : IsDomain (locRing K) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (detPoly_ne_zero K))

/-- `K[x_{ij}][det⁻¹]` is of finite type. -/
instance : Algebra.FiniteType K (locRing K) :=
  Algebra.FiniteType.trans (S := entPoly K) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (detPoly K)) (locRing K))

/-- `K̄ ⊗ K[x_{ij}] → K̄ ⊗ K[x_{ij}][det⁻¹]`. -/
abbrev locBaseMap : AlgebraicClosure K ⊗[K] entPoly K →ₐ[AlgebraicClosure K]
    AlgebraicClosure K ⊗[K] locRing K :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom K (entPoly K) (locRing K))

/-- `K̄ ⊗ K[x_{ij}][det⁻¹]` is reduced. -/
theorem isReduced_baseChange_locRing : IsReduced (AlgebraicClosure K ⊗[K] locRing K) := by
  let _ : Algebra (AlgebraicClosure K ⊗[K] entPoly K) (AlgebraicClosure K ⊗[K] locRing K) :=
    (locBaseMap K).toRingHom.toAlgebra
  have : IsScalarTower (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] entPoly K)
      (AlgebraicClosure K ⊗[K] locRing K) :=
    IsScalarTower.of_algebraMap_eq fun x => ((locBaseMap K).commutes x).symm
  have := IsLocalization.tensorProduct_tensorProduct_right K (AlgebraicClosure K)
    (Submonoid.powers (detPoly K)) (locRing K)
    (RingHom.ext fun x => Algebra.TensorProduct.map_tmul _ _ _ _)
  have : IsReduced (AlgebraicClosure K ⊗[K] entPoly K) :=
    isReduced_of_injective (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K))
      (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K)).injective
  exact isReduced_localizationPreserves
    ((Submonoid.powers (detPoly K)).map (Algebra.TensorProduct.includeRight (R := K)
      (A := AlgebraicClosure K))) (AlgebraicClosure K ⊗[K] locRing K) ‹_›

/-- `GL₂` is corepresented by `K[x_{ij}][det⁻¹]`. -/
def locCorep : (GL2 K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (locRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => (glMatEquiv K 2 Y).symm (locPoints K Y f.hom)
      invFun := fun g => CommAlgCat.ofHom ((locPoints K Y).symm (glMatEquiv K 2 Y g))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp only [MulEquiv.apply_symm_apply, Equiv.symm_apply_apply, ConcreteCategory.ofHom_hom]
      right_inv := fun g => by
        change (glMatEquiv K 2 Y).symm ((locPoints K Y) ((locPoints K Y).symm
          (glMatEquiv K 2 Y g))) = g
        rw [Equiv.apply_symm_apply]
        exact (glMatEquiv K 2 Y).symm_apply_apply (g : (Module.End Y (Y ⊗[K] (Fin 2 → K)))ˣ) }
  homEquiv_comp {Y Y'} f g := by
    apply (glMatEquiv K 2 Y').injective
    change glMatEquiv K 2 Y' ((glMatEquiv K 2 Y').symm _) =
      glMatEquiv K 2 Y' (Units.map (Module.End.baseChangeAlgHom f.hom)
        ((glMatEquiv K 2 Y).symm _))
    rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

/-- `GL₂` is smooth: `K[x_{ij}][det⁻¹]` is of finite type and geometrically reduced. -/
theorem isSmooth_GL2 : IsSmooth (GL2 K) := by
  let e' := CommAlgCat.algEquivOfIso (locCorep K).isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (locRing K))) e', ?_⟩
  have : Algebra.IsGeometricallyReduced K (locRing K) :=
    (Algebra.isGeometricallyReduced_field_iff _ _).mpr (isReduced_baseChange_locRing K)
  exact Algebra.IsGeometricallyReduced.of_injective e'.symm.toAlgHom e'.symm.injective

/-- `GL₂` is connected: `K[x_{ij}][det⁻¹]` is a domain. -/
theorem isConnected_GL2 : IsConnected (GL2 K) := by
  let e' := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (locCorep K).isoCoreprX).toRingEquiv
  exact e'.connectedSpace_iff.mp inferInstance

end Smooth

section Reductive

local notation "F̄" => AlgebraicClosure (ZMod 2)

/-- `2 = 0` in `𝔽̄₂`. -/
theorem two_eq_zero_closure : (2 : F̄) = 0 := by
  have : CharP F̄ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  exact CharTwo.two_eq_zero

/-- A normal subgroup of `GL₂(𝔽̄₂)` of matrices of trace `0` and determinant `1` is
trivial (a non-identity one gives, conjugated by `diag(s, s⁻¹)`, `u(1)`, `l(1)`, a product of
non-zero trace). -/
theorem eq_one_of_normal (S : Subgroup (Matrix (Fin 2) (Fin 2) F̄)ˣ) (hn : S.Normal)
    (ht : ∀ M ∈ S, (M : Matrix (Fin 2) (Fin 2) F̄).trace = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) F̄).det = 1) (M : (Matrix (Fin 2) (Fin 2) F̄)ˣ)
    (hM : M ∈ S) : M = 1 := by
  classical
  have h2 := two_eq_zero_closure
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F̄)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  have hs4 : s ^ 4 + 1 ≠ 0 := by
    have : s ^ 4 + 1 = (s + 1) ^ 4 := by linear_combination (-(2 * s ^ 3) - 3 * s ^ 2 - 2 * s) * h2
    rw [this]
    refine pow_ne_zero _ fun h => hs.2 ?_
    linear_combination h - h2
  have hbc : ∀ N ∈ S,
      (N : Matrix (Fin 2) (Fin 2) F̄) 0 1 * (N : Matrix (Fin 2) (Fin 2) F̄) 1 0 = 0 := by
    intro N hN
    have hP := (ht _ (S.mul_mem hN (hn.conj_mem N hN (dg s hs.1)))).1
    have hN1 := (ht N hN).1
    simp only [Units.val_mul, dg, bmat] at hP
    rw [Matrix.eta_fin_two (N : Matrix (Fin 2) (Fin 2) F̄)] at hP hN1
    simp only [Fin.isValue, Units.val_mk0, Units.val_inv_eq_inv_val, Matrix.cons_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
        Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.tail_cons, zero_smul,
        Matrix.empty_vecMul, add_zero, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
        neg_zero, zero_mul, inv_inv, Units.inv_mk, mul_zero, Matrix.add_cons,
        Matrix.empty_add_empty, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one] at hP hN1
    have hs0 := hs.1
    have : (N : Matrix (Fin 2) (Fin 2) F̄) 0 1 * (N : Matrix (Fin 2) (Fin 2) F̄) 1 0 *
        (s ^ 4 + 1) = 0 := by
      field_simp at hP
      linear_combination hP - s ^ 2 * ((N : Matrix (Fin 2) (Fin 2) F̄) 0 0 +
        (N : Matrix (Fin 2) (Fin 2) F̄) 1 1) * hN1 + (N : Matrix (Fin 2) (Fin 2) F̄) 0 0 *
        (N : Matrix (Fin 2) (Fin 2) F̄) 1 1 * s ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_right hs4
  have hE2 := hbc M hM
  have hL := hbc _ (hn.conj_mem M hM (lo 1))
  have hU := hbc _ (hn.conj_mem M hM (up 1))
  obtain ⟨hN1, hdet⟩ := ht M hM
  simp only [Units.val_mul] at hL hU
  rw [Matrix.eta_fin_two (M : Matrix (Fin 2) (Fin 2) F̄)] at hL hU hN1 hdet
  simp only [lo, Fin.isValue, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul,
      Matrix.empty_vecMul, add_zero, Matrix.add_cons, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Units.inv_mk, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      mul_zero, mul_one, zero_add, mul_neg, neg_add_rev, up, upHom, bmat, Units.val_one, inv_one,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Matrix.trace_fin_two,
      Matrix.det_fin_two] at hL hU hN1 hdet
  set a := (M : Matrix (Fin 2) (Fin 2) F̄) 0 0
  set b := (M : Matrix (Fin 2) (Fin 2) F̄) 0 1
  set c := (M : Matrix (Fin 2) (Fin 2) F̄) 1 0
  set d := (M : Matrix (Fin 2) (Fin 2) F̄) 1 1
  have hb : b = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by
    linear_combination (-1) * hL + hE2 + a * b * h2 - b * hN1)
  have hc : c = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by
    linear_combination (-1) * hU + hE2 + c * hN1 - a * c * h2)
  have ha : a = 1 := by
    have : (a - 1) ^ 2 = 0 := by linear_combination a * hN1 - hdet - a * h2 - c * hb
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hd : d = 1 := by linear_combination hN1 - ha - h2
  apply Units.ext
  rw [Matrix.eta_fin_two (M : Matrix (Fin 2) (Fin 2) F̄)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, Fin.isValue, mul_eq_zero, hb, hc, mul_zero,
      ha, hd, add_zero, neg_zero, add_neg_cancel, zero_add, neg_add_cancel, mul_one, sub_zero,
      Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Units.val_one, Matrix.one_apply_eq, b, a, c, d, Fin.mk_one,
      Matrix.cons_val_one, Nat.reduceAdd, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      one_ne_zero] at *

/-- Helper (Nullstellensatz): for a smooth `H → GL₂` over `𝔽₂`, an entry that is constant on the
`𝔽̄₂`-points is constant on all points. -/
theorem entry_eq_of_points {H : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] (hs : IsSmooth H) (ι : H ⟶ GL2 (ZMod 2))
    (i j : Fin 2) (e : ZMod 2)
    (h : ∀ x : H.obj (.of (ZMod 2) F̄), ((glMatEquiv (ZMod 2) 2 F̄ ((ι.app _).hom x) :
      (Matrix (Fin 2) (Fin 2) F̄)ˣ) : Matrix (Fin 2) (Fin 2) F̄) i j = algebraMap (ZMod 2) F̄ e)
    (R : CommAlgCat.{0} (ZMod 2)) (y : H.obj R) :
    ((glMatEquiv (ZMod 2) 2 R ((ι.app R).hom y) : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) i j = algebraMap (ZMod 2) R e := by
  let Fh := H ⋙ forget GrpCat
  let cH := Fh.corepresentableBy
  let X := Fh.coreprX
  let u : H.obj X := cH.homEquiv (𝟙 X)
  have hnat : ∀ {Y : CommAlgCat.{0} (ZMod 2)} (φ : X ⟶ Y),
      (ι.app Y).hom (cH.homEquiv φ) = ((GL2 (ZMod 2)).map φ).hom ((ι.app X).hom u) := by
    intro Y φ
    have : cH.homEquiv φ = Fh.map φ u := by
      rw [← cH.homEquiv_comp, Category.id_comp]
    rw [this]
    exact NatTrans.naturality_apply (Functor.whiskerRight ι (forget GrpCat)) φ u
  let a : X := ((glMatEquiv (ZMod 2) 2 X ((ι.app X).hom u) : (Matrix (Fin 2) (Fin 2) X)ˣ) :
    Matrix (Fin 2) (Fin 2) X) i j
  have hmat : ∀ {Y : CommAlgCat.{0} (ZMod 2)} (φ : X ⟶ Y),
      ((glMatEquiv (ZMod 2) 2 Y ((ι.app Y).hom (cH.homEquiv φ)) :
        (Matrix (Fin 2) (Fin 2) Y)ˣ) : Matrix (Fin 2) (Fin 2) Y) i j = φ.hom a := by
    intro Y φ
    rw [hnat]
    have := glMatEquiv_map (ZMod 2) 2 φ.hom ((ι.app X).hom u)
    exact congrArg (fun g : (Matrix (Fin 2) (Fin 2) Y)ˣ =>
      (g : Matrix (Fin 2) (Fin 2) Y) i j) this
  have hft : Algebra.FiniteType (ZMod 2) X := hs.1
  have hred : IsReduced (F̄ ⊗[ZMod 2] X) :=
    (Algebra.isGeometricallyReduced_field_iff _ _).mp hs.2
  have ha : a - algebraMap (ZMod 2) X e = 0 := by
    let B := F̄ ⊗[ZMod 2] X
    have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := F̄)
    let z : B := Algebra.TensorProduct.includeRight (a - algebraMap (ZMod 2) X e)
    have hmax : ∀ M : Ideal B, M.IsMaximal → z ∈ M := by
      intro M hM
      let L := B ⧸ M
      let _ : Field L := Ideal.Quotient.field M
      have : Module.Finite F̄ L := finite_of_finite_type_of_isJacobsonRing _ _
      have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F̄) (K := L)
      let eL := AlgEquiv.ofBijective (Algebra.ofId F̄ L) hbij
      let ψ : B →ₐ[F̄] F̄ := eL.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ M)
      let φ : X ⟶ CommAlgCat.of (ZMod 2) F̄ :=
        CommAlgCat.ofHom ((ψ.restrictScalars (ZMod 2)).comp Algebra.TensorProduct.includeRight)
      have h1 : φ.hom a = algebraMap (ZMod 2) F̄ e := (hmat φ).symm.trans (h _)
      have h3 : ψ z = 0 := by
        change φ.hom (a - algebraMap (ZMod 2) X e) = 0
        rw [map_sub, AlgHom.commutes, h1, sub_self]
      have h4 : Ideal.Quotient.mkₐ F̄ M z = 0 := by
        have := congrArg eL h3
        rw [map_zero] at this
        exact (eL.apply_symm_apply _).symm.trans this
      exact (Ideal.Quotient.eq_zero_iff_mem (I := M)).mp h4
    have hrad : (⊥ : Ideal B).IsRadical := by
      intro x hx
      obtain ⟨k, hk⟩ := hx
      exact Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨k, Ideal.mem_bot.mp hk⟩)
    have hz : z ∈ (⊥ : Ideal B).jacobson := Ideal.mem_sInf.mpr fun M hM => hmax M hM.2
    rw [IsJacobsonRing.out this hrad, Ideal.mem_bot] at hz
    have hinj := Algebra.TensorProduct.includeRight_injective (R := ZMod 2)
      (A := F̄) (B := X) (algebraMap (ZMod 2) _).injective
    exact hinj (hz.trans (map_zero _).symm)
  have hy : y = cH.homEquiv (cH.homEquiv.symm y) := (Equiv.apply_symm_apply _ _).symm
  rw [hy, hmat, sub_eq_zero.mp ha, AlgHom.commutes]

/-- In characteristic `2`, `x^(2^m) = 1` forces `x = 1` in `𝔽̄₂`. -/
theorem eq_one_of_pow_two_pow {x : F̄} {m : ℕ} (hx : x ^ 2 ^ m = 1) : x = 1 := by
  have : CharP F̄ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have h : (x - 1) ^ (2 ^ m) = 0 := by rw [sub_pow_char_pow, one_pow, hx, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero m two_ne_zero)).mp h)

/-- A matrix of `2`-power order in `GL₂(𝔽̄₂)` has trace `0` and determinant `1`. -/
theorem trace_det_of_pow {M : (Matrix (Fin 2) (Fin 2) F̄)ˣ} {m : ℕ} (hM : M ^ 2 ^ m = 1) :
    (M : Matrix (Fin 2) (Fin 2) F̄).trace = 0 ∧ (M : Matrix (Fin 2) (Fin 2) F̄).det = 1 := by
  have : CharP F̄ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have hv : (M : Matrix (Fin 2) (Fin 2) F̄) ^ 2 ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, hM, Units.val_one]
  refine ⟨?_, eq_one_of_pow_two_pow (by rw [← Matrix.det_pow, hv, Matrix.det_one])⟩
  have hn : IsNilpotent ((M : Matrix (Fin 2) (Fin 2) F̄) - 1) :=
    ⟨2 ^ m, by rw [sub_pow_char_pow_of_commute 2 m (Commute.one_right _), one_pow, hv, sub_self]⟩
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_eq_zero] at ht
  rw [ht]
  exact_mod_cast two_eq_zero_closure

/-- `GL₂` is linear: the identity representation on `𝔽₂²` is faithful. -/
theorem isLinear_GL2 : IsLinear (GL2 (ZMod 2)) :=
  ⟨Fin 2 → ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    𝟙 _, isFaithful_id⟩

end Reductive

section Torus

variable (K : Type) [Field K]

/-- `(t₀, t₁) ↦ diag(t₀, t₁)`. -/
def diagT (R : Type) [CommRing R] : (Fin 2 → Rˣ) →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun t := bmat (t 0) (t 1) 0
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp only [bmat,
      Pi.one_apply, Units.val_one, inv_one, neg_zero, mul_one, Fin.zero_eta, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, Fin.mk_one, Matrix.cons_val_one, Nat.reduceAdd, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne, one_ne_zero])
  map_mul' x y := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [bmat, Fin.isValue, Pi.mul_apply,
        Units.val_mul, mul_inv_rev, neg_zero, zero_mul, Fin.zero_eta, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.cons_val_one, mul_zero, add_zero, Fin.mk_one, zero_add])

/-- The diagonal torus `𝔾_m² → GL₂`. -/
def ιT : splitTorus K 2 ⟶ GL2 K where
  app R := GrpCat.ofHom ((glMatEquiv K 2 R).symm.toMonoidHom.comp (diagT R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv K 2 S).injective (by
      change glMatEquiv K 2 S ((glMatEquiv K 2 S).symm _) =
        glMatEquiv K 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul,
          MonoidHom.coe_mk, OneHom.coe_mk, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, AlgHom.toRingHom_eq_coe,
          RingHom.toMonoidHom_eq_coe, Units.map_mk, MonoidHom.coe_coe, RingHom.mapMatrix_apply,
          RingHom.coe_coe, Matrix.map_apply, Fin.mk_one, Matrix.cons_val_one, map_zero] <;> rfl))

/-- The matrix of `ιT` is diagonal. -/
theorem glMatEquiv_ιT (R : CommAlgCat.{0} K) (x : (splitTorus K 2).obj R) :
    glMatEquiv K 2 R (((ιT K).app R).hom x) = diagT R x :=
  MulEquiv.apply_symm_apply _ _

/-- The diagonal torus is a closed subgroup of `GL₂`. -/
theorem isClosedEmbedding_ιT : IsClosedEmbedding (ιT K) := by
  refine isClosedEmbedding_of_corep (splitTorusCorepresentableBy K 2) (glCorep K 2) _ ?_
  set A := MonoidAlgebra K (Multiplicative (Fin 2 → ℤ))
  set c' := (glCorep K 2).homEquiv.symm (((ιT K).app _).hom
    ((splitTorusCorepresentableBy K 2).homEquiv (𝟙 _)))
  let u : Fin 2 → Aˣ := (splitTorusCorepresentableBy K 2).homEquiv (𝟙 _)
  let M := diagT A u
  have hx : glMatEquiv K 2 _ (((ιT K).app _).hom
      ((splitTorusCorepresentableBy K 2).homEquiv (𝟙 _))) = M := glMatEquiv_ιT K _ _
  have hc : ∀ b i j, c'.hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then ((M⁻¹ : (Matrix (Fin 2) (Fin 2) A)ˣ) : Matrix _ _ _) i j
      else (M : Matrix (Fin 2) (Fin 2) A) i j := fun b i j => by
    rw [glCorep_symm_apply K 2 _ _ b i j]
    erw [hx]
  have hu : ∀ i, ((u i : Aˣ) : A) ∈ c'.hom.range ∧ (((u i)⁻¹ : Aˣ) : A) ∈ c'.hom.range := by
    intro i
    fin_cases i
    · exact ⟨⟨_, (hc false 0 0).trans rfl⟩, ⟨_, (hc true 0 0).trans rfl⟩⟩
    · exact ⟨⟨_, (hc false 1 1).trans rfl⟩, ⟨_, (hc true 1 1).trans rfl⟩⟩
  have hz : ∀ (w : Aˣ), (w : A) ∈ c'.hom.range → ((w⁻¹ : Aˣ) : A) ∈ c'.hom.range →
      ∀ n : ℤ, ((w ^ n : Aˣ) : A) ∈ c'.hom.range := by
    intro w h1 h2 n
    cases n with
    | ofNat k => rw [Int.ofNat_eq_coe, zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h1 k
    | negSucc k => rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; exact pow_mem h2 _
  have hS : ∀ m, MonoidAlgebra.of K _ m ∈ c'.hom.range := by
    intro m
    have hm : m = (Multiplicative.ofAdd (Pi.single 0 1)) ^ (m.toAdd 0) *
        (Multiplicative.ofAdd (Pi.single 1 1)) ^ (m.toAdd 1) := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
          zsmul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.intCast_apply, Int.cast_eq,
          Pi.single_eq_same, mul_one, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
          mul_zero, add_zero, Fin.mk_one, one_ne_zero, zero_add]
    have hv : MonoidAlgebra.of K _ m = (((u 0) ^ (m.toAdd 0) * (u 1) ^ (m.toAdd 1) : Aˣ) : A) := by
      have h1 : ∀ x, MonoidAlgebra.of K (Multiplicative (Fin 2 → ℤ)) x =
          (((MonoidAlgebra.of K (Multiplicative (Fin 2 → ℤ))).toHomUnits x : Aˣ) : A) :=
        fun _ => rfl
      rw [h1]
      conv_lhs => rw [hm]
      rw [map_mul, map_zpow, map_zpow]
      rfl
    rw [hv, Units.val_mul]
    exact mul_mem (hz _ (hu 0).1 (hu 0).2 _) (hz _ (hu 1).1 (hu 1).2 _)
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

end Torus

section Datum

local notation "F̄" => AlgebraicClosure (ZMod 2)
local notation "L̃" => SeparableClosure (AlgebraicClosure (ZMod 2))

variable (K : Type) [Field K]

/-- `U → B`, `x ↦ [[1, x], [0, 1]]`. -/
def ιUB : uFun K ⟶ bFun K where
  app R := GrpCat.ofHom ((upHom R).codRestrict (bSub R) fun _ => rfl)
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext (Units.ext (by
    ext i j
    change ((upHom S (Multiplicative.ofAdd (φ.hom (Multiplicative.toAdd x))) :
      (Matrix (Fin 2) (Fin 2) S)ˣ) : Matrix (Fin 2) (Fin 2) S) i j =
        φ.hom (((upHom R x : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) i j)
    fin_cases i <;> fin_cases j <;> simp only [upHom, bmat, Units.val_one, inv_one, mul_one,
        MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, map_one, Fin.mk_one,
        Matrix.cons_val_one, map_zero])))

/-- The matrix of `ιUB` is `[[1, x], [0, 1]]`. -/
theorem ιUB_val (R : CommAlgCat.{0} K) (x : (uFun K).obj R) :
    (((ιUB K).app R).hom x).1 = upHom R x :=
  rfl

/-- A point of `B` lies in `U` iff its diagonal is `1`. -/
theorem mem_range_ιUB {R : CommAlgCat.{0} K} (z : bSub R) :
    z ∈ ((ιUB K).app R).hom.range ↔ diagHom R z = 1 := by
  have hz : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := z.2
  constructor
  · rintro ⟨x, rfl⟩
    ext <;> simp only [diagHom, Fin.isValue, MonoidHom.coe_mk, OneHom.coe_mk, ιUB_val, upHom,
        bmat, Units.val_one, inv_one, mul_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Prod.fst_one,
        Prod.snd_one]
  · intro h
    have ha : (z.1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := congrArg Prod.fst h
    have hd : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := congrArg Prod.snd h
    refine ⟨Multiplicative.ofAdd ((z.1 : Matrix (Fin 2) (Fin 2) R) 0 1), ?_⟩
    apply Subtype.ext
    apply Units.ext
    show ((upHom R (Multiplicative.ofAdd ((z.1 : Matrix (Fin 2) (Fin 2) R) 0 1)) :
      (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) = z.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [upHom, bmat, Units.val_one, inv_one, mul_one,
        Fin.isValue, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Fin.zero_eta, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, ha, Fin.mk_one,
        Matrix.cons_val_one, hz, hd]

/-- `U → B` is a closed embedding. -/
theorem isClosedEmbedding_ιUB : IsClosedEmbedding (ιUB K) := by
  refine isClosedEmbedding_of_corep (uCorep K) (bCorep K) _ ?_
  set c' := (bCorep K).homEquiv.symm (((ιUB K).app _).hom ((uCorep K).homEquiv (𝟙 _)))
  have h1 : MonoidAlgebra.of K (Multiplicative ℕ) (Multiplicative.ofAdd 1) ∈ c'.hom.range :=
    ⟨MonoidAlgebra.of K BM (1, 1, Multiplicative.ofAdd 1), by
      show (MonoidAlgebra.lift K (uRing K) BM _) (MonoidAlgebra.of K BM _) = _
      rw [MonoidAlgebra.lift_of]
      simp only [bChar, Functor.comp_obj, uCorep, MonoidAlgebra.of_apply, ιUB_val, upHom, bmat,
          Units.val_one, inv_one, mul_one, MonoidHom.coe_mk, OneHom.coe_mk, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          IsUnit.unit_one, one_zpow, Matrix.cons_val_one, one_mul, toAdd_ofAdd, pow_one]
      rfl⟩
  have hS : ∀ m, MonoidAlgebra.of K (Multiplicative ℕ) m ∈ c'.hom.range := fun m => by
    have : m = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd m := by simp only [← ofAdd_nsmul,
        smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [this, map_pow]
    exact pow_mem h1 _
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

/-- `[[a, b], [0, d]]` is upper triangular. -/
theorem bmat_mem {R : Type} [CommRing R] (a d : Rˣ) (b : R) : bmat a d b ∈ bSub R := by
  show ((bmat a d b : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
  simp only [bmat, neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]

/-- `U(R)` is the kernel of the diagonal `B(R) → R × R`, so it is normal in `B(R)`. -/
theorem normal_range_ιUB (R : CommAlgCat.{0} K) : ((ιUB K).app R).hom.range.Normal := by
  have h : ((ιUB K).app R).hom.range = (diagHom R).ker := by
    ext z
    exact (mem_range_ιUB K z).trans MonoidHom.mem_ker.symm
  rw [h]
  exact (diagHom R).normal_ker

/-- The diagonal torus `A = 𝔾_m² ⊆ GL₂` over `𝔽₂`. -/
def torus : ClosedSubgroup (GL2 (ZMod 2)) where
  group := splitTorus (ZMod 2) 2
  ι := ιT (ZMod 2)
  isClosedEmbedding := isClosedEmbedding_ιT (ZMod 2)

/-- The upper unitriangular `N ≅ 𝔾_a`, a smooth connected normal subgroup of `B`. -/
def unipotentRadical : SmoothConnectedNormalSubgroup borel.group where
  group := uFun (ZMod 2)
  ι := ιUB (ZMod 2)
  isClosedEmbedding := isClosedEmbedding_ιUB (ZMod 2)
  isSmooth := isSmooth_of_corep (uCorep (ZMod 2))
  isConnected := isConnected_of_corep (uCorep (ZMod 2))
  normal R := normal_range_ιUB (ZMod 2) R

/-- An upper unitriangular point of `GL₂` has `(g - 1)² = 0`. -/
theorem isNilpotent_sub_one_of_upper (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R)
    (h00 : ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) 0 0 = 1)
    (h11 : ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) 1 1 = 1)
    (h10 : ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    IsNilpotent (Units.val (α := Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2))) g - 1) := by
  refine ⟨2, ?_⟩
  let e : Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2)) ≃+* Matrix (Fin 2) (Fin 2) R :=
    ((stdEquiv (ZMod 2) 2 R).conjRingEquiv).trans
      (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin 2)).toRingEquiv
  let gu : (Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2)))ˣ := g
  have hg : e (gu : Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2))) =
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) := rfl
  apply e.injective
  change e (((gu : Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2))) - 1) ^ 2) = e 0
  rw [map_pow, map_zero]
  erw [map_sub e, map_one e, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, sq, Matrix.mul_apply,
      Matrix.sub_apply, Fin.sum_univ_two, h00, Matrix.one_apply_eq, sub_self, mul_zero, ne_eq,
      zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, sub_zero, h10, one_ne_zero, add_zero,
      Matrix.zero_apply, Fin.mk_one, zero_mul, h11]

/-- `B = A ⋉ N` on points: `A(R) ≤ B(R)`, and `A(R)`, `N(R)` are complements in `B(R)`
(`[[a, b], [0, d]] = diag(a, d) · [[1, a⁻¹ b], [0, 1]]`). -/
theorem decomposition_borel (R : CommAlgCat.{0} (ZMod 2)) :
    (torus.ι.app R).hom.range ≤ (borel.ι.app R).hom.range ∧
      ((torus.ι.app R).hom.range.comap (borel.ι.app R).hom).IsComplement'
        (unipotentRadical.ι.app R).hom.range := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨diagT R t, bmat_mem _ _ _⟩, rfl⟩
  have hA : ∀ z : bSub R, z ∈ (torus.ι.app R).hom.range.comap (borel.ι.app R).hom ↔
      (z.1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
    intro z
    have hz : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := z.2
    constructor
    · rintro ⟨t, ht⟩
      have h := congrArg (glMatEquiv (ZMod 2) 2 R) ht
      erw [glMatEquiv_ιT, glMatEquiv_ιB] at h
      rw [← h]
      simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val_zero]
    · intro h01
      obtain ⟨ha, hd⟩ := isUnit_diag z.1 hz
      refine ⟨![ha.unit, hd.unit], (glMatEquiv (ZMod 2) 2 R).injective ?_⟩
      erw [glMatEquiv_ιT, glMatEquiv_ιB]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul,
          MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, IsUnit.unit_spec,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Matrix.of_apply,
          Matrix.cons_val', Fin.mk_one, h01, hz]
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro z hzA hzN
    have h01 := (hA z).mp hzA
    have hd := (mem_range_ιUB (ZMod 2) z).mp hzN
    have hz : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := z.2
    have ha0 : (z.1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := congrArg Prod.fst hd
    have hd1 : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := congrArg Prod.snd hd
    refine Subtype.ext (Units.ext ?_)
    show (z.1 : Matrix (Fin 2) (Fin 2) R) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, ha0,
        Matrix.one_apply_eq, Fin.mk_one, h01, ne_eq, zero_ne_one, not_false_eq_true,
        Matrix.one_apply_ne, hz, one_ne_zero, hd1]
  · ext z
    simp only [Set.mem_univ, iff_true]
    have hz : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := z.2
    obtain ⟨ha, hd⟩ := isUnit_diag z.1 hz
    let t : bSub R := ⟨bmat ha.unit hd.unit 0, bmat_mem _ _ _⟩
    let n : bSub R := ⟨bmat 1 1 (((ha.unit⁻¹ : Rˣ) : R) * (z.1 : Matrix (Fin 2) (Fin 2) R) 0 1),
      bmat_mem _ _ _⟩
    refine ⟨t, (hA t).mpr (by simp only [bmat, Fin.isValue, IsUnit.unit_spec, neg_zero, zero_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, t]), n,
      (mem_range_ιUB (ZMod 2) n).mpr (by ext <;> simp only [diagHom, Fin.isValue, bmat,
          Units.val_one, inv_one, mul_one, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
          Prod.fst_one, n, Prod.snd_one]), ?_⟩
    refine Subtype.ext (Units.ext ?_)
    show ((bmat ha.unit hd.unit 0 : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) *
      ((bmat 1 1 (((ha.unit⁻¹ : Rˣ) : R) * (z.1 : Matrix (Fin 2) (Fin 2) R) 0 1) :
        (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) = z.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [bmat, Fin.isValue, IsUnit.unit_spec, neg_zero,
        zero_mul, Units.val_one, inv_one, mul_one, Fin.zero_eta, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Fin.sum_univ_two, Matrix.cons_val_one, mul_zero, add_zero, Fin.mk_one, ← mul_assoc,
        IsUnit.mul_val_inv, one_mul, hz, zero_add]

/-- The points of a torus `T'` over `𝔽̄₂` commute: `T'(R)` injects into `T'(L ⊗ R)`,
`L` the separable closure, through a closed embedding into `GL₂`, and `T'_L ≅ 𝔾_m^n`. -/
theorem commute_of_isTorus
    (T' : ClosedSubgroup (CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) F̄ ⋙ GL2 (ZMod 2)))
    (hT' : IsTorus T'.group) (R : CommAlgCat.{0} F̄) (y y' : T'.group.obj R) :
    Commute ((T'.ι.app R).hom y) ((T'.ι.app R).hom y') := by
  obtain ⟨n, ⟨e⟩⟩ := hT'
  let res := CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) F̄
  let resL := CommAlgCat.restrictScalarsAlgebraMap F̄ L̃
  let S : CommAlgCat.{0} L̃ := CommAlgCat.of L̃ (L̃ ⊗[F̄] R)
  let f : R →ₐ[F̄] resL.obj S :=
    { toRingHom := (Algebra.TensorProduct.includeRight : R →ₐ[F̄] L̃ ⊗[F̄] R).toRingHom
      commutes' := fun r => (Algebra.TensorProduct.includeRight.commutes r).trans rfl }
  have hf : Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[F̄] L̃ ⊗[F̄] R) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F̄ L̃).injective
  let φ : R ⟶ resL.obj S := ConcreteCategory.ofHom (C := CommAlgCat F̄) f
  have hG : Function.Injective ((res ⋙ GL2 (ZMod 2)).map φ).hom := by
    intro a b hab
    apply (glMatEquiv (ZMod 2) 2 (res.obj R)).injective
    have h2 := (glMatEquiv_map (ZMod 2) 2 ((res.map φ).hom) a).symm.trans
      ((congrArg (glMatEquiv (ZMod 2) 2 (res.obj (resL.obj S))) hab).trans
        (glMatEquiv_map (ZMod 2) 2 ((res.map φ).hom) b))
    apply Units.ext
    ext i j
    have h3 := congrArg (fun u : (Matrix (Fin 2) (Fin 2) (res.obj (resL.obj S)))ˣ =>
      (u : Matrix (Fin 2) (Fin 2) (res.obj (resL.obj S))) i j) h2
    exact hf h3
  have hnat : ∀ a : T'.group.obj R, (T'.ι.app _).hom ((T'.group.map φ).hom a) =
      ((res ⋙ GL2 (ZMod 2)).map φ).hom ((T'.ι.app R).hom a) := fun a =>
    NatTrans.naturality_apply (Functor.whiskerRight T'.ι (forget GrpCat)) φ a
  have hT : Function.Injective (T'.group.map φ).hom := by
    intro a b hab
    apply injective_app_of_isClosedEmbedding T'.isClosedEmbedding R
    apply hG
    rw [← hnat, ← hnat, hab]
  have hcomm0 : ∀ u v : Fin n → (S : Type)ˣ, u * v = v * u := fun u v =>
    funext fun i => Units.ext (mul_comm ((u i : (S : Type)ˣ) : (S : Type)) (v i))
  have hc : ∀ a b : T'.group.obj (resL.obj S), a * b = b * a := fun a b =>
    (e.app S).groupIsoToMulEquiv.injective (by
      rw [map_mul, map_mul]
      exact hcomm0 _ _)
  have hyy : y * y' = y' * y := hT (by rw [map_mul, map_mul, hc])
  exact (Commute.map (hyy : Commute y y') (T'.ι.app R).hom)

/-- `m x = m` with `x - 1` a unit forces `m = 0`. -/
theorem eq_zero_of_mul_eq_self {A : Type} [CommRing A] {m x : A} (hx : IsUnit (x - 1))
    (h : m * x = m) : m = 0 :=
  hx.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, h, sub_self])

/-- `m = x m` with `x - 1` a unit forces `m = 0`. -/
theorem eq_zero_of_eq_mul_self {A : Type} [CommRing A] {m x : A} (hx : IsUnit (x - 1))
    (h : m = x * m) : m = 0 :=
  eq_zero_of_mul_eq_self hx (by rw [mul_comm]; exact h.symm)

/-- The diagonal torus is a maximal torus of `GL₂` over `𝔽₂`: a torus of `GL₂` over `𝔽̄₂`
containing it commutes with `diag(1, c)`, `c ≠ 0, 1`, so its points are diagonal. -/
theorem isMaximalTorus_torus : torus.IsMaximalTorus := by
  classical
  refine ⟨⟨2, TorusExample.isTorusOfRank_splitTorus (ZMod 2) 2⟩, ?_⟩
  intro T' hT' hle R
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F̄)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let res := CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) F̄
  let cu : (res.obj R)ˣ := Units.map (algebraMap F̄ R : F̄ →* R) (Units.mk0 c hc.1)
  let t0 : (splitTorus (ZMod 2) 2).obj (res.obj R) := ![1, cu]
  obtain ⟨y', hy'⟩ := hle R ⟨t0, rfl⟩
  rintro _ ⟨y, rfl⟩
  have hcomm := (commute_of_isTorus T' hT' R y y').eq
  rw [hy'] at hcomm
  let g : (Module.End (res.obj R) (res.obj R ⊗[ZMod 2] (Fin 2 → ZMod 2)))ˣ :=
    (T'.ι.app R).hom y
  let d : (Module.End (res.obj R) (res.obj R ⊗[ZMod 2] (Fin 2 → ZMod 2)))ˣ :=
    (torus.ι.app (res.obj R)).hom t0
  have hcomm' : g * d = d * g := hcomm
  have hM' := congrArg (glMatEquiv (ZMod 2) 2 (res.obj R)) hcomm'
  rw [map_mul, map_mul] at hM'
  have hD : glMatEquiv (ZMod 2) 2 (res.obj R) d = diagT _ t0 :=
    glMatEquiv_ιT (ZMod 2) (res.obj R) t0
  rw [hD] at hM'
  have hM := congrArg Units.val hM'
  rw [Units.val_mul, Units.val_mul] at hM
  set M := ((glMatEquiv (ZMod 2) 2 (res.obj R) g :
    (Matrix (Fin 2) (Fin 2) (res.obj R))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj R)) with hMdef
  have e01 := congrFun (congrFun hM 0) 1
  have e10 := congrFun (congrFun hM 1) 0
  simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.cons_val_zero, Units.val_one, Matrix.cons_val_one, Matrix.cons_val, Units.coe_map,
      Units.val_mk0, MonoidHom.coe_coe, inv_one, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, mul_zero, zero_add, one_mul,
      add_zero, mul_one, t0, cu] at e01 e10
  have hu : IsUnit (algebraMap F̄ R (c - 1)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc.2)).map _
  rw [map_sub, map_one] at hu
  have h01 : M 0 1 = 0 := eq_zero_of_mul_eq_self hu e01
  have h10 : M 1 0 = 0 := eq_zero_of_eq_mul_self hu e10
  obtain ⟨ha, hd⟩ := isUnit_diag _ h10
  refine ⟨![ha.unit, hd.unit], (glMatEquiv (ZMod 2) 2 (res.obj R)).injective
    ((glMatEquiv_ιT (ZMod 2) (res.obj R) _).trans ?_)⟩
  apply Units.ext
  show _ = M
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, IsUnit.unit_spec,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Matrix.of_apply,
      Matrix.cons_val', Fin.mk_one, h01, h10] <;> rfl

end Datum

section ParabolicData

open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints TensorProduct

local notation "F̄" => AlgebraicClosure (ZMod 2)
local notation "resF" => CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))

/-- Points of `(GL₂)_{𝔽̄₂}` are the `𝔽̄₂`-algebra maps out of `glRing 𝔽̄₂ 2`. -/
def glBarEquiv (Y : CommAlgCat.{0} F̄) :
    ((resF ⋙ GL2 (ZMod 2)) ⋙ forget GrpCat).obj Y ≃ (glRing F̄ 2 →ₐ[F̄] Y) :=
  (glMatEquiv (ZMod 2) 2 ((resF).obj Y)).toEquiv.trans (glPoints F̄ 2 Y).symm

/-- `(GL₂)_{𝔽̄₂}` is corepresented by `glRing 𝔽̄₂ 2`. -/
def glBarCorep : ((resF ⋙ GL2 (ZMod 2)) ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of F̄ (glRing F̄ 2)) where
  homEquiv {Y} :=
    { toFun := fun f => (glBarEquiv Y).symm f.hom
      invFun := fun g => CommAlgCat.ofHom (glBarEquiv Y g)
      left_inv := fun f => CommAlgCat.hom_ext ((glBarEquiv Y).apply_symm_apply f.hom)
      right_inv := fun g => (glBarEquiv Y).symm_apply_apply g }
  homEquiv_comp {Y Y'} f g := by
    apply (glMatEquiv (ZMod 2) 2 ((resF).obj Y')).injective
    refine (MulEquiv.apply_symm_apply (glMatEquiv (ZMod 2) 2 ((resF).obj Y')) _).trans ?_
    refine Eq.trans ?_ (glMatEquiv_map (ZMod 2) 2 ((resF).map f).hom _).symm
    erw [MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

/-- The value of `glBarCorep⁻¹(g)` on a generator. -/
theorem glBarCorep_symm_apply (Y : CommAlgCat.{0} F̄)
    (g : ((resF ⋙ GL2 (ZMod 2)) ⋙ forget GrpCat).obj Y) (b : Bool) (i j : Fin 2) :
    (glBarCorep.homEquiv.symm g).hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then (((glMatEquiv (ZMod 2) 2 ((resF).obj Y) g)⁻¹ :
        (Matrix (Fin 2) (Fin 2) ((resF).obj Y))ˣ) : Matrix (Fin 2) (Fin 2) ((resF).obj Y)) i j
      else ((glMatEquiv (ZMod 2) 2 ((resF).obj Y) g : (Matrix (Fin 2) (Fin 2) ((resF).obj Y))ˣ) :
        Matrix (Fin 2) (Fin 2) ((resF).obj Y)) i j := by
  cases b <;> exact (MvPolynomial.aeval_X _ _).trans (by rfl)

/-- The upper triangular Borel `B_{𝔽̄₂} → (GL₂)_{𝔽̄₂}`. -/
def ιBbar : bFun F̄ ⟶ resF ⋙ GL2 (ZMod 2) where
  app R := GrpCat.ofHom
    ((glMatEquiv (ZMod 2) 2 ((resF).obj R)).symm.toMonoidHom.comp (bSub R).subtype)
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv (ZMod 2) 2 ((resF).obj S)).injective (by
      change glMatEquiv (ZMod 2) 2 ((resF).obj S) ((glMatEquiv (ZMod 2) 2 ((resF).obj S)).symm _) =
        glMatEquiv (ZMod 2) 2 ((resF).obj S) (Units.map
          (Module.End.baseChangeAlgHom ((resF).map φ).hom)
          ((glMatEquiv (ZMod 2) 2 ((resF).obj R)).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      rfl))

/-- The matrix of `ιBbar` is the inclusion. -/
theorem glMatEquiv_ιBbar (R : CommAlgCat.{0} F̄) (x : (bFun F̄).obj R) :
    glMatEquiv (ZMod 2) 2 ((resF).obj R) ((ιBbar.app R).hom x) = x.1 :=
  MulEquiv.apply_symm_apply _ _

/-- `B_{𝔽̄₂} → (GL₂)_{𝔽̄₂}` is a closed embedding. -/
theorem isClosedEmbedding_ιBbar : IsClosedEmbedding ιBbar := by
  refine isClosedEmbedding_of_corep (bCorep F̄) glBarCorep _ ?_
  set c' := glBarCorep.homEquiv.symm ((ιBbar.app _).hom ((bCorep F̄).homEquiv (𝟙 _)))
  let M := bmat (Units.map (MonoidAlgebra.of F̄ BM) bmA) (Units.map (MonoidAlgebra.of F̄ BM) bmD)
    (MonoidAlgebra.of F̄ BM (1, 1, Multiplicative.ofAdd 1))
  have hx : glMatEquiv (ZMod 2) 2 _ ((ιBbar.app _).hom ((bCorep F̄).homEquiv (𝟙 _))) = M :=
    glMatEquiv_ιBbar _ _
  have hc : ∀ b i j, c'.hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then ((M⁻¹ : (Matrix (Fin 2) (Fin 2) (bRing F̄))ˣ) : Matrix _ _ _) i j
      else (M : Matrix (Fin 2) (Fin 2) (bRing F̄)) i j := fun b i j => by
    rw [glBarCorep_symm_apply _ _ b i j]
    exact congrArg (fun U : (Matrix (Fin 2) (Fin 2) (bRing F̄))ˣ =>
      if b then ((U⁻¹ : (Matrix (Fin 2) (Fin 2) (bRing F̄))ˣ) :
        Matrix (Fin 2) (Fin 2) (bRing F̄)) i j
      else (U : Matrix (Fin 2) (Fin 2) (bRing F̄)) i j) hx
  have hS : ∀ m, MonoidAlgebra.of F̄ BM m ∈ c'.hom.range := by
    let S : Submonoid BM :=
      { carrier := {m | MonoidAlgebra.of F̄ BM m ∈ c'.hom.range}
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, map_mul] at *
          exact mul_mem hx hy
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _ }
    refine bm_mem (S := S) ?_ ?_ ?_ ?_ ?_
    · exact ⟨_, (hc false 0 0).trans rfl⟩
    · exact ⟨_, (hc true 0 0).trans rfl⟩
    · exact ⟨_, (hc false 1 1).trans rfl⟩
    · exact ⟨_, (hc true 1 1).trans rfl⟩
    · exact ⟨_, (hc false 0 1).trans rfl⟩
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

/-- The upper triangular Borel of `(GL₂)_{𝔽̄₂}`. -/
def borelBar : ClosedSubgroup (resF ⋙ GL2 (ZMod 2)) where
  group := bFun F̄
  ι := ιBbar
  isClosedEmbedding := isClosedEmbedding_ιBbar

/-- The upper triangular `B_{𝔽̄₂}` is a Borel subgroup of `(GL₂)_{𝔽̄₂}`: a smooth connected
subgroup with solvable points containing it has lower left entry `0` on points over the algebraic
closure (`upper_of_isSolvable`), hence (Nullstellensatz) on all points. -/
theorem isBorel_borelBar : borelBar.IsBorel := by
  refine ⟨isSmooth_of_corep (bCorep F̄), isConnected_of_corep (bCorep F̄),
    isSolvable_bSub, ?_⟩
  intro H hHs _ hHsol hle R
  let Kb := AlgebraicClosure F̄
  let res := CommAlgCat.restrictScalarsAlgebraMap F̄ Kb
  let Rb : CommAlgCat Kb := CommAlgCat.of Kb Kb
  let φH : H.group.obj Rb →* (Matrix (Fin 2) (Fin 2) Kb)ˣ :=
    (glMatEquiv (ZMod 2) 2 ((resF).obj (res.obj Rb))).toMonoidHom.comp (H.ι.app Rb).hom
  have hsol : Group.IsSolvable φH.range :=
    Group.isSolvable_of_surjective φH.rangeRestrict_surjective
  have hBM : bSub Kb ≤ φH.range := by
    intro x hx
    obtain ⟨y, hy⟩ := hle Rb ⟨⟨x, hx⟩, rfl⟩
    exact ⟨y, by
      change glMatEquiv (ZMod 2) 2 ((resF).obj (res.obj Rb)) ((H.ι.app Rb).hom y) = x
      rw [hy]
      exact glMatEquiv_ιBbar (res.obj Rb) ⟨x, hx⟩⟩
  have step1 : ∀ h : H.group.obj Rb,
      ((glMatEquiv (ZMod 2) 2 ((resF).obj (res.obj Rb)) ((H.ι.app Rb).hom h) :
        (Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj Rb)))ˣ) :
          Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj Rb))) 1 0 = 0 :=
    fun h => upper_of_isSolvable (F := Kb) φH.range hBM (φH h) ⟨h, rfl⟩
  let Fh := H.group ⋙ forget GrpCat
  let c := Fh.corepresentableBy
  let X := Fh.coreprX
  let u : H.group.obj X := c.homEquiv (𝟙 X)
  have hnat : ∀ {Y : CommAlgCat Kb} (φ : X ⟶ Y),
      (H.ι.app Y).hom (c.homEquiv φ) =
        ((res ⋙ resF ⋙ GL2 (ZMod 2)).map φ).hom ((H.ι.app X).hom u) := by
    intro Y φ
    have : c.homEquiv φ = Fh.map φ u := by
      rw [← c.homEquiv_comp, Category.id_comp]
    rw [this]
    exact NatTrans.naturality_apply (Functor.whiskerRight H.ι (forget GrpCat)) φ u
  let z : X := ((glMatEquiv (ZMod 2) 2 ((resF).obj (res.obj X)) ((H.ι.app X).hom u) :
    (Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj X)))ˣ) :
      Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj X))) 1 0
  have hmat : ∀ {Y : CommAlgCat Kb} (φ : X ⟶ Y),
      ((glMatEquiv (ZMod 2) 2 ((resF).obj (res.obj Y)) ((H.ι.app Y).hom (c.homEquiv φ)) :
        (Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj Y)))ˣ) :
          Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj Y))) 1 0 =
        φ.hom z := by
    intro Y φ
    rw [hnat]
    have := glMatEquiv_map (ZMod 2) 2 (((resF).map (res.map φ)).hom) ((H.ι.app X).hom u)
    exact congrArg (fun g : (Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj Y)))ˣ =>
      (g : Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj Y))) 1 0) this
  have hft : Algebra.FiniteType Kb X := hHs.1
  have hred : IsReduced X := by
    have h2 : IsReduced (AlgebraicClosure Kb ⊗[Kb] X) :=
      (Algebra.isGeometricallyReduced_field_iff _ _).mp hHs.2
    exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := Kb)
      (A := AlgebraicClosure Kb) (B := X))
      (Algebra.TensorProduct.includeRight_injective (algebraMap Kb _).injective)
  have : IsJacobsonRing X := isJacobsonRing_of_finiteType (A := Kb)
  have hmax : ∀ Mx : Ideal X, Mx.IsMaximal → z ∈ Mx := by
    intro Mx hM
    let L := X ⧸ Mx
    let _ : Field L := Ideal.Quotient.field Mx
    have : Module.Finite Kb L := finite_of_finite_type_of_isJacobsonRing _ _
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Kb) (K := L)
    let eL := AlgEquiv.ofBijective (Algebra.ofId Kb L) hbij
    let ψ : X →ₐ[Kb] Kb := eL.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ Mx)
    have h0 := step1 (c.homEquiv (CommAlgCat.ofHom ψ : X ⟶ Rb))
    have h0' : ψ z = 0 := (hmat (Y := Rb) (CommAlgCat.ofHom ψ)).symm.trans h0
    have h4 : Ideal.Quotient.mkₐ Kb Mx z = 0 := by
      have := congrArg eL h0'
      rw [map_zero] at this
      exact (eL.apply_symm_apply _).symm.trans this
    exact (Ideal.Quotient.eq_zero_iff_mem (I := Mx)).mp h4
  have hrad : (⊥ : Ideal X).IsRadical := fun x ⟨k, hk⟩ =>
    Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨k, Ideal.mem_bot.mp hk⟩)
  have hz : z ∈ (⊥ : Ideal X).jacobson := Ideal.mem_sInf.mpr fun M ⟨_, hM⟩ => hmax M hM
  rw [IsJacobsonRing.out this hrad, Ideal.mem_bot] at hz
  rintro _ ⟨y, rfl⟩
  have hy : y = c.homEquiv (c.homEquiv.symm y) := (Equiv.apply_symm_apply _ _).symm
  have h10 : ((glMatEquiv (ZMod 2) 2 ((resF).obj (res.obj R)) ((H.ι.app R).hom y) :
      (Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj R)))ˣ) :
        Matrix (Fin 2) (Fin 2) ((resF).obj (res.obj R))) 1 0 = 0 := by
    rw [hy, hmat, hz]
    exact map_zero _
  exact ⟨⟨glMatEquiv (ZMod 2) 2 ((resF).obj (res.obj R)) ((H.ι.app R).hom y), h10⟩,
    (glMatEquiv (ZMod 2) 2 ((resF).obj (res.obj R))).symm_apply_apply _⟩

/-- The upper triangular Borel `B ⊆ GL₂` over `𝔽₂` is parabolic: smooth, and `B_{𝔽̄₂}` is a
Borel subgroup of `(GL₂)_{𝔽̄₂}`. -/
theorem isParabolic_borel : borel.IsParabolic :=
  ⟨isBorel_borel.1, borelBar, isBorel_borelBar, fun _ => by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.1, x.2⟩, rfl⟩⟩

end ParabolicData

section TorusRadical

open AlgebraicGeometry.AffineGroupScheme TensorProduct

variable (p : ℕ) [Fact p.Prime]

/-- The diagonal torus `𝔾_m²` is linear, through `diag : 𝔾_m² → GL₂`. -/
theorem isLinear_splitTorus : IsLinear (splitTorus (ZMod p) 2) :=
  ⟨Fin 2 → ZMod p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ιT (ZMod p), isClosedEmbedding_ιT (ZMod p)⟩

/-- In an algebra over `𝔽̄_p`, a unipotent element has `p`-power order. -/
theorem torus_exists_pow_eq_one {E : Type} [Ring E]
    [Algebra (AlgebraicClosure (ZMod p)) E] {x : E} (hx : IsNilpotent (x - 1)) :
    ∃ m : ℕ, x ^ (p ^ m) = 1 := by
  obtain ⟨N, hN⟩ := hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have : CharP E p :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure (ZMod p)) E).injective p
  refine ⟨N, ?_⟩
  have hle : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have h0 : (x - 1) ^ (p ^ N) = 0 := pow_eq_zero_of_le hle hN
  rw [sub_pow_char_pow_of_commute p N (Commute.one_right x), one_pow, sub_eq_zero] at h0
  exact h0

end TorusRadical

section Models

open AlgebraicGeometry.AffineGroupScheme TensorProduct

local notation "F̄" => AlgebraicClosure (ZMod 2)

/-- The centraliser of the diagonal torus `T` in `GL₂` over `𝔽₂` is `T`, scheme-theoretically:
a point `g ∈ GL₂(R)` commuting with `T` after every base change is diagonal (test against
`diag(1, c)` over `𝔽̄₂ ⊗ R`, `c ≠ 0, 1`, and use `R ↪ 𝔽̄₂ ⊗ R`). -/
theorem mem_range_torus_iff (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    g ∈ (torus.ι.app R).hom.range ↔ ∀ (S : CommAlgCat.{0} (ZMod 2)) (φ : R ⟶ S) a,
      Commute (((GL2 (ZMod 2)).map φ).hom g)
        ((((TorusExample.selfSub torus.group).ι ≫ torus.ι).app S).hom a) := by
  classical
  constructor
  · rintro ⟨t, rfl⟩ S φ a
    change _ * _ = _ * _
    apply (glMatEquiv (ZMod 2) 2 S).injective
    have hG : glMatEquiv (ZMod 2) 2 S (((GL2 (ZMod 2)).map φ).hom ((torus.ι.app R).hom t)) =
        Units.map (φ.hom.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom
          (diagT R t) :=
      (glMatEquiv_map (ZMod 2) 2 φ.hom _).trans (congrArg _ (glMatEquiv_ιT (ZMod 2) R t))
    have hD : glMatEquiv (ZMod 2) 2 S
        ((((TorusExample.selfSub torus.group).ι ≫ torus.ι).app S).hom a) = diagT S a :=
      glMatEquiv_ιT (ZMod 2) S a
    have hm : ∀ x y : (GL2 (ZMod 2)).obj S, glMatEquiv (ZMod 2) 2 S (x * y) =
        glMatEquiv (ZMod 2) 2 S x * glMatEquiv (ZMod 2) 2 S y := fun x y => map_mul _ x y
    rw [hm, hm, hG, hD]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, diagT, bmat, Fin.isValue,
          neg_zero, zero_mul, MonoidHom.coe_mk, OneHom.coe_mk, Units.map_mk, MonoidHom.coe_coe,
          RingHom.mapMatrix_apply, RingHom.coe_coe, Fin.zero_eta, Units.val_mul, Matrix.mul_apply,
          Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, mul_comm, Fin.sum_univ_two, Matrix.cons_val_one, map_zero,
          mul_zero, add_zero, Fin.mk_one, zero_add]
  · intro h
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F̄)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    let S : CommAlgCat.{0} (ZMod 2) := CommAlgCat.of (ZMod 2) (F̄ ⊗[ZMod 2] R)
    let f : R →ₐ[ZMod 2] F̄ ⊗[ZMod 2] R := Algebra.TensorProduct.includeRight
    have hf : Function.Injective f :=
      Algebra.TensorProduct.includeRight_injective (algebraMap (ZMod 2) F̄).injective
    let φ : R ⟶ S := CommAlgCat.ofHom f
    let cu : (F̄ ⊗[ZMod 2] R)ˣ :=
      Units.map (algebraMap F̄ (F̄ ⊗[ZMod 2] R) : F̄ →* _) (Units.mk0 c hc.1)
    let t0 : (splitTorus (ZMod 2) 2).obj S := ![1, cu]
    have hcomm : ((GL2 (ZMod 2)).map φ).hom g * (torus.ι.app S).hom t0 =
        (torus.ι.app S).hom t0 * ((GL2 (ZMod 2)).map φ).hom g := (h S φ t0).eq
    have hM' := congrArg (glMatEquiv (ZMod 2) 2 S) hcomm
    have hD : glMatEquiv (ZMod 2) 2 S ((torus.ι.app S).hom t0) = diagT _ t0 :=
      glMatEquiv_ιT (ZMod 2) S t0
    have hG : glMatEquiv (ZMod 2) 2 S (((GL2 (ZMod 2)).map φ).hom g) =
        Units.map (f.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom
          (glMatEquiv (ZMod 2) 2 R g) :=
      glMatEquiv_map (ZMod 2) 2 f g
    have hm : ∀ x y : (GL2 (ZMod 2)).obj S, glMatEquiv (ZMod 2) 2 S (x * y) =
        glMatEquiv (ZMod 2) 2 S x * glMatEquiv (ZMod 2) 2 S y := fun x y => map_mul _ x y
    rw [hm, hm, hD, hG] at hM'
    have hM := congrArg Units.val hM'
    rw [Units.val_mul, Units.val_mul] at hM
    set M := ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) with hMdef
    have e01 : f (M 0 1) * algebraMap F̄ (F̄ ⊗[ZMod 2] R) c = f (M 0 1) := by
      simpa only [Fin.isValue, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, Units.coe_map,
          MonoidHom.coe_coe, RingHom.mapMatrix_apply, RingHom.coe_coe, diagT, bmat, neg_zero,
          zero_mul, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, Units.val_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_mk0, inv_one, Units.coe_map_inv,
          Units.val_inv_eq_inv_val, map_inv₀, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
          Matrix.cons_val', Fin.sum_univ_two, mul_zero, zero_add, one_mul, add_zero, t0, cu,
          M] using
        congrFun (congrFun hM 0) 1
    have e10 : f (M 1 0) = algebraMap F̄ (F̄ ⊗[ZMod 2] R) c * f (M 1 0) := by
      simpa only [Fin.isValue, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, Units.coe_map,
          MonoidHom.coe_coe, RingHom.mapMatrix_apply, RingHom.coe_coe, diagT, bmat, neg_zero,
          zero_mul, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, Units.val_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_mk0, inv_one, Units.coe_map_inv,
          Units.val_inv_eq_inv_val, map_inv₀, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
          Matrix.cons_val', Fin.sum_univ_two, mul_one, mul_zero, add_zero, zero_add, t0, cu,
          M] using
        congrFun (congrFun hM 1) 0
    have hu : IsUnit (algebraMap F̄ (F̄ ⊗[ZMod 2] R) (c - 1)) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc.2)).map _
    rw [map_sub, map_one] at hu
    have h01 : M 0 1 = 0 := hf ((eq_zero_of_mul_eq_self hu e01).trans (map_zero f).symm)
    have h10 : M 1 0 = 0 := hf ((eq_zero_of_eq_mul_self hu e10).trans (map_zero f).symm)
    obtain ⟨ha, hd⟩ := isUnit_diag _ h10
    refine ⟨![ha.unit, hd.unit], (glMatEquiv (ZMod 2) 2 R).injective
      ((glMatEquiv_ιT (ZMod 2) R _).trans ?_)⟩
    apply Units.ext
    show _ = M
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul,
        MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, IsUnit.unit_spec,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Matrix.of_apply,
        Matrix.cons_val', Fin.mk_one, h01, h10] <;> rfl

/-- `GL₂(R)` and `1` are complements in `GL₂(R)`. -/
theorem isComplement_GL2 (R : CommAlgCat.{0} (ZMod 2)) :
    (((TorusExample.selfSub (GL2 (ZMod 2))).ι.app R).hom.range.comap
      ((TorusExample.selfSub (GL2 (ZMod 2))).ι.app R).hom).IsComplement'
      ((ReductiveExample.unitSubgroup (ZMod 2) (GL2 (ZMod 2))).ι.app R).hom.range := by
  have htop : ((TorusExample.selfSub (GL2 (ZMod 2))).ι.app R).hom.range = ⊤ :=
    MonoidHom.range_eq_top.mpr fun x => ⟨x, rfl⟩
  have hbot : ((ReductiveExample.unitSubgroup (ZMod 2) (GL2 (ZMod 2))).ι.app R).hom.range = ⊥ :=
    MonoidHom.range_one
  rw [htop, Subgroup.comap_top, hbot]
  exact Subgroup.isComplement'_top_bot

end Models

section RootSpace

variable {K : Type} [Field K]

/-- `ιT` is natural. -/
theorem ιT_map' {R S : CommAlgCat.{0} K} (φ : R ⟶ S) (x : (splitTorus K 2).obj R) :
    ((GL2 K).map φ).hom (((ιT K).app R).hom x) =
      ((ιT K).app S).hom (((splitTorus K 2).map φ).hom x) :=
  (congrArg (fun f => f.hom x) ((ιT K).naturality φ)).symm

/-- `ιU` is natural. -/
theorem ιU_map' {R S : CommAlgCat.{0} K} (φ : R ⟶ S) (x : (uFun K).obj R) :
    ((GL2 K).map φ).hom (((ιU K).app R).hom x) =
      ((ιU K).app S).hom (((uFun K).map φ).hom x) :=
  (congrArg (fun f => f.hom x) ((ιU K).naturality φ)).symm

/-- `diag(t₀, t₁) [[1, x], [0, 1]] = [[1, y], [0, 1]] diag(t₀, t₁)` for `y t₁ = t₀ x`. -/
theorem conj_ιU' (S : CommAlgCat.{0} K) (t : (splitTorus K 2).obj S)
    (x y : Multiplicative (S : Type))
    (hy : Multiplicative.toAdd y * ((t : Fin 2 → (S : Type)ˣ) 1 : (S : Type)) =
      ((t : Fin 2 → (S : Type)ˣ) 0 : (S : Type)) * Multiplicative.toAdd x) :
    ((ιT K).app S).hom t * ((ιU K).app S).hom x =
      ((ιU K).app S).hom y * ((ιT K).app S).hom t := by
  apply (glMatEquiv K 2 S).injective
  have hm : ∀ x y : (GL2 K).obj S, glMatEquiv K 2 S (x * y) =
      glMatEquiv K 2 S x * glMatEquiv K 2 S y := fun x y => map_mul _ x y
  have hD : glMatEquiv K 2 S (((ιT K).app S).hom t) = diagT S t := glMatEquiv_ιT K S t
  have hU : ∀ y : Multiplicative (S : Type),
      glMatEquiv K 2 S (((ιU K).app S).hom y) = upHom S y := fun y => glMatEquiv_ιU K S y
  simp only [hm, hU, hD]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul, MonoidHom.coe_mk, OneHom.coe_mk, upHom,
      Units.val_one, inv_one, mul_one, Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, mul_zero, add_zero, zero_add, one_mul]
  linear_combination -hy

variable (K) in
/-- The diagonal torus of `GL₂` over a field `K`. -/
def torusK : ClosedSubgroup (GL2 K) where
  group := splitTorus K 2
  ι := ιT K
  isClosedEmbedding := isClosedEmbedding_ιT K

variable (K) in
/-- `α = t₁/t₂` on the diagonal torus over `K`. -/
def alphaK : characterGroup (torusK K).group :=
  ⟨fun R => Pi.evalMonoidHom (fun _ => (R : Type)ˣ) 0 *
      (Pi.evalMonoidHom (fun _ => (R : Type)ˣ) 1)⁻¹,
    fun R S φ g => by
      change Units.map _ (g 0) * (Units.map _ (g 1))⁻¹ = Units.map _ (g 0 * (g 1)⁻¹)
      rw [map_mul, map_inv]⟩

/-- In `R[ε]`, `(c · w) a = b w` for `w ∈ εR` and `c a = b`. -/
theorem dual_aux {R : Type} [CommRing R] (c a b : R) (h : c * a = b) (w : DualNumber R)
    (hw : w.fst = 0) :
    TrivSqZeroExt.map (c • LinearMap.id) w * algebraMap R (DualNumber R) a =
      algebraMap R (DualNumber R) b * w := by
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_map, hw, zero_mul, mul_zero]
  · simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_map, hw,
      TrivSqZeroExt.snd_inl, smul_eq_mul, mul_zero, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_map,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, zero_add, ← h, TrivSqZeroExt.inl_mul, TrivSqZeroExt.fst_mul,
      MulOpposite.op_zero, smul_zero, add_zero]
    ring

/-- `K[ε] → R[ε]` keeps `εK` inside `εR`. -/
theorem fst_lift_eps {R : CommAlgCat.{0} K} (v : DualNumber K) (hv : v.fst = 0) :
    (DualNumber.lift ⟨(Algebra.ofId K (DualNumber R), DualNumber.eps), DualNumber.eps_mul_eps,
      fun _ => Commute.all _ _⟩ v).fst = 0 := by
  have h : v = v.snd • DualNumber.eps := by
    apply TrivSqZeroExt.ext
    · simp only [hv, TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_eq_mul, mul_zero]
    · simp only [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one]
  rw [h, map_smul, DualNumber.lift_apply_eps]
  simp only [TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero]

/-- `α(t) t₁ = t₀`. -/
theorem alphaK_mul (S : CommAlgCat.{0} K) (t : (splitTorus K 2).obj S) :
    ((alphaK K).1 S t : (S : Type)) * ((t : Fin 2 → (S : Type)ˣ) 1 : (S : Type)) =
      ((t : Fin 2 → (S : Type)ˣ) 0 : (S : Type)) := by
  rw [← Units.val_mul]
  exact congrArg Units.val (inv_mul_cancel_right ((t : Fin 2 → (S : Type)ˣ) 0) _)

/-- `ιU` maps `Lie(U)` into `Lie(GL₂)`. -/
theorem ιU_mem_lieAlgebraK {u : (uFun K).obj (.of K (DualNumber K))}
    (hu : u ∈ lieAlgebra (uFun K)) : ((ιU K).app _).hom u ∈ lieAlgebra (GL2 K) :=
  MonoidHom.mem_ker.mpr ((ιU_map' _ u).trans
    ((congrArg _ (MonoidHom.mem_ker.mp hu)).trans (map_one _)))

/-- The points `1 + bεE₁₂` of `Lie(U)` lie in `g_α`. -/
theorem mem_rootSpace_ιUK {u : (uFun K).obj (.of K (DualNumber K))}
    (hu : u ∈ lieAlgebra (uFun K)) :
    (⟨_, ιU_mem_lieAlgebraK hu⟩ : lieAlgebra (GL2 K)) ∈ (torusK K).rootSpace (alphaK K) := by
  have hu0 : (Multiplicative.toAdd u).fst = 0 :=
    congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hu)
  intro R s
  change (splitTorus K 2).obj R at s
  dsimp only [torusK]
  simp only [ιU_map']
  erw [ιT_map']
  apply mul_inv_eq_of_eq_mul
  apply conj_ιU'
  refine dual_aux _ _ _ (alphaK_mul R s) _ ?_
  exact fst_lift_eps _ hu0

/-- Left multiplication by `diag(s₀, s₁)` scales row `i` by `s_i`. -/
theorem diagT_mul_apply {A : Type} [CommRing A] (s : Fin 2 → Aˣ)
    (M : Matrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    ((diagT A s : Matrix (Fin 2) (Fin 2) A) * M) i j = (s i : A) * M i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul,
      MonoidHom.coe_mk, OneHom.coe_mk, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, add_zero, Fin.mk_one,
      zero_add]

/-- Right multiplication by `diag(s₀, s₁)` scales column `j` by `s_j`. -/
theorem mul_diagT_apply {A : Type} [CommRing A] (s : Fin 2 → Aˣ)
    (M : Matrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    (M * (diagT A s : Matrix (Fin 2) (Fin 2) A)) i j = M i j * (s j : A) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, diagT, bmat, neg_zero,
      zero_mul, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero, add_zero,
      Fin.mk_one, zero_add]

/-- The coordinates of a base change `𝔾_m²(f)`. -/
theorem val_splitTorus_map {A : CommAlgCat.{0} K} {B : Type} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (s : (splitTorus K 2).obj A) (k : Fin 2) :
    ((((splitTorus K 2).map (CommAlgCat.ofHom f)).hom s k : Bˣ) : B) =
      f ((s : Fin 2 → (A : Type)ˣ) k) :=
  rfl

/-- The matrix of `ιT` on a point over a `K`-algebra `A`. -/
theorem glMatEquiv_ιT_of {A : Type} [CommRing A] [Algebra K A]
    (t : (splitTorus K 2).obj (.of K A)) :
    glMatEquiv K 2 A (((ιT K).app (.of K A)).hom t) = diagT A (fun k => t k) :=
  glMatEquiv_ιT K (.of K A) t

/-- `glMatEquiv` on a base change `GL₂(f)`. -/
theorem glMatEquiv_GL2_ofHom {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (g : (GL2 K).obj (.of K A)) :
    glMatEquiv K 2 B (((GL2 K).map (CommAlgCat.ofHom f)).hom g) =
      Units.map (f.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) A →+* _).toMonoidHom
        (glMatEquiv K 2 A g) :=
  glMatEquiv_map K 2 f g

/-- The entry `N_ij` of `x = 1 + εN ∈ Lie(GL₂)`. -/
def lieEnt (x : lieAlgebra (GL2 K)) (i j : Fin 2) : K :=
  ((glMatEquiv K 2 (DualNumber K) x.1 : Matrix (Fin 2) (Fin 2) (DualNumber K)) i j).snd

/-- The weights of `T` on `Lie(GL₂)`, entrywise: `x = 1 + εN ∈ g_γ` gives
`s_i N_ij = γ(s) N_ij s_j`. -/
theorem entry_of_mem_rootSpace {γ : characterGroup (torusK K).group} {x : lieAlgebra (GL2 K)}
    (hx : x ∈ (torusK K).rootSpace γ) (R : CommAlgCat.{0} K) (s : (splitTorus K 2).obj R)
    (i j : Fin 2) :
    ((s i : (R : Type)ˣ) : (R : Type)) * algebraMap K R (lieEnt x i j) =
      (γ.1 R s : (R : Type)) * algebraMap K R (lieEnt x i j) * (s j : (R : Type)) := by
  have hR := hx R s
  dsimp only [torusK] at hR
  erw [ιT_map'] at hR
  have h0 := eq_mul_of_mul_inv_eq hR
  have h1 := congrArg (fun u => ((glMatEquiv K 2 (DualNumber R) u :
    Matrix (Fin 2) (Fin 2) (DualNumber R)) i j).snd) h0
  have hm : ∀ x y : (GL2 K).obj (.of K (DualNumber R)), glMatEquiv K 2 (DualNumber R) (x * y) =
      glMatEquiv K 2 (DualNumber R) x * glMatEquiv K 2 (DualNumber R) y := fun x y => map_mul _ x y
  have hD : glMatEquiv K 2 (DualNumber R) (((ιT K).app (.of K (DualNumber R))).hom
      (((splitTorus K 2).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom K R (DualNumber R)))).hom s)) =
        diagT (DualNumber R) (fun k => (((splitTorus K 2).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom K R (DualNumber R)))).hom s) k) :=
    glMatEquiv_ιT_of _
  rw [hm, hm, glMatEquiv_GL2_ofHom, glMatEquiv_GL2_ofHom, glMatEquiv_GL2_ofHom, hD] at h1
  simp only [Units.val_mul] at h1
  rw [diagT_mul_apply, mul_diagT_apply] at h1
  simp only [val_splitTorus_map] at h1
  simp only [IsScalarTower.coe_toAlgHom', TrivSqZeroExt.algebraMap_eq_inl',
      Algebra.algebraMap_self, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
      RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_coe, RingHom.mapMatrix_apply,
      RingHom.coe_coe, Matrix.map_apply, DualNumber.lift_apply_apply, Algebra.ofId_apply,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      DualNumber.snd_eps, smul_eq_mul, mul_one, DualNumber.fst_eps, MulOpposite.op_zero, smul_zero,
      add_zero, zero_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, mul_zero,
      AlgHom.coe_restrictScalars, map_add, TrivSqZeroExt.map_inl, map_mul, TrivSqZeroExt.fst_map,
      TrivSqZeroExt.snd_map, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h1
  simp only [lieEnt]
  linear_combination h1

/-- Two characters of the diagonal torus agree if they agree on all points. -/
theorem charK_ext {γ δ : characterGroup (torusK K).group}
    (h : ∀ (R : CommAlgCat.{0} K) (s : (splitTorus K 2).obj R), γ.1 R s = δ.1 R s) : γ = δ :=
  Subtype.ext (funext fun R => MonoidHom.ext fun s => h R s)

/-- A non-zero entry `N_ij` of `x ∈ g_γ` gives `γ(s) s_j = s_i` for all `s`. -/
theorem mul_eq_of_lieEnt_ne_zero {γ : characterGroup (torusK K).group} {x : lieAlgebra (GL2 K)}
    (hx : x ∈ (torusK K).rootSpace γ) {i j : Fin 2} (hij : lieEnt x i j ≠ 0)
    (R : CommAlgCat.{0} K) (s : (splitTorus K 2).obj R) :
    γ.1 R s * (s j) = s i := by
  have h := entry_of_mem_rootSpace hx R s i j
  have hu : IsUnit (algebraMap K R (lieEnt x i j)) := (isUnit_iff_ne_zero.mpr hij).map _
  apply Units.ext
  rw [Units.val_mul]
  apply hu.mul_right_cancel
  linear_combination -h

/-- A non-zero diagonal entry forces `γ = 1`. -/
theorem eq_one_of_lieEnt {γ : characterGroup (torusK K).group} {x : lieAlgebra (GL2 K)}
    (hx : x ∈ (torusK K).rootSpace γ) {i : Fin 2} (hi : lieEnt x i i ≠ 0) : γ = 1 :=
  charK_ext fun R s =>
    mul_right_cancel ((mul_eq_of_lieEnt_ne_zero hx hi R s).trans (one_mul _).symm)

/-- A non-zero entry `N_12` forces `γ = α`. -/
theorem eq_alphaK_of_lieEnt {γ : characterGroup (torusK K).group} {x : lieAlgebra (GL2 K)}
    (hx : x ∈ (torusK K).rootSpace γ) (h : lieEnt x 0 1 ≠ 0) : γ = alphaK K :=
  charK_ext fun R s => eq_mul_inv_of_mul_eq (mul_eq_of_lieEnt_ne_zero hx h R s)

/-- A non-zero entry `N_21` forces `γ = α⁻¹`. -/
theorem eq_alphaK_inv_of_lieEnt {γ : characterGroup (torusK K).group} {x : lieAlgebra (GL2 K)}
    (hx : x ∈ (torusK K).rootSpace γ) (h : lieEnt x 1 0 ≠ 0) : γ = (alphaK K)⁻¹ :=
  charK_ext fun R s => by
    change _ = (s 0 * (s 1)⁻¹)⁻¹
    rw [mul_inv_rev, inv_inv, ← mul_eq_of_lieEnt_ne_zero hx h R s, mul_inv_cancel_right]

/-- `αⁿ ≠ 1` for `n ≠ 0`: test at the unit `t` of `K[t^±]` and `s = (t, 1)`. -/
theorem alphaK_pow_ne_one {n : ℕ} (hn : n ≠ 0) : alphaK K ^ n ≠ 1 := by
  intro h
  let L : CommAlgCat.{0} K := .of K (MonoidAlgebra K (Multiplicative ℤ))
  let t : (L : Type)ˣ := (MonoidAlgebra.of K (Multiplicative ℤ)).toHomUnits (Multiplicative.ofAdd 1)
  have h1 := congrArg (fun χ : characterGroup (torusK K).group =>
    ((χ.1 L ![t, 1] : (L : Type)ˣ) : (L : Type))) h
  have h2 : ((alphaK K ^ n).1 L ![t, 1] : (L : Type)) = ((t ^ n : (L : Type)ˣ) : (L : Type)) := by
    change (((alphaK K).1 L ![t, 1]) ^ n : (L : Type)ˣ).val = _
    congr 2
    change t * 1⁻¹ = t
    rw [inv_one, mul_one]
  rw [h2] at h1
  have h3 : MonoidAlgebra.of K (Multiplicative ℤ) (Multiplicative.ofAdd (n : ℤ)) =
      MonoidAlgebra.of K (Multiplicative ℤ) 1 := by
    rw [map_one]
    refine Eq.trans ?_ h1
    rw [Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one]
  have h4 : ((n : ℤ)) = 0 := by
    simpa only [toAdd_ofAdd, toAdd_one] using
      congrArg Multiplicative.toAdd (MonoidAlgebra.of_injective h3)
  exact hn (by exact_mod_cast h4)

/-- A point of `Lie(GL₂)` is `1 + εN`: its entries have the identity as first part. -/
theorem fst_lieEnt (x : lieAlgebra (GL2 K)) (i j : Fin 2) :
    ((glMatEquiv K 2 (DualNumber K) x.1 : Matrix (Fin 2) (Fin 2) (DualNumber K)) i j).fst =
      (1 : Matrix (Fin 2) (Fin 2) K) i j := by
  have h : Units.map ((TrivSqZeroExt.fstHom K K K).toRingHom.mapMatrix :
      Matrix (Fin 2) (Fin 2) (DualNumber K) →+* _).toMonoidHom
        (glMatEquiv K 2 (DualNumber K) x.1) = 1 :=
    (glMatEquiv_GL2_ofHom (TrivSqZeroExt.fstHom K K K) x.1).symm.trans
      ((congrArg (glMatEquiv K 2 K) (MonoidHom.mem_ker.mp x.2)).trans (map_one _))
  have h2 := congrArg (fun u : (Matrix (Fin 2) (Fin 2) K)ˣ => (u : Matrix (Fin 2) (Fin 2) K) i j) h
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, Units.coe_map,
      MonoidHom.coe_coe, RingHom.mapMatrix_apply, RingHom.coe_coe, Matrix.map_apply,
      TrivSqZeroExt.fstHom_apply, Units.val_one] using h2

/-- A point of `Lie(GL₂)` is determined by its entries `N_ij`. -/
theorem lie_ext {x y : lieAlgebra (GL2 K)} (h : ∀ i j, lieEnt x i j = lieEnt y i j) : x = y := by
  apply Subtype.ext
  apply (glMatEquiv K 2 (DualNumber K)).injective
  apply Units.ext
  exact Matrix.ext fun i j =>
    TrivSqZeroExt.ext ((fst_lieEnt x i j).trans (fst_lieEnt y i j).symm) (h i j)

/-- The entries of `1 ∈ Lie(GL₂)` vanish. -/
theorem lieEnt_one (i j : Fin 2) : lieEnt (1 : lieAlgebra (GL2 K)) i j = 0 := by
  have h : glMatEquiv K 2 (DualNumber K) (1 : lieAlgebra (GL2 K)).1 = 1 := map_one _
  simp only [lieEnt, h]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Units.val_one,
      Matrix.one_apply_eq, TrivSqZeroExt.snd_one, Fin.mk_one, Nat.reduceAdd, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne, TrivSqZeroExt.snd_zero, one_ne_zero]

/-- The entries of `ιU(u) = [[1, u], [0, 1]]`. -/
theorem lieEnt_ιU {u : (uFun K).obj (.of K (DualNumber K))} (hu : u ∈ lieAlgebra (uFun K))
    (i j : Fin 2) :
    lieEnt ⟨_, ιU_mem_lieAlgebraK hu⟩ i j =
      if i = 0 ∧ j = 1 then (Multiplicative.toAdd (u : Multiplicative (DualNumber K))).snd
      else 0 := by
  have h : glMatEquiv K 2 (DualNumber K) (((ιU K).app (.of K (DualNumber K))).hom u) =
      upHom (DualNumber K) u :=
    glMatEquiv_ιU K _ u
  simp only [lieEnt, h]
  fin_cases i <;> fin_cases j <;> simp only [upHom, bmat, Units.val_one, inv_one, mul_one,
      MonoidHom.coe_mk, OneHom.coe_mk, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, TrivSqZeroExt.snd_one,
      zero_ne_one, and_false, ↓reduceIte, Fin.mk_one, Matrix.cons_val_one, and_self,
      TrivSqZeroExt.snd_zero, one_ne_zero, and_true]
  all_goals rfl

/-- The roots of the diagonal torus are among `α, α⁻¹`. -/
theorem eq_or_of_isRoot {γ : characterGroup (torusK K).group} (h : (torusK K).IsRoot γ) :
    γ = alphaK K ∨ γ = (alphaK K)⁻¹ := by
  obtain ⟨h1, x, hx, hx1⟩ := h
  by_contra hne
  simp only [not_or] at hne
  refine hx1 (lie_ext fun i j => ?_)
  rw [lieEnt_one]
  by_contra hij
  fin_cases i <;> fin_cases j
  · exact h1 (eq_one_of_lieEnt hx hij)
  · exact hne.1 (eq_alphaK_of_lieEnt hx hij)
  · exact hne.2 (eq_alphaK_inv_of_lieEnt hx hij)
  · exact h1 (eq_one_of_lieEnt hx hij)

/-- `α ≠ 1`. -/
theorem alphaK_ne_one : alphaK K ≠ 1 := by
  simpa only [pow_one] using alphaK_pow_ne_one (K := K) one_ne_zero

/-- `α³ ≠ 1`. -/
theorem alphaK_pow_three_ne_one : alphaK K ^ 3 ≠ 1 := alphaK_pow_ne_one (by norm_num)

/-- `α` is not a product of two of `α, α⁻¹`. -/
theorem mul_ne_alphaK {β δ : characterGroup (torusK K).group}
    (hβ : β = alphaK K ∨ β = (alphaK K)⁻¹) (hδ : δ = alphaK K ∨ δ = (alphaK K)⁻¹) :
    β * δ ≠ alphaK K := by
  intro h
  rcases hβ with rfl | rfl <;> rcases hδ with rfl | rfl
  · exact alphaK_ne_one (mul_eq_left.mp h)
  · exact alphaK_ne_one (by rw [← h, mul_inv_cancel])
  · exact alphaK_ne_one (by rw [← h, inv_mul_cancel])
  · refine alphaK_pow_three_ne_one (K := K) ?_
    calc alphaK K ^ 3 = ((alphaK K)⁻¹ * (alphaK K)⁻¹)⁻¹ * alphaK K := by group
      _ = 1 := by rw [h, inv_mul_cancel]

/-- `g_α ⊆ Lie(U)`: the entries of `x ∈ g_α` vanish off `(1, 2)`. -/
theorem lieEnt_eq_zero_of_mem_alpha {x : lieAlgebra (GL2 K)}
    (hx : x ∈ (torusK K).rootSpace (alphaK K)) {i j : Fin 2} (hij : ¬ (i = 0 ∧ j = 1)) :
    lieEnt x i j = 0 := by
  by_contra h
  fin_cases i <;> fin_cases j
  · exact alphaK_ne_one (eq_one_of_lieEnt hx h)
  · exact hij ⟨rfl, rfl⟩
  · refine alphaK_pow_ne_one (K := K) (n := 2) two_ne_zero ?_
    rw [pow_two]
    nth_rw 1 [eq_alphaK_inv_of_lieEnt hx h]
    exact inv_mul_cancel _
  · exact alphaK_ne_one (eq_one_of_lieEnt hx h)

/-- `g_{α²} = 1`. -/
theorem eq_one_of_mem_alpha_sq {x : lieAlgebra (GL2 K)}
    (hx : x ∈ (torusK K).rootSpace (alphaK K ^ 2)) : x = 1 := by
  refine lie_ext fun i j => ?_
  rw [lieEnt_one]
  by_contra h
  fin_cases i <;> fin_cases j
  · exact alphaK_pow_ne_one (K := K) two_ne_zero (eq_one_of_lieEnt hx h)
  · refine alphaK_ne_one (K := K) ?_
    have h2 := eq_alphaK_of_lieEnt hx h
    rw [pow_two] at h2
    exact mul_eq_left.mp h2
  · refine alphaK_pow_three_ne_one (K := K) ?_
    have h2 := eq_alphaK_inv_of_lieEnt hx h
    rw [pow_succ, h2, inv_mul_cancel]
  · exact alphaK_pow_ne_one (K := K) two_ne_zero (eq_one_of_lieEnt hx h)

/-- `Lie(U) = g_α + g_{2α}` inside `Lie(GL₂)`. -/
theorem lieAlgebra_map_ιU :
    (lieAlgebra (uFun K)).map ((ιU K).app (.of K (DualNumber K))).hom =
      (Subgroup.closure ((torusK K).rootSpace (alphaK K) ∪
        (torusK K).rootSpace (alphaK K ^ 2))).map (lieAlgebra (GL2 K)).subtype := by
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨_, ιU_mem_lieAlgebraK hu⟩, Subgroup.subset_closure (Or.inl (mem_rootSpace_ιUK hu)), rfl⟩
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro x (hx | hx)
    · let u : (uFun K).obj (.of K (DualNumber K)) :=
        Multiplicative.ofAdd (TrivSqZeroExt.inr (lieEnt x 0 1))
      have hu : u ∈ lieAlgebra (uFun K) := MonoidHom.mem_ker.mpr rfl
      refine ⟨u, hu, congrArg Subtype.val (?_ : (⟨_, ιU_mem_lieAlgebraK hu⟩ :
        lieAlgebra (GL2 K)) = x)⟩
      refine lie_ext fun i j => ?_
      rw [lieEnt_ιU hu]
      split_ifs with hij
      · obtain ⟨rfl, rfl⟩ := hij
        rfl
      · exact (lieEnt_eq_zero_of_mem_alpha hx hij).symm
    · rw [eq_one_of_mem_alpha_sq hx]
      exact (Subgroup.map _ _).one_mem

/-- `α` is a root: `1 + εE₁₂ ∈ g_α`. -/
theorem isRoot_alphaK : (torusK K).IsRoot (alphaK K) := by
  let u : (uFun K).obj (.of K (DualNumber K)) := Multiplicative.ofAdd DualNumber.eps
  have hu : u ∈ lieAlgebra (uFun K) := MonoidHom.mem_ker.mpr rfl
  refine ⟨alphaK_ne_one, ⟨_, ιU_mem_lieAlgebraK hu⟩, mem_rootSpace_ιUK hu, fun h => ?_⟩
  have h1 := congrArg (fun y => lieEnt y 0 1) h
  simp only [lieEnt_ιU hu, lieEnt_one] at h1
  exact one_ne_zero h1

end RootSpace

section RootSpaceLower

variable {K : Type} [Field K]

/-- `x ↦ [[1, 0], [x, 1]]`. -/
def loHom (R : Type) [CommRing R] : Multiplicative R →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun x := ⟨!![1, 0; Multiplicative.toAdd x, 1], !![1, 0; -Multiplicative.toAdd x, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_one, mul_neg, zero_mul,
      neg_zero, add_zero, mul_zero, one_mul, zero_add, add_neg_cancel, Matrix.one_apply_eq, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne],
    by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_one, zero_mul, add_zero,
      mul_zero, one_mul, zero_add, neg_add_cancel, Matrix.one_apply_eq, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]⟩
  map_one' := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [toAdd_one, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Units.val_one, Matrix.one_apply_eq, Nat.reduceAdd, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne])
  map_mul' x y := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [toAdd_mul, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_one,
      one_mul, zero_mul, mul_zero, add_zero, zero_add, add_comm])

variable (K) in
/-- The map `𝔾_a → GL₂`, `x ↦ [[1, 0], [x, 1]]`. -/
def ιL : uFun K ⟶ GL2 K where
  app R := GrpCat.ofHom ((glMatEquiv K 2 R).symm.toMonoidHom.comp (loHom R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv K 2 S).injective (by
      change glMatEquiv K 2 S ((glMatEquiv K 2 S).symm _) =
        glMatEquiv K 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [loHom, MonoidHom.coe_mk, OneHom.coe_mk,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, Units.map_mk, MonoidHom.coe_coe,
          RingHom.mapMatrix_apply, RingHom.coe_coe, Matrix.map_apply, map_one, map_zero]
      all_goals rfl))

variable (K) in
/-- The matrix of `ιL` is `[[1, 0], [x, 1]]`. -/
theorem glMatEquiv_ιL (R : CommAlgCat.{0} K) (x : (uFun K).obj R) :
    glMatEquiv K 2 R (((ιL K).app R).hom x) = loHom R x :=
  MulEquiv.apply_symm_apply _ _

/-- `ιL` is natural. -/
theorem ιL_map' {R S : CommAlgCat.{0} K} (φ : R ⟶ S) (x : (uFun K).obj R) :
    ((GL2 K).map φ).hom (((ιL K).app R).hom x) =
      ((ιL K).app S).hom (((uFun K).map φ).hom x) :=
  (congrArg (fun f => f.hom x) ((ιL K).naturality φ)).symm

/-- `diag(t₀, t₁) [[1, 0], [x, 1]] = [[1, 0], [y, 1]] diag(t₀, t₁)` for `y t₀ = t₁ x`. -/
theorem conj_ιL' (S : CommAlgCat.{0} K) (t : (splitTorus K 2).obj S)
    (x y : Multiplicative (S : Type))
    (hy : Multiplicative.toAdd y * ((t : Fin 2 → (S : Type)ˣ) 0 : (S : Type)) =
      ((t : Fin 2 → (S : Type)ˣ) 1 : (S : Type)) * Multiplicative.toAdd x) :
    ((ιT K).app S).hom t * ((ιL K).app S).hom x =
      ((ιL K).app S).hom y * ((ιT K).app S).hom t := by
  apply (glMatEquiv K 2 S).injective
  have hm : ∀ x y : (GL2 K).obj S, glMatEquiv K 2 S (x * y) =
      glMatEquiv K 2 S x * glMatEquiv K 2 S y := fun x y => map_mul _ x y
  have hD : glMatEquiv K 2 S (((ιT K).app S).hom t) = diagT S t := glMatEquiv_ιT K S t
  have hL : ∀ y : Multiplicative (S : Type),
      glMatEquiv K 2 S (((ιL K).app S).hom y) = loHom S y := fun y => glMatEquiv_ιL K S y
  simp only [hm, hL, hD]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [diagT, bmat, loHom, Fin.isValue, neg_zero, zero_mul, MonoidHom.coe_mk, OneHom.coe_mk,
      Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      mul_one, one_mul, mul_zero, add_zero, zero_add]
  linear_combination -hy

/-- `ιL` maps `Lie(𝔾_a)` into `Lie(GL₂)`. -/
theorem ιL_mem_lieAlgebraK {u : (uFun K).obj (.of K (DualNumber K))}
    (hu : u ∈ lieAlgebra (uFun K)) : ((ιL K).app _).hom u ∈ lieAlgebra (GL2 K) :=
  MonoidHom.mem_ker.mpr ((ιL_map' _ u).trans
    ((congrArg _ (MonoidHom.mem_ker.mp hu)).trans (map_one _)))

/-- `α⁻¹(t) t₀ = t₁`. -/
theorem alphaK_inv_mul (S : CommAlgCat.{0} K) (t : (splitTorus K 2).obj S) :
    (((alphaK K)⁻¹).1 S t : (S : Type)) * ((t : Fin 2 → (S : Type)ˣ) 0 : (S : Type)) =
      ((t : Fin 2 → (S : Type)ˣ) 1 : (S : Type)) := by
  rw [← Units.val_mul]
  change (((t : Fin 2 → (S : Type)ˣ) 0 * ((t : Fin 2 → (S : Type)ˣ) 1)⁻¹)⁻¹ * _ :
    (S : Type)ˣ).val = _
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- The points `1 + bεE₂₁` lie in `g_{α⁻¹}`. -/
theorem mem_rootSpace_ιLK {u : (uFun K).obj (.of K (DualNumber K))}
    (hu : u ∈ lieAlgebra (uFun K)) :
    (⟨_, ιL_mem_lieAlgebraK hu⟩ : lieAlgebra (GL2 K)) ∈ (torusK K).rootSpace (alphaK K)⁻¹ := by
  have hu0 : (Multiplicative.toAdd u).fst = 0 :=
    congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hu)
  intro R s
  change (splitTorus K 2).obj R at s
  dsimp only [torusK]
  simp only [ιL_map']
  erw [ιT_map']
  apply mul_inv_eq_of_eq_mul
  apply conj_ιL'
  refine dual_aux _ _ _ (alphaK_inv_mul R s) _ ?_
  exact fst_lift_eps _ hu0

end RootSpaceLower

namespace OppositeBorel

section Transport

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- `e.hom (e.inv x) = x` on points. -/
theorem hom_inv_apply (e : G ≅ G) (R : CommAlgCat.{u} k) (x : G.obj R) :
    (e.hom.app R).hom ((e.inv.app R).hom x) = x :=
  congrArg (fun f => GrpCat.Hom.hom f x) (e.inv_hom_id_app R)

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- `e.inv (e.hom x) = x` on points. -/
theorem inv_hom_apply (e : G ≅ G) (R : CommAlgCat.{u} k) (x : G.obj R) :
    (e.inv.app R).hom ((e.hom.app R).hom x) = x :=
  congrArg (fun f => GrpCat.Hom.hom f x) (e.hom_inv_id_app R)

/-- A composite of surjective algebra maps is surjective. -/
theorem surjective_hom_comp {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Function.Surjective f.hom) (hg : Function.Surjective g.hom) :
    Function.Surjective (f ≫ g).hom :=
  hg.comp hf

/-- An algebra map with a section is surjective. -/
theorem surjective_hom_of_section {A B : CommAlgCat.{u} k} (s : B ⟶ A) (f : A ⟶ B)
    (h : s ≫ f = 𝟙 B) : Function.Surjective f.hom :=
  fun b => ⟨s.hom b, congrArg (fun φ : B ⟶ B => φ.hom b) h⟩

/-- The comorphism of `e⁻¹` is a section of the comorphism of `e`. -/
theorem comorphism_inv_comp_hom (e : G ≅ G) :
    comorphism (Functor.whiskerRight e.inv (forget GrpCat)) ≫
      comorphism (Functor.whiskerRight e.hom (forget GrpCat)) = 𝟙 _ := by
  rw [← ReductiveExample.comorphism_comp, ← Functor.whiskerRight_comp, e.hom_inv_id,
    Functor.whiskerRight_id', ReductiveExample.comorphism_id]

/-- A closed embedding followed by an automorphism is a closed embedding. -/
theorem isClosedEmbedding_comp_iso {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] {f : H ⟶ G} (hf : IsClosedEmbedding f)
    (e : G ≅ G) : IsClosedEmbedding (f ≫ e.hom) := by
  unfold IsClosedEmbedding at hf ⊢
  rw [Functor.whiskerRight_comp, ReductiveExample.comorphism_comp]
  exact surjective_hom_comp _ _
    (surjective_hom_of_section _ _ (comorphism_inv_comp_hom e)) hf

/-- The closed subgroup `e(H)` for an automorphism `e` of `G`. -/
def transport (e : G ≅ G) (H : ClosedSubgroup G) : ClosedSubgroup G where
  group := H.group
  ι := H.ι ≫ e.hom
  isClosedEmbedding := isClosedEmbedding_comp_iso H.isClosedEmbedding e

/-- `x ∈ e(H)(R)` iff `e⁻¹(x) ∈ H(R)`. -/
theorem mem_range_transport (e : G ≅ G) (H : ClosedSubgroup G) (R : CommAlgCat.{u} k)
    (x : G.obj R) : x ∈ ((transport e H).ι.app R).hom.range ↔
      (e.inv.app R).hom x ∈ (H.ι.app R).hom.range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (inv_hom_apply e R _).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change (e.hom.app R).hom ((H.ι.app R).hom y) = x
    rw [hy, hom_inv_apply]

end Transport

section TransportField

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

local notation "res" => CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)

/-- The image of a Borel subgroup under an automorphism is a Borel subgroup. -/
theorem isBorel_transport (e : G ≅ G) {B : ClosedSubgroup G} (hB : B.IsBorel) :
    (transport e B).IsBorel := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  refine ⟨h1, h2, h3, fun H hs hc hsol hle R => ?_⟩
  have hmax := h4 (transport (Functor.isoWhiskerLeft res e.symm) H) hs hc hsol (fun R => by
    rintro _ ⟨b, rfl⟩
    exact (mem_range_transport _ H R _).mpr (hle R ⟨b, rfl⟩)) R
  rintro _ ⟨h, rfl⟩
  exact (mem_range_transport e B _ _).mpr (hmax ⟨h, rfl⟩)

/-- The image of a parabolic subgroup under an automorphism is parabolic. -/
theorem isParabolic_transport (e : G ≅ G) {P : ClosedSubgroup G} (hP : P.IsParabolic) :
    (transport e P).IsParabolic := by
  obtain ⟨hs, B, hB, hle⟩ := hP
  refine ⟨hs, transport (Functor.isoWhiskerLeft res e) B, isBorel_transport _ hB, fun R => ?_⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨p, hp⟩ := hle R ⟨b, rfl⟩
  exact ⟨p, congrArg (e.hom.app ((res).obj R)).hom hp⟩

/-- The image of `g ∈ G(K)` in `G(R)`. -/
def pointAt (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) (R : CommAlgCat.{u} K) :
    G.obj R :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom g

/-- `pointAt` is compatible with base change. -/
theorem map_pointAt (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K))
    {R S : CommAlgCat.{u} K} (φ : R ⟶ S) : (G.map φ).hom (pointAt G g R) = pointAt G g S := by
  unfold pointAt
  rw [← GrpCat.comp_apply, ← G.map_comp]
  congr 3
  exact CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- The inner automorphism `Int(g) : x ↦ g x g⁻¹` of `G`, for `g ∈ G(K)`. -/
def conjIso (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) : G ≅ G where
  hom :=
    { app R := GrpCat.ofHom (MulAut.conj (pointAt G g R)).toMonoidHom
      naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x => by
        change pointAt G g S * (G.map φ).hom x * (pointAt G g S)⁻¹ =
          (G.map φ).hom (pointAt G g R * x * (pointAt G g R)⁻¹)
        rw [map_mul, map_mul, map_inv, map_pointAt]) }
  inv :=
    { app R := GrpCat.ofHom (MulAut.conj (pointAt G g R)⁻¹).toMonoidHom
      naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x => by
        change (pointAt G g S)⁻¹ * (G.map φ).hom x * (pointAt G g S)⁻¹⁻¹ =
          (G.map φ).hom ((pointAt G g R)⁻¹ * x * (pointAt G g R)⁻¹⁻¹)
        simp only [map_mul, map_inv, map_pointAt]) }
  hom_inv_id := by
    ext R x
    change (pointAt G g R)⁻¹ * (pointAt G g R * x * (pointAt G g R)⁻¹) * (pointAt G g R)⁻¹⁻¹ = x
    group
  inv_hom_id := by
    ext R x
    change pointAt G g R * ((pointAt G g R)⁻¹ * x * (pointAt G g R)⁻¹⁻¹) * (pointAt G g R)⁻¹ = x
    group

end TransportField

section GL2

/-- The permutation matrix `w = [[0, 1], [1, 0]]` (`w = w⁻¹`). -/
def wMat (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Fin.sum_univ_two, mul_zero, Matrix.cons_val_one, mul_one, zero_add,
    Matrix.one_apply_eq, Fin.mk_one, add_zero, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, one_ne_zero]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Fin.sum_univ_two, mul_zero, Matrix.cons_val_one, mul_one, zero_add,
    Matrix.one_apply_eq, Fin.mk_one, add_zero, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, one_ne_zero]

/-- `w ∈ GL₂(𝔽₂)`. -/
def wPt : (GL2 (ZMod 2)).obj (.of (ZMod 2) (ZMod 2)) :=
  (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))).symm (wMat _)

/-- `glMatEquiv` is multiplicative on points of `GL₂`. -/
theorem glMat_mul (R : CommAlgCat.{0} (ZMod 2)) (x y : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 R (x * y : (GL2 (ZMod 2)).obj R) =
      glMatEquiv (ZMod 2) 2 R x * glMatEquiv (ZMod 2) 2 R y :=
  map_mul _ x y

/-- `glMatEquiv` commutes with inverses on points of `GL₂`. -/
theorem glMat_inv (R : CommAlgCat.{0} (ZMod 2)) (x : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 R (x⁻¹ : (GL2 (ZMod 2)).obj R) = (glMatEquiv (ZMod 2) 2 R x)⁻¹ :=
  map_inv _ x

/-- The matrix of `w` in `GL₂(R)` is `w`. -/
theorem glMatEquiv_pointAt_wPt (R : CommAlgCat.{0} (ZMod 2)) :
    glMatEquiv (ZMod 2) 2 R (pointAt (GL2 (ZMod 2)) wPt R) = wMat R := by
  refine (glMatEquiv_map (ZMod 2) 2 (R := CommAlgCat.of (ZMod 2) (ZMod 2)) (S := R)
    (Algebra.ofId _ R) wPt).trans ?_
  rw [wPt, MulEquiv.apply_symm_apply]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId,
    RingHom.toMonoidHom_eq_coe, wMat, Units.map_mk, MonoidHom.coe_coe, RingHom.mapMatrix_apply,
    Fin.zero_eta, Fin.isValue, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, map_zero, Fin.mk_one, Matrix.cons_val_one,
    map_one]

/-- The matrix of `w⁻¹` in `GL₂(R)` is `w⁻¹`. -/
theorem glMatEquiv_pointAt_wPt_inv (R : CommAlgCat.{0} (ZMod 2)) :
    glMatEquiv (ZMod 2) 2 R ((pointAt (GL2 (ZMod 2)) wPt R)⁻¹ : (GL2 (ZMod 2)).obj R) =
      (wMat R)⁻¹ := by
  rw [glMat_inv, glMatEquiv_pointAt_wPt]

/-- The matrix of `w⁻¹⁻¹` in `GL₂(R)` is `w⁻¹⁻¹`. -/
theorem glMatEquiv_pointAt_wPt_inv_inv (R : CommAlgCat.{0} (ZMod 2)) :
    glMatEquiv (ZMod 2) 2 R ((pointAt (GL2 (ZMod 2)) wPt R)⁻¹⁻¹ : (GL2 (ZMod 2)).obj R) =
      (wMat R)⁻¹⁻¹ := by
  rw [glMat_inv, glMatEquiv_pointAt_wPt_inv]

/-- The matrix of `Int(w)(g)` is `w g w`. -/
theorem glMatEquiv_conj_hom (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 R (((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom g) =
      wMat R * glMatEquiv (ZMod 2) 2 R g * (wMat R)⁻¹ := by
  have e : ((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom g =
      pointAt _ wPt R * g * (pointAt _ wPt R)⁻¹ := rfl
  rw [e, glMat_mul, glMat_mul, glMatEquiv_pointAt_wPt, glMatEquiv_pointAt_wPt_inv]

/-- The matrix of `Int(w)⁻¹(g)` is `w g w`. -/
theorem glMatEquiv_conj_inv (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    glMatEquiv (ZMod 2) 2 R (((conjIso (GL2 (ZMod 2)) wPt).inv.app R).hom g) =
      (wMat R)⁻¹ * glMatEquiv (ZMod 2) 2 R g * (wMat R)⁻¹⁻¹ := by
  have e : ((conjIso (GL2 (ZMod 2)) wPt).inv.app R).hom g =
      (pointAt _ wPt R)⁻¹ * g * (pointAt _ wPt R)⁻¹⁻¹ := rfl
  rw [e, glMat_mul, glMat_mul, glMatEquiv_pointAt_wPt_inv, glMatEquiv_pointAt_wPt_inv_inv]

/-- The entries of `w M w`. -/
theorem wMat_conj_apply {R : Type} [CommRing R] (M : (Matrix (Fin 2) (Fin 2) R)ˣ) (i j : Fin 2) :
    ((wMat R * M * (wMat R)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) i j =
      (M : Matrix (Fin 2) (Fin 2) R) (1 - i) (1 - j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [wMat, Units.inv_mk, Fin.zero_eta, Fin.isValue, Units.val_mul, Matrix.cons_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.empty_mul, Equiv.symm_apply_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_add, add_zero, mul_zero, mul_one, sub_zero, Fin.mk_one,
      sub_self]

/-- The entries of `w⁻¹ M w`. -/
theorem wMat_conj_inv_apply {R : Type} [CommRing R] (M : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (i j : Fin 2) :
    (((wMat R)⁻¹ * M * (wMat R)⁻¹⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) i j = (M : Matrix (Fin 2) (Fin 2) R) (1 - i) (1 - j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [wMat, Units.inv_mk, Fin.zero_eta, Fin.isValue, Units.val_mul, Matrix.cons_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.empty_mul, Equiv.symm_apply_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_add, add_zero, mul_zero, mul_one, sub_zero, Fin.mk_one,
      sub_self]

/-- The opposite Borel `B⁻ = wBw⁻¹ ⊆ GL₂` over `𝔽₂`, the lower triangular matrices. -/
def borelMinus : ClosedSubgroup (GL2 (ZMod 2)) :=
  transport (conjIso (GL2 (ZMod 2)) wPt) borel

/-- `g ∈ B(R)` iff its lower left entry is `0`. -/
theorem mem_range_borel_iff (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    g ∈ (borel.ι.app R).hom.range ↔
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    erw [glMatEquiv_ιB]
    exact z.2
  · intro h
    exact ⟨⟨glMatEquiv (ZMod 2) 2 R g, h⟩, (glMatEquiv (ZMod 2) 2 R).symm_apply_apply g⟩

/-- `g ∈ B⁻(R)` iff its upper right entry is `0`. -/
theorem mem_range_borelMinus_iff (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    g ∈ (borelMinus.ι.app R).hom.range ↔
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
  rw [borelMinus, mem_range_transport, mem_range_borel_iff, glMatEquiv_conj_inv,
    wMat_conj_inv_apply]
  rfl

/-- `g ∈ T(R)` iff both off-diagonal entries are `0`. -/
theorem mem_range_torus_iff_entries (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R) :
    g ∈ (torus.ι.app R).hom.range ↔
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    erw [glMatEquiv_ιT]
    simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, and_self]
  · rintro ⟨h10, h01⟩
    obtain ⟨ha, hd⟩ := isUnit_diag _ h10
    refine ⟨![ha.unit, hd.unit], (glMatEquiv (ZMod 2) 2 R).injective
      ((glMatEquiv_ιT (ZMod 2) R _).trans ?_)⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, IsUnit.unit_spec, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Fin.mk_one, h01,
      h10]

/-- `B ∩ B⁻ = T` on `R`-points. -/
theorem inf_borel_borelMinus (R : CommAlgCat.{0} (ZMod 2)) :
    (borel.ι.app R).hom.range ⊓ (borelMinus.ι.app R).hom.range = (torus.ι.app R).hom.range := by
  ext g
  rw [Subgroup.mem_inf, mem_range_borel_iff, mem_range_borelMinus_iff,
    mem_range_torus_iff_entries]

/-- `w` normalises `T`, so `T` has the same preimage in `B` under `B ↪ G` and
`B ≅ B⁻ ↪ G`. -/
theorem comap_torus_borelMinus (R : CommAlgCat.{0} (ZMod 2)) :
    (torus.ι.app R).hom.range.comap (borelMinus.ι.app R).hom =
      (torus.ι.app R).hom.range.comap (borel.ι.app R).hom := by
  ext z
  show (borelMinus.ι.app R).hom z ∈ (torus.ι.app R).hom.range ↔
    (borel.ι.app R).hom z ∈ (torus.ι.app R).hom.range
  rw [mem_range_torus_iff_entries, mem_range_torus_iff_entries]
  change (glMatEquiv (ZMod 2) 2 R (((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom
    ((borel.ι.app R).hom z)) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    (glMatEquiv (ZMod 2) 2 R (((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom
    ((borel.ι.app R).hom z)) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ↔ _
  rw [glMatEquiv_conj_hom, wMat_conj_apply, wMat_conj_apply]
  exact and_comm

/-- The upper unitriangular `N⁻ = w N w⁻¹`, a smooth connected normal subgroup of `B⁻`
(`B⁻` is `B` as a group scheme). -/
def unipotentRadicalMinus : SmoothConnectedNormalSubgroup borelMinus.group :=
  unipotentRadical

end GL2

end OppositeBorel

section WeylHelpers

open OppositeBorel

/-- Over a field, `(a b c)₁₁ = a₁₁ b₁₁ c₁₁ ≠ 0` for `a` lower triangular, `b` diagonal and
`c` upper triangular invertible `2 × 2` matrices. -/
theorem mul_mul_apply_zero_zero_ne_zero {F : Type} [Field F] (a b c : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (ha : (a : Matrix (Fin 2) (Fin 2) F) 0 1 = 0) (hb : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (hb' : (b : Matrix (Fin 2) (Fin 2) F) 0 1 = 0) (hc : (c : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ((a * b * c : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := by
  have hdet : ∀ M : (Matrix (Fin 2) (Fin 2) F)ˣ, (M : Matrix (Fin 2) (Fin 2) F) 0 0 * M 1 1 -
      M 0 1 * M 1 0 ≠ 0 := fun M => by
    rw [← Matrix.det_fin_two]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
  have ha0 : (a : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h => hdet a (by rw [h, ha]; ring)
  have hb0 : (b : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h => hdet b (by rw [h, hb]; ring)
  have hc0 : (c : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h => hdet c (by rw [h, hc]; ring)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb', hc, mul_zero,
    zero_mul, add_zero]
  exact mul_ne_zero (mul_ne_zero ha0 hb0) hc0

/-- The unit `t` of `𝔽₂[t^±]`. -/
def tUnit : (MonoidAlgebra (ZMod 2) (Multiplicative ℤ))ˣ :=
  (MonoidAlgebra.of (ZMod 2) (Multiplicative ℤ)).toHomUnits (Multiplicative.ofAdd 1)

/-- `t ≠ 1` in `𝔽₂[t^±]`. -/
theorem tUnit_ne_one : ((tUnit : (MonoidAlgebra (ZMod 2) (Multiplicative ℤ))ˣ) :
    MonoidAlgebra (ZMod 2) (Multiplicative ℤ)) ≠ 1 := by
  intro h
  have h1 : MonoidAlgebra.of (ZMod 2) (Multiplicative ℤ) (Multiplicative.ofAdd 1) =
      MonoidAlgebra.of (ZMod 2) (Multiplicative ℤ) 1 :=
    h.trans (map_one (MonoidAlgebra.of (ZMod 2) (Multiplicative ℤ))).symm
  have h2 := congrArg Multiplicative.toAdd (MonoidAlgebra.of_injective h1)
  rw [toAdd_ofAdd, toAdd_one] at h2
  exact one_ne_zero h2

/-- The `𝔽₂`-algebra `𝔽₂[t^±]`. -/
abbrev laurent : CommAlgCat.{0} (ZMod 2) :=
  .of (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative ℤ))

/-- The point `diag(t, 1)` of `T(𝔽₂[t^±])`. -/
abbrev laurentPt : torus.group.obj laurent :=
  ![tUnit, 1]

/-- The matrix of `diag(t, 1)`. -/
theorem glMatEquiv_laurentPt :
    glMatEquiv (ZMod 2) 2 laurent ((torus.ι.app laurent).hom laurentPt) = diagT laurent laurentPt :=
  glMatEquiv_ιT (ZMod 2) laurent laurentPt

/-- The matrix of `g ∈ GL₂(𝔽₂)` in `GL₂(R)` is that of `g`. -/
theorem glMatEquiv_pointAt (R : CommAlgCat.{0} (ZMod 2))
    (g : (GL2 (ZMod 2)).obj (.of (ZMod 2) (ZMod 2))) :
    glMatEquiv (ZMod 2) 2 R (pointAt (GL2 (ZMod 2)) g R) =
      Units.map ((Algebra.ofId (ZMod 2) R).toRingHom.mapMatrix :
        Matrix (Fin 2) (Fin 2) (ZMod 2) →+* Matrix (Fin 2) (Fin 2) R).toMonoidHom
        (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2)) g) :=
  glMatEquiv_map (ZMod 2) 2 (R := CommAlgCat.of (ZMod 2) (ZMod 2)) (S := R) (Algebra.ofId _ R) g

/-- `N_G(T)(𝔽₂) ⊆ {1, w}`: a `g` normalising `T(𝔽₂[t^±])` is monomial. -/
theorem eq_one_or_eq_wPt_of_mem_normalizerPoints {g : (GL2 (ZMod 2)).obj (.of (ZMod 2) (ZMod 2))}
    (hg : g ∈ torus.normalizerPoints) : g = 1 ∨ g = wPt := by
  have hN : ∀ h, h ∈ (torus.ι.app laurent).hom.range ↔ pointAt (GL2 (ZMod 2)) g laurent * h *
      (pointAt (GL2 (ZMod 2)) g laurent)⁻¹ ∈ (torus.ι.app laurent).hom.range :=
    Subgroup.mem_normalizer_iff.mp (Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp hg laurent))
  obtain ⟨s, hs⟩ := (hN _).mp ⟨laurentPt, rfl⟩
  have key : glMatEquiv (ZMod 2) 2 laurent (pointAt (GL2 (ZMod 2)) g laurent *
      (torus.ι.app laurent).hom laurentPt) = glMatEquiv (ZMod 2) 2 laurent
        ((torus.ι.app laurent).hom s * pointAt (GL2 (ZMod 2)) g laurent) :=
    congrArg _ (eq_mul_of_mul_inv_eq hs.symm)
  have hT : glMatEquiv (ZMod 2) 2 laurent ((torus.ι.app laurent).hom s) = diagT laurent s :=
    glMatEquiv_ιT (ZMod 2) laurent s
  rw [glMat_mul, glMat_mul, glMatEquiv_pointAt, glMatEquiv_laurentPt, hT] at key
  set M := glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2)) g with hM
  have hrow : ∀ i, ¬ ((M : Matrix (Fin 2) (Fin 2) (ZMod 2)) i 0 = 1 ∧
      (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) i 1 = 1) := by
    rintro i ⟨h0, h1⟩
    have e0 := congrArg (fun U : (Matrix (Fin 2) (Fin 2) laurent)ˣ =>
      (U : Matrix (Fin 2) (Fin 2) laurent) i 0) key
    have e1 := congrArg (fun U : (Matrix (Fin 2) (Fin 2) laurent)ˣ =>
      (U : Matrix (Fin 2) (Fin 2) laurent) i 1) key
    have he : ∀ i j, ((Units.map ((Algebra.ofId (ZMod 2) laurent).toRingHom.mapMatrix :
        Matrix (Fin 2) (Fin 2) (ZMod 2) →+* Matrix (Fin 2) (Fin 2) laurent).toMonoidHom M :
          (Matrix (Fin 2) (Fin 2) laurent)ˣ) : Matrix (Fin 2) (Fin 2) laurent) i j =
        algebraMap (ZMod 2) laurent ((M : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j) := fun _ _ => rfl
    rw [Units.val_mul, Units.val_mul, mul_diagT_apply] at e0
    erw [diagT_mul_apply] at e0
    rw [he, h0, map_one, one_mul, mul_one] at e0
    rw [Units.val_mul, Units.val_mul, mul_diagT_apply] at e1
    erw [diagT_mul_apply] at e1
    rw [he, h1, map_one, one_mul, mul_one] at e1
    exact tUnit_ne_one ((e0.trans e1.symm).trans Units.val_one)
  have hdet : (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
  have hcases : ∀ a b c d : ZMod 2, ¬ (a = 1 ∧ b = 1) → ¬ (c = 1 ∧ d = 1) → a * d - b * c ≠ 0 →
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) := by decide
  rcases hcases _ _ _ _ (hrow 0) (hrow 1) hdet with ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
  · left
    apply (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))).injective
    rw [← hM]
    refine Eq.trans ?_ (map_one (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2)))).symm
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, h00, h01,
      h10, h11, Units.val_one, Matrix.one_apply_eq, Nat.reduceAdd, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]
  · right
    apply (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))).injective
    rw [wPt, MulEquiv.apply_symm_apply, ← hM]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, h00, h01,
      h10, h11, wMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]

/-- `w ∈ N_G(T)(𝔽₂)`: `w` swaps the diagonal entries. -/
theorem wPt_mem_normalizerPoints : wPt ∈ torus.normalizerPoints := by
  refine Subgroup.mem_iInf.mpr fun R => Subgroup.mem_comap.mpr
    (Subgroup.mem_normalizer_iff.mpr fun h => ?_)
  change h ∈ (torus.ι.app R).hom.range ↔
    ((conjIso (GL2 (ZMod 2)) wPt).hom.app R).hom h ∈ (torus.ι.app R).hom.range
  rw [mem_range_torus_iff_entries, mem_range_torus_iff_entries, glMatEquiv_conj_hom,
    wMat_conj_apply, wMat_conj_apply]
  exact and_comm

/-- `w ∉ Z_G(T)(𝔽₂)`: `w` does not commute with `diag(t, 1)` over `𝔽₂[t^±]`. -/
theorem wPt_not_mem_centralizerPoints : wPt ∉ torus.centralizerPoints := by
  intro hw
  have hc : (torus.ι.app laurent).hom laurentPt * pointAt (GL2 (ZMod 2)) wPt laurent =
      pointAt (GL2 (ZMod 2)) wPt laurent * (torus.ι.app laurent).hom laurentPt :=
    Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp hw laurent))
      ((torus.ι.app laurent).hom laurentPt) ⟨laurentPt, rfl⟩
  have key := congrArg (glMatEquiv (ZMod 2) 2 laurent) hc
  rw [glMat_mul, glMat_mul, glMatEquiv_pointAt_wPt, glMatEquiv_laurentPt] at key
  have e := congrArg (fun U : (Matrix (Fin 2) (Fin 2) laurent)ˣ =>
    (U : Matrix (Fin 2) (Fin 2) laurent) 0 1) key
  simp only [Units.val_mul, diagT_mul_apply, mul_diagT_apply] at e
  change (tUnit : MonoidAlgebra (ZMod 2) (Multiplicative ℤ)) * 1 =
    1 * ((1 : (MonoidAlgebra (ZMod 2) (Multiplicative ℤ))ˣ) : MonoidAlgebra _ _) at e
  rw [mul_one, one_mul, Units.val_one] at e
  exact tUnit_ne_one e

/-- `|N_G(T)(𝔽₂)| = 2`. -/
theorem card_normalizerPoints_torus : Nat.card torus.normalizerPoints = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨1, ⟨wPt, wPt_mem_normalizerPoints⟩, fun h =>
    wPt_not_mem_centralizerPoints ?_, Set.eq_univ_of_forall fun x => ?_⟩
  · have h1 : (1 : (GL2 (ZMod 2)).obj (.of (ZMod 2) (ZMod 2))) = wPt := congrArg Subtype.val h
    rw [← h1]
    exact one_mem _
  · rcases eq_one_or_eq_wPt_of_mem_normalizerPoints x.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

end WeylHelpers

end GL2Model

end AlgebraicGeometry.AffineGroupScheme.ParabolicSubgroupExample

end

end GL2

open CategoryTheory
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample
open AlgebraicGeometry.AffineGroupScheme.TorusExample
open AlgebraicGeometry.AffineGroupScheme.ParabolicExample

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ParabolicSubgroupExample

/-- `𝔾_m(𝔽_3) = 𝔽_3ˣ` has `2` elements. Catches `G(k)` read at another algebra, e.g.
`G(k[ε])` (`𝔽_3[ε]ˣ` has `6`) or `G(k̄)` (infinite).
Catalogue: nt-not-boldface-convention-for-algebraic-groups-versus-their-k-rati. -/
theorem card_rationalPoints_multiplicativeGroup :
    Nat.card (rationalPoints (multiplicativeGroup (ZMod 3))) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change Nat.card (ZMod 3)ˣ = 2
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- `𝔾_m^2(𝔽_3) = (𝔽_3ˣ)^2` has `4` elements.
Catalogue: nt-not-boldface-convention-for-algebraic-groups-versus-their-k-rati. -/
theorem card_rationalPoints_splitTorus :
    Nat.card (rationalPoints (splitTorus (ZMod 3) 2)) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change Nat.card (Fin 2 → (ZMod 3)ˣ) = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card_units, Fintype.card_fin]
  rfl

/-- Non-instance: the trivial character of `𝔾_m` over `ℚ` is not a root, although
`g_1 = Lie(𝔾_m) ∋ 1 + ε` is non-zero. Catches the non-triviality of `α` dropped.
Catalogue: nt-def-root-of-a-reductive-group. -/
theorem not_isRoot_one : ¬ (selfSub (multiplicativeGroup ℚ)).IsRoot 1 :=
  fun h => h.1 rfl

/-- Non-instance: a torus has no roots; over `ℚ` the identity character `t` of `𝔾_m`
is not a root (`g_t = 0`). Catches a root as a mere non-trivial character, and `g_α ≠ 0` weakened
to `∃ x ∈ g_α` (always true, `0 ∈ g_α`).
Catalogue: nt-def-root-of-a-reductive-group. -/
theorem not_isRoot_idCharacter : ¬ (selfSub (multiplicativeGroup ℚ)).IsRoot idCharacter := by
  rintro ⟨-, x, hx, hx1⟩
  exact hx1 (eq_one_of_mem_rootSpace
    (by change ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ≠ 1; norm_num) hx)

/-- The characters of the trivial group are trivial. -/
theorem eq_one_of_trivialGroup (K : Type u) [Field K]
    (α : characterGroup (selfSub (trivialGroup K)).group) : α = 1 := by
  apply Subtype.ext
  funext R
  apply MonoidHom.ext
  intro g
  have : g = 1 := @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _
  rw [this, map_one]
  rfl

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Characterisation: `Σ` is the non-divisible part, so `2β ∉ Σ` for a root `β`. Catches the
non-multipliable part (`2α ∉ Σ'`) in its place, which keeps `2β` in type `BC`.
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
theorem sq_not_mem_reducedRoots {S : ClosedSubgroup G} {β : characterGroup S.group}
    (hβ : S.IsRoot β) : β ^ 2 ∉ S.reducedRoots :=
  fun h => h.2 β hβ rfl

/-- Degenerate: the trivial group has no roots, `Σ = ∅`.
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
theorem reducedRoots_trivialGroup (K : Type u) [Field K] :
    (selfSub (trivialGroup K)).reducedRoots = ∅ :=
  Set.eq_empty_of_forall_notMem fun α h => h.1.1 (eq_one_of_trivialGroup K α)

/-- Degenerate: `W = 1` for the trivial group (`N_G(A₀)(K) = Z_G(A₀)(K) = 1`).
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
theorem card_relativeWeylGroup_trivialGroup (K : Type u) [Field K] :
    Nat.card (selfSub (trivialGroup K)).relativeWeylGroup = 1 := by
  have : Subsingleton ((trivialGroup K).obj (.of K K)) := inferInstanceAs (Subsingleton PUnit)
  change (Subgroup.index _) = 1
  rw [Subgroup.index_eq_one]
  exact Subsingleton.elim _ _

/-- Instance: `Z_G(A₀)(𝔽_3) = G(𝔽_3)` for the torus `A₀ = G = 𝔾_m` over `𝔽_3` (`𝔾_m` is
commutative), a centraliser that is not trivial. Catches `Z_G(A₀) := 1` (`centralizerPoints := ⊥`).
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
theorem centralizerPoints_multiplicativeGroup :
    (selfSub (multiplicativeGroup (ZMod 3))).centralizerPoints = ⊤ := by
  refine eq_top_iff.mpr fun g _ => Subgroup.mem_iInf.mpr fun R => Subgroup.mem_comap.mpr ?_
  refine Subgroup.mem_centralizer_iff.mpr fun h _ => ?_
  exact mul_comm (G := (R : Type)ˣ) h _

/-- A torus has trivial Weyl group, `W = 1` for `A₀ = G = 𝔾_m` over `𝔽_3`, while
`N_G(A₀)(𝔽_3) = 𝔽_3ˣ` has `2` elements. Catches the quotient by `Z_G(A₀)` dropped
(`W := N_G(A₀)(K)`) and `Z_G(A₀) := 1`, both of which give `|W| = 2` here.
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
theorem card_relativeWeylGroup_multiplicativeGroup :
    Nat.card (selfSub (multiplicativeGroup (ZMod 3))).relativeWeylGroup = 1 := by
  change Subgroup.index _ = 1
  rw [Subgroup.index_eq_one, centralizerPoints_multiplicativeGroup]
  exact Subgroup.subgroupOf_eq_top.mpr le_top

/-- In the trivial group any two subgroups of `1(R)` agree. -/
theorem subgroup_eq_trivialGroup (K : Type u) [Field K] (R : CommAlgCat.{u} K)
    (H L : Subgroup ((trivialGroup K).obj R)) : H = L := by
  have : Subsingleton ((trivialGroup K).obj R) := inferInstanceAs (Subsingleton PUnit)
  exact (Subgroup.eq_bot_of_subsingleton H).trans (Subgroup.eq_bot_of_subsingleton L).symm

variable [PerfectField K] {P₀ A₀ : ClosedSubgroup G} {Θ : Set (characterGroup A₀.group)}

namespace GL2Model

/-- The scalar embedding `𝔾_m → 𝔾_m²`, `c ↦ (c, c)`. -/
def ιZ : multiplicativeGroup (ZMod 2) ⟶ splitTorus (ZMod 2) 2 where
  app _ := GrpCat.ofHom (MonoidHom.pi fun _ => MonoidHom.id _)
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The scalars are a closed subgroup of `𝔾_m²`. -/
theorem isClosedEmbedding_ιZ : IsClosedEmbedding ιZ := by
  refine isClosedEmbedding_of_corep (multiplicativeGroupCorepresentableBy (ZMod 2))
    (splitTorusCorepresentableBy (ZMod 2) 2) _ ?_
  set A := MonoidAlgebra (ZMod 2) (Multiplicative ℤ)
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of m =>
    refine ⟨MonoidAlgebra.of _ _ (Multiplicative.ofAdd (Pi.single 0 m.toAdd)), ?_⟩
    change MonoidAlgebra.lift _ _ _ _ (MonoidAlgebra.of _ _ _) = _
    rw [MonoidAlgebra.lift_of]
    simp only [Fin.prod_univ_two, multiplicativeGroupCorepresentableBy, ιZ]
    change (((((MonoidAlgebra.lift _ _ _).symm (AlgHom.id (ZMod 2) A)).toHomUnits
      (Multiplicative.ofAdd 1)) ^ (Pi.single (0 : Fin 2) m.toAdd : Fin 2 → ℤ) 0 *
      (((MonoidAlgebra.lift _ _ _).symm (AlgHom.id (ZMod 2) A)).toHomUnits
      (Multiplicative.ofAdd 1)) ^ (Pi.single (0 : Fin 2) m.toAdd : Fin 2 → ℤ) 1 : Aˣ) : A) = _
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), zpow_zero, mul_one, ← map_zpow,
      MonoidHom.coe_toHomUnits, MonoidAlgebra.lift_symm_apply, AlgHom.id_apply,
      MonoidAlgebra.of_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
  | smul r x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨r • a, map_smul _ _ _⟩

/-- The scalars `A_Δ = {(c, c)}` of the diagonal torus `T`, the split centre of `GL₂`. -/
def scalars : ClosedSubgroup torus.group where
  group := multiplicativeGroup (ZMod 2)
  ι := ιZ
  isClosedEmbedding := isClosedEmbedding_ιZ

/-- The simple root `α = t₁/t₂` of `T` (relative to `B`). -/
def alphaChar : characterGroup torus.group :=
  ⟨fun R => Pi.evalMonoidHom (fun _ => (R : Type)ˣ) 0 *
      (Pi.evalMonoidHom (fun _ => (R : Type)ˣ) 1)⁻¹,
    fun R S φ g => by
      change Units.map _ (g 0) * (Units.map _ (g 1))⁻¹ = Units.map _ (g 0 * (g 1)⁻¹)
      rw [map_mul, map_inv]⟩

/-- A point of `T` killed by `α` is a scalar, and commutes with all of `GL₂`. -/
theorem commute_of_alphaChar_eq_one (S : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj S)
    (t : torus.group.obj S) (ht : alphaChar.1 S t = 1) : Commute g ((torus.ι.app S).hom t) := by
  classical
  have h10 : (t : Fin 2 → (S : Type)ˣ) 1 = (t : Fin 2 → (S : Type)ˣ) 0 :=
    (mul_inv_eq_one.mp ht).symm
  change _ * _ = _ * _
  apply (glMatEquiv (ZMod 2) 2 S).injective
  have hm : ∀ x y : (GL2 (ZMod 2)).obj S, glMatEquiv (ZMod 2) 2 S (x * y) =
      glMatEquiv (ZMod 2) 2 S x * glMatEquiv (ZMod 2) 2 S y := fun x y => map_mul _ x y
  have hD : glMatEquiv (ZMod 2) 2 S ((torus.ι.app S).hom t) = diagT S t :=
    glMatEquiv_ιT (ZMod 2) S t
  rw [hm, hm, hD]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [diagT, bmat, Fin.isValue, neg_zero, zero_mul, MonoidHom.coe_mk, OneHom.coe_mk, h10,
        Fin.zero_eta, Units.val_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.sum_univ_two, mul_comm,
        Matrix.cons_val_one, add_zero, Fin.mk_one, zero_add]

/-- `U ⊆ B`. -/
theorem range_unipotent_le_borel (R : CommAlgCat.{0} (ZMod 2)) :
    (unipotent.ι.app R).hom.range ≤ (borel.ι.app R).hom.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨((ιUB (ZMod 2)).app R).hom x, rfl⟩

/-- The roots of `T` in `GL₂` over `𝔽₂` are `α, α⁻¹`. -/
theorem eq_or_of_isRoot_torus {γ : characterGroup torus.group} (h : torus.IsRoot γ) :
    γ = alphaChar ∨ γ = alphaChar⁻¹ :=
  eq_or_of_isRoot (K := ZMod 2) h

section IwahoriBorel

open OppositeBorel

/-- `T(𝔽₂) = 1` for the diagonal torus of `GL₂` (`𝔽₂ˣ = 1`).
Catalogue: nt-def-iwahori-factorization. -/
theorem range_torus_eq_bot :
    (torus.ι.app (.of (ZMod 2) (ZMod 2))).hom.range = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  obtain ⟨h10, h01⟩ := (mem_range_torus_iff_entries _ g).mp hg
  obtain ⟨ha, hd⟩ := isUnit_diag _ h10
  have hz : ∀ z : ZMod 2, IsUnit z → z = 1 := fun z hz => by
    fin_cases z
    · exact absurd hz not_isUnit_zero
    · rfl
  rw [Subgroup.mem_bot]
  have key : glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2)) g = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact hz _ ha
    · exact h01
    · exact h10
    · exact hz _ hd
  exact (MulEquiv.map_eq_one_iff _).mp key

/-- The unipotent `u = [[1, 1], [0, 1]]` over `𝔽₂`. -/
def uMat : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, 1; 0, 1]
  val_inv := by decide
  inv_val := by decide

/-- `u` as a point of `GL₂(𝔽₂)`. -/
def uPt : (GL2 (ZMod 2)).obj (.of (ZMod 2) (ZMod 2)) :=
  (glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))).symm uMat

/-- Non-vacuity: `B(𝔽₂) ≠ 1`, as it contains `u = [[1, 1], [0, 1]] ≠ 1`; so the subgroup `C` of
`hasIwahoriFactorization_borel` is not the trivial subgroup.
Catalogue: nt-def-iwahori-factorization. -/
theorem range_borel_ne_bot : (borel.ι.app (.of (ZMod 2) (ZMod 2))).hom.range ≠ ⊥ := by
  intro h
  have hu : uPt ∈ (borel.ι.app (.of (ZMod 2) (ZMod 2))).hom.range := by
    rw [mem_range_borel_iff, uPt, MulEquiv.apply_symm_apply]
    rfl
  rw [h, Subgroup.mem_bot] at hu
  have h1 : glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2)) uPt = 1 :=
    (MulEquiv.map_eq_one_iff _).mpr hu
  rw [uPt, MulEquiv.apply_symm_apply] at h1
  have := congrArg (fun x : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ =>
    (x : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1) h1
  exact absurd this (by decide)

end IwahoriBorel

/-- A subgroup whose conjugate by some `h` is everything is everything.
Catalogue: nt-def-a-for-a-general-parabolic-subgroup. -/
theorem eq_top_of_map_conj {H : Type} [Group H] (h : H) (S : Subgroup H)
    (hS : S.map (MulAut.conj h).toMonoidHom = ⊤) : S = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨b, hb, hbx⟩ := Subgroup.mem_map.mp (hS ▸ Subgroup.mem_top ((MulAut.conj h) x))
  exact ((MulAut.conj h).injective hbx) ▸ hb

/-- `|W| = 2` for `(GL₂, T)` over `𝔽₂` (`W ≅ S₂`, the Weyl group of `A₁`):
`N_G(T)(𝔽₂) = {1, w}` and `Z_G(T)(𝔽₂) = T(𝔽₂) = 1`, both tested over `𝔽₂[t^±]`. Catches the
normaliser and centraliser read on `K`-points only (both are then all of `GL₂(𝔽₂)` and `W = 1`).
As `Z_G(T)(𝔽₂) = 1`, it does not test the quotient by the centraliser.
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
theorem card_relativeWeylGroup_torus : Nat.card torus.relativeWeylGroup = 2 := by
  have hbot : torus.centralizerPoints.subgroupOf torus.normalizerPoints = ⊥ :=
    Subgroup.subgroupOf_eq_bot.mpr (Subgroup.disjoint_def.mpr fun {x} hz hn => by
      rcases eq_one_or_eq_wPt_of_mem_normalizerPoints hn with h | h
      · exact h
      · exact absurd (h ▸ hz) wPt_not_mem_centralizerPoints)
  change (torus.centralizerPoints.subgroupOf torus.normalizerPoints).index = 2
  rw [hbot, Subgroup.index_bot, card_normalizerPoints_torus]

end GL2Model

end AlgebraicGeometry.AffineGroupScheme.ParabolicSubgroupExample
