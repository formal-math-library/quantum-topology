import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Tactic.FinCases

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ReductiveWideningDerived

variable (k : Type) [CommRing k]

/-- The additive group `𝔾_a(R) = R` (written multiplicatively) over a commutative ring `k`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def addGroup : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Spec k[X]` corepresents `𝔾_a`: `Hom_k(k[X], R) ≃ R`, `f ↦ f(X)`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def addGroupCorep :
    (addGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k (Polynomial k)) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd (f.hom Polynomial.X) : Multiplicative Y)
      invFun := fun y =>
        CommAlgCat.ofHom (Polynomial.aeval (Multiplicative.toAdd (y : Multiplicative Y)))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))
      right_inv := fun y => by simp; rfl }
  homEquiv_comp _ _ := rfl

/-- `𝔾_a` is an affine group scheme: `k[X]` corepresents it.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
instance : (addGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (addGroupCorep k).isCorepresentable

variable (n : ℕ)

/-- `R ⊗_k kⁿ ≃ Rⁿ`, `R`-linearly.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def stdEquiv (R : Type) [CommRing R] [Algebra k R] : R ⊗[k] (Fin n → k) ≃ₗ[R] (Fin n → R) :=
  TensorProduct.piScalarRight k R R (Fin n)

/-- `Aut_R(R ⊗_k kⁿ) ≃ GLₙ(R)`, taking matrices in the standard basis.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def glMatEquiv (R : Type) [CommRing R] [Algebra k R] :
    (Module.End R (R ⊗[k] (Fin n → k)))ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.mapEquiv (((stdEquiv k n R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin n)).toRingEquiv).toMulEquiv

/-- The `(i, j)` entry of the matrix of `g` is the `i`-th coordinate of `g (1 ⊗ eⱼ)`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem glMatEquiv_apply (R : Type) [CommRing R] [Algebra k R]
    (g : (Module.End R (R ⊗[k] (Fin n → k)))ˣ) (i j : Fin n) :
    ((glMatEquiv k n R g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j =
      stdEquiv k n R ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp [glMatEquiv, LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjRingEquiv,
    stdEquiv]

/-- The coordinates of `(φ ⊗ 1) w` are the images under `φ` of those of `w`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem stdEquiv_rTensor {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (w : R ⊗[k] (Fin n → k)) (i : Fin n) :
    stdEquiv k n S (φ.toLinearMap.rTensor _ w) i = φ (stdEquiv k n R w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [stdEquiv, TensorProduct.piScalarRightHom_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Base change of `Aut_R(R ⊗_k kⁿ)` along `φ` is the entrywise map on matrices.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem glMatEquiv_map {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (g : (Module.End R (R ⊗[k] (Fin n → k)))ˣ) :
    glMatEquiv k n S (Units.map (Module.End.baseChangeAlgHom φ) g) =
      Units.map (φ.toRingHom.mapMatrix : Matrix (Fin n) (Fin n) R →+* _).toMonoidHom
        (glMatEquiv k n R g) := by
  apply Units.ext
  ext i j
  rw [glMatEquiv_apply]
  change _ = φ (((glMatEquiv k n R g : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R) i j)
  rw [glMatEquiv_apply, ← stdEquiv_rTensor]
  simp [Module.End.baseChangeAlgHom]

/-- The polynomial ring in the entries `x_{ij}` (`false`) and `y_{ij}` (`true`).

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
abbrev glPoly : Type := MvPolynomial (Bool × Fin n × Fin n) k

/-- The generic matrices `X = (x_{ij})` (`b = false`) and `Y = (y_{ij})` (`b = true`).

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def glMat (b : Bool) : Matrix (Fin n) (Fin n) (glPoly k n) :=
  Matrix.of fun i j => MvPolynomial.X (b, i, j)

/-- The entries of `XY - 1` and `YX - 1`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def glRel : Set (glPoly k n) :=
  Set.range (fun ij : Fin n × Fin n => (glMat k n false * glMat k n true - 1) ij.1 ij.2) ∪
  Set.range (fun ij : Fin n × Fin n => (glMat k n true * glMat k n false - 1) ij.1 ij.2)

/-- The coordinate ring `k[x_{ij}, y_{ij}] / (XY - 1, YX - 1)` of `GLₙ`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
abbrev glRing : Type := glPoly k n ⧸ Ideal.span (glRel k n)

/-- A map that kills the relations sends `X` and `Y` to mutually inverse matrices.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem glMat_map_mul {Y : Type} [CommRing Y] [Algebra k Y] (g : glPoly k n →ₐ[k] Y)
    (hg : ∀ r ∈ glRel k n, g r = 0) (b : Bool) :
    (glMat k n b).map g * (glMat k n (!b)).map g = 1 := by
  have hb : ∀ i j, ((glMat k n b * glMat k n (!b) - 1) i j) ∈ glRel k n := by
    intro i j
    cases b
    · exact Or.inl ⟨(i, j), rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have key : g.toRingHom.mapMatrix (glMat k n b * glMat k n (!b) - 1) = 0 := by
    ext i j
    exact hg _ (hb i j)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at key
  exact key

/-- Evaluation of `x_{ij}`, `y_{ij}` at an invertible matrix and its inverse.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def glEval {Y : Type} [CommRing Y] [Algebra k Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    glPoly k n →ₐ[k] Y :=
  MvPolynomial.aeval fun x : Bool × Fin n × Fin n =>
    if x.1 then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) x.2.1 x.2.2
    else (U : Matrix (Fin n) (Fin n) Y) x.2.1 x.2.2

/-- Evaluation at `U` sends `X` to `U` and `Y` to `U⁻¹`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem glEval_glMat {Y : Type} [CommRing Y] [Algebra k Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ)
    (b : Bool) : (glEval k n U).toRingHom.mapMatrix (glMat k n b) =
      if b then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) else U := by
  ext i j
  cases b <;> simp [glEval, glMat]

/-- Evaluation at an invertible matrix kills the relations.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem glEval_rel {Y : Type} [CommRing Y] [Algebra k Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    Ideal.span (glRel k n) ≤ RingHom.ker (glEval k n U).toRingHom := by
  rw [Ideal.span_le]
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · change (glEval k n U).toRingHom ((glMat k n false * glMat k n true - 1) i j) = 0
    rw [show (glEval k n U).toRingHom ((glMat k n false * glMat k n true - 1) i j) =
      ((glEval k n U).toRingHom.mapMatrix (glMat k n false * glMat k n true - 1)) i j from rfl,
      map_sub, map_mul, map_one, glEval_glMat, glEval_glMat]
    simp
  · change (glEval k n U).toRingHom ((glMat k n true * glMat k n false - 1) i j) = 0
    rw [show (glEval k n U).toRingHom ((glMat k n true * glMat k n false - 1) i j) =
      ((glEval k n U).toRingHom.mapMatrix (glMat k n true * glMat k n false - 1)) i j from rfl,
      map_sub, map_mul, map_one, glEval_glMat, glEval_glMat]
    simp

/-- `k`-algebra maps `glRing → Y` are the invertible `n × n` matrices over `Y`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def glPoints (Y : Type) [CommRing Y] [Algebra k Y] :
    (glRing k n →ₐ[k] Y) ≃ (Matrix (Fin n) (Fin n) Y)ˣ where
  toFun f :=
    have hg : ∀ r ∈ glRel k n, (f.comp (Ideal.Quotient.mkₐ k _)) r = 0 := fun r hr => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)]
    ⟨(glMat k n false).map (f.comp (Ideal.Quotient.mkₐ k _)),
      (glMat k n true).map (f.comp (Ideal.Quotient.mkₐ k _)),
      glMat_map_mul k n _ hg false, glMat_map_mul k n _ hg true⟩
  invFun U := Ideal.Quotient.liftₐ _ (glEval k n U) fun r hr => glEval_rel k n U hr
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨b, i, j⟩
    cases b
    · exact congrFun (congrFun (glEval_glMat k n _ false) i) j |>.trans (by simp [glMat])
    · exact congrFun (congrFun (glEval_glMat k n _ true) i) j |>.trans (by simp [glMat])
  right_inv U := by
    apply Units.ext
    exact glEval_glMat k n U false

/-- The group functor `GL_{kⁿ}` is corepresented by `glRing`, over any commutative ring `k`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def glCorep :
    (Module.generalLinearGroupFunctor k (Fin n → k) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of k (glRing k n)) where
  homEquiv {Y} :=
    { toFun := fun f => (glMatEquiv k n Y).symm (glPoints k n Y f.hom)
      invFun := fun g => CommAlgCat.ofHom ((glPoints k n Y).symm (glMatEquiv k n Y g))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp
      right_inv := fun g => by
        change (glMatEquiv k n Y).symm ((glPoints k n Y) ((glPoints k n Y).symm
          (glMatEquiv k n Y g))) = g
        rw [Equiv.apply_symm_apply]
        exact (glMatEquiv k n Y).symm_apply_apply (g : (Module.End Y (Y ⊗[k] (Fin n → k)))ˣ) }
  homEquiv_comp {Y Y'} f g := by
    apply (glMatEquiv k n Y').injective
    change glMatEquiv k n Y' ((glMatEquiv k n Y').symm _) =
      glMatEquiv k n Y' (Units.map (Module.End.baseChangeAlgHom f.hom)
        ((glMatEquiv k n Y).symm _))
    rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

/-- `GL_{kⁿ}` is an affine group scheme: `glRing` corepresents it.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
instance : (Module.generalLinearGroupFunctor k (Fin n → k) ⋙ forget GrpCat).IsCorepresentable :=
  (glCorep k n).isCorepresentable

/-- The ring isomorphism `End_R(R ⊗_k kⁿ) ≃ Mₙ(R)` (matrices in the standard basis), the ring
isomorphism underlying `glMatEquiv`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def endMatEquiv (R : Type) [CommRing R] [Algebra k R] :
    Module.End R (R ⊗[k] (Fin n → k)) ≃+* Matrix (Fin n) (Fin n) R :=
  ((stdEquiv k n R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin n)).toRingEquiv

/-- The endomorphism of the automorphism with matrix `u` is the endomorphism with matrix `u`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem coe_glMatEquiv_symm (R : Type) [CommRing R] [Algebra k R]
    (u : (Matrix (Fin n) (Fin n) R)ˣ) :
    (((glMatEquiv k n R).symm u : (Module.End R (R ⊗[k] (Fin n → k)))ˣ) :
      Module.End R (R ⊗[k] (Fin n → k))) = (endMatEquiv k n R).symm u :=
  rfl

/-- The upper unipotent matrices `x ↦ [[1, x], [0, 1]]`, a homomorphism `(R, +) → GL₂(R)`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def unipotentHom (R : Type) [CommRing R] : Multiplicative R →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun x := ⟨!![1, Multiplicative.toAdd x; 0, 1], !![1, -Multiplicative.toAdd x; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' x y := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm])

/-- A ring map carries `[[1, x], [0, 1]]` to `[[1, φ x], [0, 1]]`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem map_unipotentHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : Multiplicative R) :
    Units.map (φ.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom (unipotentHom R x) =
      unipotentHom S (Multiplicative.ofAdd (φ (Multiplicative.toAdd x))) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentHom]

/-- `[[1, x], [0, 1]] - 1` is nilpotent, as an endomorphism of `R ⊗_k k²`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem isNilpotent_unipotentHom_sub_one (R : Type) [CommRing R] [Algebra k R]
    (x : Multiplicative R) :
    IsNilpotent ((((glMatEquiv k 2 R).symm (unipotentHom R x) :
      (Module.End R (R ⊗[k] (Fin 2 → k)))ˣ) : Module.End R (R ⊗[k] (Fin 2 → k))) - 1) := by
  have hM : (unipotentHom R x : Matrix (Fin 2) (Fin 2) R) =
      1 + !![0, Multiplicative.toAdd x; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotentHom]
  have hN : (!![0, Multiplicative.toAdd x; 0, 0] : Matrix (Fin 2) (Fin 2) R) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]
  have hNil : IsNilpotent ((endMatEquiv k 2 R).symm !![0, Multiplicative.toAdd x; 0, 0]) :=
    ⟨2, by rw [← map_pow, hN, map_zero]⟩
  rw [coe_glMatEquiv_symm, hM, map_add, map_one]
  convert hNil using 1
  exact add_sub_cancel_left (1 : Module.End R (R ⊗[k] (Fin 2 → k))) _

/-- A morphism `f : H → G` is a closed embedding as soon as the comorphism computed from any
pair of corepresentations is surjective.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem isClosedEmbedding_of_corep {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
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

/-- The representation `𝔾_a → GL_2` over a commutative ring `k`, `x ↦ [[1, x], [0, 1]]`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def addToGlTwo : addGroup k ⟶ Module.generalLinearGroupFunctor k (Fin 2 → k) where
  app R := GrpCat.ofHom (((glMatEquiv k 2 R).symm.toMonoidHom).comp (unipotentHom R))
  naturality R S φ := by
    ext x
    apply (glMatEquiv k 2 S).injective
    change glMatEquiv k 2 S ((glMatEquiv k 2 S).symm (unipotentHom S
        (Multiplicative.ofAdd (φ.hom (Multiplicative.toAdd x))))) =
      glMatEquiv k 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
        ((glMatEquiv k 2 R).symm (unipotentHom R x)))
    rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact (map_unipotentHom φ.hom.toRingHom x).symm

/-- `x ↦ [[1, x], [0, 1]]` is faithful over any commutative ring `k`: the comorphism
`O(GL_2) → k[X]` sends the entry `x₁₂` to `X`, so it is surjective.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem isFaithful_addToGlTwo : Representation.IsFaithful (addToGlTwo k) := by
  refine isClosedEmbedding_of_corep k (addGroupCorep k) (glCorep k 2) _ ?_
  intro p
  refine ⟨Polynomial.aeval (Ideal.Quotient.mk (Ideal.span (glRel k 2))
    (MvPolynomial.X (false, 0, 1))) p, ?_⟩
  change ((glPoints k 2 (Polynomial k)).symm (glMatEquiv k 2 (Polynomial k)
    ((glMatEquiv k 2 (Polynomial k)).symm (unipotentHom (Polynomial k)
      (Multiplicative.ofAdd Polynomial.X))))) (Polynomial.aeval (Ideal.Quotient.mk
        (Ideal.span (glRel k 2)) (MvPolynomial.X (false, 0, 1))) p) = p
  rw [MulEquiv.apply_symm_apply, ← Polynomial.aeval_algHom_apply]
  have hX : (glPoints k 2 (Polynomial k)).symm (unipotentHom (Polynomial k)
      (Multiplicative.ofAdd Polynomial.X)) (Ideal.Quotient.mk (Ideal.span (glRel k 2))
        (MvPolynomial.X (false, 0, 1))) = Polynomial.X := by
    change glEval k 2 (unipotentHom (Polynomial k) (Multiplicative.ofAdd Polynomial.X))
      (MvPolynomial.X (false, 0, 1)) = _
    simp [glEval, unipotentHom]
  rw [hX, Polynomial.aeval_X_left_apply]

/-- The trivial group functor `R ↦ 1` over `k`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def oneGroup : CommAlgCat.{0} k ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of PUnit.{1})

/-- `Spec k` corepresents the trivial group: `Hom_k(k, R)` is a point.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def oneGroupCorep :
    (oneGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-- The trivial group is an affine group scheme: `k` corepresents it.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
instance : (oneGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (oneGroupCorep k).isCorepresentable

/-- The unit morphism `1 → G`.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
def unitHom (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) : oneGroup k ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [oneGroup]

/-- The unit `1 → G` of an affine group scheme is a closed embedding: every `k`-algebra map into
`O(1) ≅ k` is surjective.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem isClosedEmbedding_unitHom (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (unitHom k G) := by
  intro b
  let e := (oneGroupCorep k).isoCoreprX
  let A := FunctorOfPoints.ringOfFunctions (G ⋙ forget GrpCat)
  refine ⟨algebraMap k A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

/-- The trivial group over the field `ℚ` is smooth.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem isSmooth_oneGroup : IsSmooth (oneGroup ℚ) := by
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType ℚ ℚ))
    (CommAlgCat.algEquivOfIso (oneGroupCorep ℚ).isoCoreprX), ?_⟩
  have : Algebra.IsGeometricallyReduced ℚ ℚ := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.rid ℚ ℚ (AlgebraicClosure ℚ))
      (Algebra.TensorProduct.rid ℚ ℚ (AlgebraicClosure ℚ)).injective
  let e := CommAlgCat.algEquivOfIso (oneGroupCorep ℚ).isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The identity of an affine group scheme is a closed embedding.

See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem isClosedEmbedding_id (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (𝟙 G) := by
  have h : comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat)) = 𝟙 _ := by
    exact (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)
  intro b
  exact ⟨b, by rw [h]; rfl⟩

/-- Fact (1): the module's `IsDerivedSubgroup` holds of the unit `1 → 𝔾_a` over `ℚ`: a closed
embedding of the smooth trivial group whose `ℚ̄`-points are the commutator subgroup `1` of the
commutative `𝔾_a(ℚ̄)`.
See more: Getz–Hahn, An introduction to automorphic representations, p. 10, pdf p. 10.
Catalogue: nt-con-derived-subgroup. -/
theorem isDerivedSubgroup_unitHom_addGroup : IsDerivedSubgroup (unitHom ℚ (addGroup ℚ)) := by
  refine ⟨isClosedEmbedding_unitHom ℚ _, isSmooth_oneGroup, ?_⟩
  rw [show ((unitHom ℚ (addGroup ℚ)).app
      (CommAlgCat.of ℚ (AlgebraicClosure ℚ))).hom.range = ⊥ from MonoidHom.range_one]
  exact ((commutator_eq_bot_iff _).mpr
    ⟨⟨fun a b => @mul_comm (Multiplicative (AlgebraicClosure ℚ)) _ a b⟩⟩).symm

end AlgebraicGeometry.AffineGroupScheme.ReductiveWideningDerived
