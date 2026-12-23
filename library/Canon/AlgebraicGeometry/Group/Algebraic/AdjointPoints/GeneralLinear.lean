import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.RationalForm

universe u

open CategoryTheory TensorProduct
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGroup

section RationalForm

variable (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K]
variable (V₀ : Type u) [AddCommGroup V₀] [Module k V₀]

/-- For a `K`-algebra `R` that is a `k`-algebra compatibly, `R ⊗_K (K ⊗_k V₀) ≃ R ⊗_k V₀` as
`R`-modules, `r ⊗ (c ⊗ v) ↦ (c r) ⊗ v` (Mathlib's `cancelBaseChange`).

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glCancelEquiv (R : Type u) [CommRing R] [Algebra K R] [Algebra k R]
    [IsScalarTower k K R] : R ⊗[K] (K ⊗[k] V₀) ≃ₗ[R] R ⊗[k] V₀ :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R V₀

/-- Conjugation by `glCancelEquiv`: `GL_R(R ⊗_k V₀) ≃* GL_R(R ⊗_K (K ⊗_k V₀))`,
`f ↦ e⁻¹ ∘ f ∘ e` for `e : R ⊗_K (K ⊗_k V₀) ≃ R ⊗_k V₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glBaseChangeEquiv (R : Type u) [CommRing R] [Algebra K R] [Algebra k R]
    [IsScalarTower k K R] :
    LinearMap.GeneralLinearGroup R (R ⊗[k] V₀) ≃*
      LinearMap.GeneralLinearGroup R (R ⊗[K] (K ⊗[k] V₀)) :=
  LinearMap.GeneralLinearGroup.congrLinearEquiv (glCancelEquiv k V₀ R).symm

/-- The component at a `K`-algebra `R` of the comparison `GL_k(V₀) ∘ res ≅ GL_K(K ⊗_k V₀)`:
`glBaseChangeEquiv` with `R` a `k`-algebra through `k → K → R` (as `restrictScalarsToBase`).

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glFormEquiv (R : CommAlgCat.{u} K) :
    (CommAlgCat.restrictScalarsToBase k ⋙ Module.generalLinearGroupFunctor k V₀).obj R ≃*
      (Module.generalLinearGroupFunctor K (K ⊗[k] V₀)).obj R :=
  letI : Algebra k R := Algebra.compHom _ (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  glBaseChangeEquiv k V₀ R

/-- `glBaseChangeEquiv f` acts on `x : R ⊗_K (K ⊗_k V₀)` by transporting `x` along
`glCancelEquiv`, applying `f`, and transporting back: `x ↦ e⁻¹ (f (e x))`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glBaseChangeEquiv_apply (R : Type u) [CommRing R] [Algebra K R] [Algebra k R]
    [IsScalarTower k K R] (f : LinearMap.GeneralLinearGroup R (R ⊗[k] V₀))
    (x : R ⊗[K] (K ⊗[k] V₀)) :
    (glBaseChangeEquiv k (K := K) V₀ R f : Module.End R (R ⊗[K] (K ⊗[k] V₀))) x =
      (glCancelEquiv k V₀ R).symm ((f : Module.End R (R ⊗[k] V₀)) (glCancelEquiv k V₀ R x)) :=
  rfl

/-- `glCancelEquiv` commutes with base change along a `K`-algebra map `φ : R → S`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glCancelEquiv_symm_rTensor {R S : Type u} [CommRing R] [Algebra K R] [Algebra k R]
    [IsScalarTower k K R] [CommRing S] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    (φ : R →ₐ[K] S) (y : R ⊗[k] V₀) :
    φ.toLinearMap.rTensor (K ⊗[k] V₀) ((glCancelEquiv k V₀ R).symm y) =
      (glCancelEquiv k V₀ S).symm ((φ.restrictScalars k).toLinearMap.rTensor V₀ y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r v => rfl
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

/-- `glBaseChangeEquiv` commutes with base change along a `K`-algebra map `φ : R → S`: base
change over `k` (along `φ` seen over `k`), then conjugation, is conjugation, then base change over
`K`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glBaseChangeEquiv_baseChange {R S : Type u} [CommRing R] [Algebra K R] [Algebra k R]
    [IsScalarTower k K R] [CommRing S] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    (φ : R →ₐ[K] S) (f : LinearMap.GeneralLinearGroup R (R ⊗[k] V₀)) :
    (glBaseChangeEquiv k (K := K) V₀ S
        (Units.map (Module.End.baseChangeAlgHom (φ.restrictScalars k)) f) :
      Module.End S (S ⊗[K] (K ⊗[k] V₀))) =
    Module.End.baseChangeAlgHom φ
      (glBaseChangeEquiv k (K := K) V₀ R f : Module.End R (R ⊗[K] (K ⊗[k] V₀))) := by
  have H0 : ∀ v : V₀,
      (glBaseChangeEquiv k (K := K) V₀ S
          (Units.map (Module.End.baseChangeAlgHom (φ.restrictScalars k)) f) :
        Module.End S (S ⊗[K] (K ⊗[k] V₀))) ((1 : S) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)) =
      Module.End.baseChangeAlgHom φ
        (glBaseChangeEquiv k (K := K) V₀ R f : Module.End R (R ⊗[K] (K ⊗[k] V₀)))
        ((1 : S) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)) := by
    intro v
    rw [glBaseChangeEquiv_apply]
    simp only [glCancelEquiv, AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      Units.coe_map, Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
      Function.comp_apply, mk_apply]
    rw [glBaseChangeEquiv_apply]
    simp only [glCancelEquiv, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    exact (glCancelEquiv_symm_rTensor k V₀ φ _).symm
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add w w' hw hw' => rw [tmul_add, map_add, map_add, hw, hw']
    | tmul c v =>
      have e : (s ⊗ₜ[K] (c ⊗ₜ[k] v) : S ⊗[K] (K ⊗[k] V₀)) =
          (c • s) • ((1 : S) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)) := by
        rw [smul_tmul', smul_eq_mul, mul_one, smul_tmul, smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul, H0]

/-- The components `glFormEquiv` are natural in the `K`-algebra `R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glFormEquiv_naturality {R S : CommAlgCat.{u} K} (φ : R ⟶ S)
    (f : (CommAlgCat.restrictScalarsToBase k ⋙ Module.generalLinearGroupFunctor k V₀).obj R) :
    glFormEquiv k V₀ S (((CommAlgCat.restrictScalarsToBase k ⋙
      Module.generalLinearGroupFunctor k V₀).map φ).hom f) =
    ((Module.generalLinearGroupFunctor K (K ⊗[k] V₀)).map φ).hom (glFormEquiv k V₀ R f) := by
  let : Algebra k R := Algebra.compHom _ (algebraMap k K)
  let : Algebra k S := Algebra.compHom _ (algebraMap k K)
  exact Units.ext (@glBaseChangeEquiv_baseChange k K _ _ _ V₀ _ _ R S _ _ _
    (.of_algebraMap_eq' rfl) _ _ _ (.of_algebraMap_eq' rfl) φ.hom f)

/-- The natural isomorphism of group functors `GL_k(V₀) ∘ res ≅ GL_K(K ⊗_k V₀)` on `K`-algebras.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glFormIso :
    CommAlgCat.restrictScalarsToBase k ⋙ Module.generalLinearGroupFunctor k V₀ ≅
      Module.generalLinearGroupFunctor K (K ⊗[k] V₀) :=
  NatIso.ofComponents (fun R => (glFormEquiv k V₀ R).toGrpIso) fun φ =>
    GrpCat.hom_ext (MonoidHom.ext fun f => glFormEquiv_naturality k V₀ φ f)

/-- The `k`-structure on `GL_K(K ⊗_k V₀)` with `k`-form `GL_k(V₀)`, the comparison `glFormIso`.
The corepresentability of `GL_k(V₀)` is an instance argument, as everywhere in the library (for
`V₀` finite free it is not proved here).

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glRationalStructure
    [(Module.generalLinearGroupFunctor k V₀ ⋙ forget GrpCat).IsCorepresentable] :
    RationalGroupStructure k (Module.generalLinearGroupFunctor K (K ⊗[k] V₀)) where
  form := Module.generalLinearGroupFunctor k V₀
  hom := (glFormIso k V₀).hom

/-- The comparison of `glRationalStructure` at `R` is `glFormEquiv`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glRationalStructure_hom_app_apply
    [(Module.generalLinearGroupFunctor k V₀ ⋙ forget GrpCat).IsCorepresentable]
    (R : CommAlgCat.{u} K)
    (f : (CommAlgCat.restrictScalarsToBase k ⋙ Module.generalLinearGroupFunctor k V₀).obj R) :
    ((glRationalStructure k (K := K) V₀).hom.app R).hom f = glFormEquiv k V₀ R f :=
  rfl

/-- An `R`-linear map out of `R ⊗_K (K ⊗_k V₀)` is determined by its values on `1 ⊗ (1 ⊗ v)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glCancel_ext {R M : Type u} [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
    {f g : R ⊗[K] (K ⊗[k] V₀) →ₗ[R] M}
    (h : ∀ v : V₀, f ((1 : R) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)) = g ((1 : R) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v))) :
    f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add w w' hw hw' => rw [tmul_add, map_add, map_add, hw, hw']
    | tmul c v =>
      have e : (s ⊗ₜ[K] (c ⊗ₜ[k] v) : R ⊗[K] (K ⊗[k] V₀)) =
          (c • s) • ((1 : R) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)) := by
        rw [smul_tmul', smul_eq_mul, mul_one, smul_tmul, smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul, h]

omit [Field k] [Field K] [Algebra k K] [AddCommGroup V₀] [Module k V₀] in
/-- The base change `baseChangeAlgHom φ f` sends `1 ⊗ v` to the image of `f (1 ⊗ v)` under
`φ ⊗ id_V`, i.e. `φ.toLinearMap.rTensor V (f (1 ⊗ₜ v))`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem baseChangeAlgHom_one_tmul {A V R S : Type u} [CommRing A] [AddCommGroup V] [Module A V]
    [CommRing R] [Algebra A R] [CommRing S] [Algebra A S] (φ : R →ₐ[A] S)
    (f : Module.End R (R ⊗[A] V)) (v : V) :
    Module.End.baseChangeAlgHom φ f ((1 : S) ⊗ₜ[A] v) = φ.toLinearMap.rTensor V (f (1 ⊗ₜ v)) := by
  simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Function.comp_apply, mk_apply, one_smul]

/-- A `k`-point `f₀` of `GL_k(V₀)`, carried to `R` and through `glBaseChangeEquiv`, sends
`1 ⊗ (1 ⊗ v)` to `1 ⊗ (1 ⊗ F₀ v)`, `F₀ v = f₀(1 ⊗ v)` read in `V₀ = k ⊗_k V₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glBaseChangeEquiv_ofId_apply (R : Type u) [CommRing R] [Algebra K R] [Algebra k R]
    [IsScalarTower k K R] (f₀ : LinearMap.GeneralLinearGroup k (k ⊗[k] V₀)) (v : V₀) :
    (glBaseChangeEquiv k (K := K) V₀ R
        (Units.map (Module.End.baseChangeAlgHom (Algebra.ofId k R)) f₀) :
      Module.End R (R ⊗[K] (K ⊗[k] V₀))) ((1 : R) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)) =
    (1 : R) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] TensorProduct.lid k V₀
      ((f₀ : Module.End k (k ⊗[k] V₀)) ((1 : k) ⊗ₜ[k] v))) := by
  rw [glBaseChangeEquiv_apply]
  simp only [glCancelEquiv, AlgebraTensorModule.cancelBaseChange_tmul, one_smul, Units.coe_map,
    baseChangeAlgHom_one_tmul]
  generalize (f₀ : Module.End k (k ⊗[k] V₀)) ((1 : k) ⊗ₜ[k] v) = y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, tmul_add, tmul_add]
  | tmul a w =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, Algebra.ofId_apply,
      AlgebraTensorModule.cancelBaseChange_symm_tmul, TensorProduct.lid_tmul]
    rw [tmul_smul, ← algebraMap_smul K a, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one,
      ← IsScalarTower.algebraMap_apply]

/-- The `k`-rational point of `GL_K(K ⊗_k V₀)` given by a `k`-point `f₀` of `GL_k(V₀)` (image
under `GL_k(V₀)(k) → GL_k(V₀)(K) ≅ GL_K(K ⊗_k V₀)(K)`) sends `1 ⊗ (1 ⊗ v)` to
`1 ⊗ (1 ⊗ F₀ v)`, `F₀ v = f₀(1 ⊗ v)` read in `V₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glFormEquiv_map_apply
    (f₀ : (Module.generalLinearGroupFunctor k V₀).obj (CommAlgCat.of k k)) (v : V₀) :
    Units.val (α := Module.End K (K ⊗[K] (K ⊗[k] V₀)))
      (glFormEquiv k V₀ (CommAlgCat.of K K)
        (((Module.generalLinearGroupFunctor k V₀).map (CommAlgCat.ofHom (Algebra.ofId k
          (CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase k).obj
            (CommAlgCat.of K K)))))).hom f₀))
      ((1 : K) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)) =
    (1 : K) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] TensorProduct.lid k V₀
      (Units.val (α := Module.End k (k ⊗[k] V₀)) f₀ ((1 : k) ⊗ₜ[k] v))) :=
  @glBaseChangeEquiv_ofId_apply k K _ _ _ V₀ _ _ K _ _ (Algebra.compHom K (algebraMap k K))
    (@IsScalarTower.of_algebraMap_eq' k K K _ _ _ _ _ (Algebra.compHom K (algebraMap k K)) rfl)
    f₀ v

/-- The `k`-rational points of `GL_K(K ⊗_k V₀)` for `glRationalStructure` are the base changes of
the `k`-linear automorphisms of `V₀`: `g` is rational iff `g(1 ⊗ (1 ⊗ v)) = 1 ⊗ (1 ⊗ F₀ v)` for
some `F₀ : V₀ ≃ₗ[k] V₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glRationalStructure_mem_rationalPoints_iff
    [(Module.generalLinearGroupFunctor k V₀ ⋙ forget GrpCat).IsCorepresentable]
    (g : (Module.generalLinearGroupFunctor K (K ⊗[k] V₀)).obj (CommAlgCat.of K K)) :
    g ∈ (glRationalStructure k (K := K) V₀).rationalPoints ↔
      ∃ F₀ : V₀ ≃ₗ[k] V₀, ∀ v : V₀,
        Units.val (α := Module.End K (K ⊗[K] (K ⊗[k] V₀))) g ((1 : K) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)) =
          (1 : K) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] F₀ v) := by
  constructor
  · rintro ⟨f₀, rfl⟩
    refine ⟨(TensorProduct.lid k V₀).symm.trans
      ((LinearMap.GeneralLinearGroup.toLinearEquiv f₀).trans (TensorProduct.lid k V₀)),
      fun v => (glFormEquiv_map_apply k V₀ f₀ v).trans ?_⟩
    rfl
  · rintro ⟨F₀, hF₀⟩
    refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (F₀.baseChange k k V₀ V₀), ?_⟩
    refine Units.ext (glCancel_ext k V₀ fun v => ?_)
    refine (glFormEquiv_map_apply k V₀ _ v).trans ?_
    rw [hF₀]
    simp only [LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.baseChange_tmul,
      TensorProduct.lid_tmul, one_smul]

end RationalForm

section Transport

variable {K : Type u} [Field K] {V W : Type u} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Conjugation by the base change of a `K`-linear `e : V ≃ W`:
`GL_R(R ⊗_K V) ≃* GL_R(R ⊗_K W)`, `f ↦ (1 ⊗ e) ∘ f ∘ (1 ⊗ e)⁻¹`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glMapEquiv (e : V ≃ₗ[K] W) (R : Type u) [CommRing R] [Algebra K R] :
    LinearMap.GeneralLinearGroup R (R ⊗[K] V) ≃* LinearMap.GeneralLinearGroup R (R ⊗[K] W) :=
  LinearMap.GeneralLinearGroup.congrLinearEquiv (e.baseChange K R V W)

/-- `glMapEquiv e f` is the conjugate of `f` by the base change of `e`: it sends `x` to
`(1 ⊗ e) (f ((1 ⊗ e)⁻¹ x))`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glMapEquiv_apply (e : V ≃ₗ[K] W) (R : Type u) [CommRing R] [Algebra K R]
    (f : LinearMap.GeneralLinearGroup R (R ⊗[K] V)) (x : R ⊗[K] W) :
    (glMapEquiv e R f : Module.End R (R ⊗[K] W)) x =
      e.baseChange K R V W ((f : Module.End R (R ⊗[K] V)) ((e.baseChange K R V W).symm x)) :=
  rfl

/-- The base change of `e` commutes with base change along a `K`-algebra map `φ : R → S`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem baseChange_rTensor (e : V ≃ₗ[K] W) {R S : Type u} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (φ : R →ₐ[K] S) (y : R ⊗[K] V) :
    e.baseChange K S V W (φ.toLinearMap.rTensor V y) =
      φ.toLinearMap.rTensor W (e.baseChange K R V W y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r v => rfl
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

/-- `glMapEquiv e` commutes with base change along a `K`-algebra map `φ : R → S`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glMapEquiv_baseChange (e : V ≃ₗ[K] W) {R S : Type u} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (φ : R →ₐ[K] S) (f : LinearMap.GeneralLinearGroup R (R ⊗[K] V)) :
    (glMapEquiv e S (Units.map (Module.End.baseChangeAlgHom φ) f) :
      Module.End S (S ⊗[K] W)) =
    Module.End.baseChangeAlgHom φ (glMapEquiv e R f : Module.End R (R ⊗[K] W)) := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s w =>
    have hs : (s ⊗ₜ[K] w : S ⊗[K] W) = s • ((1 : S) ⊗ₜ[K] w) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, glMapEquiv_apply]
    simp only [LinearEquiv.baseChange_symm_tmul, Units.coe_map, Module.End.baseChangeAlgHom,
      MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp,
      LinearMap.coe_restrictScalars, Function.comp_apply, mk_apply, one_smul]
    rw [glMapEquiv_apply]
    simp only [LinearEquiv.baseChange_symm_tmul]
    exact congrArg (s • ·) (baseChange_rTensor e φ _)

/-- The component at a `K`-algebra `R` of `GL_K(V) ≅ GL_K(W)`: `glMapEquiv e R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glMapApp (e : V ≃ₗ[K] W) (R : CommAlgCat.{u} K) :
    (Module.generalLinearGroupFunctor K V).obj R ≃* (Module.generalLinearGroupFunctor K W).obj R :=
  glMapEquiv e R

/-- The components `glMapApp e` are natural in the `K`-algebra `R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glMapApp_naturality (e : V ≃ₗ[K] W) {R S : CommAlgCat.{u} K} (φ : R ⟶ S)
    (f : (Module.generalLinearGroupFunctor K V).obj R) :
    glMapApp e S (((Module.generalLinearGroupFunctor K V).map φ).hom f) =
      ((Module.generalLinearGroupFunctor K W).map φ).hom (glMapApp e R f) :=
  Units.ext (glMapEquiv_baseChange e φ.hom f)

/-- A `K`-linear `e : V ≃ W` gives the natural isomorphism `GL_K(V) ≅ GL_K(W)` of group functors
on `K`-algebras, by conjugation with `1 ⊗ e` on every `R ⊗_K V`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glMapIso (e : V ≃ₗ[K] W) :
    Module.generalLinearGroupFunctor K V ≅ Module.generalLinearGroupFunctor K W :=
  NatIso.ofComponents (fun R => (glMapApp e R).toGrpIso) fun φ =>
    GrpCat.hom_ext (MonoidHom.ext fun f => glMapApp_naturality e φ f)

end Transport

section Lie

variable (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K]

/-- A `k`-structure carried along an isomorphism `H ≅ H'` of group functors: the same `k`-form,
the comparison followed by the isomorphism.

See more: clay-harmonic-analysis-trace-formula, §1, pdf p. 391 (k-structures).
Catalogue: nt-def-adjoint-representation. -/
def rationalGroupStructureOfIso {H H' : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    (T : RationalGroupStructure k H) (i : H ≅ H') : RationalGroupStructure k H' where
  form := T.form
  hom := T.hom ≫ i.hom

/-- The `k`-structure on `GL_K(V)` with `k`-form `GL_k(V₀)`, given a `K`-linear
`e : K ⊗_k V₀ ≃ V`: `glRationalStructure` carried along `glMapIso e`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glRationalStructureOfEquiv {V₀ : Type u} [AddCommGroup V₀] [Module k V₀]
    [(Module.generalLinearGroupFunctor k V₀ ⋙ forget GrpCat).IsCorepresentable]
    {V : Type u} [AddCommGroup V] [Module K V] (e : K ⊗[k] V₀ ≃ₗ[K] V) :
    RationalGroupStructure k (Module.generalLinearGroupFunctor K V) :=
  rationalGroupStructureOfIso k (glRationalStructure k V₀) (glMapIso e)

/-- The `k`-rational points of a carried structure are the images of the old ones.

See more: clay-harmonic-analysis-trace-formula, §1, pdf p. 391 (k-structures).
Catalogue: nt-def-adjoint-representation. -/
theorem rationalGroupStructureOfIso_rationalPoints {H H' : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    (T : RationalGroupStructure k H) (i : H ≅ H') :
    (rationalGroupStructureOfIso k T i).rationalPoints =
      T.rationalPoints.map (i.hom.app (CommAlgCat.of K K)).hom := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

/-- The `k`-rational points of `GL_K(V)` for the structure carried along `e : K ⊗_k V₀ ≃ V`:
`g` is rational iff `g(1 ⊗ e(1 ⊗ v)) = 1 ⊗ e(1 ⊗ F₀ v)` for some `F₀ : V₀ ≃ₗ[k] V₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem glRationalStructureOfEquiv_mem_rationalPoints_iff {V₀ : Type u} [AddCommGroup V₀]
    [Module k V₀] [(Module.generalLinearGroupFunctor k V₀ ⋙ forget GrpCat).IsCorepresentable]
    {V : Type u} [AddCommGroup V] [Module K V] (e : K ⊗[k] V₀ ≃ₗ[K] V)
    (g : (Module.generalLinearGroupFunctor K V).obj (CommAlgCat.of K K)) :
    g ∈ (glRationalStructureOfEquiv k e).rationalPoints ↔
      ∃ F₀ : V₀ ≃ₗ[k] V₀, ∀ v : V₀,
        Units.val (α := Module.End K (K ⊗[K] V)) g ((1 : K) ⊗ₜ[K] e ((1 : K) ⊗ₜ[k] v)) =
          (1 : K) ⊗ₜ[K] e ((1 : K) ⊗ₜ[k] F₀ v) := by
  rw [glRationalStructureOfEquiv, rationalGroupStructureOfIso_rationalPoints]
  have key : g ∈ (glRationalStructure k (K := K) V₀).rationalPoints.map
      ((glMapIso e).hom.app (CommAlgCat.of K K)).hom ↔
      (glMapApp e (CommAlgCat.of K K)).symm g ∈
        (glRationalStructure k (K := K) V₀).rationalPoints := by
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ((glMapApp e (CommAlgCat.of K K)).symm_apply_apply h).symm ▸ hh
    · intro hh
      exact ⟨_, hh, (glMapApp e (CommAlgCat.of K K)).apply_symm_apply g⟩
  rw [key, glRationalStructure_mem_rationalPoints_iff]
  refine exists_congr fun F₀ => forall_congr' fun v => ?_
  change (e.baseChange K K _ _).symm (Units.val (α := Module.End K (K ⊗[K] V)) g
      ((e.baseChange K K _ _) ((1 : K) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v)))) = _ ↔ _
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul]

/-- For a `k`-group `G` (a `k`-structure `S`) that is algebraic, the `k`-structure on `GL(g)`,
`g = Lie G`, with `k`-form `GL(g(k))`, `g(k) = Lie(G₀)`, through the printed `g ≃ K ⊗_k g(k)`
(`lieBaseChangeEquiv`). The source's statement that the adjoint representation is defined
over `k` is to be read with this structure.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def glLieRationalStructure {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (S : RationalGroupStructure k G)
    (hG : IsAlgebraicGroup G)
    [(Module.generalLinearGroupFunctor k (LieVec S.form) ⋙ forget GrpCat).IsCorepresentable] :
    RationalGroupStructure k (Module.generalLinearGroupFunctor K (LieVec G)) :=
  glRationalStructureOfEquiv k (lieBaseChangeEquiv S hG)

/-- `Ad` of a `k`-rational point `g = S.hom(ι g₀)` of a `k`-group `G` is a `k`-rational point of
`GL(g)` for `glLieRationalStructure`: on `1 ⊗ (1 ⊗ x₀)`, `x₀ ∈ g(k)`, it is
`1 ⊗ (1 ⊗ Ad₀(g₀) x₀)`, with `Ad₀` the adjoint representation of the `k`-form. This is the
source's statement that `Ad` is defined over `k`, read on `k`-points.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_mem_rationalPoints {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (S : RationalGroupStructure k G)
    (hG : IsAlgebraicGroup G)
    [(Module.generalLinearGroupFunctor k (LieVec S.form) ⋙ forget GrpCat).IsCorepresentable]
    (g₀ : S.form.obj (CommAlgCat.of k k)) :
    ((adjointRep hG).app (CommAlgCat.of K K)).hom
        ((S.form.map (CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.carrier
          ((CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K K))))) ≫
          S.hom.app (CommAlgCat.of K K)).hom g₀) ∈
      (glLieRationalStructure k S hG).rationalPoints := by
  rw [glLieRationalStructure, glRationalStructureOfEquiv_mem_rationalPoints_iff]
  set A₀ : LinearMap.GeneralLinearGroup k (k ⊗[k] LieVec S.form) :=
    ((adjointRep (isAlgebraicGroup_form S hG)).app (CommAlgCat.of k k)).hom g₀ with hA₀
  refine ⟨(TensorProduct.lid k (LieVec S.form)).symm.trans
    ((LinearMap.GeneralLinearGroup.toLinearEquiv A₀).trans
      (TensorProduct.lid k (LieVec S.form))), fun v => ?_⟩
  have hA : (A₀ : Module.End k (k ⊗[k] LieVec S.form)) ((1 : k) ⊗ₜ[k] toVec (ofVec v)) =
      (1 : k) ⊗ₜ[k] toVec (adjoint S.form g₀ (ofVec v)) :=
    adjointRep_app_one_tmul (isAlgebraicGroup_form S hG) g₀ (ofVec v)
  have hF : ((TensorProduct.lid k (LieVec S.form)).symm.trans
      ((LinearMap.GeneralLinearGroup.toLinearEquiv A₀).trans
        (TensorProduct.lid k (LieVec S.form)))) v = toVec (adjoint S.form g₀ (ofVec v)) := by
    change TensorProduct.lid k (LieVec S.form)
      ((A₀ : Module.End k (k ⊗[k] LieVec S.form)) ((1 : k) ⊗ₜ[k] toVec (ofVec v))) = _
    rw [hA, TensorProduct.lid_tmul, one_smul]
  rw [hF]
  have h1 := adjointRep_app_one_tmul hG
    ((S.form.map (CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.carrier
      ((CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K K))))) ≫
      S.hom.app (CommAlgCat.of K K)).hom g₀)
    (ofVec (lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] toVec (ofVec v))))
  have h2 := adjoint_lieBaseChangeEquiv_one_tmul S hG g₀ (ofVec v)
  exact h1.trans (congrArg (fun x => (1 : K) ⊗ₜ[K] toVec x) h2)

end Lie

end AlgebraicGroup
