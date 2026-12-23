import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.Representation
import Mathlib.RingTheory.Finiteness.Descent

universe u

open CategoryTheory TensorProduct
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGroup

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The base-change adjunction for commutative algebras: `K`-algebra maps `K ⊗_k A → R` are the
`k`-algebra maps `A → R`, `R` restricted to `k`; `f ↦ (a ↦ f(1 ⊗ a))`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394, where a group over `K` with a
`k`-structure is considered; this equivalence is the algebraic input for comparing the two.
Catalogue: nt-def-adjoint-representation. -/
def baseChangeHomEquiv (A : CommAlgCat.{u} k) (R : CommAlgCat.{u} K) :
    (CommAlgCat.of K (K ⊗[k] A) ⟶ R) ≃ (A ⟶ (CommAlgCat.restrictScalarsToBase k).obj R) :=
  letI : Algebra k R := Algebra.compHom _ (algebraMap k K)
  haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
  { toFun := fun f => CommAlgCat.ofHom ((AlgHom.liftEquiv k K A R).symm f.hom)
    invFun := fun g => CommAlgCat.ofHom (AlgHom.liftEquiv k K A R g.hom)
    left_inv := fun f =>
      CommAlgCat.hom_ext ((AlgHom.liftEquiv k K A R).apply_symm_apply f.hom)
    right_inv := fun g =>
      CommAlgCat.hom_ext ((AlgHom.liftEquiv k K A R).symm_apply_apply g.hom) }

/-- `baseChangeHomEquiv f` sends `a` to `f(1 ⊗ a)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem baseChangeHomEquiv_apply (A : CommAlgCat.{u} k) (R : CommAlgCat.{u} K)
    (f : CommAlgCat.of K (K ⊗[k] A) ⟶ R) (a : A) :
    (baseChangeHomEquiv A R f).hom a = f.hom ((1 : K) ⊗ₜ[k] a) :=
  rfl

/-- The inverse of `baseChangeHomEquiv` sends `c ⊗ a` to `c · g(a)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem baseChangeHomEquiv_symm_tmul (A : CommAlgCat.{u} k) (R : CommAlgCat.{u} K)
    (g : A ⟶ (CommAlgCat.restrictScalarsToBase k).obj R) (c : K) (a : A) :
    ((baseChangeHomEquiv A R).symm g).hom (c ⊗ₜ[k] a) =
      algebraMap K R c * (show (R : Type u) from g.hom a) :=
  Algebra.smul_def c (show (R : Type u) from g.hom a)

/-- `baseChangeHomEquiv` is natural in the `K`-algebra `R`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem baseChangeHomEquiv_comp (A : CommAlgCat.{u} k) {R R' : CommAlgCat.{u} K}
    (f : CommAlgCat.of K (K ⊗[k] A) ⟶ R) (φ : R ⟶ R') :
    baseChangeHomEquiv A R' (f ≫ φ) =
      baseChangeHomEquiv A R f ≫ (CommAlgCat.restrictScalarsToBase k).map φ :=
  rfl

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} (S : RationalGroupStructure k G)

/-- The `K`-algebra `K ⊗_k O(G₀)` corepresents the `k`-form restricted to `K`-algebras,
`R ↦ G₀(R)`: a map `K ⊗_k O(G₀) → R` is a `k`-map `O(G₀) → R`, i.e. a point of `G₀(R)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (`k`-structures on groups over
`K`).
Catalogue: nt-def-adjoint-representation. -/
def formResCorepresentableBy :
    ((CommAlgCat.restrictScalarsToBase k ⋙ S.form) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of K (K ⊗[k] (S.form ⋙ forget GrpCat).coreprX)) where
  homEquiv := (baseChangeHomEquiv _ _).trans (S.form ⋙ forget GrpCat).corepresentableBy.homEquiv
  homEquiv_comp φ f := by
    simp only [Equiv.trans_apply, baseChangeHomEquiv_comp]
    exact (S.form ⋙ forget GrpCat).corepresentableBy.homEquiv_comp _ _

/-- For a `k`-structure `S` on `G`, the `K`-algebra `K ⊗_k O(G₀)` corepresents `G`: a map
`K ⊗_k O(G₀) → R` is a point of `G₀(R)`, carried to `G(R)` by the comparison `S.hom`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (`k`-structures on groups over
`K`).
Catalogue: nt-def-adjoint-representation. -/
def formCorepresentableBy :
    (G ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of K (K ⊗[k] (S.form ⋙ forget GrpCat).coreprX)) :=
  (formResCorepresentableBy S).ofIso (Functor.isoWhiskerRight (asIso S.hom) (forget GrpCat))

/-- The point of `G(R)` of a map `f : K ⊗_k O(G₀) → R` is `S.hom` of the point of `G₀(R)` of
`a ↦ f(1 ⊗ a)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem formCorepresentableBy_homEquiv {R : CommAlgCat.{u} K}
    (f : CommAlgCat.of K (K ⊗[k] (S.form ⋙ forget GrpCat).coreprX) ⟶ R) :
    (formCorepresentableBy S).homEquiv f =
      (S.hom.app R).hom ((S.form ⋙ forget GrpCat).corepresentableBy.homEquiv
        (baseChangeHomEquiv _ R f)) :=
  rfl

/-- The map `K ⊗_k O(G₀) → R` of a point `g ∈ G(R)`: `c ⊗ a ↦ c · u(a)`, `u : O(G₀) → R` the map
of the point `S.hom⁻¹(g) ∈ G₀(R)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem formCorepresentableBy_homEquiv_symm {R : CommAlgCat.{u} K} (g : G.obj R) :
    (formCorepresentableBy S).homEquiv.symm g =
      (baseChangeHomEquiv _ R).symm ((S.form ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
        (((inv S.hom).app R).hom g)) :=
  rfl

include S in
/-- A group functor with a `k`-structure is corepresentable (by `K ⊗_k O(G₀)`).

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isCorepresentable_of_rationalGroupStructure : (G ⋙ forget GrpCat).IsCorepresentable :=
  (formCorepresentableBy S).isCorepresentable

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The coordinate ring of a `k`-group: `O(G) ≅ K ⊗_k O(G₀)` in `K`-algebras, the comparison of
the two corepresenting objects of `G`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (`k`-structures on groups over
`K`).
Catalogue: nt-def-adjoint-representation. -/
def coordIso :
    (G ⋙ forget GrpCat).coreprX ≅ CommAlgCat.of K (K ⊗[k] (S.form ⋙ forget GrpCat).coreprX) where
  hom := (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
    ((formCorepresentableBy S).homEquiv (𝟙 _))
  inv := (formCorepresentableBy S).homEquiv.symm
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (𝟙 _))
  hom_inv_id := by
    rw [Functor.CorepresentableBy.homEquiv_symm_comp,
      ← (formCorepresentableBy S).homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
  inv_hom_id := by
    rw [Functor.CorepresentableBy.homEquiv_symm_comp,
      ← (G ⋙ forget GrpCat).corepresentableBy.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- The coordinate ring of a `k`-group as an algebra isomorphism, `O(G) ≃ₐ[K] K ⊗_k O(G₀)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (`k`-structures on groups over
`K`).
Catalogue: nt-def-adjoint-representation. -/
def coordEquiv :
    (G ⋙ forget GrpCat).coreprX ≃ₐ[K] K ⊗[k] (S.form ⋙ forget GrpCat).coreprX :=
  CommAlgCat.algEquivOfIso (coordIso S)

/-- `coordIso` is compatible with points: the map `O(G) → R` of `g ∈ G(R)` is `coordIso`
followed by the map `K ⊗_k O(G₀) → R` of `g`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem homEquiv_symm_eq_coordIso_comp {R : CommAlgCat.{u} K} (g : G.obj R) :
    (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g =
      (coordIso S).hom ≫ (formCorepresentableBy S).homEquiv.symm g := by
  change _ = (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm _ ≫ _
  rw [Functor.CorepresentableBy.homEquiv_symm_comp,
    ← (formCorepresentableBy S).homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- `coordEquiv` is compatible with points: for `g ∈ G(R)` and `f ∈ O(G)`, `g(f)` is the value
at `coordEquiv f` of the map `K ⊗_k O(G₀) → R` of `g`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem homEquiv_symm_eq_comp_coordEquiv {R : CommAlgCat.{u} K} (g : G.obj R)
    (f : (G ⋙ forget GrpCat).coreprX) :
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom f =
      ((formCorepresentableBy S).homEquiv.symm g).hom (coordEquiv S f) := by
  rw [homEquiv_symm_eq_coordIso_comp S g]
  rfl

/-- The `k`-form of an algebraic group is algebraic: `O(G₀)` is of finite type over `k` when
`O(G) ≅ K ⊗_k O(G₀)` is of finite type over `K` (finite type descends along the faithfully flat
`k → K`).

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394, where the `k`-form of an
algebraic group is treated as an algebraic group over `k`; this is proved here by descent.
Catalogue: nt-def-adjoint-representation. -/
theorem isAlgebraicGroup_form (hG : IsAlgebraicGroup G) : IsAlgebraicGroup S.form := by
  have h : Algebra.FiniteType K (G ⋙ forget GrpCat).coreprX := hG
  have : Algebra.FiniteType K (K ⊗[k] (S.form ⋙ forget GrpCat).coreprX) :=
    h.equiv (coordEquiv S)
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat (T := K)

section BaseChangeDer

variable {A : Type u} [CommRing A] [Algebra k A] (e₀ : A →ₐ[k] k)

/-- The `K`-point `K ⊗_k A → K`, `c ⊗ a ↦ c e₀(a)`, of a `k`-point `e₀ : A → k`.

This is the base change to `K` of the point `e₀`, obtained by composing `e₀` with
`k → K` and extending `K`-linearly.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def baseChangePoint : K ⊗[k] A →ₐ[K] K :=
  AlgHom.liftEquiv k K A K ((Algebra.ofId k K).comp e₀)

/-- `baseChangePoint e₀ (c ⊗ a) = c e₀(a)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem baseChangePoint_tmul (c : K) (a : A) :
    baseChangePoint (K := K) e₀ (c ⊗ₜ[k] a) = c * algebraMap k K (e₀ a) :=
  rfl

variable {e₀}

/-- The `K`-linear extension `c ⊗ a ↦ c D(a)` of a `k`-derivation `D : A → K` at `e₀` is a
`K`-derivation of `K ⊗_k A` at `baseChangePoint e₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem liftBaseChange_mem_pointDer {D : A →ₗ[k] K} (hD : D ∈ pointDer e₀ K) :
    D.liftBaseChange K ∈ pointDer (baseChangePoint (K := K) e₀) K := by
  intro x y
  simp only [smul_eq_mul]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c' b =>
      have h : D (a * b) = e₀ a • D b + e₀ b • D a := hD a b
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, baseChangePoint_tmul,
        baseChangePoint_tmul, h]
      simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    | add y₁ y₂ h₁ h₂ =>
      rw [mul_add, map_add, h₁, h₂, map_add, map_add]
      ring
  | add x₁ x₂ h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, map_add, map_add]
    ring

/-- The restriction `a ↦ D(1 ⊗ a)` of a `K`-derivation of `K ⊗_k A` at `baseChangePoint e₀` is a
`k`-derivation `A → K` at `e₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem restrict_mem_pointDer {D : K ⊗[k] A →ₗ[K] K}
    (hD : D ∈ pointDer (baseChangePoint (K := K) e₀) K) :
    (D.restrictScalars k).comp (TensorProduct.mk k K A 1) ∈ pointDer e₀ K := by
  intro a b
  have h1 : (1 : K) ⊗ₜ[k] (a * b) = ((1 : K) ⊗ₜ[k] a) * ((1 : K) ⊗ₜ[k] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  change D ((1 : K) ⊗ₜ[k] (a * b)) = e₀ a • D ((1 : K) ⊗ₜ[k] b) + e₀ b • D ((1 : K) ⊗ₜ[k] a)
  rw [h1, hD, baseChangePoint_tmul, baseChangePoint_tmul]
  simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, one_mul]

/-- The restriction of the extension of `D` is `D`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem restrict_liftBaseChange (D : A →ₗ[k] K) :
    ((D.liftBaseChange K).restrictScalars k).comp (TensorProduct.mk k K A 1) = D :=
  LinearMap.ext fun a => LinearMap.liftBaseChange_one_tmul K D a

/-- The extension of the restriction of a `K`-linear `D : K ⊗_k A → K` is `D`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem liftBaseChange_restrict (D : K ⊗[k] A →ₗ[K] K) :
    ((D.restrictScalars k).comp (TensorProduct.mk k K A 1)).liftBaseChange K = D := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    rw [LinearMap.liftBaseChange_tmul]
    change c • D ((1 : K) ⊗ₜ[k] a) = D (c ⊗ₜ[k] a)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (K e₀)

/-- The `K`-linear map `K ⊗_k Der_{e₀}(A, k) → Hom_k(A, K)`, `c ⊗ D ↦ c D`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def derValBaseChange : K ⊗[k] pointDer e₀ k →ₗ[K] (A →ₗ[k] K) :=
  LinearMap.liftBaseChange K
    (LinearMap.llcomp k A k K (Algebra.linearMap k K) ∘ₗ (pointDer e₀ k).subtype)

/-- `derValBaseChange (c ⊗ D) a = c D(a)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem derValBaseChange_tmul (c : K) (D : pointDer e₀ k) (a : A) :
    derValBaseChange K e₀ (c ⊗ₜ[k] D) a = c * algebraMap k K (D.1 a) := by
  simp [derValBaseChange]

/-- `derValBaseChange` read through `m/m²`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem derValBaseChange_eq (x : K ⊗[k] pointDer e₀ k) :
    derValBaseChange K e₀ x =
      ((pointDerEquivCotangentDual e₀ K).symm
        (baseChangeDual _ K (LinearEquiv.lTensor K (pointDerEquivCotangentDual e₀ k) x))).1 := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    rfl
  | tmul r D =>
    refine LinearMap.ext fun f => ?_
    rw [derValBaseChange_tmul]
    change r * algebraMap k K (D.1 f) = baseChangeDual _ K
      (r ⊗ₜ[k] pointDerEquivCotangentDual e₀ k D)
        ((RingHom.ker e₀.toRingHom).toCotangent (toKer e₀ f))
    rw [baseChangeDual_tmul]
    change r * algebraMap k K (D.1 f) =
      r * algebraMap k K (D.1 (f - algebraMap k _ (e₀ f)))
    rw [map_sub, pointDer_map_algebraMap D.2, sub_zero]
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, map_add, Submodule.coe_add]

/-- `derValBaseChange` lands in the `k`-derivations `A → K` at `e₀`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem derValBaseChange_mem (x : K ⊗[k] pointDer e₀ k) :
    derValBaseChange K e₀ x ∈ pointDer e₀ K := by
  rw [derValBaseChange_eq]
  exact Subtype.prop _

variable [Algebra.FiniteType k A]

/-- For `A` of finite type, `derValBaseChange` is injective.

The proof identifies point derivations with the dual of the cotangent space of the kernel of
`e₀`, which is finite-dimensional, so that taking duals commutes with base change.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem derValBaseChange_injective : Function.Injective (derValBaseChange K e₀) := by
  have : Module.Finite k (RingHom.ker e₀.toRingHom).Cotangent := finite_cotangent _
  intro x y hxy
  rw [derValBaseChange_eq, derValBaseChange_eq] at hxy
  exact (LinearEquiv.lTensor K (pointDerEquivCotangentDual e₀ k)).injective
    ((baseChangeDual_bijective _ K).1
      ((pointDerEquivCotangentDual e₀ K).symm.injective (Subtype.ext hxy)))

/-- For `A` of finite type, every `k`-derivation `A → K` at `e₀` is in the image of
`derValBaseChange`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem exists_derValBaseChange_eq (D : A →ₗ[k] K) (hD : D ∈ pointDer e₀ K) :
    ∃ x, derValBaseChange K e₀ x = D := by
  have : Module.Finite k (RingHom.ker e₀.toRingHom).Cotangent := finite_cotangent _
  obtain ⟨y, hy⟩ := (baseChangeDual_bijective _ K).2 (pointDerEquivCotangentDual e₀ K ⟨D, hD⟩)
  refine ⟨(LinearEquiv.lTensor K (pointDerEquivCotangentDual e₀ k)).symm y, ?_⟩
  rw [derValBaseChange_eq, LinearEquiv.apply_symm_apply, hy, LinearEquiv.symm_apply_apply]

/-- For `A` of finite type over `k`: `K ⊗_k Der_{e₀}(A, k) ≃ Der_{e}(K ⊗_k A, K)`, `K`-linearly,
`e = baseChangePoint e₀`; `c ⊗ D` goes to `c' ⊗ a ↦ c' c D(a)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def derBaseChangeEquiv :
    K ⊗[k] pointDer e₀ k ≃ₗ[K] pointDer (baseChangePoint (K := K) e₀) K :=
  LinearEquiv.ofBijective
    (((LinearMap.liftBaseChangeEquiv K).toLinearMap ∘ₗ derValBaseChange K e₀).codRestrict
      (pointDer (baseChangePoint (K := K) e₀) K)
      (fun x => liftBaseChange_mem_pointDer (derValBaseChange_mem K e₀ x)))
    ⟨fun x y h => derValBaseChange_injective K e₀
        ((LinearMap.liftBaseChangeEquiv K).injective (congrArg Subtype.val h)),
      fun D => by
        obtain ⟨x, hx⟩ := exists_derValBaseChange_eq K e₀ _ (restrict_mem_pointDer D.2)
        refine ⟨x, Subtype.ext ?_⟩
        change (derValBaseChange K e₀ x).liftBaseChange K = D.1
        rw [hx, liftBaseChange_restrict]⟩

/-- `derBaseChangeEquiv (c ⊗ D) (c' ⊗ a) = c' c D(a)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem derBaseChangeEquiv_tmul_tmul (c : K) (D : pointDer e₀ k) (c' : K) (a : A) :
    (derBaseChangeEquiv K e₀ (c ⊗ₜ[k] D)).1 (c' ⊗ₜ[k] a) = c' * (c * algebraMap k K (D.1 a)) := by
  change c' • derValBaseChange K e₀ (c ⊗ₜ[k] D) a = _
  rw [derValBaseChange_tmul, smul_eq_mul]

end BaseChangeDer

/-- Point derivations move along an isomorphism of `K`-algebras `σ : A ≃ A'`:
`Der_{e' σ}(A, K) ≃ Der_{e'}(A', K)`, `D ↦ D σ⁻¹`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def pointDerCongr {A A' : Type u} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A']
    (σ : A ≃ₐ[K] A') (e' : A' →ₐ[K] K) :
    pointDer (e'.comp σ.toAlgHom) K ≃ₗ[K] pointDer e' K where
  toFun D := ⟨D.1 ∘ₗ σ.symm.toLinearMap, fun f g => by
    have h := D.2 (σ.symm f) (σ.symm g)
    simp only [AlgHom.comp_apply] at h
    simpa [map_mul] using h⟩
  invFun D := ⟨D.1 ∘ₗ σ.toLinearMap, fun f g => by
    have h := D.2 (σ f) (σ g)
    simpa [map_mul] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := Subtype.ext (LinearMap.ext fun f => by simp)
  right_inv D := Subtype.ext (LinearMap.ext fun f => by simp)

/-- The counit of a `k`-group is the base change of the counit of its `k`-form:
`ε_G(f) = (ε_{G₀})_K(coordEquiv f)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem counit_eq_baseChangePoint (f : (G ⋙ forget GrpCat).coreprX) :
    counit G f = baseChangePoint (K := K) (counit S.form) (coordEquiv S f) := by
  change ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K))).hom f = _
  rw [homEquiv_symm_eq_comp_coordEquiv S, formCorepresentableBy_homEquiv_symm, map_one]
  generalize coordEquiv S f = x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c a =>
    erw [baseChangeHomEquiv_symm_tmul]
    rw [baseChangePoint_tmul, Algebra.algebraMap_self, RingHom.id_apply]
    exact congrArg (c * ·) (unitAt_apply S.form
      ((CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K K)) a)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The point derivations of `O(G)` at its counit are those of `K ⊗_k O(G₀)` at the base change of
the counit of `G₀`, through `coordEquiv`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def pointDerCounitEquiv :
    pointDer (counit G) K ≃ₗ[K] pointDer (baseChangePoint (K := K) (counit S.form)) K :=
  (LinearEquiv.ofEq _ _ (congrArg (fun e => pointDer e K)
    (AlgHom.ext (counit_eq_baseChangePoint S)))).trans
    (pointDerCongr (coordEquiv S) (baseChangePoint (counit S.form)))

/-- The printed `g ≃ K ⊗k g(k)` (Clay, pdf p. 394), with `g(k) = Lie(G₀)` the Lie algebra of the
`k`-form: for a `k`-structure `S` on an algebraic group `G`, `K ⊗_k Lie(G₀) ≃ Lie(G)`, `K`-linearly.
It sends `c ⊗ v₀` to the vector whose tangent derivation is `c' ⊗ a ↦ c' c d_{v₀}(a)` on
`K ⊗_k O(G₀) ≅ O(G)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
def lieBaseChangeEquiv (hG : IsAlgebraicGroup G) : K ⊗[k] LieVec S.form ≃ₗ[K] LieVec G :=
  haveI : Algebra.FiniteType k (S.form ⋙ forget GrpCat).coreprX := isAlgebraicGroup_form S hG
  (LinearEquiv.baseChange k K _ _ (lieVecEquivPointDer S.form)).trans
    ((derBaseChangeEquiv K (counit S.form)).trans
      ((pointDerCounitEquiv S).symm.trans (lieVecEquivPointDer G).symm))

/-- The tangent derivation of `lieBaseChangeEquiv (c ⊗ v₀)` at `coordEquiv⁻¹(c' ⊗ a)` is
`c' c d_{v₀}(a)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem tangentLinear_lieBaseChangeEquiv_tmul (hG : IsAlgebraicGroup G) (c : K)
    (v₀ : LieVec S.form) (c' : K) (a : (S.form ⋙ forget GrpCat).coreprX) :
    tangentLinear G (lieBaseChangeEquiv S hG (c ⊗ₜ[k] v₀)) ((coordEquiv S).symm (c' ⊗ₜ[k] a)) =
      c' * (c * algebraMap k K (tangentLinear S.form v₀ a)) := by
  have : Algebra.FiniteType k (S.form ⋙ forget GrpCat).coreprX := isAlgebraicGroup_form S hG
  have h := congrArg Subtype.val ((lieVecEquivPointDer G).apply_symm_apply
    ((pointDerCounitEquiv S).symm
      (derBaseChangeEquiv K (counit S.form) (c ⊗ₜ[k] lieVecEquivPointDer S.form v₀))))
  change (lieVecEquivPointDer G (lieBaseChangeEquiv S hG (c ⊗ₜ[k] v₀))).1 _ = _
  have h2 : lieBaseChangeEquiv S hG (c ⊗ₜ[k] v₀) = (lieVecEquivPointDer G).symm
      ((pointDerCounitEquiv S).symm
        (derBaseChangeEquiv K (counit S.form) (c ⊗ₜ[k] lieVecEquivPointDer S.form v₀))) := rfl
  rw [h2, h]
  change (derBaseChangeEquiv K (counit S.form) (c ⊗ₜ[k] lieVecEquivPointDer S.form v₀)).1
    ((coordEquiv S) ((coordEquiv S).symm (c' ⊗ₜ[k] a))) = _
  rw [AlgEquiv.apply_symm_apply, derBaseChangeEquiv_tmul_tmul]
  rfl

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- The map `O(G₀) → k[ε]` of `x₀ ∈ Lie(G₀)` is `a ↦ ε₀(a) + d_{x₀}(a) ε`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem homEquiv_symm_lie_apply (x₀ : lieAlgebra S.form) (a : (S.form ⋙ forget GrpCat).coreprX) :
    ((S.form ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x₀.1).hom a =
      TrivSqZeroExt.inl (counit S.form a) + TrivSqZeroExt.inr (tangentDeriv S.form x₀ a) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_homEquiv_symm]
    simp
    rfl
  · rw [tangentDeriv_apply]
    simp

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- The comparison `S.hom` followed by its inverse is the identity on `G₀(R)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem inv_hom_app_apply (R : CommAlgCat.{u} K)
    (y : (CommAlgCat.restrictScalarsToBase k ⋙ S.form).obj R) :
    ((inv S.hom).app R).hom ((S.hom.app R).hom y) = y := by
  change (S.hom.app R ≫ (inv S.hom).app R).hom y = y
  rw [← NatTrans.comp_app, IsIso.hom_inv_id]
  rfl

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- The map `K ⊗_k O(G₀) → K[ε]` of the point `S.hom(G₀(k[ε] → K[ε]) x₀)`, `x₀ ∈ Lie(G₀)`, sends
`c ⊗ a` to `c ε₀(a) + c d_{x₀}(a) ε`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem formCorepresentableBy_symm_dual_apply (x₀ : lieAlgebra S.form) (c : K)
    (a : (S.form ⋙ forget GrpCat).coreprX) :
    ((formCorepresentableBy S).homEquiv.symm ((S.hom.app (.of K (DualNumber K))).hom
      ((S.form.map (dualNumberToBase k)).hom x₀.1))).hom (c ⊗ₜ[k] a) =
      TrivSqZeroExt.inl (c * algebraMap k K (counit S.form a)) +
        TrivSqZeroExt.inr (c * algebraMap k K (tangentDeriv S.form x₀ a)) := by
  rw [formCorepresentableBy_homEquiv_symm]
  erw [baseChangeHomEquiv_symm_tmul]
  erw [inv_hom_app_apply]
  erw [homEquiv_symm_map]
  erw [homEquiv_symm_lie_apply]
  change algebraMap K (DualNumber K) c *
    (algebraMap k (DualNumber K) (TrivSqZeroExt.fst (TrivSqZeroExt.inl (counit S.form a) +
      TrivSqZeroExt.inr (tangentDeriv S.form x₀ a) : DualNumber k)) +
     algebraMap k (DualNumber K) (TrivSqZeroExt.snd (TrivSqZeroExt.inl (counit S.form a) +
      TrivSqZeroExt.inr (tangentDeriv S.form x₀ a) : DualNumber k)) *
        (DualNumber.eps : DualNumber K)) = _
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [TrivSqZeroExt.algebraMap_eq_inl']
  · simp [TrivSqZeroExt.algebraMap_eq_inl']

/-- The comparison `g ≃ K ⊗k g(k)` is natural: `1 ⊗ x₀` goes to the image of `x₀ ∈ Lie(G₀)` under
`G₀(k[ε]) → G₀(K[ε]) ≅ G(K[ε])`, i.e. `g(k) → g` is the functorial map; the source gives no
explicit map `g(k) → g` and only calls the identification natural.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem lieBaseChangeEquiv_one_tmul (hG : IsAlgebraicGroup G) (x₀ : lieAlgebra S.form) :
    (ofVec (lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] toVec x₀))).1 =
      (S.hom.app (.of K (DualNumber K))).hom ((S.form.map (dualNumberToBase k)).hom x₀.1) := by
  have key : ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
      (ofVec (lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] toVec x₀))).1).hom.comp
      (coordEquiv S).symm.toAlgHom = ((formCorepresentableBy S).homEquiv.symm
        ((S.hom.app (.of K (DualNumber K))).hom
          ((S.form.map (dualNumberToBase k)).hom x₀.1))).hom := by
    refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun a => ?_)
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
      Algebra.TensorProduct.includeRight_apply]
    rw [formCorepresentableBy_symm_dual_apply]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_homEquiv_symm]
      change counit G ((coordEquiv S).symm ((1 : K) ⊗ₜ[k] a)) = _
      rw [counit_eq_baseChangePoint S, AlgEquiv.apply_symm_apply, baseChangePoint_tmul]
      simp
    · change tangentLinear G (lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] toVec x₀))
        ((coordEquiv S).symm ((1 : K) ⊗ₜ[k] a)) = _
      rw [tangentLinear_lieBaseChangeEquiv_tmul]
      simp
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
  apply (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective
  refine CommAlgCat.hom_ext (AlgHom.ext fun f => ?_)
  have h := congrArg (fun φ => φ (coordEquiv S f)) key
  simp only [AlgHom.comp_apply] at h
  erw [AlgEquiv.symm_apply_apply] at h
  rw [homEquiv_symm_eq_comp_coordEquiv S ((S.hom.app (.of K (DualNumber K))).hom
    ((S.form.map (dualNumberToBase k)).hom x₀.1)) f]
  exact h

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- `Ad g x = g x g⁻¹` in `G(K[ε])`, `g` read through `K → K[ε]`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjoint_val_eq_conj (g : G.obj (.of K K)) (x : lieAlgebra G) :
    (adjoint G g x).1 =
      (G.map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom g * x.1 *
        ((G.map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom g)⁻¹ :=
  rfl

/-- Two maps out of `k` in `k`-algebras agree.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem hom_ext_of_base {A : CommAlgCat.{u} k} (φ ψ : CommAlgCat.of k k ⟶ A) : φ = ψ :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => (φ.hom.commutes x).trans (ψ.hom.commutes x).symm)

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- The image in `G(K[ε])` of a `k`-rational point `S.hom(ι g₀)` is `S.hom` of the image of `g₀`
under `G₀(k) → G₀(k[ε]) → G₀(K[ε])`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem map_ofId_rationalPoint (g₀ : S.form.obj (.of k k)) :
    (G.map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom
      ((S.hom.app (.of K K)).hom ((S.form.map (CommAlgCat.ofHom (Algebra.ofId k
        (CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K K)))))).hom
          g₀)) =
      (S.hom.app (.of K (DualNumber K))).hom ((S.form.map (dualNumberToBase k)).hom
        ((S.form.map (CommAlgCat.ofHom (Algebra.ofId k (DualNumber k)))).hom g₀)) := by
  have hn := congrArg (fun φ => φ.hom ((S.form.map (CommAlgCat.ofHom (Algebra.ofId k
        (CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase k).obj
          (CommAlgCat.of K K)))))).hom g₀))
    (S.hom.naturality (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K))))
  simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hn
  rw [← hn]
  congr 1
  change (S.form.map _ ≫ S.form.map _).hom g₀ = (S.form.map _ ≫ S.form.map _).hom g₀
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun φ => (S.form.map φ).hom g₀) (hom_ext_of_base _ _)

/-- `Ad` of a `k`-rational point `g = S.hom(ι g₀)` keeps `g(k)`: on `1 ⊗ x₀` it is
`1 ⊗ Ad₀(g₀) x₀`, with `Ad₀` the adjoint of the `k`-form.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjoint_lieBaseChangeEquiv_one_tmul (hG : IsAlgebraicGroup G)
    (g₀ : S.form.obj (.of k k)) (x₀ : lieAlgebra S.form) :
    adjoint G ((S.form.map (CommAlgCat.ofHom (Algebra.ofId k
        (CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K K)))))
          ≫ S.hom.app (.of K K)).hom g₀)
      (ofVec (lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] toVec x₀))) =
      ofVec (lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] toVec (adjoint S.form g₀ x₀))) := by
  refine Subtype.ext ?_
  rw [adjoint_val_eq_conj, lieBaseChangeEquiv_one_tmul, lieBaseChangeEquiv_one_tmul,
    adjoint_val_eq_conj]
  simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply]
  rw [map_ofId_rationalPoint, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]

/-- The posed statement `RationalFormStatement` holds: for a `k`-structure `S` on an algebraic
group `G`, `g(k) = Lie(G₀)` with `K ⊗_k g(k) ≃ g` (`lieBaseChangeEquiv`), the map `g(k) → g`
being `G₀(k[ε]) → G₀(K[ε]) ≅ G(K[ε])`, and `Ad` of every `k`-rational point keeps `g(k)`.

See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem rationalFormStatement : RationalFormStatement.{u} (K := K) k := by
  intro G _ S hG
  refine ⟨LieVec S.form, inferInstance, inferInstance, AddEquiv.refl _, LieVec G, inferInstance,
    inferInstance, AddEquiv.refl _, lieBaseChangeEquiv S hG, fun c x => toVec_smul S.form c x,
    fun c x => toVec_smul G c x, fun x₀ => lieBaseChangeEquiv_one_tmul S hG x₀, ?_⟩
  rintro g ⟨g₀, rfl⟩ v₀
  refine ⟨toVec (adjoint S.form g₀ (ofVec v₀)), ?_⟩
  exact congrArg toVec (adjoint_lieBaseChangeEquiv_one_tmul S hG g₀ (ofVec v₀))

end AlgebraicGroup
