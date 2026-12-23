import Canon.Lemmas.ComplementaryLemmas.GradedModules.Ordinary

/-!
# Products in the homology of graded modules

The values of the exterior products and of the Kronecker pairing in the homology theory of graded
modules over `R` with coefficients in an `R`-algebra `A`, with their signs.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedModules.GradedMod

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {X Y Z W : GradedMod R}

/-- The exchange of the two middle factors on the tensors of homogeneous elements. -/
theorem tensorμ_tmul {i j : ℤ} (a : X.carrier) {b : Y.carrier} (hb : b ∈ Y.piece i) {c : Z.carrier}
    (hc : c ∈ Z.piece j) (d : W.carrier) :
    (tensorμ X Y Z W).toHom ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) =
      sign R (i * j) • (a ⊗ₜ[R] c) ⊗ₜ[R] (b ⊗ₜ[R] d) := by
  change (TensorProduct.assoc R X.carrier Z.carrier (Y.carrier ⊗[R] W.carrier)).symm
    (a ⊗ₜ (TensorProduct.assoc R Z.carrier Y.carrier W.carrier (signFlip Y Z (b ⊗ₜ c) ⊗ₜ d))) = _
  rw [signFlip_tmul hb hc, ← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul, map_smul]
  rfl

/-- The coefficients have degree zero. -/
theorem mem_coefficients (a : A) : a ∈ (coefficients R A).piece 0 :=
  mem_single_self (M := ModuleCat.of R A) a

variable (R A X) in
/-- The homology of the graded module `X` in degree `k` is the part of degree `k` of `A ⊗ X`. -/
def homologyEquiv (k : ℤ) : (theory R A).homology X k ≃+ tensorPiece (coefficients R A) X k :=
  sphereHomEquiv k (coefficients R A ⊗ X)

/-- The homology class of `a ⊗ v`, for `a` in `A` and an element `v` of degree `k`. -/
def homologyTmul (a : A) {k : ℤ} {v : X.carrier} (hv : v ∈ X.piece k) :
    (theory R A).homology X k :=
  (homologyEquiv R A X k).symm ⟨a ⊗ₜ[R] v, tmul_mem (zero_add k) (mem_coefficients a) hv⟩

/-- The value of a cohomology class of the graded module `X` on the elements of `X`. -/
def cohomologyEval {k : ℤ} (f : (theory R A).cohomology X k) : X.carrier →ₗ[R] A :=
  f.toHom.hom ∘ₗ TensorProduct.mk R R X.carrier 1

/-- The exterior product in homology: `(a ⊗ v) × (b ⊗ w) = ab ⊗ (v ⊗ w)`. -/
theorem homologyCross_tmul (a b : A) {k l : ℤ} {v : X.carrier} (hv : v ∈ X.piece k) {w : Y.carrier}
    (hw : w ∈ Y.piece l) :
    (theory R A).homologyCross (homologyTmul a hv) (homologyTmul b hw) =
      homologyTmul (a * b) (tmul_mem (n := k + l) rfl hv hw) := by
  refine (homologyEquiv R A (X ⊗ Y) (k + l)).injective (Subtype.ext ?_)
  change (LinearMap.mul' R A).rTensor (X.carrier ⊗[R] Y.carrier) ((tensorμ (coefficients R A) X
    (coefficients R A) Y).toHom (((1 : R) • a ⊗ₜ[R] v) ⊗ₜ[R] ((1 : R) • b ⊗ₜ[R] w))) =
      (1 : R) • (a * b) ⊗ₜ[R] (v ⊗ₜ[R] w)
  rw [one_smul, one_smul, one_smul]
  refine (congrArg _ (tensorμ_tmul (X := coefficients R A) (Z := coefficients R A) a hv
    (mem_coefficients b) w)).trans ?_
  rw [mul_zero, sign_zero, one_smul]
  rfl

/-- The exterior product in cohomology: `(f × g)(v ⊗ w) = (-1)ᵏˡ f(v) g(w)`, for classes `f` and `g`
of degrees `k` and `l` and an element `v` of degree `k`. -/
theorem cohomologyCross_tmul {k l : ℤ} (f : (theory R A).cohomology X k)
    (g : (theory R A).cohomology Y l) {v : X.carrier} (hv : v ∈ X.piece k) (w : Y.carrier) :
    cohomologyEval ((theory R A).cohomologyCross f g) (v ⊗ₜ[R] w) =
      (k * l).negOnePow • (cohomologyEval f v * cohomologyEval g w) := by
  have h₁ : (eqToHom (congrArg (sphere R) (by omega : -(k + l) = -k + -l))).toHom (1 : R) =
      (1 : R) := by
    rw [eqToHom_sphere_toHom (by omega : -(k + l) = -k + -l)]
    rfl
  let L : (sphere R (-k) ⊗ X).carrier ⊗[R] (sphere R (-l) ⊗ Y).carrier →ₗ[R] A :=
    LinearMap.mul' R A ∘ₗ TensorProduct.map f.toHom.hom g.toHom.hom
  change L ((tensorμ (sphere R (-k)) (sphere R (-l)) X Y).toHom ((TensorProduct.lid R R).symm
    ((eqToHom (congrArg (sphere R) (by omega : -(k + l) = -k + -l))).toHom (1 : R)) ⊗ₜ[R]
      (v ⊗ₜ[R] w))) = _
  rw [h₁]
  refine (congrArg L (tensorμ_tmul (X := sphere R (-k)) (Y := sphere R (-l)) (1 : R)
    (mem_single_self (M := 𝟙_ (ModuleCat R)) (1 : R)) hv w)).trans ((map_smul L _ _).trans ?_)
  change sign R (-l * k) • (cohomologyEval f v * cohomologyEval g w) = _
  rw [sign_smul, neg_mul, Int.negOnePow_neg, mul_comm l k]

/-- The Kronecker pairing of a cohomology class with the homology class of `a ⊗ v` is the product of
`a` with the value of the cohomology class on `v`. -/
theorem kroneckerPairing_tmul {k : ℤ} (f : (theory R A).cohomology X k) (a : A) {v : X.carrier}
    (hv : v ∈ X.piece k) :
    (theory R A).kroneckerPairing X k (f ⊗ₜ homologyTmul a hv) = a * cohomologyEval f v := by
  have h₁ : (eqToHom (congrArg (sphere R) (neg_add_cancel k).symm)).toHom (1 : R) = (1 : R) := by
    rw [eqToHom_sphere_toHom (neg_add_cancel k).symm]
    rfl
  let φ : R ⊗[R] X.carrier →ₗ[R] A := f.toHom.hom
  let σ : R ⊗[R] A →ₗ[R] A ⊗[R] R := signFlip (sphere R (-k)) (coefficients R A)
  have hσ : σ (1 ⊗ₜ a) = a ⊗ₜ 1 := by
    refine (signFlip_tmul (X := sphere R (-k)) (mem_single_self (M := 𝟙_ (ModuleCat R)) (1 : R))
      (mem_coefficients a)).trans ?_
    rw [mul_zero, sign_zero, one_smul]
    rfl
  let ξ : R →ₗ[R] A ⊗[R] X.carrier := (homologyTmul a hv).toHom.hom
  have hξ : ξ 1 = a ⊗ₜ v := one_smul R _
  change LinearMap.mul' R A (φ.lTensor A (TensorProduct.assoc R A R X.carrier (σ.rTensor X.carrier
    ((TensorProduct.assoc R R A X.carrier).symm (ξ.lTensor R ((TensorProduct.lid R R).symm
      ((eqToHom (congrArg (sphere R) (neg_add_cancel k).symm)).toHom (1 : R)))))))) = _
  rw [h₁, TensorProduct.lid_symm_apply, LinearMap.lTensor_tmul, hξ, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, hσ]
  rfl

end ComplementaryLemmas.GradedModules.GradedMod

end
