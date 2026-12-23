/-
The vectors of the colouring theory on three-manifolds with boundary.
-/
import Canon.Bordism.GlueAlong
import Canon.Lemmas.Bordism.ColouringForm
import Canon.Lemmas.Bordism.ColouringSurfaceTheory

/-!
# The vectors of the colouring theory in three dimensions

The laws of the vectors which count the colourings of 3-manifolds with a given restriction to the
boundary, and of the vectors of the colour `0` alone.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold Colouring ColouringSurface

namespace ColouringTQFT3

open scoped ComplexConjugate

variable {n : ℕ} {M : ClosedOrientedManifold 2}

/-- The complex conjugation of the coordinates, an antiunitary map. -/
def conjIso (n : ℕ) (M : ClosedOrientedManifold 2) :
    EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)) ≃ₗᵢ⋆[ℂ]
      EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n)) where
  toFun := conjVector n M
  invFun y := WithLp.toLp 2 fun c : LocallyConstant M.carrier (Fin n) => conj (y c)
  map_add' x y := by ext c; exact map_add (starRingEnd ℂ) (x c) (y c)
  map_smul' r x := by ext c; exact map_mul (starRingEnd ℂ) r (x c)
  left_inv x := by ext c; exact Complex.conj_conj (x c)
  right_inv y := by ext c; exact Complex.conj_conj (y c)
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Fintype.sum_congr _ _ fun c => by
      exact congrArg (· ^ 2) (RCLike.norm_conj (x c)))

/-- The conjugate of a tensor is the tensor of the conjugates. -/
theorem conjVector_tensorEquiv (M N : ClosedOrientedManifold 2)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant N.carrier (Fin n))) :
    conjVector n (M.sum N) (tensorEquiv n M N (x ⊗ₜ[ℂ] y)) =
      reindex n (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (Diffeomorph.refl (𝓡 2) (M.carrier ⊕ N.carrier) ∞)
        (tensorEquiv n M.reverse N.reverse (conjVector n M x ⊗ₜ[ℂ] conjVector n N y)) := by
  ext C
  exact map_mul (starRingEnd ℂ) _ _

/-- The vector of the empty 3-manifold has the number `1`. -/
theorem unitIso_vector_id : unitIso n (vector n (Hom.id (empty 2))) = 1 := by
  change ((colouringTQFT ℂ (Fin n) 2).map (𝟙 (𝟙_ (ClosedOrientedManifold 2)))).hom
    (unitMap ℂ (Fin n) 2 1) (emptyColouring 2 (Fin n)) = 1
  exact congrArg (fun φ : (colouringTQFT ℂ (Fin n) 2).obj (empty 2) ⟶
    (colouringTQFT ℂ (Fin n) 2).obj (empty 2) =>
      φ.hom (unitMap ℂ (Fin n) 2 1) (emptyColouring 2 (Fin n))) (CategoryTheory.Functor.map_id _ _)

/-- The vector of a disjoint union is the tensor product of the vectors. -/
theorem vector_sum {N : ClosedOrientedManifold 2} (s : Hom (empty 2) M) (t : Hom (empty 2) N) :
    vector n (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((s : 𝟙_ (ClosedOrientedManifold 2) ⟶ M) ⊗ₘ (t : 𝟙_ (ClosedOrientedManifold 2) ⟶ N))) =
      tensorEquiv n M N (vector n s ⊗ₜ[ℂ] vector n t) := by
  refine WithLp.ofLp_injective 2 ?_
  change ((colouringTQFT ℂ (Fin n) 2).map _).hom
    ((ε (colouringTQFT ℂ (Fin n) 2).toFunctor).hom (1 : ℂ)) = _
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    TQFT.map_leftUnitor_inv_ε_apply, TQFT.map_tensorHom_μ_apply]
  rfl

/-- The number of a manifold cut along a surface is the inner product of the two vectors. -/
theorem unitIso_vector_comp_reverse (s₁ s₂ : Hom (empty 2) M) :
    unitIso n (vector n (s₁.comp s₂.reverse)) = inner ℂ (vector n s₂) (vector n s₁) := by
  set F := colouringTQFT ℂ (Fin n) 2
  set u : F.obj (empty 2) := unitMap ℂ (Fin n) 2 1
  have h : inner ℂ (vector n s₂) (vector n s₁) =
      LinearMap.starForm ℂ (LocallyConstant M.carrier (Fin n))
        (WithLp.ofLp (vector n s₂)) (WithLp.ofLp (vector n s₁)) := by
    rw [LinearMap.starForm_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ => by
      rw [RCLike.inner_apply, mul_comm]
      rfl
  rw [h]
  refine Eq.trans ?_ (form_map_reverse (k := ℂ) (κ := Fin n)
    (s₂ : empty 2 ⟶ M) u ((F.map (s₁ : empty 2 ⟶ M)).hom u)).symm
  change ((F.map (CategoryStruct.comp (s₁ : empty 2 ⟶ M) (Hom.reverse s₂ : M ⟶ empty 2))).hom u)
    (emptyColouring 2 (Fin n)) = _
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine ((LinearMap.starForm_apply (X := LocallyConstant (empty 2).carrier (Fin n)) u _).trans
    ?_).symm
  rw [Finset.sum_eq_single (emptyColouring 2 (Fin n))
    (fun c _ hc => absurd (eq_emptyColouring c) hc) (fun h => absurd (Finset.mem_univ _) h)]
  exact (congrArg (· * _) (star_one ℂ)).trans (one_mul _)

/-- The inner product with a basis vector is the conjugate of a coordinate. -/
theorem inner_basisVector (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (c : LocallyConstant M.carrier (Fin n)) : inner ℂ x (basisVector n M c) = conj (x c) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single c]
  · rw [RCLike.inner_apply, basisVector_apply_self, one_mul]
  · intro b _ hb
    rw [RCLike.inner_apply, basisVector_apply_of_ne M hb, zero_mul]
  · exact fun h => absurd (Finset.mem_univ c) h

/-- The cylinder is the identity. -/
theorem inner_vector_bendIn (x y : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))) :
    inner ℂ (tensorEquiv n M M.reverse (x ⊗ₜ[ℂ] conjVector n M y))
      (vector n (Hom.mk (cylinder M).bendIn)) = inner ℂ x y := by
  rw [vector_bendIn_cylinder, map_sum, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inner_tensorEquiv, inner_basisVector, RCLike.inner_apply, mul_comm (y c)]
  exact congrArg (conj (x c) * ·) ((inner_basisVector (M := M.reverse) _ c).trans
    (Complex.conj_conj (y c)))

/-- The colouring with the colour `0` alone. -/
def zeroColouring (M : ClosedOrientedManifold 2) : LocallyConstant M.carrier (Fin 2) :=
  LocallyConstant.const M.carrier 0

/-- The tensor of the basis vectors of two colourings is the basis vector of their union. -/
theorem tensorEquiv_basisVector (M N : ClosedOrientedManifold 2)
    (c : LocallyConstant M.carrier (Fin n)) (d : LocallyConstant N.carrier (Fin n)) :
    tensorEquiv n M N (basisVector n M c ⊗ₜ[ℂ] basisVector n N d) =
      basisVector n (M.sum N) ((sumEquiv (Fin n) M N).symm (c, d)) := by
  classical
  ext C
  rw [tensorEquiv_tmul]
  change (if _ then (1 : ℂ) else 0) * (if _ then 1 else 0) = if _ then 1 else 0
  simp only [← ite_and, ite_mul, one_mul, zero_mul]
  exact if_congr (by rw [Equiv.eq_symm_apply, Prod.ext_iff]) rfl rfl

/-- The vector of the colour `0` alone. -/
def zeroVector (M : ClosedOrientedManifold 2) :
    EuclideanSpace ℂ (LocallyConstant M.carrier (Fin 2)) :=
  basisVector 2 M (zeroColouring M)

/-- Diffeomorphisms preserve the vector of the colour `0`. -/
theorem reindex_zeroVector {N : ClosedOrientedManifold 2}
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) :
    reindex 2 f (zeroVector M) = zeroVector N := by
  classical
  refine WithLp.ofLp_injective 2 (funext fun c => ?_)
  change (if c.comap ⟨f, f.continuous⟩ = zeroColouring M then (1 : ℂ) else 0) =
    if c = zeroColouring N then 1 else 0
  refine if_congr ⟨fun h => LocallyConstant.ext fun y => ?_, fun h => h ▸ rfl⟩ rfl rfl
  exact (congrArg c (f.apply_symm_apply y)).symm.trans (LocallyConstant.congr_fun h (f.symm y))

/-- The number of the colour `0` on the empty surface is `1`. -/
theorem unitIso_zeroVector : unitIso 2 (zeroVector (empty 2)) = 1 := by
  change basisVector 2 (empty 2) (zeroColouring _) (emptyColouring 2 (Fin 2)) = 1
  rw [eq_emptyColouring (zeroColouring (empty 2))]
  exact basisVector_apply_self _ _

/-- The vector of the colour `0` of a disjoint union is the tensor product. -/
theorem tensorEquiv_zeroVector (M N : ClosedOrientedManifold 2) :
    tensorEquiv 2 M N (zeroVector M ⊗ₜ[ℂ] zeroVector N) = zeroVector (M.sum N) :=
  (tensorEquiv_basisVector M N _ _).trans (congrArg _ (sumEquiv_symm_const M N 0))

/-- The vector of the colour `0` is real. -/
theorem conjVector_zeroVector (M : ClosedOrientedManifold 2) :
    conjVector 2 M (zeroVector M) = zeroVector M.reverse := by
  classical
  refine WithLp.ofLp_injective 2 (funext fun c => ?_)
  change conj (if c = zeroColouring M then (1 : ℂ) else 0) =
    if c = zeroColouring M then (1 : ℂ) else 0
  rw [apply_ite conj, map_one, map_zero]

/-- The vector of the colour `0` is a unit vector. -/
theorem inner_zeroVector (M : ClosedOrientedManifold 2) :
    inner ℂ (zeroVector M) (zeroVector M) = 1 := by
  rw [zeroVector, inner_basisVector, basisVector_apply_self, map_one]

/-- Contraction of vectors of the colour `0` gives the vector of the colour `0`. -/
theorem tensorContract_zeroVector (M₁ M₂ M₃ : ClosedOrientedManifold 2) :
    tensorEquiv 2 M₁ M₂ (tensorContract (form 2 M₃)
      ((tensorEquiv 2 M₁ M₃).symm (zeroVector (M₁.sum M₃)) ⊗ₜ[ℂ]
        (tensorEquiv 2 M₂ M₃.reverse).symm (zeroVector (M₂.sum M₃.reverse)))) =
      zeroVector (M₁.sum M₂) := by
  rw [← tensorEquiv_zeroVector M₁ M₃, ← tensorEquiv_zeroVector M₂ M₃.reverse,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, tensorContract_tmul_tmul,
    ← conjVector_zeroVector, form_conjVector, inner_zeroVector, one_smul, tensorEquiv_zeroVector]

end ColouringTQFT3

end BordismB

end
