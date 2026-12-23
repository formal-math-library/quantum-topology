import Canon.HigherCat.Duals.Witnesses.VectDualsCell
import Canon.HigherCat.Duals.Witnesses.VectDualsFinite

/-!
# The fully dualizable vector spaces are the finite-dimensional ones

The symmetric monoidal category of finite-dimensional vector spaces over a field `K`
(`HigherCat.fdVectGamma K`) has duals, and an object of the symmetric monoidal category of all
vector spaces (`HigherCat.vectGamma K`) is fully dualizable exactly when it is
finite-dimensional. A finite-dimensional space is isomorphic to a space of coordinate vectors,
which is in duality with itself by the dot product; four copies of it form a 4-simplex of the
bar construction that presents an adjunction of the space with itself.

## Main statements

* `HigherCat.hasDuals_fdVectGamma`: the finite-dimensional vector spaces have duals.
* `HigherCat.isFullyDualizable_vectGamma_iff`: an object of the symmetric monoidal category of
  vector spaces is fully dualizable exactly when it is finite-dimensional.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- Two vector spaces with coordinates in the same space of coordinate vectors are in
duality: the dot product of the coordinates is a bilinear pairing `B`, and the vectors `p i`
and `q i` with coordinates the `i`-th basis vector satisfy the two triangle identities. -/
theorem exists_dual_pairing {K : Type u} [Field K] {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] {n : ℕ} (E₁ : V₁ ≃ₗ[K] (Fin n → K))
    (E₂ : V₂ ≃ₗ[K] (Fin n → K)) :
    ∃ (B : V₁ →ₗ[K] V₂ →ₗ[K] K) (p : Fin n → V₂) (q : Fin n → V₁),
      (∀ a : V₂, ∑ i, B (q i) a • p i = a) ∧ ∀ x : V₁, ∑ i, B x (p i) • q i = x := by
  refine ⟨LinearMap.mk₂ K (fun x y => ∑ i, E₁ x i * E₂ y i)
      (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
      (fun c x y => by simp [Finset.mul_sum, mul_assoc])
      (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
      (fun c x y => by simp [Finset.mul_sum, mul_left_comm]),
    fun i => E₂.symm (Pi.single i 1), fun i => E₁.symm (Pi.single i 1), fun a => ?_, fun x => ?_⟩
  · apply E₂.injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply, LinearMap.mk₂_apply, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (pi_eq_sum_univ' (E₂ a)).symm
  · apply E₁.injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply, LinearMap.mk₂_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (pi_eq_sum_univ' (E₁ x)).symm


namespace TensorFamily

variable {K : Type u} [Field K]

/-- For every `n` there is a 4-tuple of finite-dimensional vector spaces all four of whose
factors are identified with the space of coordinate vectors of length `n`. -/
theorem exists_fd_coordinates (n : ℕ) :
    ∃ (Ω : (finiteDimensional K 4).FullSubcategory) (_ : Ω.obj.V {1} ≃ₗ[K] (Fin n → K))
      (_ : Ω.obj.V {2} ≃ₗ[K] (Fin n → K)) (_ : Ω.obj.V {3} ≃ₗ[K] (Fin n → K)),
      Nonempty (Ω.obj.V {4} ≃ₗ[K] (Fin n → K)) := by
  have hfd : finiteDimensional K 4 (free K fun _ : Fin 4 => ModuleCat.of K (Fin n → K)) :=
    finite_V _ fun β => Module.Finite.equiv
      (freeEquiv K (fun _ : Fin 4 => ModuleCat.of K (Fin n → K)) β).symm
  exact ⟨⟨_, hfd⟩, freeEquiv K (fun _ : Fin 4 => ModuleCat.of K (Fin n → K)) 0,
    freeEquiv K (fun _ : Fin 4 => ModuleCat.of K (Fin n → K)) 1,
    freeEquiv K (fun _ : Fin 4 => ModuleCat.of K (Fin n → K)) 2,
    ⟨freeEquiv K (fun _ : Fin 4 => ModuleCat.of K (Fin n → K)) 3⟩⟩

/-- A tuple `X` consisting of one finite-dimensional vector space is isomorphic, in the
homotopy category of 1-morphisms of the bar construction, to the edge from `a` to `b` of a
4-simplex `Ω`, once its space is linearly equivalent to the tensor product of the factors of
`Ω` with labels between `a` and `b`. -/
theorem exists_isIso_edge (X : (finiteDimensional K 1).FullSubcategory)
    (Ω : (finiteDimensional K 4).FullSubcategory) (a b : Fin 5) {S : Set (Fin 5)}
    (s : (edgeCut a b).hom.toFun ⁻¹' {1} = S) (e : X.obj.V {1} ≃ₗ[K] Ω.obj.V S) :
    ∃ u : HoArrow ((gammaBar (fdTensorFamilyGamma K)) _⦋1⦌), u.IsIso ∧
      u.src = isoNervePoint X ∧
      u.tgt = edgeOf (gammaBar (fdTensorFamilyGamma K)) (isoNervePoint Ω) a b := by
  subst s
  obtain ⟨i, -⟩ := exists_iso_app_atoms (X := X.obj) (Y := Ω.obj.along (edgeCut a b))
    (fun _ => {1}) singleton_one_eq fun _ => e
  refine ⟨isoNerveArrow (ObjectProperty.isoMk _ i : X ≅ fdAlong Ω (edgeCut a b)).hom,
    (isIso_isoNerveArrow_iff _).2 (Iso.isIso_hom _), isoNerveArrow_src _, ?_⟩
  exact (isoNerveArrow_tgt _).trans (edgeOf_gammaBar_fd Ω a b).symm

/-- Every 1-morphism of the bar construction of the finite-dimensional vector spaces, a
finite-dimensional vector space, is adjoint to itself: it is isomorphic to a space of
coordinate vectors, which is its own dual by the dot product. -/
theorem isAdjointPair_gammaBar_fd_self
    (f : (((gammaBar (fdTensorFamilyGamma K)) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair (gammaBar (fdTensorFamilyGamma K)) f f := by
  obtain ⟨X, rfl⟩ : ∃ X : (finiteDimensional K 1).FullSubcategory, isoNervePoint X = f :=
    ⟨_, isoNervePoint_isoNerveObj (C := (finiteDimensional K 1).FullSubcategory) f⟩
  have hX : Module.Finite K (X.obj.V {1}) := X.property {1}
  obtain ⟨n, ⟨e₀⟩⟩ : ∃ n : ℕ, Nonempty (X.obj.V {1} ≃ₗ[K] (Fin n → K)) :=
    ⟨_, ⟨(Module.finBasis K (X.obj.V {1})).equivFun⟩⟩
  obtain ⟨Ω, E₁, E₂, E₃, ⟨E₄⟩⟩ := exists_fd_coordinates (K := K) n
  obtain ⟨B, p, q, Z1, Z2⟩ := exists_dual_pairing E₁ E₂
  refine ⟨isoNervePoint Ω, isAdjunctionCell_of_pairing Ω (E₁.trans E₃.symm) (E₂.trans E₄.symm)
    B p q (fun a => ?_) (fun x => ?_),
    exists_isIso_edge X Ω 1 2 (preimage_eq_of_forall _ (by decide)) (e₀.trans E₂.symm),
    exists_isIso_edge X Ω 2 3 (preimage_eq_of_forall _ (by decide)) (e₀.trans E₃.symm)⟩
  · simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (Z1 a)
  · simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (Z2 x)

end TensorFamily

variable (K : Type u) [Field K]

/-- The symmetric monoidal category of finite-dimensional vector spaces over a field has
duals. -/
theorem hasDuals_fdVectGamma : HasDuals (fdVectGamma K) :=
  (hasDuals_gammaNerve_iff (fdTensorFamilyGamma K)).2 fun f =>
    ⟨⟨f, TensorFamily.isAdjointPair_gammaBar_fd_self f⟩,
      ⟨f, TensorFamily.isAdjointPair_gammaBar_fd_self f⟩⟩


/-- An object of the symmetric monoidal category of vector spaces whose underlying vector
space is finite-dimensional is fully dualizable: it is the image of an object under the
inclusion of the finite-dimensional vector spaces, which have duals. -/
theorem isFullyDualizable_vectGamma_of_finite (x : ((vectGamma K).obj (1 : ℕ)).Obj)
    (h : Module.Finite K (vectGamma.space K x)) : IsFullyDualizable (vectGamma K) x := by
  have hfd : TensorFamily.finiteDimensional K 1 (vectGamma.tuple K x) :=
    TensorFamily.finite_V _ fun β => by
      rw [← TensorFamily.singleton_one_eq β]
      exact h
  refine ⟨fdVectGamma K, fdVectIncl K,
    isoNervePoint (⟨vectGamma.tuple K x, hfd⟩ :
      (TensorFamily.finiteDimensional K 1).FullSubcategory),
    isSymmetricMonoidal_fdVectGamma K, hasDuals_fdVectGamma K, ?_⟩
  have e : (((fdVectIncl K).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)
      (isoNervePoint (⟨vectGamma.tuple K x, hfd⟩ :
        (TensorFamily.finiteDimensional K 1).FullSubcategory)) = x :=
    (isoNerveMap_app_isoNervePoint _ _).trans (vectGamma.isoNervePoint_tuple K x)
  rw [e]
  exact (isEquivalentObj_vectGamma_iff K x x).2 ⟨LinearEquiv.refl K _⟩

/-- An object of the symmetric monoidal category of vector spaces over a field is fully
dualizable exactly when its underlying vector space is finite-dimensional. -/
theorem isFullyDualizable_vectGamma_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsFullyDualizable (vectGamma K) x ↔ Module.Finite K (vectGamma.space K x) :=
  ⟨module_finite_of_isFullyDualizable_vectGamma K x, isFullyDualizable_vectGamma_of_finite K x⟩

end HigherCat
