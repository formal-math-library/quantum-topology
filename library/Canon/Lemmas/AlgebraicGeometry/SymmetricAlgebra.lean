import Canon.Lemmas.AlgebraicGeometry.SmoothAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.PicardGroup

/-!
# Total spaces of line bundles

The spectrum of the symmetric algebra of an invertible module `M` is the total space of a line
bundle.  It is smooth of relative dimension one, and its differentials are the pullback of `M`.

## Main definitions and results

* `SymmetricAlgebra.differentialsEquiv`: the differentials of a symmetric algebra.
* `SymmetricAlgebra.nonempty_linearEquiv_tensor_iff`: modules are isomorphic if their pullbacks to a
  symmetric algebra are.
* `SymmetricAlgebra.baseChangeEquiv`: symmetric algebras commute with base change.
* `AlgebraicGeometry.smoothOfRelativeDimension_spec_symmetricAlgebra`: smoothness.
-/

open scoped TensorProduct

universe u

noncomputable section

namespace SymmetricAlgebra

variable (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]

/-- The homomorphism `a ↦ (a, D a)` behind the universal derivation `D`. -/
private def graphMap : SymmetricAlgebra k M →ₐ[k]
    TrivSqZeroExt (SymmetricAlgebra k M) (SymmetricAlgebra k M ⊗[k] M) :=
  lift ((TrivSqZeroExt.inlAlgHom k _ _).toLinearMap ∘ₗ ι k M +
    (TrivSqZeroExt.inrHom _ _).restrictScalars k ∘ₗ TensorProduct.mk k (SymmetricAlgebra k M) M 1)

private theorem fst_graphMap (a : SymmetricAlgebra k M) : (graphMap k M a).fst = a := by
  have : (TrivSqZeroExt.fstHom k _ _).comp (graphMap k M) = AlgHom.id k _ :=
    algHom_ext (LinearMap.ext fun m => by simp [graphMap])
  exact DFunLike.congr_fun this a

/-- The derivation of the symmetric algebra that is the inclusion on `M`. -/
def derivation : Derivation k (SymmetricAlgebra k M) (SymmetricAlgebra k M ⊗[k] M) where
  toFun a := (graphMap k M a).snd
  map_add' a b := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' c a := by rw [map_smul, TrivSqZeroExt.snd_smul]; rfl
  map_one_eq_zero' := by
    change (graphMap k M 1).snd = 0
    rw [map_one, TrivSqZeroExt.snd_one]
  leibniz' a b := by
    change (graphMap k M (a * b)).snd = a • (graphMap k M b).snd + b • (graphMap k M a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, fst_graphMap, fst_graphMap, op_smul_eq_smul]

theorem derivation_ι (m : M) : derivation k M (ι k M m) = 1 ⊗ₜ m := by
  change (graphMap k M (ι k M m)).snd = _
  simp [graphMap]

variable {k M} in
/-- Derivations of the symmetric algebra into a module that agree on `M` are equal. -/
theorem derivation_module_ext {N : Type*} [AddCommGroup N] [Module k N]
    [Module (SymmetricAlgebra k M) N] [IsScalarTower k (SymmetricAlgebra k M) N]
    {D D' : Derivation k (SymmetricAlgebra k M) N}
    (h : ∀ m, D (ι k M m) = D' (ι k M m)) : D = D' := by
  ext a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => rw [D.map_algebraMap, D'.map_algebraMap]
  | ι m => exact h m
  | mul a b ha hb => rw [D.leibniz, D'.leibniz, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- **The differentials of the symmetric algebra** of `M` are the base change of `M`. -/
def differentialsEquiv :
    Ω[SymmetricAlgebra k M⁄k] ≃ₗ[SymmetricAlgebra k M] SymmetricAlgebra k M ⊗[k] M :=
  LinearEquiv.ofLinearMap (derivation k M).liftKaehlerDifferential
    (LinearMap.liftBaseChange (SymmetricAlgebra k M)
      ((KaehlerDifferential.D k (SymmetricAlgebra k M)).toLinearMap ∘ₗ ι k M))
    (by ext m; simp [derivation_ι])
    (Derivation.liftKaehlerDifferential_unique _ _
      (derivation_module_ext fun m => by simp [derivation_ι]))

/-- Symmetric algebras commute with base change. -/
def baseChangeEquiv (K : Type u) [CommRing K] [Algebra k K] :
    SymmetricAlgebra K (K ⊗[k] M) ≃ₐ[K] K ⊗[k] SymmetricAlgebra k M :=
  AlgEquiv.ofAlgHom (lift (LinearMap.baseChange K (ι k M)))
    (Algebra.TensorProduct.lift (Algebra.ofId K _)
      (lift ((ι K (K ⊗[k] M)).restrictScalars k ∘ₗ TensorProduct.mk k K M 1)) fun _ _ => .all _ _)
    (by ext m; simp) (by ext m; simp)

variable {k M} {A : Type u} [CommRing A] [Algebra k A] (e : SymmetricAlgebra k M ≃ₐ[k] A)

/-- The differentials of an algebra that is isomorphic to the symmetric algebra of `M`. -/
def differentialsEquivOfAlgEquiv : Ω[A⁄k] ≃ₗ[A] A ⊗[k] M :=
  letI := e.toAlgHom.toRingHom.toAlgebra
  haveI : IsScalarTower k (SymmetricAlgebra k M) A :=
    .of_algebraMap_eq fun x => (e.commutes x).symm
  haveI : Algebra.FormallyEtale (SymmetricAlgebra k M) A :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId (SymmetricAlgebra k M) A) e.bijective)
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (SymmetricAlgebra k M) A).symm.trans
    ((LinearEquiv.baseChange (SymmetricAlgebra k M) A _ _ (differentialsEquiv k M)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange k (SymmetricAlgebra k M) A A M))

include e in
/-- Modules are isomorphic if their pullbacks to a symmetric algebra are: the zero section gives
them back. -/
theorem nonempty_linearEquiv_tensor_iff {N P : Type u} [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] :
    Nonempty ((A ⊗[k] N) ≃ₗ[A] A ⊗[k] P) ↔ Nonempty (N ≃ₗ[k] P) := by
  refine ⟨fun ⟨θ⟩ => ?_, fun ⟨θ⟩ => ⟨θ.baseChange k A _ _⟩⟩
  let ε : A →ₐ[k] k := algebraMapInv.comp e.symm.toAlgHom
  let := ε.toRingHom.toAlgebra
  have : IsScalarTower k A k := .of_algebraMap_eq fun x => (ε.commutes x).symm
  exact ⟨(TensorProduct.lid k N).symm.trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange k A k k N).symm.trans
      ((θ.baseChange A k _ _).trans
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange k A k k P).trans
          (TensorProduct.lid k P))))⟩

end SymmetricAlgebra

namespace AlgebraicGeometry

open CategoryTheory

variable (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]
  [Module.Invertible k M]

/-- **Total spaces of line bundles** are smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_spec_symmetricAlgebra :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap k (SymmetricAlgebra k M)))) := by
  obtain ⟨s, hs, hfree⟩ := Module.Invertible.exists_finset_free_localization k M
  refine smoothOfRelativeDimension_spec_of_away fun p => ?_
  obtain ⟨r, hr, hp⟩ : ∃ r ∈ s, algebraMap k (SymmetricAlgebra k M) r ∉ p.asIdeal := by
    by_contra! h
    refine p.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have : Ideal.span (s : Set k) ≤ p.asIdeal.comap (algebraMap k (SymmetricAlgebra k M)) :=
      Ideal.span_le.2 h
    simpa using this (hs ▸ Submodule.mem_top : (1 : k) ∈ _)
  let K := Localization.Away r
  have : Module.Free K (K ⊗[k] M) := by
    have := hfree r hr
    exact .of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers r) K
      (LocalizedModule.mkLinearMap (Submonoid.powers r) M)).equiv.symm
  obtain ⟨b⟩ := Module.Invertible.free_iff_linearEquiv.1 this
  let e : SymmetricAlgebra k M ⊗[k] K ≃ₐ[k] MvPolynomial (Fin 1) K :=
    (Algebra.TensorProduct.comm k _ K).trans
      (((SymmetricAlgebra.baseChangeEquiv k M K).symm.trans (SymmetricAlgebra.equivMvPolynomial
        ((Module.Basis.singleton (Fin 1) K).map b.symm))).restrictScalars k)
  refine ⟨algebraMap k _ r, CommAlgCat.of k (SymmetricAlgebra k M ⊗[k] K),
    Algebra.TensorProduct.includeLeft, hp, ?_, smoothOfRelativeDimension_spec_of_algEquiv e.symm
      (smoothOfRelativeDimension_spec_of_isLocalization
        (MvPolynomial.mapAlgHom (Algebra.ofId k K)) (MvPolynomial.C r) ?_
        (smoothOfRelativeDimension_spec_mvPolynomial k 1))⟩
  · have h : (Algebra.TensorProduct.includeLeft : SymmetricAlgebra k M →ₐ[k]
        SymmetricAlgebra k M ⊗[k] K).toRingHom.toAlgebra = Algebra.TensorProduct.leftAlgebra :=
      Algebra.algebra_ext _ _ fun _ => rfl
    change @IsLocalization.Away _ _ _ (SymmetricAlgebra k M ⊗[k] K) _
      (Algebra.TensorProduct.includeLeft : SymmetricAlgebra k M →ₐ[k]
        SymmetricAlgebra k M ⊗[k] K).toRingHom.toAlgebra
    rw [h]
    infer_instance
  · have := MvPolynomial.isLocalization (σ := Fin 1) (Submonoid.powers r) K
    rw [Submonoid.map_powers] at this
    exact this

end AlgebraicGeometry

end
