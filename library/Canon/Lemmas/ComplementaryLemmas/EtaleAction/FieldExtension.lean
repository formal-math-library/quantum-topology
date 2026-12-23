import Canon.Lemmas.ComplementaryLemmas.EtaleAction.RationalDegreeZero
import Canon.NumberTheory.GaloisRepresentation.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.TotallySplit

/-!
# The cohomology of the spectrum of a field extension

Let `X = Spec E` for a finite separable extension `E` of a field `K`. The points of `X_{K̄}` are the
embeddings `E → K̄` over `K`. So `H⁰(X_{K̄}, ℚ_ℓ)` is the representation of `Gal(K̄/K)` on the
functions on these embeddings.

## Main definitions

* `ComplementaryLemmas.EtaleAction.pointsEquiv`: the points of `X_{K̄}`.
* `ComplementaryLemmas.EtaleAction.embeddingRep`: the representation on functions on the embeddings.
* `ComplementaryLemmas.EtaleAction.galoisRepEquiv`: the isomorphism with `H⁰(X_{K̄}, ℚ_ℓ)`.
* `ComplementaryLemmas.EtaleAction.embeddingLAdicRep`: it is an `ℓ`-adic representation.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

variable (K E : Type u) [Field K] [Field E] [Algebra K E]

/-- The structure morphism `Spec E → Spec K`. -/
abbrev specStructureMap : Spec (.of E) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K E))

variable {K E}

/-- The morphism from `Spec K̄` to `X_{K̄}`, `X = Spec E`, of an embedding `E → K̄` over `K`. -/
def embeddingMap (e : E →ₐ[K] AlgebraicClosure K) :
    Spec (.of (AlgebraicClosure K)) ⟶ geometricBaseChange (specStructureMap K E) :=
  pullback.lift (Spec.map (CommRingCat.ofHom e.toRingHom)) (𝟙 _) (by
    rw [← Spec.map_comp, Category.id_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) e.comp_algebraMap)

/-- The point of `X_{K̄}`, `X = Spec E`, that belongs to an embedding `E → K̄` over `K`. -/
def embeddingPoint (e : E →ₐ[K] AlgebraicClosure K) : geometricBaseChange (specStructureMap K E) :=
  embeddingMap e (IsLocalRing.closedPoint _)

theorem embeddingMap_toBase (e : E →ₐ[K] AlgebraicClosure K) :
    embeddingMap e ≫ toBase _ = Spec.map (CommRingCat.ofHom e.toRingHom) :=
  pullback.lift_fst _ _ _

theorem embeddingMap_toSpec (e : E →ₐ[K] AlgebraicClosure K) : embeddingMap e ≫ toSpec _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem embeddingMap_comp (e : E →ₐ[K] AlgebraicClosure K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    embeddingMap e ≫ geometricBaseChangeMap _ σ =
      Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫
        embeddingMap ((σ.symm : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp e) := by
  refine pullback.hom_ext (?_ : _ ≫ toBase _ = _ ≫ toBase _) (?_ : _ ≫ toSpec _ = _ ≫ toSpec _)
  · rw [Category.assoc, Category.assoc, geometricBaseChangeMap_toBase, embeddingMap_toBase,
      embeddingMap_toBase, ← Spec.map_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g))
      (RingHom.ext fun x ↦ (σ.apply_symm_apply (e x)).symm)
  · rw [Category.assoc, Category.assoc, geometricBaseChangeMap_toSpec, embeddingMap_toSpec,
      Category.comp_id, ← Category.assoc, embeddingMap_toSpec, Category.id_comp]

/-- The automorphism `1 × Spec σ` of `X_{K̄}` takes the point of `e` to that of `σ⁻¹ e`. -/
theorem geometricBaseChangeMap_embeddingPoint (e : E →ₐ[K] AlgebraicClosure K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    geometricBaseChangeMap _ σ (embeddingPoint e) =
      embeddingPoint ((σ.symm : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp e) := by
  have h := congrArg (fun g ↦ g (IsLocalRing.closedPoint (AlgebraicClosure K)))
    (embeddingMap_comp e σ)
  refine (Scheme.Hom.comp_apply _ _ _).symm.trans (h.trans ((Scheme.Hom.comp_apply _ _ _).trans ?_))
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) _ _)

variable (K E)

/-- `X_{K̄} = Spec E ×_{Spec K} Spec K̄ ≅ Spec (K̄ ⊗_K E)`. -/
def tensorIso : geometricBaseChange (specStructureMap K E) ≅
    Spec (.of (AlgebraicClosure K ⊗[K] E)) :=
  pullbackSymmetry _ _ ≪≫ pullbackSpecIso K (AlgebraicClosure K) E

/-- Homomorphisms `K̄ ⊗_K E → K̄` over `K̄` are embeddings `E → K̄` over `K`. -/
def tensorAlgHomEquiv : (E →ₐ[K] AlgebraicClosure K) ≃
    (AlgebraicClosure K ⊗[K] E →ₐ[AlgebraicClosure K] AlgebraicClosure K) where
  toFun e := Algebra.TensorProduct.lift (Algebra.ofId _ _) e fun _ _ ↦ Commute.all _ _
  invFun ψ := (ψ.restrictScalars K).comp Algebra.TensorProduct.includeRight
  left_inv e := by
    ext x
    simp
  right_inv ψ := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · ext x
      simp

theorem tensorIso_inv_toBase : (tensorIso K E).inv ≫ toBase _ =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      E →ₐ[K] AlgebraicClosure K ⊗[K] E).toRingHom) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullbackSymmetry_inv_comp_fst _ _)).trans
    (pullbackSpecIso_inv_snd K (AlgebraicClosure K) E))

theorem tensorIso_inv_toSpec : (tensorIso K E).inv ≫ toSpec _ =
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullbackSymmetry_inv_comp_snd _ _)).trans
    (pullbackSpecIso_inv_fst K (AlgebraicClosure K) E))

variable {K E} in
theorem embeddingMap_eq (e : E →ₐ[K] AlgebraicClosure K) : embeddingMap e =
    Spec.map (CommRingCat.ofHom (tensorAlgHomEquiv K E e).toRingHom) ≫ (tensorIso K E).inv := by
  refine pullback.hom_ext (?_ : _ ≫ toBase _ = _ ≫ toBase _) (?_ : _ ≫ toSpec _ = _ ≫ toSpec _)
  · rw [embeddingMap_toBase, Category.assoc, tensorIso_inv_toBase, ← Spec.map_comp]
    refine congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun x ↦ ?_)
    change e x = tensorAlgHomEquiv K E e (1 ⊗ₜ x)
    simp [tensorAlgHomEquiv]
  · rw [embeddingMap_toSpec, Category.assoc, tensorIso_inv_toSpec, ← Spec.map_comp, ← Spec.map_id]
    refine congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun x ↦ ?_)
    change x = tensorAlgHomEquiv K E e (x ⊗ₜ 1)
    simp [tensorAlgHomEquiv]

variable [FiniteDimensional K E] [Algebra.IsSeparable K E]

omit [Algebra.IsSeparable K E] in
instance : IsFinite (specStructureMap K E) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

instance : Algebra.Etale K E :=
  ⟨Algebra.FormallyEtale.of_isSeparable K E,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

instance : Etale (specStructureMap K E) :=
  HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)

/-- The points of `X_{K̄}`, `X = Spec E`, are the embeddings `E → K̄` over `K`. -/
def pointsEquiv : (E →ₐ[K] AlgebraicClosure K) ≃ geometricBaseChange (specStructureMap K E) :=
  ((tensorAlgHomEquiv K E).trans (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum
    (k := AlgebraicClosure K) (R := AlgebraicClosure K ⊗[K] E))).trans
      (Scheme.homeoOfIso (tensorIso K E)).symm.toEquiv

variable {K E} in
theorem pointsEquiv_apply (e : E →ₐ[K] AlgebraicClosure K) :
    pointsEquiv K E e = embeddingPoint e := by
  refine Eq.trans ?_ (congrArg (fun g ↦ g (IsLocalRing.closedPoint (AlgebraicClosure K)))
    (embeddingMap_eq e)).symm
  refine Eq.trans (congrArg (tensorIso K E).inv ?_) (Scheme.Hom.comp_apply _ _ _).symm
  refine PrimeSpectrum.ext ?_
  change RingHom.ker (tensorAlgHomEquiv K E e).toRingHom = Ideal.comap
    (tensorAlgHomEquiv K E e).toRingHom (IsLocalRing.maximalIdeal (AlgebraicClosure K))
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

instance : DiscreteTopology (geometricBaseChange (specStructureMap K E)) := by
  have : IsArtinianRing (AlgebraicClosure K ⊗[K] E) :=
    IsArtinianRing.of_finite (AlgebraicClosure K) _
  have : DiscreteTopology (Spec (.of (AlgebraicClosure K ⊗[K] E))) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum _))
  exact (Scheme.homeoOfIso (tensorIso K E)).isEmbedding.discreteTopology

instance : Finite (geometricBaseChange (specStructureMap K E)) :=
  Finite.of_equiv _ (pointsEquiv K E)

variable (ℓ : ℕ) [Fact ℓ.Prime]

omit [FiniteDimensional K E] [Algebra.IsSeparable K E] in
/-- The representation of `Gal(K̄/K)` on the functions on the embeddings `E → K̄` over `K`, with
`(σ v)(e) = v(σ⁻¹ e)`. -/
def embeddingRep : Representation ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    ((E →ₐ[K] AlgebraicClosure K) → ℚ_[ℓ]) where
  toFun σ := LinearMap.funLeft ℚ_[ℓ] ℚ_[ℓ] fun e ↦
    (σ.symm : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp e
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The representation on `H⁰(X_{K̄}, ℚ_ℓ)`, `X = Spec E`, is that on the functions on the
embeddings `E → K̄` over `K`. -/
def galoisRepEquiv :
    (galoisRep (specStructureMap K E) ℓ 0).Equiv (embeddingRep K E ℓ) :=
  .mk ((rationalEquiv _ ℓ).trans (LinearEquiv.funCongrLeft ℚ_[ℓ] ℚ_[ℓ] (pointsEquiv K E)))
    fun σ ↦ LinearMap.ext fun h ↦ funext fun e ↦ by
      change rationalEquiv _ ℓ (ellAdicMap (geometricBaseChangeMap _ σ) ℓ 0 h) (pointsEquiv K E e) =
        rationalEquiv _ ℓ h (pointsEquiv K E ((σ.symm : AlgebraicClosure K →ₐ[K] _).comp e))
      rw [rationalEquiv_ellAdicMap, pointsEquiv_apply, pointsEquiv_apply,
        geometricBaseChangeMap_embeddingPoint]

omit [Algebra.IsSeparable K E] in
/-- The elements of the Galois group that take one embedding to another are an open set. -/
theorem isOpen_comp_embedding (e e' : E →ₐ[K] AlgebraicClosure K) :
    IsOpen {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K |
      (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp e = e'} := by
  have : FiniteDimensional K e.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField e).toLinearEquiv
  refine isOpen_iff_forall_mem_open.2 fun σ₀ hσ₀ ↦ ⟨{σ | σ₀⁻¹ * σ ∈ e.fieldRange.fixingSubgroup},
    fun σ hσ ↦ ?_, (continuous_const_mul σ₀⁻¹).isOpen_preimage _ e.fieldRange.fixingSubgroup_isOpen,
    by simp⟩
  refine Eq.trans (AlgHom.ext fun x ↦ ?_) hσ₀
  have h := congrArg σ₀ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ (e x) ⟨x, rfl⟩)
  simpa [AlgEquiv.mul_apply] using h

omit [Algebra.IsSeparable K E] in
/-- The representation on the functions on the embeddings is continuous. -/
theorem isContinuousLinear_embeddingRep : (embeddingRep K E ℓ).IsContinuousLinear := by
  have hτ : (inferInstance : TopologicalSpace ((E →ₐ[K] AlgebraicClosure K) → ℚ_[ℓ])) =
      moduleTopology ℚ_[ℓ] _ := eq_moduleTopology ℚ_[ℓ] _
  rw [Representation.IsContinuousLinear, ← hτ]
  let : TopologicalSpace (E →ₐ[K] AlgebraicClosure K) := ⊥
  have : DiscreteTopology (E →ₐ[K] AlgebraicClosure K) := ⟨rfl⟩
  refine continuous_pi fun e ↦ ?_
  have hc : Continuous fun σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K ↦
      ((σ⁻¹ : AlgebraicClosure K ≃ₐ[K] _) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp e :=
    (continuous_discrete_rng.2 fun e' ↦ isOpen_comp_embedding K E e e').comp continuous_inv
  have hev : Continuous fun q : (E →ₐ[K] AlgebraicClosure K) ×
      ((E →ₐ[K] AlgebraicClosure K) → ℚ_[ℓ]) ↦ q.2 q.1 :=
    continuous_prod_of_discrete_left.2 fun a ↦ continuous_apply a
  exact hev.comp ((hc.comp continuous_fst).prodMk continuous_snd)

/-- The functions on the embeddings `E → K̄` over `K`, as an `ℓ`-adic representation. -/
def embeddingLAdicRep (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (ℓ : ℕ) [Fact ℓ.Prime] : LAdicRep ℓ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
  ⟨FDRep.of (embeddingRep K E ℓ), isContinuousLinear_embeddingRep K E ℓ⟩

end ComplementaryLemmas.EtaleAction
