/-
The diagonal of the square of a smooth curve.
-/
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The square of a smooth curve and its diagonal

Let `X` be a separated connected curve, smooth of relative dimension one over an algebraically
closed field.  Then `X ×ₖ X` is integral, the diagonal is a proper closed subset, so its
complement is dense, and it is the closure of one point, whose local ring is a discrete
valuation ring.

## Main results

* `ClassicalLanglands.CurveBridge.isIntegral_square`, `isLocallyNoetherian_square`: the square is
  integral and locally Noetherian.
* `ClassicalLanglands.CurveBridge.dense_compl_range_diagonal`: the complement is dense.
* `ClassicalLanglands.CurveBridge.closure_diagonalPoint`: the point of the diagonal.
* `ClassicalLanglands.CurveBridge.isDiscreteValuationRing_stalk_diagonalPoint`: its local ring.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct

namespace ClassicalLanglands.CurveBridge

/-- The local ring of `A ⊗ A` at the diagonal of a standard smooth domain of relative dimension
one is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization_diagonal (k : Type u) [Field k] (A : Type v)
    [CommRing A] [Algebra k A] [Algebra.IsStandardSmoothOfRelativeDimension 1 k A] [IsDomain A]
    [IsDomain (A ⊗[k] A)] [(KaehlerDifferential.ideal k A).IsPrime] (R : Type w) [CommRing R]
    [IsDomain R] [Algebra (A ⊗[k] A) R]
    [IsLocalization.AtPrime R (KaehlerDifferential.ideal k A)] : IsDiscreteValuationRing R := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := A)
  set P := KaehlerDifferential.ideal k A with hP
  have : Algebra.FiniteType k (A ⊗[k] A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing (A ⊗[k] A) := Algebra.FiniteType.isNoetherianRing k _
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  have hrank : Module.finrank A Ω[A⁄k] = 1 :=
    Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := A) 1)
  let b := Module.finBasisOfFinrankEq A Ω[A⁄k] hrank
  obtain ⟨τ, hτ⟩ := KaehlerDifferential.fromIdeal_surjective k A (b 0)
  have hgen : P ≤ Ideal.span {(τ : A ⊗[k] A)} ⊔ P ^ 2 := by
    intro x hx
    set a := b.repr (KaehlerDifferential.fromIdeal k A ⟨x, hx⟩) 0
    have hxa : KaehlerDifferential.fromIdeal k A ⟨x, hx⟩ =
        KaehlerDifferential.fromIdeal k A (algebraMap A (A ⊗[k] A) a • τ) := by
      rw [map_smul, hτ, IsScalarTower.algebraMap_smul]
      conv_lhs => rw [← b.sum_repr (KaehlerDifferential.fromIdeal k A ⟨x, hx⟩)]
      rw [Fin.sum_univ_one]
    have h := (Ideal.toCotangent_eq _).1 hxa
    rw [show x = algebraMap A (A ⊗[k] A) a * (τ : A ⊗[k] A) +
      (x - algebraMap A (A ⊗[k] A) a * (τ : A ⊗[k] A)) by ring]
    exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right h)
  have hmax : P.map (algebraMap (A ⊗[k] A) R) = IsLocalRing.maximalIdeal R :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P R
  have hle : IsLocalRing.maximalIdeal R ≤ Ideal.span {algebraMap (A ⊗[k] A) R τ} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R)
      (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) ?_
    rw [← hmax, smul_eq_mul, ← Ideal.map_mul, ← sq, ← Set.image_singleton, ← Ideal.map_span,
      ← Ideal.map_sup]
    exact Ideal.map_mono hgen
  have hne : ¬ IsField R := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← hmax, Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors)]
    intro h
    have hτ0 : (τ : A ⊗[k] A) = 0 := by
      exact (Submodule.mem_bot _).1 (h.le τ.2)
    exact b.ne_zero 0 (hτ.symm.trans (by rw [show τ = 0 from Subtype.ext hτ0, map_zero]))
  refine ((IsDiscreteValuationRing.TFAE R hne).out 0 4).2 ?_
  exact ⟨⟨algebraMap (A ⊗[k] A) R τ, le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).2
    (hmax ▸ Ideal.mem_map_of_mem _ τ.2))⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f] [ConnectedSpace X]

include f

/-- The square of a connected smooth curve over an algebraically closed field is integral. -/
theorem isIntegral_square : IsIntegral (pullback f f) :=
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  isIntegral_pullback_of_smooth f f

omit [IsAlgClosed k] [ConnectedSpace X] in
/-- The square of a smooth curve is locally Noetherian. -/
theorem isLocallyNoetherian_square : IsLocallyNoetherian (pullback f f) :=
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f ≫ f)

omit [IsAlgClosed k] in
/-- A connected smooth curve is integral. -/
theorem isIntegral_of_connectedSpace : IsIntegral X :=
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk (isDomain_stalk f)

/-- A smooth curve has more than one point. -/
theorem nontrivial_space : Nontrivial X := by
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := X) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  have := isDomain_stalk f x
  have := isDiscreteValuationRing_stalk f hx
  have hne : (IsLocalRing.closedPoint (X.presheaf.stalk x)) ≠ (⊥ : PrimeSpectrum _) := fun h =>
    IsDiscreteValuationRing.not_a_field (X.presheaf.stalk x) (congrArg PrimeSpectrum.asIdeal h)
  exact ⟨_, _, fun h => hne ((X.fromSpecStalk x).isEmbedding.injective h)⟩

variable [IsSeparated f]

omit [IsSeparated f] in
/-- The diagonal is not the whole square. -/
theorem range_diagonal_ne_univ : Set.range (pullback.diagonal f) ≠ Set.univ := by
  intro h
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := X) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  let a := pointOfClosedPoint f x hx
  have key : ∀ y : X, y = x := by
    intro y
    let s : X ⟶ pullback f f := pullback.lift (f ≫ a) (𝟙 X) (by
      rw [Category.assoc, Category.id_comp]
      exact (congrArg (f ≫ ·) (pointOfClosedPoint_comp f x hx)).trans (Category.comp_id f))
    obtain ⟨z, hz⟩ : s y ∈ Set.range (pullback.diagonal f) := h ▸ Set.mem_univ _
    have h1 := congrArg (pullback.fst f f) hz
    have h2 := congrArg (pullback.snd f f) hz
    simp only [← Scheme.Hom.comp_apply, pullback.diagonal_fst, pullback.diagonal_snd, s,
      pullback.lift_fst, pullback.lift_snd] at h1 h2
    exact h2.symm.trans (h1.trans (pointOfClosedPoint_apply f x hx _))
  obtain ⟨p, q, hpq⟩ := nontrivial_space f
  exact hpq ((key p).trans (key q).symm)

/-- The complement of the diagonal is dense. -/
theorem dense_compl_range_diagonal : Dense (Set.range (pullback.diagonal f))ᶜ :=
  have := isIntegral_square f
  (pullback.diagonal f).isClosedEmbedding.isClosed_range.isOpen_compl.dense
    (Set.nonempty_compl.2 (range_diagonal_ne_univ f))

/-- The image of the generic point under the diagonal. -/
noncomputable def diagonalPoint : ↥(pullback f f) :=
  have := isIntegral_of_connectedSpace f
  pullback.diagonal f (genericPoint X)

omit [IsAlgClosed k] in
/-- The diagonal is the closure of its point. -/
theorem closure_diagonalPoint :
    closure {diagonalPoint f} = Set.range (pullback.diagonal f) := by
  have := isIntegral_of_connectedSpace f
  rw [diagonalPoint, ← Set.image_singleton,
    (pullback.diagonal f).isClosedEmbedding.closure_image_eq, genericPoint_closure,
    Set.image_univ]

omit [IsSeparated f] in
/-- The local ring at the point of the diagonal is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_diagonalPoint :
    letI := isIntegral_square f
    IsDiscreteValuationRing ((pullback f f).presheaf.stalk (diagonalPoint f)) := by
  have := isIntegral_of_connectedSpace f
  obtain ⟨V, hV, hη, hsm⟩ := exists_standardSmooth_chart f (genericPoint X)
  let _ := (constants f V).toAlgebra
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have hj : hV.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, V))) := by
    rw [← (isAffineOpen_top (Spec (.of k))).SpecMap_appLE_fromSpec f hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let ψ : Spec (.of (Γ(X, V) ⊗[k] Γ(X, V))) ⟶ pullback f f :=
    (pullbackSpecIso k Γ(X, V) Γ(X, V)).inv ≫
      pullback.map _ _ f f hV.fromSpec hV.fromSpec (𝟙 _) (by rw [hj, Category.comp_id])
        (by rw [hj, Category.comp_id])
  have hψ : IsOpenImmersion ψ := inferInstance
  let μ : CommRingCat.of (Γ(X, V) ⊗[k] Γ(X, V)) ⟶ Γ(X, V) :=
    CommRingCat.ofHom (Algebra.TensorProduct.lmul' k (S := Γ(X, V))).toRingHom
  have hμ : Spec.map μ ≫ ψ = hV.fromSpec ≫ pullback.diagonal f := by
    refine pullback.hom_ext ?_ ?_
    · simp only [ψ, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id,
        pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp_assoc]
      have h : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ μ = 𝟙 Γ(X, V) := by
        ext a; simp [μ]; rfl
      exact (congrArg (fun φ => Spec.map φ ≫ hV.fromSpec) h).trans
        ((congrArg (· ≫ hV.fromSpec) (Spec.map_id _)).trans (Category.id_comp _))
    · simp only [ψ, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id,
        pullbackSpecIso_inv_snd_assoc, ← Spec.map_comp_assoc]
      have h : CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
          Γ(X, V) →ₐ[k] Γ(X, V) ⊗[k] Γ(X, V)).toRingHom) ≫ μ = 𝟙 Γ(X, V) := by
        ext a; simp [μ]; rfl
      exact (congrArg (fun φ => Spec.map φ ≫ hV.fromSpec) h).trans
        ((congrArg (· ≫ hV.fromSpec) (Spec.map_id _)).trans (Category.id_comp _))
  have : (KaehlerDifferential.ideal k Γ(X, V)).IsPrime := RingHom.ker_isPrime _
  let P : PrimeSpectrum (Γ(X, V) ⊗[k] Γ(X, V)) := ⟨KaehlerDifferential.ideal k Γ(X, V), this⟩
  have hbot : hV.fromSpec (⊥ : PrimeSpectrum Γ(X, V)) = genericPoint X := by
    rw [← genericPoint_eq_bot_of_affine]
    exact genericPoint_eq_of_isOpenImmersion hV.fromSpec
  have hP : ψ P = diagonalPoint f := by
    have h : ψ (Spec.map μ (⊥ : PrimeSpectrum Γ(X, V))) =
        pullback.diagonal f (hV.fromSpec (⊥ : PrimeSpectrum Γ(X, V))) :=
      congrArg (fun φ : Spec Γ(X, V) ⟶ pullback f f => φ (⊥ : PrimeSpectrum Γ(X, V))) hμ
    rw [hbot] at h
    exact (congrArg ψ (PrimeSpectrum.ext (RingHom.ker_eq_comap_bot _))).trans h
  rw [← hP]
  have := isIntegral_square f
  have : Nonempty ↥(Spec (CommRingCat.of (Γ(X, V) ⊗[k] Γ(X, V)))) := ⟨P⟩
  have : IsDomain (Γ(X, V) ⊗[k] Γ(X, V)) :=
    (affine_isIntegral_iff _).1 (isIntegral_of_isOpenImmersion ψ)
  have : P.asIdeal.IsPrime := P.isPrime
  have : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
    isDiscreteValuationRing_localization_diagonal k Γ(X, V) _
  have := StructureSheaf.IsLocalization.to_stalk (Γ(X, V) ⊗[k] Γ(X, V)) P
  have : IsIso (ψ.stalkMap P) := (IsOpenImmersion.iff_isIso_stalkMap.1 hψ).2 P
  let e : Localization.AtPrime P.asIdeal ≃+* (pullback f f).presheaf.stalk (ψ P) :=
    (IsLocalization.algEquiv P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal)
      ((Spec.structureSheaf (Γ(X, V) ⊗[k] Γ(X, V))).presheaf.stalk P)).toRingEquiv.trans
      (asIso (ψ.stalkMap P)).commRingCatIsoToRingEquiv.symm
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e

end ClassicalLanglands.CurveBridge
