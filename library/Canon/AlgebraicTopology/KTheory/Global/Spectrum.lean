import Canon.AlgebraicTopology.KTheory.Global.Clifford
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Examples
import Mathlib.Analysis.InnerProductSpace.PiL2


open CategoryTheory OnePoint
open scoped TensorProduct ZeroAtInfty Matrix

noncomputable section

variable {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

def SymmetricAlgebra.HilbertCompletion.vacuumProjection (H : HilbertCompletion V) :
    H.carrier →L[ℂ] H.carrier :=
  (innerSL ℂ (H.emb 1)).smulRight (H.emb 1)

structure KUMultiplicationIso (HV : SymmetricAlgebra.HilbertCompletion V)
    (HW : SymmetricAlgebra.HilbertCompletion W) (HU : SymmetricAlgebra.HilbertCompletion U) where
  inl : V →ₗᵢ[ℝ] U
  inr : W →ₗᵢ[ℝ] U
  inner_inl_inr : ∀ v w, inner ℝ (inl v) (inr w) = 0
  exists_add : ∀ x, ∃ v w, inl v + inr w = x
  u : HV.carrier ⊗[ℂ] HW.carrier →ₗᵢ[ℂ] HU.carrier
  denseRange_u : DenseRange u
  u_pow : ∀ (v : V) (w : W) (n m : ℕ), u (HV.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v) ^ n) ⊗ₜ
      HW.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ w) ^ m)) =
    HU.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ inl v) ^ n *
      SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ inr w) ^ m)
  κ : (HV.carrier →L[ℂ] HV.carrier) →ₗ[ℂ] (HW.carrier →L[ℂ] HW.carrier) →ₗ[ℂ]
    (HU.carrier →L[ℂ] HU.carrier)
  κ_u : ∀ a b x y, κ a b (u (x ⊗ₜ y)) = u (a x ⊗ₜ b y)

def KUMultiplicationIso.mulMap {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M : KUMultiplicationIso HV HW HU) :
    (ComplexCliffordAlgebra V ⊗[ℂ] (HV.carrier →L[ℂ] HV.carrier)) ⊗[ℂ]
      (ComplexCliffordAlgebra W ⊗[ℂ] (HW.carrier →L[ℂ] HW.carrier)) →ₗ[ℂ]
      ComplexCliffordAlgebra U ⊗[ℂ] (HU.carrier →L[ℂ] HU.carrier) :=
  TensorProduct.map (LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map
      (ComplexCliffordAlgebra.map M.inl).toLinearMap (ComplexCliffordAlgebra.map M.inr).toLinearMap)
    (TensorProduct.lift M.κ) ∘ₗ (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _).toLinearMap

structure KULevel (H : SymmetricAlgebra.HilbertCompletion V) where
  toStarHom : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier)
  map_grading : ∀ f, toStarHom (ZeroAtInftyContinuousMap.negGrading f) =
    Algebra.TensorProduct.map (ComplexCliffordAlgebra.grading V) (AlgHom.id ℂ _) (toStarHom f)
  mem_compact : ∀ f, toStarHom f ∈ Submodule.span ℂ (Set.image2 (· ⊗ₜ[ℂ] ·) Set.univ
    (ContinuousLinearMap.compactStarSubalgebra H.carrier : Set (H.carrier →L[ℂ] H.carrier)))

namespace KULevel

variable {H : SymmetricAlgebra.HilbertCompletion V}

instance : TopologicalSpace (KULevel H) :=
  .induced (fun x (p : C₀(ℝ, ℂ) × Module.Dual ℂ (ComplexCliffordAlgebra V)) =>
    TensorProduct.lid ℂ _ (TensorProduct.map p.2 LinearMap.id (x.toStarHom p.1))) inferInstance

instance : Zero (KULevel H) :=
  ⟨⟨{ toFun := 0, map_smul' := fun _ _ => (smul_zero _).symm, map_zero' := rfl
      map_add' := fun _ _ => (add_zero _).symm, map_mul' := fun _ _ =>
        (mul_zero (0 : ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier))).symm
      map_star' := fun _ => by
        simp only [Pi.zero_apply]
        exact (star_zero (ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier))).symm },
    fun _ => (map_zero _).symm,
    fun _ => zero_mem _⟩⟩

variable (H) in
def conj (g : V ≃ₗᵢ[ℝ] V) : ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier) →ₐ[ℂ]
    ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier) :=
  Algebra.TensorProduct.map (ComplexCliffordAlgebra.map g.toLinearIsometry)
    ((H.act g).toContinuousLinearEquiv.conjContinuousAlgEquiv : _ ≃ₐ[ℂ] _).toAlgHom

end KULevel



private theorem ComplexCliffordAlgebra.grading_functionalCalculus (v : V) (f : C₀(ℝ, ℂ)) :
    grading V (functionalCalculus V v f) =
      functionalCalculus V v (ZeroAtInftyContinuousMap.negGrading f) := by
  have hι : grading V (ι V (‖v‖⁻¹ • v)) = -ι V (‖v‖⁻¹ • v) := by
    simp only [grading, ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one,
      CliffordAlgebra.involute_ι, TensorProduct.tmul_neg]
  show grading V (((f ‖v‖ + f (-‖v‖)) / 2) • 1 + ((f ‖v‖ - f (-‖v‖)) / 2) • ι V (‖v‖⁻¹ • v)) =
    ((f (-‖v‖) + f (- -‖v‖)) / 2) • 1 + ((f (-‖v‖) - f (- -‖v‖)) / 2) • ι V (‖v‖⁻¹ • v)
  rw [neg_neg, map_add, map_smul, map_smul, map_one, hι]
  match_scalars <;> ring

namespace OrthogonalConfiguration

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Type*} {a₀ : A}

local instance hasOrthogonalProjection_space (C : OrthogonalConfiguration E A a₀) (a : A) :
    (C.space a).HasOrthogonalProjection := by
  have := C.finiteDimensional_iSup
  have : FiniteDimensional ℂ (C.space a) := Submodule.finiteDimensional_of_le (le_iSup C.space a)
  have := FiniteDimensional.complete ℂ (C.space a)
  infer_instance

private theorem projection_eq_starProjection (C : OrthogonalConfiguration E A a₀) (a : A) :
    C.projection a = (C.space a).starProjection := rfl

private theorem finite_space_ne_bot (C : OrthogonalConfiguration E A a₀) :
    {a | C.space a ≠ ⊥}.Finite := by
  refine C.dimension.support.finite_toSet.subset fun a ha => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  have := C.finiteDimensional_iSup
  have : FiniteDimensional ℂ (C.space a) := Submodule.finiteDimensional_of_le (le_iSup C.space a)
  show ((Module.finrank ℂ (C.space a) : ℕ) : ℤ) ≠ 0
  exact_mod_cast fun h => ha (Submodule.finrank_eq_zero.1 h)

private theorem finsum_tmul_projection {M K : Type*} [AddCommGroup M] [Module ℂ M]
    (C : OrthogonalConfiguration E (OnePoint K) ∞) (g : K → M) :
    ∑ᶠ k : K, g k ⊗ₜ[ℂ] C.projection (k : OnePoint K) =
      ∑ k ∈ (C.finite_space_ne_bot.preimage (Set.injOn_of_injective coe_injective)).toFinset,
        g k ⊗ₜ[ℂ] C.projection (k : OnePoint K) := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Set.Finite.coe_toFinset, Set.mem_preimage]
  intro h0
  refine hk ?_
  have : C.projection (k : OnePoint K) = 0 := ContinuousLinearMap.ext fun x =>
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _) fun w hw => by
      rw [h0, Submodule.mem_bot] at hw
      rw [hw, inner_zero_right]
  simp only [this, TensorProduct.tmul_zero]

private theorem projection_mul_self (C : OrthogonalConfiguration E A a₀) (a : A) :
    C.projection a * C.projection a = C.projection a :=
  (C.space a).isIdempotentElem_starProjection.eq

private theorem projection_mul_projection_of_ne (C : OrthogonalConfiguration E A a₀) {a b : A}
    (h : a ≠ b) : C.projection a * C.projection b = 0 :=
  (C.pairwise_isOrtho h).starProjection_comp_starProjection

variable [CompleteSpace E]

private theorem star_projection (C : OrthogonalConfiguration E A a₀) (a : A) :
    star (C.projection a) = C.projection a :=
  (isSelfAdjoint_starProjection (C.space a)).star_eq

private theorem projection_mem_compact (C : OrthogonalConfiguration E A a₀) (a : A) :
    C.projection a ∈ ContinuousLinearMap.compactStarSubalgebra E := by
  have := C.finiteDimensional_iSup
  have : FiniteDimensional ℂ (C.space a) := Submodule.finiteDimensional_of_le (le_iSup C.space a)
  rw [projection_eq_starProjection,
    (stdOrthonormalBasis ℂ (C.space a)).starProjection_eq_sum_rankOne]
  exact NonUnitalStarSubalgebra.le_topologicalClosure _ (sum_mem fun i _ =>
    NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(_, _), rfl⟩)

end OrthogonalConfiguration


namespace OrthogonalConfiguration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Type*} {a₀ : A}

def toKU [FiniteDimensional ℝ V] {H : SymmetricAlgebra.HilbertCompletion V}
    (C : OrthogonalConfiguration H.carrier (OnePoint V) ∞) : KULevel H where
  toStarHom :=
    { toFun := fun f => ∑ᶠ v : V,
        ComplexCliffordAlgebra.functionalCalculus V v f ⊗ₜ C.projection (v : OnePoint V)
      map_smul' := fun c f => by
        rw [C.finsum_tmul_projection, C.finsum_tmul_projection, Finset.smul_sum]
        simp only [map_smul, MonoidHom.id_apply, TensorProduct.smul_tmul']
      map_zero' := by
        simp only [map_zero, TensorProduct.zero_tmul, finsum_zero]
      map_add' := fun f g => by
        rw [C.finsum_tmul_projection, C.finsum_tmul_projection, C.finsum_tmul_projection,
          ← Finset.sum_add_distrib]
        simp only [map_add, TensorProduct.add_tmul]
      map_mul' := fun f g => by
        rw [C.finsum_tmul_projection, C.finsum_tmul_projection, C.finsum_tmul_projection]
        have hmul : ∀ (F G : V → ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier))
            (S : Finset V), (∑ k ∈ S, F k) * (∑ k ∈ S, G k) = ∑ i ∈ S, ∑ j ∈ S, F i * G j :=
          fun F G S =>
            Finset.sum_mul_sum (R := ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier))
              _ _ _ _
        rw [hmul]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.sum_eq_single v (fun w _ hw => by
            rw [Algebra.TensorProduct.tmul_mul_tmul,
              C.projection_mul_projection_of_ne fun h => hw (coe_injective h).symm,
              TensorProduct.tmul_zero]) (fun h => absurd hv h),
          Algebra.TensorProduct.tmul_mul_tmul, map_mul, C.projection_mul_self]
      map_star' := fun f => by
        rw [C.finsum_tmul_projection, C.finsum_tmul_projection]
        have hstar : ∀ (F : V → ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier))
            (S : Finset V), star (∑ k ∈ S, F k) = ∑ k ∈ S, star (F k) :=
          fun F S =>
            star_sum (R := ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier)) _ _
        rw [hstar]
        simp only [TensorProduct.star_tmul, map_star, C.star_projection] }
  map_grading f := by
    show ∑ᶠ v : V, _ = Algebra.TensorProduct.map _ _ (∑ᶠ v : V, _)
    rw [C.finsum_tmul_projection, C.finsum_tmul_projection, map_sum]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      ComplexCliffordAlgebra.grading_functionalCalculus]
  mem_compact f := by
    show ∑ᶠ v : V, _ ∈ _
    rw [C.finsum_tmul_projection]
    exact Submodule.sum_mem _ fun v _ => Submodule.subset_span
      (Set.mem_image2_of_mem (Set.mem_univ _) (C.projection_mem_compact _))

end OrthogonalConfiguration
