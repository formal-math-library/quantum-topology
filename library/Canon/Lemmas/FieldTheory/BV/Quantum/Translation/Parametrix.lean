/-
Translations of parametrices.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Transpose
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Flow

/-!
# Translations of parametrices

When the free theory and the gauge fixing on `ℝⁿ` do not change under translations, these act on the
parametrices, and move the kernels of the differences of propagators and the regularised kernels.

## Main definitions

* `BVTheory.GaugeFixing.IsTranslationInvariant`: such gauge fixings.
* `BVTheory.GaugeFixing.IsTranslationInvariant.translate`: the translated parametrix.

## Main results

* `BVTheory.IsTranslationInvariantOp.of_isTranspose`: transposes of invariant operators.
* `BVTheory.GaugeFixing.IsTranslationInvariant.isPropagatorDifference_translate`
* `BVTheory.GaugeFixing.IsTranslationInvariant.isRegularisedKernel_translate`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
  {μ : Measure (EuclideanSpace ℝ (Fin n))}

/-- **The transpose of an invariant operator is invariant.** -/
theorem IsTranslationInvariantOp.of_isTranspose [μ.IsAddRightInvariant]
    (hμ : IsSmoothPositiveDensity n μ) {A B : FieldOp E} (hA : IsTranslationInvariantOp A)
    (hB : IsTranspose μ A B) : IsTranslationInvariantOp B := by
  intro x u hu y
  let R := LinearMap.funLeft ℝ (Fin E.size → ℝ) fun y : EuclideanSpace ℝ (Fin n) => y + x
  let Q := LinearMap.funLeft ℝ (Fin E.size → ℝ) fun y : EuclideanSpace ℝ (Fin n) => y + -x
  have hs : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (z : EuclideanSpace ℝ (Fin n))
      {g : EuclideanSpace ℝ (Fin n) → V}, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ g →
        ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ fun y => g (y + z) := fun z g hg =>
    (hg.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff
  have hc : ∀ {V : Type} [NormedAddCommGroup V] {g : EuclideanSpace ℝ (Fin n) → V},
      HasCompactSupport g → HasCompactSupport fun y => g (y + x) := fun hg =>
    hg.comp_homeomorph (Homeomorph.addRight x)
  have hC : IsTranspose μ A fun g => Q (B (R g)) := by
    have hsmul : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (w : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ), Q ((fun y => f (y + x)) • w) = f • Q w :=
      fun f w => funext fun y => by
        show f (y + -x + x) • w (y + -x) = f y • w (y + -x)
        rw [neg_add_cancel_right]
    refine ⟨hB.1.imp fun r hr => hr.comp_of_smul R Q _ (fun g hg => hs x hg)
      (fun w hw => hs (-x) hw) (fun f hf => hs x hf) (fun f g => rfl) hsmul, ?_⟩
    intro v w hv hvc hw hwc
    have h := hB.2 _ _ (hs x hv) (hc hvc) (hs x hw) (hc hwc)
    simp only [hA x v hv.contDiff] at h
    rw [integral_add_right_eq_self (μ := μ) (fun y => ∑ a, A v y a * w y a) x] at h
    refine h.trans (Eq.trans ?_
      (integral_add_right_eq_self (μ := μ) (fun y => ∑ a, v y a * Q (B (R w)) y a) x))
    refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun a _ => ?_)
    show _ = v (y + x) a * B _ (y + x + -x) a
    rw [add_neg_cancel_right]
    rfl
  have h := congrFun (hB.eq_apply hμ hC hu.contMDiff) (y + x)
  rw [h]
  show _ = B _ (y + x + -x)
  rw [add_neg_cancel_right]
  rfl

/-- The integral of a kernel against a moved array. -/
theorem kernelIntegral_shiftKernel [μ.IsAddRightInvariant] (x : EuclideanSpace ℝ (Fin n))
    (K t : Kernel E 2) :
    kernelIntegral μ K (shiftKernel x t) = kernelIntegral μ (shiftKernel (-x) K) t := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun y z =>
    ∑ α : Fin 2 → Fin E.size, shiftKernel (-x) K ![y, z] α * t ![y, z] α
  have h : ∀ y z, ∑ α : Fin 2 → Fin E.size, K ![y, z] α * shiftKernel x t ![y, z] α =
      g (y + x) (z + x) := fun y z => Finset.sum_congr rfl fun α _ => by
    have e1 : (fun j => ![y, z] j + x) = ![y + x, z + x] := funext fun j => by fin_cases j <;> rfl
    have e2 : (fun j => ![y + x, z + x] j + -x) = ![y, z] := funext fun j => by
      fin_cases j <;> simp
    simp only [shiftKernel, e1, e2]
  simp only [kernelIntegral, h]
  rw [integral_add_right_eq_self (μ := μ) (fun y => ∫ z, g y (z + x) ∂μ) x]
  exact integral_congr_ae (.of_forall fun y => integral_add_right_eq_self (g y) x)

/-- The integral of a constant matrix over the diagonal against a moved array. -/
theorem diagonalIntegral_shiftKernel [μ.IsAddRightInvariant]
    {c : EuclideanSpace ℝ (Fin n) → Matrix (Fin E.size) (Fin E.size) ℝ} (hc : ∀ x y, c x = c y)
    (x : EuclideanSpace ℝ (Fin n)) (t : Kernel E 2) :
    diagonalIntegral μ c (shiftKernel x t) = diagonalIntegral μ c t := by
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) (integral_add_right_eq_self _ x)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hc y (y + x)]
  exact congrArg _ (congrFun (congrArg t (funext fun j => by fin_cases j <;> rfl)) _)

variable {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))}

/-- The free theory and the gauge fixing do not change under translations. -/
structure GaugeFixing.IsTranslationInvariant (G : GaugeFixing T) : Prop where
  proj_eq : ∀ x y, T.bundle.proj x = T.bundle.proj y
  coevaluation_eq : ∀ x y, T.coevaluation x = T.coevaluation y
  isAddRightInvariant : T.density.IsAddRightInvariant
  differential : IsTranslationInvariantOp T.differential
  op : IsTranslationInvariantOp G.op

namespace GaugeFixing.IsTranslationInvariant

variable {G : GaugeFixing T} (hG : G.IsTranslationInvariant)
include hG

/-- The Laplacian of an invariant gauge fixing is invariant. -/
theorem laplacian : IsTranslationInvariantOp G.laplacian := fun x u hu y => by
  have h1 := G.isFieldOperator.isDiffOp.choose_spec.contMDiff_apply u hu.contMDiff
  have h2 := T.isEllipticComplex.isFieldOperator.isDiffOp.choose_spec.contMDiff_apply u hu.contMDiff
  have e1 : G.op (fun y => u (y + x)) = fun y => G.op u (y + x) := funext (hG.op x u hu)
  have e2 : T.differential (fun y => u (y + x)) = fun y => T.differential u (y + x) :=
    funext (hG.differential x u hu)
  show T.differential (G.op _) y + G.op (T.differential _) y = _
  rw [e1, e2, hG.differential x _ h1.contDiff, hG.op x _ h2.contDiff]
  rfl

/-- **The translation of a parametrix.** -/
def translate (x : EuclideanSpace ℝ (Fin n)) (Φ : Parametrix G) : Parametrix G where
  val := translateFunctional x Φ.1
  property := by
    have := hG.isAddRightInvariant
    have hD := (hG.laplacian.of_isTranspose T.isSmoothPositiveDensity
      (formalTranspose G.exists_isTranspose_laplacian).2)
    have hQ := (hG.differential.of_isTranspose T.isSmoothPositiveDensity
      (formalTranspose T.exists_isTranspose_differential).2)
    refine ⟨Φ.2.isDistribution.translateFunctional hG.proj_eq x,
      Φ.2.isSymmetric.translateFunctional x, Φ.2.isOfDegree.translateFunctional x,
      Φ.2.hasProperSupport.translateFunctional x, fun t ht => ?_, ?_⟩
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Φ.2.closed _ (ht.shiftKernel x))
      exact congrArg Φ.1 (hQ.applyAt_shiftKernel 1 i x ht.1).symm
    · obtain ⟨k, hk, h⟩ := Φ.2.exists_smooth
      refine ⟨shiftKernel (-x) k, hk.shiftKernel (-x), fun t ht => ?_⟩
      rw [← kernelIntegral_shiftKernel, ← h _ (ht.shiftKernel x),
        diagonalIntegral_shiftKernel hG.coevaluation_eq, hD.applyAt_shiftKernel 0 0 x ht.1]
      rfl

theorem translate_translate (x y : EuclideanSpace ℝ (Fin n)) (Φ : Parametrix G) :
    hG.translate x (hG.translate y Φ) = hG.translate (x + y) Φ :=
  Subtype.ext (translateFunctional_translateFunctional x y Φ.1)

theorem translate_zero (Φ : Parametrix G) : hG.translate 0 Φ = Φ :=
  Subtype.ext (translateFunctional_zero Φ.1)

theorem translate_self_neg (x : EuclideanSpace ℝ (Fin n)) (Φ : Parametrix G) :
    hG.translate x (hG.translate (-x) Φ) = Φ := by
  rw [translate_translate, add_neg_cancel, translate_zero]

/-- A parametrix with the same values on moved test kernels does not change. -/
theorem translate_eq_self {x : EuclideanSpace ℝ (Fin n)} {Φ : Parametrix G}
    (h : ∀ t, IsTestKernel t → Φ.1 (shiftKernel x t) = Φ.1 t) : hG.translate x Φ = Φ :=
  Subtype.ext ((Φ.2.isDistribution.translateFunctional hG.proj_eq x).ext_of_testKernel
    Φ.2.isDistribution h)

/-- The support of a translated parametrix. -/
theorem isWithin_translate {x : EuclideanSpace ℝ (Fin n)} {Φ : Parametrix G}
    {W : Set (Fin 2 → EuclideanSpace ℝ (Fin n))} :
    (hG.translate x Φ).IsWithin W ↔ Φ.IsWithin ((fun y j => y j + x) ⁻¹' W) := by
  refine (iff_of_eq (congrArg (· ⊆ W) (distSupport_translateFunctional x Φ.1))).trans ?_
  exact ⟨fun h y hy => h (by simpa using hy), fun h y hy => by simpa using h hy⟩

/-- The propagator of a translated parametrix. -/
theorem propagator_translate (x : EuclideanSpace ℝ (Fin n)) (Φ : Parametrix G)
    {t : Kernel T.bundle 2} (ht : IsSmoothKernel t) :
    propagator (hG.translate x Φ) t = propagator Φ (shiftKernel x t) := by
  have := hG.isAddRightInvariant
  have hQ := (hG.op.of_isTranspose T.isSmoothPositiveDensity
    (formalTranspose G.exists_isTranspose_op).2)
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ =>
    congrArg Φ.1 (hQ.applyAt_shiftKernel 1 i x ht).symm)

/-- **The kernel of a difference of translated propagators.** -/
theorem isPropagatorDifference_translate {x : EuclideanSpace ℝ (Fin n)} {Φ Ψ : Parametrix G}
    {P : Kernel T.bundle 2} (h : IsPropagatorDifference Φ Ψ (shiftKernel x P)) :
    IsPropagatorDifference (hG.translate x Φ) (hG.translate x Ψ) P := by
  have := hG.isAddRightInvariant
  refine ⟨isSmoothKernel_shiftKernel_iff.1 h.1, fun t ht => ?_⟩
  rw [hG.propagator_translate x _ ht.1, hG.propagator_translate x _ ht.1, h.2 _ (ht.shiftKernel x),
    kernelIntegral_shiftKernel, shiftKernel_neg_self]

/-- **The regularised kernel of a translated parametrix.** -/
theorem isRegularisedKernel_translate {x : EuclideanSpace ℝ (Fin n)} {Φ : Parametrix G}
    {K : Kernel T.bundle 2} (h : IsRegularisedKernel Φ (shiftKernel x K)) :
    IsRegularisedKernel (hG.translate x Φ) K := by
  have := hG.isAddRightInvariant
  have hQ := (hG.differential.of_isTranspose T.isSmoothPositiveDensity
    (formalTranspose T.exists_isTranspose_differential).2)
  refine ⟨isSmoothKernel_shiftKernel_iff.1 h.1, fun t ht => ?_⟩
  rw [← shiftKernel_neg_self x K, ← kernelIntegral_shiftKernel, ← h.2 _ (ht.shiftKernel x),
    diagonalIntegral_shiftKernel hG.coevaluation_eq]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [hQ.applyAt_shiftKernel 1 j x ht.1]
  exact hG.propagator_translate x Φ
    ((T.isEllipticComplex.isFieldOperator.isFieldOperator_transpose
      T.isSmoothPositiveDensity).isSmoothKernel_applyAt 1 j ht.1)

end GaugeFixing.IsTranslationInvariant

end BVTheory
