import Canon.Lemmas.ComplementaryLemmas.SingularSupport.AnalyticGerm
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The singular support of a sheaf on an affine scheme and the micro-support

Let `aᵢ` be generators of the algebra of functions on an affine scheme `X` over `ℂ`. They embed the
complex points of `X` in `ℂⁿ`, and the singular support of a complex of sheaves `F` on `X(ℂ)` is
given by the micro-support of its direct image: `∑ cᵢ daᵢ(y)` belongs to the former exactly if the
real part of `∑ cᵢ dzᵢ` at `a(y)` belongs to the latter.

## Main results

* `ComplementaryLemmas.isClosedEmbedding_affineMap`
* `ComplementaryLemmas.AllSheaves.mem_singSupp_iff_mem_microSupport`
-/

universe w w' u

open AlgebraicGeometry CategoryTheory Filter MicrolocalSheaf TopologicalSpace Topology
open ComplementaryLemmas.AffineScheme (realCovector realCovector_apply)
open StatementNotions.SchemePoints
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] sectionAlgebra

/-- Whether a supported stalk vanishes depends only on the germ of the open set. -/
theorem supportStalkVanishes_congr {k : Type u} [Ring k] {X : TopCat.{u}}
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] {Ω Ω' : Opens X} {x : X}
    (h : (Ω : Set X) =ᶠ[𝓝 x] (Ω' : Set X))
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :
    SupportStalkVanishes Ω x F ↔ SupportStalkVanishes Ω' x F := by
  obtain ⟨V, hV, hVo, hx⟩ := eventually_nhds_iff.1 h
  let U : Opens X := ⟨V, hVo⟩
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) ((Opens.toTopCat X).obj U))
  have hU : (Opens.map U.inclusion').obj Ω' = (Opens.map U.inclusion').obj Ω :=
    Opens.ext (Set.ext fun z => (hV z.1 z.2).symm.to_iff)
  exact (supportStalkVanishes_derivedInverseImage_iff rfl U.isOpenEmbedding ⟨x, hx⟩ F).symm.trans
    (supportStalkVanishes_derivedInverseImage_iff hU U.isOpenEmbedding ⟨x, hx⟩ F)

variable {X : Over (Spec (.of ℂ))} {n : ℕ}

/-- The map from the complex points of a scheme to `ℂⁿ` given by `n` functions. -/
def affineMap (a : Fin n → Γ(X.left, ⊤)) :
    TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom) ⟶ TopCat.of (Fin n → ℂ) :=
  TopCat.ofHom ⟨globalTuple a, continuous_globalTuple a⟩

variable [IsAffine X.left] {a : Fin n → Γ(X.left, ⊤)} (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
include ha

/-- Generators of the algebra of functions embed the complex points of an affine scheme in `ℂⁿ`. -/
theorem isClosedEmbedding_affineMap : IsClosedEmbedding (affineMap a) := by
  let π : MvPolynomial (Fin n) ℂ →+* Γ(X.left, ⊤) := (MvPolynomial.aeval a).toRingHom
  have hπ : Function.Surjective π := by
    change Function.Surjective (MvPolynomial.aeval (R := ℂ) a)
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, ha]
  let i : Scheme.ComplexPoints (R := ℂ) X.left X.hom ≃ₜ pointsIn (X := X) (K := ℂ) ⊤ :=
    (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr pointsIn_top.symm)
  let j := chart (X := X) (K := ℂ) (isAffineOpen_top X.left) hπ
    (RingHom.ext fun c => (MvPolynomial.aeval a).commutes c)
  have hS : IsClosed {v : Fin n → ℂ | ∀ q ∈ RingHom.ker π, MvPolynomial.eval v q = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun q _ =>
      isClosed_eq (MvPolynomial.continuous_eval q) continuous_const
  convert hS.isClosedEmbedding_subtypeVal.comp (j.isClosedEmbedding.comp i.isClosedEmbedding)
  exact funext fun x => funext fun i => congrArg
    (evalHom (X := X) (K := ℂ) x (U := ⊤) fun _ _ => trivial) (MvPolynomial.aeval_X a i).symm

namespace AllSheaves

variable {e : Type} [Field e] [HasDerivedCategory.{w}
    (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Fin n → ℂ)))]
  {F : Scheme.AllSheaves.{w} e X.left X.hom} {y : RationalPoint X} {c : Fin n → ℂ}

/-- Covectors in the micro-support of the direct image give cotangent vectors in the singular
support. -/
theorem mem_singSupp_of_mem_microSupport
    (h : (⟨globalTuple a y.toComplexPoint, realCovector c⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ)) ∈ microSupport 𝓘(ℝ, Fin n → ℂ)
        ((derivedClosedPushforward e (i := affineMap a)
          (isClosedEmbedding_affineMap ha)).obj F)) :
    (⟨y, ∑ i, c i • differentialAt (a i) y trivial⟩ : CotangentVector X) ∈ singSupp F := by
  have hi : IsClosedEmbedding (affineMap a) := isClosedEmbedding_affineMap ha
  refine ⟨⊤, trivial, n, a, c, rfl, fun W hW ε hε => ?_⟩
  obtain ⟨A, hA, hAW⟩ : W ∈ comap (affineMap a) (𝓝 (affineMap a y.toComplexPoint)) :=
    hi.isInducing.nhds_eq_comap y.toComplexPoint ▸ hW
  obtain ⟨v, φ, O, hφ, hvO, hφv, hvU, hnot⟩ := h _
    ((modelCovectorHomeomorph (Fin n → ℂ)).continuous.continuousAt.preimage_mem_nhds
      (prod_mem_nhds hA (Metric.ball_mem_nhds (realCovector c) hε)))
  by_cases hv : v ∈ Set.range (affineMap a)
  swap
  · exact (hnot (supportStalkVanishes_derivedClosedPushforward_of_notMem hi _ hv F)).elim
  obtain ⟨x, rfl⟩ := hv
  have hφ' : ContDiffOn ℝ 1 φ O := contMDiffOn_iff_contDiffOn.1 hφ
  refine ⟨x, hAW hvU.1, fun _ _ => trivial, φ, _, hφ'.contDiffAt (O.2.mem_nhds hvO), hφv,
    fun z => ?_, ?_, fun h' => hnot ((supportStalkVanishes_derivedClosedPushforward_iff hi _ x F).2
      h')⟩
  · have h₁ := hvU.2
    rw [show (modelCovectorHomeomorph (Fin n → ℂ)
      ⟨affineMap a x, mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) φ (affineMap a x)⟩).2 =
        fderiv ℝ φ (affineMap a x) from mfderiv_eq_fderiv, mem_ball_iff_norm] at h₁
    rw [← realCovector_apply]
    exact ((fderiv ℝ φ (affineMap a x) - realCovector c).le_opNorm z).trans (by gcongr)
  · filter_upwards [(O.2.preimage hi.continuous).mem_nhds hvO] with x' hx'
    exact propext ⟨fun h => ⟨fun _ _ => trivial, h.2⟩, fun ⟨_, h⟩ => ⟨hx', h⟩⟩

/-- Cotangent vectors in the singular support come from covectors in the micro-support of the direct
image. -/
theorem mem_microSupport_of_mem_singSupp
    (h : (⟨y, ∑ i, c i • differentialAt (a i) y trivial⟩ : CotangentVector X) ∈ singSupp F) :
    (⟨globalTuple a y.toComplexPoint, realCovector c⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ)) ∈ microSupport 𝓘(ℝ, Fin n → ℂ)
        ((derivedClosedPushforward e (i := affineMap a)
          (isClosedEmbedding_affineMap ha)).obj F) := by
  have hi : IsClosedEmbedding (affineMap a) := isClosedEmbedding_affineMap ha
  obtain ⟨U, hU, m, f, d, hd, H⟩ := h
  obtain ⟨Ψ, ρ, hΨ, hρ, hρd, hΨf⟩ := y.exists_eventually_eq ha hU f hd
  intro N hN
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
    ((modelCovectorHomeomorph (Fin n → ℂ)).symm.continuous.continuousAt.preimage_mem_nhds
      (x := (globalTuple a y.toComplexPoint, realCovector c)) hN)
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 hB
  let M : ℝ := ‖fderiv ℝ Ψ (globalTuple a y.toComplexPoint)‖ + 1
  have hM : 0 < M := by positivity
  have h₁ : ∀ᶠ v in 𝓝 (globalTuple a y.toComplexPoint), v ∈ A ∧ ContDiffAt ℝ 1 Ψ v ∧
      ContDiffAt ℝ 1 ρ v ∧ ‖fderiv ℝ Ψ v‖ < M ∧ ‖fderiv ℝ ρ v‖ < δ / 2 := by
    refine (eventually_mem_set.2 hA).and ((hΨ.eventually (by simp)).and
      ((hρ.eventually (by simp)).and (Eventually.and ?_ ?_)))
    · exact (hΨ.fderiv_right (m := 0) le_rfl).continuousAt.norm.eventually_lt continuousAt_const
        (lt_add_one _)
    · refine (hρ.fderiv_right (m := 0) le_rfl).continuousAt.norm.eventually_lt continuousAt_const ?_
      rw [hρd.fderiv, norm_zero]
      positivity
  obtain ⟨x, ⟨⟨hxA, hxΨ, hxρ, hxM, hxδ⟩, hxf⟩, hx, φ, Ω, hφ, hφ₀, hφd, hΩ, hnot⟩ :=
    H {x | _ ∧ _} (((continuous_globalTuple a).continuousAt.eventually h₁).and
      (eventually_eventually_nhds.2 (hΨf.and (y.eventually_le hU)))) (δ / (2 * M)) (by positivity)
  let ψ : (Fin n → ℂ) → ℝ := fun v =>
    φ (Ψ v) - realCovector d (Ψ v) + (realCovector c v + (ρ v).re)
  have hψf {x' : Scheme.ComplexPoints (R := ℂ) X.left X.hom} (hx' : ⊤ ≤ x'.1 ⁻¹ᵁ U)
      (h : (∀ hx, evalTuple f x' hx = Ψ (globalTuple a x')) ∧ ρ (globalTuple a x') =
        ∑ j, d j * Ψ (globalTuple a x') j - ∑ i, c i * globalTuple a x' i) :
      ψ (globalTuple a x') = φ (evalTuple f x' hx') := by
    simp only [ψ, h.1, h.2, realCovector_apply, Complex.sub_re]
    ring
  have hx₀ := hxf.self_of_nhds
  rw [hx₀.1.1 hx] at hφ hφd
  have hψ : ContDiffAt ℝ 1 ψ (globalTuple a x) :=
    ((hφ.comp _ hxΨ).sub ((realCovector d).contDiff.contDiffAt.comp _ hxΨ)).add
      ((realCovector c).contDiff.contDiffAt.add (Complex.reCLM.contDiff.contDiffAt.comp _ hxρ))
  obtain ⟨O, hOψ, hO, hxO⟩ := eventually_nhds_iff.1 (hψ.eventually (by simp))
  refine ⟨globalTuple a x, ψ, ⟨O, hO⟩, contMDiffOn_iff_contDiffOn.2 fun v hv =>
    (hOψ v hv).contDiffWithinAt, hxO, (hψf hx hx₀.1).trans hφ₀, ?_, fun h' => hnot ?_⟩
  · have h₂ : fderiv ℝ ψ (globalTuple a x) =
        (fderiv ℝ φ (Ψ (globalTuple a x)) - realCovector d) ∘L fderiv ℝ Ψ (globalTuple a x) +
          (realCovector c + Complex.reCLM ∘L fderiv ℝ ρ (globalTuple a x)) := by
      have hΨ' := (hxΨ.differentiableAt one_ne_zero).hasFDerivAt
      rw [ContinuousLinearMap.sub_comp]
      exact ((((hφ.differentiableAt one_ne_zero).hasFDerivAt.comp _ hΨ').sub
        ((realCovector d).hasFDerivAt.comp _ hΨ')).add ((realCovector c).hasFDerivAt.add
          (Complex.reCLM.hasFDerivAt.comp _
            (hxρ.differentiableAt one_ne_zero).hasFDerivAt))).fderiv
    have h₃ : ‖fderiv ℝ φ (Ψ (globalTuple a x)) - realCovector d‖ ≤ δ / (2 * M) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
        rw [sub_apply, realCovector_apply]
        exact hφd z
    have h₄ : ‖fderiv ℝ ψ (globalTuple a x) - realCovector c‖ < δ := by
      rw [h₂, add_left_comm, add_sub_cancel_left]
      refine ((norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _))).trans_lt ?_
      rw [Complex.reCLM_norm, one_mul]
      refine (add_lt_add_of_le_of_lt (mul_le_mul h₃ hxM.le (norm_nonneg _) (by positivity))
        hxδ).trans_eq ?_
      field_simp
      norm_num
    have h₅ : (⟨globalTuple a x, mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ψ (globalTuple a x)⟩ :
        Manifold.CotangentBundle 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ)) =
          (modelCovectorHomeomorph (Fin n → ℂ)).symm
            (globalTuple a x, fderiv ℝ ψ (globalTuple a x)) :=
      cotangent_ext rfl mfderiv_eq_fderiv
    exact h₅ ▸ hAB ⟨hxA, hδB (mem_ball_iff_norm.2 h₄)⟩
  · refine (supportStalkVanishes_congr ?_ F).1
      ((supportStalkVanishes_derivedClosedPushforward_iff hi _ x F).1 h')
    filter_upwards [hΩ, hxf, (hO.preimage (continuous_globalTuple a)).mem_nhds hxO] with x' h₂ h₃ h₄
    rw [h₂]
    exact propext ⟨fun h => ⟨h₃.2, (hψf h₃.2 h₃.1).symm.trans_lt h.2⟩,
      fun ⟨hx', h⟩ => ⟨h₄, (hψf hx' h₃.1).trans_lt h⟩⟩

/-- Let `aᵢ` be generators of the algebra of functions on an affine scheme over `ℂ`, which embed its
complex points in `ℂⁿ`. The cotangent vector `∑ cᵢ daᵢ(y)` belongs to the singular support of `F`
exactly if the real part of `∑ cᵢ dzᵢ` at `a(y)` belongs to the micro-support of the direct image of
`F`. -/
theorem mem_singSupp_iff_mem_microSupport :
    (⟨y, ∑ i, c i • differentialAt (a i) y trivial⟩ : CotangentVector X) ∈ singSupp F ↔
      (⟨globalTuple a y.toComplexPoint, realCovector c⟩ :
        Manifold.CotangentBundle 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ)) ∈ microSupport 𝓘(ℝ, Fin n → ℂ)
          ((derivedClosedPushforward e (i := affineMap a)
            (isClosedEmbedding_affineMap ha)).obj F) :=
  ⟨mem_microSupport_of_mem_singSupp ha, mem_singSupp_of_mem_microSupport ha⟩

end AllSheaves

end ComplementaryLemmas
