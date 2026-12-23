/-
The operators that orient critical points with another multiple of the complex structure.
-/
import Canon.Lemmas.ComplementaryLemmas.MonopoleFloer.Reference.Signs
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingTrajectories
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap

/-!
# Another multiple of the complex structure

The official operators that orient critical points are, early on, the complex linear part of the
extended operator plus the complex structure `J`.  Here `J` is replaced by a multiple `κ J`.  For
`κ = 0` it is left out.

## Main definition

* `ComplementaryLemmas.MonopoleReference.multipleHessian he u q κ`: the operators.

## Main results

* `ComplementaryLemmas.MonopoleReference.exists_areTerms_trajectory`,
  `ComplementaryLemmas.MonopoleReference.exists_areTerms_point`: their terms of order zero.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace ComplementaryLemmas.MonopoleReference

section Definition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- The operator `(1 - s/2) K - (s/2) J K J + κ s J`: it is `K` for `s = 0` and the complex linear
part of `K` plus `κ J` for `s = 1`. -/
def multipleHessian (κ s : ℝ) (c : BlownUp Y) (x : Extended Y) : Extended Y :=
  (1 - s / 2) • extendedHessian he u q c x -
    (s / 2) • extendedI he u (extendedHessian he u q c (extendedI he u x)) +
    (κ * s) • extendedI he u x

variable {he u q}

theorem multipleHessian_eq (κ s : ℝ) (c : BlownUp Y) (x : Extended Y) :
    multipleHessian he u q κ s c x =
      deformedHessian he u q s c x + ((κ - 1) * s) • extendedI he u x := by
  rw [multipleHessian, deformedHessian]
  module

/-- The multiple does not matter for the parameter zero. -/
theorem multipleHessian_zero (κ : ℝ) :
    multipleHessian he u q κ 0 = deformedHessian he u q 0 :=
  funext fun c => funext fun x => by simp [multipleHessian_eq]

/-- The official operators have the multiple one. -/
theorem multipleHessian_one : multipleHessian he u q 1 = deformedHessian he u q :=
  funext fun s => funext fun c => funext fun x => by simp [multipleHessian_eq]

end Definition

section Structure

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  (hT : SolvableOperator (freeOperator (he := he) hn))

include hu hu0

/-- The complex structure is a constant term of order zero. -/
private theorem exists_structureTerm :
    ∃ J : End ℝ (FrameFields he SpinorPair), (fun _ => J) ∈ convergingTerms hT ∧
      ∀ v : FrameFields he SpinorPair,
        extendedSection (extendedI he u (extendedSection.symm ⇑v)) = ⇑(J v) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨J, hJ, -, -, h⟩ := exists_extendedI_eq hu hu0 hn hT
  exact ⟨J, const_mem_convergingTerms hJ, fun v => h _ v (extendedSection.apply_symm_apply _)⟩

/-- The operators of a single point. -/
private theorem exists_haveOperators_point [ConnectedSpace Y]
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q) {c : BlownUp Y}
    (hc : IsConfiguration e c) (s : ℝ) :
    ∃ K ∈ convergingTerms hT, HaveOperators q (fun _ => c) hn s K := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h := exists_haveOperators_of_isConvergingFamily (hT := hT) hu hu0 hq (fun _ => hc)
    (fun n => .const _) (.const _)
  exact h s

end Structure

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {γ : EReal → BlownUp D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}

/-- The terms with another multiple of the complex structure. -/
private theorem exists_areTerms (h₀ : HaveOperators D.perturbation γ hn 0 K)
    (h₁ : HaveOperators D.perturbation γ hn 1 N) (hK : K ∈ convergingTerms hT)
    (hN : N ∈ convergingTerms hT) (κ : ℝ) : ∃ N k B,
      AreTerms hT (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) γ K N k B := by
  obtain ⟨J, hJ, hJv⟩ := exists_structureTerm D.contMDiff_field D.field_ne_zero hT
  obtain ⟨k, B, hB, hB'⟩ := exists_isSquareTerm hK
    (add_mem hN ((convergingTerms hT).smul_mem hJ (κ - 1))) isConverging_switchTime
  refine ⟨_, k, B, fun s a v => ?_, hB, hB'⟩
  rw [multipleHessian_eq, map_add, map_smul, h₀.deform h₁, hJv]
  simp only [FrameFields.coe_sub, FrameFields.coe_add, FrameFields.coe_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, Pi.add_apply, Pi.smul_apply]
  module

/-- **Another multiple of the complex structure** keeps the early operators complex linear. -/
private theorem isComplexLinear_multipleHessian (h : HaveOperators D.perturbation γ hn 0 K)
    (κ : ℝ) :
    IsComplexLinear (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) γ := by
  intro a v
  have h1 : deformedHessian D.isLocalFrameOn D.field D.perturbation 0 (γ a)
      (-extendedSection.symm ⇑v) =
        -deformedHessian D.isLocalFrameOn D.field D.perturbation 0 (γ a)
          (extendedSection.symm ⇑v) :=
    extendedSection.injective <| by
      have h1 := h a ((-1 : ℝ) • v)
      rw [FrameFields.coe_smul, map_smul, neg_one_smul, map_smul, map_smul, ← smul_sub,
        FrameFields.coe_smul, ← h, neg_one_smul] at h1
      rw [h1, map_neg]
  have hJ := isLinearMap_extendedI (he := D.isLocalFrameOn) (u := D.field)
  rw [multipleHessian_eq, multipleHessian_eq, deformedHessian_one_extendedI D.field_ne_zero h1,
    hJ.map_add, hJ.map_smul]

/-- **The terms at a single point.** -/
theorem exists_areTerms_point (hT : SolvableOperator (freeOperator hn)) {c : BlownUp D.Slice}
    (hc : IsConfiguration D.frame c) (κ : ℝ) :
    IsComplexLinear (multipleHessian D.isLocalFrameOn D.field D.perturbation κ) (fun _ => c) ∧
      ∃ K N k B, AreTerms hT (multipleHessian D.isLocalFrameOn D.field D.perturbation κ)
        (fun _ => c) K N k B := by
  obtain ⟨K, hK, h₀⟩ :=
    exists_haveOperators_point D.contMDiff_field D.field_ne_zero hT D.isTame hc 0
  obtain ⟨N, hN, h₁⟩ :=
    exists_haveOperators_point D.contMDiff_field D.field_ne_zero hT D.isTame hc 1
  exact ⟨isComplexLinear_multipleHessian h₀ κ, K, exists_areTerms h₀ h₁ hK hN κ⟩

/-- **The terms along a trajectory** between non-degenerate critical points.  The late limit has no
imaginary eigenvalue. -/
theorem exists_areTerms_trajectory (hT : SolvableOperator (freeOperator hn))
    {a b : CriticalClass D.isLocalFrameOn D.field D.perturbation} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ) {c c' : BlownUp D.Slice}
    (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c)
    (hc' : MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation c')
    (h₀ : TendsToPoint D.frame atBot γ c) (h₁ : TendsToPoint D.frame atTop γ c') (κ : ℝ) :
    IsComplexLinear (multipleHessian D.isLocalFrameOn D.field D.perturbation κ)
        (fun a => EReal.rec c γ c' a) ∧
      ∃ K N k B, AreTerms hT (multipleHessian D.isLocalFrameOn D.field D.perturbation κ)
        (fun a => EReal.rec c γ c' a) K N k B ∧
        ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0 := by
  obtain ⟨K, hK, h₂⟩ := exists_mem_convergingTerms_haveOperators D.contMDiff_field D.field_ne_zero
    D.isTame hT hγ hc hc'.1 h₀ h₁ 0
  obtain ⟨N, hN, h₃⟩ := exists_mem_convergingTerms_haveOperators D.contMDiff_field D.field_ne_zero
    D.isTame hT hγ hc hc'.1 h₀ h₁ 1
  obtain ⟨N, k, B, h⟩ := exists_areTerms h₂ h₃ hK hN κ
  refine ⟨isComplexLinear_multipleHessian h₂ κ, K, N, k, B, h, fun τ x y =>
    eq_zero_of_isWeakEigenvector D.contMDiff_field D.field_ne_zero D.isTame hc' (h₂ ⊤)
      fun v w => ?_⟩
  have h1 : B (⊤, ⊤) v = K ⊤ v := (h.isSquareTerm.apply_coe ⊤ ⊤ v).trans (by
    rw [show switchTime ⊤ = 0 from rfl, zero_smul, add_zero])
  rw [← Completion.inner_coe, ← h1, ← ContinuousLinearMap.adjoint_inner_right, h.adjoint_apply,
    Completion.inner_coe]

end ComplementaryLemmas.MonopoleReference
