/-
Tests and examples for Lagrangian branes and families of relative pin structures.
-/
import Canon.Geometry.Manifold.Symplectic.LagrangianBrane
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Family
import Mathlib.Topology.Separation.Lemmas

namespace LagrangianBraneSanity

noncomputable section

open Manifold Set ComplementaryLemmas ComplementaryLemmas.LineBrane
open scoped Manifold ContDiff

section Brane

/-- **Example**: the graph of the differential of `log |x (1 - x)|` over the interval from `0` to
`1`. -/
def intervalLagrangian : LagrangianBrane background 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1)) :=
  intervalBrane

/-- An open segment of the zero section is not closed, so it is not a brane. -/
theorem lagrangianBrane_ne_segment (B : LagrangianBrane background
    𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :
    B.toFun ≠ curve fun u => (Real.sigmoid u, 0) := by
  intro h
  have h1 := B.isClosed_range
  rw [h] at h1
  have h2 : (fun x : ℝ => (MicrolocalSheaf.ofPair (x, 0) : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) ⁻¹'
      range (curve fun u => (Real.sigmoid u, 0)) = Ioo 0 1 := by
    rw [← Real.range_sigmoid]
    ext x
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v 0, congrArg Bundle.TotalSpace.proj hv⟩
    · rintro ⟨u, rfl⟩
      refine ⟨EuclideanSpace.single 0 u, ?_⟩
      simp [curve]
  have h3 : IsClosed (Ioo (0 : ℝ) 1) := h2 ▸ h1.preimage
    (MicrolocalSheaf.continuous_ofPair.comp (continuous_id.prodMk continuous_const))
  have h4 := h3.closure_eq
  rw [closure_Ioo zero_ne_one] at h4
  exact lt_irrefl (0 : ℝ) (h4.subset (left_mem_Icc.2 zero_le_one)).1

end Brane

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {b : BraneBackground I M n} {HL : Type*}
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) HL} {L : Type*}
  [TopologicalSpace L] [ChartedSpace HL L] [IsManifold IL ∞ L]

/-- **Example**: the zero section of a cotangent bundle, with the grading `0`. -/
def zeroSection (b : BraneBackground I M n) :
    LagrangianBrane b (I.transContinuousLinearEquiv b.coordinates) M where
  toFun x := ⟨x, 0⟩
  isLagrangianEmbedding := isLagrangianEmbedding_zeroSection b.coordinates
  isClosed_range := isClosed_range_zeroSection
  brane :=
    { grading :=
        { toFun := fun _ => 0
          continuous_toFun := continuous_const
          exp_eq := fun x => by rw [mul_zero, Circle.exp_zero, b.squaredPhase_zeroSection] }
      pin :=
        { b.pin with
          U_subset := b.pin.U_subset
          twisted_cocycle := b.pin.twisted_cocycle } }

/-- A brane has no self-intersections. -/
theorem lagrangianBrane_injective (B : LagrangianBrane b IL L) : Function.Injective B.toFun :=
  B.isLagrangianEmbedding.1.1.injective

/-- The dimension of a brane in `T*M` is that of `M`. -/
theorem lagrangianBrane_finrank (B : LagrangianBrane b IL L) : Module.finrank ℝ E = n := by
  have h := B.isLagrangianEmbedding.2.1
  have h1 : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
      Subspace.dual_finrank_eq
  rw [Module.finrank_prod, h1, finrank_euclideanSpace_fin] at h
  omega

end General

section Pin

attribute [local instance]
  Manifold.instTopologicalSpaceCliffordAlgebraRealForallFinWeightedSumSquaresOfNat_canon

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H L] [IsManifold I 1 L] {M : Type*} [TopologicalSpace M] {w : CechTwoCocycle M}

/-- The constant family of a relative pin structure. -/
def constantFamily (T : Type*) [TopologicalSpace T] {i : L → M} (P : RelativePinStructure I w i) :
    RelativePinFamily I w fun _ : T => i where
  U a := Prod.snd ⁻¹' P.U a.2
  isOpen_U a := (P.isOpen_U a.2).preimage continuous_snd
  mem_U a := P.mem_U a.2
  chart a := P.chart a.2
  U_subset a _ hq := P.U_subset a.2 hq
  frame a q := P.frame a.2 q.2
  continuousOn_frame a := (P.continuousOn_frame a.2).comp continuousOn_snd fun _ hq => hq
  transition a b q := P.transition a.2 b.2 q.2
  continuousOn_transition a b := (P.continuousOn_transition a.2 b.2).comp continuousOn_snd
    fun _ hq => hq
  twistedAd a b q := P.twistedAd a.2 b.2 q.2
  twisted_cocycle a b c q := P.twisted_cocycle a.2 b.2 c.2 q.2

/-- All members of a constant family are equal to the given pin structure. -/
theorem restrict_constantFamily {T : Type*} [TopologicalSpace T] {i : L → M}
    (P : RelativePinStructure I w i) (t : T) : (constantFamily T P).restrict t = P :=
  rfl

/-- **One submanifold**: a family over a point is a relative pin structure. -/
def pointEquiv (i : L → M) :
    RelativePinFamily I w (fun _ : Unit => i) ≃ RelativePinStructure I w i where
  toFun P := P.restrict ()
  invFun P := constantFamily Unit P
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The pin structure does not jump**: at a point where a transition function takes the values `1`
and `-1` only, it takes one of them at all times. -/
theorem relativePinFamily_transition {i : ℝ → L → M} (P : RelativePinFamily I w i) {a b : ℝ × L}
    {y : L} (hU : ∀ t, (t, y) ∈ P.U a ∩ P.U b)
    (h : ∀ t, (P.transition a b (t, y)).val.val = 1 ∨ (P.transition a b (t, y)).val.val = -1)
    (h0 : (P.transition a b (0, y)).val.val = 1) (t : ℝ) :
    (P.transition a b (t, y)).val.val = 1 := by
  by_contra ht
  have h1 : Continuous fun t => (P.transition a b (t, y)).val.val :=
    Units.continuous_val.comp (continuous_subtype_val.comp
      ((P.continuousOn_transition a b).comp_continuous (Continuous.prodMk_left y) hU))
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ
      (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))), f 1 ≠ 0 := by
    by_contra h2
    push Not at h2
    have h3 := (Module.forall_dual_apply_eq_zero_iff ℝ _).1 h2
    exact ht (eq_of_zero_eq_one h3.symm _ _)
  have h2 : Continuous fun t => f (P.transition a b (t, y)).val.val :=
    (IsModuleTopology.continuous_of_linearMap f).comp h1
  have h3 : (range fun t => f (P.transition a b (t, y)).val.val).Subsingleton := by
    refine Set.Countable.isTotallyDisconnected (toFinite {f 1, f (-1)}).countable _ ?_
      (isPreconnected_range h2)
    rintro _ ⟨s, rfl⟩
    exact (h s).imp (congrArg f) (congrArg f)
  have h4 := h3 ⟨t, rfl⟩ ⟨0, rfl⟩
  dsimp only at h4
  rw [(h t).resolve_left ht, h0, map_neg] at h4
  exact hf (by linarith)

end Pin

end

end LagrangianBraneSanity
