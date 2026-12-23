/-
A point of the line as a submanifold with defining functions.
-/
import Canon.Geometry.Manifold.Analytic.StandardSheaf
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.Levels
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.Line
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# A point of the line as a submanifold with defining functions

The origin is a submanifold of the line, of dimension `0`. Its boundary is empty, with the defining
function `1`, and `x²` is a defining function of its closure. We determine its small levels: for the
stratification by the origin all levels `κ` of `x²` are small, and for the stratification given by a
tube `{x² < κ₁}` the levels below `κ₁`.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Line

/-- The inclusion of the origin is a smooth embedding of a manifold of dimension `0`. -/
theorem isSubmanifold_origin :
    ∃ (F G : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : TopologicalSpace G) (J : ModelWithCorners ℝ F G) (_ : J.Boundaryless)
      (_ : ChartedSpace G ({0} : Set ℝ)) (_ : IsManifold J ∞ ({0} : Set ℝ)),
        IsSmoothEmbedding J 𝓘(ℝ, ℝ) ∞ (Subtype.val : ({0} : Set ℝ) → ℝ) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ({0} : Set ℝ) := ChartedSpace.ofDiscreteTopology
  have hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ ({0} : Set ℝ) :=
    IsManifold.of_discreteTopology ∞
  refine ⟨EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance,
    inferInstance, inferInstance, 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), inferInstance, inferInstance,
    hM, isSmoothEmbedding_of_injective_mfderiv (by simp) contMDiff_of_discreteTopology
      Subtype.val_injective fun x v w _ => ?_⟩
  exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w

/-- The origin of the line with the defining functions `1` of its boundary and `x²` of its closure,
for a set system with all subsets of the line and of the plane. -/
def origin (S : AnalyticManifoldSetSystem.{0}) (h₁ : ∀ A, A ∈ S 𝓘(ℝ, ℝ) ℝ)
    (h₂ : ∀ A, A ∈ S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ)) :
    SubmanifoldWithDefiningFunctions S 𝓘(ℝ, ℝ) ℝ where
  carrier := {0}
  isSubmanifold := isSubmanifold_origin
  mem_sets := h₁ _
  boundaryDefiningFunction _ := 1
  closureDefiningFunction x := x ^ 2
  isDefiningFunction_boundary := ⟨fun _ => zero_le_one, by simp⟩
  isDefiningFunction_closure := ⟨sq_nonneg, by ext x; simp⟩
  continuous_boundaryDefiningFunction := continuous_const
  continuous_closureDefiningFunction := continuous_pow 2
  contMDiffOn_boundaryDefiningFunction := contMDiffOn_const
  contMDiffOn_closureDefiningFunction := (contDiff_id.pow 2).contMDiff.contMDiffOn
  graph_boundaryDefiningFunction_mem_sets := h₂ _
  graph_closureDefiningFunction_mem_sets := h₂ _

/-- The only critical point of `x²` is `0`. -/
theorem eq_zero_of_mfderiv_sq {x : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => y ^ 2) x = 0) : x = 0 := by
  have h1 : fderiv ℝ (fun y : ℝ => y ^ 2) x = 0 := mfderiv_eq_fderiv.symm.trans h
  rw [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv] at h1
  simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1

/-- For the stratification by the origin all levels of `x²` are small. -/
theorem areSmallLevels_origin {η κ : ℝ} (hη : η ∈ Ioo 0 1) (hκ : 0 < κ) :
    AreSmallLevels 𝓘(ℝ, ℝ) (conormal 0) (fun _ => 1) (fun x => x ^ 2) η κ :=
  areSmallLevels_one hη ⟨hκ, lt_add_one κ⟩ fun x hx h => by
    have h0 : x = 0 := (eq_or_mfderiv_eq_zero hx).elim id eq_zero_of_mfderiv_sq
    simp [h0] at h

/-- The pieces into which a tube `{x² < κ₁}` around the origin divides the line. The pieces of the
boundary that belong to `m = 1` are empty. -/
def tubePieces (η₁ κ₁ : ℝ) : Fin 5 → Set ℝ :=
  ![{x | η₁ < 1 ∧ x ^ 2 < κ₁}, {x | 1 = η₁ ∧ x ^ 2 < κ₁}, {x | η₁ < 1 ∧ x ^ 2 = κ₁},
    {x | 1 = η₁ ∧ x ^ 2 = κ₁}, (closure {x | η₁ < 1 ∧ x ^ 2 < κ₁})ᶜ]

/-- For the stratification given by a tube `{x² < κ₁}`, the levels of `x²` below `κ₁` are small. -/
theorem areSmallLevels_origin_iff {η₁ κ₁ η κ : ℝ} (hη₁ : η₁ < 1) (hκ₁ : 0 < κ₁) :
    AreSmallLevels 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ) (tubePieces η₁ κ₁)) (fun _ => 1)
      (fun x => x ^ 2) η κ ↔ η ∈ Ioo 0 1 ∧ κ ∈ Ioo 0 κ₁ := by
  refine ⟨?_, fun ⟨hη, hκ⟩ => areSmallLevels_one hη hκ fun x hx h => ?_⟩
  · refine fun h => ⟨⟨h.pos.1, h.lt_one ⟨0, isStratifiedCriticalPoint (α := 0) ⟨hη₁, ?_⟩
      mdifferentiableAt_const mfderiv_const⟩⟩, h.pos.2, ?_⟩
    · simpa using hκ₁
    · by_contra! hκ
      refine (h.mono hκ₁ hκ).isStratifiedRegularValue.2 ⟨√κ₁, isStratifiedCriticalPoint_of_isolated
        (α := 2) (differentiable_pow 2).differentiableAt ⟨hη₁, Real.sq_sqrt hκ₁.le⟩ ⟨Ioi 0,
          Ioi_mem_nhds (Real.sqrt_pos.2 hκ₁), fun y hy => ?_⟩, Real.sq_sqrt hκ₁.le⟩
      exact (Real.sqrt_eq_iff_mul_self_eq_of_pos hy.1).2 ((sq y).symm.trans hy.2.2) |>.symm
  · obtain ⟨α, hα, h0⟩ := exists_mem_of_isStratifiedCriticalPoint hx
    have hO : IsOpen {x : ℝ | η₁ < 1 ∧ x ^ 2 < κ₁} :=
      isOpen_const.inter (isOpen_lt (continuous_pow 2) continuous_const)
    have hx0 : x ≠ 0 := fun h' => by simp [h'] at h
    fin_cases α
    · exact hx0 (eq_zero_of_mfderiv_sq (h0 (hO.mem_nhds hα)))
    · exact hη₁.ne' hα.1
    · exact h.2.ne hα.2
    · exact h.2.ne hα.2
    · exact hx0 (eq_zero_of_mfderiv_sq (h0 (isClosed_closure.isOpen_compl.mem_nhds hα)))

end ComplementaryLemmas.Line
