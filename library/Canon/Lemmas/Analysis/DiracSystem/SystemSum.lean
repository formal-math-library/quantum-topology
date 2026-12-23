/-
The direct sum of two first order systems between bundles of sections.
-/
import Canon.Lemmas.Analysis.DiracSystem.OffDiagonal

/-!
# The sum of two systems

Two systems between bundles of sections give a system between the orthogonal sums, with symbol
and term of order zero the block diagonal maps.

## Main results

* `DiracSystem.blockDiagonal A B`: the map `(u, w) ↦ (A u, B w)` of orthogonal sums.
* `DiracSystem.SectionCharts.IsSystem.sum`: the sum of two systems.
-/

open Set Module
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace DiracSystem

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
  {G₁ : Type*} [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
  {G₂ : Type*} [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]

/-- The map `(u, w) ↦ (A u, B w)` between orthogonal sums. -/
def blockDiagonal (A : F₁ →L[ℝ] G₁) (B : F₂ →L[ℝ] G₂) :
    WithLp 2 (F₁ × F₂) →L[ℝ] WithLp 2 (G₁ × G₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ G₁ G₂).symm : G₁ × G₂ →L[ℝ] WithLp 2 (G₁ × G₂)) ∘L
    (ContinuousLinearMap.inl ℝ G₁ G₂ ∘L A ∘L sumFst F₁ F₂ +
      ContinuousLinearMap.inr ℝ G₁ G₂ ∘L B ∘L sumSnd F₁ F₂)

@[simp]
theorem blockDiagonal_apply (A : F₁ →L[ℝ] G₁) (B : F₂ →L[ℝ] G₂) (p : WithLp 2 (F₁ × F₂)) :
    blockDiagonal A B p = WithLp.toLp 2 (A p.fst, B p.snd) := by
  simp [blockDiagonal, ← WithLp.toLp_add]

/-- The block diagonal map depends smoothly on its blocks. -/
theorem contDiffOn_blockDiagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {U : Set E} {A : E → F₁ →L[ℝ] G₁} {B : E → F₂ →L[ℝ] G₂}
    (hA : ContDiffOn ℝ n A U) (hB : ContDiffOn ℝ n B U) :
    ContDiffOn ℝ n (fun y => blockDiagonal (A y) (B y)) U :=
  contDiffOn_const.clm_comp ((contDiffOn_const.clm_comp (hA.clm_comp contDiffOn_const)).add
    (contDiffOn_const.clm_comp (hB.clm_comp contDiffOn_const)))

/-- The inner product of two values of block diagonal maps. -/
theorem inner_blockDiagonal (A A' : F₁ →L[ℝ] G₁) (B B' : F₂ →L[ℝ] G₂)
    (p q : WithLp 2 (F₁ × F₂)) :
    ⟪blockDiagonal A B p, blockDiagonal A' B' q⟫ = ⟪A p.fst, A' q.fst⟫ + ⟪B p.snd, B' q.snd⟫ := by
  simp

namespace SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  {W₁ : M → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [I.Boundaryless]
  {X₁ : SectionCharts I M V₁ F₁} {X₂ : SectionCharts I M V₂ F₂}
  {Y₁ : SectionCharts I M W₁ G₁} {Y₂ : SectionCharts I M W₂ G₂}
  {ι : Type*} [Fintype ι] {v : ι → E}

/-- **The sum of two systems is a system.** -/
theorem IsSystem.sum {L₁ : X₁.sections →ₗ[ℝ] Y₁.sections} {a₁ : M → ι → E → F₁ →L[ℝ] G₁}
    {b₁ : M → E → F₁ →L[ℝ] G₁} (h₁ : X₁.IsSystem Y₁ v L₁ a₁ b₁)
    {L₂ : X₂.sections →ₗ[ℝ] Y₂.sections} {a₂ : M → ι → E → F₂ →L[ℝ] G₂}
    {b₂ : M → E → F₂ →L[ℝ] G₂} (h₂ : X₂.IsSystem Y₂ v L₂ a₂ b₂) :
    (X₁.prod X₂).IsSystem (Y₁.prod Y₂) v
      (Y₁.pairSection Y₂ ∘ₗ (L₁ ∘ₗ X₁.fstSection X₂).prod (L₂ ∘ₗ X₁.sndSection X₂))
      (fun c i y => blockDiagonal (a₁ c i y) (a₂ c i y))
      (fun c y => blockDiagonal (b₁ c y) (b₂ c y)) := by
  refine ⟨fun c i => contDiffOn_blockDiagonal (h₁.contDiffOn_symbol c i) (h₂.contDiffOn_symbol c i),
    fun c => contDiffOn_blockDiagonal (h₁.contDiffOn_zeroOrder c) (h₂.contDiffOn_zeroOrder c),
    fun c p y hy => ?_⟩
  have hd := ((p.2.2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hy)).differentiableAt
    (by simp)
  have d1 : HasFDerivAt (X₁.reading c (X₁.fstSection X₂ p).1)
      (sumFst F₁ F₂ ∘L fderiv ℝ ((X₁.prod X₂).reading c p.1) y) y :=
    (sumFst F₁ F₂).hasFDerivAt.comp y hd.hasFDerivAt
  have d2 : HasFDerivAt (X₂.reading c (X₁.sndSection X₂ p).1)
      (sumSnd F₁ F₂ ∘L fderiv ℝ ((X₁.prod X₂).reading c p.1) y) y :=
    (sumSnd F₁ F₂).hasFDerivAt.comp y hd.hasFDerivAt
  show WithLp.toLp 2 (Y₁.reading c (L₁ (X₁.fstSection X₂ p)).1 y,
    Y₂.reading c (L₂ (X₁.sndSection X₂ p)).1 y) = _
  rw [h₁.read_apply c _ y hy, h₂.read_apply c _ y hy]
  refine (WithLp.linearEquiv 2 ℝ (G₁ × G₂)).injective (Prod.ext ?_ ?_) <;>
    simp [systemApply, d1.fderiv, d2.fderiv, WithLp.ofLp_sum, Prod.fst_sum, Prod.snd_sum] <;> rfl

end SectionCharts

end DiracSystem

end
