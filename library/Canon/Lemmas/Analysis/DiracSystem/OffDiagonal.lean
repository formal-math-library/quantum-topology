/-
The symmetric operator made from a system between two bundles and its formal adjoint.
-/
import Canon.Lemmas.Analysis.DiracSystem.AdjointReadings
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The off-diagonal operator of a system

The sections of two metric bundles with the same density form the sections of their orthogonal
sum. A system `L` between them gives there the symmetric operator `T = [[0, L*], [L, 0]]`; when the
ranks agree and the symbol of `L` is conformal for a positive definite matrix, `T` is of Dirac
type.

## Main results

* `DiracSystem.SectionCharts.prod`: the orthogonal sum.
* `DiracSystem.SectionCharts.offDiagonalOperator`: the operator `T`.
* `DiracSystem.SectionCharts.isDirac_offDiagonalOperator`: it is of Dirac type.
* `DiracSystem.SectionCharts.isSymmetric_fstGrading`: the grading is symmetric.
-/

open MeasureTheory Filter Topology Set Module Function
open scoped RealInnerProductSpace ContDiff Manifold
open ContinuousLinearMap (adjoint)

noncomputable section

namespace DiracSystem

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

variable (F₁ F₂) in
/-- The first component of the orthogonal sum. -/
abbrev sumFst : WithLp 2 (F₁ × F₂) →L[ℝ] F₁ := WithLp.fstL 2 ℝ F₁ F₂

variable (F₁ F₂) in
/-- The second component of the orthogonal sum. -/
abbrev sumSnd : WithLp 2 (F₁ × F₂) →L[ℝ] F₂ := WithLp.sndL 2 ℝ F₁ F₂

/-- The operator `(u, w) ↦ (B w, A u)` of the orthogonal sum. -/
def offDiagonal (A : F₁ →L[ℝ] F₂) (B : F₂ →L[ℝ] F₁) :
    WithLp 2 (F₁ × F₂) →L[ℝ] WithLp 2 (F₁ × F₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm : F₁ × F₂ →L[ℝ] WithLp 2 (F₁ × F₂)) ∘L
    (ContinuousLinearMap.inl ℝ F₁ F₂ ∘L B ∘L sumSnd F₁ F₂ +
      ContinuousLinearMap.inr ℝ F₁ F₂ ∘L A ∘L sumFst F₁ F₂)

@[simp]
theorem offDiagonal_apply (A : F₁ →L[ℝ] F₂) (B : F₂ →L[ℝ] F₁) (p : WithLp 2 (F₁ × F₂)) :
    offDiagonal A B p = WithLp.toLp 2 (B p.snd, A p.fst) := by
  simp [offDiagonal, ← WithLp.toLp_add]

/-- The off-diagonal operator depends smoothly on its entries. -/
theorem contDiffOn_offDiagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {U : Set E} {A : E → F₁ →L[ℝ] F₂} {B : E → F₂ →L[ℝ] F₁}
    (hA : ContDiffOn ℝ n A U) (hB : ContDiffOn ℝ n B U) :
    ContDiffOn ℝ n (fun y => offDiagonal (A y) (B y)) U :=
  contDiffOn_const.clm_comp ((contDiffOn_const.clm_comp (hB.clm_comp contDiffOn_const)).add
    (contDiffOn_const.clm_comp (hA.clm_comp contDiffOn_const)))

namespace SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W₁ : M → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  (X₁ : SectionCharts I M W₁ F₁) (X₂ : SectionCharts I M W₂ F₂)

/-- The orthogonal sum of two bundles, with the density of the first. -/
def prod : SectionCharts I M (fun x => W₁ x × W₂ x) (WithLp 2 (F₁ × F₂)) where
  fibre x := (X₁.fibre x).prod (X₂.fibre x)
  coord c x := (WithLp.linearEquiv 2 ℝ (F₁ × F₂)).symm.toLinearMap ∘ₗ
    (X₁.coord c x).prodMap (X₂.coord c x)
  vector c x := (X₁.vector c x).prodMap (X₂.vector c x) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (F₁ × F₂)).toLinearMap
  vector_mem c x hx p :=
    ⟨X₁.vector_mem c x hx _, X₂.vector_mem c x hx _⟩
  coord_vector c x hx p := by
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, X₁.coord_vector c x hx,
      X₂.coord_vector c x hx]
    exact (WithLp.linearEquiv 2 ℝ (F₁ × F₂)).symm_apply_apply p
  vector_coord c x hx w hw := by
    simp [X₁.vector_coord c x hx _ hw.1, X₂.vector_coord c x hx _ hw.2]
  inner_coord c d x hc hd w hw w' hw' := by
    simp [X₁.inner_coord c d x hc hd _ hw.1 _ hw'.1, X₂.inner_coord c d x hc hd _ hw.2 _ hw'.2]
  contDiffOn_transition c d f O hO hOd hf :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.contDiff.comp_contDiffOn
      ((X₁.contDiffOn_transition c d _ O hO hOd ((sumFst F₁ F₂).contDiff.comp_contDiffOn hf)).prodMk
        (X₂.contDiffOn_transition c d _ O hO hOd ((sumSnd F₁ F₂).contDiff.comp_contDiffOn hf))))
  density := X₁.density
  contDiffOn_density := X₁.contDiffOn_density
  density_pos := X₁.density_pos

/-- The reading of a section of the orthogonal sum. -/
theorem reading_prod (c : M) (p : ∀ x, W₁ x × W₂ x) :
    (X₁.prod X₂).reading c p = fun y =>
      WithLp.toLp 2 (X₁.reading c (fun x => (p x).1) y, X₂.reading c (fun x => (p x).2) y) :=
  rfl

/-- The first component of a section of the orthogonal sum. -/
def fstSection : (X₁.prod X₂).sections →ₗ[ℝ] X₁.sections where
  toFun p := ⟨fun x => (p.1 x).1, fun x => (p.2.1 x).1, fun c =>
    (sumFst F₁ F₂).contDiff.comp_contDiffOn (p.2.2 c)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second component of a section of the orthogonal sum. -/
def sndSection : (X₁.prod X₂).sections →ₗ[ℝ] X₂.sections where
  toFun p := ⟨fun x => (p.1 x).2, fun x => (p.2.1 x).2, fun c =>
    (sumSnd F₁ F₂).contDiff.comp_contDiffOn (p.2.2 c)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A pair of sections as a section of the orthogonal sum. -/
def pairSection : X₁.sections × X₂.sections →ₗ[ℝ] (X₁.prod X₂).sections where
  toFun q := ⟨fun x => (q.1.1 x, q.2.1 x), fun x => ⟨q.1.2.1 x, q.2.2.1 x⟩, fun c =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.contDiff.comp_contDiffOn
      ((q.1.2.2 c).prodMk (q.2.2.2 c))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem fstSection_pairSection (q : X₁.sections × X₂.sections) :
    X₁.fstSection X₂ (X₁.pairSection X₂ q) = q.1 := rfl

@[simp]
theorem sndSection_pairSection (q : X₁.sections × X₂.sections) :
    X₁.sndSection X₂ (X₁.pairSection X₂ q) = q.2 := rfl

@[simp]
theorem pairSection_fstSection_sndSection (p : (X₁.prod X₂).sections) :
    X₁.pairSection X₂ (X₁.fstSection X₂ p, X₁.sndSection X₂ p) = p := rfl

/-- The projection to the sections of the first bundle. -/
def fstGrading : End ℝ (X₁.prod X₂).sections :=
  X₁.pairSection X₂ ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ X₁.fstSection X₂

variable [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
  {ι : Type*} [Fintype ι] {v : ι → E} {L : X₁.sections →ₗ[ℝ] X₂.sections}
  {a : M → ι → E → F₁ →L[ℝ] F₂} {b : M → E → F₁ →L[ℝ] F₂}
  [CompleteSpace F₁] [CompleteSpace F₂]

/-- The operator `(p, q) ↦ (L* q, L p)` of a system `L`. -/
def offDiagonalOperator (h : X₁.IsSystem X₂ v L a b) : End ℝ (X₁.prod X₂).sections :=
  X₁.pairSection X₂ ∘ₗ
    (X₁.formalAdjoint X₂ h ∘ₗ X₁.sndSection X₂).prod (L ∘ₗ X₁.fstSection X₂)

/-- The off-diagonal operator anticommutes with the grading. -/
theorem fstGrading_offDiagonalOperator (h : X₁.IsSystem X₂ v L a b) :
    X₁.fstGrading X₂ * X₁.offDiagonalOperator X₂ h =
      X₁.offDiagonalOperator X₂ h * (1 - X₁.fstGrading X₂) := by
  refine LinearMap.ext fun p => ?_
  obtain ⟨⟨p, q⟩, rfl⟩ : ∃ r, X₁.pairSection X₂ r = p :=
    ⟨_, X₁.pairSection_fstSection_sndSection X₂ p⟩
  simp [fstGrading, offDiagonalOperator]

/-- The symbol of the off-diagonal operator. -/
def offDiagonalSymbol (a : M → ι → E → F₁ →L[ℝ] F₂) (c : M) (i : ι) (y : E) :
    WithLp 2 (F₁ × F₂) →L[ℝ] WithLp 2 (F₁ × F₂) :=
  offDiagonal (a c i y) (adjointSymbol a c i y)

/-- The term of order zero of the off-diagonal operator. -/
def offDiagonalZero (v : ι → E) (a : M → ι → E → F₁ →L[ℝ] F₂) (b : M → E → F₁ →L[ℝ] F₂) (c : M)
    (y : E) : WithLp 2 (F₁ × F₂) →L[ℝ] WithLp 2 (F₁ × F₂) :=
  offDiagonal (b c y) (X₁.adjointZero v a b c y)

/-- The reading of the off-diagonal operator. -/
theorem reading_offDiagonalOperator (hden : X₂.density = X₁.density)
    (h : X₁.IsSystem X₂ v L a b) (c : M) (p : (X₁.prod X₂).sections) {y : E}
    (hy : y ∈ (extChartAt I c).target) :
    (X₁.prod X₂).reading c (X₁.offDiagonalOperator X₂ h p).1 y =
      systemApply v (offDiagonalSymbol a c) (X₁.offDiagonalZero v a b c)
        ((X₁.prod X₂).reading c p.1) y := by
  have hd := ((p.2.2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hy)).differentiableAt
    (by simp)
  have h1 : HasFDerivAt (X₁.reading c (X₁.fstSection X₂ p).1)
      (sumFst F₁ F₂ ∘L fderiv ℝ ((X₁.prod X₂).reading c p.1) y) y :=
    (sumFst F₁ F₂).hasFDerivAt.comp y hd.hasFDerivAt
  have h2 : HasFDerivAt (X₂.reading c (X₁.sndSection X₂ p).1)
      (sumSnd F₁ F₂ ∘L fderiv ℝ ((X₁.prod X₂).reading c p.1) y) y :=
    (sumSnd F₁ F₂).hasFDerivAt.comp y hd.hasFDerivAt
  have e1 := (X₁.isSystem_formalAdjoint X₂ hden h).read_apply c (X₁.sndSection X₂ p) y hy
  have e2 := h.read_apply c (X₁.fstSection X₂ p) y hy
  show WithLp.toLp 2 (X₁.reading c (X₁.formalAdjoint X₂ h (X₁.sndSection X₂ p)).1 y,
    X₂.reading c (L (X₁.fstSection X₂ p)).1 y) = _
  rw [e1, e2]
  refine (WithLp.linearEquiv 2 ℝ (F₁ × F₂)).injective (Prod.ext ?_ ?_) <;>
    simp [systemApply, h1.fderiv, h2.fderiv, offDiagonalSymbol, offDiagonalZero, WithLp.ofLp_sum,
      Prod.fst_sum, Prod.snd_sum] <;> rfl

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [CompleteSpace F₁] [CompleteSpace F₂] [I.Boundaryless] in
/-- The inner product of the orthogonal sum. -/
theorem sectionInner_prod (hden : X₂.density = X₁.density) (p q : (X₁.prod X₂).sections) :
    (X₁.prod X₂).sectionInner μ p.1 q.1 =
      X₁.sectionInner μ (X₁.fstSection X₂ p).1 (X₁.fstSection X₂ q).1 +
        X₂.sectionInner μ (X₁.sndSection X₂ p).1 (X₁.sndSection X₂ q).1 := by
  simp only [sectionInner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Manifold.chartIntegral, Manifold.chartIntegral, Manifold.chartIntegral, ← integral_add
    (X₁.integrableOn_innerDensity μ _ _ c ((Manifold.chartPartition I M).1 c).contMDiff.continuous
      (tsupport_chartPartition c))
    (X₂.integrableOn_innerDensity μ _ _ c ((Manifold.chartPartition I M).1 c).contMDiff.continuous
      (tsupport_chartPartition c))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [innerDensity, hden, ← smul_add, ← mul_add]
  rfl

omit [CompleteSpace F₁] [CompleteSpace F₂] in
/-- The grading is symmetric. -/
theorem isSymmetric_fstGrading (hden : X₂.density = X₁.density) :
    letI := (X₁.prod X₂).normedAddCommGroup μ
    letI := (X₁.prod X₂).innerProductSpace μ
    LinearMap.IsSymmetric (X₁.fstGrading X₂ : End ℝ (X₁.prod X₂).SmoothSection) := by
  intro p q
  show (X₁.prod X₂).sectionInner μ (X₁.fstGrading X₂ p).1 q.1 =
    (X₁.prod X₂).sectionInner μ p.1 (X₁.fstGrading X₂ q).1
  rw [X₁.sectionInner_prod X₂ μ hden, X₁.sectionInner_prod X₂ μ hden]
  let _ := X₂.normedAddCommGroup μ
  let _ := X₂.innerProductSpace μ
  simp only [fstGrading, LinearMap.comp_apply, fstSection_pairSection, sndSection_pairSection,
    LinearMap.inl_apply]
  refine congrArg _ ?_
  show ⟪(0 : X₂.SmoothSection), (X₁.sndSection X₂ q : X₂.SmoothSection)⟫ =
    ⟪(X₁.sndSection X₂ p : X₂.SmoothSection), (0 : X₂.SmoothSection)⟫
  rw [inner_zero_left, inner_zero_right]

/-- The off-diagonal operator is symmetric. -/
theorem sectionInner_offDiagonalOperator (hden : X₂.density = X₁.density)
    (h : X₁.IsSystem X₂ v L a b) (p q : (X₁.prod X₂).sections) :
    (X₁.prod X₂).sectionInner μ (X₁.offDiagonalOperator X₂ h p).1 q.1 =
      (X₁.prod X₂).sectionInner μ p.1 (X₁.offDiagonalOperator X₂ h q).1 := by
  let _ := X₁.normedAddCommGroup μ
  let _ := X₁.innerProductSpace μ
  let _ := X₂.normedAddCommGroup μ
  let _ := X₂.innerProductSpace μ
  rw [X₁.sectionInner_prod X₂ μ hden, X₁.sectionInner_prod X₂ μ hden]
  set p₁ : X₁.SmoothSection := X₁.fstSection X₂ p
  set p₂ : X₂.SmoothSection := X₁.sndSection X₂ p
  set q₁ : X₁.SmoothSection := X₁.fstSection X₂ q
  set q₂ : X₂.SmoothSection := X₁.sndSection X₂ q
  show ⟪(X₁.formalAdjoint X₂ h p₂ : X₁.SmoothSection), q₁⟫ + ⟪(L p₁ : X₂.SmoothSection), q₂⟫ =
    ⟪p₁, (X₁.formalAdjoint X₂ h q₂ : X₁.SmoothSection)⟫ + ⟪p₂, (L q₁ : X₂.SmoothSection)⟫
  have h1 : ∀ (r : X₁.SmoothSection) (s : X₂.SmoothSection),
      ⟪(L r : X₂.SmoothSection), s⟫ = ⟪r, (X₁.formalAdjoint X₂ h s : X₁.SmoothSection)⟫ :=
    X₁.sectionInner_formalAdjoint X₂ μ hden h
  rw [h1, ← real_inner_comm p₂ (L q₁ : X₂.SmoothSection), h1,
    real_inner_comm q₁ (X₁.formalAdjoint X₂ h p₂ : X₁.SmoothSection), add_comm]

/-- If the ranks agree and the symbol of the system is conformal for a positive definite matrix,
the off-diagonal operator is of Dirac type. -/
theorem isDirac_offDiagonalOperator [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
    (hd : finrank ℝ F₁ = finrank ℝ F₂) (hden : X₂.density = X₁.density)
    (h : X₁.IsSystem X₂ v L a b) {g : M → ι → ι → E → ℝ}
    (hg : ∀ c i j, ContDiffOn ℝ ∞ (g c i j) (extChartAt I c).target)
    (hag : ∀ c i j, ∀ y ∈ (extChartAt I c).target, ∀ p q,
      ⟪a c i y p, a c j y q⟫ + ⟪a c j y p, a c i y q⟫ = 2 * g c i j y * ⟪p, q⟫)
    (hpos : ∀ c, ∀ y ∈ (extChartAt I c).target, ∀ ξ : ι → ℝ, ξ ≠ 0 →
      0 < ∑ i, ∑ j, g c i j y * (ξ i * ξ j)) :
    letI := (X₁.prod X₂).normedAddCommGroup μ
    letI := (X₁.prod X₂).innerProductSpace μ
    ((X₁.prod X₂).readings μ).IsDirac v
      (X₁.offDiagonalOperator X₂ h : End ℝ (X₁.prod X₂).SmoothSection)
      (fun c => offDiagonalSymbol a (c : M)) (fun c => X₁.offDiagonalZero v a b (c : M)) := by
  let _ := (X₁.prod X₂).normedAddCommGroup μ
  let _ := (X₁.prod X₂).innerProductSpace μ
  refine
    { isSymmetric := fun p q => X₁.sectionInner_offDiagonalOperator X₂ μ hden h p q
      contDiffOn_symbol := fun c i =>
        contDiffOn_offDiagonal (h.contDiffOn_symbol c i) ((h.contDiffOn_adjoint c).1 i)
      contDiffOn_zeroOrder := fun c =>
        contDiffOn_offDiagonal (h.contDiffOn_zeroOrder c) (h.contDiffOn_adjoint c).2
      read_apply := fun c p y hy => X₁.reading_offDiagonalOperator X₂ hden h c p hy
      exists_gram := fun c => ⟨g c, hg c, fun i j y hy p q => ?_, fun y hy p hp => ?_⟩ }
  · simp only [offDiagonalSymbol, offDiagonal_apply, adjointSymbol, WithLp.prod_inner_apply,
      neg_apply, inner_neg_neg]
    change _ = 2 * g c i j y * (⟪WithLp.fst p, WithLp.fst q⟫ + ⟪WithLp.snd p, WithLp.snd q⟫)
    linear_combination
      inner_adjoint_add_inner_adjoint hd (fun i j p q => hag c i j y hy p q) i j p.snd q.snd +
        hag c i j y hy p.fst q.fst
  · set B := stdOrthonormalBasis ℝ (WithLp 2 (F₁ × F₂))
    have hexp : ∀ i j, ⟪p i, p j⟫ = ∑ k, ⟪B k, p i⟫ * ⟪B k, p j⟫ := fun i j => by
      rw [← B.sum_inner_mul_inner (p i) (p j)]
      exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (B k) (p i)]
    simp only [hexp, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hp
    obtain ⟨k₀, hk₀⟩ : ∃ k, ⟪B k, p i₀⟫ ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hi₀ (by simpa [hne] using (B.sum_repr' (p i₀)).symm)
    refine Finset.sum_pos' (fun k _ => ?_)
      ⟨k₀, Finset.mem_univ _, hpos c y hy _ (Function.ne_iff.2 ⟨i₀, hk₀⟩)⟩
    rcases eq_or_ne (fun i => ⟪B k, p i⟫) 0 with h0 | h0
    · simp [fun i => show ⟪B k, p i⟫ = 0 from congrFun h0 i]
    · exact (hpos c y hy _ h0).le

end SectionCharts

end DiracSystem
