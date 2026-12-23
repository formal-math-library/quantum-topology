import Canon.AlgebraicTopology.SimplicialSet.Smooth

open scoped Manifold ContDiff

noncomputable section

namespace ExtendedSimplex.FurtherChecks

/-- The chart of `∆̄^l` at every point is the affine chart `ExtendedSimplex.chart l`. -/
theorem chartAt_eq (l : ℕ) (x : ExtendedSimplex l) :
    chartAt (EuclideanSpace ℝ (Fin l)) x = (ExtendedSimplex.chart l).toOpenPartialHomeomorph :=
  rfl

/-- The chart `t ↦ (t₁, …, t_l)` is smooth from `∆̄^l` to `ℝ^l`. -/
theorem contMDiff_chart (l : ℕ) :
    ContMDiff (𝓡 l) (𝓡 l) ∞ ⇑(ExtendedSimplex.chart l) := by
  intro x
  have h : ContMDiffOn (𝓡 l) (𝓡 l) ∞ (chartAt (EuclideanSpace ℝ (Fin l)) x)
      (chartAt (EuclideanSpace ℝ (Fin l)) x).source := contMDiffOn_chart
  exact (h x (mem_chart_source _ x)).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin l)) x).open_source.mem_nhds (mem_chart_source _ x))

/-- The inverse chart `s ↦ (1 - ∑ sᵢ, s)` is smooth from `ℝ^l` to `∆̄^l`. -/
theorem contMDiff_chart_symm (l : ℕ) :
    ContMDiff (𝓡 l) (𝓡 l) ∞ ⇑(ExtendedSimplex.chart l).symm := by
  intro s
  have h : ContMDiffOn (𝓡 l) (𝓡 l) ∞
      (chartAt (EuclideanSpace ℝ (Fin l)) ((ExtendedSimplex.chart l).symm s)).symm
      (chartAt (EuclideanSpace ℝ (Fin l)) ((ExtendedSimplex.chart l).symm s)).target :=
    contMDiffOn_chart_symm
  have hs : s ∈ (chartAt (EuclideanSpace ℝ (Fin l)) ((ExtendedSimplex.chart l).symm s)).target := by
    first
      | (rw [chartAt_eq, Homeomorph.toOpenPartialHomeomorph_target]; exact Set.mem_univ s)
      | exact Set.mem_univ s
      | simp [chartAt_eq]
  exact (h s hs).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin l)) ((ExtendedSimplex.chart l).symm s)).open_target.mem_nhds
      hs)

/-- The inverse chart followed by the inclusion is `s ↦ Fin.cons (1 - ∑ s) s`. -/
theorem val_chart_symm_apply (l : ℕ) (s : EuclideanSpace ℝ (Fin l)) :
    ((ExtendedSimplex.chart l).symm s).1 = Fin.cons (α := fun _ => ℝ)
      (1 - ∑ i, EuclideanSpace.equiv (Fin l) ℝ s i) (EuclideanSpace.equiv (Fin l) ℝ s) := by
  first | rfl | simp [ExtendedSimplex.chart]

/-- As functions, the inclusion after the inverse chart is the affine map
`s ↦ Fin.cons (1 - ∑ s) s`. -/
theorem val_comp_chart_symm (l : ℕ) :
    (Subtype.val ∘ ⇑(ExtendedSimplex.chart l).symm) = fun s : EuclideanSpace ℝ (Fin l) =>
      (Fin.cons (α := fun _ => ℝ) (1 - ∑ i, EuclideanSpace.equiv (Fin l) ℝ s i)
        (EuclideanSpace.equiv (Fin l) ℝ s) : Fin (l + 1) → ℝ) :=
  funext (val_chart_symm_apply l)

/-- The affine map `s ↦ Fin.cons (1 - ∑ s) s` is `C^∞`. -/
theorem contDiff_val_chart_symm (l : ℕ) :
    ContDiff ℝ ∞ (fun s : EuclideanSpace ℝ (Fin l) =>
      (Fin.cons (α := fun _ => ℝ) (1 - ∑ i, EuclideanSpace.equiv (Fin l) ℝ s i)
        (EuclideanSpace.equiv (Fin l) ℝ s) : Fin (l + 1) → ℝ)) := by
  have hcons : ContDiff ℝ ∞
      (fun s : Fin l → ℝ => (Fin.cons (α := fun _ => ℝ) (1 - ∑ i, s i) s : Fin (l + 1) → ℝ)) :=
    contDiff_pi.2 fun i => Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
      (fun j => by simp only [Fin.cons_succ]; exact contDiff_apply ℝ ℝ j) i
  exact hcons.comp (EuclideanSpace.equiv (Fin l) ℝ).contDiff

/-- The inclusion after the inverse chart is injective. -/
theorem injective_val_chart_symm (l : ℕ) :
    Function.Injective (fun s : EuclideanSpace ℝ (Fin l) => ((ExtendedSimplex.chart l).symm s).1) :=
  Subtype.val_injective.comp (ExtendedSimplex.chart l).symm.injective

/-- The continuous linear map `t ↦ t ∘ Fin.succ`, `ℝ^{l+1} → ℝ^l` (drop the `0`-th coordinate). -/
def tailCLM (l : ℕ) : (Fin (l + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  (EuclideanSpace.equiv (Fin l) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin l =>
      (ContinuousLinearMap.proj i.succ : (Fin (l + 1) → ℝ) →L[ℝ] ℝ))

/-- `tailCLM l t` is `t ∘ Fin.succ`, read in `EuclideanSpace`. -/
theorem tailCLM_apply (l : ℕ) (t : Fin (l + 1) → ℝ) :
    tailCLM l t = (EuclideanSpace.equiv (Fin l) ℝ).symm (fun i => t i.succ) := by
  first | rfl | simp [tailCLM]

/-- The chart is the restriction to `∆̄^l` of the continuous linear map `t ↦ t ∘ Fin.succ`. -/
theorem chart_apply_eq_tailCLM (l : ℕ) (t : ExtendedSimplex l) :
    ExtendedSimplex.chart l t = tailCLM l t.1 := by
  first
    | rfl
    | (rw [tailCLM_apply]; rfl)
    | simp [tailCLM_apply, ExtendedSimplex.chart]

/-- As functions, the chart is `tailCLM l` after the inclusion. -/
theorem chart_eq_tailCLM_comp_val (l : ℕ) :
    ⇑(ExtendedSimplex.chart l) = ⇑(tailCLM l) ∘ Subtype.val :=
  funext (chart_apply_eq_tailCLM l)

/-- The inclusion `Subtype.val : ∆̄^l → ℝ^{l+1}` is `C^∞` for the affine charted structure. -/
theorem contMDiff_val (l : ℕ) :
    ContMDiff (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞
      (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) := by
  have hv : (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) =
      (fun s : EuclideanSpace ℝ (Fin l) => (Fin.cons (α := fun _ => ℝ)
        (1 - ∑ i, EuclideanSpace.equiv (Fin l) ℝ s i) (EuclideanSpace.equiv (Fin l) ℝ s) :
          Fin (l + 1) → ℝ)) ∘ ⇑(ExtendedSimplex.chart l) :=
    funext fun t =>
      (congrArg Subtype.val ((ExtendedSimplex.chart l).symm_apply_apply t)).symm.trans
        (val_chart_symm_apply l (ExtendedSimplex.chart l t))
  rw [hv]
  exact (contDiff_val_chart_symm l).contMDiff.comp (contMDiff_chart l)

/-- The inclusion `Subtype.val : ∆̄^l → ℝ^{l+1}` is a closed embedding. -/
theorem isClosedEmbedding_val (l : ℕ) :
    Topology.IsClosedEmbedding (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) := by
  have hc : IsClosed {t : Fin (l + 1) → ℝ | ∑ i, t i = 1} :=
    isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  first
    | exact hc.isClosedEmbedding_subtypeVal
    | exact IsClosed.isClosedEmbedding_subtypeVal (s := {t : Fin (l + 1) → ℝ | ∑ i, t i = 1}) hc

/-- The smooth retraction `ℝ^{l+1} → ∆̄^l`, `t ↦ chart⁻¹ (t ∘ Fin.succ)`. -/
def retraction (l : ℕ) (t : Fin (l + 1) → ℝ) : ExtendedSimplex l :=
  (ExtendedSimplex.chart l).symm (tailCLM l t)

/-- The retraction is a left inverse of the inclusion. -/
theorem retraction_val (l : ℕ) (t : ExtendedSimplex l) : retraction l t.1 = t := by
  show (ExtendedSimplex.chart l).symm (tailCLM l t.1) = t
  rw [← chart_apply_eq_tailCLM, Homeomorph.symm_apply_apply]

/-- The retraction after the inclusion is the identity of `∆̄^l`. -/
theorem retraction_comp_val (l : ℕ) : retraction l ∘ Subtype.val = id :=
  funext (retraction_val l)

/-- The retraction `ℝ^{l+1} → ∆̄^l` is `C^∞`. -/
theorem contMDiff_retraction (l : ℕ) :
    ContMDiff 𝓘(ℝ, Fin (l + 1) → ℝ) (𝓡 l) ∞ (retraction l) :=
  (contMDiff_chart_symm l).comp (tailCLM l).contDiff.contMDiff

/-- The tangent maps of the inclusion `∆̄^l → ℝ^{l+1}` are injective: it is an immersion. -/
theorem injective_mfderiv_val (l : ℕ) (x : ExtendedSimplex l) :
    Function.Injective (mfderiv (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ)
      (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) x) := by
  have hr : MDifferentiableAt 𝓘(ℝ, Fin (l + 1) → ℝ) (𝓡 l) (retraction l) x.1 := by
    first
      | exact (contMDiff_retraction l x.1).mdifferentiableAt (by simp)
      | exact (contMDiff_retraction l x.1).mdifferentiableAt (WithTop.coe_le_coe.2 le_top)
      | exact (contMDiff_retraction l x.1).mdifferentiableAt (by exact_mod_cast le_top)
  have hv : MDifferentiableAt (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ)
      (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) x := by
    first
      | exact (contMDiff_val l x).mdifferentiableAt (by simp)
      | exact (contMDiff_val l x).mdifferentiableAt (WithTop.coe_le_coe.2 le_top)
      | exact (contMDiff_val l x).mdifferentiableAt (by exact_mod_cast le_top)
  have key : mfderiv (𝓡 l) (𝓡 l) (retraction l ∘ Subtype.val) x =
      (mfderiv 𝓘(ℝ, Fin (l + 1) → ℝ) (𝓡 l) (retraction l) x.1).comp
        (mfderiv (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ)
          (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) x) := by
    first | exact mfderiv_comp x hr hv | exact mfderiv_comp hr hv
  rw [retraction_comp_val, mfderiv_id] at key
  intro v w hvw
  have hv' := DFunLike.congr_fun key v
  have hw' := DFunLike.congr_fun key w
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hv' hw'
  first
    | exact hv'.trans ((congrArg (fun u : TangentSpace 𝓘(ℝ, Fin (l + 1) → ℝ) x.1 =>
        mfderiv 𝓘(ℝ, Fin (l + 1) → ℝ) (𝓡 l) (retraction l) x.1 u) hvw).trans hw'.symm)
    | (rw [hv', hw']; exact congrArg _ hvw)

/-- `Subtype.val : ∆̄^l → ℝ^{l+1}` is a smooth closed embedding. It is `C^∞` and a closed
embedding, its tangent maps are injective, and it has a `C^∞` retraction. -/
theorem smoothClosedEmbedding_val (l : ℕ) :
    ContMDiff (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞
        (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) ∧
      Topology.IsClosedEmbedding (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) ∧
      (∀ x : ExtendedSimplex l, Function.Injective (mfderiv (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ)
        (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) x)) ∧
      ∃ r : (Fin (l + 1) → ℝ) → ExtendedSimplex l,
        ContMDiff 𝓘(ℝ, Fin (l + 1) → ℝ) (𝓡 l) ∞ r ∧ r ∘ Subtype.val = id :=
  ⟨contMDiff_val l, isClosedEmbedding_val l, injective_mfderiv_val l,
    retraction l, contMDiff_retraction l, retraction_comp_val l⟩

/-- Canonical structure, maps in: a map into `∆̄^l` is `C^∞` iff its composite with the
inclusion into `ℝ^{l+1}` is `C^∞`. -/
theorem contMDiff_iff_contMDiff_val {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] (l : ℕ) (g : N → ExtendedSimplex l) :
    ContMDiff I' (𝓡 l) ∞ g ↔ ContMDiff I' 𝓘(ℝ, Fin (l + 1) → ℝ) ∞ (fun x => (g x).1) := by
  constructor
  · intro h
    exact (contMDiff_val l).comp h
  · intro h
    have hg : g = retraction l ∘ fun x => (g x).1 :=
      funext fun x => (retraction_val l (g x)).symm
    rw [hg]
    exact (contMDiff_retraction l).comp h

/-- Canonical structure, maps out: a map out of `∆̄^l` is `C^∞` iff its extension through the
retraction `ℝ^{l+1} → ∆̄^l` is `C^∞`. -/
theorem contMDiff_iff_contMDiff_comp_retraction {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] (l : ℕ) (f : ExtendedSimplex l → N) :
    ContMDiff (𝓡 l) I' ∞ f ↔ ContMDiff 𝓘(ℝ, Fin (l + 1) → ℝ) I' ∞ (f ∘ retraction l) := by
  constructor
  · intro h
    exact h.comp (contMDiff_retraction l)
  · intro h
    have hf : (f ∘ retraction l) ∘ Subtype.val = f :=
      funext fun t => congrArg f (retraction_val l t)
    rw [← hf]
    exact h.comp (contMDiff_val l)

end ExtendedSimplex.FurtherChecks

end
