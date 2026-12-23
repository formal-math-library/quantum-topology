/-
The space of sections of the strip with boundary conditions: representatives and multiplication.
-/
import Canon.FloerAnalysis.CauchyRiemann
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The space of sections of the strip with boundary conditions

Bookkeeping for the proof that Cauchy-Riemann operators on the strip are Fredholm.

## Main results

* `FloerAnalysis.CR.realSubspace`: the real vectors of `ℂ^d`, as a subspace.
* `FloerAnalysis.CR.rep`: the representative of a section, continuous on the closed strip and
  zero off it, as a linear map.
* `FloerAnalysis.CR.coeffMap`: multiplication of `L^p` classes on the strip by a continuous
  bounded coefficient.
* `FloerAnalysis.CR.exists_isCauchyRiemannOperator`: the operator exists for bounded continuous
  terms of order zero, and `FloerAnalysis.CR.isCauchyRiemannOperator_unique`: it is unique.
-/

open scoped ENNReal Topology
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ}

/-- The vectors with real entries, as a real subspace of `ℂ^d`. -/
def realSubspace (d : ℕ) : Submodule ℝ (Fin d → ℂ) where
  carrier := {v | ∀ k, (v k).im = 0}
  add_mem' {v w} hv hw k := by simp [hv k, hw k]
  zero_mem' k := by simp
  smul_mem' c v hv k := by simp [hv k]

/-- A vector lies in the subspace of real vectors exactly when its entries are real. -/
theorem mem_realSubspace {v : Fin d → ℂ} : v ∈ realSubspace d ↔ ∀ k, (v k).im = 0 := Iff.rfl

/-- The closed strip is closed. -/
theorem isClosed_strip : IsClosed (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isClosed_Icc.prod
    isClosed_univ

/-- The closed strip is measurable. -/
theorem measurableSet_strip : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    isClosed_strip.measurableSet

/-- The interior of the strip. -/
theorem interior_strip : interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = Ioo (0 : ℝ) 1 ×ˢ (univ : Set
    ℝ) := by
  rw [interior_prod_eq, interior_Icc, interior_univ]

/-- The strip is the closure of its interior. -/
theorem closure_interior_strip : closure (interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) =
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  rw [interior_strip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]

/-- Almost every point of the strip lies in it. -/
theorem ae_mem_strip : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  ae_restrict_mem measurableSet_strip

/-- Two maps continuous on the closed strip that agree almost everywhere on it agree on it. -/
theorem eqOn_strip {W : Type*} [TopologicalSpace W] [T2Space W] {f g : ℝ × ℝ → W}
    (h : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] g) (hf : ContinuousOn f
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    EqOn f g (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  Measure.eqOn_of_ae_eq h hf hg closure_interior_strip.ge

/-- A map continuous on the closed strip is almost everywhere measurable there. -/
theorem aestronglyMeasurable_strip {W : Type*} [TopologicalSpace W]
    [TopologicalSpace.PseudoMetrizableSpace W] [SecondCountableTopologyEither (ℝ × ℝ) W]
    {f : ℝ × ℝ → W} (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  hf.aestronglyMeasurable measurableSet_strip

section Sections

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- The jet `(u, ∂u/∂s, ∂u/∂t)` of a section, as an element of `L^p`. -/
abbrev jet (ξ : stripBoundarySpace F₀ F₁ p) :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  ξ

/-- Every section has a representative that is continuous on the closed strip, meets the boundary
conditions and vanishes off the strip. -/
theorem exists_rep (ξ : stripBoundarySpace F₀ F₁ p) :
    ∃ u : ℝ × ℝ → Fin d → ℂ, (∀ x ∉ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), u x = 0) ∧ ContinuousOn u
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (fun x => (jet ξ x).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u ∧
      ∀ t : ℝ, u (0, t) ∈ F₀ t ∧ u (1, t) ∈ F₁ t := by
  obtain ⟨u, hu, he, hb⟩ := ξ.2.2
  refine ⟨(Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator u, fun x hx => indicator_of_notMem hx _,
    ?_, ?_, fun t => ?_⟩
  · exact hu.congr fun x hx => indicator_of_mem hx _
  · filter_upwards [he, ae_mem_strip] with x hx hxs
    rw [indicator_of_mem hxs, ← hx]
  · have hl : ((0 : ℝ), t) ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := ⟨left_mem_Icc.2 zero_le_one,
      trivial⟩
    have hr : ((1 : ℝ), t) ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := ⟨right_mem_Icc.2 zero_le_one,
      trivial⟩
    rw [indicator_of_mem hl, indicator_of_mem hr]
    exact hb t

/-- Auxiliary for `rep`: the chosen representative. -/
def repFun (ξ : stripBoundarySpace F₀ F₁ p) : ℝ × ℝ → Fin d → ℂ := (exists_rep ξ).choose

/-- A map that is continuous on the strip and equals the section almost everywhere is its chosen
representative on the strip. -/
theorem repFun_eqOn (ξ : stripBoundarySpace F₀ F₁ p) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (he : (fun x => (jet ξ x).1)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u) :
    EqOn (repFun ξ) u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  eqOn_strip ((exists_rep ξ).choose_spec.2.2.1.symm.trans he) (exists_rep ξ).choose_spec.2.1 hu

/-- The representative of a section that is continuous on the closed strip and zero off it, as a
linear map. -/
def rep : stripBoundarySpace F₀ F₁ p →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun := repFun
  map_add' ξ η := by
    funext x
    by_cases hx : x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    · refine repFun_eqOn _ ((exists_rep ξ).choose_spec.2.1.add (exists_rep η).choose_spec.2.1)
        ?_ hx
      filter_upwards [Lp.coeFn_add (jet ξ) (jet η), (exists_rep ξ).choose_spec.2.2.1,
        (exists_rep η).choose_spec.2.2.1] with y hy h₁ h₂
      change ((jet ξ + jet η :
        Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) y).1 = _
      rw [hy]
      simp only [Pi.add_apply, Prod.fst_add, h₁, h₂]
    · simp only [Pi.add_apply, repFun, (exists_rep (ξ + η)).choose_spec.1 x hx,
        (exists_rep ξ).choose_spec.1 x hx, (exists_rep η).choose_spec.1 x hx, add_zero]
  map_smul' c ξ := by
    funext x
    by_cases hx : x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    · refine repFun_eqOn _ ((exists_rep ξ).choose_spec.2.1.const_smul c) ?_ hx
      filter_upwards [Lp.coeFn_smul c (jet ξ), (exists_rep ξ).choose_spec.2.2.1] with y hy h₁
      change ((c • jet ξ :
        Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) y).1 = _
      rw [hy]
      simp only [Pi.smul_apply, Prod.smul_fst, h₁]
    · simp only [RingHom.id_apply, Pi.smul_apply, repFun, (exists_rep (c • ξ)).choose_spec.1 x hx,
        (exists_rep ξ).choose_spec.1 x hx, smul_zero]

/-- The representative is continuous on the closed strip. -/
theorem continuousOn_rep (ξ : stripBoundarySpace F₀ F₁ p) : ContinuousOn (rep ξ)
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (exists_rep ξ).choose_spec.2.1

/-- The representative is the first component of the jet. -/
theorem rep_ae_eq (ξ : stripBoundarySpace F₀ F₁ p) :
    (fun x => (jet ξ x).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] rep ξ :=
  (exists_rep ξ).choose_spec.2.2.1

/-- The representative meets the boundary condition at `s = 0`. -/
theorem rep_mem_left (ξ : stripBoundarySpace F₀ F₁ p) (t : ℝ) : rep ξ (0, t) ∈ F₀ t :=
  ((exists_rep ξ).choose_spec.2.2.2 t).1

/-- The representative meets the boundary condition at `s = 1`. -/
theorem rep_mem_right (ξ : stripBoundarySpace F₀ F₁ p) (t : ℝ) : rep ξ (1, t) ∈ F₁ t :=
  ((exists_rep ξ).choose_spec.2.2.2 t).2

/-- The representative vanishes off the strip. -/
theorem rep_of_notMem (ξ : stripBoundarySpace F₀ F₁ p) {x : ℝ × ℝ} (hx : x ∉
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    rep ξ x = 0 :=
  (exists_rep ξ).choose_spec.1 x hx

/-- A map that is continuous on the strip and equals the section almost everywhere is its
representative on the strip. -/
theorem rep_eqOn (ξ : stripBoundarySpace F₀ F₁ p) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (he : (fun x => (jet ξ x).1)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u) :
    EqOn (rep ξ) u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  repFun_eqOn ξ hu he

/-- The `L^p` norm of the representative is at most the norm of the section. -/
theorem eLpNorm_rep_le (ξ : stripBoundarySpace F₀ F₁ p) :
    eLpNorm (rep ξ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≤ ENNReal.ofReal ‖ξ‖ := by
  rw [← eLpNorm_congr_ae (rep_ae_eq ξ), Submodule.coe_norm, ofReal_norm, Lp.enorm_def]
  exact eLpNorm_mono fun x => norm_fst_le _

end Sections

section Coefficients

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A coefficient that is continuous and bounded on the strip is in `L^∞` there. -/
theorem memLp_coeff {L : ℝ × ℝ → E →L[ℝ] F} (hL : ContinuousOn L (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖L x‖ ≤ C) : MemLp L ⊤ (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  obtain ⟨C, hC⟩ := hb
  exact memLp_top_of_bound (aestronglyMeasurable_strip hL) C
    (ae_mem_strip.mono fun x hx => hC x hx)

open Classical in
/-- Multiplication of `L^p` classes on the strip by a coefficient that is continuous and bounded
there; zero for other coefficients. -/
def coeffMap (L : ℝ × ℝ → E →L[ℝ] F) :
    Lp E p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) →L[ℝ] Lp F p (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  if h : MemLp L ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) then
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).holderL (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ⊤ p p (h.toLp L)
  else 0

/-- Multiplication by a continuous bounded coefficient is pointwise. -/
theorem coeffMap_ae_eq {L : ℝ × ℝ → E →L[ℝ] F} (hL : ContinuousOn L
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖L x‖ ≤ C) (f : Lp E p (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) :
    ⇑(coeffMap L f) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x => L x (f x) := by
  rw [coeffMap, dif_pos (memLp_coeff hL hb)]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := p) (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    ((memLp_coeff hL hb).toLp L) f, (memLp_coeff hL hb).coeFn_toLp] with x h₁ h₂
  rw [ContinuousLinearMap.holderL_apply_apply, h₁, h₂]
  rfl

end Coefficients

section Operator

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- The linear map on jets `(u, a, b) ↦ a + i b + A u`. -/
def crJet (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ) :=
  let P₁ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  let P₂ := ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp P₂ +
    Complex.I • (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp P₂ + A.comp P₁

/-- The value of the linear map on jets. -/
@[simp]
theorem crJet_apply (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (q : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    crJet A q = q.2.1 + Complex.I • q.2.2 + A q.1 :=
  rfl

/-- The linear maps on jets depend continuously on the term of order zero. -/
theorem continuousOn_crJet {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {s : Set (ℝ × ℝ)}
    (hA : ContinuousOn A s) : ContinuousOn (fun x => crJet (A x)) s :=
  continuousOn_const.add (hA.clm_comp continuousOn_const)

/-- A bound on the term of order zero bounds the linear maps on jets. -/
theorem exists_bound_crJet {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ C) : ∃ C, ∀ x ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖crJet (A x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨‖crJet (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ +
    C * ‖ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))‖, fun x hx => ?_⟩
  have h : crJet (A x) = crJet 0 +
      (A x).comp (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) := by
    refine ContinuousLinearMap.ext fun q => ?_
    simp
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))))

/-- The Cauchy-Riemann operator of a continuous bounded term of order zero. -/
def crOperator (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  (coeffMap fun x => crJet (A x)).comp (stripBoundarySpace F₀ F₁ p).subtypeL

/-- The operator just built is the Cauchy-Riemann operator of its term of order zero. -/
theorem isCauchyRiemannOperator_crOperator {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hb : ∃ C, ∀ x ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ C) :
    IsCauchyRiemannOperator A (crOperator (F₀ := F₀) (F₁ := F₁) (p := p) A) := fun ξ =>
  (coeffMap_ae_eq (continuousOn_crJet hA) (exists_bound_crJet hb) (jet ξ)).trans
    (Filter.Eventually.of_forall fun _ => crJet_apply _ _)

/-- A Cauchy-Riemann operator exists for every continuous bounded term of order zero. -/
theorem exists_isCauchyRiemannOperator {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hb : ∃ C, ∀ x ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ C) :
    ∃ D : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      IsCauchyRiemannOperator A D :=
  ⟨crOperator A, isCauchyRiemannOperator_crOperator hA hb⟩

/-- There is at most one Cauchy-Riemann operator with a given term of order zero. -/
theorem isCauchyRiemannOperator_unique {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {D D' : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))}
    (h : IsCauchyRiemannOperator A D) (h' : IsCauchyRiemannOperator A D') : D = D' :=
  ContinuousLinearMap.ext fun ξ => Lp.ext ((h ξ).trans (h' ξ).symm)

end Operator

end FloerAnalysis.CR
