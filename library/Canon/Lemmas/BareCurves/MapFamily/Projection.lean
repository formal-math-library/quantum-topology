/-
The projection of the functions to those with values in the tangent spaces.
-/
import Canon.Lemmas.BareCurves.MapFamily.InvariantSolutions
import Canon.Lemmas.BareCurves.MapFamily.Parameters
import Canon.Lemmas.BareCurves.MapFamily.Variation

/-!
# The projection to the tangent spaces

The functions with values in a trivial bundle are projected to those with values in a summand, and
the parameters to those without terms in the complement.

## Main results

* `BareCurves.IsTangentSummand.exists_projection`: the projection.
* `BareCurves.IsAddition.isFamilySolution_proj`, `BareCurves.IsAddition.linearTerm_proj`: solutions
  of the equation and of the linearised equation remain solutions.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Continuous families of linear maps act on continuous functions. -/
theorem exists_clm_continuousMap {S V W : Type*} [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : S → V →L[ℝ] W} (hA : Continuous A) :
    ∃ K : C(S, V) →L[ℝ] C(S, W), ∀ z p, K z p = A p (z p) :=
  ⟨{ toFun z := ⟨fun p => A p (z p), hA.clm_apply z.continuous⟩
     map_add' z z' := ContinuousMap.ext fun p => map_add (A p) (z p) (z' p)
     map_smul' c z := ContinuousMap.ext fun p => map_smul (A p) c (z p)
     cont := ContinuousMap.continuous_of_continuous_uncurry _
       ((hA.comp continuous_snd).clm_apply continuous_eval) }, fun _ _ => rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : Set X} {R : S → Set E} {u : S → X}
  {I : S → E →L[ℝ] E} {n m : ℕ} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}
  {F : S → (Fin n → ℂ) → X} {ρ r : ℝ} {J' : P × Y → S → EndoField E X}
  {j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {l : (Fin m → ℝ) →L[ℝ] Y} {l' : Y →L[ℝ] (Fin m → ℝ)} {J₁ : P × (Fin m → ℝ) → S → EndoField E X}
  {j₁ : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
  {π : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ)}

/-- The functions are projected to those with values in the summand. -/
theorem IsTangentSummand.exists_projection [CompactSpace S] (h : IsTangentSummand u I R a b)
    (l : (Fin m → ℝ) →L[ℝ] Y) (l' : Y →L[ℝ] (Fin m → ℝ)) :
    ∃ π : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ),
      ∀ x, (π x).1 = l' (l x.1) ∧ ∀ p, (π x).2 p = a p (b p (x.2 p)) :=
  let ⟨K, hK⟩ := exists_clm_continuousMap h.contMDiff_comp.continuous
  ⟨(l'.comp l).prodMap K, fun x => ⟨rfl, hK x.2⟩⟩

variable (hπ : ∀ x, (π x).1 = l' (l x.1) ∧ ∀ p, (π x).2 p = a p (b p (x.2 p)))
include hπ

/-- Functions that are real at the boundary remain so. -/
theorem IsTangentSummand.proj_mem_realFunctions (h : IsTangentSummand u I R a b)
    {x : (Fin m → ℝ) × C(S, Fin n → ℂ)} (hx : ⇑x.2 ∈ realFunctions S n) :
    ⇑(π x).2 ∈ realFunctions S n :=
  ⟨(h.contMDiff_comp.clm_apply hx.1).congr (hπ x).2, fun p hp k => (congrArg (fun z => (z k).im)
    ((hπ x).2 p)).trans (h.im_eq_zero p hp _ (h.mem p hp _ (hx.2 p hp)) k)⟩

variable [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S]
  (he : IsExtension J' j l l' J₁ j₁ τ) (hF : IsAddition L u a b F ρ)
  (hC : IsCurveFamily r j₁ (mapStructure J₁ a b F) (mapForm J₁ j₁ a b F τ))
include he hF hC

/-- **The projection of solutions** of the equation. -/
theorem IsAddition.isFamilySolution_proj (h : IsTangentSummand u I R a b) :
    ∃ ε > 0, ∀ e x, ‖e‖ < ε → ‖x‖ < ε →
      IsFamilySolution j₁ (mapStructure J₁ a b F) (mapForm J₁ j₁ a b F τ) e x →
        IsFamilySolution j₁ (mapStructure J₁ a b F) (mapForm J₁ j₁ a b F τ) e (π x) := by
  have h1 : ∀ᶠ x : P × ((Fin m → ℝ) × C(S, Fin n → ℂ)) in 𝓝 0,
      ‖(x.1, x.2.1)‖ < r ∧ ‖x.2.2‖ < ρ ∧ ‖(π x.2).2‖ < ρ := by
    have e1 {V : Type} [NormedAddCommGroup V] {f : P × ((Fin m → ℝ) × C(S, Fin n → ℂ)) → V}
        (hf : Continuous f) (hf0 : f 0 = 0) {r : ℝ} (hr : 0 < r) : ∀ᶠ x in 𝓝 0, ‖f x‖ < r :=
      hf.norm.continuousAt.eventually_lt continuousAt_const (by rwa [hf0, norm_zero])
    exact (e1 (by fun_prop) rfl hC.pos).and ((e1 (by fun_prop) rfl hF.pos).and
      (e1 (by fun_prop) (by simp) hF.pos))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨ε, hε, fun e x he' hx hs => ⟨h.proj_mem_realFunctions hπ hs.1, ?_⟩⟩
  obtain ⟨h3, h4, h5⟩ := h2 (e, x) (mem_ball_zero_iff.2 (max_lt he' hx))
  have h6 := hC.surface_surface _ (mem_ball_zero_iff.2 h3)
  have h7 := hF.curveDeriv_of_familyTerm h (hs.1.1.mdifferentiable (by simp))
    (fun p => mem_ball_zero_iff.2 ((x.2.norm_coe_le_norm p).trans_lt h4)) h6 hs.2
  have h8 (p) : F p ((π x).2 p) = F p (x.2 p) :=
    (congrArg (F p) ((hπ x).2 p)).trans (hF.apply_proj p _)
  have h9 : (e, l (π x).1) = (e, l x.1) :=
    congrArg (e, ·) ((congrArg l (hπ x).1).trans (he.apply_apply _))
  have h10 : J₁ (e, (π x).1) = J₁ (e, x.1) :=
    (he.structure_eq _).trans ((congrArg J' h9).trans (he.structure_eq (e, x.1)).symm)
  have h11 : j₁ (e, (π x).1) = j₁ (e, x.1) :=
    (he.surface_eq _).trans ((congrArg j h9).trans (he.surface_eq (e, x.1)).symm)
  refine hF.familyTerm_eq_zero h ((h.proj_mem_realFunctions hπ hs.1).1.mdifferentiable (by simp))
    (fun p => mem_ball_zero_iff.2 (((π x).2.norm_coe_le_norm p).trans_lt h5)) (h11 ▸ h6)
      (fun p => ?_) ((hπ x).1 ▸ he.eq_zero e _) ?_
  · rw [(hπ x).2, h.apply_apply]
  · simpa only [h8, h10, h11] using h7

/-- **The projection of solutions** of the linearised equation. -/
theorem IsAddition.linearTerm_proj
    (h : IsTangentSummand u (fun p => structureAt (J' 0 p) (u p)) R a b) (hJ : IsSheetFamily J' 0 u)
    (x : (Fin m → ℝ) × C(S, Fin n → ℂ)) (hx : ⇑x.2 ∈ realFunctions S n)
    (h0 : ∀ p v, linearTerm (mapForm J₁ j₁ a b F τ) (0, x.1) x.2 p v = 0) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    linearTerm (mapForm J₁ j₁ a b F τ) (0, (π x).1) (π x).2 p v = 0 := by
  obtain ⟨ε, hε, hv⟩ := hF.exists_hasVariation (J' := J₁)
    (by simpa only [he.structure_zero] using h) (he.isSheetFamily hJ) hC
  have h2 := familyTerm_zero hC
  have hv' := hv 0 0 (by simpa) (fun p => by simpa) contMDiff_const h2
  obtain ⟨f, hf, hf', -⟩ := hv' (0, x.1) _ hx.1
  obtain ⟨g, hg, hg', hg''⟩ := hv' (0, (π x).1) _ (h.proj_mem_realFunctions hπ hx).1
  have h3 := (hf p v).unique (hasVariation_zero hC (0, x.1) (hx.1.mdifferentiable (by simp)) p v)
  have h4 := (hg p v).unique (hasVariation_zero hC (0, (π x).1)
    ((h.proj_mem_realFunctions hπ hx).1.mdifferentiable (by simp)) p v)
  refine h4.symm.trans (eq_zero_of_apply (b := b p) (hF.eq_zero p 0 (mem_ball_self hF.pos)) ?_
    (hg'' (fun p => by simp) (fun p => by rw [(hπ x).2, h.apply_apply]) (fun s => ?_) p v))
  · refine (hg' p v).trans (Eq.trans ?_ ((hf' p v).symm.trans
      ((congrArg _ (h3.trans (h0 p v))).trans (map_zero _))))
    have h5 : l (π x).1 = l x.1 := (congrArg l (hπ x).1).trans (he.apply_apply _)
    have h6 (p) : (fibreDeriv F p 0 ((π x).2 p) : E) = fibreDeriv F p 0 (x.2 p) :=
      (congrArg _ ((hπ x).2 p)).trans (hF.fibreDeriv_proj h.apply_apply (mem_ball_self hF.pos) _)
    rw [he.mapVariation_eq, he.mapVariation_eq, h5]
    exact congrArg (fun ξ : S → E => mapVariation J' j _ _ _ ξ p v) (funext h6)
  · rw [(hπ x).1, zero_add, Prod.smul_mk, smul_zero, ← map_smul]
    exact he.eq_zero _ _

end BareCurves
