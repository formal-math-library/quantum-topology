/-
The configuration space integral over the configurations on the circle.
-/
import Canon.Lemmas.Checks.KnotIntegral.Configurations
import Canon.Lemmas.Checks.KnotIntegral.Jacobian
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The configuration space integral over the configurations on the circle

The integral of the definition runs over parameters in one period.  It is the integral, over the
open subset `C(K; Γ)` of `(S¹)^U × (ℝ³)^T`, of the pull-back of the volume form of total mass one
of `(S²)^E` by the directions of the edges.  So it does not depend on the point at which the circle
is cut.

## Main results

* `Checks.KnotIntegral.knotConfigurationIntegral_eq`: the value is `∫_{C(K; Γ)} Ψ*(∧_E ω)`.
* `Checks.KnotIntegral.knotConfigurationIntegral_add_right`: turning the parameter of the knot does
  not change the value.
-/

open Jacobi Module Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Checks.KnotIntegral

open Jacobi.Diagram Jacobi.Convergence

variable {t s : ℕ}

/-- A turn is positive. -/
local instance fact_two_pi_pos' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The parameters in one period of the points of the circle of a configuration. -/
def parameters (c : (Fin s → Circle) × (Fin t → Space)) : Config t s :=
  (fun l => AddCircle.equivIco (2 * Real.pi) 0 (c.1 l), c.2)

/-- The parameter in one period keeps the length. -/
theorem measurePreserving_parameter :
    MeasurePreserving (fun x : Circle => (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ)) volume
      (volume.restrict (Ico 0 (2 * Real.pi))) := by
  have h1 : MeasurePreserving (fun x : ℝ => (x : Circle)) (volume.restrict (Ico 0 (2 * Real.pi)))
      volume := by
    have h := AddCircle.measurePreserving_mk (2 * Real.pi) 0
    rw [zero_add] at h
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hm : Measurable fun x : Circle => (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  refine ⟨hm, ?_⟩
  rw [← h1.map_eq, Measure.map_map hm h1.measurable]
  have h2 : ((fun x : Circle => (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ)) ∘
      fun x : ℝ => (x : Circle)) =ᵐ[volume.restrict (Ico 0 (2 * Real.pi))] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact AddCircle.equivIco_coe_of_mem (by simpa using hx)
  rw [Measure.map_congr h2, Measure.map_id]

/-- The configurations with parameters in one period. -/
def period (t s : ℕ) : Set (Config t s) := {c | ∀ l, c.1 l ∈ Ico 0 (2 * Real.pi)}

/-- Cutting the circles keeps the volume. -/
theorem measurePreserving_parameters :
    MeasurePreserving (parameters (t := t) (s := s)) volume (volume.restrict (period t s)) := by
  have h1 : MeasurePreserving (fun (a : Fin s → Circle) l =>
      (AddCircle.equivIco (2 * Real.pi) 0 (a l) : ℝ)) volume
      (Measure.pi fun _ => volume.restrict (Ico 0 (2 * Real.pi))) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_parameter
  have h2 := h1.prod (MeasurePreserving.id (volume : Measure (Fin t → Space)))
  have e : (Measure.pi fun _ : Fin s => (volume : Measure ℝ).restrict (Ico 0 (2 * Real.pi))).prod
      (volume : Measure (Fin t → Space)) = volume.restrict (period t s) := by
    have h3 : period t s = (Set.univ.pi fun _ => Ico 0 (2 * Real.pi)) ×ˢ Set.univ := by
      ext c
      simp [period]
    have h4 : (volume : Measure (Fin s → ℝ)).restrict (Set.univ.pi fun _ => Ico 0 (2 * Real.pi)) =
        Measure.pi fun _ => volume.restrict (Ico 0 (2 * Real.pi)) := by
      rw [volume_pi, Measure.restrict_pi_pi]
    rw [h3, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, h4]
  rw [e] at h2
  exact h2

/-- The parameters determine the configuration. -/
theorem toCircle_parameters (c : (Fin s → Circle) × (Fin t → Space)) :
    toCircle (parameters c) = c :=
  Prod.ext (funext fun _ => AddCircle.coe_equivIco) rfl

/-- The parameters depend measurably on the configuration, and so does the configuration on them. -/
theorem measurableEmbedding_parameters : MeasurableEmbedding (parameters (t := t) (s := s)) :=
  measurePreserving_parameters.measurable.measurableEmbedding
    (Function.LeftInverse.injective toCircle_parameters)

/-- The parameters of the configurations on the circle are the configurations of the definition. -/
theorem preimage_parameters (D : Diagram (Fin t) (Fin s)) (K : Circle → Space) :
    parameters ⁻¹' (D.knotConfigurationDomain fun u => K u) = circleConfigurations t s K := by
  have h := bijOn_toCircle D K
  refine Subset.antisymm (fun c hc => ?_) fun c hc => ?_
  · rw [← toCircle_parameters c]
    exact h.mapsTo hc
  · obtain ⟨c', hc', rfl⟩ := h.surjOn hc
    have e : parameters (toCircle c') = c' :=
      Prod.ext (funext fun l => AddCircle.equivIco_coe_of_mem (by simpa using hc'.1 l)) rfl
    rwa [mem_preimage, e]

/-- A map of the circle is continuous if it is so in the parameter. -/
theorem continuous_of_parameters {K : Circle → Space} (hK : Continuous fun u : ℝ => K u) :
    Continuous K :=
  isQuotientMap_quotient_mk'.continuous_iff.2 hK

/-- The direction of the edge that starts at the half-edge `h`, in a configuration on the circle. -/
def circleDirection (D : Diagram (Fin t) (Fin s)) (K : Circle → Space)
    (h : HalfEdge (Fin t) (Fin s)) (c : (Fin s → Circle) × (Fin t → Space)) : Space :=
  ‖positions K c (vertexOf (D.pair h)) - positions K c (vertexOf h)‖⁻¹ •
    (positions K c (vertexOf (D.pair h)) - positions K c (vertexOf h))

/-- The configuration moved by angles on the circle and by vectors in space. -/
def move (c : (Fin s → Circle) × (Fin t → Space)) (x : Config t s) :
    (Fin s → Circle) × (Fin t → Space) :=
  (fun l => c.1 l + (x.1 l : Circle), c.2 + x.2)

/-- `J` is the pull-back `Ψ*(∧_E ω)` of the product of the area forms of total mass one by the
directions `Ψ : C(K; Γ) → (S²)^E` of the edges: for every choice `T` of directions of the edges and
every choice of positive orthonormal frames of the spheres it is the Jacobian determinant of `Ψ`,
divided by `4π` for every edge, the frame vectors and the coordinates in the order of the
half-edges. -/
def IsPullback (D : Diagram (Fin t) (Fin s)) (K : Circle → Space)
    (J : (Fin s → Circle) × (Fin t → Space) → ℝ) : Prop :=
  ∀ c ∈ circleConfigurations t s K, ∀ T, D.IsEdgeDirection T →
    ∀ b : HalfEdge (Fin t) (Fin s) → OrthonormalBasis (Fin 3) ℝ Space,
      (∀ h ∈ T, IsPositiveFrame (circleDirection D K h c) (b h)) →
        J c = ((4 * Real.pi)⁻¹) ^ T.card * (directionMatrix D T b
          (fun h => fderiv ℝ (fun x => circleDirection D K h (move c x)) 0) configBasis).det

/-- The pull-back exists: it is the density of the definition at the parameters in one period. -/
theorem isPullback_density {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree) {K : Circle → Space}
    (hK : ContDiff ℝ ∞ fun u : ℝ => K u) :
    IsPullback D K fun c =>
      D.knotConfigurationDensity D.edgeTails (fun u => K u) (parameters c) := by
  intro c hc T hT b hb
  have hdir : ∀ h (x : Config t s), circleDirection D K h (move c x) =
      knotGaussMap D (fun u => K u) h (parameters c + x) := fun h x => by
    have e : toCircle (parameters c + x) = move c x := by
      conv_rhs => rw [← toCircle_parameters c]
      exact Prod.ext (funext fun l => AddCircle.coe_add _ _ _) rfl
    rw [← e]
    rfl
  have hder : ∀ h, fderiv ℝ (fun x => circleDirection D K h (move c x)) 0 =
      fderiv ℝ (knotGaussMap D (fun u => K u) h) (parameters c) := fun h => by
    simp only [hdir]
    rw [fderiv_comp_add_left, add_zero]
  have hpos : positions K c = knotPosition (fun u => K u) (parameters c) := by
    conv_lhs => rw [← toCircle_parameters c]
    rfl
  simp only [hder]
  rw [← Invariance.knotConfigurationDensity_eq D hT]
  refine knotConfigurationDensity_eq_det hD hT hK (by rw [← hpos]; exact hc.1) fun h hh => ?_
  have h1 := hb h hh
  rwa [circleDirection, hpos] at h1

/-- The pull-back is determined at every configuration. -/
theorem IsPullback.eqOn {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree) {K : Circle → Space}
    {J J' : (Fin s → Circle) × (Fin t → Space) → ℝ} (hJ : IsPullback D K J)
    (hJ' : IsPullback D K J') : EqOn J J' (circleConfigurations t s K) := by
  intro c hc
  have h1 : ∀ h, ‖circleDirection D K h c‖ = 1 := fun h => by
    rw [circleDirection, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => hD h (hc.1 e))
  choose b hb using fun h => exists_isPositiveFrame (h1 h)
  rw [hJ c hc _ (Invariance.isEdgeDirection_edgeTails D) b fun h _ => hb h,
    hJ' c hc _ (Invariance.isEdgeDirection_edgeTails D) b fun h _ => hb h]

/-- **The configuration space integral** of the definition is `∫_{C(K; Γ)} Ψ*(∧_E ω)`, the integral
of the pulled-back form over the open subset `C(K; Γ)` of `(S¹)^U × (ℝ³)^T`. -/
theorem knotConfigurationIntegral_eq {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    {K : Circle → Space} (hK : ContDiff ℝ ∞ fun u : ℝ => K u)
    {J : (Fin s → Circle) × (Fin t → Space) → ℝ} (hJ : IsPullback D K J) :
    D.knotConfigurationIntegral (fun u => K u) = ∫ c in circleConfigurations t s K, J c := by
  have h := measurePreserving_parameters.setIntegral_preimage_emb measurableEmbedding_parameters
    (D.knotConfigurationDensity D.edgeTails fun u => K u) (D.knotConfigurationDomain fun u => K u)
  rw [preimage_parameters] at h
  rw [setIntegral_congr_fun
    (isOpen_circleConfigurations (continuous_of_parameters hK.continuous)).measurableSet
    (hJ.eqOn hD (isPullback_density hD hK)), h, knotConfigurationIntegral,
    Measure.restrict_restrict_of_subset]
  exact fun c hc => hc.1

/-- A rotation keeps the cyclic order of the circle. -/
theorem sbtw_add_right (a x y z : Circle) : sbtw (x + a) (y + a) (z + a) ↔ sbtw x y z := by
  have h : ∀ x y z : Circle, btw (x + a) (y + a) (z + a) ↔ btw x y z := fun x y z => by
    induction a using QuotientAddGroup.induction_on
    induction x using QuotientAddGroup.induction_on
    induction y using QuotientAddGroup.induction_on
    induction z using QuotientAddGroup.induction_on
    simp only [← QuotientAddGroup.mk_add, QuotientAddGroup.btw_coe_iff', add_sub_add_right_eq_sub]
  rw [sbtw_iff_not_btw, sbtw_iff_not_btw, h]

/-- **The value does not depend on the point at which the circle is cut**: a knot and the same knot
with its parameter turned by `a` have the same configuration space integrals. -/
theorem knotConfigurationIntegral_add_right {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    {K : Circle → Space} (hK : ContDiff ℝ ∞ fun u : ℝ => K u) (a : Circle) :
    D.knotConfigurationIntegral (fun u => K (u + a)) =
      D.knotConfigurationIntegral fun u => K u := by
  have hK' : ContDiff ℝ ∞ fun u : ℝ => (fun x => K (x + a)) u := by
    induction a using QuotientAddGroup.induction_on with
    | H r => exact hK.comp (contDiff_id.add contDiff_const)
  let v : (Fin s → Circle) × (Fin t → Space) := (fun _ => a, 0)
  have hJ := isPullback_density hD hK
  set J : (Fin s → Circle) × (Fin t → Space) → ℝ := fun c =>
    D.knotConfigurationDensity D.edgeTails (fun u => K u) (parameters c)
  have hpos : ∀ c, positions K (c + v) = positions (fun x => K (x + a)) c := fun c => by
    funext b
    rcases b with b | b <;> simp [positions, v]
  have hC : (fun c => c + v) ⁻¹' circleConfigurations t s K =
      circleConfigurations t s fun x => K (x + a) := by
    ext c
    simp only [circleConfigurations, mem_preimage, mem_ofPred_eq, hpos]
    simp [v, sbtw_add_right]
  have hJ' : IsPullback D (fun x => K (x + a)) fun c => J (c + v) := by
    intro c hc T hT b hb
    rw [← hC] at hc
    have hdir : ∀ h c, circleDirection D (fun x => K (x + a)) h c = circleDirection D K h (c + v) :=
      fun h c => by simp only [circleDirection, hpos]
    have hmove : ∀ x : Config t s, move c x + v = move (c + v) x := fun x =>
      Prod.ext (funext fun l => add_right_comm _ _ _) (add_right_comm _ _ _)
    simp only [hdir, hmove] at hb ⊢
    exact hJ (c + v) hc T hT b hb
  rw [knotConfigurationIntegral_eq hD hK hJ, knotConfigurationIntegral_eq hD hK' hJ', ← hC]
  have hv : Measure.IsAddHaarMeasure (volume : Measure ((Fin s → Circle) × (Fin t → Space))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact (measurePreserving_add_right volume v).setIntegral_preimage_emb
    (MeasurableEquiv.addRight v).measurableEmbedding J _

end Checks.KnotIntegral

end
