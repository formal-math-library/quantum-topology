/-
Near a member of a family on the triangle a framing keeps its sign in the gauges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.PotentialNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Sign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldFraming

/-!
# The sign in gauges near a member

Let a continuous family on the triangle have a complex family of structures and let a border
frame a member whose map is Fredholm.  For a member nearby there is a gauge near the given one,
the segment between the two operators in gauges stays near the first, so the border frames all of
it and the orientation of the normal forms is constant along it: the sign in gauges is the same.

## Main results

* `FarFloer.Signs.IsTriangleField.congr`: coefficient fields are given by their values on the
  triangle.
* `FarFloer.Signs.eventually_triangleGaugeSign_eq`: the sign is locally constant.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (halfStrip)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip halfStrip_subset_strip)
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint scaleBy triangleOperator
  triangleSections triangleTargets triangleForms IsOverTriangle IsContinuousTriangleFamily)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Coefficient fields are given by their values on the triangle. -/
theorem IsTriangleField.congr {A B A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsTriangleField A B) (hA : EqOn A' A triangleStrip) (hB : EqOn B' B triangleStrip) :
    IsTriangleField A' B' := by
  have hend : ∀ (σ : ℤˣ) {T : ℝ}, ∀ p ∈ halfStrip (max T 1), endMap σ p ∈ triangleStrip :=
    fun σ T p hp => ⟨endMap_mem_strip σ (halfStrip_subset_strip _ hp), fun e => by
      have h2 : (1 : ℝ) ≤ p.2 := (le_max_right T 1).trans hp.2
      have := congrArg Prod.snd (mem_singleton_iff.1 e)
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply] at this <;> linarith⟩
  refine ⟨h.contDiffOn_lead.congr hA, h.contDiffOn_zero.congr hB,
    fun x hx v => by rw [hA hx]; exact h.sq x hx v,
    h.injective.imp fun k hk x hx he v => by rw [hA hx]; exact hk x hx he v,
    fun σ => ?_, ?_⟩
  · obtain ⟨T, h1, h2⟩ := h.stripBounds σ
    exact ⟨max T 1, FloerAnalysis.Transverse.hasBoundedDerivs_congr
        (FloerAnalysis.Transverse.hasBoundedDerivs_mono (le_max_left _ _) h1)
        fun p hp => hA (hend σ p hp),
      FloerAnalysis.Transverse.hasBoundedDerivs_congr
        (FloerAnalysis.Transverse.hasBoundedDerivs_mono (le_max_left _ _) h2)
        fun p hp => hB (hend σ p hp)⟩
  · obtain ⟨T, h1, h2⟩ := h.cornerBounds
    have hc : ∀ p ∈ halfStrip (max T 1), cornerPoint (endMap (-1) p) ∈ triangleStrip := fun p hp =>
      (cornerPoint_mem (endMap_mem_strip (-1) (halfStrip_subset_strip _ hp)) (by
        simp [endMap_apply]
        linarith [(le_max_right T 1).trans hp.2])).1
    exact ⟨max T 1, FloerAnalysis.Transverse.hasBoundedDerivs_congr
        (FloerAnalysis.Transverse.hasBoundedDerivs_mono (le_max_left _ _) h1)
        fun p hp => hA (hc p hp),
      FloerAnalysis.Transverse.hasBoundedDerivs_congr
        (FloerAnalysis.Transverse.hasBoundedDerivs_mono (le_max_left _ _) h2) fun p hp => by
          simp only [Function.comp_apply, cornerField, hA (hc p hp), hB (hc p hp)]⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ Tγ : Set X} {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {r : ℝ → StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **The sign in gauges is locally constant** along the members that a border frames. -/
theorem eventually_triangleGaugeSign_eq (hF : F.ExtendsLocally)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) K ψ)
    (hc : IsContinuousTriangleFamily r (fun _ => K) x y v) (hK : IsComplexFamily K)
    (hsgn : IsTriangleModelSigns sgn)
    (hfred : ∀ τ ∈ Icc (0 : ℝ) 1, (triangleFieldMap d
      (ContactIndependence.frameStructure (r τ) K) (r τ).potential).IsFredholm)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {k : ℤ}
    {G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG₀ : IsTriangleGauge F (r τ₀) x y v k G₀)
    {f : StripBorder d}
    (hf : f.IsFraming (triangleOperator (r τ₀) K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∀ k' G', IsTriangleGauge F (r τ) x y v k' G' →
      f.IsFraming (triangleOperator (r τ) K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
      triangleGaugeSign sgn F (r τ) x y v k' G' f =
        triangleGaugeSign sgn F (r τ₀) x y v k G₀ f := by
  have hlead : EqOn (ContactIndependence.frameStructure (r τ₀) K) (gaugedLead G₀)
      triangleStrip := fun p hp => by
    rw [hG₀.gaugedLead_eq (hr τ₀ hτ₀) hp, hK.frameStructure_eq hp]
  have h₀ := hG₀.isGaugedFields (hr τ₀ hτ₀) hK
  have hA₀ : IsTriangleField (ContactIndependence.frameStructure (r τ₀) K) (r τ₀).potential :=
    h₀.isTriangleField.congr hlead fun _ _ => rfl
  obtain ⟨η, hη, hnear⟩ := hA₀.exists_isFraming_near (hfred τ₀ hτ₀) hf
  obtain ⟨C₀, hC₀1, hC₀⟩ := h₀.exists_dataBound
  set C := max C₀ ‖FloerAnalysis.Gauge.mulI d‖
  have hC1 : 1 ≤ C := hC₀1.trans (le_max_left _ _)
  have hC : 0 < C := lt_of_lt_of_le one_pos hC1
  have hb : ∀ p ∈ triangleStrip, ‖G₀ p‖ ≤ C ∧ ‖Ring.inverse (G₀ p)‖ ≤ C ∧
      ‖triangleWeight p • (r τ₀).potential p‖ ≤ C := fun p hp =>
    ⟨(hC₀ p hp).1.trans (le_max_left _ _), (hC₀ p hp).2.1.trans (le_max_left _ _),
      (hC₀ p hp).2.2.1.trans (le_max_left _ _)⟩
  set δ := min (1 / (2 * C)) (η / (3000 * C ^ 10))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hCδ : C * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans_eq
    (by field_simp)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; linarith)
  have hηδ : 3000 * C ^ 10 * δ ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  obtain ⟨m, T, hm, hm1, hm0, hmc⟩ := exists_cornerMixing
  filter_upwards [self_mem_nhdsWithin, hG₀.eventually_exists_gauge hF hr hc hK hτ₀ hδ,
    hG₀.eventually_forall_weightedPotential_le hF hr hc hK hτ₀ hδ]
    with τ hτ ⟨G, hG, hGn⟩ hpot k' G' hG' hfτ
  rw [triangleGaugeSign_eq_triangleGaugeSign (hr τ hτ) hK hsgn hG hG' hfτ]
  obtain ⟨ha, hb', hc'⟩ := isGeneric_corners (F := F) (hr τ₀ hτ₀) k
  have hs := hsgn _ _ _ ha hb' hc'
  have h₁ := hG.isGaugedFields (hr τ hτ) hK
  set Q₀ := G₀
  set B₀ := (r τ₀).potential
  set B₁ := (r τ).potential
  have hclose : ∀ p ∈ triangleStrip, ‖G p - Q₀ p‖ ≤ δ ∧ ‖triangleWeight p • (B₁ p - B₀ p)‖ ≤ δ :=
    fun p hp => ⟨hGn p hp, hpot p hp⟩
  have hC' : ∀ p ∈ triangleStrip, ‖G p - Q₀ p‖ ≤ δ ∧ ‖Ring.inverse (Q₀ p)‖ ≤ C := fun p hp =>
    ⟨hGn p hp, (hb p hp).2.1⟩
  -- the members of the segment are framed by the border
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, IsGaugedFields (F.ab.angle x) (F.bc.angle y)
      (shiftEnd k (F.ac.angle v)) (gaugeSegment Q₀ G u) (segmentTerm m Q₀ B₀ G B₁ u) := fun u hu =>
    h₀.segment hm hm0 hmc h₁ hC' hCδ hu
  have hfr : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTriangleFraming (changeBorder (gaugeSegment Q₀ G u)
        (fun p => Ring.inverse (gaugeSegment Q₀ G u p)) f)
        (gaugedPotential (gaugeSegment Q₀ G u) (segmentTerm m Q₀ B₀ G B₁ u)) := fun u hu => by
    refine (hseg u hu).isTriangleFraming (hnear _ _ (hseg u hu).isTriangleField fun p hp => ?_).2
    obtain ⟨e1, e2⟩ := h₀.segment_near h₁ hm1 hC1 (le_max_right _ _) hδ1 hCδ hb hclose hu hp
    refine ⟨?_, e2.trans hηδ⟩
    rw [hlead hp]
    refine e1.trans (le_trans ?_ hηδ)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hC1 (by norm_num)) (by positivity) (by norm_num)) hδ.le
  obtain ⟨hGc, hHc⟩ := h₀.isSupContinuous_gaugeSegment h₁ hC' hCδ
  have hx : ∀ A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), EqOn (extendOne A) A triangleStrip :=
    fun A p hp => extendOne_of_mem hp
  have key := hs.fieldMul_eq ha hb' hc' (fun u hu => (hseg u hu).isPotential)
    (h₀.isTriangleSupContinuous_segmentPotential h₁ hm1 hC' hCδ) hGc hHc f hf.1 hf.2.1
    fun u hu => by
      show IsTriangleFraming (changeBorder _ _ f) _
      rw [changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _)]
      exact hfr u hu
  change sgn _ _ _ _ (changeBorder _ _ f) = sgn _ _ _ _ (changeBorder _ _ f) at key
  rw [changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _),
    changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _)] at key
  -- the ends of the segment
  have q0 : gaugeSegment Q₀ G 0 = Q₀ := funext fun p => by simp only [gaugeSegment]; module
  have q1 : gaugeSegment Q₀ G 1 = G := funext fun p => by simp only [gaugeSegment]; module
  have hend : ∀ S X Y Z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ((1 - (0 : ℝ)) • X + (0 : ℝ) • Y + S * ((1 - (0 : ℝ)) • 0 + (0 : ℝ) • Z) = X) ∧
      ((1 - (1 : ℝ)) • Y + (1 : ℝ) • X + S * ((1 - (1 : ℝ)) • Z + (1 : ℝ) • 0) = X) :=
    fun S X Y Z => by
    rw [show (1 - (0 : ℝ)) • (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) + (0 : ℝ) • Z = 0 by module,
      show (1 - (1 : ℝ)) • Z + (1 : ℝ) • (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 0 by module,
      mul_zero]
    constructor <;> module
  have p0 : EqOn (gaugePotential (r τ₀) Q₀)
      (gaugedPotential (gaugeSegment Q₀ G 0) (segmentTerm m Q₀ B₀ G B₁ 0)) triangleStrip :=
    fun p hp => by
      rw [← hG₀.gaugedPotential_eq (hr τ₀ hτ₀) hp, gaugedPotential, gaugedPotential, segmentTerm,
        q0]
      simp only [sub_self (gaugedLead Q₀ p), zero_mul]
      rw [(hend _ _ _ _).1, mul_assoc (B₀ p * Q₀ p), Ring.inverse_mul_cancel _ (hG₀.isUnit hp),
        mul_one]
  have p1 : EqOn (gaugePotential (r τ) G)
      (gaugedPotential (gaugeSegment Q₀ G 1) (segmentTerm m Q₀ B₀ G B₁ 1)) triangleStrip :=
    fun p hp => by
      rw [← hG.gaugedPotential_eq (hr τ hτ) hp, gaugedPotential, gaugedPotential, segmentTerm,
        q1]
      simp only [sub_self (gaugedLead G p), zero_mul]
      rw [(hend _ _ _ _).2, mul_assoc (B₁ p * G p), Ring.inverse_mul_cancel _ (hG.isUnit hp),
        mul_one]
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have f0 := hfr 0 m0
  have f1 := hfr 1 m1
  rw [q0] at f0
  rw [q1] at f1
  simp only [triangleGaugeSign]
  rw [hs.congr ha hb' hc' (hseg 1 m1).isPotential p1 (by rw [q1]; exact f1),
    hs.congr ha hb' hc' (hseg 0 m0).isPotential p0 (by rw [q0]; exact f0)]
  rw [q0, q1] at key
  rw [q0, q1]
  exact key

end FarFloer.Signs
