/-
Complex frames carried along families of strips.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.FramedReps
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ChangePaths
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FamilyContinuity
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexFields
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Representative

/-!
# Complex frames along a class of strips

A frame along a strip is complex for a tamed path of almost complex structures when the path read in
it is `i`.  Such a frame is carried along every family of strips over one class whose ends are
fixed, with the same potential and the same limits at the ends.  So two strips over one class with
complex frames are joined, through strips with complex frames, to two with the same map.

## Main definitions

* `FloerAnalysis.Orientation.IsComplexRep`: strips with a complex frame.

## Main results

* `FloerAnalysis.Orientation.IsSteadyRepFamily.exists_complex`: the frame carried along a family.
* `FloerAnalysis.Orientation.exists_complexRep_map_eq`: two strips over one class.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FarFloer.Signs SeidelSmith.StripIndex

noncomputable section

namespace FloerAnalysis.Orientation

open ComplexFields

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {σ : ℤˣ}

/-- In the frame of `r` the path `K` of almost complex structures is the structure `i`. -/
def IsComplexRep (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) : Prop :=
  ∀ p ∈ strip, lead r K p = Gauge.mulI d

/-- On an edge the real vectors are totally real for a tamed path. -/
theorem isUnit_edgeMap_lead {r : StripRep d X} (hr : r.IsOver φ) (hK : IsTamedPath Tα Tβ K)
    {p : ℝ × ℝ} (hp : p ∈ strip) (he : p.1 = 0 ∨ p.1 = 1) :
    IsUnit (Gauge.edgeMap (lead r K p)) := by
  obtain ⟨β, hβ, hα, hβ'⟩ := hK.exists_form (r.map p)
  have hf : Function.Injective (r.frame p) :=
    (ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_frame hr hp)).1
  refine Gauge.isUnit_edgeMap (fun v hv => ?_) (isotropic_frame hr he hα hβ')
  rw [ContinuousLinearMap.bilinearComp_apply, ← mul_apply_eq_comp, frame_lead hr hp]
  exact (hβ p.1 hp.1).pos _ fun h => hv (hf (h.trans (map_zero _).symm))

/-- Along a steady family that starts with a complex frame the structures read in the frames are
complex fields. -/
theorem IsSteadyRepFamily.isComplexField {r : ℝ → StripRep d X} (hr : IsSteadyRepFamily φ r)
    (hK : IsTamedPath Tα Tβ K) (h₀ : IsComplexRep K (r 0)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsComplexField (lead (r τ) K) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hτr := hr.isOver τ hτ
  have key : ∀ {z : X} {σ : ℤˣ}, (r 0).HasEnd z σ → (r τ).HasEnd z σ →
      (∀ l, EndLimit ((r 0).frameInChart z) l σ → EndLimit ((r τ).frameInChart z) l σ) →
      EndLimit (lead (r τ) K) (fun _ => Gauge.mulI d) σ := by
    intro z σ he he' hl
    obtain ⟨R, l, hR, hlu, hm, hf, -⟩ := exists_rep_end (hr.isOver 0 h0) he
    obtain ⟨R', -, hR', -, hm', -, -⟩ := exists_rep_end hτr he'
    have h : EndLimit (lead (r 0) K) (fun _ => Gauge.mulI d) σ :=
      (EndLimit.const (Gauge.mulI d) σ).congr (T₀ := 0) fun p hp _ => h₀ p hp
    exact (endLimit_lead hK.1 hτr hm' ⟨R', hR'⟩ (hl l hf) hlu).congr_limit fun s hs =>
      h.unique (endLimit_lead hK.1 (hr.isOver 0 h0) hm ⟨R, hR⟩ hf hlu) hs
  refine ⟨((hasUniformDerivBounds_coefficients hτr hK.1).1.1 ()).of_le le_rfl,
    fun p hp => ContinuousLinearMap.ext fun v => lead_lead hτr hK.1 hp v,
    fun p hp he => isUnit_edgeMap_lead hτr hK hp he, fun σ => ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact key (hr.isOver 0 h0).2.2.2.2.2.2 hτr.2.2.2.2.2.2 (hr.right τ hτ)
  · exact key (hr.isOver 0 h0).2.2.2.2.2.1 hτr.2.2.2.2.2.1 (hr.left τ hτ)

/-! ### Changes of frame -/

/-- Uniformly continuous families with one limit at an end are uniformly close to it late. -/
theorem IsSupContinuous.exists_late {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℝ → ℝ × ℝ → F} {S : Set ℝ} (hS : IsCompact S) (hN : IsSupContinuous N S) {l : ℝ → F}
    (hl : ∀ τ ∈ S, EndLimit (N τ) l σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ τ ∈ S, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ‖N τ p - l p.1‖ ≤ ε := by
  refine hS.induction_on (p := fun S => ∃ R : ℝ, ∀ τ ∈ S, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
    ‖N τ p - l p.1‖ ≤ ε) ⟨0, fun τ hτ => absurd hτ (notMem_empty τ)⟩
    (fun s t hst ⟨R, hR⟩ => ⟨R, fun τ hτ => hR τ (hst hτ)⟩) ?_ fun τ₀ hτ₀ => ?_
  · rintro s t ⟨R, hR⟩ ⟨R', hR'⟩
    refine ⟨max R R', ?_⟩
    rintro τ (hτ | hτ) p hp hpR
    exacts [hR τ hτ p hp ((le_max_left _ _).trans hpR),
      hR' τ hτ p hp ((le_max_right _ _).trans hpR)]
  · obtain ⟨R, hR⟩ := (hl τ₀ hτ₀).exists_norm_sub_le (half_pos hε)
    exact ⟨_, hN τ₀ hτ₀ (ε / 2) (half_pos hε), R, fun τ hτ p hp hpR =>
      (norm_sub_le_norm_sub_add_norm_sub _ (N τ₀ p) _).trans
        ((add_le_add (hτ p hp) (hR p hp hpR)).trans_eq (add_halves ε))⟩

/-- A uniformly continuous family of continuous fields is continuous in all variables. -/
theorem IsSupContinuous.continuousOn {F : Type*} [NormedAddCommGroup F] {N : ℝ → ℝ × ℝ → F}
    {S : Set ℝ} (hN : IsSupContinuous N S) (h : ∀ τ ∈ S, ContinuousOn (N τ) strip) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => N a.1 a.2) (S ×ˢ strip) := by
  rintro ⟨τ₀, p₀⟩ ⟨hτ₀, hp₀⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : Tendsto Prod.fst (𝓝[S ×ˢ strip] (τ₀, p₀)) (𝓝[S] τ₀) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ ha => ha.1
  have h2 : Tendsto Prod.snd (𝓝[S ×ˢ strip] (τ₀, p₀)) (𝓝[strip] p₀) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun _ ha => ha.2
  filter_upwards [h1.eventually (hN τ₀ hτ₀ (ε / 3) (by positivity)),
    h2.eventually (Metric.tendsto_nhds.1 (h τ₀ hτ₀ p₀ hp₀) (ε / 3) (by positivity)),
    self_mem_nhdsWithin] with a h1 h2 ha
  have := dist_triangle (N a.1 a.2) (N τ₀ a.2) (N τ₀ p₀)
  have h3 := h1 a.2 ha.2
  rw [← dist_eq_norm] at h3
  linarith

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The frames of a family that settles uniformly at an end are uniformly close to their
limits. -/
theorem exists_frame_late {r : ℝ → StripRep d X} (hu : StripRep.HasUniformEnd r z σ)
    {l : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, EndLimit ((r τ).frameInChart z) (l τ) σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      ‖(r τ).frameInChart z p - l τ p.1‖ ≤ ε := by
  obtain ⟨R, hR⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨R, fun τ hτ p hp hpR => ?_⟩
  obtain ⟨T, hT⟩ := (hl τ hτ).exists_norm_sub_le (half_pos hε)
  have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max R T) = max R T := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h1 := (hR τ hτ p.1 hp.1 p.2 (((σ : ℤ) : ℝ) * max R T) hpR
    ((le_max_left _ _).trans_eq e.symm)).2.2.1
  have h2 := hT (p.1, ((σ : ℤ) : ℝ) * max R T) ⟨hp.1, mem_univ _⟩
    ((le_max_right _ _).trans_eq e.symm)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1.le h2).trans_eq
    (add_halves ε))

/-- **Changes of frame along a steady family** that tend to one at the ends give such a family. -/
theorem IsSteadyRepFamily.withFrame {r : ℝ → StripRep d X} (hr : IsSteadyRepFamily φ r)
    {N A B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hc : IsSupContinuous N (Icc 0 1))
    (hN : ∀ τ ∈ Icc (0 : ℝ) 1, Carries (N τ) (A τ) (B τ)) :
    IsSteadyRepFamily φ fun τ => withFrame (r τ) (N τ) (r τ).potential := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set q : ℝ → StripRep d X := fun τ => FarFloer.Signs.withFrame (r τ) (N τ) (r τ).potential
  have hlim : ∀ {z : X} {σ : ℤˣ} {l}, ∀ τ ∈ Icc (0 : ℝ) 1, EndLimit ((r τ).frameInChart z) l σ →
      EndLimit ((q τ).frameInChart z) l σ := fun {z σ l} τ hτ h =>
    (h.mul ((hN τ hτ).endLimit σ)).congr_limit fun s _ => (mul_one (l s)).symm
  have hback : ∀ {z : X} {σ : ℤˣ} {l}, EndLimit ((q 0).frameInChart z) l σ →
      EndLimit ((r 0).frameInChart z) l σ := fun {z σ l} h =>
    ((h.mul ((hN 0 h0).inverse.endLimit σ)).congr (T₀ := 0) fun p hp _ => by
      show _ = (r 0).frameInChart z p * N 0 p * Ring.inverse (N 0 p)
      rw [mul_assoc, Ring.mul_inverse_cancel _ ((hN 0 h0).isUnit p hp), mul_one]).congr_limit
        fun s _ => (mul_one (l s)).symm
  have hend : ∀ {z : X} {σ : ℤˣ}, ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ → (q τ).HasEnd z σ :=
    fun {z σ} τ hτ he => by
      obtain ⟨R, l, hR, hl, hm, hf, hp⟩ := exists_rep_end (hr.isOver τ hτ) he
      exact hasEnd_of_endLimits (R := R) hR hl hm (hlim τ hτ hf) hp
  have huni : ∀ {z : X} {σ : ℤˣ}, (r 0).HasEnd z σ → StripRep.HasUniformEnd r z σ →
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ l, EndLimit ((r 0).frameInChart z) l σ →
        EndLimit ((r τ).frameInChart z) l σ) → StripRep.HasUniformEnd q z σ := by
    intro z σ he hu hl ε hε
    obtain ⟨-, l, -, -, -, hf, -⟩ := exists_rep_end (hr.isOver 0 h0) he
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf.contDiffOn_limit.continuousOn
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 h0)
    set η := min 1 (ε / (3 * (L + 2)))
    have hη : 0 < η := lt_min one_pos (by positivity)
    obtain ⟨R₁, h₁⟩ := hu ε hε
    obtain ⟨R₂, h₂⟩ := exists_frame_late hu (fun τ hτ => hl τ hτ l hf) hη
    obtain ⟨R₃, h₃⟩ := hc.exists_late isCompact_Icc (fun τ hτ => (hN τ hτ).endLimit σ) hη
    have key : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, max R₂ R₃ ≤ ((σ : ℤ) : ℝ) * p.2 →
        ‖(q τ).frameInChart z p - l p.1‖ ≤ ε / 3 := by
      intro τ hτ p hp hpR
      have e₂ := h₂ τ hτ p hp ((le_max_left _ _).trans hpR)
      have e₃ := h₃ τ hτ p hp ((le_max_right _ _).trans hpR)
      have e : (q τ).frameInChart z p - l p.1 =
          ((r τ).frameInChart z p - l p.1) * (N τ p - 1) + ((r τ).frameInChart z p - l p.1) +
            l p.1 * (N τ p - 1) := by
        show (r τ).frameInChart z p * N τ p - l p.1 = _
        simp only [mul_sub, sub_mul, mul_one]
        abel
      rw [e]
      refine norm_add₃_le.trans ?_
      calc _ ≤ η * 1 + η + L * η := add_le_add_three ((norm_mul_le _ _).trans
            (mul_le_mul e₂ (e₃.trans (min_le_left _ _)) (norm_nonneg _) hη.le)) e₂
            ((norm_mul_le _ _).trans (mul_le_mul (hL _ hp.1) e₃ (norm_nonneg _) hL0))
        _ = η * (L + 2) := by ring
        _ ≤ ε / (3 * (L + 2)) * (L + 2) := by gcongr; exact min_le_right _ _
        _ = ε / 3 := by field_simp
    refine ⟨max R₁ (max R₂ R₃), fun τ hτ s hs t t' ht ht' => ?_⟩
    obtain ⟨k₁, k₂, -, k₄⟩ := h₁ τ hτ s hs t t' ((le_max_left _ _).trans ht)
      ((le_max_left _ _).trans ht')
    refine ⟨k₁, k₂, ?_, k₄⟩
    have a₁ := key τ hτ (s, t) ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht)
    have a₂ := key τ hτ (s, t') ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht')
    rw [norm_sub_rev] at a₂
    have := norm_sub_le_norm_sub_add_norm_sub ((q τ).frameInChart z (s, t)) (l s)
      ((q τ).frameInChart z (s, t'))
    linarith
  have h0r := hr.isOver 0 h0
  obtain ⟨hc1, hc2, hcx, hcy⟩ := hr.isContinuousFamily
  refine ⟨fun τ hτ => ?_, ⟨?_, hc2, huni h0r.2.2.2.2.2.1 hcx hr.left,
    huni h0r.2.2.2.2.2.2 hcy hr.right⟩, fun τ hτ => hr.potential_eq τ hτ,
    fun τ hτ l h => hlim τ hτ (hr.left τ hτ l (hback h)),
    fun τ hτ l h => hlim τ hτ (hr.right τ hτ l (hback h))⟩
  · have hτr := hr.isOver τ hτ
    have h := hN τ hτ
    have himg : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
        (q τ).frame p '' realVectors d = (r τ).frame p '' realVectors d := fun p hp he => by
      show (fun v => (r τ).frame p (N τ p v)) '' realVectors d = _
      rw [← image_image (fun v => (r τ).frame p v), h.image_realVectors hp he]
    exact isOver_withFrame hτr h.contDiffOn h.isUnit hτr.2.2.2.1
      (fun t => ⟨(himg (1, t) ⟨h1, mem_univ _⟩ (Or.inr rfl)).trans (hτr.2.2.2.2.1 t).1,
        (himg (0, t) ⟨h0, mem_univ _⟩ (Or.inl rfl)).trans (hτr.2.2.2.2.1 t).2⟩)
      (hend τ hτ hτr.2.2.2.2.2.1) (hend τ hτ hτr.2.2.2.2.2.2)
  · exact hc1.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1, N a.1 a.2.1 a.2.2))
      ((continuous_fst.continuousOn).prodMk
        (((continuous_fst.comp continuous_snd).continuousOn).prodMk
          (((hc.continuousOn fun τ hτ => (hN τ hτ).contDiffOn.continuousOn).comp
            (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1))
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
            fun a ha => ⟨ha.1, ha.2.1⟩).clm_apply
              (continuous_snd.comp continuous_snd).continuousOn)))
      fun a ha => ⟨ha.1, ha.2.1, mem_univ _⟩

/-- **A complex frame carried along.** The members of a steady family that starts with a complex
frame have complex frames, which vary continuously. -/
theorem IsSteadyRepFamily.exists_complex {r : ℝ → StripRep d X} (hr : IsSteadyRepFamily φ r)
    (hK : IsTamedPath Tα Tβ K) (h₀ : IsComplexRep K (r 0)) :
    ∃ q : ℝ → StripRep d X, IsSteadyRepFamily φ q ∧ q 0 = r 0 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, IsComplexRep K (q τ) ∧ (q τ).map = (r τ).map := by
  have hA : ∀ τ ∈ Icc (0 : ℝ) 1, IsComplexField (lead (r τ) K) := fun τ hτ =>
    hr.isComplexField hK h₀ hτ
  have hc : IsSupContinuous (fun τ => lead (r τ) K) (Icc 0 1) :=
    isSupContinuous_lead (g := id) (J := fun _ => K) continuousOn_id (mapsTo_id _) hr.isOver
      hr.isContinuousFamily (continuousOn_coefficients_of_continuousOn continuousOn_const
        fun _ _ => hK.1) isCompact_Icc
  obtain ⟨N, hNc, hN0, hN⟩ := exists_carries hA hc
  refine ⟨_, hr.withFrame hNc hN, ?_, fun τ hτ => ⟨fun p hp => ?_, rfl⟩⟩
  · rw [hN0]
    exact Prod.ext rfl (Prod.ext (funext fun p => mul_one ((r 0).frame p)) (Prod.ext
      (funext fun p => (congrArg (· * (r 0).coframe p) (Ring.inverse_one _)).trans
        (one_mul _)) rfl))
  · show Ring.inverse (N τ p) * (lead (r τ) K p * N τ p) = _
    rw [(hN τ hτ).mul_eq p hp, ← mul_assoc, Ring.inverse_mul_cancel _ ((hN τ hτ).isUnit p hp),
      one_mul]
    exact h₀ p hp

/-- What is passed on along families with complex frames is kept by moves. -/
theorem isKeptByFlatMoves_complex [T2Space X] (hK : IsTamedPath Tα Tβ K) {P : StripRep d X → Prop}
    (hP : ∀ r : ℝ → StripRep d X, IsSteadyRepFamily φ r →
      (∀ τ ∈ Icc (0 : ℝ) 1, IsComplexRep K (r τ)) → P (r 0) → P (r 1)) :
    IsKeptByFlatMoves φ fun r => IsComplexRep K r ∧ P r := by
  rintro r hr ⟨hrK, h⟩ χ v hv
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : moved r χ (v 0) = r := by rw [hv.map_zero, moved_self hv.mem_maximalAtlas]
  obtain ⟨q, hq, hq0, hqK⟩ := (hv.isSteadyRepFamily hr).exists_complex hK (h0.symm ▸ hrK)
  exact ⟨q 1, hq.isOver 1 h1, (hqK 1 h1).2, (hqK 1 h1).1,
    hP q hq (fun τ hτ => (hqK τ hτ).1) (by rwa [hq0, h0])⟩

/-- **Two strips over one class** with complex frames are joined, through families of such strips
with one potential and fixed ends, to two with the same map. -/
theorem exists_complexRep_map_eq [T2Space X] {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    (hfl : HasFlatCharts (d := d) Tα Tβ) (hK : IsTamedPath Tα Tβ K) {P P' : StripRep d X → Prop}
    (hP : ∀ r : ℝ → StripRep d X, IsSteadyRepFamily φ r →
      (∀ τ ∈ Icc (0 : ℝ) 1, IsComplexRep K (r τ)) → P (r 0) → P (r 1))
    (hP' : ∀ r : ℝ → StripRep d X, IsSteadyRepFamily φ r →
      (∀ τ ∈ Icc (0 : ℝ) 1, IsComplexRep K (r τ)) → P' (r 0) → P' (r 1))
    {r r' : StripRep d X} (hr : r.IsOver φ) (hr' : r'.IsOver φ) (hrK : IsComplexRep K r)
    (hrK' : IsComplexRep K r') (h : P r) (h' : P' r') :
    ∃ q q' : StripRep d X, q.IsOver φ ∧ q'.IsOver φ ∧ (∀ p ∈ strip, q'.map p = q.map p) ∧
      (IsComplexRep K q ∧ P q) ∧ IsComplexRep K q' ∧ P' q' :=
  exists_rep_map_eq hfl (isKeptByFlatMoves_complex hK hP) (isKeptByFlatMoves_complex hK hP') hr hr'
    ⟨hrK, h⟩ ⟨hrK', h'⟩

end FloerAnalysis.Orientation
