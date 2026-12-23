/-
Orientation signs are locally constant in the path and along small changes of potential.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.NearbyTransport
import Canon.Lemmas.FloerApplications.Signs.Transport.PotentialSegment
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilySign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndSign

/-!
# Signs near a path

For a system of orientations of all tamed paths, a border that frames the operator of a fixed
representative at one member of a continuous family of tamed paths frames it at the nearby members
with the same sign: scaling them to the complex structure gives nearby paths of operators.  At one
path, potentials whose operators are near one that a border frames give that border one sign.

## Main results

* `FarFloer.Signs.eventually_sign_eq_of_continuousOn`: the sign is locally constant in the path.
* `FarFloer.Signs.exists_sign_eq_of_potentials`: it does not see small changes of the potential.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
  FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}

/-- The operator of a representative for a path, between the Banach spaces. -/
abbrev repLinOperator (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    StripW d →L[ℝ] StripE d :=
  TR.linOperator (lead r J) r.potential

/-- **The sign is locally constant in the path.**  A framing at one member of a continuous family
of tamed paths frames, with the same sign, at the nearby members. -/
theorem eventually_sign_eq_of_continuousOn
    (o : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ) (hF : F.ExtendsLocally)
    {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : ContinuousOn J K)
    (hJt : ∀ τ ∈ K, IsTamedPath Tα Tβ (J τ)) {τ₀ : P} (hτ₀ : τ₀ ∈ K) {r : StripRep d X}
    (hr : r.IsOver φ) {b : StripBorder d}
    (hb : b.IsFraming (r.operator (J τ₀)) (stripSections d) (stripTargets d) (stripForms d)) :
    ∀ᶠ τ in 𝓝[K] τ₀,
      b.IsFraming (r.operator (J τ)) (stripSections d) (stripTargets d) (stripForms d) ∧
        o.sign φ (J τ) r b = o.sign φ (J τ₀) r b := by
  have hI : complexPath d X ∈ {J | IsTamedPath Tα Tβ J} := (hJt τ₀ hτ₀).complex
  obtain ⟨hL, hLc⟩ := FloerAnalysis.Orientation.realises_scaled_family (r := fun _ => r)
    (P := P × ℝ) (K := K ×ˢ Icc (0 : ℝ) 1) (J := fun a => J a.1) (c := fun a => a.2)
    (g := fun _ => 0) hF (hK.prod isCompact_Icc) (hJ.comp continuous_fst.continuousOn
      fun a ha => ha.1) (fun a ha => hJt _ ha.1) continuous_snd.continuousOn (fun a ha => ha.2)
    continuousOn_const (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr)
    (isContinuousFamily_const hr)
  set L : P × ℝ → (StripW d →L[ℝ] StripE d) := fun a =>
    repLinOperator r (Scaling.scaledPath (fun _ _ => a.2) (J a.1))
  have hop : ∀ τ, ∀ c : ℝ, familyScaling r (fun _ => J τ) c =
      r.operator (Scaling.scaledPath (fun _ _ => c) (J τ)) := fun τ c =>
    fieldOperator_familyLead_const r _
  have hone : ∀ τ ∈ K, familyScaling r (fun _ => J τ) 1 = r.operator (J τ) := fun τ hτ => by
    rw [((hJt τ hτ).isTamedJoining 0).familyScaling_one, fieldOperator_familyLead_const]
  obtain ⟨f, hf⟩ := (hJt τ₀ hτ₀).complex.exists_framing hF hr
  obtain ⟨σ, hσ⟩ :=
    ((hJt τ₀ hτ₀).isTamedJoining 0).exists_transportSign_familyScaling hF hr f b
  have hc : ∀ τ ∈ K, ContinuousOn (fun c => L (τ, c)) (Icc 0 1) := fun τ hτ =>
    hLc.comp (continuous_const.prodMk continuous_id).continuousOn fun c hc => ⟨hτ, hc⟩
  obtain ⟨ε, hε, hnear⟩ := exists_transportSign_nearby (R := realisation d)
    (D₀ := fun c => familyScaling r (fun _ => J τ₀) c) (L₀ := fun c => L (τ₀, c))
    (fun c hc => by rw [hop]; exact (hL (τ₀, c) ⟨hτ₀, hc⟩).1)
    (fun c hc => (hL (τ₀, c) ⟨hτ₀, hc⟩).2) (hc τ₀ hτ₀)
    (by rw [familyScaling_zero]; exact hf) (by rw [hone τ₀ hτ₀]; exact hb) hσ
  have hclose : ∀ᶠ τ in 𝓝[K] τ₀, ∀ c ∈ Icc (0 : ℝ) 1, c ∈ Icc (0 : ℝ) 1 → τ ∈ K →
      ‖L (τ, c) - L (τ₀, c)‖ < ε := by
    rw [eventually_nhdsWithin_iff]
    refine (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun τ c => c ∈ Icc (0 : ℝ) 1 → τ ∈ K → ‖L (τ, c) - L (τ₀, c)‖ < ε)
      fun c hc => ?_).mono fun τ h hτ c hc' hcI _ => h c hc' hcI hτ
    have hd : ∀ᶠ a in 𝓝[K ×ˢ Icc (0 : ℝ) 1] (τ₀, c), dist (L a) (L (τ₀, c)) < ε / 2 :=
      (Metric.tendsto_nhds (α := StripW d →L[ℝ] StripE d)).1 (hLc (τ₀, c) ⟨hτ₀, hc⟩) (ε / 2)
        (half_pos hε)
    rw [eventually_nhdsWithin_iff] at hd
    have hd' : ∀ᶠ a : P × ℝ in 𝓝 (τ₀, c), a.2 ∈ Icc (0 : ℝ) 1 →
        dist (L (τ₀, a.2)) (L (τ₀, c)) < ε / 2 :=
      ((continuous_const.prodMk continuous_snd).tendsto' (τ₀, c) (τ₀, c) rfl).eventually hd
        |>.mono fun a ha h => ha ⟨hτ₀, h⟩
    filter_upwards [hd, hd'] with a ha ha' hc' hτ'
    have h₁ : dist (L a) (L (τ₀, c)) < ε / 2 := ha ⟨hτ', hc'⟩
    refine lt_of_eq_of_lt (dist_eq_norm (E := StripW d →L[ℝ] StripE d) _ _).symm ?_
    refine (dist_triangle_right _ _ (L (τ₀, c))).trans_lt ?_
    show dist (L a) _ + _ < ε
    linarith [ha' hc']
  filter_upwards [hclose, self_mem_nhdsWithin] with τ hτc hτ
  obtain ⟨h₀, h₁, hs⟩ := hnear (fun c => familyScaling r (fun _ => J τ) c) (fun c => L (τ, c))
    (fun c hc => by rw [hop]; exact (hL (τ, c) ⟨hτ, hc⟩).1)
    (fun c hc => (hL (τ, c) ⟨hτ, hc⟩).2) (hc τ hτ) fun c hc => hτc c hc hc hτ
  rw [hone τ hτ] at h₁
  rw [familyScaling_zero] at h₀
  refine ⟨h₁, ?_⟩
  rw [← familySign_const hI hF (hJt τ hτ) (hJt τ hτ) (fun c hc => (hJt τ hτ).scaled hc) hr h₁,
    ← familySign_const hI hF (hJt τ₀ hτ₀) (hJt τ₀ hτ₀) (fun c hc => (hJt τ₀ hτ₀).scaled hc) hr hb,
    familySign_eq hI hF ((hJt τ hτ).isTamedJoining 0) hr h₀ hs,
    familySign_eq hI hF ((hJt τ₀ hτ₀).isTamedJoining 0) hr hf hσ]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The operators are affine along a segment of potentials. -/
theorem repLinOperator_potentialSegment {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {r r' : StripRep d X} (hr : r.IsOver φ)
    (hr' : r'.IsOver φ) (hm : r'.map = r.map) (hf : r'.frame = r.frame)
    (hg : r'.coframe = r.coframe) (τ : ℝ) :
    repLinOperator (potentialSegment r r' τ) J =
      (1 - τ) • repLinOperator r J + τ • repLinOperator r' J := by
  have hlead : lead r' J = lead r J := by
    funext q
    show (r'.coframe q).comp ((GLUB.flatPath J q.1 (r'.map q)).comp (r'.frame q)) = _
    rw [hm, hf, hg]
    rfl
  have hb : ∀ {q : StripRep d X}, q.IsOver φ → ContinuousOn (lead q J) HeegaardFloer.strip ∧
      ContinuousOn q.potential HeegaardFloer.strip ∧
      ∃ C, ∀ z ∈ HeegaardFloer.strip, ‖lead q J z‖ ≤ C ∧ ‖q.potential z‖ ≤ C := fun {q} hq => by
    obtain ⟨hA, hB⟩ := hasUniformDerivBounds_coefficients hq hJ
    obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
    obtain ⟨CB, -, hCB⟩ := hB.exists_norm_le
    exact ⟨(hA.1 ()).continuousOn, (hB.1 ()).continuousOn, max CA CB, fun z hz =>
      ⟨(hCA () z hz).trans (le_max_left _ _), (hCB () z hz).trans (le_max_right _ _)⟩⟩
  obtain ⟨s₁, s₂, s₃⟩ := hb (isOver_potentialSegment hr hr' hm hf τ)
  obtain ⟨a₁, a₂, a₃⟩ := hb hr
  obtain ⟨b₁, b₂, b₃⟩ := hb hr'
  have hsl : lead (potentialSegment r r' τ) J = lead r J := rfl
  refine ContinuousLinearMap.ext fun w => Lp.ext ?_
  rw [add_apply, smul_apply, smul_apply]
  filter_upwards [TR.linOperator_ae_eq s₁ s₂ s₃ w, TR.linOperator_ae_eq a₁ a₂ a₃ w,
    TR.linOperator_ae_eq b₁ b₂ b₃ w,
    Lp.coeFn_add ((1 - τ) • repLinOperator r J w) (τ • repLinOperator r' J w),
    Lp.coeFn_smul (1 - τ) (repLinOperator r J w), Lp.coeFn_smul τ (repLinOperator r' J w)]
    with z e₁ e₂ e₃ e₄ e₅ e₆
  rw [e₁, e₄, Pi.add_apply, e₅, e₆, Pi.smul_apply, Pi.smul_apply, e₂, e₃, hsl, hlead,
    potential_potentialSegment]
  simp only [add_apply, smul_apply]
  module

/-- **Small changes of the potential keep the sign.**  Near an operator that a border frames, two
representatives of one path that differ in their potentials give the border one sign. -/
theorem exists_sign_eq_of_potentials
    (o : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ) (hF : F.ExtendsLocally)
    {D₀ : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {L₀ : StripW d →L[ℝ] StripE d}
    (hR : (realisation d).Realises D₀ L₀) (hL : L₀.IsFredholm) {b : StripBorder d}
    (hb : b.IsFraming D₀ (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ ε > 0, ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X), IsTamedPath Tα Tβ J →
      ∀ (r r' : StripRep d X), r.IsOver φ → r'.IsOver φ → r'.map = r.map → r'.frame = r.frame →
        r'.coframe = r.coframe → ‖repLinOperator r J - L₀‖ < ε →
        ‖repLinOperator r' J - L₀‖ < ε →
          b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
          b.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
            o.sign φ J r' b = o.sign φ J r b := by
  obtain ⟨ε, hε, hball⟩ := (Metric.eventually_nhds_iff (α := StripW d →L[ℝ] StripE d)).1
    (eventually_isFraming_of_realises hR hL hb)
  refine ⟨ε, hε, fun J hJ r r' hr hr' hm hf hg hn hn' => ?_⟩
  have hover := isOver_potentialSegment hr hr' hm hf
  have hreal := fun τ => hJ.realises two_lt_four four_ne_top hF (hover τ)
  have hfred := fun τ => hJ.isFredholm two_lt_four four_ne_top hF (hover τ)
  have haff := repLinOperator_potentialSegment hJ.1 hr hr' hm hf hg
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, b.IsFraming ((potentialSegment r r' τ).operator J)
      (stripSections d) (stripTargets d) (stripForms d) := fun τ hτ => by
    refine hball (y := repLinOperator (potentialSegment r r' τ) J) ?_ (hfred τ) _ (hreal τ)
    rw [haff]
    exact convex_ball L₀ ε (mem_ball_iff_norm.2 hn) (mem_ball_iff_norm.2 hn')
      (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hc : ContinuousOn (fun τ : ℝ => repLinOperator (potentialSegment r r' τ) J) (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn.congr fun τ _ => haff τ
  have h₀ := hseg 0 (left_mem_Icc.2 zero_le_one)
  have h₁ := hseg 1 (right_mem_Icc.2 zero_le_one)
  have hσ := FloerAnalysis.Orientation.transportSign_of_framing (realisation d)
    (fun τ _ => hreal τ) (fun τ _ => hfred τ) hc hseg
  have key := o.sign_transport φ (fun _ => J) (potentialSegment r r') b b 1
    (fun τ _ => ⟨hJ, hover τ⟩) continuousOn_const
    (isContinuousFamily_potentialSegment hr hr' hm hf) h₀ h₁ hσ
  rw [potentialSegment_zero] at key h₀
  rw [potentialSegment_one hm hf hg] at key h₁
  exact ⟨h₀, h₁, by rw [key, one_mul]⟩

end FarFloer.Signs

end
