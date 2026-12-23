/-
Two positively oriented coordinates at a member grow together.
-/
import Canon.Lemmas.FloerApplications.Signs.KernelSign
import Canon.Lemmas.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate

/-!
# Coordinates of one orientation agree

Two forms at points of the sections of one member, seen at two times in two charts, give two
coordinates.  The second is a function of the first, and its derivative is the value of the second
form on the kernel vector of the first, carried by the change of frame.  If both forms orient the
linearisation by the same sign this derivative is positive.

## Main results

* `FarFloer.Signs.exists_nhds_order_iff`: the two coordinates order the nearby members alike.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (fieldOperator sectionSubmodule targetSubmodule sectionEmb evalAt)

noncomputable section

namespace FarFloer.Signs

/-- Near a point where the strict derivative is positive a function of the real line preserves
the order. -/
theorem exists_nhds_strictMonoOn {G : ℝ → ℝ} {m t₀ : ℝ} (h : HasStrictDerivAt G m t₀)
    (hm : 0 < m) : ∃ N ∈ 𝓝 t₀, StrictMonoOn G N := by
  have hev := h.isLittleO.def (half_pos hm)
  rw [nhds_prod_eq] at hev
  obtain ⟨N, hN, hNsub⟩ := Filter.mem_prod_self_iff.1 hev
  refine ⟨N, hN, fun s hs t ht hst => ?_⟩
  have hb : ‖G t - G s - (t - s) • m‖ ≤ m / 2 * ‖t - s‖ := hNsub (mk_mem_prod ht hs)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hst), smul_eq_mul] at hb
  nlinarith [(abs_le.1 hb).1]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}

/-- A kernel vector on which a form is positive is carried by the change of frame to one on which
every form of the same orientation is positive. -/
theorem pos_reframe (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    {L L' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hL : Orientation.IsTamedJoining Tα Tβ L T)
    {S : ℝ} (hL' : Orientation.IsTamedJoining Tα Tβ L' S) {r r' : StripRep d X} {c : ℝ}
    (hLc : (fun t => L (t - c)) = L') (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ q ∈ HeegaardFloer.strip, r'.map q = r.map (q.1, q.2 - c))
    (hl : IsFamilyLinearization r fun s t => L t s)
    (hl' : IsFamilyLinearization r' fun s t => L' t s) {p₀ p₀' : ℝ × ℝ}
    {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (evalBorder p₀ ℓ).IsFraming (fieldOperator (Orientation.familyLead r L) r.potential)
      (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (evalBorder p₀' ℓ').IsFraming
      (fieldOperator (Orientation.familyLead r' L') r'.potential)
      (stripSections d) (stripTargets d) (stripForms d))
    (he : Orientation.familySign o φ r' L' (evalBorder p₀' ℓ') =
      Orientation.familySign o φ r L (evalBorder p₀ ℓ))
    {η : ℝ × ℝ → Fin d → ℂ} (hη : η ∈ stripSections d)
    (hDη : fieldOperator (Orientation.familyLead r L) r.potential η = 0)
    (hpos : 0 < ℓ (η p₀)) : 0 < ℓ' (r.reframe r' c η p₀') := by
  subst hLc
  have hv : r.reframe r' c η ∈ stripSections d :=
    Orientation.reframe_mem_stripSections (Orientation.isSmoothlyOver_of_isOver hr)
      (Orientation.isSmoothlyOver_of_isOver hr') hm hη
  have hDv : fieldOperator (Orientation.familyLead r' fun t => L (t - c)) r'.potential
      (r.reframe r' c η) = 0 := by
    funext q
    by_cases hq : q ∈ HeegaardFloer.strip
    · rw [operator_reframe_family hL hr hr' hm hl hl' η hη q hq, StripRep.reframe, hDη]
      simp
    · exact Orientation.fieldOperator_of_notMem _ _ _ hq
  refine pos_of_familySign_eq (o := o) (φ := φ)
    (b := (evalBorder p₀ ℓ).transport (r.reframe r' c) (r'.reframe r (-c)))
    (b' := evalBorder p₀' ℓ') hI hF hL' hr'
    (isFraming_reframe_family hF hL hr hr' hm hl hl' hb) rfl rfl hv hDv hb' rfl rfl
    (he.trans (familySign_eq_of_isFamilyLinearization (o := o) hI hF hL hr hr' hm hl hl' hb).symm)
    (i := (0 : Fin 1)) ?_ (0 : Fin 1)
  show 0 < ℓ (r'.reframe r (-c) (r.reframe r' c η) p₀)
  rwa [Orientation.reframe_reframe hr hr' hη.1.1]

/-- **Coordinates of one orientation order the nearby members alike.** -/
theorem exists_nhds_order_iff (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : IsStraightJoining Tα Tβ K T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsmooth : ∀ τ : ℝ, ∀ v ∈ discs (fun t => K (t + τ)) Tα Tβ (a : X) a' φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v (a : X) a')
    (w : discs K Tα Tβ (a : X) a' φ) {τ τ' : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hc' : IsDiscChart Tα Tβ (a : X) a' Φ' Ψ' V' W' ρ' R') {ξ ξ' : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w.1)) (hξ' : IsSectionOf Φ' ρ' ξ' (translate τ' w.1))
    {p₀ p₀' : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip) (hp₀' : p₀' ∈ HeegaardFloer.strip)
    {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ v, ℓ (CR.rep v p₀)))
    (hb' : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ' fun t => K (t + τ')) ξ' v, ℓ' (CR.rep v p₀')))
    (he : Orientation.familySign o φ (memberRep Φ' (fun t => K (t + τ')) (CR.rep ξ'))
        (fun t => K (t + τ')) (evalBorder p₀' ℓ') =
      Orientation.familySign o φ (memberRep Φ (fun t => K (t + τ)) (CR.rep ξ))
        (fun t => K (t + τ)) (evalBorder p₀ ℓ)) :
    ∃ N ∈ 𝓝 w, ∀ u ∈ N, ∀ v ∈ N,
      coordinate Ψ p₀ ℓ τ u.1 < coordinate Ψ p₀ ℓ τ v.1 ↔
        coordinate Ψ' p₀' ℓ' τ' u.1 < coordinate Ψ' p₀' ℓ' τ' v.1 := by
  obtain ⟨hsm, hen⟩ := hsmooth τ _ (moveMember hK τ w).2
  have hf := isDecayingSection_rep hc hsm hen hξ
  obtain ⟨hsm', hen'⟩ := hsmooth τ' _ (moveMember hK τ' w).2
  have hf' := isDecayingSection_rep hc' hsm' hen' hξ'
  have hM := isMemberRep_chartMember hK hc w.2 hf hξ
  have hM' := isMemberRep_chartMember hK hc' w.2 hf' hξ'
  have hm : ∀ q ∈ HeegaardFloer.strip,
      (memberRep Φ' (fun t => K (t + τ')) (CR.rep ξ')).map q =
        (memberRep Φ (fun t => K (t + τ)) (CR.rep ξ)).map (q.1, q.2 - (τ - τ')) := fun q hq => by
    rw [hM'.map_eq q hq, hM.map_eq (q.1, q.2 - (τ - τ')) ⟨hq.1, mem_univ _⟩]
    exact congrArg (stripForm w.1) (Prod.ext rfl (by ring))
  -- the inverse and the kernel vector
  obtain ⟨g, η, hg, hg0, hη, hη1, hsec⟩ := exists_section_inverse hp hp' hF hK τ hc (hsmooth τ) w
    hξ hp₀ hb
  obtain ⟨hηs, hDη⟩ := kernel_mem_stripSections hp hp' hF (hK.moved τ) hc
    (isWhitneyDisk_moveMember hK w) hf hξ.2 hη
  have hpos : 0 < ℓ' ((memberRep Φ (fun t => K (t + τ)) (CR.rep ξ)).reframe
      (memberRep Φ' (fun t => K (t + τ')) (CR.rep ξ')) (τ - τ') (CR.rep η) p₀') :=
    pos_reframe hI hF (hK.moved τ).toIsTamedJoining (hK.moved τ').toIsTamedJoining
      (funext fun t => congrArg K (by ring)) hM.isOver hM'.isOver hm hM.linearization
      hM'.linearization
      ((hK.moved τ).isFraming_memberRep_eval hp hp' hF hc (isWhitneyDisk_moveMember hK w) hf hξ.2
        hp₀ hb)
      ((hK.moved τ').isFraming_memberRep_eval hp hp' hF hc' (isWhitneyDisk_moveMember hK w) hf'
        hξ'.2 hp₀' hb') he hηs hDη (hη1.symm ▸ one_pos)
  -- the second coordinate as a function of the first
  obtain ⟨p₁, hp₁d⟩ : ∃ q : ℝ × ℝ, q = (p₀'.1, p₀'.2 - (τ - τ')) := ⟨_, rfl⟩
  have hp₁ : p₁ ∈ HeegaardFloer.strip := hp₁d ▸ ⟨hp₀'.1, mem_univ _⟩
  let G := fun t => ℓ' (Ψ' (p₀', Φ (p₁, evalAt hp hp' ⟨p₁, hp₁⟩ (g t))))
  have hV : (p₁, CR.rep ξ p₁) ∈ V := hc.subset_source ⟨hp₁, hξ.mem_ball _⟩
  have hmem : Φ (p₁, CR.rep ξ p₁) = Φ' (p₀', CR.rep ξ' p₀') := hp₁d ▸ (hm p₀' hp₀').symm
  obtain ⟨hW', hΨ'⟩ := hξ'.eq_inverse hc' hp₀'
  rw [hξ'.2 p₀' hp₀', ← hmem] at hW' hΨ'
  obtain ⟨D, hD, hDeq⟩ := fibreDeriv_comp_fderiv hc hc' hV hW'
  rw [hΨ'] at hDeq
  have hG : HasStrictDerivAt G (ℓ' (D (CR.rep η p₁))) (coordinate Ψ p₀ ℓ τ w.1) := by
    have h1 := ((evalAt hp hp' ⟨p₁, hp₁⟩).hasStrictFDerivAt.comp_hasStrictDerivAt _ hg)
    have hat : evalAt hp hp' ⟨p₁, hp₁⟩ (g (coordinate Ψ p₀ ℓ τ w.1)) = CR.rep ξ p₁ := by
      rw [hg0]; rfl
    have h2 := (ℓ'.hasStrictFDerivAt.comp _ hD).comp_hasStrictDerivAt_of_eq _ h1 hat.symm
    exact h2
  obtain ⟨N, hN, hmono⟩ := exists_nhds_strictMonoOn hG (by rw [hDeq, hp₁d]; exact hpos)
  have hev : ∀ᶠ u in 𝓝 w, coordinate Ψ p₀ ℓ τ u.1 ∈ N ∧
      coordinate Ψ' p₀' ℓ' τ' u.1 = G (coordinate Ψ p₀ ℓ τ u.1) := by
    filter_upwards [(continuousAt_coordinate hc hξ hp₀ ℓ).eventually_mem hN, hsec _ univ_mem]
      with u hu ⟨_, hs⟩
    refine ⟨hu, congrArg (fun z => ℓ' (Ψ' (p₀', z))) ?_⟩
    show stripForm (translate τ' u.1) p₀' = Φ (p₁, CR.rep (g (coordinate Ψ p₀ ℓ τ u.1)) p₁)
    rw [← hs.2 p₁ hp₁, FloerAnalysis.Continuation.stripForm_translate τ' u.1 hp₀',
      FloerAnalysis.Continuation.stripForm_translate τ u.1 hp₁]
    rw [hp₁d]
    exact congrArg (stripForm u.1) (Prod.ext rfl (by ring))
  refine ⟨_, hev, fun u hu v hv => ?_⟩
  rw [hu.2, hv.2]
  exact (hmono.lt_iff_lt hu.1 hv.1).symm

end FarFloer.Signs
