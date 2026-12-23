/-
The orientation of the operators is kept by changes of frame along a map moved in time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilySign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ReframePotential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeGlue

/-!
# Orientations and changes of frame

A representative and one that arises from it by a motion in time and a change of frame, the
change carrying the one operator to the other, are oriented alike.  Scaling joins the change to
one between operators at the complex structure; there it carries a gauge to a gauge and the
potential in it to the translated one, and translations keep the orientations of normal forms.

## Main results

* `FloerAnalysis.Orientation.intertwines_scaledRep`: the change along the scaled paths.
* `FloerAnalysis.Orientation.gaugeSign_reframe`: the law at the complex structure.
* `FloerAnalysis.Orientation.orientationSign_reframe`: the law for tamed paths.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r q : StripRep d X}
  {c : ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b f : StripBorder d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A border carried to the second frame and read in the moved gauge is the moved border read in
the gauge. -/
theorem changeBorder_reframe (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hG : ∀ p ∈ HeegaardFloer.strip, IsUnit (G p)) (hψ : ∀ j, f.ψ j ∈ stripTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d) :
    changeBorder (fun p => frameChange r q c p * G (p.1, p.2 - c))
        (fun p => Ring.inverse (frameChange r q c p * G (p.1, p.2 - c)))
        (f.transport (r.reframe q c) (q.reframe r (-c))) =
      (changeBorder G (fun p => Ring.inverse (G p)) f).transport (stripShift c)
        (stripShift (-c)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  replace hψ : ∀ j, ψ j ∈ stripTargets d := hψ
  replace hQ : ∀ i, (fun u => Q u i) ∈ stripForms d := hQ
  set H := fun p : ℝ × ℝ => Ring.inverse (frameChange r q c p * G (p.1, p.2 - c))
  set G' := fun p : ℝ × ℝ => frameChange r q c p * G (p.1, p.2 - c)
  have e1 : (fun j => fieldMul H (r.reframe q c (ψ j))) =
      fun j => stripShift c (fieldMul (fun p => Ring.inverse (G p)) (ψ j)) :=
    funext fun j => funext fun p => by
      have hfix : r.reframe q c (ψ j) p = frameChange r q c p (ψ j (p.1, p.2 - c)) := rfl
      simp only [fieldMul_apply, stripShift, hfix, H]
      by_cases hp : p ∈ HeegaardFloer.strip
      · obtain ⟨a, a'⟩ := frameChange_mul_frameChange (c := c) hr hq hp
        obtain ⟨w, hw⟩ : IsUnit (frameChange r q c p) := ⟨⟨_, _, a, a'⟩, rfl⟩
        obtain ⟨g, hg⟩ := hG _ (shift_mem_strip hp c)
        rw [← hw, ← hg, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
          Units.val_mul, ← ContinuousLinearMap.comp_apply]
        show ((↑g⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * ↑w⁻¹ * ↑w) _ = _
        rw [Units.inv_mul_cancel_right]
      · rw [(hψ j).1 (p.1, p.2 - c) fun h => hp ⟨h.1, mem_univ _⟩]
        simp
  have e2 : (fun u => Q (q.reframe r (-c) (fieldMul G' u))) =
      fun u => Q (fieldMul G (stripShift (-c) u)) := funext fun u => funext fun i => by
    obtain ⟨p, ℓ, hp, hl⟩ := hQ i
    have hl' : ∀ v, Q v i = ℓ (v p) := congrFun hl
    rw [hl', hl']
    refine congrArg ℓ ?_
    have hp' : (p.1, p.2 - -c) ∈ HeegaardFloer.strip := shift_mem_strip hp _
    have h1 := (frameChange_mul_frameChange (c := c) hr hq hp').2
    rw [show ((p.1, p.2 - -c - c) : ℝ × ℝ) = p from Prod.ext rfl (by ring)] at h1
    show frameChange q r (-c) p ((frameChange r q c (p.1, p.2 - -c) *
      G (p.1, p.2 - -c - c)) (u (p.1, p.2 - -c))) = G p (u (p.1, p.2 - -c))
    rw [show ((p.1, p.2 - -c - c) : ℝ × ℝ) = p from Prod.ext rfl (by ring)]
    exact DFunLike.congr_fun h1 _
  exact congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) e1 e2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The operators of a constant joining scaled are those of the scaled path. -/
theorem familyScaling_const (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (t : ℝ) :
    familyScaling r (fun _ => J) t = scalingOperator r J t :=
  fieldOperator_familyLead_const r _

/-- **The change along the scaled joinings** carries the operators of the moved representatives to
those of the second one. -/
theorem intertwines_familyScaling {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    (hK : IsTamedJoining Tα Tβ K T) (hF : F.ExtendsLocally) (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      fieldOperator (familyLead q fun t => K (t - c)) q.potential (r.reframe q c ξ) p =
        r.reframe q c (fieldOperator (familyLead r K) r.potential ξ) p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (reframeChange hr hq hm).Intertwines (familyScaling (scaledRep r q c K t) K t)
      (familyScaling q (fun s => K (s - c)) t) where
  isLinearMap := ((hK.scaled ht).realises two_lt_four four_ne_top hF
    (isOver_scaledRep hK hr hq hm ht)).isLinearMap
  mapsTo _u hu := ((hK.scaled ht).realises two_lt_four four_ne_top hF
    (isOver_scaledRep hK hr hq hm ht)).mapsTo ⟨_u, hu⟩
  eq u hu := by
    have hξ := (reframeChange hr hq hm).bijOn_back.mapsTo hu
    have hback : r.reframe q c (q.reframe r (-c) u) = u := by
      have := reframe_reframe (r := q) (r' := r) (c := -c) hq hr hu.1.1
      rwa [neg_neg] at this
    show familyScaling q (fun s => K (s - c)) t u = r.reframe q c
      (familyScaling (scaledRep r q c K t) K t (q.reframe r (-c) u))
    conv_lhs => rw [← hback]
    exact operator_reframe_eq (r := scaledRep r q c K t) (q := q) (c := c)
      (K := fun s => Scaling.scaledPath (fun _ _ => t) (K s)) (isOver_scaledRep hK hr hq hm ht) hq
      hm (fun p hp => potential_scaledRep hK hr hq hm hop t hp) hξ.1.2.1

variable (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ) (hq : q.IsOver φ)
  (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
  (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
    q.operator J (r.reframe q c ξ) p = r.reframe q c (r.operator J ξ) p)
include hJ hF hr hq hm hop

/-- **The change along the scaled paths** carries the operators of the moved representatives to
those of the second one. -/
theorem intertwines_scaledRep {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (reframeChange hr hq hm).Intertwines (scalingOperator (scaledRep r q c (fun _ => J) t) J t)
      (scalingOperator q J t) := by
  rw [← familyScaling_const, ← familyScaling_const]
  exact intertwines_familyScaling (K := fun _ => J) (hJ.isTamedJoining 0) hF hr hq hm
    (fun ξ hξ p hp => by
      simp only [fieldOperator_familyLead_const]
      exact hop ξ hξ p hp) ht

variable (hsgn : IsModelSigns sgn)
  (htr : ∀ a b, IsGeneric a → IsGeneric b → ∀ (S) (f : StripBorder d) (t : ℝ),
    IsPotential a b S → IsModelFraming f S →
      sgn a b (fun p => S (p.1, p.2 - t)) (f.transport (stripShift t) (stripShift (-t))) =
        sgn a b S f)
include hsgn htr

/-- **The law at the complex structure.** -/
theorem gaugeSign_reframe (hG : IsGauge F (scaledRep r q c (fun _ => J) 0) x y k G)
    (hf : f.IsFraming ((scaledRep r q c (fun _ => J) 0).operator (complexPath d X))
      (stripSections d) (stripTargets d) (stripForms d)) :
    gaugeSign sgn F q x y k (fun p => frameChange r q c p * G (p.1, p.2 - c))
        (f.transport (r.reframe q c) (q.reframe r (-c))) =
      gaugeSign sgn F (scaledRep r q c (fun _ => J) 0) x y k G f := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI := hJ.complex
  have hr₀ := isOver_scaledRep (hJ.isTamedJoining 0) hr hq hm h0
  have hG' : IsGauge F q x y k (fun p => frameChange r q c p * G (p.1, p.2 - c)) :=
    IsGauge.reframe (r := scaledRep r q c (fun _ => J) 0) (q := q) (c := c) hr₀ hq hm hG
  have hint := intertwines_scaledRep hJ hF hr hq hm hop h0
  rw [scalingOperator_zero, scalingOperator_zero] at hint
  have hf' : (f.transport (r.reframe q c) (q.reframe r (-c))).IsFraming
      (q.operator (complexPath d X)) (stripSections d) (stripTargets d) (stripForms d) :=
    (reframeChange hr hq hm).isFraming hint hf
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hq k
  have hpot : EqOn (fun p => gaugePotential (scaledRep r q c (fun _ => J) 0) G (p.1, p.2 - c))
      (gaugePotential q fun p => frameChange r q c p * G (p.1, p.2 - c)) HeegaardFloer.strip := by
    intro p hp
    refine (gaugePotential_reframe (r := scaledRep r q c (fun _ => J) 0) (q := q) (c := c) hr₀ hq hm
      hG.contDiffOn (fun p hp => hG.isUnit hp) hp ?_).symm
    have := potential_scaledRep (K := fun _ => J) (hJ.isTamedJoining 0) hr hq hm
      (fun ξ hξ p hp => by simp only [fieldOperator_familyLead_const]; exact hop ξ hξ p hp) 0 hp
    simp only [movedLead, scaledPath_zero] at this
    exact this
  have hcb := changeBorder_reframe (c := c) hr hq (fun p hp => hG.isUnit hp) hf.1 hf.2.1
  have hfr := hG'.isModelFraming hI hF hq hf'
  have e := (hsgn _ _ ha hb).congr ha hb (hG'.isPotential hq) hpot hfr
  show sgn _ _ _ _ = sgn _ _ _ _
  rw [← e, hcb]
  exact htr _ _ ha hb _ _ c (hG.isPotential hr₀) (hG.isModelFraming hI hF hr₀ hf)

/-- **The orientation is kept by changes of frame along a map moved in time.** -/
theorem orientationSign_reframe
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    orientationSign sgn F x y J q (b.transport (r.reframe q c) (q.reframe r (-c))) =
      orientationSign sgn F x y J r b := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hI := hJ.complex
  set R := scaledRep r q c (fun _ => J)
  have hov : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ := fun τ hτ =>
    isOver_scaledRep (hJ.isTamedJoining 0) hr hq hm hτ
  have hfam : StripRep.IsContinuousFamily R x y :=
    isContinuousFamily_scaledRep (hJ.isTamedJoining 0) hr hq hm
  have hR1 : R 1 = r := scaledRep_one r q c fun _ => J
  obtain ⟨k₀, G₀, hG₀, -⟩ := exists_gauge hF (hov 0 h01)
  obtain ⟨k₁, G₁, hG₁, -⟩ := exists_gauge hF (hov 1 h11)
  obtain ⟨f₀, hf₀⟩ := hI.exists_framing hF (hov 0 h01)
  obtain ⟨f₁, hf₁⟩ := hI.exists_framing hF (hov 1 h11)
  obtain ⟨σ₁, h₁⟩ := exists_transportSign_scaling hJ hF (hov 1 h11) f₁ b
  obtain ⟨τi, hi⟩ := exists_transportSign_of_tamed (J := fun _ => complexPath d X) hF
    (fun τ hτ => ⟨hI, hov τ hτ⟩) continuousOn_const hfam f₀ f₁
  let D : ℝ × ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ := fun z =>
    scalingOperator (R z.1) J z.2
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  obtain ⟨hD, hDc⟩ := realises_scaled_family (r := R) (J := fun _ : ℝ × ℝ => J)
    (c := fun z => z.2) (g := fun z => z.1) (K := K) hF (isCompact_Icc.prod isCompact_Icc)
    continuousOn_const (fun _ _ => hJ) continuousOn_snd (fun _ hz => hz.2) continuousOn_fst
    (fun _ hz => hz.1) hov hfam
  have hdiag : MapsTo (fun t : ℝ => (t, t)) (Icc 0 1) K := fun t ht => ⟨ht, ht⟩
  obtain ⟨σ, hσ⟩ := (realisation d).exists_transportSign (fun t ht => (hD _ (hdiag ht)).1)
    (fun t ht => (hD _ (hdiag ht)).2)
    (hDc.comp (by fun_prop : ContinuousOn (fun t : ℝ => (t, t)) (Icc 0 1)) hdiag) f₀ b
  have hf₀' : f₀.IsFraming (D (0, 0)) (stripSections d) (stripTargets d) (stripForms d) := by
    show f₀.IsFraming (scalingOperator (R 0) J 0) _ _ _
    rw [scalingOperator_zero]
    exact hf₀
  have hb' : b.IsFraming (D (1, 1)) (stripSections d) (stripTargets d) (stripForms d) := by
    show b.IsFraming (scalingOperator (R 1) J 1) _ _ _
    rw [hJ.scalingOperator_one, hR1]
    exact hb
  have h00 : ∀ τ, D (τ, 0) = (R τ).operator (complexPath d X) := fun τ =>
    scalingOperator_zero (R τ) J
  have hi' : TransportSign (fun τ => D (τ, 0)) (stripSections d) (stripTargets d) (stripForms d)
      f₀ f₁ τi := transportSign_congr (fun τ _ u _ => by rw [h00]) hi
  have t₁ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := fun τ => D (τ, 0)) (D' := fun t => D (1, t)) (hD (1, 0) ⟨h11, h01⟩).1.isLinearMap rfl
    (by rw [h00]; exact hf₁) hi' h₁
  have key : σ = τi * σ₁ := by
    refine (realisation d).transportSign_eq_of_convex ((convex_Icc _ _).prod (convex_Icc _ _))
      (D := D) (fun z hz => (hD z hz).1) (fun z hz => (hD z hz).2) hDc
      (γ₀ := fun t => (t, t))
      (γ₁ := fun t => if t ≤ 1 / 2 then (2 * t, (0 : ℝ)) else (1, 2 * t - 1))
      (by fun_prop) ?_ hdiag (fun t ht => ?_) (by norm_num) (by norm_num) hf₀' hb' hσ
      (transportSign_congr (fun t _ u _ => by simp only [D]; split <;> rfl) t₁)
    · exact (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun t ht => by subst ht; norm_num).continuousOn
    · dsimp only
      split
      · exact ⟨⟨by linarith [ht.1], by linarith⟩, h01⟩
      · exact ⟨h11, ⟨by linarith, by linarith [ht.2]⟩⟩
  -- the two signs
  have hsr : orientationSign sgn F x y J r b = σ * gaugeSign sgn F (R 0) x y k₀ G₀ f₀ := by
    have e := orientationSign_eq hJ hF (hov 1 h11) hsgn hG₁ hf₁ h₁
    rw [gaugeSign_transport hI hF hsgn hov hfam hG₀ hG₁ hf₀ hf₁ hi] at e
    rw [← hR1, e, key]
    ring
  have hC := (reframeChange hr hq hm).transportSign
    (D := fun t => D (t, t)) (D' := scalingOperator q J)
    (fun t ht => intertwines_scaledRep hJ hF hr hq hm hop ht) hf₀' hb' hσ
  have hG' : IsGauge F q x y k₀ (fun p => frameChange r q c p * G₀ (p.1, p.2 - c)) :=
    IsGauge.reframe (r := scaledRep r q c (fun _ => J) 0) (q := q) (c := c) (hov 0 h01) hq hm hG₀
  have hint := intertwines_scaledRep hJ hF hr hq hm hop h01
  rw [scalingOperator_zero, scalingOperator_zero] at hint
  have hsq := orientationSign_eq hJ hF hq hsgn hG' ((reframeChange hr hq hm).isFraming hint hf₀) hC
  rw [hsr, ← gaugeSign_reframe hJ hF hr hq hm hop hsgn htr hG₀ hf₀]
  exact hsq

end FloerAnalysis.Orientation
