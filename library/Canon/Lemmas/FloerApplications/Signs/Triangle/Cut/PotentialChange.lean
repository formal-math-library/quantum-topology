/-
Changes of potential smaller than the inverse of a completed linearisation.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.DeepZone
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedKernel
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldMap

/-!
# Small changes of the potential

At a good section let an evaluation complete the linearised equation to an isomorphism with inverse
of norm at most `M`.  A change of the potential of the representative that vanishes deep at the
three ends and is, times the scale, less than `1 / M` keeps the evaluation a framing and keeps
its sign.

## Main results

* `FarFloer.Signs.potential_change_segment`: the segment of representatives.
* `FarFloer.Signs.sign_potential_change`: the framing and the sign for a realised operator.
* `FarFloer.Signs.coeFn_fderiv_triangleEquation`: the values of the linearised equation.
* `FarFloer.Signs.sign_eval_potential_change`: the framing and the sign at a section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Continuation (evalBorder)
open FloerAnalysis.Transverse (endMap)
open FarFloer.ContactIndependence (frameStructure triangleOperator triangleSections triangleTargets
  triangleForms triangleStrip cornerPoint cornerRep IsOverTriangle
  IsContinuousTriangleFamily TriangleDeterminantOrientation)

noncomputable section

namespace FarFloer.Signs

section Realised

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r₀ : StripRep d X}
  {Δ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T₁ : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
private theorem cornerRep_parts (r : StripRep d X) (q : ℝ × ℝ) :
    (cornerRep r K).map q = r.map (cornerPoint q) ∧
      (cornerRep r K).frame q = r.frame (cornerPoint q) ∧
      (cornerRep r K).potential q =
        (ContactIndependence.scaleBy (starRingEnd ℂ (ContactIndependence.cornerDerivative q))
          (frameStructure r K (cornerPoint q))).comp (r.potential (cornerPoint q)) :=
  ⟨rfl, rfl, rfl⟩

/-- **The segment.**  The representatives with a multiple of a change of potential that vanishes
deep at the three ends lie over the class, have coefficient fields and form a continuous
family. -/
theorem potential_change_segment {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hover₀ : IsOverTriangle r₀ K ψ)
    (hfld : IsTriangleField (frameStructure r₀ K) r₀.potential)
    (hbase : IsContinuousTriangleFamily (fun _ => r₀) (fun _ => K) x y v)
    (hΔ : ContDiffOn ℝ ∞ Δ triangleStrip)
    (hΔ0 : ∀ q ∈ triangleStrip, (T₁ ≤ |q.2| ∨ (cornerCoord q).2 ≤ -T₁) → Δ q = 0) :
    (∀ τ : ℝ,
      IsTriangleField (frameStructure r₀ K) (fun q => r₀.potential q + τ • Δ q) ∧
      IsOverTriangle ((r₀.map, r₀.frame, r₀.coframe, fun q => r₀.potential q + τ • Δ q) :
        StripRep d X) K ψ) ∧
      IsContinuousTriangleFamily
        (fun τ => ((r₀.map, r₀.frame, r₀.coframe, fun q => r₀.potential q + τ • Δ q) :
          StripRep d X)) (fun _ => K) x y v := by
  -- deep at the ends nothing changes
  obtain ⟨S, hST, hS1⟩ : ∃ S : ℝ, T₁ + 1 ≤ S ∧ 1 ≤ S :=
    ⟨max (T₁ + 1) 1, le_max_left _ _, le_max_right _ _⟩
  have hz : ∀ (τ : ℝ) (q : ℝ × ℝ), Δ q = 0 → r₀.potential q + τ • Δ q = r₀.potential q :=
    fun τ q h => ContinuousLinearMap.ext fun w => by
      show r₀.potential q w + τ • Δ q w = _
      simp [h]
  have hside : ∀ (σ : ℤˣ) (q : ℝ × ℝ), q ∈ HeegaardFloer.strip → S ≤ ((σ : ℤ) : ℝ) * q.2 →
      ∀ τ : ℝ, r₀.potential q + τ • Δ q = r₀.potential q := fun σ q hq hqS τ => by
    have habs : S ≤ |q.2| := hqS.trans <| by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    refine hz τ q (hΔ0 q ⟨hq, fun h => ?_⟩ (.inl (by linarith)))
    rw [mem_singleton_iff.1 h, Prod.snd_zero, abs_zero] at habs
    linarith
  have hcorner : ∀ q ∈ HeegaardFloer.strip, S ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      ∀ τ : ℝ, r₀.potential (cornerPoint q) + τ • Δ (cornerPoint q) =
        r₀.potential (cornerPoint q) := fun q hq hqS τ => by
    simp at hqS
    obtain ⟨hm, h1⟩ := cornerCoord_cornerPoint_le hq (show q.2 ≤ -1 by linarith)
    exact hz τ _ (hΔ0 _ hm (.inr (by linarith)))
  obtain ⟨hmap, hinv, hsm, hpot, hedge, hx, hv, hy⟩ := hover₀
  refine ⟨fun τ => ⟨⟨hfld.contDiffOn_lead, hfld.contDiffOn_zero.add (hΔ.const_smul τ), hfld.sq,
    hfld.injective, fun σ => ?_, ?_⟩, hmap, hinv, hsm, hpot.add (hΔ.const_smul τ), hedge,
      Continuation.hasEnd_congr_late hx (T₀ := S) fun q hq hqS => ⟨rfl, rfl, ?_⟩,
      Continuation.hasEnd_congr_late hv (T₀ := S) fun q hq hqS => ⟨rfl, rfl, ?_⟩,
      Continuation.hasEnd_congr_late hy (T₀ := S) fun q hq hqS =>
        ⟨(cornerRep_parts _ q).1.trans (cornerRep_parts r₀ q).1.symm,
          (cornerRep_parts _ q).2.1.trans (cornerRep_parts r₀ q).2.1.symm,
          (cornerRep_parts _ q).2.2.trans ?_⟩⟩, ?_⟩
  · obtain ⟨T, hTA, hTB⟩ := hfld.stripBounds σ
    refine ⟨max T S, Transverse.hasBoundedDerivs_mono (le_max_left T S) hTA,
      Transverse.hasBoundedDerivs_congr (Transverse.hasBoundedDerivs_mono (le_max_left T S) hTB)
        fun q hq => ?_⟩
    have h2 : max T S ≤ q.2 := hq.2
    exact hside σ (endMap σ q)
      (Transverse.endMap_mem_strip σ (Transverse.halfStrip_subset_strip _ hq)) (by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Transverse.endMap_apply] <;>
          linarith [le_max_right T S]) τ
  · obtain ⟨T, hTA, hTB⟩ := hfld.cornerBounds
    refine ⟨max T S, Transverse.hasBoundedDerivs_mono (le_max_left T S) hTA,
      Transverse.hasBoundedDerivs_congr (Transverse.hasBoundedDerivs_mono (le_max_left T S) hTB)
        fun q hq => ?_⟩
    have h2 : max T S ≤ q.2 := hq.2
    have h0 := hcorner (endMap (-1) q)
      (Transverse.endMap_mem_strip (-1) (Transverse.halfStrip_subset_strip _ hq)) (by
        simp [Transverse.endMap_apply]
        linarith [le_max_right T S]) τ
    show (ContactIndependence.scaleBy _ _).comp (r₀.potential _ + τ • Δ _) = _
    rw [h0]
    rfl
  · exact hside (-1) q hq hqS τ
  · exact hside 1 q hq hqS τ
  · rw [(cornerRep_parts r₀ q).2.2]
    exact congrArg (ContinuousLinearMap.comp _) (hcorner q hq hqS τ)
  obtain ⟨hc₁, hc₂, hx, hv, hy, hsx, hsv, hsy⟩ := hbase
  have key : ∀ (g : StripRep d X) (P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (z : X)
      (σ : ℤˣ), StripRep.HasUniformEnd (fun _ : ℝ => g) z σ →
      (∀ τ, ∀ q ∈ HeegaardFloer.strip, S ≤ ((σ : ℤ) : ℝ) * q.2 → P τ q = g.potential q) →
      StripRep.HasUniformEnd (fun τ => ((g.map, g.frame, g.coframe, P τ) : StripRep d X)) z σ := by
    intro g P z σ h hp ε hε
    obtain ⟨T, hT⟩ := h ε hε
    refine ⟨max T S, fun τ hτ s hs t t' ht ht' => ?_⟩
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hT τ hτ s hs t t' ((le_max_left _ _).trans ht)
      ((le_max_left _ _).trans ht')
    refine ⟨a₁, a₂, a₃, ?_⟩
    show ‖P τ (s, t) - P τ (s, t')‖ < ε
    rw [hp τ _ ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht),
      hp τ _ ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht')]
    exact a₄
  refine ⟨hc₁, hc₂.add (continuousOn_fst.smul (hΔ.continuousOn.comp continuousOn_snd
    fun a ha => ha.2)), key r₀ _ x (-1) hx fun τ q hq h => hside (-1) q hq h τ,
    key r₀ _ v 1 hv fun τ q hq h => hside 1 q hq h τ, ?_, hsx, hsv, hsy⟩
  refine key (cornerRep r₀ K) (fun τ q => (ContactIndependence.scaleBy
    (starRingEnd ℂ (ContactIndependence.cornerDerivative q))
      (frameStructure r₀ K (cornerPoint q))).comp
        (r₀.potential (cornerPoint q) + τ • Δ (cornerPoint q))) y (-1) hy fun τ q hq h => ?_
  show (ContactIndependence.scaleBy _ _).comp _ = _
  rw [hcorner q hq h τ]
  rfl

/-- **A small change of the potential keeps framing and sign** where the evaluation completes a
map with the values of the operator to an isomorphism. -/
theorem sign_potential_change {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) (hK : K ∈ 𝒦) {x : ↥(Tα ∩ Tβ)}
    {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
    (hover₀ : IsOverTriangle r₀ K ψ)
    (hfld : IsTriangleField (frameStructure r₀ K) r₀.potential)
    (hbase : IsContinuousTriangleFamily (fun _ => r₀) (fun _ => K) (x : X) y v)
    {L₀ : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (hL₀ : ∀ w : Punctured.PuncturedSections d isSpaced_zero p,
      L₀ w =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q =>
        ((w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.1 +
          frameStructure r₀ K q
            ((w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.2 +
          Punctured.scale ({0} : Finset ℝ) q • r₀.potential q
            ((w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).1)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (E : Punctured.PuncturedSections d isSpaced_zero p ≃L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ)
    (hE : ∀ w, E w = (L₀ w, ℓ (Punctured.rep w q₀)))
    {M η : ℝ} (hM : ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
      Punctured.PuncturedSections d isSpaced_zero p)‖ ≤ M)
    (hΔ : ContDiffOn ℝ ∞ Δ triangleStrip)
    (hΔ0 : ∀ q ∈ triangleStrip, (T₁ ≤ |q.2| ∨ (cornerCoord q).2 ≤ -T₁) → Δ q = 0)
    (hη : ∀ q ∈ triangleStrip, ‖Punctured.scale ({0} : Finset ℝ) q • Δ q‖ ≤ η) (hη0 : 0 ≤ η)
    (hMη : M * η < 1) {r' : StripRep d X}
    (hr' : r' = (r₀.map, r₀.frame, r₀.coframe, fun q => r₀.potential q + Δ q)) :
    IsOverTriangle r' K ψ ∧
    (evalBorder q₀ ℓ).IsFraming (triangleOperator r' K) (triangleSections d) (triangleTargets d)
      (triangleForms d) ∧
    o.sign ψ K r' (evalBorder q₀ ℓ) = o.sign ψ K r₀ (evalBorder q₀ ℓ) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨hsegτ, hcont⟩ := potential_change_segment hover₀ hfld hbase hΔ hΔ0
  set r := fun τ : ℝ => ((r₀.map, r₀.frame, r₀.coframe, fun q => r₀.potential q + τ • Δ q) :
    StripRep d X) with hrdef
  -- the maps along the segment
  have hterm : Punctured.IsPuncturedTerm fun q => Punctured.scale ({0} : Finset ℝ) q • Δ q :=
    ⟨((hsegτ 1).1.isPuncturedTerm.2.continuousOn.sub hfld.isPuncturedTerm.2.continuousOn).congr
      fun q _ => ContinuousLinearMap.ext fun w => by
        show Punctured.scale _ q • Δ q w = Punctured.scale _ q •
          (r₀.potential q w + (1 : ℝ) • Δ q w) - Punctured.scale _ q • r₀.potential q w
        module,
      η, fun q hq => hη q (interior_strip_subset_triangleStrip hq)⟩
  set μ := puncturedMeasure ({0} : Finset ℝ)
  set D : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ] Lp (Fin d → ℂ) p μ :=
    (Punctured.zeroPart hterm ∘L valueLp μ) ∘L Submodule.subtypeL _ with hD
  have hDval : ∀ w, D w =ᵐ[μ] fun q => Punctured.scale ({0} : Finset ℝ) q •
      Δ q ((w : Lp (TR.Jet d) p μ) q).1 := fun w => by
    filter_upwards [Punctured.coeFn_zeroPart hterm (valueLp μ (w : Lp (TR.Jet d) p μ)),
      (jetValue d).coeFn_compLpL (w : Lp (TR.Jet d) p μ)] with q h₁ h₂
    refine h₁.trans ?_
    rw [show valueLp μ (w : Lp (TR.Jet d) p μ) q = _ from h₂]
    rfl
  set L := fun τ : ℝ => L₀ + τ • D with hLdef
  have hDle : ∀ w, ‖D w‖ ≤ η * ‖w‖ := fun w => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (w : Lp (TR.Jet d) p μ)) ?_
    filter_upwards [hDval w, ae_mem_openStrip] with q hq hqo
    rw [hq, ← smul_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (hη q (openStrip_subset_triangleStrip hqo)) (norm_fst_le _) (norm_nonneg _) hη0)
  have hbord : ∀ τ ∈ Icc (0 : ℝ) 1, Function.Bijective (Orientation.bordered (L τ)
      (fun j : Fin 0 => (j.elim0 : Lp (Fin d → ℂ) p μ))
      (fun _ : Fin 1 => ℓ.comp (triangleEval hp hp' q₀)) 0) := fun τ hτ => by
    have hb := bijective_of_norm_symm_lt E hM
      (g := (L τ).prod (ℓ.comp (triangleEval hp hp' q₀))) (D := η) (fun w => ?_) hMη
    · exact Continuation.bijective_bordered_of_equations _ _ _
        (Function.Bijective.comp (g := fun z : _ × ℝ => (z.1, fun _ : Fin 1 => z.2))
          ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) ℝ).symm).bijective hb)
    rw [hE, ContinuousLinearMap.prod_apply, Prod.mk_sub_mk,
      show ℓ.comp (triangleEval hp hp' q₀) w = ℓ (Punctured.rep w q₀) from rfl, sub_self,
      Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    simp only [L, add_apply, smul_apply, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans (hDle w)
  have hF : ∀ τ ∈ Icc (0 : ℝ) 1, (L τ).IsFredholm := fun τ hτ =>
    Orientation.isFredholm_of_bordered (hbord τ hτ)
  have hR : ∀ τ ∈ Icc (0 : ℝ) 1,
      (triangleRealisation hp hp').Realises (triangleOperator (r τ) K) (L τ) := fun τ hτ => by
    have hop : triangleOperator (r τ) K = triangleFieldOperator (frameStructure r₀ K)
      (fun q => r₀.potential q + τ • Δ q) := rfl
    rw [hop]
    refine realises_triangleFieldOperator hp hp' (hsegτ τ).1 (hF τ hτ) fun w => ?_
    filter_upwards [Lp.coeFn_add (L₀ w) (τ • D w), hL₀ w, Lp.coeFn_smul τ (D w), hDval w]
      with q h₁ h₂ h₃ h₄
    simp only [L, add_apply, smul_apply]
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄]
    module
  have hfr : ∀ τ ∈ Icc (0 : ℝ) 1, (evalBorder q₀ ℓ).IsFraming (triangleOperator (r τ) K)
      (triangleSections d) (triangleTargets d) (triangleForms d) := fun τ hτ => by
    refine ((triangleRealisation hp hp').isFraming_iff (hR τ hτ) (hF τ hτ) (evalBorder q₀ ℓ)
      (fun j => j.elim0) (fun _ => ⟨q₀, ℓ, hq₀, rfl⟩)
      (fun _ => ℓ.comp (triangleEval hp hp' q₀)) fun _ w => ?_).2 (hbord τ hτ)
    show ℓ ((w : ℝ × ℝ → Fin d → ℂ) q₀) =
      ℓ (Punctured.rep (triangleSectionEmb (p := p) hp hp' w) q₀)
    rw [rep_triangleSectionEmb]
  have hLc : ContinuousOn L (Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have key := sign_eq_of_framing_path o hp hp' hK (r := r) (fun τ _ => (hsegτ τ).2) hcont hR hF
    hLc hfr
  have e₁ : r 1 = r' := by
    rw [hr']
    simp [r]
  have e₀ : r 0 = r₀ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun q => ?_)))
    exact (congrArg (r₀.potential q + ·) (zero_smul ℝ (Δ q))).trans (add_zero _)
  rw [e₁, e₀] at key
  exact ⟨e₁ ▸ (hsegτ 1).2, e₁ ▸ hfr 1 (right_mem_Icc.2 zero_le_one), key⟩

end Realised

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : Punctured.PuncturedSections d isSpaced_zero p}
  (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
include hS hp hp' hc

/-- **The values of the linearised equation** at a good section are those of the operator of its
representative, scaled. -/
theorem coeFn_fderiv_triangleEquation (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (η : Punctured.PuncturedSections d isSpaced_zero p) :
    fderiv ℝ (triangleEquation (p := p) Φ K) ξ η =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q =>
      ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.1 +
        frameStructure (triangleRep Φ K (Punctured.rep ξ)) K q
          ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.2 +
        Punctured.scale ({0} : Finset ℝ) q •
          (triangleRep Φ K (Punctured.rep ξ)).potential q
            ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).1 := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  have hz : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ Punctured.puncturedDomain univ ρ :=
    ⟨mem_univ _, hξ⟩
  have hsm : ContDiffOn ℝ 1 (Punctured.rep ξ) openStrip :=
    (hf.1.2.1.mono openStrip_subset_triangleStrip).of_le (by exact_mod_cast le_top)
  have hζ : (fun q => ((ξ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.2)
      =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q => Punctured.scale ({0} : Finset ℝ) q •
        fderiv ℝ (Punctured.rep ξ) q (0, 1) :=
    (Punctured.jet_ae_eq_fderiv ξ hsm).mono fun q hq => by simp [hq]
  rw [(contDiffAt_triangleEquation hS hp hp' hc hξ).2]
  filter_upwards [Punctured.fderiv_puncturedMap_slice_ae hp hp' hab hz hζ η, ae_mem_openStrip]
    with q hq hqo
  rw [hq, frameStructure_triangleRep, potential_triangleRep]
  simp only [Punctured.linLead, Punctured.linZero, Transverse.chartPotential, triangleLead,
    triangleZero, trianglePoint, ← Orientation.stripPoint_eq_stripMap,
    fderivWithin_of_mem_nhds (strip_mem_nhds hqo), map_smul, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_add]

/-- **A small change of the potential at a section** keeps framing and sign. -/
theorem sign_eval_potential_change {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) {ξ₀ : ℝ × ℝ → Fin d → ℂ}
    (hu₀ : IsTriangleSection Φ ρ ξ₀ u)
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) (hK : K ∈ 𝒦)
    (hf : Punctured.rep ξ ∈ triangleSections d) {r : ℝ} (hr : r < ρ)
    (hξ : ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ triangleStrip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (E : Punctured.PuncturedSections d isSpaced_zero p ≃L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ)
    (hE : ∀ w, E w = (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w q₀)))
    {M η : ℝ} (hM : ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
      Punctured.PuncturedSections d isSpaced_zero p)‖ ≤ M)
    {Δ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hΔ : ContDiffOn ℝ ∞ Δ triangleStrip) {T₁ : ℝ}
    (hΔ0 : ∀ q ∈ triangleStrip, (T₁ ≤ |q.2| ∨ (cornerCoord q).2 ≤ -T₁) → Δ q = 0)
    (hη : ∀ q ∈ triangleStrip, ‖Punctured.scale ({0} : Finset ℝ) q • Δ q‖ ≤ η) (hη0 : 0 ≤ η)
    (hMη : M * η < 1) {r' : StripRep d X}
    (hr' : r' = ((triangleRep Φ K (Punctured.rep ξ)).map,
      (triangleRep Φ K (Punctured.rep ξ)).frame, (triangleRep Φ K (Punctured.rep ξ)).coframe,
      fun q => (triangleRep Φ K (Punctured.rep ξ)).potential q + Δ q)) :
    IsOverTriangle r' K (Quot.mk _ ⟨u, hu⟩ : TriangleClass Tα Tβ Tγ x y v) ∧
    (evalBorder q₀ ℓ).IsFraming (triangleOperator r' K) (triangleSections d) (triangleTargets d)
      (triangleForms d) ∧
    o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
        (Quot.mk _ ⟨u, hu⟩) K r' (evalBorder q₀ ℓ) =
      o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
        (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (Punctured.rep ξ)) (evalBorder q₀ ℓ) := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  obtain ⟨T₀, hKab, hKac, hKbc⟩ := hS.late
  have hsmall : ∀ q ∈ FloerAnalysis.triangleStrip, ‖Punctured.rep ξ q‖ < ρ := fun q _ =>
    (hξ q).trans_lt hr
  have hover₀ := isOverTriangle_of_section hS hp hp' hc hu hu₀ hf hr fun q _ => hξ q
  obtain ⟨⟨w, hw, -, hmap⟩, -⟩ := id hover₀
  exact sign_potential_change (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩)
    (v := ⟨v, hS.mem_right⟩) hp hp' o hK hover₀
    (isTriangleField_triangleRep hc hab hKab hKac hKbc hS.almostComplex_ab hS.almostComplex_bc
      hS.almostComplex_ac hf hr fun q _ => hξ q)
    (isContinuousTriangleFamily_triangleRep (f := Punctured.rep ξ) (u := w) hc hsmall hf hab
      hS.almostComplex_ab hS.almostComplex_bc hS.almostComplex_ac hKab hKac hKbc hw hmap)
    (coeFn_fderiv_triangleEquation hS hp hp' hc hf ⟨r, hr, hξ⟩) hq₀ E hE hM hΔ hΔ0 hη hη0 hMη hr'

end FarFloer.Signs

end
