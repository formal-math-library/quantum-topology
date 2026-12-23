/-
Two joined pieces with their centres from two regular discs in joined charts.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.RegularInChart
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedCutoffs
import Canon.Lemmas.FloerAnalysis.GLUA.TranslationNonzero
import Canon.Lemmas.FloerAnalysis.GLUB.JoinedPieces
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.GLUB.PieceOfDisc
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedRep

/-!
# The pieces of a pair of regular discs

A regular disc of index one inside a chart family is a piece whose normalisation is, on the maps
near the disc, the centre functional of the chart.  Two of them in joined chart families are joined
pieces, and near the spliced section a centre vanishes exactly when the normalisation of its piece
does on the moved increment.

## Main definitions

* `FloerAnalysis.GLUA.IsCentredPiece`: a piece of a disc with its centre functional.

## Main results

* `FloerAnalysis.GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart`: the linearisation of a
  regular disc of a diagram in clamped coefficients.
* `FloerAnalysis.GLUA.exists_centredPiece`, `FloerAnalysis.GLUA.exists_centredPieces`: the pieces.
* `FloerAnalysis.GLUA.IsCentredPiece.centre_left`,
  `FloerAnalysis.GLUA.IsCentredPiece.centre_right`: the centres near the spliced section.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip IsAlmostComplexPath IsWhitneyDisk IsHolomorphicDisk)

noncomputable section

namespace FloerAnalysis.GLUA

open GLUB (Coefficients IsClampedChart IsCentre stripPointIn apply_stripPointIn)

section Diagram

open HeegaardFloer

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : A.PathsOf}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r K : ℝ}

/-- At a regular disc of index one the derivative of the clamped coefficients of any chart family
in which the disc lies well inside is onto with kernel of dimension one. -/
theorem surjective_and_finrank_ker_deriv_of_isClampedChart (hp : 2 < p) (hp' : p ≠ ⊤)
    (hI : TR.HasDiscIndex A p) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hreg : TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (hD : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hW : IsJetSpace (TR.StripSections D.d p) isTimeInvariant_strip K) (hr : r < ρ)
    (hnear : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r / 2)
    (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin D.d → ℂ))
    (hc : GLUB.IsClampedChart c Φ J.1 R r) (w : TR.StripSections D.d p)
    (h : c.InBall hW.jets w)
    (hw : ⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => Ψ (q, stripForm u q)) :
    Function.Surjective (c.deriv hW.jets h) ∧
      Module.finrank ℝ (c.deriv hW.jets h).ker = 1 :=
  surjective_and_finrank_ker_deriv_of_isRegularDisc (n := 1) hp hp' hI (by exact_mod_cast hμ) hu
    hreg hD hW c (hc.radius_eq ▸ hr) (fun q hq v hv => (hc.eq_chart hD hr q hq v hv).1)
    (fun q hq v hv => (hc.eq_chart hD hr q hq v hv).2)
    (fun q hq => hc.radius_eq.symm ▸ hnear q hq) w h hw

end Diagram

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ}
  {hW : IsJetSpace (TR.StripSections d p) isTimeInvariant_strip K}
  {Tα Tβ : Set X} {x y z : X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  {S : Set C(closedBall (0 : ℂ) 1, X)}

/-- `P` is the piece of the disc `u` in a chart family, with the clamped coefficients of the
family, and `Φc` is a centre functional of the disc in either position which near the disc
vanishes exactly when the normalisation of the piece does on the difference of the coordinates. -/
structure IsCentredPiece (P : Piece hW) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z)
    (R r : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) (Φc : S → ℝ → ℝ) : Prop where
  isClamped : IsClampedChart P.coeff Φ J R r
  rep_sol : EqOn (CR.rep P.sol) (fun q => Ψ (q, stripForm u q)) strip
  norm_rep_le : ∀ q ∈ strip, ‖CR.rep P.sol q‖ ≤ r / 2
  small : ∀ δ > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
    R' ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ δ
  isCentre_fst : ∀ f₂ : I → ℝ → X, IsCentre (fun (v : S) s t => v.1 (stripPointIn s t))
    (fun s t => u (stripPointIn s t)) f₂ (fun a _ => a) Φc
  isCentre_snd : ∀ f₁ : I → ℝ → X, IsCentre (fun (v : S) s t => v.1 (stripPointIn s t))
    f₁ (fun s t => u (stripPointIn s t)) (fun _ b => b) Φc
  centre_iff : ∃ ε > 0, ∃ R' : ℝ, ∀ (v : S) (c : ℝ) (η : TR.StripSections d p),
    (∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), |q.2| ≤ R' →
      hW.jets.val η q = Ψ (q, stripForm v.1 (q + (0, c))) - Ψ (q, stripForm u q)) →
    (∀ (s : I) t, |t| ≤ R' →
      dist (v.1 (stripPointIn s (t + c))) (u (stripPointIn s t)) < ε) →
    (Φc v c = 0 ↔ P.functional η = 0)

/-- **The piece of a regular disc with its centre.** -/
theorem exists_centredPiece (hp : 2 < p) (hp' : p ≠ ⊤) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr0 : 0 < r) (hr : r < ρ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hne : ∃ z z', u z ≠ u z')
    (hnear : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r / 2)
    (hreg : ∀ (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)),
      IsClampedChart c Φ J R r →
      ∀ (w : TR.StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ (q, stripForm u q)) →
      Function.Surjective (c.deriv hW.jets h) ∧
        Module.finrank ℝ (c.deriv hW.jets h).ker = 1) :
    ∃ (P : Piece hW) (Φc : S → ℝ → ℝ), IsCentredPiece P Φ Ψ J R r u Φc := by
  have hfW : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → (q, stripForm u q) ∈ W := fun q hq =>
    (hnear q ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1
  have hfs := StripDisc.contMDiffOn_stripForm hhol.1
  have hnx : ∃ z, u z ≠ x := by
    obtain ⟨z, z', hz⟩ := hne
    by_contra! h
    exact hz (by rw [h z, h z'])
  obtain ⟨p₀, hp₀, hk⟩ := exists_chartVelocity_ne_zero_of_disc hD hu hnx hfs hfW
  have hfc : Continuous fun q : ℝ × I => stripForm u ((q.2 : ℝ), q.1) :=
    (StripDisc.continuousOn_stripForm u).comp_continuous (by fun_prop)
      fun q => ⟨q.2.2, mem_univ _⟩
  have hUc : Continuous fun q : (S × ℝ) × I => q.1.1.1 (stripPointIn q.2 q.1.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (GLUB.continuous_stripPointIn.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  obtain ⟨ψ, R', ε, Φc, hε, -, hsupp, hψ, hpos, hc₁, hc₂, hΦc⟩ := GLUB.exists_chartCentre
    (U := fun (v : S) s t => v.1 (stripPointIn s t))
    hD.isOpen_target hD.contMDiffOn_inverse hfs hfc hfW hp₀ hk hUc
  have hsupp' : ∀ q : ℝ × ℝ, R' < |q.2| → ψ q = 0 := fun q hq =>
    hsupp q fun h => not_le.2 hq (abs_le.2 h.2)
  obtain ⟨c, hc⟩ := GLUB.exists_isClampedChart hD hJ p hr0 hr
  obtain ⟨P, rfl, -, hfun, hjet, hsmall⟩ := GLUB.exists_piece_of_disc hp hp' hD hJ hu hhol hsm
    hends hW c (hc.radius_eq ▸ hr) (fun q hq v hv => (hc.eq_chart hD hr q hq v hv).1)
    (fun q hq v hv => (hc.eq_chart hD hr q hq v hv).2) (fun q hq => hc.radius_eq.symm ▸ hnear q hq)
    (hreg c hc) hψ hsupp' hpos.ne'
  have hrep : EqOn (CR.rep P.sol) (fun q => Ψ (q, stripForm u q)) strip := fun q hq =>
    (GLUB.rep_eqOn_chart hD (fun a ha => (hnear a ha).1) P.sol
      (hjet.mono fun a ha => congrArg Prod.fst ha) q hq).1
  have hU : (fun s t => u (stripPointIn s t)) = fun (s : I) t => stripForm u ((s : ℝ), t) :=
    funext₂ fun s t => apply_stripPointIn u s t
  refine ⟨P, Φc, hc, hrep, fun q hq => (congrArg norm (hrep hq)).trans_le (hnear q hq).2, hsmall,
    fun f₂ => by rw [hU]; exact hc₁ f₂, fun f₁ => by rw [hU]; exact hc₂ f₁,
    ε, hε, R', fun v c' η hη hclose => ?_⟩
  rw [hfun η]
  suffices h : Φc v c' = localPairing hW.jets ψ hψ η by rw [h]
  refine ((hΦc v c' (fun q => stripForm v.1 (q + (0, c')))
    (fun s t => by simpa using (apply_stripPointIn v.1 s (t + c')).symm)
    (fun s t ht => by simpa [apply_stripPointIn] using hclose s t ht))).trans (integral_congr_ae ?_)
  filter_upwards [hη] with q hq
  rcases le_or_gt |q.2| R' with h | h
  · rw [hq h]
  · simp [hsupp' q h]

namespace IsCentredPiece

variable {P₁ P₂ : Piece hW} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {R r : ℝ} {u : C(closedBall (0 : ℂ) 1, X)} {Φc : S → ℝ → ℝ}

omit [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The values of the increment, moved by `c`, of a section that reads a map in a chart. -/
theorem val_shift_increment {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {T c : ℝ} {f : ℝ × ℝ → X}
    {ξ ζ : TR.StripSections d p}
    (hζ : EqOn (CR.rep (ξ + ζ)) (fun q => GLUB.glueTime T Ψ₁ Ψ₂ (q, f q)) strip)
    {P : Piece hW} {R' : ℝ}
    (hP : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), |q.2| ≤ R' →
      hW.jets.val (hW.shift c ξ) q = hW.jets.val P.sol q)
    (hΨ : ∀ q : ℝ × ℝ, |q.2| ≤ R' →
      GLUB.glueTime T Ψ₁ Ψ₂ (q + (0, c), f (q + (0, c))) = Ψ (q, f (q + (0, c))))
    {g : ℝ × ℝ → Fin d → ℂ} (hsol : EqOn (CR.rep P.sol) g strip) :
    ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), |q.2| ≤ R' →
      hW.jets.val (hW.shift c ζ) q = Ψ (q, f (q + (0, c))) - g q := by
  have hshift : ∀ q : ℝ × ℝ, timeShift c q = q + (0, c) := fun q => by
    simp [timeShift, Prod.ext_iff]
  filter_upwards [hW.coeFn_jets_shift c (ξ + ζ),
    (isTimeInvariant_strip c).quasiMeasurePreserving.ae (hW.coeFn_jets (ξ + ζ)),
    (isTimeInvariant_strip c).quasiMeasurePreserving.ae (CR.rep_ae_eq (ξ + ζ)),
    hW.coeFn_jets P.sol, CR.rep_ae_eq P.sol, hP,
    Lp.coeFn_add (hW.jets.val (hW.shift c ξ)) (hW.jets.val (hW.shift c ζ)),
    ae_restrict_mem CR.measurableSet_strip] with q h₁ h₂ h₃ h₄ h₅ h₆ h₇ hq hqR
  have e : hW.jets.val (hW.shift c (ξ + ζ)) q = CR.rep (ξ + ζ) (timeShift c q) :=
    h₁.1.trans (h₂.1.trans h₃)
  have e' : hW.jets.val P.sol q = g q := h₄.1.trans (h₅.trans (hsol hq))
  rw [← map_add, ← map_add, Pi.add_apply, e, h₆ hqR, e', hshift,
    hζ ⟨by simpa using hq.1, mem_univ _⟩] at h₇
  rw [← hΨ q hqR]
  linear_combination (norm := abel) -h₇

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near the spliced map the centre of the first disc at `-T` vanishes exactly when the first
normalisation does on the increment moved back. -/
theorem centre_left (h : IsCentredPiece P₁ Φ Ψ₁ J R r u Φc) (f₂ : I → ℝ → X) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (v : S) (ζ : TR.StripSections d p),
      EqOn (CR.rep (splicedSection P₁ P₂ T + ζ))
        (fun q => GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm v.1 q)) strip →
      (∀ s t, dist (v.1 (stripPointIn s t))
        (GLUB.splice (fun s t => u (stripPointIn s t)) f₂ (-T) T s t) ≤ ε) →
      (Φc v (-T) = 0 ↔ P₁.functional (hW.shift (-T) ζ) = 0) := by
  obtain ⟨ε, hε, R', hiff⟩ := h.centre_iff
  refine ⟨ε / 2, half_pos hε, R' + 2, fun T hT v ζ hζ hclose => hiff v (-T) _ ?_ fun s t ht => ?_⟩
  · refine val_shift_increment hζ
      (GLUB.ae_val_shift_splicedSection_left (P₁ := P₁) (P₂ := P₂) (by linarith))
      (fun q hq => ?_) h.rep_sol
    rw [GLUB.glueTime, if_pos (by simp only [Prod.snd_add]; linarith [le_abs_self q.2])]
    congr 2
    ext <;> simp
  · have h' := hclose s (t + -T)
    rw [GLUB.splice, if_pos (by linarith [le_abs_self t]),
      show t + -T - -T = t by ring] at h'
    exact h'.trans_lt (half_lt_self hε)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near the spliced map the centre of the second disc at `T` vanishes exactly when the second
normalisation does on the increment moved on. -/
theorem centre_right (h : IsCentredPiece P₂ Φ Ψ₂ J R r u Φc) (f₁ : I → ℝ → X) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (v : S) (ζ : TR.StripSections d p),
      EqOn (CR.rep (splicedSection P₁ P₂ T + ζ))
        (fun q => GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm v.1 q)) strip →
      (∀ s t, dist (v.1 (stripPointIn s t))
        (GLUB.splice f₁ (fun s t => u (stripPointIn s t)) (-T) T s t) ≤ ε) →
      (Φc v T = 0 ↔ P₂.functional (hW.shift T ζ) = 0) := by
  obtain ⟨ε, hε, R', hiff⟩ := h.centre_iff
  refine ⟨ε / 2, half_pos hε, R' + 2, fun T hT v ζ hζ hclose => hiff v T _ ?_ fun s t ht => ?_⟩
  · refine val_shift_increment hζ
      (GLUB.ae_val_shift_splicedSection_right (P₁ := P₁) (P₂ := P₂) (by linarith))
      (fun q hq => ?_) h.rep_sol
    rw [GLUB.glueTime, if_neg (by simp only [Prod.snd_add]; linarith [neg_abs_le q.2])]
    congr 2
    ext <;> simp
  · have h' := hclose s (t + T)
    rw [GLUB.splice, if_neg (by linarith [neg_abs_le t]), add_sub_cancel_right] at h'
    exact h'.trans_lt (half_lt_self hε)

end IsCentredPiece

/-- **The pieces of a pair.**  Two regular discs of index one inside joined chart families give
two joined pieces and their centre functionals. -/
theorem exists_centredPieces (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr0 : 0 < r) (hr : r < ρ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
    (hu₁ : IsWhitneyDisk Tα Tβ x y u₁) (hu₂ : IsWhitneyDisk Tα Tβ y z u₂)
    (hhol₁ : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u₁)
    (hhol₂ : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u₂)
    (hsm₁ : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u₁)
    (hsm₂ : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u₂)
    (hends₁ : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u₁ x y)
    (hends₂ : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u₂ y z)
    (hne₁ : ∃ a a', u₁ a ≠ u₁ a') (hne₂ : ∃ a a', u₂ a ≠ u₂ a')
    (hnear₁ : ∀ q ∈ strip, (q, stripForm u₁ q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁ q)‖ ≤ r / 2)
    (hnear₂ : ∀ q ∈ strip, (q, stripForm u₂ q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂ q)‖ ≤ r / 2)
    (hreg₁ : ∀ (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)),
      IsClampedChart c Φ₁ J R r →
      ∀ (w : TR.StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ₁ (q, stripForm u₁ q)) →
      Function.Surjective (c.deriv hW.jets h) ∧
        Module.finrank ℝ (c.deriv hW.jets h).ker = 1)
    (hreg₂ : ∀ (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)),
      IsClampedChart c Φ₂ J R r →
      ∀ (w : TR.StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ₂ (q, stripForm u₂ q)) →
      Function.Surjective (c.deriv hW.jets h) ∧
        Module.finrank ℝ (c.deriv hW.jets h).ker = 1) :
    ∃ (P₁ P₂ : Piece hW) (Φc₁ Φc₂ : S → ℝ → ℝ),
      IsCentredPiece P₁ Φ₁ Ψ₁ J R r u₁ Φc₁ ∧ IsCentredPiece P₂ Φ₂ Ψ₂ J R r u₂ Φc₂ ∧
        IsJoined P₁ P₂ (R + 1) := by
  obtain ⟨P₁, Φc₁, h₁⟩ :=
    exists_centredPiece (S := S) hp hp' h.fst hr0 hr hJ hu₁ hhol₁ hsm₁ hends₁ hne₁ hnear₁ hreg₁
  obtain ⟨P₂, Φc₂, h₂⟩ :=
    exists_centredPiece (S := S) hp hp' h.snd hr0 hr hJ hu₂ hhol₂ hsm₂ hends₂ hne₂ hnear₂ hreg₂
  exact ⟨P₁, P₂, Φc₁, Φc₂, h₁, h₂,
    GLUB.isJoined_of_isJoinedChart h hr h₁.isClamped h₂.isClamped h₁.small h₂.small⟩

end FloerAnalysis.GLUA
