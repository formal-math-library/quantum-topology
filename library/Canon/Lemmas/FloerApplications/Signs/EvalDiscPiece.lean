/-
Lemmas only: a regular disc in a chart family as a piece normalised by an evaluation.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitEvalDisc
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# A regular disc as an evaluated piece on the strip without punctures

A regular disc of index one that is near the zero section of a chart family is a piece on the
strip without punctures whose coefficients are those of the equation and whose normalisation is
the value of a form at an interior point.  The form is one on a kernel vector, grows along the
disc moved in time, and its border at the piece has the sign of the orbit.  Such a piece is glued
with a triangle at any vertex.

## Main results

* `FarFloer.Signs.IsEvaluatedDisc`: a disc as a piece normalised by an evaluation.
* `FarFloer.Signs.exists_puncturedPiece_eval`: a piece completed by an evaluation.
* `FarFloer.Signs.exists_eval_puncturedPiece`: the piece of a regular disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections isSpaced_empty stripEquiv)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {S : ℝ}

/-- The piece `Q` on the strip without punctures is the disc `u` in the chart family `Φ`, with the
coefficients of the equation, normalised by the value `π` of the form `ℓ` at `p₀`, which is one on
the kernel vector `xD`, grows along the translates of the disc and has the sign of its orbit. -/
structure IsEvaluatedDisc (o : CoherentOrientation 𝒥 Tα Tβ)
    (φ : WhitneyClass Tα Tβ (a : X) b) (O : Set C(closedBall (0 : ℂ) 1, X))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (u : C(closedBall (0 : ℂ) 1, X))
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (ρ r : ℝ) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p G) (p₀ : ℝ × ℝ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ)
    (xD : PuncturedSections d isSpaced_empty p) : Prop where
  nondegenerate : Q.IsNondegenerate
  radius_eq : Q.coeff.radius = r
  lead_eq : ∀ q w, Q.coeff.a q w = chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)
  zero_eq : ∀ q w, Q.coeff.b q w = Punctured.scaledZero ∅
    (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)
  map_sol : ∀ q ∈ HeegaardFloer.strip,
    stripForm u q = Φ (q, Punctured.rep Q.sol q) ∧ ‖Punctured.rep Q.sol q‖ ≤ r / 2
  point : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  value_eq : ∀ ξ, π ξ = ℓ (Punctured.rep ξ p₀)
  functional : ∀ ξ, Q.functional ξ = 0 ↔ π ξ = 0
  kernel : Q.coeff.deriv Q.jets Q.inBall xD = 0
  normalised : π xD = 1
  speed : ∃ v > 0, HasDerivAt (fun h => coordinate Ψ p₀ ℓ h u) v 0
  sign : ∃ ξD : StripSections d p,
    EqOn (Punctured.rep Q.sol) (CR.rep ξD) HeegaardFloer.strip ∧
      IsDecayingSection ρ (CR.rep ξD) ∧
      (∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξD q)) ∧
      (Function.Bijective fun w : StripSections d p =>
        (fderiv ℝ (equation (p := p) Φ fun _ => J) ξD w, ℓ (CR.rep w p₀))) ∧
      Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξD)) (fun _ => J)
        (evalBorder p₀ ℓ) = o.diskSign J φ O

omit [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **A piece completed by an evaluation, on the strip without punctures.**  Where the value of a
form at a point completes the linearisation of a piece to a bijection, there is a nondegenerate
piece on the strip without punctures with the same coefficients and zero, normalised by that
value, and a kernel vector at which the value is one. -/
theorem exists_puncturedPiece_eval {hW : GLUA.IsJetSpace (StripSections d p)
      GLUA.isTimeInvariant_strip Kj} (hp : 2 < p) (hp' : p ≠ ⊤) (P : GLUA.Piece hW) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ HeegaardFloer.strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (hb : Function.Bijective fun w => (P.coeff.deriv hW.jets P.inBall w, ℓ (CR.rep w p₀))) :
    ∃ (n : ℕ) (Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p (Fin n → ℝ)),
      Q.IsNondegenerate ∧
      (Q.coeff.radius = P.coeff.radius ∧ Q.coeff.a = P.coeff.a ∧ Q.coeff.b = P.coeff.b) ∧
      EqOn (Punctured.rep Q.sol) (CR.rep P.sol) HeegaardFloer.strip ∧
      ∃ (π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ)
        (xD : PuncturedSections d isSpaced_empty p),
        (∀ ξ, π ξ = ℓ (Punctured.rep ξ p₀)) ∧ (∀ ξ, Q.functional ξ = 0 ↔ π ξ = 0) ∧
        Q.coeff.deriv Q.jets Q.inBall xD = 0 ∧ π xD = 1 := by
  obtain ⟨P', hP'c, hP's, g, hg, hfun⟩ := exists_evalPiece hp hp' P hp₀ ℓ hb
  obtain ⟨Q, ⟨hQr, -, hQa, hQb, -, -⟩, hQ, -, hQsol, hQfun⟩ :=
    Punctured.exists_puncturedPiece_of_piece hp hp' P'
  let π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ :=
    (Orientation.evalForm hp hp' (⟨p₀, hp₀⟩ : HeegaardFloer.strip) ℓ).comp
      (stripEquiv (d := d) (p := p)).toContinuousLinearMap
  have hπ : ∀ ξ, π ξ = ℓ (Punctured.rep ξ p₀) := fun ξ => by
    rw [Punctured.rep_eq_rep_stripEquiv ξ hp₀]
    simp only [π, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Orientation.evalForm_apply]
  have hπg : ∀ ξ, g (Q.functional ξ) = π ξ := fun ξ => by
    rw [hQfun, (hfun _).1, hπ, Punctured.rep_eq_rep_stripEquiv ξ hp₀]
  have hg0 : g 0 = 0 := by simpa using hπg 0
  obtain ⟨e, he⟩ := id hQ
  obtain ⟨y₁, hy₁⟩ := hg.2 1
  have hx := e.apply_symm_apply (0, y₁)
  rw [he, Prod.mk.injEq] at hx
  exact ⟨P'.rank, Q, hQ, ⟨by rw [hQr, hP'c], by rw [hQa, hP'c], by rw [hQb, hP'c]⟩,
    fun q hq => by rw [hQsol q hq, hP's], π, e.symm (0, y₁), hπ,
    fun ξ => ⟨fun h => by rw [← hπg, h, hg0],
      fun h => hg.1 (((hπg ξ).trans h).trans hg0.symm)⟩,
    hx.1, by rw [← hπg, hx.2, hy₁]⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The piece of a regular disc** with the coefficients of the equation in a chart family. -/
theorem exists_regularDisc_piece (hp : 2 < p) (hp' : p ≠ ⊤)
    {φ : WhitneyClass Tα Tβ (a : X) b} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) (hne : ∃ z, u z ≠ (a : X))
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    (hr₀ : 0 < r) (hr : r < ρ)
    (hnear : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ r / 2)
    (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj)
    (hreg : ∀ c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ), c.radius = r →
      (∀ q v, c.a q v = GLUB.chartA Φ J (q, v)) → (∀ q v, c.b q v = GLUB.chartB Φ J (q, v)) →
      ∀ (w : StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ (q, stripForm u q)) →
      Function.Surjective (c.deriv hW.jets h) ∧ Module.finrank ℝ (c.deriv hW.jets h).ker = 1) :
    ∃ P : GLUA.Piece hW, P.coeff.radius = r ∧
      (∀ q v, P.coeff.a q v = GLUB.chartA Φ J (q, v)) ∧
      (∀ q v, P.coeff.b q v = GLUB.chartB Φ J (q, v)) ∧ IsSectionOf Φ ρ P.sol u ∧
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep P.sol q‖ ≤ r / 2) ∧
      Function.Surjective (P.coeff.deriv hW.jets P.inBall) ∧
      Module.finrank ℝ (P.coeff.deriv hW.jets P.inBall).ker = 1 := by
  obtain ⟨hJc, hwu, -, hhol⟩ := id hu
  have hfs := StripDisc.contMDiffOn_stripForm hhol.1
  have hfW : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → (q, stripForm u q) ∈ W := fun q hq =>
    (hnear q ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1
  -- a weight that pairs with the velocity
  obtain ⟨p₁, hp₁, hk₁⟩ := GLUA.exists_chartVelocity_ne_zero_of_disc hc hwu hne hfs hfW
  have hfc : Continuous fun q : ℝ × unitInterval => stripForm u ((q.2 : ℝ), q.1) :=
    (StripDisc.continuousOn_stripForm u).comp_continuous (by fun_prop)
      fun q => ⟨q.2.2, mem_univ _⟩
  obtain ⟨ψ, Rc, εc, Φc, -, -, hsupp, hψ, hpos, -⟩ := GLUB.exists_chartCentre
    (U := fun (f : C(closedBall (0 : ℂ) 1, X)) s t => f (GLUB.stripPointIn s t))
    hc.isOpen_target hc.contMDiffOn_inverse hfs hfc hfW hp₁ hk₁
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (GLUB.continuous_stripPointIn.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))
  obtain ⟨c, hcr, hca, hcb, -⟩ :=
    exists_coefficients_of_isStripCoeff p hab (mem_univ 0) hr₀ hr
  obtain ⟨P, rfl, -, -, hjet, -⟩ := GLUB.exists_piece_of_disc hp hp' hc hJc hwu hhol hsm hends hW
    c (hcr ▸ hr) (fun q _ v _ => hca q v) (fun q _ v _ => hcb q v)
    (fun q hq => hcr.symm ▸ hnear q hq) (hreg c hcr hca hcb) hψ
    (fun q hq => hsupp q fun h => not_le.2 hq (abs_le.2 h.2)) hpos.ne'
  have hrep := GLUB.rep_eqOn_chart hc (fun q hq => (hnear q hq).1) P.sol
    (hjet.mono fun q hq => congrArg Prod.fst hq)
  have hsec : IsSectionOf Φ ρ P.sol u := by
    refine ⟨⟨r / 2, by linarith, fun q => ?_⟩, fun q hq => (hrep q hq).2⟩
    by_cases hq : q ∈ HeegaardFloer.strip
    · exact (hrep q hq).1 ▸ (hnear q hq).2
    · rw [CR.rep_of_notMem _ hq, norm_zero]; positivity
  obtain ⟨hsur, hker⟩ := hreg P.coeff hcr hca hcb P.sol P.inBall (by
    filter_upwards [hW.coeFn_jets P.sol, hjet] with z h₁ h₂
    rw [h₁.1, h₂])
  exact ⟨P, hcr, hca, hcb, hsec, fun q hq => (hrep q hq).1 ▸ (hnear q hq).2, hsur, hker⟩

/-- **The evaluated piece.**  A regular disc of index one near the zero section of a chart family
is a nondegenerate piece with the coefficients of the equation, normalised by the value of a form
at an interior point, which is one on a kernel vector, grows along the disc moved in time, and
has at the piece the sign of the orbit. -/
theorem exists_eval_puncturedPiece (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) J ∈ 𝒥)
    {φ : WhitneyClass Tα Tβ (a : X) b} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) (hne : ∃ z, u z ≠ (a : X))
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ) (huO : u ∈ O)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    (hr₀ : 0 < r) (hr : r < ρ)
    (hnear : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ r / 2)
    (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj)
    (hreg : ∀ c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ), c.radius = r →
      (∀ q v, c.a q v = GLUB.chartA Φ J (q, v)) → (∀ q v, c.b q v = GLUB.chartB Φ J (q, v)) →
      ∀ (w : StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ (q, stripForm u q)) →
      Function.Surjective (c.deriv hW.jets h) ∧ Module.finrank ℝ (c.deriv hW.jets h).ker = 1) :
    ∃ (n : ℕ) (Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p (Fin n → ℝ)),
      Q.IsNondegenerate ∧ Q.coeff.radius = r ∧
      (∀ q w, Q.coeff.a q w = chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)) ∧
      (∀ q w, Q.coeff.b q w = Punctured.scaledZero ∅
        (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)) ∧
      (∀ q ∈ HeegaardFloer.strip,
        stripForm u q = Φ (q, Punctured.rep Q.sol q) ∧ ‖Punctured.rep Q.sol q‖ ≤ r / 2) ∧
      ∃ p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∃ (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
        (π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ)
        (xD : PuncturedSections d isSpaced_empty p) (v : ℝ) (ξD : StripSections d p),
        (∀ ξ, π ξ = ℓ (Punctured.rep ξ p₀)) ∧ (∀ ξ, Q.functional ξ = 0 ↔ π ξ = 0) ∧
        Q.coeff.deriv Q.jets Q.inBall xD = 0 ∧ π xD = 1 ∧
        0 < v ∧ HasDerivAt (fun h => coordinate Ψ p₀ ℓ h u) v 0 ∧
        EqOn (Punctured.rep Q.sol) (CR.rep ξD) HeegaardFloer.strip ∧
        IsDecayingSection ρ (CR.rep ξD) ∧
        (∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξD q)) ∧
        (Function.Bijective fun w : StripSections d p =>
          (fderiv ℝ (equation (p := p) Φ fun _ => J) ξD w, ℓ (CR.rep w p₀))) ∧
        Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξD)) (fun _ => J)
          (evalBorder p₀ ℓ) = o.diskSign J φ O := by
  obtain ⟨P, hcr, hca, hcb, hsec, hsmall, hsur, hker⟩ :=
    exists_regularDisc_piece hp hp' hu hsm hends hne hc hab hr₀ hr hnear hW hreg
  have hco : IsFamilyCoefficients P.coeff Φ (fun _ => J) r :=
    ⟨hcr, fun q _ v _ => hca q v, fun q _ v _ => hcb q v⟩
  rw [← fderiv_equation_sol P hco] at hsur hker
  obtain ⟨p₀, hp₀, ℓ, v, hv, hder, hbij, hsign⟩ := exists_diskSign_eq_familySign (o := o)
    hI hF hp hp' hL hJm hs hc hr hu hsm hends hne hO huO P hco hsec hsur hker
  have hp₀' : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩
  have hbij' := hbij
  rw [fderiv_equation_sol P hco] at hbij'
  obtain ⟨n, Q, hQ, ⟨hQr, hQa, hQb⟩, hQsol, π, xD, hπ, hzero, hxD, hπ1⟩ :=
    exists_puncturedPiece_eval hp hp' P hp₀' ℓ hbij'
  exact ⟨n, Q, hQ, hQr.trans hcr, fun q w => by rw [hQa, hca]; rfl,
    fun q w => by rw [hQb, hcb, Punctured.scaledZero, Punctured.scale_empty, one_smul]; rfl,
    fun q hq => hQsol hq ▸ ⟨hsec.2 q hq, hsmall q hq⟩,
    p₀, hp₀, ℓ, π, xD, v, P.sol, hπ, hzero, hxD, hπ1, hv, hder, hQsol,
    isDecayingSection_rep hc hsm hends hsec, hsec.2, hbij, hsign.symm⟩

/-- The piece of a regular disc as an evaluated disc. -/
theorem exists_isEvaluatedDisc (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) J ∈ 𝒥)
    {φ : WhitneyClass Tα Tβ (a : X) b} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) (hne : ∃ z, u z ≠ (a : X))
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ) (huO : u ∈ O)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    (hr₀ : 0 < r) (hr : r < ρ)
    (hnear : ∀ q ∈ HeegaardFloer.strip, (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ r / 2)
    (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj)
    (hreg : ∀ c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ), c.radius = r →
      (∀ q v, c.a q v = GLUB.chartA Φ J (q, v)) → (∀ q v, c.b q v = GLUB.chartB Φ J (q, v)) →
      ∀ (w : StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ (q, stripForm u q)) →
      Function.Surjective (c.deriv hW.jets h) ∧ Module.finrank ℝ (c.deriv hW.jets h).ker = 1) :
    ∃ (n : ℕ) (Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p (Fin n → ℝ)) (p₀ : ℝ × ℝ)
      (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ)
      (xD : PuncturedSections d isSpaced_empty p),
      IsEvaluatedDisc o φ O J u Φ Ψ ρ r Q p₀ ℓ π xD := by
  obtain ⟨n, Q, hQ, hQr, hQa, hQb, hQs, p₀, hp₀, ℓ, π, xD, v, ξD, hπ, hfun, hxD, hπ1, hv, hder,
      hdata⟩ :=
    exists_eval_puncturedPiece (o := o) hI hF hp hp' hL hJm hs hu hsm hends hne hO huO hc hab hr₀
      hr hnear hW hreg
  exact ⟨n, Q, p₀, ℓ, π, xD, hQ, hQr, hQa, hQb, hQs, hp₀, hπ, hfun, hxD, hπ1, ⟨v, hv, hder⟩, ξD,
    hdata⟩

end FarFloer.Signs

end
