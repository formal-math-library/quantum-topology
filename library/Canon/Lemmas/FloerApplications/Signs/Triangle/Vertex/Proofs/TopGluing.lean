/-
Lemmas only: a rigid triangle and a regular disc at the top vertex are glued with their sign.
-/
import Canon.Lemmas.FloerApplications.Signs.EvalDiscPiece
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TopSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TopUnits
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.Evaluations
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.TopEvaluations
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TopVertexGlue

/-!
# Gluing with signs at the top vertex

A rigid triangle and a regular disc of index one that leaves its top vertex are pieces in joined
chart families, the disc normalised by the value of a form that grows along it.  Along the neck
that value completes the linearisation with the sign of the triangle times that of the disc, and
it is lower at longer necks.  So the configuration is glued with minus that product.

## Main results

* `FarFloer.Signs.isGluedWithSign_of_joinedTop`: the configuration in joined chart families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleOrientation)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {F : Orientation.FramedTori (d := d) Tα Tγ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {q v : ↥(Tα ∩ Tγ)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The configuration at the top vertex.**  In joined chart families along a rigid triangle and
a regular disc of index one leaving its top vertex, a gluable configuration of the two is glued
with minus the product of their signs. -/
theorem isGluedWithSign_of_joinedTop (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤) {S : ℝ}
    (hI : Orientation.complexPath d X ∈ 𝒥ac) (hF : F.ExtendsLocally)
    (hL : Continuation.IsStraightJoining Tα Tγ (fun _ => Jac) S) (hJac : Jac ∈ 𝒥ac)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) Jac ∈ 𝒥ac)
    (hS₁ : IsTriangleSetting Tα Tβ Tγ (x : X) y q Jab Jbc Jac K)
    (hS₂ : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    {c₀ : TriangleClass Tα Tβ Tγ (x : X) y q}
    (hA₁ : IsTriangleSpace p K c₀ (Subtype.val : triangleModuli 𝓘(ℝ, Fin d → ℂ) K c₀ →
      C(closedBall (0 : ℂ) 1, X)))
    {A : Type*} [TopologicalSpace A] {ev : A → C(closedBall (0 : ℂ) 1, X)}
    {χ : TriangleClass Tα Tβ Tγ (x : X) y v} (hA₂ : IsTriangleSpace p K χ ev)
    (hchart : ∀ a : A, ∃ e : OpenPartialHomeomorph A ℝ, a ∈ e.source)
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R₁ R' : ℝ}
    (hJ₁ : IsJoinedTop Tα Tβ Tγ (x : X) y q v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R₁)
    (habw : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (TR.chartLead Φ₂ fun _ => Jac) (TR.chartZero Φ₂ fun _ => Jac))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K c₀)
    {ξ : PuncturedSections d isSpaced_zero p} (hξ : IsTriangleSection Φ₁ ρ (rep ξ) u)
    (hξρ : ∀ a, ‖rep ξ a‖ ≤ ρ / 4)
    (hbij : ∀ η : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ₁ ρ (rep η) u →
      Function.Bijective ((fderiv ℝ (puncturedMap
        (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (0, η)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (PuncturedSections d isSpaced_zero p))))
    {φ : WhitneyClass Tα Tγ (q : X) v} {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) Jac Tα Tγ (q : X) v φ)
    (hwsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w)
    (hwends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (q : X) v) (hnx : ∃ z, w z ≠ (q : X))
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) Jac Tα Tγ (q : X) v φ) (hwO : w ∈ O)
    (hnear : ∀ a ∈ strip, (a, stripForm w a) ∈ W₂ ∧ ‖Ψ₂ (a, stripForm w a)‖ ≤ ρ / 4)
    {Kj : ℝ} (hjs : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj)
    (hregD : ∀ c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ), c.radius = ρ / 2 →
      (∀ a z, c.a a z = GLUB.chartA Φ₂ Jac (a, z)) → (∀ a z, c.b a z = GLUB.chartB Φ₂ Jac (a, z)) →
      ∀ (w' : TR.StripSections d p) (h : c.InBall hjs.jets w'),
      (⇑(hjs.jets.val w') =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun a => Ψ₂ (a, stripForm w a)) →
      Function.Surjective (c.deriv hjs.jets h) ∧ Module.finrank ℝ (c.deriv hjs.jets h).ker = 1)
    (hglue : IsVertexGluable ev 0 u w)
    (hne₁ : ∃ s t, u (vertexReading 0 s t) ≠ u (vertexPoint (0 - 1)))
    (hne₂ : ∃ s t, w (GLUB.stripPointIn s t) ≠ w (vertexPoint 0))
    (hsec : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R → ∀ (a : A) (r : ℝ), r < ρ →
      (∀ q ∈ FloerAnalysis.triangleStrip,
        (q, stripForm (ev a) q) ∈ W ∧ ‖Ψ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ η : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ ρ (rep η) (ev a)) :
    IsGluedWithSign ev 0 u w (positiveTriangleCoordinates o p K χ ev)
      (-(o.triangleSign K c₀ u * oac.diskSign Jac φ O)) := by
  obtain ⟨hW, hq₀, -, -⟩ := id hu
  obtain ⟨-, hWw, hqw, -⟩ := id hw
  obtain ⟨T₀, -, hKac, -⟩ := hS₁.late
  set R := max (max R₁ T₀) R'
  have hJ := hJ₁.mono ((le_max_left R₁ T₀).trans (le_max_left _ _) : R₁ ≤ R)
  have hρ := hJ.fst.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  -- the piece of the disc
  have hnear' : ∀ a ∈ strip, (a, stripForm w a) ∈ W₂ ∧
      ‖Ψ₂ (a, stripForm w a)‖ ≤ ρ / 2 / 2 := fun a ha =>
    ⟨(hnear a ha).1, (hnear a ha).2.trans_eq (by ring)⟩
  obtain ⟨k, Q, hQn, hQr, hQa, hQb, hQsol, p₀, hp₀, ℓ, π, xD, w₀, ξD, hπ, hfun, hxD, hπ1, hw₀,
      hder, hsolD, hξD, hD, hbD, hfam⟩ :=
    exists_eval_puncturedPiece (o := oac) (a := q) (b := v) hI hF hp hp' hL hJac hs hw hwsm
      hwends hnx hO hwO hJ.snd habw (half_pos hρ) hr hnear' hjs hregD
  -- the two pieces
  obtain ⟨Rt, habt⟩ := hS₁.coeff _ _ _ _ _ _ hJ.fst
  obtain ⟨P, hP, hPtrue, hPa, hPb, hPsol⟩ := exists_vertexPieces hp hp' habt (half_pos hρ) hr
    (fun a => by linarith [hξρ a]) hξ (hA₁.good _ _ _ _ _ _ hJ.fst ⟨u, hu⟩ ξ hξ).2
    (hbij ξ hξ) Q hQn hQr
  subst hPtrue
  have hrad : ∀ k, (P k).coeff.radius = ρ / 2 := fun k => (hP k).2
  have hu₀ : IsTriangleSection Φ₁ ρ (rep (P false).sol) u :=
    ⟨⟨ρ / 2 / 2, by linarith, fun a _ => norm_rep_sol_le hrad false a⟩, hPsol⟩
  obtain ⟨hgood, hzero⟩ := hA₁.good _ _ _ _ _ _ hJ.fst ⟨u, hu⟩ (P false).sol hu₀
  have hrigid := hbij (P false).sol hu₀
  rw [← (contDiffAt_triangleEquation hS₁ hp hp' hJ.fst
    (exists_norm_rep_le_of_isTriangleSection hJ.fst hu₀)).2] at hrigid
  -- the coefficients along the neck
  have htop : ∀ a ∈ FloerAnalysis.triangleStrip, R < a.2 → K (trianglePoint a) = Jac a.1 :=
    fun a ha haT => by
    have h := hKac a ⟨ha.1.1, mem_univ _⟩
      (((le_max_right R₁ T₀).trans (le_max_left _ _)).trans haT.le)
    rwa [Orientation.stripPoint_eq_stripMap] at h
  have hPj := hJ.isJoinedPieces (lt_add_one R) rfl hrad hPb hp hp'
  obtain ⟨B, hcoef⟩ := hJ.eventually_glued_coefficients (S := univ) (σ₀ := fun _ => 0)
    (τ := fun _ => 0) (lt_add_one R) rfl rfl hrad hPb hr habw subsingleton_of_subsingleton.isCompact
    convex_univ continuous_const (fun _ => mem_univ _) (fun _ _ => rfl) continuousOn_const
    (fun _ _ _ => mem_univ _) htop (fun ε hε => ⟨0, fun _ _ _ => by simpa using hε.le⟩)
    hPa hQa hQb (max_le (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one)
      (by linarith [hJ.fst.time_nonneg]))
  have hab : ∀ᶠ T in atTop, ∃ R'', IsPuncturedCoeff {0}
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R''
      (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) :=
    (eventually_ge_atTop (R + 1)).mono fun T hT =>
      hS₂.coeff _ _ _ _ _ _ (hJ.isTriangleChart_glue hT)
  have hp₀' : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩
  have : Subsingleton (Fin (bif false then k else 0) → ℝ) :=
    ⟨fun f g => funext fun a => a.elim0⟩
  have hts := (congrArg (fun ψ => o.sign ψ K (triangleRep Φ₁ K (rep (P false).sol))
    (Orientation.noBorder d)) hq₀).trans
    (sign_noBorder_eq_triangleSign o rfl hS₁ hK hp hp' hu hJ.fst hu₀ hgood hzero hrigid)
  obtain ⟨δs, hδs, Ts, hsign⟩ := exists_sign_top_slice o.toTriangleDeterminantOrientation
    o.hasOutgoingLaw hJac hK hS₁ hS₂ hJ hr rfl rfl hrad hp hp' hPj
    (fun k => (hP k).1) hcoef hab hfun hxD hπ1 hp₀' (zero_lt_one.trans_eq (hπ1.symm.trans (hπ xD)))
    hW hu₀ hgood hrigid hI hF hL hs hξD ⟨w, hWw⟩ hD hqw hsolD hbD
  have hder' : HasDerivAt (fun h => ℓ (Ψ₂ (p₀, stripForm w (p₀.1, p₀.2 + h)))) w₀ 0 :=
    hder.congr_of_eventuallyEq (Eventually.of_forall fun h => by
      simp [coordinate, Continuation.stripForm_translate h w hp₀'])
  have hbd : ∀ k, ∃ L, 0 ≤ L ∧ ∀ η : PuncturedSections d (isSpaced_vertexPunctures k) p,
      ∀ m : ℝ, (∀ a, ‖rep η a‖ ≤ m) → ‖(P k).functional η‖ ≤ L * m := fun k => by
    cases k
    · exact ⟨0, le_rfl, fun η m _ => by simp [Subsingleton.elim ((P false).functional η) 0]⟩
    · exact exists_functional_le_eval (P true).functional hπ hfun hπ1
  have hnode : w (vertexPoint 2) = u (vertexPoint 0) :=
    (hWw.1 _ rfl).trans (hW.apply_vertexPoint 0).symm
  exact isGluedWithSign_of_approximations hS₂ hA₂ hK hp hp' hchart hnode hne₁ hne₂ hglue hsec
    (exists_top_approximations o.toTriangleDeterminantOrientation hJ hr rfl rfl hrad hu₀
      (fun a ha => (hQsol a ha).1) hnode hp hp' hPj (fun k => (hP k).1) hcoef hbd hA₂ hp₀' hw₀
      hder' ⟨δs, hδs, Ts, fun T hT hN η h₁ h₂ h₃ z hz hzs =>
        ⟨(hsign T hT hN η h₁ h₂ h₃ z hz hzs).1,
          (hsign T hT hN η h₁ h₂ h₃ z hz hzs).2.trans (congrArg₂ (· * ·) hts hfam)⟩⟩)

end FarFloer.Signs

end
