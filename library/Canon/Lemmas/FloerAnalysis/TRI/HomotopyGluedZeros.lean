/-
Glued zeros of a triangle and a disc for a path of families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyCoreTerm
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGlueColumn
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedCoeff
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# Glued zeros along a path of families

Let a path of families over the triangle move only over a core, and let a triangle of one time be
a zero at which the derivative of the equation in time and section is bijective.  Then it is a
piece that is nondegenerate with the derivative in time as column, and with a nondegenerate disc
at the top vertex it has, at every long neck, exactly one small time and increment that solve the
glued equation (Ozsváth and Szabó, Proposition 8.13).

## Main definitions and results

* `FloerAnalysis.Punctured.exists_pathPiece`: the piece.
* `FloerAnalysis.Punctured.HasGluedPathZeros`: the glued zeros.
* `FloerAnalysis.IsJoinedTop.hasGluedPathZeros`: they exist.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace Punctured

open GLUB (Jets Coefficients)

/-- A zero with values well inside the ball is a piece without normalisation, whose linearisation
is the derivative of the equation in the section. -/
theorem exists_piece_of_zero {d : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Set ℝ} {ρ R r : ℝ} {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ} {c : ℝ}
    (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) (hr : 0 < r)
    (hrρ : r < ρ) {ξ : PuncturedSections d hC p} (hξ : ∀ x, 2 * ‖rep ξ x‖ ≤ r)
    (hzero : puncturedMap a b (c, ξ) = 0) :
    ∃ Q : PuncturedPiece (CR.realSubspace d) hC p (Fin 0 → ℝ),
      Q.sol = ξ ∧ Q.coeff.radius = r ∧ (∀ x v, Q.coeff.a x v = a x (c, v)) ∧
        (∀ x v, Q.coeff.b x v = scaledZero C b x (c, v)) ∧ Q.functional = 0 ∧
        ∀ η, Q.coeff.deriv Q.jets Q.inBall η = fderiv ℝ (puncturedMap a b) (c, ξ) (0, η) := by
  obtain ⟨J, hJ⟩ := exists_jets (d := d) (hC := hC) hp hp'
  obtain ⟨K, hKr, hKa, hKb, -⟩ := exists_coefficients p hab hc hr hrρ
  have hsol : ∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ x‖ ≤ r / 2 := by
    filter_upwards [hJ ξ] with x hx
    rw [hx.1]
    linarith [hξ x]
  have hin : K.InBall J ξ := by
    filter_upwards [hsol] with x hx
    rw [mem_closedBall_zero_iff, hKr]
    linarith
  have hd : DifferentiableAt ℝ (puncturedMap a b) (c, ξ) :=
    ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds
        ⟨hc, r, hrρ, fun x => by linarith [hξ x, norm_nonneg (rep ξ x)]⟩)).differentiableAt
        (by simp)
  have hD := (hd.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c ξ)).unique
    (hasFDerivAt_puncturedMap_slice hJ hKa hKb hin (half_pos hr) (by
      filter_upwards [hsol] with x hx
      rw [hKr]
      linarith))
  have hst : IsStoredJets J := fun η => by
    filter_upwards [hJ η, rep_ae_eq η] with x hx hr'
    exact ⟨hx.1.trans hr'.symm, hx.2⟩
  exact ⟨{
    jets := J
    isStoredJets := hst
    coeff := K
    sol := ξ
    ae_norm_sol_le := by rw [hKr]; exact hsol
    op_sol := (op_eq_puncturedMap hJ hKa hKb hin).trans hzero
    functional := 0
    window := 0
    functional_eq_zero := fun _ _ => rfl }, rfl, hKr, hKa, hKb, rfl,
    fun η => by rw [← hD]; rfl⟩

/-- **A zero regular with the parameter is a piece.**  Where the derivative of the equation in
parameter and section is bijective, the piece is nondegenerate with the derivative in the
parameter as column. -/
theorem exists_pathPiece {d : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Set ℝ} {ρ R r : ℝ} {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ} {c : ℝ}
    (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) (hr : 0 < r)
    (hrρ : r < ρ) {ξ : PuncturedSections d hC p} (hξ : ∀ x, 2 * ‖rep ξ x‖ ≤ r)
    (hzero : puncturedMap a b (c, ξ) = 0)
    (hbij : Function.Bijective (fderiv ℝ (puncturedMap a b) (c, ξ))) :
    ∃ Q : PuncturedPiece (CR.realSubspace d) hC p (Fin 0 → ℝ),
      Q.IsNondegenerateWith (parameterColumn a b c ξ) ∧ Q.sol = ξ ∧ Q.coeff.radius = r ∧
        (∀ x v, Q.coeff.a x v = a x (c, v)) ∧
        ∀ x v, Q.coeff.b x v = scaledZero C b x (c, v) := by
  have := completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  obtain ⟨Q, hQsol, hQr, hQa, hQb, hQf, hQd⟩ :=
    exists_piece_of_zero hp hp' hab hc hr hrρ hξ hzero
  refine ⟨Q, ?_, hQsol, hQr, hQa, hQb⟩
  set D := fderiv ℝ (puncturedMap a b) (c, ξ) with hDdef
  set L : PuncturedSections d hC p × ℝ →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure C) × (Fin 0 → ℝ) :=
    (D.comp ((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _))).prod 0
  have hinj : L.ker = ⊥ := LinearMap.ker_eq_bot.2 fun u v h => by
    have h' : D (u.2, u.1) = D (v.2, v.1) := congrArg Prod.fst h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hbij.1 h')
    exact Prod.ext h₂ h₁
  have hsurj : L.range = ⊤ := LinearMap.range_eq_top.2 fun y =>
    (hbij.2 y.1).elim fun u hu => ⟨(u.2, u.1), Prod.ext hu (Subsingleton.elim _ _)⟩
  refine ⟨ContinuousLinearEquiv.ofBijective L hinj hsurj, fun z => Prod.ext ?_
    (Subsingleton.elim _ _)⟩
  rw [hQd]
  show D (z.2, z.1) = _
  rw [parameterColumn, ← hDdef, ← map_smul, ← map_add]
  simp

section Spliced

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {R : Submodule ℝ V} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {T : ℝ}

/-- When the disc brings no punctures, the spliced section is, low on the strip, the zero of the
triangle. -/
theorem gluedSection_eq_sol_low (hN : IsLongNeck C T) (hg : gluePunctures C T = C false)
    {J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)}
    (hJ : IsStoredJets J) : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), x.2 < T - 2 →
      (gluedSection P hN : Lp (V × V × V) p (puncturedMeasure (gluePunctures C T))) x =
        ((P false).sol : Lp (V × V × V) p (puncturedMeasure (C false))) x := by
  filter_upwards [coeFn_jets_gluedSection P hN hJ, hJ (gluedSection P hN),
    ae_moveTime ((P false).isStoredJets (P false).sol) (gluePunctures C T) (glueShift T false)]
    with x ⟨h₁, h₂, h₃⟩ ⟨e₁, e₂, e₃⟩ ⟨f₁, f₂, f₃⟩ hx
  obtain ⟨⟨s₁, s₂⟩, t₁, t₂⟩ := (spliceCut_eq T (t := x.2)).1 (by linarith)
  have hm : moveTime (glueShift T false) x = x := by simp [moveTime, glueShift]
  have hs : scaleRatio (C false) (gluePunctures C T) (glueShift T false) x = 1 := by
    rw [scaleRatio, hm, hg]
    exact (scale_spec (C false) x).2.2
  simp only [Fintype.sum_bool, t₁, t₂, s₁, s₂, zero_smul, mul_zero, one_smul, zero_add, add_zero,
    movedJet, hs, hm] at h₁ h₂ h₃
  rw [hm] at f₁ f₂ f₃
  exact Prod.ext (e₁.symm.trans (h₁.trans f₁))
    (Prod.ext (e₂.symm.trans (h₂.trans f₂)) (e₃.symm.trans (h₃.trans f₃)))

end Spliced

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]

/-- At every long neck exactly one time near `τ₀` and increment with small values solve the glued
equation of the path `H` with both normalisations zero, and they tend to `τ₀` and zero with the
length of the neck. -/
def HasGluedPathZeros (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k))
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (τ₀ : ℝ) : Prop :=
  ∃ m > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
    ∃ (τ : ℝ) (η : PuncturedSections d (hN.isSpaced hC) p), |τ - τ₀| ≤ ε ∧ ‖η‖ ≤ ε ∧
      gluedEquation Φ₁ Φ₂ (H τ) T (gluedSection P hN + η) = 0 ∧
      (∀ k, gluedFunctional P hN k η = 0) ∧
      ∀ τ' ζ, |τ' - τ₀| ≤ m → gluedEquation Φ₁ Φ₂ (H τ') T (gluedSection P hN + ζ) = 0 →
        (∀ k, gluedFunctional P hN k ζ = 0) → (∀ q, ‖rep ζ q‖ ≤ m) → τ' = τ ∧ ζ = η

end Punctured

namespace IsJoinedTop

open Punctured
open GLUB (Coefficients Jets)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y v z : X} {ρ R r R₀ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {τ₀ : ℝ} {U : Set ℝ} {R' Rc : ℝ}

/-- **The glued equation along a path.**  At a time the glued equation is that at the base time
plus the change over the core. -/
theorem gluedEquation_eq_add (h : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hconst : ∀ q ∈ triangleStrip, q ∉ core {0} Rc → ∀ τ, H τ (trianglePoint q) =
      H τ₀ (trianglePoint q))
    {C' : Finset ℝ} {h' : IsSpaced C'} (hC' : C' = {0}) {T : ℝ} (hT : Rc < 2 * T - R)
    (ξ : PuncturedSections d h' p) (hξ : ∀ q, ‖rep ξ q‖ < ρ) {t : ℝ}
    {f g : Lp (Fin d → ℂ) p (puncturedMeasure C')}
    (hf : f =ᵐ[puncturedMeasure C'] fun q =>
      TR.jetExpr (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => H τ₀)
        (scaledZero C' (triangleZero (glueTop T Φ₁ Φ₂)
          fun _ : EuclideanSpace ℝ (Fin 0) => H τ₀)) q
        (0, (ξ : Lp (TR.Jet d) p (puncturedMeasure C')) q))
    (hg : g =ᵐ[puncturedMeasure C'] fun q =>
      coreChange {0} (triangleLead Φ₁ H) (triangleZero Φ₁ H) τ₀ t q
        ((ξ : Lp (TR.Jet d) p (puncturedMeasure C')) q)) :
    gluedEquation Φ₁ Φ₂ (H (τ₀ + t)) T ξ = f + g := by
  subst hC'
  have key : (fun q => TR.jetExpr
      (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => H (τ₀ + t))
      (scaledZero {0} (triangleZero (glueTop T Φ₁ Φ₂)
        fun _ : EuclideanSpace ℝ (Fin 0) => H (τ₀ + t))) q
      ((0 : EuclideanSpace ℝ (Fin 0)), (ξ : Lp (TR.Jet d) p (puncturedMeasure {0})) q))
        =ᵐ[puncturedMeasure {0}] ↑(f + g) := by
    filter_upwards [Lp.coeFn_add f g, hf, hg, ae_mem_puncturedStrip ({0} : Finset ℝ),
      rep_ae_eq ξ] with q hs hfq hgq hq hr
    rw [hs, Pi.add_apply, hfq, hgq]
    rw [puncturedStrip_zero] at hq
    set j : TR.Jet d := (ξ : Lp (TR.Jet d) p (puncturedMeasure {0})) q
    have hj : j.1 ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (hr ▸ hξ q)
    simp only [coreChange_eq, TR.jetExpr, scaledZero]
    by_cases hc : q ∈ core {0} Rc
    · have hlt : q.2 < 2 * T - R := (le_of_eq rfl).trans_lt (hc.1.2.2.trans_lt hT)
      obtain ⟨a₁, b₁⟩ := h.triangle_coefficients_left
        (J := fun _ : EuclideanSpace ℝ (Fin 0) => H (τ₀ + t)) hq hlt
        (a := ((0 : EuclideanSpace ℝ (Fin 0)), j.1)) hj
      obtain ⟨a₀, b₀⟩ := h.triangle_coefficients_left
        (J := fun _ : EuclideanSpace ℝ (Fin 0) => H τ₀) hq hlt
        (a := ((0 : EuclideanSpace ℝ (Fin 0)), j.1)) hj
      rw [a₁, b₁, a₀, b₀]
      simp only [triangleLead, triangleZero, sub_apply, smul_sub]
      abel
    · simp only [triangleLead, triangleZero, hconst q hq hc (τ₀ + t), sub_self, zero_apply,
        smul_zero, add_zero]
  have hm := (Lp.memLp (f + g)).ae_eq key.symm
  rw [gluedEquation, puncturedMap, dif_pos hm]
  exact Lp.ext ((MemLp.coeFn_toLp hm).trans key)

variable {n : ℕ}
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures k) p
    (Fin (bif k then n else 0) → ℝ)}

/-- The change over the core on a glued strip, with what gluing needs of it. -/
theorem exists_path_term (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff {0} U ρ R' (triangleLead Φ₁ H) (triangleZero Φ₁ H)) (hτ₀ : τ₀ ∈ U)
    (hr₀ : 0 < r) (hr : r < ρ) (hrad : ∀ k, (P k).coeff.radius = r)
    (hconst : ∀ q ∈ triangleStrip, q ∉ core {0} Rc → ∀ τ, H τ (trianglePoint q) =
      H τ₀ (trianglePoint q))
    (col : Lp (Fin d → ℂ) p (puncturedMeasure (vertexPunctures false)))
    (hcol : col = parameterColumn (hC := isSpaced_zero) (triangleLead Φ₁ H) (triangleZero Φ₁ H) τ₀
      (P false).sol) :
    (∀ᵐ q ∂puncturedMeasure (vertexPunctures false), Rc < |q.2| → col q = 0) ∧
    ∃ K ≥ (0 : ℝ), ∃ δ > 0, δ ≤ r / 2 ∧ ∀ θ > 0, ∃ ρ₀ > 0, ∀ᶠ T in atTop,
      ∀ hN : IsLongNeck vertexPunctures T,
      ∀ Jt : Jets (puncturedMeasure (gluePunctures vertexPunctures T)) p (Fin d → ℂ)
        (PuncturedSections d (hN.isSpaced isSpaced_vertexPunctures) p), IsStoredJets Jt →
      ∃ F : PuncturedSections d (hN.isSpaced isSpaced_vertexPunctures) p × ℝ →
          Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures vertexPunctures T)), F 0 = 0 ∧
        (∀ z ∈ closedBall (0 : PuncturedSections d (hN.isSpaced isSpaced_vertexPunctures) p × ℝ) ρ₀,
          ∀ z' ∈ closedBall
            (0 : PuncturedSections d (hN.isSpaced isSpaced_vertexPunctures) p × ℝ) ρ₀,
          ‖F z - F z' - (z.2 - z'.2) • shiftValue (hN.isShiftCut_ins false) col‖ ≤
            θ * ‖z - z'‖) ∧
        ∀ z, |z.2| ≤ δ → (∀ q, ‖rep z.1 q‖ ≤ δ) →
          ‖F z‖ ≤ K * |z.2| * (1 + ‖z.1‖) ∧
          F z =ᵐ[puncturedMeasure (gluePunctures vertexPunctures T)] fun q =>
            coreChange {0} (triangleLead Φ₁ H) (triangleZero Φ₁ H) τ₀ z.2 q
              (((gluedSection P hN + z.1 :
                PuncturedSections d (hN.isSpaced isSpaced_vertexPunctures) p) :
                Lp (TR.Jet d) p (puncturedMeasure (gluePunctures vertexPunctures T))) q) := by
  have hhalf : ∀ q, 2 * ‖rep (P false).sol q‖ ≤ r := fun q => by
    linarith [norm_rep_sol_le hrad false q]
  obtain ⟨hsupp, K, hK, δ, hδ, hδr, -, hF⟩ := exists_core_term (C := {0}) (hC := isSpaced_zero)
    (ξ₀ := (P false).sol) hp hp' hab hτ₀ hr₀ hr hhalf fun q hq hqc t _ w _ => by
      rw [puncturedStrip_zero] at hq
      simp only [triangleLead, triangleZero, hconst q hq hqc t, and_self]
  refine ⟨hcol ▸ hsupp, K, hK, δ, hδ, hδr, fun θ hθ => ?_⟩
  obtain ⟨ρ₀, hρ₀, hF⟩ := hF θ hθ
  refine ⟨ρ₀, hρ₀, ?_⟩
  filter_upwards [eventually_gt_atTop (Rc + 2), eventually_ge_atTop (4 * Rc)] with T hTR hTw hN Jt
    hst
  have hg : gluePunctures vertexPunctures T = vertexPunctures false := by
    simp [gluePunctures, vertexPunctures]
  refine hF (gluePunctures vertexPunctures T) (hN.isSpaced isSpaced_vertexPunctures) hg
    (gluedSection P hN) ?_ (fun q => ?_) (shiftValue (hN.isShiftCut_ins false) col) ?_
  · filter_upwards [gluedSection_eq_sol_low P hN hg hst] with q hq hc
    exact hq (by linarith [hc.1.2.2])
  · have h2 : ‖rep (gluedSection P hN) q‖ ≤ r / 2 := by
      refine norm_rep_le_of_ae_norm_le _ (half_pos hr₀).le ?_ q
      filter_upwards [ae_norm_val_gluedSection_le P hN hrad hst,
        hst (gluedSection P hN)] with q h₁ h₂
      rwa [← h₂.1]
    linarith
  · have hm : ∀ q : ℝ × ℝ, moveTime (glueShift T false) q = q := fun q => by
      simp [moveTime, glueShift]
    filter_upwards [coeFn_shiftValue_smul (hN.isShiftCut_ins false) col,
      ae_moveTime (hcol ▸ hsupp : ∀ᵐ q ∂puncturedMeasure (vertexPunctures false),
        Rc < |q.2| → col q = 0) (gluePunctures vertexPunctures T) (glueShift T false)] with q hq h0
    rw [hq, hm]
    rw [hm] at h0
    subst hcol
    by_cases hb : Rc < |q.2|
    · rw [h0 hb, smul_zero, smul_zero]
      exact (h0 hb).symm
    obtain ⟨c₁, -, -, -⟩ := cuts_eq_of_abs_le hN.four_le hTw (j := false) (t := q.2)
      (by simpa [glueShift] using not_lt.1 hb) false
    rw [c₁, if_pos rfl, scaleRatio, hm, hg, (scale_spec _ q).2.2, one_smul, one_smul]
    rfl

/-- **Glued zeros along a path.**  A triangle that is a piece nondegenerate with the derivative in
time as column and a nondegenerate disc, in joined charts, have glued zeros for the path when the
coefficients of the base time in the glued chart tend, within one bound, to those of the pieces. -/
theorem hasGluedPathZeros (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hR₀ : R < R₀)
    (hr : r < ρ) (hrad : ∀ k, (P k).coeff.radius = r)
    (hb₁ : ∀ q w, (P false).coeff.b q w =
      scaledZero (vertexPunctures false) (triangleZero Φ₁ H) q (τ₀, w))
    (hcoef : ∃ B, ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck vertexPunctures T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures vertexPunctures T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        (∀ q w, c.a q w = triangleLead (glueTop T Φ₁ Φ₂)
          (fun _ : EuclideanSpace ℝ (Fin 0) => H τ₀) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures vertexPunctures T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => H τ₀) q (0, w))
    (hab : IsPuncturedCoeff {0} U ρ R' (triangleLead Φ₁ H) (triangleZero Φ₁ H)) (hτ₀ : τ₀ ∈ U)
    (hconst : ∀ q ∈ triangleStrip, q ∉ core {0} Rc → ∀ τ, H τ (trianglePoint q) =
      H τ₀ (trianglePoint q))
    (hreg₀ : (P false).IsNondegenerateWith
      (parameterColumn (hC := isSpaced_zero) (triangleLead Φ₁ H) (triangleZero Φ₁ H) τ₀
        (P false).sol))
    (hreg₁ : (P true).IsNondegenerate) :
    HasGluedPathZeros P Φ₁ Φ₂ H τ₀ := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hb₁' : ∀ q w, (P false).coeff.b q w = scaledZero (vertexPunctures false)
      (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => H τ₀) q (0, w) := hb₁
  have hP := h.isJoinedPieces hR₀ rfl hrad hb₁' hp hp'
  set col : Lp (Fin d → ℂ) p (puncturedMeasure (vertexPunctures false)) :=
    parameterColumn (hC := isSpaced_zero) (triangleLead Φ₁ H) (triangleZero Φ₁ H) τ₀ (P false).sol
    with hcoldef
  obtain ⟨hsupp, Kg, hKg, δ₁, hδ₁, hδ₁r, hF⟩ :=
    exists_path_term hp hp' hab hτ₀ hr0 hr hrad hconst col hcoldef
  obtain ⟨B, hB⟩ := hcoef
  obtain ⟨θ, hθ, η₀, hη₀, hz⟩ := exists_glued_zero_column P col hp'
    (isClosed_stripBoundarySpace hp hp' (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
    hP hreg₀ hreg₁ B hKg
  obtain ⟨ρ₀, hρ₀, hF⟩ := hF θ hθ
  obtain ⟨ν, hν, hνr, hz⟩ := hz ρ₀ hρ₀ δ₁ hδ₁
  obtain ⟨Kr, hKr, hKb⟩ := exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  have hKb' : ∀ {C' : Finset ℝ} {h : IsSpaced C'}, C' = {0} →
      ∀ (ξ : PuncturedSections d h p) q, ‖rep ξ q‖ ≤ Kr * ‖ξ‖ := by
    rintro C' h rfl
    exact hKb
  refine ⟨ν, hν, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hev⟩ := hz (min ε (ν / (Kr + 1))) (lt_min hε (by positivity))
  filter_upwards [hev, hF, hB δ hδ, eventually_gt_atTop (Rc + |R|),
    eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (4 * Rc)] with T hT hFT hcT hTR hT₀ hT₄ hN
  have hg : gluePunctures vertexPunctures T = {0} := by simp [gluePunctures, vertexPunctures]
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d)
    (hC := hN.isSpaced isSpaced_vertexPunctures) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with q hq he
    exact ⟨hq.1.trans he.symm, hq.2⟩
  obtain ⟨c, hcg, hca, hcb⟩ := hcT hN
  obtain ⟨F, hF₀, hFs, hFv⟩ := hFT hN Jt hst
  have hrep : ∀ (ζ : PuncturedSections d (hN.isSpaced isSpaced_vertexPunctures) p) (m : ℝ),
      0 ≤ m → (∀ᵐ q ∂puncturedMeasure (gluePunctures vertexPunctures T), ‖Jt.val ζ q‖ ≤ m) →
      ∀ q, ‖rep ζ q‖ ≤ m := fun ζ m hm hζ => norm_rep_le_of_ae_norm_le ζ hm (by
    filter_upwards [hζ, hst ζ] with q h₁ h₂
    rwa [← h₂.1])
  have hbase : ∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2 :=
    hrep _ _ (half_pos hr0).le (ae_norm_val_gluedSection_le P hN hrad hst)
  have hcr : c.radius = r := (hcg.radius_eq false).trans (hrad false)
  have heq : ∀ (t : ℝ) (ζ : PuncturedSections d (hN.isSpaced isSpaced_vertexPunctures) p),
      |t| ≤ ν → (∀ q, ‖rep ζ q‖ ≤ ν) →
      gluedEquation Φ₁ Φ₂ (H (τ₀ + t)) T (gluedSection P hN + ζ) =
        c.op Jt (gluedSection P hN + ζ) + F (ζ, t) := fun t ζ ht hζ => by
    have hsum : ∀ q, ‖rep (gluedSection P hN + ζ) q‖ ≤ r := fun q => by
      rw [map_add, Pi.add_apply]
      linarith [norm_add_le (rep (gluedSection P hN) q) (rep ζ q), hbase q, hζ q]
    have hin : c.InBall Jt (gluedSection P hN + ζ) := by
      filter_upwards [hJt (gluedSection P hN + ζ)] with q hq
      rw [mem_closedBall_zero_iff, hcr, hq.1]
      exact hsum q
    refine h.gluedEquation_eq_add hconst hg (by linarith [le_abs_self R]) _
      (fun q => (hsum q).trans_lt hr) ?_
      (hFv (ζ, t) (ht.trans hνr) fun q => (hζ q).trans hνr).2
    refine (c.coeFn_op Jt hin).trans ?_
    filter_upwards [hst (gluedSection P hN + ζ)] with q hq
    simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, TR.jetExpr, hca, hcb, hq.1, hq.2.1,
      hq.2.2]
  obtain ⟨w, hw, ⟨hw₁, hw₂, hw₃, hw₄⟩, huniq⟩ := hT Rc hT₄ col hsupp
    (by simpa using hη₀.le) hN Jt hst c hcg F hF₀ hFs
    fun u hu hu' => (hFv u (hu.trans hνr) fun q => (hrep _ _ hν.le hu' q).trans hνr).1
  refine ⟨τ₀ + w.2, w.1, ?_, (norm_fst_le w).trans (hw.trans (min_le_left _ _)), ?_, hw₂,
    fun τ' ζ hτ' hζ hl hsmall => ?_⟩
  · rw [add_sub_cancel_left, ← Real.norm_eq_abs]
    exact (norm_snd_le w).trans (hw.trans (min_le_left _ _))
  · rw [heq w.2 w.1 hw₄ (hrep _ _ hν.le hw₃)]
    exact hw₁
  · have hζν : ∀ᵐ q ∂puncturedMeasure (gluePunctures vertexPunctures T), ‖Jt.val ζ q‖ ≤ ν := by
      filter_upwards [hJt ζ] with q hq
      rw [hq.1]
      exact hsmall q
    have heq' := heq (τ' - τ₀) ζ hτ' hsmall
    rw [add_sub_cancel] at heq'
    have := huniq (ζ, τ' - τ₀) (heq'.symm.trans hζ) hl hζν hτ'
    rw [← this]
    exact ⟨(add_sub_cancel τ₀ τ').symm, rfl⟩

end IsJoinedTop

end FloerAnalysis
