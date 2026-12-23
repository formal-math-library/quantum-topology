/-
Signs of framings for near structures and sections over the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.MovingStructure
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying

/-!
# Near structures and sections have the same sign

Let the coefficients of a family of structures over the triangle, in a chart family, be smooth in
the parameters of the family.  Where a border completes the derivative of the equation of one
section to a bijection, it does so, and has the same sign, for all near parameters and good
sections, also where the vectors of the border vary continuously with these.

## Main results

* `FarFloer.Signs.sign_eq_of_varying_path`: constancy along a path.
* `FarFloer.Signs.isFraming_of_bijective_bordered`: borders that frame.
* `FarFloer.Signs.eventually_sign_eq`: constancy near a section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation (bordered)
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  IsOverTriangle IsContinuousTriangleFamily TriangleDeterminantOrientation)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
  (hp' : p ≠ ⊤) {m n : ℕ} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}

/-- The bordered extension depends continuously on the operator and the vectors. -/
theorem continuous_bordered_vectors {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : Fin n → W →L[ℝ] ℝ) :
    Continuous fun a : (W →L[ℝ] E) × (Fin m → E) => bordered a.1 a.2 ℓ M := by
  refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (Continuous.prodMk ?_ continuous_const)
  refine (continuous_fst.clm_comp continuous_const).add (continuous_finsetSum _ fun j _ => ?_)
  exact (ContinuousLinearMap.smulRightL ℝ (W × (Fin m → ℝ)) E
    ((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ W (Fin m → ℝ)))).continuous.comp
        ((continuous_apply j).comp continuous_snd)

/-- **A continuous path of framings keeps its sign**, also for moving structures. -/
theorem sign_eq_of_varying_path {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {r : ℝ → StripRep d X}
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒦 ∧ IsOverTriangle (r τ) (K τ) ψ)
    (hK : ContinuousOn K (Icc 0 1)) (hc : IsContinuousTriangleFamily r K (x : X) y v)
    {L : ℝ → Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1,
      (triangleRealisation hp hp').Realises (triangleOperator (r τ) (K τ)) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, (L τ).IsFredholm) (hLc : ContinuousOn L (Icc 0 1))
    {e : ℝ → Fin m → ℝ × ℝ → Fin d → ℂ}
    {ε : ℝ → Fin m → Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, ∃ h, ε τ j = triangleTargetEmb hp' ⟨e τ j, h⟩)
    (hε : ContinuousOn ε (Icc 0 1))
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, Border.IsFraming (⟨m, n, e τ, Q, M⟩ : StripBorder d)
      (triangleOperator (r τ) (K τ)) (triangleSections d) (triangleTargets d) (triangleForms d)) :
    o.sign ψ (K 1) (r 1) ⟨m, n, e 1, Q, M⟩ = o.sign ψ (K 0) (r 0) ⟨m, n, e 0, Q, M⟩ := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  choose ℓ hℓ using fun i => (triangleRealisation (d := d) (p := p) hp hp').exists_form _
    ((hb 0 h0).2.1 i)
  have hσ := (triangleRealisation hp hp').transportSign_of_varying (Q := fun _ => Q)
    (M := fun _ => M) (ℓ := fun _ => ℓ) hR hL hLc hb
    (fun τ hτ j h => (he τ hτ j).choose_spec) hε (fun _ _ i u => hℓ i u) continuousOn_const
    continuousOn_const
  have h := o.sign_transport ψ K r _ _ 1 hr hK hc (hb 0 h0) (hb 1 (right_mem_Icc.2 zero_le_one)) hσ
  rwa [one_mul] at h

variable {x y v : X} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {ℓ : Fin n → Punctured.PuncturedSections d isSpaced_zero p →L[ℝ] ℝ}

/-- **Borders that frame.**  A border of good vectors that completes the derivative of the equation
at a good section to a bijection frames the operator of the representative. -/
theorem isFraming_of_bijective_bordered (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K)
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {ξ : Punctured.PuncturedSections d isSpaced_zero p} (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {e : Fin m → ℝ × ℝ → Fin d → ℂ}
    {ε : Fin m → Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (he : ∀ j, ∃ h, ε j = triangleTargetEmb hp' ⟨e j, h⟩)
    (hQ : ∀ i, (fun u => Q u i) ∈ triangleForms d)
    (hℓ : ∀ i, ∀ u : triangleSectionSubmodule d, Q u i = ℓ i (triangleSectionEmb hp hp' u))
    (hb : Function.Bijective (bordered (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) ε ℓ M)) :
    (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).IsFredholm ∧
      (triangleRealisation hp hp').Realises
        (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K)
        (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) ∧
      Border.IsFraming (⟨m, n, e, Q, M⟩ : StripBorder d)
        (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K) (triangleSections d)
        (triangleTargets d) (triangleForms d) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hF := Orientation.isFredholm_of_bordered hb
  have hR := realises_triangleEquation hS hp hp' hc hf hξ hF
  refine ⟨hF, hR, ((triangleRealisation hp hp').isFraming_iff hR hF
    (⟨m, n, e, Q, M⟩ : StripBorder d) (fun j => (he j).choose) hQ ℓ hℓ).2 ?_⟩
  exact (congrArg (fun ε => Function.Bijective
    (bordered (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) ε ℓ M))
      (funext fun j => (he j).choose_spec)).mp hb

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {H : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivative of the equation of a member of a family with parameters. -/
theorem fderiv_triangleEquation_member {c : P} {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hd : DifferentiableAt ℝ (Punctured.puncturedMap (p := p) (hC := isSpaced_zero)
      (triangleLead Φ H) (triangleZero Φ H)) (c, ξ)) :
    fderiv ℝ (triangleEquation (p := p) Φ (H c)) ξ =
      (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (c, ξ)).comp
        (ContinuousLinearMap.inr ℝ P (Punctured.PuncturedSections d isSpaced_zero p)) :=
  (hd.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c ξ)).fderiv

/-- **Near structures and sections have the same sign.** -/
theorem eventually_sign_eq [FiniteDimensional ℝ P] (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ)
    (hv : v ∈ Tα ∩ Tγ) (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {R' : ℝ}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} U ρ R' (triangleLead Φ H) (triangleZero Φ H))
    (hH : ContinuousOn H U) (hK : ∀ c ∈ U, H c ∈ 𝒦 ∧ ∃ Jab Jbc Jac,
      IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac (H c))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    {f₀ : ℝ × ℝ → Fin d → ℂ} (hu₀ : IsTriangleSection Φ ρ f₀ u)
    {z₀ : P × Punctured.PuncturedSections d isSpaced_zero p} (hc₀ : z₀.1 ∈ U)
    (hf₀ : Punctured.rep z₀.2 ∈ triangleSections d) (hξ₀ : ∃ r < ρ, ∀ q, ‖Punctured.rep z₀.2 q‖ ≤ r)
    {e : P × Punctured.PuncturedSections d isSpaced_zero p → Fin m → ℝ × ℝ → Fin d → ℂ}
    {ε : P × Punctured.PuncturedSections d isSpaced_zero p →
      Fin m → Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (he : ∀ᶠ z in 𝓝 z₀, Punctured.rep z.2 ∈ triangleSections d →
      ∀ j, ∃ h, ε z j = triangleTargetEmb hp' ⟨e z j, h⟩)
    (hε : ∀ᶠ z in 𝓝 z₀, ContinuousAt ε z) (hQ : ∀ i, (fun u => Q u i) ∈ triangleForms d)
    (hℓ : ∀ i, ∀ u : triangleSectionSubmodule d, Q u i = ℓ i (triangleSectionEmb hp hp' u))
    (hb : Function.Bijective
      (bordered (fderiv ℝ (triangleEquation (p := p) Φ (H z₀.1)) z₀.2) (ε z₀) ℓ M)) :
    ∀ᶠ z in 𝓝 z₀, Function.Bijective
        (bordered (fderiv ℝ (triangleEquation (p := p) Φ (H z.1)) z.2) (ε z) ℓ M) ∧
      (Punctured.rep z.2 ∈ triangleSections d →
        o.sign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) (Quot.mk _ ⟨u, hu⟩) (H z.1)
            (triangleRep Φ (H z.1) (Punctured.rep z.2)) ⟨m, n, e z, Q, M⟩ =
          o.sign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) (Quot.mk _ ⟨u, hu⟩) (H z₀.1)
            (triangleRep Φ (H z₀.1) (Punctured.rep z₀.2)) ⟨m, n, e z₀, Q, M⟩) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  let D : P × Punctured.PuncturedSections d isSpaced_zero p →
      Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) :=
    fun z => fderiv ℝ (triangleEquation (p := p) Φ (H z.1)) z.2
  have hSo := Punctured.isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) hp hp' hab.isOpen ρ
  have hDc : ∀ z ∈ Punctured.puncturedDomain U ρ, ContinuousAt D z := fun z hz => by
    have hd : ∀ w ∈ Punctured.puncturedDomain U ρ, ContDiffAt ℝ ∞
        (Punctured.puncturedMap (p := p) (hC := isSpaced_zero) (triangleLead Φ H)
          (triangleZero Φ H)) w := fun w hw =>
      (Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt (hSo.mem_nhds hw)
    refine ContinuousAt.congr (((hd z hz).continuousAt_fderiv (by simp)).clm_comp
      (continuousAt_const (y := ContinuousLinearMap.inr ℝ P
        (Punctured.PuncturedSections d isSpaced_zero p)))) ?_
    filter_upwards [hSo.mem_nhds hz] with w hw
    exact (fderiv_triangleEquation_member ((hd w hw).differentiableAt (by simp))).symm
  have hz₀ : z₀ ∈ Punctured.puncturedDomain U ρ := ⟨hc₀, hξ₀⟩
  -- the bordered operators stay bijective
  have hbij : ∀ᶠ z in 𝓝 z₀, Function.Bijective (bordered (D z) (ε z) ℓ M) := by
    have hB : ContinuousAt (fun z => bordered (D z) (ε z) ℓ M) z₀ :=
      (continuous_bordered_vectors (M := M) ℓ).continuousAt.comp
        (f := fun z => (D z, ε z)) ((hDc z₀ hz₀).prodMk hε.self_of_nhds)
    let E := ContinuousLinearEquiv.ofBijective (bordered (D z₀) (ε z₀) ℓ M)
      (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
    filter_upwards [hB.eventually_mem
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨E, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)]
      with z ⟨E', hE'⟩
    rw [← hE']
    exact E'.bijective
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hSo.eventually_mem hz₀).and (hbij.and (he.and hε)))
  refine hbij.and ?_
  filter_upwards [ball_mem_nhds z₀ hδ] with z hz hf
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (AffineMap.lineMap z₀.1 z.1 τ, z₀.2) ∈ ball z₀ δ ∧
      (z.1, (1 - τ) • z₀.2 + τ • z.2) ∈ ball z₀ δ := fun τ hτ => by
    rw [← ball_prod_same] at hz ⊢
    exact ⟨⟨(convex_ball _ _).lineMap_mem (mem_ball_self hδ) hz.1 hτ, mem_ball_self hδ⟩,
      hz.1, convex_ball _ _ (mem_ball_self hδ) hz.2 (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _)⟩
  have hfr : ∀ w ∈ ball z₀ δ, Punctured.rep w.2 ∈ triangleSections d → (D w).IsFredholm ∧
      (triangleRealisation hp hp').Realises
        (triangleOperator (triangleRep Φ (H w.1) (Punctured.rep w.2)) (H w.1)) (D w) ∧
      Border.IsFraming (⟨m, n, e w, Q, M⟩ : StripBorder d)
        (triangleOperator (triangleRep Φ (H w.1) (Punctured.rep w.2)) (H w.1))
        (triangleSections d) (triangleTargets d) (triangleForms d) := fun w hw hfw => by
    obtain ⟨⟨hwU, hwr⟩, hwb, hwe, -⟩ := hball w hw
    obtain ⟨-, _, _, _, hS⟩ := hK _ hwU
    exact isFraming_of_bijective_bordered hp hp' hS hc hfw hwr (hwe hfw) hQ hℓ hwb
  -- along a path of good sections in the ball the sign is constant
  have key : ∀ w : ℝ → P × Punctured.PuncturedSections d isSpaced_zero p, Continuous w →
      (∀ τ ∈ Icc (0 : ℝ) 1, w τ ∈ ball z₀ δ ∧ Punctured.rep (w τ).2 ∈ triangleSections d) →
      IsContinuousTriangleFamily (fun τ => triangleRep Φ (H (w τ).1) (Punctured.rep (w τ).2))
        (fun τ => H (w τ).1) x y v →
      o.sign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) (Quot.mk _ ⟨u, hu⟩) (H (w 1).1)
          (triangleRep Φ (H (w 1).1) (Punctured.rep (w 1).2)) ⟨m, n, e (w 1), Q, M⟩ =
        o.sign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) (Quot.mk _ ⟨u, hu⟩) (H (w 0).1)
          (triangleRep Φ (H (w 0).1) (Punctured.rep (w 0).2)) ⟨m, n, e (w 0), Q, M⟩ := by
    intro w hw hwb hwc
    refine sign_eq_of_varying_path o hp hp' (L := fun τ => D (w τ)) (e := fun τ => e (w τ))
      (ε := fun τ => ε (w τ)) (fun τ hτ => ?_)
      (hH.comp (continuous_fst.comp hw).continuousOn fun τ hτ => (hball _ (hwb τ hτ).1).1.1) hwc
      (fun τ hτ => (hfr _ (hwb τ hτ).1 (hwb τ hτ).2).2.1)
      (fun τ hτ => (hfr _ (hwb τ hτ).1 (hwb τ hτ).2).1)
      (fun τ hτ => ((hDc _ (hball _ (hwb τ hτ).1).1).comp hw.continuousAt).continuousWithinAt)
      (fun τ hτ => (hball _ (hwb τ hτ).1).2.2.1 (hwb τ hτ).2)
      (fun τ hτ => ((hball _ (hwb τ hτ).1).2.2.2.comp hw.continuousAt).continuousWithinAt)
      fun τ hτ => (hfr _ (hwb τ hτ).1 (hwb τ hτ).2).2.2
    obtain ⟨hU, r, hr, hle⟩ := (hball _ (hwb τ hτ).1).1
    obtain ⟨h𝒦, _, _, _, hS⟩ := hK _ hU
    exact ⟨h𝒦, isOverTriangle_of_section hS hp hp' hc hu hu₀ (hwb τ hτ).2 hr fun q _ => hle q⟩
  obtain ⟨r₀, hr₀, hle₀⟩ := id hξ₀
  obtain ⟨⟨hzU, r₁, hr₁, hle₁⟩, -⟩ := hball z hz
  have hr0 : 0 ≤ r₀ := (norm_nonneg _).trans (hle₀ 0)
  -- the sections of a segment for one structure
  have hcont : ∀ c ∈ U, ∀ f₁ ∈ triangleSections d, (∀ q, ‖f₁ q‖ ≤ max r₀ r₁) →
      IsContinuousTriangleFamily
        (fun τ => triangleRep Φ (H c) fun q => (1 - τ) • Punctured.rep z₀.2 q + τ • f₁ q)
        (fun _ => H c) x y v := fun c hcU f₁ hf₁ hle => by
    obtain ⟨-, _, _, _, hS⟩ := hK c hcU
    obtain ⟨_, hab₁⟩ := hS.coeff _ _ _ _ _ _ hc
    exact isContinuousTriangleFamily_segment hc hab₁
      (isContinuousTriangleFamily_zero_section hS hc hu hu₀) hf₀ hf₁ (hr0.trans (le_max_left _ _))
      (max_lt hr₀ hr₁) (fun q _ => (hle₀ q).trans (le_max_left _ _)) fun q _ => hle q
  have hbase : ∀ τ ∈ Icc (0 : ℝ) 1, IsContinuousTriangleFamily
      (fun _ => triangleRep Φ (H (AffineMap.lineMap z₀.1 z.1 τ)) (Punctured.rep z₀.2))
      (fun _ => H (AffineMap.lineMap z₀.1 z.1 τ)) x y v := fun τ hτ => by
    have h := hcont _ (hball _ (hseg τ hτ).1).1.1 _ hf₀ fun q => (hle₀ q).trans (le_max_left _ _)
    simpa only [← add_smul, sub_add_cancel, one_smul] using h
  have hmove : IsContinuousTriangleFamily
      (fun τ => triangleRep Φ (H (AffineMap.lineMap z₀.1 z.1 τ)) (Punctured.rep z₀.2))
      (fun τ => H (AffineMap.lineMap z₀.1 z.1 τ)) x y v :=
    isContinuousTriangleFamily_moving (c := fun τ : ℝ => AffineMap.lineMap z₀.1 z.1 τ) hab hf₀ hr₀
      (fun q _ => hle₀ q) AffineMap.lineMap_continuous.continuousOn
      (fun τ hτ => (hball _ (hseg τ hτ).1).1.1) hbase
  have h₁ := key (fun τ => (AffineMap.lineMap z₀.1 z.1 τ, z₀.2))
    (AffineMap.lineMap_continuous.prodMk continuous_const)
    (fun τ hτ => ⟨(hseg τ hτ).1, hf₀⟩) hmove
  have hrep : ∀ τ : ℝ, Punctured.rep ((1 - τ) • z₀.2 + τ • z.2) =
      fun q => (1 - τ) • Punctured.rep z₀.2 q + τ • Punctured.rep z.2 q := fun τ => by
    funext q; simp
  have hgood : ∀ τ ∈ Icc (0 : ℝ) 1,
      Punctured.rep ((1 - τ) • z₀.2 + τ • z.2) ∈ triangleSections d := fun τ hτ => by
    rw [hrep]
    exact (segment_mem_triangleSections hf₀ hf (fun q _ => (hle₀ q).trans (le_max_left r₀ r₁))
      (fun q _ => (hle₁ q).trans (le_max_right _ _)) hτ).1
  have hcont₂ := hcont _ hzU _ hf fun q => (hle₁ q).trans (le_max_right _ _)
  simp only [← hrep] at hcont₂
  have h₂ := key (fun τ => (z.1, (1 - τ) • z₀.2 + τ • z.2))
    (continuous_const.prodMk (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))) (fun τ hτ => ⟨(hseg τ hτ).2, hgood τ hτ⟩) hcont₂
  simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at h₁
  simp only [sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at h₂
  exact h₂.trans h₁

end FarFloer.Signs
