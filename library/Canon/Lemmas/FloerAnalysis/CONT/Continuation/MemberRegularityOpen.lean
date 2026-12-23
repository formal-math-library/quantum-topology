/-
Regularity of the discs of the members of a space of perturbations is open.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCoefficients
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCompact
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FloerAnalysis.TR.RegularityOpen

/-!
# Regularity is open over the parameters

Along convergent parameters the discs of a piece that converge to a regular disc have, eventually,
sections in its chart family, which converge in the Sobolev norm.  The coefficients of the members
converge uniformly with their fibre derivatives, so the linearised equations converge in operator
norm and, the limit being Fredholm and onto, are eventually onto.

## Main results

* `FloerAnalysis.Continuation.mem_discs_of_mem_familyPiece`: the discs of a piece.
* `FloerAnalysis.Continuation.IsPerturbation.isRegularityOpen_familyPiece`: regularity persists.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The discs of a piece solve the continuation equation of the family. -/
theorem mem_discs_of_mem_familyPiece {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ} (h : IsPathJoining K J₀ J₁ T) {T₁ T₀ : Set X}
    {e : X → W} {x y : X} {L : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ familyPiece T₁ T₀ e x y L K) :
    ∃ φ : WhitneyClass T₁ T₀ x y, u ∈ discs K T₁ T₀ x y φ :=
  ⟨Quot.mk _ ⟨u, hu.1⟩, (mem_discs_iff h).2 ⟨hu.1, rfl,
    hu.2.1.contMDiffOn.mono fun _ hz => ⟨mem_univ _, Ioo_subset_Icc_self hz.1, mem_univ _⟩,
    fun z hz => hu.2.1.equation z ⟨mem_univ _, hz, mem_univ _⟩⟩⟩

namespace IsPerturbation

variable {D : PointedDiagram} {A : AnalyticData D} {m : ℕ}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Regularity is open on a piece**, where the linearised equations of the members are
Fredholm. -/
theorem isRegularityOpen_familyPiece (H : IsPerturbation A.toNearlySymmetricData J T Y δ h O)
    (hp : 2 < p) (hp' : p ≠ ⊤) (x y : D.Generator)
    (hfred : ∀ (c : ℕ → Fin m → ℝ) (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1),
      ∀ u ∈ discs (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 φ,
      ∀ Φ Ψ V W ρ R, IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R →
      ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u →
        (fderiv ℝ (equation (p := p) Φ (member J Y h c)) ξ).IsFredholm)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : SymmetricProductSpace D.Surface D.d → W) (L : ℝ) :
    IsRegularityOpen
      (fun c => familyPiece (lowerTorus D) (upperTorus D) e x.1 y.1 L (member J Y h c))
      fun c u => IsRegularMember p (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 u := by
  classical
  intro c c₀ hc u u₀ hu hu₀ hlim hreg
  obtain ⟨Φ, Ψ, V, W', ρ, R, hΦ, ξ₀, hξ₀, hzero⟩ := hreg
  have hjoin := H.isPathJoining_member
  have hab := fun c => H.isStripCoeff_member hΦ c
  obtain ⟨φ₀, hd₀⟩ := mem_discs_of_mem_familyPiece (hjoin c₀) hu₀
  choose φ hd using fun n => mem_discs_of_mem_familyPiece (hjoin (c n)) (hu n)
  obtain ⟨r, hr, hle⟩ := hξ₀.1
  have hdiff : ∀ c' (ζ : StripSections D.d p), (∃ r < ρ, ∀ q, ‖CR.rep ζ q‖ ≤ r) →
      DifferentiableAt ℝ (stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) =>
          member J Y h c') (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c'))
        ((0 : EuclideanSpace ℝ (Fin 0)), ζ) := fun c' ζ hζ =>
    ((contDiffOn_stripMap hp hp' (hab c')).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
        (x := ((0 : EuclideanSpace ℝ (Fin 0)), ζ)) ⟨mem_univ _, hζ⟩)).differentiableAt (by simp)
  have hsurj := surjective_fderiv_equation (hdiff c₀ ξ₀ hξ₀.1) hzero
  have hF := hfred c₀ φ₀ u₀ hd₀ Φ Ψ V W' ρ R hΦ ξ₀ hξ₀
  -- the sections
  have hex : ∀ᶠ n in atTop, ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ (u n) := by
    filter_upwards [hlim.eventually (eventually_exists_section hΦ hp hp' hu₀.1 hξ₀)] with n hn
    obtain ⟨hsm, hends⟩ :=
      isSmoothUpToBoundary_and_hasExponentialEnds A (hjoin (c n)) (H.isPath_member (c n)) (hd n)
    exact (hn (hu n).1 hsm hends).imp fun ξ hξ => hξ.1
  set η : ℕ → StripSections D.d p := fun n =>
    if hn : ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ (u n) then hn.choose else ξ₀ with hη
  have hηs : ∀ᶠ n in atTop, IsSectionOf Φ ρ (η n) (u n) := hex.mono fun n hn => by
    simp only [hη, dif_pos hn]
    exact hn.choose_spec
  have hclose := fun r (hr : r < ρ) (ε : ℝ) (hε : 0 < ε) =>
    H.eventually_member_close hΦ hr hc hε
  have ht : Tendsto η atTop (𝓝 ξ₀) := by
    have : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ (fun η : StripSections D.d p =>
        stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c₀)
          (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h c₀)
          ((0 : EuclideanSpace ℝ (Fin 0)), η)) ξ₀ : StripSections D.d p →ₗ[ℝ]
            Lp (Fin D.d → ℂ) p (volume.restrict strip))) := hF.finite_ker
    have hr0 : 0 ≤ r := (norm_nonneg _).trans (hle 0)
    refine tendsto_section_of_stripMap_eq_zero (c := (0 : EuclideanSpace ℝ (Fin 0))) hp hp'
      (hab c₀) (fun n => hab (c n)) (mem_univ _) (r := (r + ρ) / 2) (by linarith)
      (r₀ := (ρ - r) / 2) (by linarith) (fun q _ => by linarith [hle q])
      (equation_eq_zero_of_isSectionOf (hjoin c₀) hΦ hd₀ hξ₀) hF.isClosed_range
      (fun ε hε => ?_) (fun ε hε => ?_) ?_
    · filter_upwards [hclose ((r + ρ) / 2) (by linarith) ε hε] with n hn z hz v hv
      exact ⟨(hn z hz v hv).1.1, (hn z hz 0 (mem_closedBall_self (by linarith))).2.1,
        (hn z hz v hv).2.2⟩
    · filter_upwards [hηs, hlim.eventually
        (eventually_norm_repBounded_sub_le hΦ hp hp' hu₀.1 hξ₀ hε)] with n h₁ h₂ q hq
      refine le_trans ?_ (h₂ _ h₁)
      simpa only [BoundedContinuousFunction.sub_apply, repBounded_apply] using
        (repBounded hp hp' (η n) - repBounded hp hp' ξ₀).norm_coe_le_norm ⟨q, hq⟩
    · filter_upwards [hηs] with n hn using
        equation_eq_zero_of_isSectionOf (hjoin (c n)) hΦ (hd n) hn
  have hT : Tendsto (fun n => fderiv ℝ (equation (p := p) Φ (member J Y h (c n))) (η n)) atTop
      (𝓝 (fderiv ℝ (equation (p := p) Φ (member J Y h c₀)) ξ₀)) :=
    tendsto_fderiv_stripMap_slice hp hp' (mem_univ _) (fun n => hab (c n)) (hab c₀)
      (fun r hr ε hε => (hclose r hr ε hε).mono fun n hn z hz v hv =>
        ⟨(hn z hz v hv).1.1, (hn z hz v hv).1.2, (hn z hz v hv).2.2⟩) hξ₀.1 ht
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  have := hF.finite_ker
  filter_upwards [hηs, hT.eventually (eventually_surjective_of_closedComplemented hsurj
    (Submodule.ClosedComplemented.of_finiteDimensional _))] with n hn hs
  refine ⟨Φ, Ψ, V, W', ρ, R, hΦ, η n, hn,
    equation_eq_zero_of_isSectionOf (hjoin (c n)) hΦ (hd n) hn, ?_⟩
  rwa [show fderiv ℝ (equation (p := p) Φ (member J Y h (c n))) (η n) = _ from
    ((hdiff (c n) (η n) hn.1).hasFDerivAt.comp (η n)
      (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) (η n))).fderiv] at hs

end IsPerturbation

end FloerAnalysis.Continuation
