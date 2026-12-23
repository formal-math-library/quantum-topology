/-
The coordinates that orient the members of index one of a joining.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateAgree
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# The orientation of the members of index one

Where the linearised equation along a member is onto with a kernel of dimension one, the value
of a form at a point of the section is a coordinate near the member.  Those for which the border
of the form has the sign one in the system of orientations order the members in one way, so they
orient the space of members.

## Main definitions

* `FarFloer.Signs.IsPositiveAt`: a function is near a member a coordinate of positive sign.
* `FarFloer.Signs.positiveCoordinates`: the coordinates.

## Main results

* `FarFloer.Signs.exists_positiveCoordinate`: one exists at each regular member.
* `FarFloer.Signs.isOrientingFamily_positiveCoordinates`: they orient the members.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (fieldOperator evalForm)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Near the member `w` the function `c` is the coordinate of a form that completes the linearised
equation along it to a bijection and whose border has the sign one. -/
def IsPositiveAt (o : CoherentOrientation 𝒥 Tα Tβ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ (a : X) a')
    (c : discs K Tα Tβ (a : X) a' φ → ℝ) (w : discs K Tα Tβ (a : X) a' φ) : Prop :=
  ∃ (τ : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ)
    (ξ : StripSections d p) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
    IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R ∧ IsSectionOf Φ ρ ξ (translate τ w.1) ∧
      p₀ ∈ HeegaardFloer.strip ∧
      (Function.Bijective fun v : StripSections d p =>
        (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ v, ℓ (CR.rep v p₀))) ∧
      Orientation.familySign o φ (memberRep Φ (fun t => K (t + τ)) (CR.rep ξ))
        (fun t => K (t + τ)) (evalBorder p₀ ℓ) = 1 ∧
      c =ᶠ[𝓝 w] fun w' => coordinate Ψ p₀ ℓ τ w'.1

/-- The coordinates of the members that have positive sign at every member of their domain. -/
def positiveCoordinates (o : CoherentOrientation 𝒥 Tα Tβ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ (a : X) a') :
    Set (Set (discs K Tα Tβ (a : X) a' φ) × (discs K Tα Tβ (a : X) a' φ → ℝ)) :=
  {c | IsOpen c.1 ∧ ContinuousOn c.2 c.1 ∧ InjOn c.2 c.1 ∧
    ∀ w ∈ c.1, IsPositiveAt o p K φ c.2 w}

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {o : CoherentOrientation 𝒥 Tα Tβ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Completed bijectivity persists near a section. -/
theorem eventually_bijective (hp : 2 < p) (hp' : p ≠ ⊤) (hK : IsStraightJoining Tα Tβ K T)
    {x y : X} (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ K) ξ v, ℓ (CR.rep v p₀))) :
    ∀ᶠ ζ in 𝓝 ξ, Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ K) ζ v, ℓ (CR.rep v p₀)) := by
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨hU, heq⟩ := isOpen_and_contDiffOn_equation (p := p) hp hp' (hK.isStripCoeff hc)
  set ev := evalForm hp hp' (⟨p₀, hp₀⟩ : HeegaardFloer.strip) ℓ
  have hcont : ContinuousAt
      (fun ζ : StripSections d p => (fderiv ℝ (equation (p := p) Φ K) ζ).prod ev) ξ :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
      (f := fun ζ => (fderiv ℝ (equation (p := p) Φ K) ζ, ev))
      (((heq.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
        (hU.mem_nhds hξ)).prodMk continuousAt_const)
  let e : StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) × ℝ :=
    ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.2 (show Function.Injective
        ((fderiv ℝ (equation (p := p) Φ K) ξ).prod ev) from hb.1))
      (LinearMap.range_eq_top.2 (show Function.Surjective
        ((fderiv ℝ (equation (p := p) Φ K) ξ).prod ev) from hb.2))
  filter_upwards [hcont.eventually_mem
    (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)]
    with ζ ⟨u, hu⟩
  show Function.Bijective ⇑((fderiv ℝ (equation (p := p) Φ K) ζ).prod ev)
  rw [← hu]
  exact u.bijective

/-- An operator onto with a line as kernel is completed to a bijection by a form that does not
vanish on the kernel. -/
theorem bijective_prod_of_ne_zero {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G]
    [Module ℝ G] (L : E →ₗ[ℝ] G) (q : E →ₗ[ℝ] ℝ) (hL : Function.Surjective L) {η : E}
    (hη : L η = 0) (hker : ∀ v, L v = 0 → ∃ c : ℝ, c • η = v) (hq : q η ≠ 0) :
    Function.Bijective fun v => (L v, q v) := by
  refine ⟨fun v v' h => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨c, hc⟩ := hker (v - v') (by rw [map_sub, h1, sub_self])
    have : c * q η = 0 := by
      rw [← smul_eq_mul, ← map_smul, hc, map_sub, h2, sub_self]
    rw [(mul_eq_zero.1 this).resolve_right hq, zero_smul] at hc
    exact sub_eq_zero.1 hc.symm
  · obtain ⟨v, hv⟩ := hL z.1
    refine ⟨v + ((z.2 - q v) / q η) • η, Prod.ext ?_ ?_⟩
    · simp [hv, hη]
    · simp [div_mul_cancel₀ _ hq]

variable (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
  (hK : IsStraightJoining Tα Tβ K T) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hsmooth : ∀ τ : ℝ, ∀ v ∈ discs (fun t => K (t + τ)) Tα Tβ (a : X) a' φ,
    IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v ∧
      HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v (a : X) a')
include hI hF hK hp hp' hsmooth

/-- **A positive coordinate near a member.**  Where a form completes the linearised equation to a
bijection and its border has the sign one, its value is a positive coordinate on an open set
around the member. -/
theorem exists_positiveCoordinate_of_sign (w : discs K Tα Tβ (a : X) a' φ) {τ : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w.1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ v, ℓ (CR.rep v p₀)))
    (hs : Orientation.familySign o φ (memberRep Φ (fun t => K (t + τ)) (CR.rep ξ))
      (fun t => K (t + τ)) (evalBorder p₀ ℓ) = 1) :
    ∃ c ∈ positiveCoordinates o p K φ, w ∈ c.1 := by
  have hKτ := hK.moved τ
  obtain ⟨hw, hφ, -⟩ := (moveMember hK τ w).2.2
  obtain ⟨hsm, hen⟩ := hsmooth τ _ (moveMember hK τ w).2
  have hf := isDecayingSection_rep hc hsm hen hξ
  obtain ⟨g, η, -, -, -, -, hsec⟩ :=
    exists_section_inverse hp hp' hF hK τ hc (hsmooth τ) w hξ hp₀ hb
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_bijective hp hp' hKτ hc hξ.1 hp₀ hb)
  set U := interior {u : discs K Tα Tβ (a : X) a' φ |
    g (coordinate Ψ p₀ ℓ τ u.1) ∈ ball ξ ε ∧
      IsSectionOf Φ ρ (g (coordinate Ψ p₀ ℓ τ u.1)) (translate τ u.1)}
  refine ⟨(U, fun u => coordinate Ψ p₀ ℓ τ u.1), ⟨isOpen_interior, fun u hu => ?_,
    fun u hu u' hu' he => ?_, fun u hu => ?_⟩,
    mem_interior_iff_mem_nhds.2 (hsec _ (ball_mem_nhds ξ hε))⟩
  · exact (continuousAt_coordinate hc (interior_subset hu).2 hp₀ ℓ).continuousWithinAt
  · have h1 := (interior_subset hu).2
    have h2 := (interior_subset hu').2
    rw [show coordinate Ψ p₀ ℓ τ u.1 = coordinate Ψ p₀ ℓ τ u'.1 from he] at h1
    exact eq_of_isSectionOf hK h1 h2
  obtain ⟨hζε, hζ⟩ := interior_subset hu
  set ζ := g (coordinate Ψ p₀ ℓ τ u.1)
  obtain ⟨hsm', hen'⟩ := hsmooth τ _ (moveMember hK τ u).2
  have hf' := isDecayingSection_rep hc hsm' hen' hζ
  refine ⟨τ, Φ, Ψ, V, W, ρ, R, ζ, p₀, ℓ, hc, hζ, hp₀, hball ζ hζε, ?_, .rfl⟩
  rw [← hs]
  refine familySign_segment hI hF hKτ hc hf hf' (fun f hf'' => ?_) fun s hs' => ?_
  · rw [← hφ]
    exact hKτ.isOver_of_ball hc a.2 a'.2 hf'' hf.isBallSection hw hξ.2
  have hrep : CR.rep ((1 - s) • ξ + s • ζ) = fun q => (1 - s) • CR.rep ξ q + s • CR.rep ζ q := by
    funext q
    simp
  have hmem : (1 - s) • ξ + s • ζ ∈ ball ξ ε :=
    convex_ball ξ ε (mem_ball_self hε) hζε (sub_nonneg.2 hs'.2) hs'.1 (sub_add_cancel 1 s)
  have hfs : IsDecayingSection ρ (CR.rep ((1 - s) • ξ + s • ζ)) :=
    hrep ▸ hf.segment hf' hs'
  obtain ⟨v, hv, hvu⟩ :=
    GLUB.exists_whitneyDisk_of_isBallSection hc a.2 a'.2 hfs.isBallSection
  have := hKτ.isFraming_memberRep_eval hp hp' hF hc hv hfs hvu hp₀ (hball _ hmem)
  rwa [hrep] at this

/-- **A positive coordinate at every regular member of index one.** -/
theorem exists_positiveCoordinate (w : discs K Tα Tβ (a : X) a' φ) {τ : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w.1))
    (hsurj : Function.Surjective (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ))
    (hker : Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ).ker = 1) :
    ∃ c ∈ positiveCoordinates o p K φ, w ∈ c.1 := by
  have hKτ := hK.moved τ
  have hw := isWhitneyDisk_moveMember (τ := τ) hK w
  obtain ⟨hsm, hen⟩ := hsmooth τ _ (moveMember hK τ w).2
  have hf := isDecayingSection_rep hc hsm hen hξ
  set L := fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ
  have : Module.Free ℝ L.ker := Module.Free.of_divisionRing ℝ _
  obtain ⟨⟨η, hη⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hne' : η ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨q, hq, ℓ, hℓ⟩ : ∃ q ∈ HeegaardFloer.strip, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ,
      ℓ (CR.rep η q) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne' (Orientation.eq_zero_of_rep
      (Orientation.eq_zero_of_forms (fun x hx => CR.rep_of_notMem η hx) fun x hx ℓ => h x hx ℓ))
  have hbij : ∀ k : (Fin d → ℂ) →L[ℝ] ℝ, k (CR.rep η q) ≠ 0 →
      Function.Bijective fun v : StripSections d p => (L v, k (CR.rep v q)) := fun k hk =>
    bijective_prod_of_ne_zero L.toLinearMap (evalForm hp hp' ⟨q, hq⟩ k).toLinearMap hsurj hη
      (fun v hv => (hspan ⟨v, hv⟩).imp fun _ h => congrArg Subtype.val h) hk
  have hfr := hKτ.isFraming_memberRep_eval hp hp' hF hc hw hf hξ.2 hq (hbij ℓ hℓ)
  obtain ⟨hw', hφ, -⟩ := (moveMember hK τ w).2.2
  have hr : (memberRep Φ (fun t => K (t + τ)) (CR.rep ξ)).IsOver φ :=
    hφ ▸ hKτ.isOver hc hf hw' hξ.2
  rcases Orientation.familySign_eq_one_or (o := o) hI hF hKτ.toIsTamedJoining hr hfr with h | h
  · exact exists_positiveCoordinate_of_sign hI hF hK hp hp' hsmooth w hc hξ hq (hbij ℓ hℓ) h
  have hℓ' : (-ℓ) (CR.rep η q) ≠ 0 := by simpa using hℓ
  obtain ⟨hηs, hDη⟩ := kernel_mem_stripSections hp hp' hF hKτ hc hw hf hξ.2 hη
  refine exists_positiveCoordinate_of_sign hI hF hK hp hp' hsmooth w hc hξ hq (hbij _ hℓ') ?_
  rw [familySign_evalBorder_neg hI hF hKτ.toIsTamedJoining hr hfr hηs hDη rfl
    (hKτ.isFraming_memberRep_eval hp hp' hF hc hw hf hξ.2 hq (hbij _ hℓ')) hℓ, h, neg_neg]

/-- **The positive coordinates orient the members**, where every member is regular with a kernel of
dimension one at some time in some chart. -/
theorem isOrientingFamily_positiveCoordinates
    (hreg : ∀ w : discs K Tα Tβ (a : X) a' φ, ∃ τ Φ Ψ V W ρ R,
      IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R ∧
      ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ (translate τ w.1) ∧
        Function.Surjective (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ) ∧
        Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ).ker = 1) :
    GLUB.IsOrientingFamily (positiveCoordinates o p K φ) := by
  refine ⟨fun c hc => hc.1, fun c hc => hc.2.1, fun c hc => hc.2.2.1, fun w => ?_,
    fun c hc c' hc' w hw => ?_⟩
  · obtain ⟨τ, Φ, Ψ, V, W, ρ, R, hch, ξ, hξ, hs, hk⟩ := hreg w
    exact exists_positiveCoordinate hI hF hK hp hp' hsmooth w hch hξ hs hk
  obtain ⟨τ, Φ, Ψ, V, W, ρ, R, ξ, p₀, ℓ, hch, hξ, hp₀, hb, hs, he⟩ := hc.2.2.2 w hw.1
  obtain ⟨τ', Φ', Ψ', V', W', ρ', R', ξ', p₀', ℓ', hch', hξ', hp₀', hb', hs', he'⟩ :=
    hc'.2.2.2 w hw.2
  obtain ⟨N, hN, hord⟩ := exists_nhds_order_iff hI hF hK hp hp' hsmooth w hch hch' hξ hξ' hp₀ hp₀'
    hb hb' (hs'.trans hs.symm)
  refine ⟨_, inter_mem hN (he.and he'), fun u hu v hv => ?_⟩
  rw [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
  exact hord u hu.1 v hv.1

end FarFloer.Signs
