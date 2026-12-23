/-
A priori bounds for the discs of the continuation equation of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationDomain
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Compactness
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Translates
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# Bounds for continuation discs

Let `K` join two paths, every `K t` being a path of the data of a diagram.  One constant tames all
`K t s`, so the energy of a disc of the continuation equation, and with it the Dirichlet integral
of its strip form, is bounded by the multiplicities of its class at the marked points (Ozsváth
and Szabó, Lemma 3.5).  The discs of classes free of the basepoints miss a neighbourhood of them,
carry little energy on small squares and hence, at bounded Dirichlet integral, have bounded
derivatives.

## Main results

* `FloerAnalysis.Continuation.exists_taming`: one constant of taming.
* `FloerAnalysis.Continuation.exists_nonneg_isDomain`: the domains are non-negative.
* `FloerAnalysis.Continuation.exists_dirichletIntegral_le_mul`: the bound by multiplicities.
* `FloerAnalysis.Continuation.isStripSolution_stripForm`,
  `FloerAnalysis.Continuation.exists_isBoundedSolution`: the discs as bounded solutions.
* `FloerAnalysis.Continuation.isTamedCorner_translates`,
  `FloerAnalysis.Continuation.isStructureFamily_translates`: the translates in a diagram.
-/

open Set Function Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Continuation

variable {D : PointedDiagram} (A : AnalyticData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- **One constant tames the family at all times.** -/
theorem exists_taming (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin D.d → D.Surface, Injective p →
      ∀ v w : Fin D.d → ℂ,
        mkDeriv p w = K t s (SymmetricProductSpace.mk p) (mkDeriv p v) →
          0 ≤ ∑ k, A.metric.inner (p k) (Complex.I * v k) (w k) ∧
          ∑ k, (A.metric.inner (p k) (v k) (v k) + A.metric.inner (p k) (w k) (w k)) ≤
            C₁ * ∑ k, A.metric.inner (p k) (Complex.I * v k) (w k) := by
  obtain ⟨F, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, hC⟩ := exists_forall_sum_sq_le_taming_of_isCompact A.metric hV hdiag hg
    (K := Icc (0 : ℝ) 1 ×ˢ Icc (-max T 0) (max T 0))
    (isCompact_Icc.prod isCompact_Icc) (J := fun l : ℝ × ℝ => K l.2 l.1)
    (h.isAlmostComplexFamily.2.continuousOn.mono
      (prod_mono (prod_mono subset_rfl (subset_univ _)) subset_rfl))
    (fun l hl x hx v => (hK l.2).2.1 l.1 hl.1 x hx v)
    fun l hl p hp => (hK l.2).2.2 l.1 hl.1 p hp
  refine ⟨C₁, hC₁, fun t s hs p hp v w hvw => ?_⟩
  have hT : T ≤ max T 0 := le_max_left _ _
  have hT0 : (0 : ℝ) ≤ max T 0 := le_max_right _ _
  rw [← h.apply_clamp hT hT0 t] at hvw
  exact hC (s, max (-max T 0) (min (max T 0) t))
    ⟨hs, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩ p hp v w hvw

/-- Every generator is a tamed corner for all translates of the family. -/
theorem isTamedCorner_translates (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.upper) ∩ torus (range ∘ D.lower)) :
    IsTamedCorner (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (translates K J₀ J₁) x :=
  h.isTamedCorner_translates
    (A.toNearlySymmetricData.isTamedCorner (h.continuous_restrict _) (fun t => hK t)
      ⟨x, hx.2, hx.1⟩)

/-- The translates of the family are a family for compactness. -/
theorem isStructureFamily_translates (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) :
    IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (translates K J₀ J₁) :=
  h.isStructureFamily_translates
    (fun _ _ hφ t _ hy hyL _ hv hmem =>
      A.toNearlySymmetricData.totallyReal_upper (hK t) hφ hy hyL hv hmem)
    fun _ _ hφ t _ hy hyL _ hv hmem =>
      A.toNearlySymmetricData.totallyReal_lower (hK t) hφ hy hyL hv hmem

variable {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The class of a continuation disc has a non-negative domain. -/
theorem exists_nonneg_isDomain (hK : ∀ t, A.IsPath (K t))
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := by
  obtain ⟨-, hW, hφ, hsm, heq⟩ := hu
  obtain ⟨F, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  exact exists_nonneg_isDomain_of_field (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV
    (F := fun z => K (stripTime z) (stripCoordinate z))
    (fun z hz x hx v => (hK _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) x hx v)
    hW hφ hsm fun z hz _ => heq z hz

/-- The strip form of a continuation disc solves the equation of the family up to the edges. -/
theorem isStripSolution_stripForm (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (pointFamily K) univ
      (stripForm u) := by
  have hsm := (isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu).1
  obtain ⟨hw, -, -, -⟩ := (mem_discs_iff h).1 hu
  refine ⟨isOpen_univ, ?_, fun p hp => mfderiv_equation h hu hp.2.1,
    fun t _ => StripDisc.stripForm_mem_of_zero hw t, fun t _ => StripDisc.stripForm_mem_of_one hw t⟩
  rw [univ_inter]
  exact TR.contMDiffOn_stripForm_of_smooth hsm

variable (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)

/-- **The energy of continuation discs** is bounded by the multiplicities of their classes at the
marked points, with one constant for all classes. -/
theorem exists_energy_le_mul (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) :
    ∃ C : ℝ≥0, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ M : ℕ,
        (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
        energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨F, ⟨-, -, hV, hdiag, -, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, hC⟩ := exists_taming A h hK
  obtain ⟨C, hC0, htame⟩ := exists_isTamedField_of_taming A.metric G hV hdiag hC₁
  obtain ⟨L, hL⟩ := exists_energy_le_of_counts (g := A.metric) G hg
  lift C to ℝ≥0 using hC0.le
  refine ⟨C * L, fun x y φ u hu M hM => ?_⟩
  have hfin : energy G (ball 0 1) (diskExtension u) ≠ ⊤ :=
    EN.energy_ball_ne_top (G := G) (isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu).1
      (isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu).2
  obtain ⟨-, hW, hφ, hsm, heq⟩ := hu
  have hcount : {z ∈ ball (0 : ℂ) 1 |
      ¬ (SymmetricProductSpace.points (diskExtension u z)).Nodup}.Countable :=
    countable_diagonalPreimage hV hdiag isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hsm
      (fun z hz hzV => (heq z hz).trans
        ((hK _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hzV _))
      (exists_nodup_of_disjoint hdiag hT hW)
  rw [ENNReal.coe_mul]
  refine hL A.nearDiagonal C (fun z => K (stripTime z) (stripCoordinate z)) (ball 0 1)
    (diskExtension u) isOpen_ball hsm (fun z hz => ?_) heq hcount hfin
    (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)
    (isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
    (fun w hw => isCompact_setOf_mem_points hW hw) M fun w hw S ε hS hε => ?_
  · have hs := MultiplicityPositive.stripCoordinate_mem_Icc hz
    exact ⟨htame _ fun p hp v w hvw => hC _ _ hs p hp v w hvw, (hK _).2.1 _ hs⟩
  · exact hasClassMultiplicity_le (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) A.meetsEveryRegion hM hw
      ⟨u, hW, hφ, hasMultiplicity_sum_sign hW hw hS hε⟩

/-- **The Dirichlet integral of continuation discs** is bounded by the multiplicities of their
classes at the marked points, with one constant for all classes. -/
theorem exists_dirichletIntegral_le_mul (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ≥0, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ M : ℕ,
        (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
        dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal ((C * M : ℝ≥0) : ℝ) := by
  have hcpt : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)) := by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.mk.continuous
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) := isCompact_univ_iff.1 hcpt
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨C, hC⟩ := exists_energy_le_mul A G h hK
  obtain ⟨C', hC'⟩ := exists_forall_dirichletIntegral_stripForm_le G he hcpt
  refine ⟨C' * C, fun x y φ u hu M hM => ?_⟩
  obtain ⟨-, -, -, hsm, -⟩ := id hu
  refine (hC' u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
    fun z hz => ((hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  rw [ENNReal.ofReal_coe_nnreal, mul_assoc]
  push_cast
  gcongr
  exact hC x y φ u hu M hM

omit G in
/-- **Discs as bounded solutions**: continuation discs of classes free of the basepoints with
Dirichlet integrals at most `B` have common bounds on all derivatives. -/
theorem exists_isBoundedSolution (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {ι : Type*} {x y : ι → D.Generator}
    {φ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x i).1 (y i).1}
    (hfree : ∀ i, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ i))
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ i, u i ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x i).1 (y i).1 (φ i))
    {B : ℝ} (hB : ∀ i, dirichletIntegral (e ∘ stripForm (u i)) univ ≤ ENNReal.ofReal B) :
    ∃ C : ℕ → ℝ, ∀ i, IsBoundedSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e
      (pointFamily K) B C (stripForm (u i)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨F, ⟨-, -, hVo, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, htame⟩ := exists_taming A h hK
  obtain ⟨W₀, hWo, hwW, -, havoid⟩ := exists_avoid_basepoints_of_field
    (a := range ∘ D.lower) (b := range ∘ D.upper) (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) (w := D.w)
    (fun i hi => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hi
      exact hj.elim (D.w_notMem_circle i j).1 (D.w_notMem_circle i j).2)
    hVo fun i q ⟨j, hj⟩ => hBV ⟨q, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩
  have hsol := fun i => isStripSolution_stripForm A h hK (hu i)
  have hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun _ : ι => pointFamily K) := by
    have hF := isStructureFamily_translates A h hK
    rw [← translates_zero (K := K) (J₀ := J₀) (J₁ := J₁)]
    exact ⟨fun _ => hF.sq_apply _, fun φ hφ y r hr hsub => (hF.bounded φ hφ y r hr hsub).comp_index
      fun _ => _, fun φ L hφ C hC hCc => (hF.totallyReal_zero φ L hφ C hC hCc).imp
      fun c hc _ => hc _, fun φ L hφ C hC hCc => (hF.totallyReal_one φ L hφ C hC hCc).imp
      fun c hc _ => hc _⟩
  obtain ⟨C, hC⟩ := exists_deriv_bounds_on_strip Tg hfam hsol fun η hη => by
    obtain ⟨r, hr, hmain⟩ := A.exists_small_energy hWo hwW Tg.contMDiff hC₁ one_pos hη
    refine ⟨r, hr, fun i z hz s hs _ => ?_⟩
    obtain ⟨-, hW, hφ, hsm, heq⟩ := id (hu i)
    have heq' : ∀ w ∈ (univ : Set (ℝ × ℝ)) ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        planeVel (stripForm (u i)) w (0, 1) =
          K w.2 w.1 (stripForm (u i) w) (planeVel (stripForm (u i)) w (1, 0)) := fun w hw =>
      eq_apply_of_add_apply_eq_zero (K w.2 w.1 (stripForm (u i) w))
        ((h.isPath w.2).1 w.1 (Ioo_subset_Icc_self hw.2.1) _) ((hsol i).equation w hw)
    refine hmain isOpen_univ ?_ ⟨(0, 0), mem_univ _, Or.inl rfl⟩ (hsol i).contMDiffOn ?_
      (hsol i).edge_zero (hsol i).edge_one (fun w hw hwV => ?_) (fun w hw => ?_) z hz
      (subset_univ _) s hs
    · rw [univ_inter]
      exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected
    · rintro w ⟨-, hw⟩ p hp
      obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (stripForm (u i) w)
      obtain ⟨j, rfl⟩ : ∃ j, q j = p := SymmetricProductSpace.mem_points_mk.1 (hq ▸ hp)
      have hre : ((w.1 : ℂ) + w.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hw.1
      have hball := StripDisc.stripMap_mem_closedBall hre
      rw [stripForm, StripDisc.diskExtension_apply hball] at hq
      exact havoid (fun ζ => K (stripTime ζ) (stripCoordinate ζ))
        (fun ζ hζ => (hK _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hζ))
        _ _ (φ i) (hfree i) (u i) hW hφ hsm (fun ζ hζ _ => heq ζ hζ) ⟨_, hball⟩ q hq j
    · rw [heq' w hw]
      exact (hK w.2).2.1 w.1 (Ioo_subset_Icc_self hw.2.1) _ hwV _
    · exact isTamedAt_of_equation
        (fun p hp a b hab => (htame w.2 w.1 (Ioo_subset_Icc_self hw.2.1) p hp a b hab).2)
        (heq' w hw)
  exact ⟨C, fun i => ⟨hsol i, hB i, fun k => hC i k⟩⟩

end FloerAnalysis.Continuation
