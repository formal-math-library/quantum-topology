/-
The inner point of a split tuple is a single component, and so is a point in an inner band of a
small free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.LINK.InnerSquares
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LiftHolomorphic
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LogBump

/-!
# Inner points of a small free pair

On the product piece a split path is `i` on the added point, so that point moves holomorphically
and is a single component in every subset of the piece.  For the path of a small free pair it
follows that in an open set inside `‖ζ‖ < t ^ 6` that avoids the two rings of the zone a disc
either has the complex structure near its value or a single component.

## Main results

* `FloerAnalysis.Link.exists_coord_bump`: a bump about a circle of a coordinate.
* `FloerAnalysis.Stab.isSingleComponent_of_splitPath`: the component.
* `FloerAnalysis.Link.IsFreeNeckModel.eq_I_inner`, `mem_or_isSingleComponent`: the alternative.
* `FloerAnalysis.Link.IsFreeNeckModel.exists_inner_times`: the times of an inner band or a mark.
-/

open Set Filter Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open MeasureTheory in
/-- **A bump about a circle of a coordinate.**  With one constant for all coordinates of image the
disc of radius four, there is a bump with support in the annulus `a < ‖ζ - m‖ < b`, at least one
on the connected circle `‖ζ - m‖ = r`, whose Dirichlet integral in the coordinate is at most
`C / log (r / a) + C / log (b / r)`. -/
theorem exists_coord_bump {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : BoundaryCoordinates X 1), (c.coord 0).target = ball 0 4 →
    ∀ (m : ℂ) (a r b : ℝ), 0 < a → a < r → r < b → ‖m‖ + b ≤ 4 →
    let U := (c.coord 0).source ∩ c.coord 0 ⁻¹' {ζ | a < ‖ζ - m‖ ∧ ‖ζ - m‖ < b}
    let Q := (c.coord 0).source ∩ c.coord 0 ⁻¹' sphere m r
    IsPreconnected Q ∧ ∃ ψ : X → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ U ∧ (∀ p ∈ Q, 1 ≤ ψ p) ∧
      ∫⁻ y in c.coord 0 '' U, ENNReal.ofReal (sqGrad (ψ ∘ (c.coord 0).symm) y) ≤
        ENNReal.ofReal (C / Real.log (r / a) + C / Real.log (b / r)) := by
  obtain ⟨C, hC, hann⟩ := exists_annulus_logBump
  refine ⟨C, hC, fun c hc m a r b ha har hrb hmb => ?_⟩
  intro U Q
  set φ := c.coord 0 with hφ
  have hball : ∀ {w : ℂ}, ‖w - m‖ < b → w ∈ φ.target := fun {w} hw => by
    rw [hc, mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w m
    linarith
  have hQeq : Q = φ.symm '' sphere m r := by
    rw [φ.symm_image_eq_source_inter_preimage]
    exact fun w hw => hball ((mem_sphere_iff_norm.1 hw).le.trans_lt hrb)
  refine ⟨hQeq ▸ (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _).image _
    (φ.continuousOn_symm.mono fun w hw =>
      hball ((mem_sphere_iff_norm.1 hw).le.trans_lt hrb)), ?_⟩
  obtain ⟨g, hgs, hg01, hg1, hgK, hgc, hgI⟩ := hann m a r r b ha har le_rfl hrb
  have hn : Continuous fun ζ : ℂ => ‖ζ - m‖ := by fun_prop
  have hU : IsOpen U := φ.isOpen_inter_preimage
    ((isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const))
  have hsub : tsupport g ⊆ φ '' U := fun w hw => by
    obtain ⟨h1, h2⟩ := hgK hw
    have h1' : a < ‖w - m‖ := lt_of_lt_of_le
      (by rw [Real.lt_sqrt ha.le, sq]; exact mul_lt_mul_of_pos_left har ha) h1
    have h2' : ‖w - m‖ < b := h2.trans_lt
      (by rw [Real.sqrt_lt' (ha.trans (har.trans hrb)), sq]
          exact mul_lt_mul_of_pos_right hrb (ha.trans (har.trans hrb)))
    refine ⟨φ.symm w, ⟨φ.map_target (hball h2'), ?_⟩, φ.right_inv (hball h2')⟩
    rw [mem_preimage, φ.right_inv (hball h2')]
    exact ⟨h1', h2'⟩
  obtain ⟨ψ, hψs, hψ0, hψU, hψv, hψI⟩ := exists_bump_of_chart (c.coord_mem 0) hU
    inter_subset_left hgs (fun ζ => (hg01 ζ).1) hgc hsub
  refine ⟨ψ, hψs, hψ0, hψU, fun p hp => ?_, hψI.trans hgI⟩
  rw [hψv p hp.1, hg1 _ (mem_sphere_iff_norm.1 hp.2).ge (mem_sphere_iff_norm.1 hp.2).le]

end FloerAnalysis.Link

namespace FloerAnalysis.Stab

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W) (hd : Disjoint f.target W)
  (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- The added point of a tuple of the piece is its only point in `W`. -/
theorem snd_splitChart_symm_spec {y : SymmetricProductSpace S' (d + 1)}
    (hy : y ∈ (splitChart f hW hd).target) :
    ((splitChart f hW hd).symm y).2 ∈ points y ∧ ((splitChart f hW hd).symm y).2 ∈ W ∧
      ∀ p ∈ points y, p ∈ W → p = ((splitChart f hW hd).symm y).2 := by
  obtain ⟨hsrc, hW'⟩ := (mem_splitChart_source _ _ _).1 ((splitChart f hW hd).map_target hy)
  set q := (splitChart f hW hd).symm y
  have hpts : points y = q.2 ::ₘ (points q.1).map f := by
    rw [← (splitChart f hW hd).right_inv hy, coe_splitChart, points_gluePoint]
  refine ⟨by rw [hpts]; exact Multiset.mem_cons_self _ _, hW', fun p hp hpW => ?_⟩
  rw [hpts] at hp
  rcases Multiset.mem_cons.1 hp with h | h
  · exact h
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 h
    exact absurd hpW (disjoint_left.1 hd (f.map_source (hsrc x hx)))

include hf hf' in
/-- The added component of the derivative of a split path is multiplication by `i`. -/
theorem snd_splitDerivInv_splitPath {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (s : ℝ) {y : SymmetricProductSpace S' (d + 1)} (hy : y ∈ (splitChart f hW hd).target)
    (ξ : Fin (d + 1) → ℂ) :
    (splitDerivInv f hW hd y (splitPath f hW hd χ J s y ξ)).2 =
      Complex.I * (splitDerivInv f hW hd y ξ).2 := by
  obtain ⟨⟨x, e⟩, hp, rfl⟩ : ∃ p ∈ (splitChart f hW hd).source, splitChart f hW hd p = y :=
    ⟨_, (splitChart f hW hd).map_target hy, (splitChart f hW hd).right_inv hy⟩
  have hinv := splitDeriv_inverse f hW hd hf hf' hp
  conv_lhs => rw [← hinv.2 ξ, splitPath_apply f hW hd hf hf' s hp, hinv.1]

include hf hf' in
/-- Where the splitting is defined, the added component of multiplication by `i` is multiplication
by `i`. -/
theorem snd_splitDerivInv_smul_I {y : SymmetricProductSpace S' (d + 1)}
    (hy : y ∈ (splitChart f hW hd).target) (ξ : Fin (d + 1) → ℂ) :
    (splitDerivInv f hW hd y (Complex.I • ξ)).2 = Complex.I * (splitDerivInv f hW hd y ξ).2 := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (splitChart f hW hd).source, splitChart f hW hd p = y :=
    ⟨_, (splitChart f hW hd).map_target hy, (splitChart f hW hd).right_inv hy⟩
  have hinv := splitDeriv_inverse f hW hd hf hf' hp
  set a := splitDerivInv f hW hd (splitChart f hW hd p) ξ with ha
  have h : splitDeriv f hW hd p (Complex.I • a.1, Complex.I • a.2) = Complex.I • ξ := by
    rw [← hinv.2 ξ, ← ha]
    exact mfderiv_splitChart_smul_I f hW hd hf hf' hp a.1 a.2
  rw [← h, hinv.1]
  rfl

include hf hf' in
/-- **The added point is holomorphic** at a time at which the added component of the structure
of a solution is multiplication by `i`. -/
theorem mdifferentiableAt_snd_splitChart_symm
    {T₀ T₁ : Set (SymmetricProductSpace S' (d + 1))}
    {J' : ℝ × ℝ → ∀ y : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    {v : ℝ × ℝ → SymmetricProductSpace S' (d + 1)} (hv : IsStripSolution T₀ T₁ J' univ v)
    {w : ℂ} (hw : Complex.equivRealProdCLM w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hwt : v (Complex.equivRealProdCLM w) ∈ (splitChart f hW hd).target)
    (hI : ∀ ξ : Fin (d + 1) → ℂ,
      (splitDerivInv f hW hd (v (Complex.equivRealProdCLM w))
          (J' (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w)) ξ)).2 =
        Complex.I * (splitDerivInv f hW hd (v (Complex.equivRealProdCLM w)) ξ).2) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => ((splitChart f hW hd).symm (v (Complex.equivRealProdCLM y))).2) w := by
  set e := Complex.equivRealProdCLM with he
  set Φ := splitChart (d := d) f hW hd with hΦ
  set g : ℂ → S' := fun y => (Φ.symm (v (e y))).2
  have hvm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (v ∘ e) w :=
    (Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w) ⟨mem_univ _, hw⟩).1
  have hsymm : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      Φ.symm (v (e w)) :=
    ((contMDiffOn_splitChart_symm f hW hd hf hf').contMDiffAt
      (Φ.open_target.mem_nhds hwt)).mdifferentiableAt (by simp)
  have hder : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w
      (((ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ).comp (splitDerivInv f hW hd (v (e w)))).comp
        (FloerAnalysis.planeDeriv (v ∘ e) w)) := by
    have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, ℂ))
      (Φ.symm (v (e w)))).comp (v (e w)) hsymm.hasMFDerivAt
    exact HasMFDerivAt.comp (f := v ∘ e) w h1 hvm.hasMFDerivAt
  refine mdifferentiableAt_complex_of_real hder.mdifferentiableAt ?_
  rw [hder.mfderiv]
  show (splitDerivInv f hW hd (v (e w)) (FloerAnalysis.planeDeriv (v ∘ e) w Complex.I)).2 =
    Complex.I * (splitDerivInv f hW hd (v (e w)) (FloerAnalysis.planeDeriv (v ∘ e) w 1)).2
  have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) v (e w) :=
    ((hv.contMDiffOn _ ⟨mem_univ _, prod_mono Ioo_subset_Icc_self Subset.rfl hw⟩).contMDiffAt
      (inter_mem univ_mem (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)))).mdifferentiableAt (by simp)
  have hfd : ∀ a : ℂ, FloerAnalysis.planeDeriv (v ∘ e) w a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) v (e w) (e a) := fun a => by
    rw [FloerAnalysis.planeDeriv, mfderiv_comp w hvd e.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have heq := hv.equation _ ⟨mem_univ _, hw⟩
  rw [hfd, hfd, show e (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) by simp [he],
    show e Complex.I = ((0 : ℝ), (1 : ℝ)) by simp [he]]
  set vs : Fin (d + 1) → ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) v (e w) ((1 : ℝ), (0 : ℝ))
  set vt : Fin (d + 1) → ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) v (e w) ((0 : ℝ), (1 : ℝ))
  have hs : (show Fin (d + 1) → ℂ from vs) = -(show Fin (d + 1) → ℂ from
      J' (e w) (v (e w)) vt) := eq_neg_of_add_eq_zero_left heq
  rw [hs, map_neg, Prod.snd_neg, hI vt]
  linear_combination (splitDerivInv f hW hd (v (e w)) vt).2 * Complex.I_mul_I

include hf hf' in
/-- **The added point is a single component.**  A solution whose structures are split where its
values are on the product piece has, near a time with such a value and a point in an open subset
`U` of the piece, a single component in `U`. -/
theorem isSingleComponent_of_splitPath {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {T₀ T₁ : Set (SymmetricProductSpace S' (d + 1))}
    {J' : ℝ × ℝ → ∀ y : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    {v : ℝ × ℝ → SymmetricProductSpace S' (d + 1)} (hv : IsStripSolution T₀ T₁ J' univ v)
    {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hzt : v z ∈ (splitChart f hW hd).target)
    (hJ' : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v w ∈ (splitChart f hW hd).target →
      ∀ ξ : Fin (d + 1) → ℂ, J' w (v w) ξ = splitPath f hW hd χ J w.1 (v w) ξ)
    {φ : OpenPartialHomeomorph S' ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') {U : Set S'}
    (hU : IsOpen U) (hUW : U ⊆ W) (hUc : U ⊆ φ.source) (hzU : ∃ p ∈ points (v z), p ∈ U) :
    IsSingleComponent φ U (v ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z) := by
  set e := Complex.equivRealProdCLM with he
  set Φ := splitChart (d := d) f hW hd with hΦ
  set O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hO
  set g : ℂ → S' := fun w => (Φ.symm (v (e w))).2 with hg
  have hvm : ∀ w ∈ e ⁻¹' O, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (v ∘ e) w :=
    fun w hw => (Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w) ⟨mem_univ _, hw⟩).1
  have hsp : ∀ {y}, y ∈ Φ.target → ∀ p ∈ points y, p ∈ W → p = (Φ.symm y).2 :=
    fun hy => (snd_splitChart_symm_spec f hW hd hy).2.2
  have hmem : ∀ {y}, y ∈ Φ.target → (Φ.symm y).2 ∈ points y :=
    fun hy => (snd_splitChart_symm_spec f hW hd hy).1
  have hz' : e (e.symm z) ∈ O := by rwa [e.apply_symm_apply]
  have hgm : ∀ w, e w ∈ O → v (e w) ∈ Φ.target → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g w :=
    fun w hw hwt => mdifferentiableAt_snd_splitChart_symm f hW hd hf hf' hv hw hwt fun ξ => by
      rw [hJ' _ hw hwt]
      exact snd_splitDerivInv_splitPath f hW hd hf hf' _ hwt ξ
  have hev : ∀ᶠ w in 𝓝 (e.symm z), e w ∈ O ∧ v (e w) ∈ Φ.target := by
    refine Eventually.and (e.continuous.continuousAt.eventually
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz')) ?_
    exact ((hvm (e.symm z) hz').continuousAt).eventually
      (Φ.open_target.mem_nhds (by simpa using hzt))
  have hgz : g (e.symm z) ∈ U := by
    obtain ⟨p, hp, hpU⟩ := hzU
    simpa [hg] using hsp hzt p hp (hUW hpU) ▸ hpU
  refine ⟨g, (hgm _ hz' (by simpa using hzt)).continuousAt, ?_⟩
  filter_upwards [hev, (hgm _ hz' (by simpa using hzt)).continuousAt.eventually (hU.mem_nhds hgz)]
    with w hw hwU
  refine ⟨hmem hw.2, fun p hp hpU => hsp hw.2 p hp (hUW hpU), ?_⟩
  exact mdifferentiableAt_iff_differentiableAt.1
    ((((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds (hUc hwU))).mdifferentiableAt (by simp)).comp w (hgm w hw.1 hw.2))

end FloerAnalysis.Stab

namespace FloerAnalysis.Link

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η : ℝ} {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {t : ℝ}
  {h : IsFreeScale τ (t ^ 40)} {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}

open Classical

/-- The tuples with a point in `U` at which a further point is inside `‖ζ‖ < t ^ 6` or a point is
in the outer band. -/
def freeInnerOpen (S : FreeSetup P A J j₀) (U : Set P.D.Surface) (t : ℝ) :
    Set (SymmetricProductSpace P.D.Surface (P.D.d + 1)) :=
  {y | (∃ a ∈ points y, a ∈ U) ∧ (2 ≤ (points y).countP (· ∈ coordDisc S.coord (t ^ 6)) ∨
    ∃ a ∈ points y, a ∈ coordBand S.coord (t ^ 7) 2)}

/-- These tuples form an open set. -/
theorem isOpen_freeInnerOpen (S : FreeSetup P A J j₀) {U : Set P.D.Surface} (hU : IsOpen U)
    (t : ℝ) : IsOpen (freeInnerOpen S U t) := by
  rw [← isQuotientMap_mk.isOpen_preimage, isOpen_iff_mem_nhds]
  intro p hp
  have hopen : ∀ {V : Set P.D.Surface}, IsOpen V → (∃ a ∈ points (SymmetricProductSpace.mk p), a ∈ V) →
      ∀ᶠ q in 𝓝 p, ∃ a ∈ points (SymmetricProductSpace.mk q), a ∈ V := by
    rintro V hV ⟨a, ha, haV⟩
    obtain ⟨m, rfl⟩ := mem_points_mk.1 ha
    filter_upwards [(continuous_apply m).continuousAt.eventually (hV.mem_nhds haV)] with q hq
    exact ⟨_, mem_points_mk.2 ⟨m, rfl⟩, hq⟩
  obtain ⟨h1, h2⟩ := hp
  have hb : IsOpen (coordBand S.coord (t ^ 7) 2) := (S.coord.coord 0).isOpen_inter_preimage
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  rcases h2 with h2 | h2
  · have hev : ∀ᶠ q in 𝓝 p, ∀ m, p m ∈ coordDisc S.coord (t ^ 6) →
        q m ∈ coordDisc S.coord (t ^ 6) := eventually_all.2 fun m => by
      by_cases hm : p m ∈ coordDisc S.coord (t ^ 6)
      · filter_upwards [(continuous_apply m).continuousAt.eventually
          ((isOpen_coordDisc S.coord _).mem_nhds hm)] with q hq _ using hq
      · exact Eventually.of_forall fun q h => absurd h hm
    filter_upwards [hopen hU h1, hev] with q hq1 hq2
    refine ⟨hq1, Or.inl (h2.trans ?_)⟩
    simp only [points_mk, ← Fin.univ_val_map, Multiset.countP_map]
    exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun m => hq2 m)
  · filter_upwards [hopen hU h1, hopen hb h2] with q hq1 hq2 using ⟨hq1, Or.inr hq2⟩

variable (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
  (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
  {U : Set P.D.Surface} (hUD : U ⊆ coordDisc S.coord (t ^ 6))
  (hUz : ∀ a ∈ U, ‖S.coord.coord 0 a‖ ∉ Icc (t ^ 10) (2 * t ^ 10) ∪ Icc (t ^ 32) (t ^ 28))
include hM hO' hUD hUz

/-- A tuple with a point in `U` is not in the zone. -/
theorem IsFreeNeckModel.not_isZoneLift {p : Fin (P.D.d + 1) → P.D.Surface}
    (hp : ∃ a ∈ points (SymmetricProductSpace.mk p), a ∈ U) (i j : Fin (P.D.d + 1)) :
    ¬ S.IsZoneLift O' t p i j := by
  rintro ⟨hij, -, -, hi, hj, hzone⟩
  obtain ⟨a, ha, haU⟩ := hp
  obtain ⟨m, rfl⟩ := mem_points_mk.1 ha
  have hmi : m ≠ i := fun h => hUz _ haU (Or.inl (h ▸ hi))
  have hmj : m ≠ j := fun h => hUz _ haU (Or.inr (h ▸ hj))
  obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hmj
  obtain ⟨n', rfl⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨-, hcount⟩ := hO' _ hzone
  have ht3 : t ^ 6 ≤ (3 : ℝ) :=
    (pow_le_one₀ hM.pos.le (by linarith [hM.lt_half])).trans (by norm_num)
  have h3 : ∀ {a}, a ∈ coordDisc S.coord (t ^ 6) → a ∈ coordDisc S.coord 3 := fun h =>
    ⟨h.1, ball_subset_ball ht3 h.2⟩
  have hne : n ≠ n' := fun h => hmi (h ▸ rfl)
  simp only [points_mk, ← Fin.univ_val_map, Multiset.countP_map, ← Finset.filter_val,
    ← Finset.card_def] at hcount
  revert hcount
  refine ne_of_gt ?_
  refine Finset.one_lt_card.2 ⟨n, ?_, n', ?_, hne⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [if_neg hmi]
    exact h3 (hUD haU)
  · simp only [if_true]
    exact ⟨S.coord.point_mem 0, by simp [S.coord.coord_point 0]⟩

/-- **The complex structure near the inner tuples with a further point.** -/
theorem IsFreeNeckModel.eq_I_inner {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)} (hy : y ∈ freeInnerOpen S U t)
    (v : Fin (P.D.d + 1) → ℂ) : J' s y v = Complex.I • v := by
  obtain ⟨hU', h2 | h2⟩ := hy
  · obtain ⟨p, rfl⟩ := mk_surjective y
    refine hM.eq_I_many s hs p ?_ (hM.not_isZoneLift hO' hUD hUz hU') v
    exact ne_of_gt h2
  · exact hM.eq_I_band s hs y h2 v

omit hO' hUz in
/-- **The alternative.**  A disc with a point in `U` is at that time in the set where the path is
the complex structure, or has in `U` a single component. -/
theorem IsFreeNeckModel.mem_or_isSingleComponent (hU : IsOpen U)
    {φ : OpenPartialHomeomorph P.D.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω P.D.Surface) (hUc : U ⊆ φ.source)
    {T₀ T₁ : Set (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    {v : ℝ × ℝ → SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (hv : IsStripSolution T₀ T₁ (fun z => J' z.1) univ v) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hzU : ∃ p ∈ points (v z), p ∈ U) :
    v z ∈ freeInnerOpen S U t ∨
      IsSingleComponent φ U (v ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z) := by
  refine or_iff_not_imp_left.2 fun hnot => ?_
  simp only [freeInnerOpen, mem_ofPred_eq, hzU, true_and, not_or, not_le, not_exists,
    not_and] at hnot
  obtain ⟨hcnt, hband⟩ := hnot
  set f := coordOuter S.coord (t ^ 6) with hf
  have hoff : ∀ a ∈ points (v z), a ∉ coordDisc S.coord (t ^ 6) →
      a ∉ closure (coordDisc S.coord (t ^ 6)) := by
    intro a ha hout hcl
    -- a point of the circle is in the outer band
    have ht := hM.pos
    have ht1 : t < 1 := by linarith [hM.lt_half]
    have hK : closure (coordDisc S.coord (t ^ 6)) ⊆
        (S.coord.coord 0).symm '' closedBall 0 (t ^ 6) := by
      have hsub : closedBall (0 : ℂ) (t ^ 6) ⊆ (S.coord.coord 0).target := by
        rw [S.target]
        exact closedBall_subset_ball ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num))
      refine closure_minimal (fun x hx => ⟨_, ball_subset_closedBall hx.2,
        (S.coord.coord 0).left_inv hx.1⟩) ?_
      exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((S.coord.coord 0).continuousOn_symm.mono hsub)).isClosed
    obtain ⟨w, hw, rfl⟩ := hK hcl
    have hwt : w ∈ (S.coord.coord 0).target := by
      rw [S.target]
      exact closedBall_subset_ball ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)) hw
    refine hband _ ha ⟨(S.coord.coord 0).map_target hwt, ?_⟩
    rw [mem_preimage, (S.coord.coord 0).right_inv hwt]
    have hle : t ^ 6 ≤ ‖w‖ := le_of_not_gt fun hlt => hout
      ⟨(S.coord.coord 0).map_target hwt, by
        rw [mem_preimage, (S.coord.coord 0).right_inv hwt]; exact mem_ball_zero_iff.2 hlt⟩
    exact ⟨(pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)).trans_le hle,
      ((mem_closedBall_zero_iff.1 hw).trans (pow_le_one₀ ht.le ht1.le)).trans_lt (by norm_num)⟩
  obtain ⟨p₀, hp₀, hp₀U⟩ := hzU
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hp₀
  have hrest : ∀ a ∈ m, a ∈ f.source := fun a ha => by
    refine hoff a (hm ▸ Multiset.mem_cons_of_mem ha) fun had => ?_
    rw [hm, Multiset.countP_cons_of_pos _ (hUD hp₀U)] at hcnt
    have := Multiset.countP_pos.2 ⟨a, ha, had⟩
    omega
  have hcard : m.card = P.D.d := by
    have := congrArg Multiset.card hm
    rw [card_points, Multiset.card_cons] at this
    omega
  obtain ⟨x, hx⟩ : ∃ x : SymmetricProductSpace P.D.Surface P.D.d, points x = m := ⟨⟨m, hcard⟩, rfl⟩
  have hsrc : (x, p₀) ∈ (Stab.splitChart (d := P.D.d) f (isOpen_coordDisc S.coord (t ^ 6))
      (disjoint_coordOuter_coordDisc S.coord _)).source :=
    (Stab.mem_splitChart_source _ _ _).2 ⟨fun a ha => hrest a (hx ▸ ha), hUD hp₀U⟩
  have hzeq : Stab.splitChart f (isOpen_coordDisc S.coord (t ^ 6))
      (disjoint_coordOuter_coordDisc S.coord _) (x, p₀) = v z := by
    refine SymmetricProductSpace.ext ?_
    rw [Stab.coe_splitChart, Stab.points_gluePoint, hx, hm]
    exact congrArg _ (Multiset.map_id _)
  refine Stab.isSingleComponent_of_splitPath f (isOpen_coordDisc S.coord (t ^ 6))
    (disjoint_coordOuter_coordDisc S.coord _) contMDiffOn_id contMDiffOn_id hv hz
    (hzeq ▸ OpenPartialHomeomorph.map_source _ hsrc)
    (fun w hw hwt ξ => hM.eq_split w.1 (Ioo_subset_Icc_self hw.1) _ hwt ξ) hφ hU hUD hUc
    ⟨p₀, hp₀, hp₀U⟩

/-- **The inner times.**  A disc of multiplicity at most `n` at the points of `U`, with a bump of small
Dirichlet integral that is at least one on a connected set, has a point in that set only near
`n` times. -/
theorem IsFreeNeckModel.exists_inner_times (hU : IsOpen U)
    {φ : OpenPartialHomeomorph P.D.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω P.D.Surface) (hUc : U ⊆ φ.source)
    {a b : Fin (P.D.d + 1) → Set P.D.Surface}
    (ha : a = range ∘ (freePairData S.target S.disjoint h).addPair.lower)
    (hb : b = range ∘ (freePairData S.target S.disjoint h).addPair.upper)
    (hUab : ∀ p ∈ U, ∀ j, p ∉ a j ∧ p ∉ b j)
    {x y : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    {C : WhitneyClass (torus a) (torus b) x y} {n : ℕ}
    (hmult : ∀ p ∈ U, ∃ m ≤ (n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk a b p C m)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J' (torus a) (torus b) x y C)
    (hv : IsStripSolution (torus b) (torus a) (fun z => J' z.1) univ (stripForm u))
    {ψ : P.D.Surface → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ U) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ y in φ '' U, ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) y) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * ((P.D.d + 1 : ℕ) * n * I) < δ)
    {Q : Set P.D.Surface} (hQ : IsPreconnected Q) (hQψ : ∀ p ∈ Q, 1 ≤ ψ p) :
    ∃ T : Finset (ℝ × ℝ), T.card ≤ n ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ w ∈ T, δ < dist z w) → ∀ p ∈ points (stripForm u z), p ∉ Q := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨∅, by simp, fun z _ _ p _ => notMem_empty p⟩
  have : CompactSpace P.D.Surface := P.D.isOfType.compactSpace
  set V := freeInnerOpen S U t with hVdef
  have hV : IsOpen V := isOpen_freeInnerOpen S hU t
  have hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, ∀ v : Fin (P.D.d + 1) → ℂ,
      J' s y v = Complex.I • v := fun s hs y hy => hM.eq_I_inner hO' hUD hUz hs hy
  have hhol : Bubble.IsHolomorphicIn V u := Bubble.IsHolomorphicIn.of_mem_moduliSpace hJV hu
  obtain ⟨hwd, hcls, -⟩ := hu.2
  have halt : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∃ p ∈ points (stripForm u z), p ∈ U) →
      stripForm u z ∈ V ∨ IsSingleComponent φ U (stripForm u ∘ Complex.equivRealProdCLM)
        (Complex.equivRealProdCLM.symm z) := fun z hz hzU =>
    hM.mem_or_isSingleComponent hUD hU hφ hUc hv hz hzU
  have hcount : ∀ p ∈ U,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.ncard ≤ n := by
    intro p hp
    obtain ⟨m, hmn, hm⟩ := hmult p hp
    obtain ⟨hfin, hle⟩ := finite_and_ncard_preimage_le_of_component (C := C) hV hφ
      hU hUc hp (fun j => (hUab p hp j).1) (fun j => (hUab p hp j).2) hm hwd hcls hhol
      fun z hz hpz => halt z hz ⟨p, hpz, hp⟩
    exact ⟨hfin, by exact_mod_cast hle.trans hmn⟩
  have hdiag : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      ¬ (points (stripForm u z)).Nodup}.Countable := by
    subst ha hb
    exact (Stab.finite_repeated_times (D := (freePairData S.target S.disjoint h).addPair) A'
      hM.isPath hu).countable
  have hqU : q ∈ U := hψU (subset_tsupport ψ fun h' => by linarith [hQψ q hq])
  obtain ⟨hfin, hle⟩ := hcount q hqU
  refine ⟨hfin.toFinset, by rwa [← ncard_eq_toFinset_card _ hfin], fun z hz hfar p hp hpQ => ?_⟩
  obtain ⟨w, hw, hqw, hzw⟩ := exists_near_divisor_time_of_component hv hV
    (fun z hz => hJV z.1 hz.1) hdiag hφ hU hUc halt hUab hcount hψ hψ0 hψU hI0 hI hδ hδ₁ hIδ
    hQ hQψ hq hz ⟨p, hp, hpQ⟩
  exact (hfar w (hfin.mem_toFinset.2 ⟨hw, hqw⟩)).not_ge hzw

end FloerAnalysis.Link

end
