/-
Away from few squares a disc of a small free pair is split, its inner point off the bands and the
marks.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.LINK.FreeInnerTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreeMarks
import Canon.Lemmas.FloerAnalysis.LINK.FreeZone
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckGeometry
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip

/-!
# The bands of a small free pair

Let the multiplicities of a disc of the diagram with a small pair be at most `N`.  The bumps of
the logarithm confine the times with a point in the band `t ^ 6 ≤ ‖ζ‖ ≤ t`, on the circle
`‖ζ‖ = t ^ 26` or within `t` of a mark to `5 N` small squares.  Farther from them the counts of
the points inside are those of the edge: one.

## Main results

* `FloerAnalysis.Link.FreeSetup.exists_band_squares`: the squares.
-/

open MeasureTheory Set Metric Filter Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-! ### The plane -/

/-- A closed annulus about zero is connected. -/
theorem isPreconnected_closedAnnulus {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {ζ : ℂ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b} := by
  have heq : {ζ : ℂ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Icc a b ×ˢ univ) := by
    ext ζ
    refine ⟨fun hζ => ⟨(‖ζ‖, ζ.arg), ⟨hζ, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I ζ⟩, ?_⟩
    rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    simpa [abs_of_nonneg (ha.trans hr.1)] using hr
  rw [heq]
  exact (isPreconnected_Icc.prod isPreconnected_univ).image _ (by fun_prop)

/-- A disc about each mark misses both circles. -/
theorem exists_forms_ne_zero {τ η : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ ε > 0, ∀ m e, ‖e - freeMark τ η m‖ < ε → lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0 := by
  have hc : Continuous (lowerFn τ) ∧ Continuous (upperFn τ) :=
    ⟨continuous_lowerFn, continuous_upperFn⟩
  have hne := (isFreeMarks_freeMark hτ hη).forms_ne_zero
  choose ε hε hball using fun m => Metric.eventually_nhds_iff.1
    ((hc.1.continuousAt.eventually_ne (hne m).1).and (hc.2.continuousAt.eventually_ne (hne m).2))
  refine ⟨Finset.univ.inf' Finset.univ_nonempty ε,
    (Finset.lt_inf'_iff _).2 fun m _ => hε m, fun m e he => hball m ?_⟩
  exact (dist_eq_norm e _).trans_lt (he.trans_le (Finset.inf'_le _ (Finset.mem_univ m)))

/-- A point of the boundary of a disc of the coordinate is on its circle. -/
theorem mem_circle_of_mem_frontier {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4) {ρ : ℝ}
    (hρ : ρ < 4) {a : X} (ha : a ∈ frontier (coordDisc c ρ)) :
    a ∈ (c.coord 0).source ∧ ‖c.coord 0 a‖ = ρ := by
  rw [(isOpen_coordDisc c ρ).frontier_eq] at ha
  by_contra hne
  refine mem_coordOuter hc hρ (fun has => lt_of_le_of_ne ?_ fun h => hne ⟨has, h.symm⟩) ha.1
  exact le_of_not_gt fun h => ha.2 ⟨has, mem_ball_zero_iff.2 h⟩

/-! ### A model -/

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {t : ℝ}
  {h : IsFreeScale τ (t ^ 40)} {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x y : (freePairData S.target S.disjoint h).addPair.Generator}
  {φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))} {N : ℕ}

/-- A point of the coordinate over no zero of the two functions is on no curve of the diagram
with the pair. -/
theorem notMem_curves_of_forms_ne_zero (hτ : τ ∈ Ioc (0 : ℝ) 1) {p : P.D.Surface}
    (hp : p ∈ (S.coord.coord 0).source)
    (hne : ∀ e : ℂ, S.coord.coord 0 p = (t ^ 40 : ℝ) * e → lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0) :
    ∀ j, p ∉ (range ∘ (freePairData S.target S.disjoint h).addPair.lower) j ∧
      p ∉ (range ∘ (freePairData S.target S.disjoint h).addPair.upper) j := by
  have hold := notMem_of_mem_source S.disjoint hp
  have hnew : p ∉ range (freeLower S.coord τ (t ^ 40)) ∪ range (freeUpper S.coord τ (t ^ 40)) := by
    intro hpc
    obtain ⟨e, he, het, rfl⟩ := exists_of_mem_range_free S.target h hτ.1 hpc
    obtain ⟨h1, h2⟩ := hne e (coord_freePoint het).2
    exact he.elim h1 h2
  intro j
  constructor <;> induction j using Fin.cases with
  | zero => first
    | exact fun h' => hnew (Or.inl (by simpa [freePairData] using h'))
    | exact fun h' => hnew (Or.inr (by simpa [freePairData] using h'))
  | succ j => first
    | exact fun h' => hold (Or.inl (Or.inl (mem_iUnion.2 ⟨j, by simpa using h'⟩)))
    | exact fun h' => hold (Or.inl (Or.inr (mem_iUnion.2 ⟨j, by simpa using h'⟩)))

/-- A point of the coordinate over no zero of the two functions is off the curves, where the
multiplicity of a class is at most its bound. -/
theorem offCurves_and_exists_multiplicity (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (hmult : ∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper), ∀ n,
      IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ n → n ≤ (N : ℤ))
    {p : P.D.Surface} (hp : p ∈ (S.coord.coord 0).source)
    (hne : ∀ e : ℂ, S.coord.coord 0 p = (t ^ 40 : ℝ) * e → lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0) :
    (∀ j, p ∉ (range ∘ (freePairData S.target S.disjoint h).addPair.lower) j ∧
      p ∉ (range ∘ (freePairData S.target S.disjoint h).addPair.upper) j) ∧
      ∃ m ≤ (N : ℤ), HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ m := by
  have hoff := notMem_curves_of_forms_ne_zero (h := h) hτ hp hne
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun j => (hoff j).1) (fun j => (hoff j).2) φ
  refine ⟨hoff, n, hmult p ?_ n hn, hn⟩
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨fun j => (hoff j).1, fun j => (hoff j).2⟩

/-- A zero of one of the two functions is within the disc `‖ζ‖ ≤ 3 l / τ`. -/
theorem forms_ne_zero_of_norm (hτ : τ ∈ Ioc (0 : ℝ) 1) {l : ℝ} (hl : 0 < l) {e ζ : ℂ}
    (hζ : ζ = (l : ℂ) * e) (hn : 3 * l < ‖ζ‖ * τ) :
    lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0 := by
  have key : ¬ (lowerFn τ e ≤ 0 ∨ upperFn τ e ≤ 0) := fun he => by
    have h3 := (norm_lt_radius hτ.1 hτ.2 he).le
    rw [le_div_iff₀ hτ.1] at h3
    rw [hζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le] at hn
    nlinarith [mul_le_mul_of_nonneg_left h3 hl.le]
  exact ⟨fun h' => key (Or.inl h'.le), fun h' => key (Or.inr h'.le)⟩

variable (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') (hτ : τ ∈ Ioc (0 : ℝ) 1)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1 φ)

include hτ hu in
open Classical in
/-- On the edge `s = 0` one point is inside a disc about the two circles. -/
theorem countP_edge_of_mem_moduliSpace {ρ : ℝ} (hρ : 3 * t ^ 40 < ρ * τ) (s : ℝ) :
    (points (stripForm u (0, s))).countP (· ∈ coordDisc S.coord ρ) = 1 := by
  obtain ⟨p, hp, hpe⟩ : ∃ p : Fin (P.D.d + 1) → P.D.Surface,
      (∀ j, p j ∈ range ((freePairData S.target S.disjoint h).addPair.upper j)) ∧
        SymmetricProductSpace.mk p = stripForm u (0, s) :=
    StripDisc.stripForm_mem_of_zero hu.2.1 s
  rw [show points (stripForm u (0, s)) = points (SymmetricProductSpace.mk p) from
    congrArg points hpe.symm, points_mk, ← Fin.univ_val_map, Multiset.countP_map]
  have hset : (Finset.univ.filter fun j : Fin (P.D.d + 1) => p j ∈ coordDisc S.coord ρ) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hne
      obtain ⟨σ, hσ⟩ : p i.succ ∈ range (P.D.upper i) := by simpa using hp i.succ
      exact notMem_of_mem_source S.disjoint hj.1
        (Or.inl (Or.inr (mem_iUnion.2 ⟨i, σ, hσ⟩)))
    · rintro rfl
      obtain ⟨e, he, het, hpe⟩ := exists_of_mem_range_free (c := S.coord) S.target h hτ.1
        (x := p 0) (Or.inr (by simpa [freePairData] using hp 0))
      rw [hpe]
      obtain ⟨hs, hce⟩ := coord_freePoint het
      refine ⟨hs, ?_⟩
      rw [mem_preimage, mem_ball_zero_iff, hce]
      by_contra! hge
      obtain ⟨h1, h2⟩ := forms_ne_zero_of_norm hτ h.pos rfl
        (hρ.trans_le (mul_le_mul_of_nonneg_right hge hτ.1.le))
      exact he.elim h1 h2
  exact (congrArg Finset.card hset).trans (Finset.card_singleton _)

include hM hτ hu

/-- **The times of the outer band**, where the path is `i`. -/
theorem IsFreeNeckModel.exists_outer_times
    (hmult : ∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper), ∀ n,
      IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ n → n ≤ (N : ℤ))
    (hτt : 3 * t ^ 40 < t ^ 7 * τ)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ ζ, 0 ≤ g ζ) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ {ζ | √(t ^ 7 * t ^ 6) ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ √(t * 1)})
    (hg1 : ∀ ζ : ℂ, t ^ 6 ≤ ‖ζ - 0‖ → ‖ζ - 0‖ ≤ t → g ζ = 1) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ ζ, ENNReal.ofReal (sqGrad g ζ) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * ((P.D.d + 1 : ℕ) * N * I) < δ) :
    ∃ T : Finset (ℝ × ℝ), T.card ≤ N ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ w ∈ T, δ < dist z w) → ∀ p ∈ points (stripForm u z),
        p ∈ (S.coord.coord 0).source → ‖S.coord.coord 0 p‖ ∉ Icc (t ^ 6) t := by
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  have : CompactSpace P.D.Surface := P.D.isOfType.compactSpace
  set c := S.coord with hc
  set a : Fin (P.D.d + 1) → Set P.D.Surface :=
    range ∘ (freePairData S.target S.disjoint h).addPair.lower
  set b : Fin (P.D.d + 1) → Set P.D.Surface :=
    range ∘ (freePairData S.target S.disjoint h).addPair.upper
  let φ' : WhitneyClass (torus a) (torus b) x.1 y.1 := φ
  set U := coordBand c (t ^ 7) 2
  have hU : IsOpen U := (c.coord 0).isOpen_inter_preimage
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  set V : Set (SymmetricProductSpace P.D.Surface (P.D.d + 1)) :=
    SymmetricProductSpace.mk '' ⋃ j, (fun q : Fin (P.D.d + 1) → P.D.Surface => q j) ⁻¹' U
  have hV : IsOpen V := SymmetricProductSpace.isOpenMap_mk _
    (isOpen_iUnion fun j => hU.preimage (continuous_apply j))
  have hpV : ∀ p ∈ U, ∀ q : Fin (P.D.d + 1) → P.D.Surface, (∃ j, q j = p) →
      SymmetricProductSpace.mk q ∈ V := fun p hp q ⟨j, hj⟩ =>
    mem_image_of_mem _ (mem_iUnion.2 ⟨j, show q j ∈ U from hj ▸ hp⟩)
  have hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y' ∈ V, ∀ v : Fin (P.D.d + 1) → ℂ,
      J' s y' v = Complex.I • v := by
    rintro s hs _ ⟨q, hq, rfl⟩ v
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    exact hM.eq_I_band s hs _ ⟨q j, mem_points_mk.2 ⟨j, rfl⟩, hj⟩ v
  have hoff := fun p (hp : p ∈ U) => offCurves_and_exists_multiplicity hτ hmult hp.1 fun e he =>
    forms_ne_zero_of_norm hτ h.pos he (hτt.trans (mul_lt_mul_of_pos_right hp.2.1 hτ.1))
  obtain ⟨hv, ⟨E, hEf, -, hnd⟩, -⟩ :=
    Stab.exists_strip_facts (D := (freePairData S.target S.disjoint h).addPair) A' hM.isPath hu
  have hv' : IsStripSolution (torus b) (torus a) (fun z => J' z.1) univ (stripForm u) := hv
  obtain ⟨hwd, hcls, -⟩ := hu.2
  have hcount : ∀ p ∈ U,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.ncard ≤ N := by
    intro p hp
    obtain ⟨hp', n, hnN, hn⟩ := hoff p hp
    obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le (S := P.D.Surface) (a := a) (b := b)
      (φ := φ') hV (fun j => (hp' j).1) (fun j => (hp' j).2) (hpV p hp) hn hwd hcls
      (Bubble.IsHolomorphicIn.of_mem_moduliSpace hJ hu)
    exact ⟨hfin, by exact_mod_cast hle.trans hnN⟩
  have hdiag : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      ¬ (points (stripForm u z)).Nodup}.Countable :=
    (hEf.subset fun z hz => by_contra fun h' =>
      hz.2 (hnd z (prod_mono Ioo_subset_Icc_self subset_rfl hz.1) h')).countable
  have hB : {ζ : ℂ | t ^ 7 < ‖ζ‖ ∧ ‖ζ‖ < 2} ⊆ (c.coord 0).target := fun ζ hζ => by
    rw [S.target, mem_ball_zero_iff]
    linarith [hζ.2]
  have h76 : t ^ 7 < t ^ 6 := pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)
  have hgU : tsupport g ⊆ c.coord 0 '' U := by
    rw [show U = (c.coord 0).source ∩ c.coord 0 ⁻¹' {ζ | t ^ 7 < ‖ζ‖ ∧ ‖ζ‖ < 2} from rfl,
      image_inter_preimage, (c.coord 0).image_source_eq_target, inter_eq_right.2 hB]
    intro ζ hζ
    obtain ⟨h1, h2⟩ := hgs hζ
    rw [sub_zero] at h1 h2
    exact ⟨((Real.lt_sqrt (pow_pos ht 7).le).2 (by nlinarith [pow_pos ht 7])).trans_le h1,
      h2.trans_lt ((Real.sqrt_lt' two_pos).2 (by linarith))⟩
  obtain ⟨ψ, hψ, hψ0, hψU, hψg, hψI⟩ :=
    exists_bump_of_chart (c.coord_mem 0) hU inter_subset_left hg hg0 hgc hgU
  set K : Set ℂ := {ζ | t ^ 6 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ t}
  have hK : K ⊆ (c.coord 0).target := fun ζ hζ =>
    hB ⟨h76.trans_le hζ.1, hζ.2.trans_lt (ht1.trans one_lt_two)⟩
  set Q := (c.coord 0).symm '' K
  have hQψ : ∀ p ∈ Q, 1 ≤ ψ p := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [hψg _ ((c.coord 0).map_target (hK hζ)), (c.coord 0).right_inv (hK hζ)]
    exact (hg1 ζ (by simpa using hζ.1) (by simpa using hζ.2)).ge
  have hqQ : (c.coord 0).symm ((t : ℝ) : ℂ) ∈ Q := ⟨_, ⟨by
    simpa [abs_of_pos ht] using pow_le_of_le_one ht.le ht1.le (show (6 : ℕ) ≠ 0 by norm_num),
    by simp [abs_of_pos ht]⟩, rfl⟩
  obtain ⟨hfin, hle⟩ :=
    hcount _ (hψU (subset_tsupport ψ fun h' => by linarith [hQψ _ hqQ]))
  refine ⟨hfin.toFinset, by rwa [← ncard_eq_toFinset_card _ hfin],
    fun z hz hfar p hp hps hpr => ?_⟩
  obtain ⟨w, hw, hqw, hzw⟩ := exists_near_divisor_time (a := a) (b := b) hv' hV
    (fun z hz => hJ z.1 hz.1) hdiag (c.coord_mem 0) hU inter_subset_left hpV
    (fun p hp => (hoff p hp).1) hcount hψ hψ0 hψU hI0 (hψI.trans hI) hδ hδ₁ hIδ
    ((isPreconnected_closedAnnulus (pow_pos ht 6).le).image _
      ((c.coord 0).continuousOn_symm.mono hK)) hQψ hqQ hz ⟨p, hp, _, hpr, (c.coord 0).left_inv hps⟩
  exact (hfar w (hfin.mem_toFinset.2 ⟨hw, hqw⟩)).not_ge hzw

open Classical in
/-- **The times of an inner bump**, off the radii of the zone and the two circles. -/
theorem IsFreeNeckModel.exists_times
    (hmult : ∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper), ∀ n,
      IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ n → n ≤ (N : ℤ))
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    {U : Set P.D.Surface} (hU : IsOpen U) (hUD : U ⊆ coordDisc S.coord (t ^ 6))
    (hUz : ∀ a ∈ U, ‖S.coord.coord 0 a‖ ∉ Icc (t ^ 10) (2 * t ^ 10) ∪ Icc (t ^ 32) (t ^ 28))
    (hUf : ∀ p ∈ U, ∀ e : ℂ, S.coord.coord 0 p = (t ^ 40 : ℝ) * e →
      lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0)
    {ψ : P.D.Surface → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ U) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ y in S.coord.coord 0 '' U,
      ENNReal.ofReal (sqGrad (ψ ∘ (S.coord.coord 0).symm) y) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * ((P.D.d + 1 : ℕ) * N * I) < δ)
    {Q : Set P.D.Surface} (hQ : IsPreconnected Q) (hQψ : ∀ p ∈ Q, 1 ≤ ψ p) :
    ∃ T : Finset (ℝ × ℝ), T.card ≤ N ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ w ∈ T, δ < dist z w) → ∀ p ∈ points (stripForm u z), p ∉ Q := by
  obtain ⟨hv, -, -⟩ :=
    Stab.exists_strip_facts (D := (freePairData S.target S.disjoint h).addPair) A' hM.isPath hu
  have hoff := fun p (hp : p ∈ U) =>
    offCurves_and_exists_multiplicity hτ hmult (hUD hp).1 (hUf p hp)
  exact hM.exists_inner_times hO' hUD hUz hU (S.coord.coord_mem 0) (fun p hp => (hUD hp).1)
    (a := range ∘ (freePairData S.target S.disjoint h).addPair.lower)
    (b := range ∘ (freePairData S.target S.disjoint h).addPair.upper) rfl rfl
    (fun p hp => (hoff p hp).1) (C := φ) (fun p hp => (hoff p hp).2) hu hv hψ hψ0 hψU hI0 hI
    hδ hδ₁ hIδ hQ hQψ

open Classical in
/-- **The times of a mark.** -/
theorem IsFreeNeckModel.exists_mark_times
    (hmult : ∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper), ∀ n,
      IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ n → n ≤ (N : ℤ))
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    {k₀ : ℂ} (hk₀ : t * (‖k₀‖ + 1) < 1) {ε : ℝ} (hεt : 2 * Real.sqrt t < min ε 1)
    (hmark : ∀ e, ‖e - k₀‖ < ε → lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hg01 : ∀ ζ, g ζ ∈ Icc (0 : ℝ) 1)
    (hg0 : ∀ ζ, √(t ^ 40 * t * t ^ 40) ≤ ‖ζ - (t ^ 40 : ℝ) * k₀‖ → g ζ = 0)
    (hg1 : ∀ ζ, ‖ζ - (t ^ 40 : ℝ) * k₀‖ ≤ t ^ 40 * t → g ζ = 1) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ ζ, ENNReal.ofReal (sqGrad g ζ) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * ((P.D.d + 1 : ℕ) * N * I) < δ) :
    ∃ T : Finset (ℝ × ℝ), T.card ≤ N ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ w ∈ T, δ < dist z w) → ∀ p ∈ points (stripForm u z), p ∈ (S.coord.coord 0).source →
        t ≤ ‖S.coord.coord 0 p / (t ^ 40 : ℝ) - k₀‖ := by
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have hl := h.pos
  set K₀ : ℂ := (t ^ 40 : ℝ) * k₀ with hK₀
  set R : ℝ := t ^ 40 * (2 * Real.sqrt t) with hR
  have hscale : ∀ ζ : ℂ, ‖ζ / (t ^ 40 : ℝ) - k₀‖ * t ^ 40 = ‖ζ - K₀‖ := fun ζ => by
    have heq : ζ - K₀ = (ζ / (t ^ 40 : ℝ) - k₀) * (t ^ 40 : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hl.ne'), hK₀, mul_comm k₀]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have h33 : ∀ ζ : ℂ, ‖ζ - K₀‖ < R → ‖ζ‖ < t ^ 33 := by
    intro ζ hζ
    have h1 := norm_le_norm_add_norm_sub' ζ K₀
    rw [hK₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, ← hK₀] at h1
    have h7 : t ^ 7 ≤ t := pow_le_of_le_one ht.le ht1.le (by norm_num)
    calc ‖ζ‖ ≤ t ^ 40 * (‖k₀‖ + 1) := by nlinarith [hεt, min_le_right ε (1 : ℝ)]
      _ = t ^ 33 * (t ^ 7 * (‖k₀‖ + 1)) := by ring
      _ < t ^ 33 * 1 := by gcongr; nlinarith [norm_nonneg k₀]
      _ = t ^ 33 := mul_one _
  set U : Set P.D.Surface := (S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' ball K₀ R
  have hsmallU : ∀ p ∈ U, ‖S.coord.coord 0 p‖ < t ^ 33 := fun p hp =>
    h33 _ (mem_ball_iff_norm.1 hp.2)
  have ht33 : t ^ 33 < 1 := pow_lt_one₀ ht.le ht1 (by norm_num)
  have hsR : √(t ^ 40 * t * t ^ 40) = t ^ 40 * Real.sqrt t := by
    rw [show t ^ 40 * t * t ^ 40 = (t ^ 40) ^ 2 * t by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hl.le]
  have hts : tsupport g ⊆ closedBall K₀ (t ^ 40 * Real.sqrt t) :=
    closure_minimal (fun ζ hζ => mem_closedBall_iff_norm.2 (le_of_not_gt fun hlt =>
      hζ (hg0 ζ (hsR.le.trans hlt.le)))) isClosed_closedBall
  have hgU : tsupport g ⊆ S.coord.coord 0 '' U := by
    rw [image_inter_preimage, (S.coord.coord 0).image_source_eq_target, inter_eq_right.2]
    · refine hts.trans (closedBall_subset_ball ?_)
      nlinarith [mul_pos hl (Real.sqrt_pos.2 ht)]
    · intro ζ hζ
      rw [S.target, mem_ball_zero_iff]
      linarith [h33 ζ (mem_ball_iff_norm.1 hζ)]
  obtain ⟨ψ, hψ, hψ0, hψU, hψg, hψI⟩ := exists_bump_of_chart (S.coord.coord_mem 0)
    ((S.coord.coord 0).isOpen_inter_preimage isOpen_ball) inter_subset_left hg
    (fun ζ => (hg01 ζ).1) ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) hts)
    hgU
  have hK : closedBall K₀ (t ^ 40 * t) ⊆ (S.coord.coord 0).target := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := hgU (subset_tsupport g (fun h' => by
      linarith [hg1 ζ (mem_closedBall_iff_norm.1 hζ)]))
    exact (S.coord.coord 0).map_source hp.1
  have hpl : ∀ {a b : ℕ}, a < b → t ^ b < t ^ a := fun hab =>
    pow_lt_pow_right_of_lt_one₀ ht ht1 hab
  obtain ⟨T, hT, hfr⟩ := hM.exists_times hτ hu hmult hO' (U := U)
    ((S.coord.coord 0).isOpen_inter_preimage isOpen_ball)
    (fun p hp => ⟨hp.1, mem_ball_zero_iff.2 ((hsmallU p hp).trans (hpl (by norm_num)))⟩)
    (fun p hp h' => h'.elim
      (fun h' => by linarith [hsmallU p hp, h'.1, hpl (show 10 < 33 by norm_num)])
      fun h' => by linarith [hsmallU p hp, h'.1, hpl (show 32 < 33 by norm_num)])
    (fun p hp e hpe => by
      refine hmark e ?_
      have h1 := hscale (S.coord.coord 0 p)
      rw [hpe, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')] at h1
      have h2 := mem_ball_iff_norm.1 hp.2
      rw [hpe, ← h1, hR, mul_comm] at h2
      exact (lt_of_mul_lt_mul_left h2 hl.le).trans_le (hεt.le.trans (min_le_left _ _)))
    hψ hψ0 hψU hI0 (hψI.trans hI) hδ hδ₁ hIδ
    ((convex_closedBall K₀ (t ^ 40 * t)).isPreconnected.image _
      ((S.coord.coord 0).continuousOn_symm.mono hK))
    (by
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [hψg _ ((S.coord.coord 0).map_target (hK hζ)), (S.coord.coord 0).right_inv (hK hζ)]
      exact (hg1 ζ (mem_closedBall_iff_norm.1 hζ)).ge)
  refine ⟨T, hT, fun z hz hw p hp hps => le_of_not_gt fun hlt => hfr z hz hw p hp
    ⟨_, mem_closedBall_iff_norm.2 ?_, (S.coord.coord 0).left_inv hps⟩⟩
  rw [← hscale, mul_comm (t ^ 40) t]
  exact mul_le_mul_of_nonneg_right hlt.le hl.le

open Classical in
/-- **Farther from the times** the disc is split and its point inside is in `‖ζ‖ ≤ t ^ 26`. -/
theorem IsFreeNeckModel.mem_target_of_far (hτt : 3 * t ^ 40 < t ^ 26 * τ) {n : ℕ}
    {Z : Fin n → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hband : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ < dist z (Z i)) →
      ∀ p ∈ points (stripForm u z), p ∈ (S.coord.coord 0).source →
        ‖S.coord.coord 0 p‖ ∉ Icc (t ^ 6) t ∧ ‖S.coord.coord 0 p‖ ≠ t ^ 26)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hfar : ∀ i, (4 * (n : ℝ) + 5) * δ < dist z (Z i)) :
    stripForm u z ∈ (Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
        (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord _)).target ∧
      ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
          (isOpen_coordDisc S.coord (t ^ 6))
          (disjoint_coordOuter_coordDisc S.coord _)).symm (stripForm u z)).2 ∈
        points (stripForm u z) ∧
      ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
          (isOpen_coordDisc S.coord (t ^ 6))
          (disjoint_coordOuter_coordDisc S.coord _)).symm (stripForm u z)).2 ∈
        coordDisc S.coord (t ^ 26) := by
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  have h4 : ∀ m, t ^ m < 4 := fun m => (pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)
  have h6t : t ^ 6 ≤ t := pow_le_of_le_one ht.le ht1.le (by norm_num)
  have hcnt : ∀ m : ℕ, m = 6 ∨ m = 26 →
      (points (stripForm u z)).countP (· ∈ coordDisc S.coord (t ^ m)) = 1 := by
    intro m hm
    refine Stab.countP_eq_of_far (StripDisc.continuousOn_stripForm u)
      (isOpen_coordDisc S.coord _)
      (fun s => countP_edge_of_mem_moduliSpace hτ hu (hτt.trans_le (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ht.le ht1.le (by omega)) hτ.1.le)) s)
      (c := Z) (δ := δ) (N := n) (by simp) (fun w hw hwfar p hp hpf => ?_) hz hfar
    obtain ⟨hps, hpn⟩ := mem_circle_of_mem_frontier S.target (h4 m) hpf
    obtain ⟨h1, h2⟩ := hband w hw hwfar p hp hps
    rcases hm with rfl | rfl
    exacts [h1 ⟨hpn.ge, hpn.le.trans h6t⟩, h2 hpn]
  have hfar' : ∀ i, δ < dist z (Z i) := fun i => lt_of_le_of_lt
    (le_mul_of_one_le_left hδ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) (hfar i)
  have hsplit : stripForm u z ∈ (Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
      (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord _)).target := by
    refine (Stab.mem_splitChart_target_iff _ _ _).2
      ⟨fun a ha => ?_, by convert hcnt 6 (Or.inl rfl)⟩
    by_cases had : a ∈ coordDisc S.coord (t ^ 6)
    · exact Or.inr had
    refine Or.inl (mem_coordOuter S.target (h4 6) fun has => ?_)
    have hge : t ^ 6 ≤ ‖S.coord.coord 0 a‖ :=
      le_of_not_gt fun hlt => had ⟨has, mem_ball_zero_iff.2 hlt⟩
    exact hge.lt_of_ne fun he => (hband z hz hfar' a ha has).1 ⟨he.le, he.ge.trans h6t⟩
  set Φ := Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
    (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord _) with hΦ
  obtain ⟨hpo, hpW⟩ := (Stab.mem_splitChart_source _ _ _).1 (Φ.map_target hsplit)
  set q := Φ.symm (stripForm u z) with hq
  have hpts : points (stripForm u z) =
      q.2 ::ₘ (points q.1).map (coordOuter S.coord (t ^ 6)) := by
    rw [← Φ.right_inv hsplit, hΦ, Stab.coe_splitChart, Stab.points_gluePoint]
  refine ⟨hsplit, by rw [hpts]; exact Multiset.mem_cons_self _ _, ?_⟩
  have h26 := hcnt 26 (Or.inr rfl)
  have hrest : ((points q.1).map (coordOuter S.coord (t ^ 6))).countP
      (· ∈ coordDisc S.coord (t ^ 26)) = 0 :=
    Multiset.countP_eq_zero.2 fun a ha had => by
      obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 ha
      exact disjoint_left.1 (disjoint_coordOuter_coordDisc S.coord _)
        ((coordOuter S.coord _).map_source (hpo x' hx')) ⟨had.1,
          ball_subset_ball (pow_le_pow_of_le_one ht.le ht1.le (by norm_num)) had.2⟩
  rw [hpts, Multiset.countP_cons, hrest] at h26
  by_contra hgt
  rw [if_neg hgt] at h26
  omega

omit hM hτ hu

open Classical in
/-- **The squares.**  For small `t` a disc of a model all whose multiplicities are at most `N` is,
farther than `δ` from `5 N` times, split at `‖ζ‖ = t ^ 6`, without a point in `t ^ 6 ≤ ‖ζ‖ ≤ t`,
and its point inside has `‖ζ‖ ≤ t ^ 26` and is at least `t` away from the marks. -/
theorem FreeSetup.exists_band_squares (S : FreeSetup P A J j₀)
    {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)}
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (h : IsFreeScale τ (t ^ 40)) (χ : P.D.Surface → ℝ) (β : ℝ → ℝ)
      (A' : AnalyticData (freePairData S.target S.disjoint h).addPair)
      (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
        (SymmetricProductSpace P.D.Surface (P.D.d + 1))),
      IsFreeNeckModel S τ η O O' t h χ β A' J' →
      ∀ (x y : (freePairData S.target S.disjoint h).addPair.Generator)
        (φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1),
      (∀ p ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper), ∀ n,
        IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ n → n ≤ (N : ℤ)) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
        (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
        (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1 φ,
      ∃ Z : Fin (5 * N) → ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (∀ i, δ < dist z (Z i)) →
        stripForm u z ∈ (Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
          (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord _)).target ∧
        (∀ p ∈ points (stripForm u z), p ∈ (S.coord.coord 0).source →
          ‖S.coord.coord 0 p‖ ∉ Icc (t ^ 6) t) ∧
        ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
            (isOpen_coordDisc S.coord (t ^ 6))
            (disjoint_coordOuter_coordDisc S.coord _)).symm (stripForm u z)).2 ∈
          (S.coord.coord 0).source ∧
        ‖S.coord.coord 0 ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
            (isOpen_coordDisc S.coord (t ^ 6))
            (disjoint_coordOuter_coordDisc S.coord _)).symm (stripForm u z)).2‖ ≤ t ^ 26 ∧
        ∀ m, t ≤ ‖S.coord.coord 0 ((Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
            (isOpen_coordDisc S.coord (t ^ 6))
            (disjoint_coordOuter_coordDisc S.coord _)).symm (stripForm u z)).2 / (t ^ 40 : ℝ) -
              freeMark τ η m‖ := by
  obtain ⟨C₁, hC₁, hann⟩ := exists_annulus_logBump
  obtain ⟨C₀, hC₀, hcirc⟩ := exists_coord_bump (X := P.D.Surface)
  obtain ⟨C₂, hC₂, hdisc⟩ := exists_disc_logBump
  obtain ⟨ε, hε, hmarks⟩ := exists_forms_ne_zero hτ hη
  set δ' : ℝ := min δ 1 / (4 * ((5 * N : ℕ) : ℝ) + 6) with hδ'def
  have hden : 0 < 4 * ((5 * N : ℕ) : ℝ) + 6 := by positivity
  have hN0 : (0 : ℝ) ≤ ((5 * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ'0 : 0 < δ' := div_pos (lt_min hδ one_pos) hden
  have hδ'r : (4 * ((5 * N : ℕ) : ℝ) + 5) * δ' < δ := by
    have := div_mul_cancel₀ (min δ 1) hden.ne'
    rw [← hδ'def] at this
    nlinarith [min_le_left δ (1 : ℝ)]
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ'def, div_le_one hden]
    linarith [min_le_right δ (1 : ℝ)]
  have hlim : Tendsto (fun t : ℝ => 16 * (((P.D.d + 1 : ℕ) : ℝ) * N *
      ((2 * C₁ + 2 * C₀ + C₂) / -Real.log t))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa using ((h1.const_div_atTop (2 * C₁ + 2 * C₀ + C₂)).const_mul
      (((P.D.d + 1 : ℕ) : ℝ) * N)).const_mul 16
  have hτ0 : 0 < τ := hτ.1
  have hcont : ∀ f : ℝ → ℝ, Continuous f → ∀ r, f 0 < r → ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < r :=
    fun f hf r hr => nhdsWithin_le_nhds (hf.continuousAt.eventually_lt_const hr)
  have hM1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ m, t * (‖freeMark τ η m‖ + 1) < 1 :=
    eventually_all.2 fun m => hcont _ (by fun_prop) 1 (by simp)
  filter_upwards [hlim.eventually_lt_const hδ'0, hcont (fun t => 4 * t) (by fun_prop) τ
      (by simpa using hτ0), hM1,
    hcont (fun t => 2 * Real.sqrt t) (by fun_prop) (min ε 1) (by simpa using hε)]
    with t hI ht4 htM htε h χ β A' J' hM x y φ hmult u hu
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have hpl : ∀ {a b : ℕ}, a < b → t ^ b < t ^ a := fun hab =>
    pow_lt_pow_right_of_lt_one₀ ht ht1 hab
  have hlog : 0 < -Real.log t := neg_pos.2 (Real.log_neg ht ht1)
  have hlog_pow : ∀ n : ℕ, Real.log (t ^ n / t ^ (n + 1)) = -Real.log t := fun n => by
    rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero _ ht.ne'), one_div, Real.log_inv]
  set I := (2 * C₁ + 2 * C₀ + C₂) / -Real.log t with hIdef
  have hI0 : 0 ≤ I := by positivity
  have hI₁ : ∀ {a a' b' b : ℝ}, Real.log (a' / a) = -Real.log t →
      Real.log (b / b') = -Real.log t →
      C₁ / Real.log (a' / a) + C₁ / Real.log (b / b') ≤ I := fun h1 h2 => by
    rw [h1, h2, ← add_div, hIdef]
    exact div_le_div_of_nonneg_right (by linarith) hlog.le
  have h13 : 3 * t ^ 13 < τ := by
    linarith [pow_le_of_le_one ht.le ht1.le (show 13 ≠ 0 by norm_num)]
  have hn : ∀ n : ℕ, n ≤ 27 → 3 * t ^ 40 < t ^ n * τ := fun n hn =>
    calc 3 * t ^ 40 = t ^ 27 * (3 * t ^ 13) := by ring
      _ < t ^ 27 * τ := mul_lt_mul_of_pos_left h13 (pow_pos ht 27)
      _ ≤ t ^ n * τ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht1.le hn) hτ0.le
  obtain ⟨g₁, hg₁, hg₁01, hg₁1, hg₁s, hg₁c, hg₁I⟩ := hann 0 (t ^ 7) (t ^ 6) t 1 (pow_pos ht 7)
    (hpl (by norm_num)) (pow_le_of_le_one ht.le ht1.le (by norm_num)) ht1
  obtain ⟨T₁, hT₁, hfr₁⟩ := hM.exists_outer_times hτ hu hmult (hn 7 (by norm_num))
    hg₁ (fun ζ => (hg₁01 ζ).1) hg₁c hg₁s hg₁1 hI0
    (hg₁I.trans (ENNReal.ofReal_le_ofReal (hI₁ (hlog_pow 6) (by rw [one_div, Real.log_inv]))))
    hδ'0 hδ'1 hI
  have h25 : t ^ 25 ≤ 1 := pow_le_one₀ ht.le ht1.le
  obtain ⟨hQ, ψ, hψ, hψ0, hψU, hψQ, hψI⟩ := hcirc S.coord S.target 0 (t ^ 27) (t ^ 26) (t ^ 25)
    (pow_pos ht 27) (hpl (by norm_num)) (hpl (by norm_num))
    (by rw [norm_zero, zero_add]; linarith)
  obtain ⟨T₂, hT₂, hfr₂⟩ := hM.exists_times hτ hu hmult hO'
    ((S.coord.coord 0).isOpen_inter_preimage
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)))
    (fun p hp => ⟨hp.1, mem_ball_zero_iff.2 ((show ‖S.coord.coord 0 p‖ < t ^ 25 by
      simpa using hp.2.2).trans (hpl (by norm_num)))⟩)
    (fun p hp h' => by
      obtain ⟨h1, h2⟩ : t ^ 27 < ‖S.coord.coord 0 p‖ ∧ ‖S.coord.coord 0 p‖ < t ^ 25 := by
        simpa using hp.2
      rcases h' with h' | h'
      · linarith [h'.1, hpl (show 10 < 25 by norm_num)]
      · linarith [h'.2, hpl (show 27 < 28 by norm_num)])
    (fun p hp e he => forms_ne_zero_of_norm hτ h.pos he ((hn 27 le_rfl).trans
      (mul_lt_mul_of_pos_right (by simpa using hp.2.1) hτ0)))
    hψ hψ0 hψU hI0 (hψI.trans (ENNReal.ofReal_le_ofReal (by
      rw [hlog_pow 26, hlog_pow 25, ← add_div, hIdef]
      exact div_le_div_of_nonneg_right (by linarith) hlog.le))) hδ'0 hδ'1 hI hQ hψQ
  have hdiscs : ∀ m, ∃ T : Finset (ℝ × ℝ), T.card ≤ N ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ w ∈ T, δ' < dist z w) →
        ∀ p ∈ points (stripForm u z), p ∈ (S.coord.coord 0).source →
          t ≤ ‖S.coord.coord 0 p / (t ^ 40 : ℝ) - freeMark τ η m‖ := by
    intro m
    obtain ⟨g, hg, hg01, hg1, hg0, hgI⟩ := hdisc ((t ^ 40 : ℝ) * freeMark τ η m) (t ^ 40 * t)
      (t ^ 40) (by positivity) (mul_lt_of_lt_one_right h.pos ht1)
    refine hM.exists_mark_times hτ hu hmult hO' (htM m) htε (hmarks m) hg hg01 hg0 hg1 hI0
      (hgI.trans (ENNReal.ofReal_le_ofReal ?_)) hδ'0 hδ'1 hI
    rw [div_mul_eq_div_div, div_self h.pos.ne', one_div t, Real.log_inv, hIdef]
    exact div_le_div_of_nonneg_right (by linarith) hlog.le
  choose T₃ hT₃ hfr₃ using hdiscs
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin (5 * N) → ℝ × ℝ,
      ∀ w ∈ T₁ ∪ T₂ ∪ Finset.univ.biUnion T₃, ∃ i, Z i = w := by
    refine ⟨fun i => (T₁ ∪ T₂ ∪ Finset.univ.biUnion T₃).toList.getD i.val (0, 0), fun w hw => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hw)
    have hlen : (T₁ ∪ T₂ ∪ Finset.univ.biUnion T₃).toList.length ≤ 5 * N := by
      rw [Finset.length_toList]
      have h1 := Finset.card_union_le (T₁ ∪ T₂) (Finset.univ.biUnion T₃)
      have h2 := Finset.card_union_le T₁ T₂
      have h3 : (Finset.univ.biUnion T₃).card ≤ 3 * N :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ N fun m _ => hT₃ m).trans
          (by simp))
      omega
    exact ⟨⟨j, hj.trans_le hlen⟩, List.getD_eq_getElem _ _ hj⟩
  refine ⟨Z, fun z hz hfar => ?_⟩
  have hmem : ∀ {w}, w ∈ T₁ ∪ T₂ ∪ Finset.univ.biUnion T₃ → ∀ {z : ℝ × ℝ},
      (∀ i, δ' < dist z (Z i)) → δ' < dist z w := fun hw _ hz' => by
    obtain ⟨i, rfl⟩ := hZ _ hw
    exact hz' i
  obtain ⟨hsplit, hq2, hq26⟩ := hM.mem_target_of_far hτ hu (hn 26 (by norm_num)) (Z := Z) hδ'0
    (fun w hw hwfar p hp hps =>
      ⟨hfr₁ w hw (fun w' hw' => hmem (by simp [hw']) hwfar) p hp hps, fun hpn =>
        hfr₂ w hw (fun w' hw' => hmem (by simp [hw']) hwfar) p hp
          ⟨hps, mem_sphere_zero_iff_norm.2 hpn⟩⟩)
    hz (fun i => hδ'r.trans (hfar i))
  have hfar' : ∀ i, δ' < dist z (Z i) := fun i => by
    have := hfar i
    nlinarith
  exact ⟨hsplit, fun p hp hps => hfr₁ z hz (fun w' hw' => hmem (by simp [hw']) hfar') p hp hps,
    hq26.1, (mem_ball_zero_iff.1 hq26.2).le, fun m => hfr₃ m z hz (fun w' hw' => hmem
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _, hw'⟩)) hfar')
      _ hq2 hq26.1⟩

end FloerAnalysis.Link

end
