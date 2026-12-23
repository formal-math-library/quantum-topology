/-
Classes of discs in the bands of a band pair.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPairDifferential
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts

/-!
# Discs in the bands of a band pair

For two choices of crossings and one lens in every band where they differ there is a disc that
goes in each such band from the one corner to the other, out along the core and back along the
graph, on the side of that lens.  It meets neither the other lens nor the outside of the bands.
So values that use one lens in every band and add up to the differences of the choices are the
domain of a class, whatever the number of circles, and the differential of a band pair vanishes
where a path counts as in a nice diagram.

## Main results

* `FloerAnalysis.Isotopy.IsBandPair.exists_isDomain_spread`: the classes.
* `FloerAnalysis.Isotopy.IsBandPair.hatDifferential_eq_zero`: the differential.
-/

open Set Function Metric HeegaardFloer Manifold3
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

/-- On the unit circle the cosine of the arcsine of the imaginary part is the distance from the
imaginary axis. -/
theorem cos_arcsin_im {z : ℂ} (hz : ‖z‖ = 1) : Real.cos (Real.arcsin z.im) = |z.re| := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  rw [Real.cos_arcsin, show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq_eq_abs]

/-- **Classes in the bands.**  Values on one lens in every band that add up to the difference of
two choices of crossings are the domain of a class of their generators. -/
theorem IsBandPair.exists_isDomain_spread {D : PointedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : IsBandPair D G) {R : PairRealisation D}
    (hR : ∀ c, (R.table.crossing c : D.Surface) = G c.1 (cornerAngle c.2, 0) ∧
      R.table.region c = bandLenses (G c.1) c.2)
    (x y : Fin D.d → Bool) {v : Fin D.d × Bool → ℤ}
    (hv : ∀ i, pairValue v i = choiceDiff x y i)
    (hone : ∀ i, v (i, true) = 0 ∨ v (i, false) = 0) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (R.generator x).1 (R.generator y).1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread v) := by
  classical
  -- the lens used in each band and the direction along it
  set s : Fin D.d → ℝ := fun k => if v (k, false) = 0 then 1 else -1 with hsdef
  set e : Fin D.d → ℝ := fun k => if x k then 1 else -1 with hedef
  have hs : ∀ k, s k = 1 ∨ s k = -1 := fun k => by simp only [hsdef]; split_ifs <;> simp
  set θ : Fin D.d → ℂ → ℝ := fun k z => if x k = y k then cornerAngle (x k)
    else s k * (π / 2 + e k * Real.arcsin z.im) with hθdef
  set t : Fin D.d → ℂ → ℝ := fun k z => if x k = y k then 0 else s k * (max (-z.re) 0 / 4)
    with htdef
  set P : ℂ → Fin D.d → D.Surface := fun z k => G k (θ k z, t k z) with hPdef
  have ht1 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, |t k z| < 1 := fun z hz k => by
    have h0 : max (-z.re) 0 ≤ 1 := max_le
      ((neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)))
      zero_le_one
    have h1 : 0 ≤ max (-z.re) 0 := le_max_right _ _
    simp only [htdef]
    split_ifs
    · simp
    · rcases hs k with hk | hk <;> rw [hk, abs_lt] <;> constructor <;> linarith
  have hθc : ∀ k, Continuous (θ k) := fun k => by
    simp only [hθdef]
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (continuous_const.add
        (continuous_const.mul (Real.continuous_arcsin.comp Complex.continuous_im)))
  have htc : ∀ k, Continuous (t k) := fun k => by
    simp only [htdef]
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul ((Complex.continuous_re.neg.max continuous_const).div_const 4)
  have hPc : Continuous fun z => SymmetricProductSpace.mk (P z) :=
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun k =>
      (h.bands.isBand k).contMDiff.continuous.comp ((hθc k).prodMk (htc k)))
  set u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    ⟨fun z => SymmetricProductSpace.mk (P z), hPc.comp continuous_subtype_val⟩
  have hend : ∀ k (b : Bool) (a : ℝ), a = (if b then 0 else s k * π) →
      G k (a, 0) = R.table.crossing (k, b) := fun k b a ha => by
    rw [(hR (k, b)).1, ha]
    cases b
    · rcases hs k with hk | hk <;> simp only [hk, Bool.false_eq_true, if_false, cornerAngle]
      · rw [one_mul]
      · rw [show (-1 : ℝ) * π = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          (h.bands.isBand k).periodic_int]
    · rfl
  have hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator x).1 (R.generator y).1 u := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z _ hre => ⟨P z, fun k => ?_, rfl⟩,
      fun z hn hre => ⟨P z, fun k => ?_, rfl⟩⟩
    · change SymmetricProductSpace.mk (P z) = SymmetricProductSpace.mk (R.tuple x)
      refine congrArg _ (funext fun k => ?_)
      simp only [hPdef, hθdef, htdef, hz, PairRealisation.tuple]
      split_ifs with hxy
      · exact ((hR (k, x k)).1).symm
      · rw [show s k * (max (-(-Complex.I).re) 0 / 4) = 0 by simp]
        refine hend k (x k) _ ?_
        simp only [hedef, Complex.neg_im, Complex.I_im, Real.arcsin_neg, Real.arcsin_one]
        cases x k <;> simp
    · change SymmetricProductSpace.mk (P z) = SymmetricProductSpace.mk (R.tuple y)
      refine congrArg _ (funext fun k => ?_)
      simp only [hPdef, hθdef, htdef, hz, PairRealisation.tuple]
      split_ifs with hxy
      · rw [← hxy]
        exact ((hR (k, x k)).1).symm
      · rw [show s k * (max (-Complex.I.re) 0 / 4) = 0 by simp]
        refine hend k (y k) _ ?_
        simp only [hedef, Complex.I_im, Real.arcsin_one]
        cases hx : x k <;> cases hy : y k <;> simp [hx, hy] at hxy ⊢
    · simp only [hPdef]
      rw [comp_apply, h.lower, show t k (z : ℂ) = 0 by
        simp only [htdef, max_eq_right (neg_nonpos.2 hre), zero_div, mul_zero, ite_self]]
      exact mem_range_self (f := fun u => G k (u, 0)) (θ k (z : ℂ))
    · simp only [hPdef]
      rw [comp_apply, h.upper, show t k (z : ℂ) = lensHeight (θ k (z : ℂ)) by
        simp only [htdef, hθdef]
        split_ifs with hxy
        · cases x k <;> simp [cornerAngle, lensHeight]
        · have hsin : Real.sin (s k * (π / 2 + e k * Real.arcsin (z : ℂ).im)) =
              s k * |(z : ℂ).re| := by
            rcases hs k with hk | hk <;> simp only [hedef] <;> cases x k <;>
              simp [hk, Real.sin_add, cos_arcsin_im hn]
          rw [lensHeight, hsin, max_eq_left (neg_nonneg.2 hre), abs_of_nonpos hre]
          ring]
      exact mem_range_self (f := fun u => G k (u, lensHeight u)) (θ k (z : ℂ))
  -- the domain
  obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (R.generator x).1 (R.generator y).1)
  have hzero : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, P z k ≠ p) → f p = 0 := fun p hp hne => by
    refine ((hf p hp 0).1 ⟨u, hu, rfl, ∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩).symm
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro q hq k hk
    have hval : SymmetricProductSpace.mk (P z) = diskExtension u z := by
      rw [diskExtension, dif_pos hz]
      rfl
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hval.trans hq.symm)
    exact hne z hz (σ k) ((congrFun hσ k).symm.trans hk)
  have hfw : ∀ m, f (D.w m) = 0 := fun m =>
    hzero _ (D.w_notMem m) fun z hz k he => h.bands.notMem k _ (ht1 z hz k) ⟨m, he.symm⟩
  have hconst : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ w ∈ connectedComponentIn
          (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, f w = f z :=
    fun z hz w hw => hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) hz hw
  have heq := R.table.eqOn_spread hconst (forall_mem_range.2 hfw)
  set v' := fun n => regionValue f (R.table.region n)
  have hfv : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩)
      (R.table.spread v') := fun p hp n => by
    rw [← heq hp]; exact hf p hp n
  have hsum := (R.hasCorners_spread_iff v' x y).1
    (hfv.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
  -- the other lens is not met
  have hlens : ∀ i b, (x i = y i ∨ s i = if b then -1 else 1) → v' (i, b) = 0 := fun i b hb => by
    obtain ⟨q, hqmem, hq1, hq2⟩ : ∃ q : ℝ × ℝ, G i q ∈ bandLenses (G i) b ∧ |q.2| < 1 ∧
        q.2 = if b then 1 / 8 else -(1 / 8) := by
      have hm : ((π / 2, 1 / 8) : ℝ × ℝ) ∈ lensModel :=
        ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by norm_num,
          by norm_num [lensHeight]⟩
      cases b
      · exact ⟨(π / 2 + π, -(1 / 8)), ⟨_, hm, rfl⟩, by norm_num, rfl⟩
      · exact ⟨(π / 2, 1 / 8), ⟨_, hm, rfl⟩, by norm_num, rfl⟩
    have hp : G i q ∈ R.table.region (i, b) := by rw [(hR (i, b)).2]; exact hqmem
    have hpo := RegionTable.mem_offCurves (R.table.region_mem (i, b)) hp
    rw [← R.table.spread_apply v' hp, ← heq hpo]
    refine hzero _ hpo fun z hz k he => ?_
    obtain rfl := h.bands.eq_of_apply_eq k i _ q (ht1 z hz k) hq1 he
    have h2 := ((h.bands.isBand k).injective _ q (ht1 z hz k) hq1 he).1
    have h0 : 0 ≤ max (-z.re) 0 := le_max_right _ _
    simp only [htdef, hq2] at h2
    rcases hb with hb | hb
    · rw [if_pos hb] at h2
      cases b <;> norm_num at h2
    · cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb h2 <;>
        (rw [hb] at h2; split_ifs at h2 <;> linarith)
  refine ⟨Quot.mk _ ⟨u, hu⟩, ?_⟩
  suffices hvv : v' = v from hvv ▸ hfv
  funext ⟨i, b⟩
  have h1 := hsum i
  rw [← hv i, pairValue, pairValue] at h1
  by_cases hxy : x i = y i
  · have h2 := hv i
    rw [hlens i b (Or.inl hxy)]
    rw [pairValue, choiceDiff, hxy, sub_self] at h2
    rcases hone i with h3 | h3 <;> cases b <;> linarith
  · by_cases hf0 : v (i, false) = 0
    · have h3 := hlens i false (Or.inr (by simp [hsdef, hf0]))
      cases b <;> linarith
    · have h3 := hlens i true (Or.inr (by simp [hsdef, hf0]))
      have h4 := (hone i).resolve_right hf0
      cases b <;> linarith

/-- **The differential of a band pair vanishes** at a path that counts as in a nice diagram. -/
theorem IsBandPair.hatDifferential_eq_zero {D : PointedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : IsBandPair D G)
    (hpolygon : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hcounts : ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ = ∅)) :
    D.hatDifferential J = 0 := by
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  refine LensTable.hatDifferential_eq_zero (T := R.table) (e := id) injective_id R.quarter_eq
    (fun c hc => absurd ⟨c, rfl⟩ hc)
    (fun x y φ => ⟨TR.existsUnique_isMaslovIndex φ,
      fun _ _ hμ hf => D.maslovIndex_eq_measures x y hμ hf⟩)
    (fun _ x y v hv hK => ?_) hpolygon hcounts
  obtain ⟨x, rfl⟩ := R.bijective_generator.surjective x
  obtain ⟨y, rfl⟩ := R.bijective_generator.surjective y
  have hsum := (R.hasCorners_spread_iff v x y).1 hK
  refine h.exists_isDomain_spread hR x y hsum fun i => ?_
  have h1 := hsum i
  have h2 := hv (i, true)
  have h3 := hv (i, false)
  rw [pairValue, choiceDiff] at h1
  split_ifs at h1 <;> omega

end FloerAnalysis.Isotopy
