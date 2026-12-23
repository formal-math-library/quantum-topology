/-
The sign tests of a small translate, read on short segments across the bands.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FloerAnalysis.HS.TranslateTriangles
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates

/-!
# The signs of a domain across a thin band

Let `b` be the cores of disjoint bands and `c` graphs in the bands, nearly `b`.  A segment
`{φ} × [-τ₀, τ₀]` across a band meets `b` and `c` once each.  A non-negative function, constant on
the regions and zero at the ends of the segment, takes one value between, so its jumps along `b`
and `c` have opposite signs there, decided by the orientation of the band and the sign of the
graph.  Where the graph changes its sign this is the test of the uniqueness of small triangles.

## Main results

* `FloerAnalysis.HS.exists_oriented_box`: a box of one orientation off a closed set.
* `FloerAnalysis.HS.hasSignTest_translate`: the sign tests of the cores and of the graphs.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The orientation of band coordinates read in the chart at `x₀`. -/
def bandArea (G : ℝ × ℝ → S) (x₀ : S) (p : ℝ × ℝ) : ℝ :=
  signedArea (fderiv ℝ (fun r => chartAt ℂ x₀ (G r)) p (1, 0))
    (fderiv ℝ (fun r => chartAt ℂ x₀ (G r)) p (0, 1))

/-- Band coordinates read in a chart are smooth. -/
theorem contDiffAt_chart_band {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {x₀ : S} {p : ℝ × ℝ}
    (hp : G p ∈ (chartAt ℂ x₀).source) :
    ContDiffAt ℝ 1 (fun r => chartAt ℂ x₀ (G r)) p :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
    (IsManifold.chart_mem_maximalAtlas x₀) hp).comp p ((hG.contMDiff.of_le (by simp)) p))

/-- **An oriented box.**  Near a point of the core off a closed set the band is off that set and
has one orientation. -/
theorem exists_oriented_box {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {A : Set S}
    (hA : IsClosed A) {φ₀ : ℝ} (h0 : G (φ₀, 0) ∉ A) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ p : ℝ × ℝ, |p.1 - φ₀| ≤ δ → |p.2| ≤ δ →
      G p ∉ A ∧ G p ∈ (chartAt ℂ (G (φ₀, 0))).source ∧
      0 < bandArea G (G (φ₀, 0)) p * bandArea G (G (φ₀, 0)) (φ₀, 0) := by
  set x₀ := G (φ₀, 0)
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ x₀ (G r)
  have hsrc : ∀ᶠ p in 𝓝 (φ₀, (0 : ℝ)), G p ∈ (chartAt ℂ x₀).source :=
    hG.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀))
  have hne : bandArea G x₀ (φ₀, 0) ≠ 0 := by
    have he : fderiv ℝ Γ (φ₀, 0) = Isotopy.bandDeriv G (φ₀, 0) := by
      rw [Isotopy.bandDeriv, (hG.contMDiff.mdifferentiableAt (by simp)).mfderiv]
      simp [Γ, x₀, mfld_simps, Function.comp_def]
      rfl
    rw [bandArea, he]
    exact Isotopy.signedArea_unit_ne_zero (hG.bandDeriv_injective (by simp))
  have hcont : ContinuousAt (bandArea G x₀) (φ₀, 0) := by
    have h := (contDiffAt_chart_band hG (mem_chart_source ℂ x₀)).continuousAt_fderiv one_ne_zero
    unfold bandArea signedArea
    fun_prop
  have hev : ∀ᶠ p in 𝓝 (φ₀, (0 : ℝ)), G p ∉ A ∧ G p ∈ (chartAt ℂ x₀).source ∧
      0 < bandArea G x₀ p * bandArea G x₀ (φ₀, 0) :=
    Filter.Eventually.and
      (hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (hA.isOpen_compl.mem_nhds h0))
      (hsrc.and ((hcont.mul continuousAt_const).eventually
        (lt_mem_nhds (mul_self_pos.2 hne))))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, fun p h1 h2 => hδ' ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt (h1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
    (h2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))

/-- Across a graph in a band the difference of the values is the jump, signed by the orientation
of the band. -/
theorem sub_eq_of_band_segment {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {x₀ : S} {C : Set S}
    (hC : IsClosed C) {f : S → ℤ} (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u)
    {c : Circle → S} (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {φ : ℝ} {h : ℝ → ℝ} (hh : DifferentiableAt ℝ h φ)
    (hcG : ∀ s, c (Circle.exp s) = G (s, h s)) {n : ℤ} (hn : HasJump f c φ n) {C' : Set S}
    (hC' : IsClosed C') (hCC' : C ⊆ range c ∪ C') (hnot : G (φ, h φ) ∉ C')
    (hsrc : G (φ, h φ) ∈ (chartAt ℂ x₀).source) {r : ℝ} (hr : 0 < r)
    (hoff : ∀ t ∈ Icc (-r) r, t ≠ 0 → G (φ, h φ + t) ∉ C) :
    (0 < bandArea G x₀ (φ, h φ) → f (G (φ, h φ + r)) - f (G (φ, h φ - r)) = n) ∧
      (bandArea G x₀ (φ, h φ) < 0 → f (G (φ, h φ + r)) - f (G (φ, h φ - r)) = -n) := by
  set Γ : ℝ × ℝ → ℂ := fun p => chartAt ℂ x₀ (G p)
  set D := fderiv ℝ Γ (φ, h φ)
  have hD : HasFDerivAt Γ D (φ, h φ) :=
    ((contDiffAt_chart_band hG hsrc).differentiableAt one_ne_zero).hasFDerivAt
  have hsrc' : c (Circle.exp φ) ∈ (chartAt ℂ x₀).source := by rwa [hcG]
  have hvel : coordVelocity c x₀ (Circle.exp φ) = D (1, deriv h φ) := by
    refine (hasDerivAt_coordVelocity hc hsrc').unique ?_
    simp only [hcG]
    exact hD.comp_hasDerivAt φ ((hasDerivAt_id φ).prodMk hh.hasDerivAt)
  have hσ : HasDerivAt (fun t : ℝ => chartAt ℂ x₀ (G (φ, h φ + t))) (D (0, 1)) 0 :=
    hD.comp_hasDerivAt_of_eq (f := fun t : ℝ => (φ, h φ + t)) 0
      ((hasDerivAt_const (0 : ℝ) φ).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (h φ))) (by simp)
  have him : (conj (coordVelocity c x₀ (Circle.exp φ)) * D (0, 1)).im =
      bandArea G x₀ (φ, h φ) := by
    have := Isotopy.signedArea_map D (1, deriv h φ) (0, 1)
    rw [mul_zero, sub_zero, mul_one, one_mul] at this
    rw [hvel]
    unfold bandArea
    rw [← this]
    simp [signedArea, Complex.mul_im]
    ring
  have hnot' : c (Circle.exp φ) ∉ C' := by rwa [hcG]
  have hloc : ∀ᶠ y in 𝓝 (c (Circle.exp φ)), y ∈ C → y ∈ range c := by
    filter_upwards [hC'.isOpen_compl.mem_nhds hnot'] with y hy hyC
    exact (hCC' hyC).resolve_right hy
  have key := sub_eq_of_crossing_path hC hf hinj hc hv hn hloc hsrc' hr
    (σ := fun t => G (φ, h φ + t))
    (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn
    (by simp [hcG]) hoff hσ
  rw [him] at key
  simpa only [← sub_eq_add_neg] using key

variable {d : ℕ} {a b c : Fin d → Circle → S}

omit [RiemannSurface S] in
/-- An angle that meets no turn of an interval is not counted by it. -/
theorem windowCount_eq_zero_of_forall {θ₁ θ₂ t : ℝ} (h : θ₁ ≤ θ₂)
    (hne : ∀ x ∈ Icc θ₁ θ₂, Circle.exp x ≠ Circle.exp t) :
    windowCount θ₁ θ₂ t = 0 ∧ windowCount θ₂ θ₁ t = 0 := by
  have hmod := toIcoMod_mem_Ico Real.two_pi_pos θ₁ t
  have he : Circle.exp (toIcoMod Real.two_pi_pos θ₁ t) = Circle.exp t :=
    Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos θ₁ t, by
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring⟩
  have h0 := windowCount_eq_zero h (x := toIcoMod Real.two_pi_pos θ₁ t)
    ⟨le_of_not_gt fun hlt => hne _ ⟨hmod.1, hlt.le⟩ he, hmod.2⟩
  rw [windowCount_eq_of_exp_eq he] at h0
  refine ⟨h0, ?_⟩
  rw [windowCount] at h0 ⊢
  linarith

/-- **The sign tests of a small translate.**  The band `i` has about `(φ₀ i, 0)` a box of width
`η i` and height `τ₀` off `a` and of one orientation, whose corners are far points.  If the
graphs are lower than half the box and change sign from `φ₀ i - η i` to `φ₀ i + η i`, and the
points `P` keep away from that arc, then the cores and the graphs have their tests. -/
theorem hasSignTest_translate (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, Isotopy.IsBand (G i))
    (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0))
    (hGd : ∀ i j (p r : ℝ × ℝ), |p.2| < 1 → |r.2| < 1 → G i p = G j r → i = j)
    {h : Fin d → ℝ → ℝ} (hdiff : ∀ i, Differentiable ℝ (h i))
    (hper : ∀ i, Periodic (h i) (2 * π)) (hGc : ∀ i s, c i (Circle.exp s) = G i (s, h i s))
    {φ₀ η : Fin d → ℝ} {τ₀ : ℝ} (hη : ∀ i, 0 ≤ η i) (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (hbox : ∀ i (p : ℝ × ℝ), |p.1 - φ₀ i| ≤ η i → |p.2| ≤ τ₀ →
      G i p ∉ circleSet a ∧ G i p ∈ (chartAt ℂ (G i (φ₀ i, 0))).source ∧
        0 < bandArea (G i) (G i (φ₀ i, 0)) p * bandArea (G i) (G i (φ₀ i, 0)) (φ₀ i, 0))
    {Q P : Set S}
    (hQ : ∀ i, ∀ φ ∈ ({φ₀ i - η i, φ₀ i + η i} : Set ℝ),
      G i (φ, -τ₀) ∈ Q ∧ G i (φ, τ₀) ∈ Q)
    (hh : ∀ i s, |h i s| < τ₀ / 2) (hsign : ∀ i, h i (φ₀ i - η i) * h i (φ₀ i + η i) < 0)
    (hP : ∀ i, ∀ s ∈ Icc (φ₀ i - η i) (φ₀ i + η i), G i (s, 0) ∉ P ∧ G i (s, h i s) ∉ P) :
    HasSignTest b (circleSet a ∪ circleSet c)
        ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) Q P ∧
      HasSignTest c (circleSet a ∪ circleSet b)
        ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) Q P := by
  set Cs := circleSet a ∪ circleSet b ∪ circleSet c with hCs
  set T := (univ \ (circleSet a ∪ circleSet b)) \ circleSet c with hT
  have hTC : T = Csᶜ := by
    ext u
    simp [hT, hCs, not_or]
  have hclosed : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → IsClosed (circleSet c') :=
    fun hc' => isClosed_iUnion_of_finite fun k => (isCompact_range (hc'.continuous k)).isClosed
  have hCsc : IsClosed Cs := ((hclosed ha).union (hclosed hb)).union (hclosed hc)
  have hh1 : ∀ i s, |h i s| < 1 := fun i s => by linarith [hh i s, hτ₀.2, hτ₀.1]
  -- where a segment meets the cores and the graphs
  have hmeet : ∀ i φ t, |φ - φ₀ i| ≤ η i → |t| ≤ τ₀ →
      G i (φ, t) ∉ circleSet a ∧
      (∀ j, G i (φ, t) ∈ range (b j) → j = i ∧ t = 0) ∧
      ∀ j, G i (φ, t) ∈ range (c j) → j = i ∧ t = h i φ := by
    intro i φ t hφ ht
    have ht1 : |t| < 1 := ht.trans_lt hτ₀.2
    refine ⟨(hbox i (φ, t) hφ ht).1, ?_, ?_⟩
    · rintro j ⟨w, hw⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      rw [hGb] at hw
      obtain rfl := hGd j i _ (φ, t) (by simp) ht1 hw
      exact ⟨rfl, ((hG _).injective _ (φ, t) (by simp) ht1 hw).1.symm⟩
    · rintro j ⟨w, hw⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      rw [hGc] at hw
      obtain rfl := hGd j i _ (φ, t) (hh1 j s) ht1 hw
      obtain ⟨h2, k, hk⟩ := (hG _).injective _ (φ, t) (hh1 _ s) ht1 hw
      refine ⟨rfl, ?_⟩
      change h _ s = t at h2
      change s - φ = k * (2 * π) at hk
      rw [← h2, show φ = s - k * (2 * π) by linarith, (hper _).sub_int_mul_eq k]
  have hoff : ∀ i φ t, |φ - φ₀ i| ≤ η i → |t| ≤ τ₀ → t ≠ 0 → t ≠ h i φ → G i (φ, t) ∉ Cs := by
    intro i φ t hφ ht h0 hne hmem
    obtain ⟨hA, hB, hC⟩ := hmeet i φ t hφ ht
    rcases hmem with (hm | hm) | hm
    · exact hA hm
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact h0 (hB j hj).2
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact hne (hC j hj).2
  -- the ends of the intervals
  have hends : ∀ i, ∀ φ ∈ ({φ₀ i - η i, φ₀ i + η i} : Set ℝ), |φ - φ₀ i| ≤ η i ∧ h i φ ≠ 0 := by
    rintro i φ (rfl | rfl)
    · exact ⟨by rw [abs_le]; constructor <;> linarith [hη i], left_ne_zero_of_mul (hsign i).ne⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith [hη i], right_ne_zero_of_mul (hsign i).ne⟩
  have hnb : ∀ i, ∀ φ ∈ ({φ₀ i - η i, φ₀ i + η i} : Set ℝ),
      b i (Circle.exp φ) ∉ circleSet a ∪ circleSet c ∧
        c i (Circle.exp φ) ∉ circleSet a ∪ circleSet b := by
    intro i φ hφ
    obtain ⟨hd, hne⟩ := hends i φ hφ
    rw [hGb, hGc]
    constructor
    · rintro (hm | hm)
      · exact (hmeet i φ 0 hd (by simpa using hτ₀.1.le)).1 hm
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact hne ((hmeet i φ 0 hd (by simpa using hτ₀.1.le)).2.2 j hj).2.symm
    · have hle : |h i φ| ≤ τ₀ := by linarith [hh i φ, hτ₀.1]
      rintro (hm | hm)
      · exact (hmeet i φ _ hd hle).1 hm
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact hne ((hmeet i φ _ hd hle).2.1 j hj).2
  -- the sign of a jump of the core and of the graph at an end
  have key : ∀ i, ∀ φ ∈ ({φ₀ i - η i, φ₀ i + η i} : Set ℝ), ∀ f : S → ℤ,
      (∀ u ∈ T, ∀ u' ∈ connectedComponentIn T u, f u' = f u) → (∀ u ∈ T, 0 ≤ f u) →
      (∀ u ∈ Q, f u = 0) → ∀ n : ℤ,
      (HasJump f (b i) φ n →
        0 ≤ bandArea (G i) (G i (φ₀ i, 0)) (φ₀ i, 0) * h i φ * n) ∧
      (HasJump f (c i) φ n →
        bandArea (G i) (G i (φ₀ i, 0)) (φ₀ i, 0) * h i φ * n ≤ 0) := by
    intro i φ hφ f hconst hnn hfQ n
    obtain ⟨hd, hne⟩ := hends i φ hφ
    rw [hTC] at hconst
    have hseg : ∀ u v, -τ₀ ≤ u → u ≤ v → v ≤ τ₀ →
        (∀ t ∈ Icc u v, t ≠ 0 ∧ t ≠ h i φ) → f (G i (φ, v)) = f (G i (φ, u)) := by
      intro u v hu huv hv hav
      have hpre : IsPreconnected ((fun t => G i (φ, t)) '' Icc u v) :=
        isPreconnected_Icc.image _ ((hG i).contMDiff.continuous.comp (by fun_prop)).continuousOn
      have hsub : (fun t => G i (φ, t)) '' Icc u v ⊆ Csᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        exact hoff i φ t hd (abs_le.2 ⟨hu.trans ht.1, ht.2.trans hv⟩) (hav t ht).1 (hav t ht).2
      exact hconst _ (hsub ⟨u, left_mem_Icc.2 huv, rfl⟩) _
        (hpre.subset_connectedComponentIn ⟨u, left_mem_Icc.2 huv, rfl⟩ hsub
          ⟨v, right_mem_Icc.2 huv, rfl⟩)
    have hl := hfQ _ (hQ i φ hφ).1
    have hu := hfQ _ (hQ i φ hφ).2
    obtain ⟨hh2, hh3⟩ := abs_lt.1 (hh i φ)
    -- the value between
    set v := f (G i (φ, h i φ / 2)) with hv'
    have hv : 0 ≤ v := by
      refine hnn _ ?_
      rw [hTC]
      refine hoff i φ _ hd (abs_le.2 ⟨by linarith, by linarith⟩) (div_ne_zero hne two_ne_zero) ?_
      intro he
      exact hne (by linarith)
    set r := |h i φ| / 2 with hr
    have hrpos : 0 < r := half_pos (abs_pos.2 hne)
    have hr' : r < τ₀ / 4 := by linarith [hh i φ]
    have hCb : Cs ⊆ range (b i) ∪
        (circleSet a ∪ circleSet c ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin d)), range (b j)) := by
      rintro u ((hu | hu) | hu)
      · exact Or.inr (Or.inl (Or.inl hu))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
        by_cases he : j = i
        · exact Or.inl (he ▸ hj)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, he, hj⟩))
      · exact Or.inr (Or.inl (Or.inr hu))
    have hCc : Cs ⊆ range (c i) ∪
        (circleSet a ∪ circleSet b ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin d)), range (c j)) := by
      rintro u (hu | hu)
      · exact Or.inr (Or.inl hu)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
        by_cases he : j = i
        · exact Or.inl (he ▸ hj)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, he, hj⟩))
    have hcl : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' →
        IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin d)), range (c' j)) := fun hc' =>
      (toFinite _).isClosed_biUnion fun j _ => (isCompact_range (hc'.continuous j)).isClosed
    constructor
    · intro hn
      have hbox0 := hbox i (φ, 0) hd (by simpa using hτ₀.1.le)
      have hnot : G i (φ, 0) ∉
          circleSet a ∪ circleSet c ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin d)), range (b j) := by
        rintro (hm | hm)
        · exact (hnb i φ hφ).1 (by rwa [hGb])
        · obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hm
          exact hji ((hmeet i φ 0 hd (by simpa using hτ₀.1.le)).2.1 j hj).1
      have hoff' : ∀ t ∈ Icc (-r) r, t ≠ 0 → G i (φ, (fun _ : ℝ => (0 : ℝ)) φ + t) ∉ Cs := by
        intro t ht ht0
        rw [zero_add]
        refine hoff i φ t hd (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht0 fun he => ?_
        have := abs_le.2 ht
        rw [he] at this
        linarith
      obtain ⟨hpos, hneg⟩ := sub_eq_of_band_segment (hG i) hCsc hconst (hb.injective i)
        (hb.contMDiff i) (hb.velocity_ne_zero i) (h := fun _ => 0) (differentiableAt_const _)
        (hGb i) hn (((hclosed ha).union (hclosed hc)).union (hcl hb)) hCb hnot hbox0.2.1
        hrpos hoff'
      simp only [zero_add, zero_sub] at hpos hneg
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have e1 : f (G i (φ, r)) = 0 := (hseg r τ₀ (by linarith) (by linarith) le_rfl fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.1]⟩).symm.trans hu
        have e2 : -r = h i φ / 2 := by rw [hr, abs_of_neg hlt]; ring
        rw [e1, e2, ← hv', zero_sub] at hpos hneg
        rcases mul_pos_iff.1 hbox0.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h2.le hlt.le) ?_
          exact_mod_cast (by linarith [hpos h1] : n ≤ 0)
        · refine mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h2.le hlt.le) ?_
          exact_mod_cast (by linarith [hneg h1] : 0 ≤ n)
      · have e1 : f (G i (φ, -r)) = 0 := (hseg (-τ₀) (-r) le_rfl (by linarith) (by linarith)
          fun t ht => ⟨by linarith [ht.2], by linarith [ht.2]⟩).trans hl
        have e2 : r = h i φ / 2 := by rw [hr, abs_of_pos hgt]
        rw [e1, sub_zero, e2, ← hv'] at hpos hneg
        rcases mul_pos_iff.1 hbox0.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine mul_nonneg (mul_nonneg h2.le hgt.le) ?_
          exact_mod_cast (by linarith [hpos h1] : 0 ≤ n)
        · refine mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h2.le hgt.le) ?_
          exact_mod_cast (by linarith [hneg h1] : n ≤ 0)
    · intro hn
      have hle : |h i φ| ≤ τ₀ := by linarith [hh i φ, hτ₀.1]
      have hbox1 := hbox i (φ, h i φ) hd hle
      have hnot : G i (φ, h i φ) ∉
          circleSet a ∪ circleSet b ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin d)), range (c j) := by
        rintro (hm | hm)
        · exact (hnb i φ hφ).2 (by rwa [hGc])
        · obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hm
          exact hji ((hmeet i φ _ hd hle).2.2 j hj).1
      have hoff' : ∀ t ∈ Icc (-r) r, t ≠ 0 → G i (φ, h i φ + t) ∉ Cs := by
        intro t ht ht0
        refine hoff i φ _ hd (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun he => ?_)
          fun he => ht0 (by linarith)
        have := abs_le.2 ht
        rw [show t = -h i φ by linarith, abs_neg] at this
        linarith
      obtain ⟨hpos, hneg⟩ := sub_eq_of_band_segment (hG i) hCsc hconst (hc.injective i)
        (hc.contMDiff i) (hc.velocity_ne_zero i) (hdiff i φ) (hGc i) hn
        (((hclosed ha).union (hclosed hb)).union (hcl hc)) hCc hnot hbox1.2.1 hrpos hoff'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have e2 : h i φ + r = h i φ / 2 := by rw [hr, abs_of_neg hlt]; ring
        have e1 : f (G i (φ, h i φ - r)) = 0 := (hseg (-τ₀) _ le_rfl (by linarith) (by linarith)
          fun t ht => ⟨by linarith [ht.2], by linarith [ht.2]⟩).trans hl
        rw [e1, sub_zero, e2, ← hv'] at hpos hneg
        rcases mul_pos_iff.1 hbox1.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le hlt.le) ?_
          exact_mod_cast (by linarith [hpos h1] : 0 ≤ n)
        · refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h2.le hlt.le) ?_
          exact_mod_cast (by linarith [hneg h1] : n ≤ 0)
      · have e2 : h i φ - r = h i φ / 2 := by rw [hr, abs_of_pos hgt]; ring
        have e1 : f (G i (φ, h i φ + r)) = 0 := (hseg _ τ₀ (by linarith) (by linarith) le_rfl
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.1]⟩).symm.trans hu
        rw [e1, e2, ← hv', zero_sub] at hpos hneg
        rcases mul_pos_iff.1 hbox1.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h2.le hgt.le) ?_
          exact_mod_cast (by linarith [hpos h1] : n ≤ 0)
        · refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h2.le hgt.le) ?_
          exact_mod_cast (by linarith [hneg h1] : 0 ≤ n)
  -- the two angles
  have hord : ∀ i, ∃ α β, α ∈ ({φ₀ i - η i, φ₀ i + η i} : Set ℝ) ∧
      β ∈ ({φ₀ i - η i, φ₀ i + η i} : Set ℝ) ∧
      0 < bandArea (G i) (G i (φ₀ i, 0)) (φ₀ i, 0) * h i α ∧
      bandArea (G i) (G i (φ₀ i, 0)) (φ₀ i, 0) * h i β < 0 ∧
      ∀ t, (∀ x ∈ Icc (φ₀ i - η i) (φ₀ i + η i), Circle.exp x ≠ Circle.exp t) →
        windowCount α β t = 0 ∧ windowCount β α t = 0 := by
    intro i
    set σ := bandArea (G i) (G i (φ₀ i, 0)) (φ₀ i, 0)
    have hσ : σ ≠ 0 := right_ne_zero_of_mul
      (hbox i (φ₀ i, 0) (by simpa using hη i) (by simpa using hτ₀.1.le)).2.2.ne'
    have hle : φ₀ i - η i ≤ φ₀ i + η i := by linarith [hη i]
    have hprod : σ * h i (φ₀ i - η i) * (σ * h i (φ₀ i + η i)) < 0 := by
      rw [mul_mul_mul_comm]
      exact mul_neg_of_pos_of_neg (mul_self_pos.2 hσ) (hsign i)
    rcases mul_neg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, Or.inl rfl, Or.inr rfl, h1, h2,
        fun t ht => windowCount_eq_zero_of_forall hle ht⟩
    · exact ⟨_, _, Or.inr rfl, Or.inl rfl, h2, h1,
        fun t ht => (windowCount_eq_zero_of_forall hle ht).symm⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨α, β, hα, hβ, hpos, hneg, hwin⟩ := hord i
    refine ⟨α, β, (hnb i α hα).1, (hnb i β hβ).1, fun t ht => (hwin t fun x hx he => ?_).1,
      fun f n₁ n₂ hconst hnn hfQ hn₁ hn₂ => ?_⟩
    · refine (hP i x hx).1 ?_
      rw [← hGb, he]
      exact ht
    · have k₁ := (key i α hα f hconst hnn hfQ n₁).1 hn₁
      have k₂ := (key i β hβ f hconst hnn hfQ n₂).1 hn₂
      exact ⟨by exact_mod_cast (mul_nonneg_iff_of_pos_left hpos).1 k₁,
        by exact_mod_cast nonpos_of_mul_nonneg_right k₂ hneg⟩
  · obtain ⟨α, β, hα, hβ, hpos, hneg, hwin⟩ := hord i
    refine ⟨β, α, (hnb i β hβ).2, (hnb i α hα).2, fun t ht => (hwin t fun x hx he => ?_).2,
      fun f n₁ n₂ hconst hnn hfQ hn₁ hn₂ => ?_⟩
    · refine (hP i x hx).2 ?_
      rw [← hGc, he]
      exact ht
    · have k₁ := (key i β hβ f hconst hnn hfQ n₁).2 hn₁
      have k₂ := (key i α hα f hconst hnn hfQ n₂).2 hn₂
      exact ⟨by exact_mod_cast nonneg_of_mul_nonpos_right k₁ hneg,
        by exact_mod_cast nonpos_of_mul_nonpos_right k₂ hpos⟩

end FloerAnalysis.HS
