/-
The spaces of regular rectangles near one of their points.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClassNear
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliCharts

/-!
# The space of rectangles near a regular one

Near a regular rectangle of index `μ` the rectangles of its class of all heights are the zeros
near one of the equation in the height and the section, so they form a manifold of dimension
`μ + 1`: none is regular for `μ ≤ -2`, and the regular ones are isolated for `μ = -1`.  From
elsewhere this uses that rectangles near one have near sections solving the equation, and that
near zeros of the equation are read by rectangles.

## Main definitions

* `FloerAnalysis.HasBandRectangles`: near zeros are rectangles.

## Main results

* `FloerAnalysis.IsRegularRectangle.index_add_one_nonneg`: the index is at least `-1`.
* `FloerAnalysis.exists_rectangle_chart`: the chart.
* `FloerAnalysis.rectangleModuli_eq_empty_of_index_le`: regular classes of index at most `-2`.
* `FloerAnalysis.discreteTopology_rectangleModuli`: regular classes of index `-1`.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis.CloseMaps
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedDomain rep)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b c e : Fin d → Circle → S)

/-- In every chart family the zeros of the equation near the section of a rectangle of a nearby
height are sections of rectangles. -/
def HasBandRectangles (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : RectangleFields S d) : Prop :=
  ∀ (x y z v : SymmetricProductSpace S d) (h δ : ℝ) (hC : IsSpaced ({0, h} : Finset ℝ))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)), 1 / 5 ≤ h → |δ| < bandRadius h →
    IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v (h + δ) u →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R →
      ∀ ξ : PuncturedSections d hC p, IsBandSection h Φ ρ δ (rep ξ) u →
        ∀ᶠ ζ in 𝓝 (δ, ξ),
          rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, ζ.1), ζ.2) = 0 →
          ∃ w, IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
              (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v (h + ζ.1) w ∧
            IsBandSection h Φ ρ ζ.1 (rep ζ.2) w

variable {a b c e} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
    (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v} {μ : ℤ}

/-- **A regular rectangle of the class has index at least `-1`.** -/
theorem IsRegularRectangle.index_add_one_nonneg
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hreg : IsRegularRectangle a b c e p J q) (hq : q ∈ rectangleModuli J R)
    (hμ : Polygon.IsRectangleClassIndex a b c e R μ) : 0 ≤ μ + 1 := by
  obtain ⟨x', y', z', v', h, δ, Φ, Ψ, V₀, W₀, ρ, R₀, hC, ξ, hsm, -, -, -, -, -, -, hsurj, hF,
    hindex⟩ := hreg
  obtain ⟨hh, hu, -, rfl⟩ := hq
  have e₀ := fun k => (apply_rectangleVertex hu k).symm.trans (apply_rectangleVertex hsm.2.1 k)
  obtain rfl : x = x' := e₀ 0
  obtain rfl : y = y' := e₀ 1
  obtain rfl : z = z' := e₀ 2
  obtain rfl : v = v' := e₀ 3
  have h0 := index_add_finrank_nonneg hsurj hF
  rw [hindex hh hu μ hμ] at h0
  simpa [Module.finrank_prod] using h0

/-- **A regular class of index at most `-2` has no rectangles.** -/
theorem rectangleModuli_eq_empty_of_index_le (hμ : Polygon.IsRectangleClassIndex a b c e R μ)
    (hreg : ∀ q ∈ rectangleModuli J R, IsRegularRectangle a b c e p J q) (hle : μ ≤ -2) :
    rectangleModuli J R = ∅ :=
  eq_empty_of_forall_notMem fun q hq => by linarith [(hreg q hq).index_add_one_nonneg hq hμ]

variable [CompactSpace S] {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ}
  {N : Set (SymmetricProductSpace S d × SymmetricProductSpace S d)}

/-- **The chart at a regular rectangle.**  Near a regular rectangle of index `μ` the rectangles of
its class form a manifold of dimension `μ + 1`. -/
theorem exists_rectangle_chart (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasRectangleCoefficients a b c e V g P σ) (hJ : IsMovedRectangleFamily V g P σ J)
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hsec : HasNearbyRectangleSections a b c e p (fun _ : Unit => J) fun _ => rectangleModuli J R)
    (hsol : HasBandRectangles a b c e p J) {m₀ : rectangleModuli J R}
    (hreg : IsRegularRectangle a b c e p J m₀.1) (hμ : Polygon.IsRectangleClassIndex a b c e R μ)
    {n : ℕ} (hn : μ + 1 = n) :
    ∃ f : OpenPartialHomeomorph (rectangleModuli J R) (EuclideanSpace ℝ (Fin n)),
      m₀ ∈ f.source := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) _
  let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace S d)
  obtain ⟨x', y', z', v', h, δ₀, Φ, Ψ, V₀, W₀, ρ, R₀, hC, ξ₀, hsm, hc, hq0, hh5, hδ₀, hξ₀, hzero,
    hsurj, hF, hindex⟩ := hreg
  obtain ⟨hh₀, hu₀, -, hR₀⟩ := m₀.2
  have e₀ := fun k => (apply_rectangleVertex hu₀ k).symm.trans (apply_rectangleVertex hsm.2.1 k)
  obtain rfl : x = x' := e₀ 0
  obtain rfl : y = y' := e₀ 1
  obtain rfl : z = z' := e₀ 2
  obtain rfl : v = v' := e₀ 3
  obtain ⟨R', hab⟩ :=
    hcoef x y z v h hh5 Φ Ψ V₀ W₀ ρ R₀ hc univ _ isOpen_univ (hJ.isSmoothRectangleFamilies 0)
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  set F : (EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p → _ :=
    rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J with hFdef
  set D : Set ((EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p) :=
    puncturedDomain (univ ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ
  have hD : IsOpen D := Punctured.isOpen_puncturedDomain hp hp' hab.isOpen ρ
  have hFD : ContDiffOn ℝ ∞ F D := fun ζ hζ =>
    (contDiffAt_rectangleEquation hp hp' hab hζ).contDiffWithinAt
  -- points of the space read as zeros
  let Sec : rectangleModuli J R → (EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p →
      Prop := fun m ζ => m.1.1 = h + ζ.1.2 ∧ |ζ.1.2| < bandRadius h ∧
        IsBandSection h Φ ρ ζ.1.2 (rep ζ.2) m.1.2 ∧ F ζ = 0
  have hs₀ : Sec m₀ (((0 : EuclideanSpace ℝ (Fin 0)), δ₀), ξ₀) := ⟨hq0, hδ₀, hξ₀, hzero⟩
  -- zeros near the given one are points
  have hcont : Continuous fun ζ : (EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p =>
      (ζ.1.2, ζ.2) := by fun_prop
  have hclass := eventually_rectangleClassAt_near hN hopen hdiag hh₀ hu₀
  obtain ⟨ε, hε, hεclass⟩ := Metric.eventually_nhds_iff.1 hclass
  have hzeros : ∀ᶠ ζ : (EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p in
      𝓝 (((0 : EuclideanSpace ℝ (Fin 0)), δ₀), ξ₀), F ζ = 0 → ∃ m, Sec m ζ := by
    have hu₁ : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v (h + δ₀) m₀.1.2 :=
      hq0 ▸ hsm
    have h1 := hsol x y z v h δ₀ hC m₀.1.2 hh5 hδ₀ hu₁ Φ Ψ V₀ W₀ ρ R₀ hc ξ₀ hξ₀
    have h2 := eventually_forall_band_dist_le hc hp hp' hδ₀ hξ₀ (half_pos hε)
    have hin : ∀ᶠ ζ : ℝ × PuncturedSections d hC p in 𝓝 (δ₀, ξ₀),
        |ζ.1| < bandRadius h ∧ dist (h + ζ.1) m₀.1.1 < ε := by
      have hcδ : Tendsto (fun ζ : ℝ × PuncturedSections d hC p => ζ.1) (𝓝 (δ₀, ξ₀)) (𝓝 δ₀) :=
        continuous_fst.tendsto _
      refine (hcδ.abs.eventually (eventually_lt_nhds hδ₀)).and
        ((((tendsto_const_nhds.add hcδ).dist tendsto_const_nhds)).eventually
          (eventually_lt_nhds (show dist (h + δ₀) m₀.1.1 < ε by rwa [← hq0, dist_self])))
    filter_upwards [(hcont.tendsto _).eventually ((h1.and h2).and hin)] with ζ hζ hFζ
    obtain ⟨⟨hw, hnear⟩, hδ', hdist⟩ := hζ
    have hζ0 : ζ = ((0, ζ.1.2), ζ.2) := Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
    obtain ⟨w, hw, hsec'⟩ := hw (by rwa [← hζ0])
    obtain ⟨hh', hu', hhol⟩ := hw
    refine ⟨⟨(h + ζ.1.2, w), hh', hu', hhol, ?_⟩, rfl, hδ', hsec', hFζ⟩
    refine (hεclass (y := (h + ζ.1.2, w)) ?_ hh' hu').trans hR₀
    rw [Prod.dist_eq]
    exact max_lt hdist ((hnear w hsec').trans_lt (half_lt_self hε))
  obtain ⟨O, hOsub, hO, hzO⟩ := _root_.mem_nhds_iff.1
    (hzeros.and (eventually_isFredholm_slice hp hp' hab (hs₀.2.2.1.exists_norm_le |>
      fun hb => ⟨⟨mem_univ _, abs_lt.1 hδ₀⟩, hb⟩) hF))
  refine exists_chart_of_regular_sections (r := ∞) (by simp) hD hFD Sec hs₀ ?_ ?_ ?_ hO hzO
    (fun ζ hζ _ h0 => (hOsub hζ).1 h0) ?_ ?_ hsurj hF (n := n) ?_
  · rintro m ζ ⟨-, hδ, hs, h0⟩
    exact ⟨⟨⟨mem_univ _, abs_lt.1 hδ⟩, hs.exists_norm_le⟩, h0⟩
  · rintro m ζ ζ' ⟨he, -, hs, -⟩ ⟨he', -, hs', -⟩
    have e1 : ζ.1.2 = ζ'.1.2 := by linarith
    rw [e1] at hs
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) e1) (eq_of_isBandSection hc hp hp' hs hs')
  · rintro m m' ζ ⟨he, -, hs, -⟩ ⟨he', -, hs', -⟩
    exact Subtype.ext (Prod.ext (he.trans he'.symm)
      (eq_of_isBandSection_rectangle hc.height_pos hs' hs))
  · rintro m ⟨⟨r, δ⟩, ξ⟩ ⟨he, hδ, hs, -⟩ hzN O' hO'
    obtain rfl : r = 0 := Subsingleton.elim _ _
    have hm : (h + δ, m.1.2) = m.1 := Prod.ext he.symm rfl
    have hpre : (fun η : ℝ × PuncturedSections d hC p =>
        (((0 : EuclideanSpace ℝ (Fin 0)), η.1), η.2)) ⁻¹' O' ∈ 𝓝 (δ, ξ) :=
      (Continuous.tendsto (by fun_prop) (δ, ξ)).eventually_mem hO'
    have hnear := hsec () x y z v h δ hC m.1.2 (hm.symm ▸ m.2) hh5 hδ
      (hm.symm ▸ isSmoothRectangle_of_mem m.2) Φ Ψ V₀ W₀ ρ R₀ hc ξ hs (hOsub hzN).2.1 _ hpre
    rw [hm] at hnear
    have hlim : Tendsto (fun m' : rectangleModuli J R => ((), m'.1)) (𝓝 m) (𝓝 ((), m.1)) :=
      (continuous_const.prodMk continuous_subtype_val).tendsto m
    have hband : ∀ᶠ m' : rectangleModuli J R in 𝓝 m, |m'.1.1 - h| < bandRadius h :=
      (((continuous_height.tendsto m).sub tendsto_const_nhds).abs).eventually
        (eventually_lt_nhds (by rwa [he, add_sub_cancel_left]))
    filter_upwards [hlim.eventually hnear, hband] with m' hm' hb
    obtain ⟨η, hη, hs', h0⟩ := hm' m'.2 (isSmoothRectangle_of_mem m'.2)
    exact ⟨((0, m'.1.1 - h), η), hη, (add_sub_cancel _ _).symm, hb, hs', h0⟩
  · rintro m ⟨⟨r, δ⟩, ξ⟩ ⟨he, hδ, hs, -⟩ - O' hO'
    obtain ⟨U, hU, hUO⟩ := (mem_nhds_subtype _ m O').1 hO'
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hclose := eventually_forall_band_dist_le hc hp hp' hδ hs (half_pos hη)
    have hheight : ∀ᶠ ζ : (EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p in
        𝓝 ((r, δ), ξ), dist (h + ζ.1.2) m.1.1 < η :=
      ((tendsto_const_nhds.add ((continuous_snd.comp continuous_fst).tendsto _)).dist
        tendsto_const_nhds).eventually
        (eventually_lt_nhds (show dist (h + δ) m.1.1 < η by rwa [← he, dist_self]))
    filter_upwards [(hcont.tendsto _).eventually hclose, hheight] with ζ hζ hd
    rintro w ⟨hwe, -, hws, -⟩
    refine hUO (hball ?_)
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (by rwa [hwe]) ((hζ w.1.2 hws).trans_lt (half_lt_self hη))
  · rw [hindex hh₀ hu₀ μ (hR₀.symm ▸ hμ), ← hn]
    simp [Module.finrank_prod]

/-- **The regular rectangles of a class of index `-1` are isolated.** -/
theorem discreteTopology_rectangleModuli (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasRectangleCoefficients a b c e V g P σ) (hJ : IsMovedRectangleFamily V g P σ J)
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hsec : HasNearbyRectangleSections a b c e p (fun _ : Unit => J) fun _ => rectangleModuli J R)
    (hsol : HasBandRectangles a b c e p J)
    (hreg : ∀ q ∈ rectangleModuli J R, IsRegularRectangle a b c e p J q)
    (hμ : Polygon.IsRectangleClassIndex a b c e R (-1)) :
    DiscreteTopology (rectangleModuli J R) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun m => ?_
  obtain ⟨f, hf⟩ := exists_rectangle_chart hp hp' hcoef hJ hN hopen hdiag hsec hsol
    (hreg m.1 m.2) hμ (n := 0) (by norm_num)
  convert f.open_source
  exact (eq_singleton_iff_unique_mem.2
    ⟨hf, fun w hw => f.injOn hw hf (Subsingleton.elim _ _)⟩).symm

end FloerAnalysis
