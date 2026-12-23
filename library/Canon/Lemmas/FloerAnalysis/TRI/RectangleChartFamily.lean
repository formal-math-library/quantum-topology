/-
Families over rectangles read in the charts of the rectangle, as families for compactness.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DomainBounds
import Canon.Lemmas.FloerAnalysis.TRI.EdgeRetraction
import Canon.Lemmas.FloerAnalysis.TRI.ParameterFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily

/-!
# The families in the charts of a rectangle

For heights in a compact interval of positive numbers a family over rectangles is, in the chart of
the strip below, between and above the middle vertices and in the exact chart at each middle
vertex, away from the boundary of the domain a family for compactness, and deep in the four ends
it is the path of the vertex at the first coordinate.

## Main results

* `FloerAnalysis.exists_uniqueDiff_nhds_rectangleDomain`: compact sets of rectangles have compact
  neighbourhoods.
* `FloerAnalysis.IsRectangleFamily.exists_path_time`: the paths deep in the ends.
* `FloerAnalysis.MultiAnalyticData.isLocalStructureFamily_rectangle_lower`, `…_middle`,
  `…_above`, `…_vertex`: the families in the charts.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The set of positive heights and points off the vertices is open. -/
theorem isOpen_offRectangleCorners :
    IsOpen {p : ℝ × ℂ | 0 < p.1 ∧ ∀ k, p.2 ≠ rectangleCorner p.1 k} := by
  simp only [ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_iInter_of_finite fun k =>
    isOpen_ne_fun continuous_snd ((contDiff_rectangleCorner k).continuous.comp continuous_fst))

/-- The domain of rectangles is the part of that open set over the closed disc. -/
theorem rectangleDomain_eq :
    rectangleDomain = (univ ×ˢ closedBall (0 : ℂ) 1) ∩
      {p : ℝ × ℂ | 0 < p.1 ∧ ∀ k, p.2 ≠ rectangleCorner p.1 k} := by
  ext p
  have h : p.2 ∉ rectangleCorners p.1 ↔ ∀ k, p.2 ≠ rectangleCorner p.1 k := by
    simp [rectangleCorners_eq, eq_comm]
  simp only [rectangleDomain, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_prod, mem_univ,
    true_and, h]
  tauto

/-- The domain of rectangles has unique derivatives. -/
theorem uniqueDiffOn_rectangleDomain : UniqueDiffOn ℝ rectangleDomain := by
  rw [rectangleDomain_eq]
  exact (uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ one_pos)⟩)).inter
      isOpen_offRectangleCorners

/-- A compact set of rectangles lies in a set with unique derivatives inside a compact one. -/
theorem exists_uniqueDiff_nhds_rectangleDomain {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKd : K ⊆ rectangleDomain) :
    ∃ L U : Set (ℝ × ℂ), IsCompact L ∧ L ⊆ rectangleDomain ∧ U ⊆ L ∧ K ⊆ U ∧
      UniqueDiffOn ℝ U := by
  rw [rectangleDomain_eq] at hKd ⊢
  obtain ⟨L, hL, hKL, hLW⟩ :=
    exists_compact_between hK isOpen_offRectangleCorners (hKd.trans inter_subset_right)
  refine ⟨(univ ×ˢ closedBall (0 : ℂ) 1) ∩ L, (univ ×ˢ closedBall (0 : ℂ) 1) ∩ interior L,
    hL.inter_left (isClosed_univ.prod isClosed_closedBall), inter_subset_inter subset_rfl hLW,
    inter_subset_inter subset_rfl interior_subset,
    fun p hp => ⟨(hKd hp).1, hKL hp⟩, ?_⟩
  exact (uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ one_pos)⟩)).inter isOpen_interior

/-- The two middle vertices as functions of the height, with their translations. -/
theorem rectangleAbscissa_middle (δ : ℝ → ℝ) (h : ℝ) (z : ℂ) :
    rectangleAbscissa δ h 1 z = vertexCoordinate 0 (I * stripShift (-0) z) ∧
      rectangleAbscissa δ h 2 z = vertexCoordinate (δ h) (I * stripShift (-h) z) := by
  simp [rectangleAbscissa, vertexCoordinate_zero, stripShift_zero]

/-- A point of the closed strip off the two middle vertices is a point of the rectangle. -/
theorem discChart_mem_rectangleDomain {h : ℝ} (hh : 0 < h) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hne : p.1 = 0 → p.2 ≠ 0 ∧ p.2 ≠ h) :
    (h, discChart 1 (p.1 + p.2 * I)) ∈ rectangleDomain := by
  refine ⟨hh, mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (re_coord_mem hp)), ?_⟩
  rw [discChart, one_mul]
  exact stripMap_notMem_rectangleCorners hp.1 hne

/-- A point of the chart at a middle vertex deep enough is a point of the rectangle. -/
theorem vertexChart_mem_rectangleDomain {h c δ τ : ℝ} (hh : 0 < h) (hc : c = 0 ∨ c = h)
    (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ)) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hpτ : p.2 < -τ) :
    (h, vertexChart c δ (p.1 + p.2 * I)) ∈ rectangleDomain :=
  ⟨hh, mem_closedBall_zero_iff.2 (norm_vertexChart_le c δ (re_coord_mem hp)),
    vertexChart_notMem_rectangleCorners hh hc hτ (re_coord_mem hp) (by rwa [im_coord])⟩

section Paths

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **Deep in the four ends a family over rectangles is the path of the vertex,** for heights in a
compact interval after one time. -/
theorem IsRectangleFamily.exists_path_time (hJ : IsRectangleFamily V g P δ J) {a b : ℝ}
    (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Icc a b, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (p.2 ≤ -A → J (h, discChart 1 (p.1 + p.2 * I)) = P 0 p.1 ∧
        J (h, vertexChart 0 0 (p.1 + p.2 * I)) = P 1 p.1 ∧
        J (h, vertexChart h (δ h) (p.1 + p.2 * I)) = P 2 p.1) ∧
      (A ≤ p.2 → J (h, discChart 1 (p.1 + p.2 * I)) = P 3 p.1) := by
  obtain ⟨ε, hε, hcor⟩ := hJ.corners a b ha
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hJ.shift_smooth.continuousOn.mono fun h hh => ha.trans_le hh.1)
  set C := max (|a| + |b|) (max |M| 0) with hC
  obtain ⟨τ, hτ0, hτ⟩ := exists_vertexTime ha C
  obtain ⟨T₀, hT₀⟩ := exists_dist_stripEnd_lt (σ := -1) (Or.inr rfl) 0 hε
  obtain ⟨T₃, hT₃⟩ := exists_dist_stripEnd_lt (σ := 1) (Or.inl rfl) 0 hε
  obtain ⟨T₁, hT₁⟩ := exists_dist_vertexChart_lt C hε
  set A := max (max T₀ T₃) (max T₁ τ) + |a| + |b| + 1 with hA
  have hA' : T₀ ≤ A ∧ T₃ ≤ A ∧ T₁ < A ∧ τ < A ∧ |b| < A ∧ 0 ≤ A := by
    have := le_max_left (max T₀ T₃) (max T₁ τ)
    have := le_max_right (max T₀ T₃) (max T₁ τ)
    have := le_max_left T₀ T₃
    have := le_max_right T₀ T₃
    have := le_max_left T₁ τ
    have := le_max_right T₁ τ
    have := abs_nonneg a
    have := abs_nonneg b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hA₀, hA₃, hA₁, hAτ, hAb, hA0⟩ := hA'
  refine ⟨A, hA0, fun h hh p hp => ?_⟩
  have hh0 := ha.trans_le hh.1
  have hre := re_coord_mem hp
  have hδC : |δ h| ≤ C := by
    refine le_trans ?_ (le_max_right _ _)
    exact le_trans ((le_of_eq (Real.norm_eq_abs _).symm).trans ((hM h hh).trans (le_abs_self M)))
      (le_max_left _ _)
  have hcC : |(0 : ℝ)| ≤ C ∧ |h| ≤ C := by
    refine ⟨(le_of_eq abs_zero).trans ((le_max_right |M| 0).trans (le_max_right _ _)), ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    rw [abs_of_pos hh0]
    linarith [hh.2, le_abs_self b, abs_nonneg a]
  have hcoord : stripCoordinate (discChart 1 (p.1 + p.2 * I)) = p.1 := by
    simpa using stripCoordinate_inv_mul_discChart (r := 1) norm_one hre
  have hvert : ∀ (c e : ℝ) (k : Fin 4), (c = 0 ∨ c = h) → |c| ≤ C → |e| ≤ C →
      rectangleCorner h k = (heightPoint c : ℂ) →
      (∀ z, rectangleAbscissa δ h k z = vertexCoordinate e (I * stripShift (-c) z)) →
      p.2 ≤ -A → J (h, vertexChart c e (p.1 + p.2 * I)) = P k p.1 := by
    intro c e k hc hcle hele hk habs ht
    have hd := hT₁ c e hcle hele _ hre (by rw [im_coord]; linarith)
    rw [dist_eq_norm, ← hk] at hd
    rw [hcor h hh k _ (vertexChart_mem_rectangleDomain hh0 hc (hτ h hh.1 e hele) hp
      (by linarith)) hd, habs, vertexCoordinate_vertexChart _ _ hre, re_coord]
  refine ⟨fun ht => ⟨?_, ?_, ?_⟩, fun ht => ?_⟩
  · have hd := hT₀ ⟨p.1, hp.1⟩ (-p.2) (by linarith)
    rw [Subtype.dist_eq, dist_eq_norm] at hd
    have he : (stripEnd (-1) 0 (⟨p.1, hp.1⟩, -p.2) : ℂ) = discChart 1 (p.1 + p.2 * I) := by
      simp [stripEnd, endPoint, discChart]
    rw [he] at hd
    rw [hcor h hh 0 _ (discChart_mem_rectangleDomain hh0 hp fun _ =>
      ⟨by intro e; linarith, by intro e; linarith⟩)
      (by simpa [rectangleCorner, endVertex] using hd)]
    show P 0 (stripCoordinate _) = _
    rw [hcoord]
  · exact hvert 0 0 1 (Or.inl rfl) hcC.1 hcC.1
      (by simp [rectangleCorner, coe_heightPoint_zero]) (fun z => (rectangleAbscissa_middle δ h z).1)
      ht
  · exact hvert h (δ h) 2 (Or.inr rfl) hcC.2 hδC (by simp [rectangleCorner])
      (fun z => (rectangleAbscissa_middle δ h z).2) ht
  · have hd := hT₃ ⟨p.1, hp.1⟩ p.2 (by linarith)
    rw [Subtype.dist_eq, dist_eq_norm] at hd
    have he : (stripEnd 1 0 (⟨p.1, hp.1⟩, p.2) : ℂ) = discChart 1 (p.1 + p.2 * I) := by
      simp [stripEnd, endPoint, discChart]
    rw [he] at hd
    rw [hcor h hh 3 _ (discChart_mem_rectangleDomain hh0 hp fun _ =>
      ⟨by intro e; linarith [abs_nonneg b], by intro e; linarith [hh.2, le_abs_self b]⟩)
      (by simpa [rectangleCorner, endVertex] using hd)]
    show P 3 (stripCoordinate _) = _
    rw [hcoord]

end Paths

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J) {a b : ℝ} (hab : a < b)
  {ι : Type*} {h : ι → ℝ} (hh : ∀ n, h n ∈ Icc a b)

include hJ hab hh in
/-- Read through a map of the strip into a compact part of a chart off the vertices, a family over
rectangles is a family for compactness for any two of the tori. -/
theorem isStructureFamily_rectangle_comp {Φ : ℝ × ℝ × ℝ → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) {Q : Set (ℝ × ℝ)}
    (hQ : IsCompact Q) (hQS : Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    (hav : ∀ r ∈ Icc a b, ∀ p ∈ Q, (r, Φ (r, p)) ∈ rectangleDomain) {ρ : ℝ × ℝ → ℝ × ℝ}
    (hρm : MapsTo ρ (Icc (0 : ℝ) 1 ×ˢ univ) Q)
    (hρ : HasUniformDerivBounds ⊤ (fun _ : ι => ρ) (Icc (0 : ℝ) 1 ×ˢ univ)) (i j : Fin N) :
    IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      fun n z => J (h n, Φ (h n, ρ z)) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_closedStrip
  obtain ⟨R, hR⟩ := (hQ.image continuous_snd).isBounded.subset_closedBall 0
  set Q' : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(|R| + 1)) (|R| + 1)
  have hQQ' : Q ⊆ Q' := fun p hp => by
    have hpR := hR ⟨p, hp, rfl⟩
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hpR
    exact ⟨(hQS hp).1, abs_le.1 (hpR.trans (by linarith [le_abs_self R]))⟩
  have hQ'u : UniqueDiffOn ℝ (Icc a b ×ˢ Q') := (uniqueDiffOn_Icc hab).prod
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by linarith [abs_nonneg R])))
  have hsub : Icc a b ×ˢ Q' ⊆ Icc a b ×ˢ S :=
    prod_mono subset_rfl (prod_mono subset_rfl (subset_univ _))
  set f : ℝ × ℝ × ℝ → ℝ × ℂ := fun q => (q.1, Φ q)
  have hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ S) := contDiff_fst.contDiffOn.prodMk hΦ
  obtain ⟨L, U, hL, hLd, hUL, hKU, hUu⟩ := exists_uniqueDiff_nhds_rectangleDomain
    ((isCompact_Icc.prod hQ).image_of_continuousOn
      (hf.continuousOn.mono (prod_mono subset_rfl hQS)))
    (by rintro _ ⟨⟨r, p⟩, ⟨hr, hp⟩, rfl⟩; exact hav r hr p hp)
  have hpar : HasUniformDerivBounds ⊤ (fun n z => (h n, Φ (h n, ρ z))) S := by
    have h1 : HasUniformDerivBounds ⊤ (fun n (_ : ℝ × ℝ) => h n) S :=
      HasUniformDerivBounds.of_const (C := |a| + |b|) fun n => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;>
          linarith [(hh n).1, (hh n).2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    exact (HasUniformDerivBounds.of_contDiffOn_isCompact hf ((uniqueDiffOn_Icc hab).prod hSu)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hsub subset_rfl hQ'u).comp
        (h1.prodMk hρ hSu) hQ'u hSu fun n z hz => ⟨hh n, hQQ' (hρm hz)⟩
  refine isStructureFamily_comp_parameter (J := J) (Ω := rectangleDomain) (fun x₀ => ?_)
    uniqueDiffOn_rectangleDomain hL hLd hUL hUu hpar
    (fun n z hz => hKU ⟨(h n, ρ z), ⟨hh n, hρm hz⟩, rfl⟩)
    (fun q hq x v => (hJ.nearlySymmetric q hq).1.1 0 (left_mem_Icc.2 zero_le_one) x v) ?_
  · simpa using contDiffOn_coefficients_family hJ.smooth x₀
  rintro T' (rfl | rfl) φ L' hφ q hq y hy hyL v hv hmem
  · exact Δ.totallyReal_curve (hJ.nearlySymmetric q hq) i hφ hy hyL hv hmem
  · exact Δ.totallyReal_curve (hJ.nearlySymmetric q hq) j hφ hy hyL hv hmem

include hJ hab hh in
/-- The families in the chart of the strip, away from a part of the edge `s = 0` that contains the
middle vertices and has an end at most on each side. -/
theorem isLocalStructureFamily_strip_chart (ha : 0 < a) {E : Set (ℝ × ℝ)}
    (hE : ∀ r > (0 : ℝ), ∃ (σ : ℝ → ℝ) (A : ℝ), ContDiff ℝ ∞ σ ∧ (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, σ t = 0 → t ≠ 0 ∧ ∀ c ∈ Icc a b, t ≠ c) ∧
      (∀ t t', A ≤ t → A ≤ t' → σ t = σ t') ∧ (∀ t t', t ≤ -A → t' ≤ -A → σ t = σ t') ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ E → r ≤ z.1 ∨ σ z.2 = 0)
    (i j : Fin N) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) E
      fun n (p : ℝ × ℝ) => J (h n, discChart 1 (p.1 + p.2 * I)) := by
  intro r hr
  obtain ⟨σ, A, hσ, hσ01, hgood, htop, hbot, hz⟩ := hE r hr
  obtain ⟨A₁, hA₁, hpath⟩ := hJ.exists_path_time (b := b) ha
  set A' := max A A₁
  have hA' : 0 ≤ A' := hA₁.trans (le_max_right _ _)
  obtain ⟨c, hc, hcR, hmid, hhi, hlo⟩ := exists_timeClamp ι hA'
  set ε := min r (1 / 4)
  obtain ⟨ρ, Q, hQ, hQS, hQσ, -, hρm, hρ, hρz⟩ := exists_edgeRetraction ι hσ hσ01 hc hcR
    (lt_min hr (by norm_num) : 0 < ε) (min_le_right _ _)
  set Φ : ℝ × ℝ × ℝ → ℂ := fun q => discChart 1 (q.2.1 + q.2.2 * I)
  have hΦ : ContDiffOn ℝ ∞ Φ (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := fun q hq =>
    ((contDiffAt_discChart_coord (r := 1) hq.2.1).comp q contDiffAt_snd).contDiffWithinAt
  refine ⟨fun n z => J (h n, Φ (h n, ρ z)),
    Δ.isStructureFamily_rectangle_comp hJ hab hh hΦ hQ hQS (fun r' hr' p hp => ?_) hρm hρ i j,
    fun n z hzS hzE => ?_⟩
  · refine discChart_mem_rectangleDomain (ha.trans_le hr'.1) (hQS hp) fun h0 => ?_
    obtain ⟨n0, nh⟩ := hgood _ (hQσ p hp h0)
    exact ⟨n0, nh r' hr'⟩
  obtain ⟨h2, h1⟩ := hρz z hzS
  have key : σ (c z.2) = σ z.2 ∧ (c z.2 = z.2 ∨ (A₁ ≤ z.2 ∧ A₁ ≤ c z.2) ∨
      (z.2 ≤ -A₁ ∧ c z.2 ≤ -A₁)) := by
    rcases le_or_gt |z.2| A' with ht | ht
    · rw [hmid _ ht]
      exact ⟨rfl, Or.inl rfl⟩
    rcases lt_abs.1 ht with ht | ht
    · have := hhi _ ht.le
      exact ⟨htop _ _ ((le_max_left _ _).trans this) ((le_max_left _ _).trans ht.le),
        Or.inr (Or.inl ⟨(le_max_right _ _).trans ht.le, (le_max_right _ _).trans this⟩)⟩
    · have := hlo z.2 (by linarith)
      exact ⟨hbot _ _ (by linarith [le_max_left A A₁]) (by linarith [le_max_left A A₁]),
        Or.inr (Or.inr ⟨by linarith [le_max_right A A₁], by linarith [le_max_right A A₁]⟩)⟩
  have hs : (ρ z).1 = z.1 := h1 ((hz z hzS hzE).imp (fun h' => (min_le_left _ _).trans h')
    fun h' => key.1.trans h')
  show J (h n, discChart 1 ((ρ z).1 + (ρ z).2 * I)) = J (h n, discChart 1 (z.1 + z.2 * I))
  rw [hs, h2]
  rcases key.2 with he | ⟨g1, g2⟩ | ⟨g1, g2⟩
  · rw [he]
  · exact ((hpath _ (hh n) (z.1, c z.2) ⟨hzS.1, mem_univ _⟩).2 g2).trans
      ((hpath _ (hh n) z hzS).2 g1).symm
  · exact ((hpath _ (hh n) (z.1, c z.2) ⟨hzS.1, mem_univ _⟩).1 g2).1.trans
      ((hpath _ (hh n) z hzS).1 g1).1.symm

include hJ hab hh in
/-- The families below the first middle vertex. -/
theorem isLocalStructureFamily_rectangle_lower (ha : 0 < a) (i j : Fin N) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) lowerDomain
      fun n (p : ℝ × ℝ) => J (h n, discChart 1 (p.1 + p.2 * I)) := by
  refine Δ.isLocalStructureFamily_strip_chart hJ hab hh ha (fun r hr =>
    ⟨fun t => 1 - Real.smoothTransition (-(2 * t / r) - 1), r, ?_, fun t => ?_, fun t ht => ?_,
      fun t t' ht ht' => ?_, fun t t' ht ht' => ?_, fun z hz hzE => ?_⟩) i j
  · exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul contDiff_id).div_const r).neg.sub contDiff_const))
  · exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · have ht0 : t < 0 := by
      by_contra h0
      rw [not_lt] at h0
      beta_reduce at ht
      rw [Real.smoothTransition.zero_of_nonpos (x := -(2 * t / r) - 1)
        (by linarith [div_nonneg (mul_nonneg two_pos.le h0) hr.le]), sub_zero] at ht
      exact one_ne_zero ht
    exact ⟨ht0.ne, fun c hc => (ht0.trans (ha.trans_le hc.1)).ne⟩
  · have key : ∀ s, r ≤ s → Real.smoothTransition (-(2 * s / r) - 1) = 0 := fun s hs =>
      Real.smoothTransition.zero_of_nonpos
        (by linarith [div_nonneg (mul_nonneg two_pos.le (hr.le.trans hs)) hr.le])
    simp only [key t ht, key t' ht']
  · have key : ∀ s, s ≤ -r → Real.smoothTransition (-(2 * s / r) - 1) = 1 := fun s hs =>
      Real.smoothTransition.one_of_one_le (by
        have : 2 * s / r ≤ -2 := (div_le_iff₀ hr).2 (by linarith)
        linarith)
    simp only [key t ht, key t' ht']
  · refine or_iff_not_imp_left.2 fun hs => ?_
    rw [not_le] at hs
    have hq : ((0 : ℝ), z.2 + r) ∈ lowerDomain := hzE (mem_closedBall.2 (by
      simp only [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg, add_sub_cancel_left]
      exact max_le ((abs_of_nonneg hz.1.1).trans_le hs.le) (abs_of_pos hr).le))
    have hq' : z.2 + r < 0 := hq.resolve_left (lt_irrefl _)
    have : 2 * z.2 / r ≤ -2 := (div_le_iff₀ hr).2 (by linarith)
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (x := -(2 * z.2 / r) - 1) (by linarith), sub_self]

include hJ hab hh in
/-- The families between the middle vertices, below the height `b₀ ≤ a`. -/
theorem isLocalStructureFamily_rectangle_middle (ha : 0 < a) {b₀ : ℝ} (hb₀ : b₀ ≤ a)
    (i j : Fin N) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (middleDomain b₀) fun n (p : ℝ × ℝ) => J (h n, discChart 1 (p.1 + p.2 * I)) := by
  refine Δ.isLocalStructureFamily_strip_chart hJ hab hh ha (fun r hr =>
    ⟨fun t => 1 - Real.smoothTransition (2 * t / r - 1) *
        Real.smoothTransition (2 * (b₀ - t) / r - 1), max r (|b₀| + r), ?_, fun t => ?_,
      fun t ht => ?_, fun t t' ht ht' => ?_, fun t t' ht ht' => ?_, fun z hz hzE => ?_⟩) i j
  · have hT := Real.smoothTransition.contDiff (n := ⊤)
    exact contDiff_const.sub ((hT.comp (((contDiff_const.mul contDiff_id).div_const r).sub
      contDiff_const)).mul (hT.comp (((contDiff_const.mul
        (contDiff_const.sub contDiff_id)).div_const r).sub contDiff_const)))
  · exact ⟨sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)),
      sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _))⟩
  · have ht0 : 0 < t := by
      by_contra h0
      rw [not_lt] at h0
      beta_reduce at ht
      rw [Real.smoothTransition.zero_of_nonpos (x := 2 * t / r - 1) (by
        linarith [div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos two_pos.le h0) hr.le]),
        zero_mul, sub_zero] at ht
      exact one_ne_zero ht
    have htb : t < b₀ := by
      by_contra h0
      rw [not_lt] at h0
      beta_reduce at ht
      rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (b₀ - t) / r - 1) (by
        linarith [div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos two_pos.le (sub_nonpos.2 h0)) hr.le]),
        mul_zero, sub_zero] at ht
      exact one_ne_zero ht
    exact ⟨ht0.ne', fun c hc => (htb.trans_le (hb₀.trans hc.1)).ne⟩
  · have key : ∀ s, max r (|b₀| + r) ≤ s →
        Real.smoothTransition (2 * (b₀ - s) / r - 1) = 0 := fun s hs =>
      Real.smoothTransition.zero_of_nonpos (by
        have : b₀ - s ≤ 0 := by linarith [le_abs_self b₀, le_max_right r (|b₀| + r)]
        linarith [div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos two_pos.le this) hr.le])
    simp only [key t ht, key t' ht', mul_zero]
  · have key : ∀ s, s ≤ -max r (|b₀| + r) →
        Real.smoothTransition (2 * s / r - 1) = 0 := fun s hs =>
      Real.smoothTransition.zero_of_nonpos (by
        have : s ≤ 0 := by linarith [le_max_left r (|b₀| + r)]
        linarith [div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos two_pos.le this) hr.le])
    simp only [key t ht, key t' ht', zero_mul]
  · refine or_iff_not_imp_left.2 fun hs => ?_
    rw [not_le] at hs
    have hq : ∀ u : ℝ, |u| ≤ r → ((0 : ℝ), z.2 + u) ∈ middleDomain b₀ := fun u hu =>
      hzE (mem_closedBall.2 (by
        simp only [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg, add_sub_cancel_left]
        exact max_le ((abs_of_nonneg hz.1.1).trans_le hs.le) hu))
    obtain ⟨h1, -⟩ := (hq (-r) (by rw [abs_neg, abs_of_pos hr])).resolve_left (lt_irrefl _)
    obtain ⟨-, h2⟩ := (hq r (abs_of_pos hr).le).resolve_left (lt_irrefl _)
    have e1 : 2 ≤ 2 * z.2 / r := (le_div_iff₀ hr).2 (by linarith)
    have e2 : 2 ≤ 2 * (b₀ - z.2) / r := (le_div_iff₀ hr).2 (by linarith)
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (x := 2 * z.2 / r - 1) (by linarith),
      Real.smoothTransition.one_of_one_le (x := 2 * (b₀ - z.2) / r - 1) (by linarith), one_mul,
      sub_self]

include hJ hab hh in
/-- The families above the second middle vertex, above the height `b₁ ≥ b`. -/
theorem isLocalStructureFamily_rectangle_above (ha : 0 < a) {b₁ : ℝ} (hb₁ : b ≤ b₁)
    (i j : Fin N) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (aboveDomain b₁) fun n (p : ℝ × ℝ) => J (h n, discChart 1 (p.1 + p.2 * I)) := by
  refine Δ.isLocalStructureFamily_strip_chart hJ hab hh ha (fun r hr =>
    ⟨fun t => 1 - Real.smoothTransition (2 * (t - b₁) / r - 1), |b₁| + r, ?_, fun t => ?_,
      fun t ht => ?_, fun t t' ht ht' => ?_, fun t t' ht ht' => ?_, fun z hz hzE => ?_⟩) i j
  · exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const r).sub contDiff_const))
  · exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · have ht0 : b₁ < t := by
      by_contra h0
      rw [not_lt] at h0
      beta_reduce at ht
      rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (t - b₁) / r - 1) (by
        linarith [div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos two_pos.le (sub_nonpos.2 h0)) hr.le]), sub_zero] at ht
      exact one_ne_zero ht
    exact ⟨(show (0 : ℝ) < t by linarith).ne', fun c hc => ((hc.2.trans hb₁).trans_lt ht0).ne'⟩
  · have key : ∀ s, |b₁| + r ≤ s → Real.smoothTransition (2 * (s - b₁) / r - 1) = 1 := fun s hs =>
      Real.smoothTransition.one_of_one_le (by
        have : 2 ≤ 2 * (s - b₁) / r := (le_div_iff₀ hr).2 (by linarith [le_abs_self b₁])
        linarith)
    simp only [key t ht, key t' ht']
  · have key : ∀ s, s ≤ -(|b₁| + r) → Real.smoothTransition (2 * (s - b₁) / r - 1) = 0 :=
      fun s hs => Real.smoothTransition.zero_of_nonpos (by
        linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos two_pos.le
          (show s - b₁ ≤ 0 by linarith [neg_abs_le b₁])) hr.le])
    simp only [key t ht, key t' ht']
  · refine or_iff_not_imp_left.2 fun hs => ?_
    rw [not_le] at hs
    have hq : ((0 : ℝ), z.2 + -r) ∈ aboveDomain b₁ := hzE (mem_closedBall.2 (by
      simp only [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg, add_sub_cancel_left]
      exact max_le ((abs_of_nonneg hz.1.1).trans_le hs.le) (abs_of_pos hr).le))
    have hq' : b₁ < z.2 + -r := hq.resolve_left (lt_irrefl _)
    have e1 : 2 ≤ 2 * (z.2 - b₁) / r := (le_div_iff₀ hr).2 (by linarith)
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (x := 2 * (z.2 - b₁) / r - 1) (by linarith), sub_self]

include hJ hab hh in
/-- The families in the exact chart at a middle vertex: the first, with `c = 0` and no
translation, or the second, with `c = h` and the translation of the family. -/
theorem isLocalStructureFamily_rectangle_vertex (ha : 0 < a) {cf df : ℝ → ℝ}
    (hcd : (cf = fun _ => 0) ∧ (df = fun _ => 0) ∨ cf = id ∧ df = δ) {τ : ℝ}
    (hτ : ∀ r ∈ Icc a b, |df r| + 2 / (1 - Real.exp (-(π * r))) ≤ Real.exp (π * τ))
    (i j : Fin N) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (endDomain τ)
      fun n (p : ℝ × ℝ) => J (h n, vertexChart (cf (h n)) (df (h n)) (p.1 + p.2 * I)) := by
  intro r hr
  obtain ⟨A₁, hA₁, hpath⟩ := hJ.exists_path_time (b := b) ha
  set A := max A₁ (|τ| + r)
  have hA : 0 ≤ A := hA₁.trans (le_max_left _ _)
  have hAm : -A ≤ -τ - r := by linarith [le_max_right A₁ (|τ| + r), le_abs_self τ]
  obtain ⟨c, hc, ⟨R, hcR⟩, hcle, hmid, hlo⟩ :=
    exists_timeClamp_below ι (m := -τ - r) hA (half_pos hr)
  obtain ⟨ρ, Q, hQ, hQS, -, hQc, hρm, hρ, hρz⟩ := exists_edgeRetraction ι
    (σ := fun _ => (0 : ℝ)) contDiff_const (fun _ => left_mem_Icc.2 zero_le_one) hc hcR
    (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  set Φ : ℝ × ℝ × ℝ → ℂ := fun q => vertexChart (cf q.1) (df q.1) (q.2.1 + q.2.2 * I)
  have hcd' : ContDiffOn ℝ ∞ cf (Icc a b) ∧ ContDiffOn ℝ ∞ df (Icc a b) := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨contDiffOn_const, contDiffOn_const⟩
    · exact ⟨contDiffOn_id, hJ.shift_smooth.mono fun x hx => ha.trans_le hx.1⟩
  have hΦ : ContDiffOn ℝ ∞ Φ (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    contDiffOn_vertexChart.comp (f := fun q : ℝ × ℝ × ℝ => ((cf q.1, df q.1), q.2))
      (((hcd'.1.comp contDiff_fst.contDiffOn fun q hq => hq.1).prodMk
        (hcd'.2.comp contDiff_fst.contDiffOn fun q hq => hq.1)).prodMk contDiff_snd.contDiffOn)
      fun q hq => ⟨mem_univ _, hq.2⟩
  have hcor : ∀ x, cf x = 0 ∨ cf x = x := fun x => by
    rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨fun n z => J (h n, Φ (h n, ρ z)),
    Δ.isStructureFamily_rectangle_comp hJ hab hh hΦ hQ hQS (fun x hx p hp => ?_) hρm hρ i j,
    fun n z hzS hzE => ?_⟩
  · refine vertexChart_mem_rectangleDomain (ha.trans_le hx.1) (hcor x) (hτ x hx) (hQS hp) ?_
    have : p.2 ≤ -τ - r + r / 2 :=
      closure_minimal (range_subset_iff.2 hcle) isClosed_Iic (hQc p hp)
    linarith
  obtain ⟨h2, h1⟩ := hρz z hzS
  have hm : z.2 ≤ -τ - r := by
    have hq : ((z.1, z.2 + r) : ℝ × ℝ) ∈ endDomain τ := hzE (mem_closedBall.2 (by
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left]
      exact max_le hr.le (abs_of_pos hr).le))
    have : z.2 + r < -τ := hq
    linarith
  show J (h n, vertexChart (cf (h n)) (df (h n)) ((ρ z).1 + (ρ z).2 * I)) = _
  rw [h1 (Or.inr rfl), h2]
  rcases le_or_gt (-A) z.2 with ht | ht
  · rw [hmid _ (abs_le.2 ⟨ht, by linarith [neg_abs_le τ, le_max_right A₁ (|τ| + r)]⟩) hm]
  have g1 : z.2 ≤ -A₁ := by linarith [le_max_left A₁ (|τ| + r)]
  have g2 : c z.2 ≤ -A₁ := by linarith [hlo _ ht.le hAm, le_max_left A₁ (|τ| + r)]
  obtain ⟨-, e1, e2⟩ := (hpath _ (hh n) (z.1, c z.2) ⟨hzS.1, mem_univ _⟩).1 g2
  obtain ⟨-, f1, f2⟩ := (hpath _ (hh n) z hzS).1 g1
  rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e1.trans f1.symm
  · exact e2.trans f2.symm

end MultiAnalyticData

end FloerAnalysis
