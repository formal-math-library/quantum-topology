/-
The small triangles of three pushed systems and the one holomorphic triangle on them.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.TriangleSystems
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints

/-!
# The small triangles of a pushed triple

Near each entry of the common tuple a pushed triple bounds the triangle with corners `(0, 0)`,
`(θ, 0)` and `(0, -θ)` of the coordinates.  These are disjoint regions of small translates, so one
holomorphic triangle lies on them, of index zero.  A multi-periodic domain that vanishes outside
them vanishes: next to the corner `(0, 0)` only two families are present and three of the four
quarters lie outside.

## Main definitions

* `FloerAnalysis.MinusParity.smallTriangle θ G k`: the triangle at the `k`-th entry.
* `FloerAnalysis.MinusParity.offTriangles D θ G`: the points off the triangles and the circles.

## Main results

* `FloerAnalysis.MinusParity.IsPushedTriple.exists_translateRegion`: each is a region of a small
  translate.
* `FloerAnalysis.MinusParity.eq_zero_of_eq_zero_offTriangles`: the domains outside determine all.
* `FloerAnalysis.MinusParity.exists_triangle_offTriangles`: the triangle.
-/

noncomputable section

open Set Function Filter Topology Metric Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MinusParity

open HS (bandArea)

/-- The triangle at the `k`-th entry. -/
def smallTriangle {S : Type*} {n : ℕ} (θ : ℝ) (G : Fin n → ℝ × ℝ → S) (k : Fin n) : Set S :=
  G k '' HS.wedge θ 0 (fun _ => 0) fun s => s - θ

/-- The axes and a translate of the diagonal bound a wedge. -/
theorem isShapeData_line {θ : ℝ} (hθ : 0 < θ) :
    HS.IsShapeData θ 0 (fun _ => 0) (fun s => s - θ) (Icc (-θ) 0) where
  convex := convex_Icc _ _
  zero_mem := ⟨by linarith, le_rfl⟩
  top_mem := ⟨by simp, by linarith⟩
  zero := sub_self θ
  corner := rfl
  diff_strand _ _ := differentiableAt_const _
  side _ _ := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  diff_graph _ _ _ _ := by fun_prop
  pos _ _ p hp := mul_pos_of_neg_of_neg (by linarith) (by nlinarith [hp.1])
  height_mem _ _ p hp := ⟨by nlinarith [hp.2], by nlinarith [hp.1]⟩
  flat _ _ := by simp

/-- The wedge lies in the closed triangle. -/
theorem mem_of_mem_wedge {θ : ℝ} (hθ : 0 < θ) {p : ℝ × ℝ}
    (hp : p ∈ HS.wedge θ 0 (fun _ => 0) fun s => s - θ) :
    p.1 ∈ Icc 0 θ ∧ p.2 ∈ Icc (-θ) 0 ∧ p.1 - θ ≤ p.2 := by
  obtain ⟨t, -, q, hq, h1, h2, h3⟩ := (isShapeData_line hθ).exists_of_mem_wedge hp
  have hp1 : p.1 ∈ Icc 0 θ := by
    rw [h1]
    constructor <;> nlinarith [hq.1, hq.2]
  refine ⟨hp1, h2, ?_⟩
  rw [abs_of_nonpos h2.2, abs_of_nonpos (by linarith [hp1.2])] at h3
  linarith

section Curve

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Where a curve lies on a line of coordinates it runs along the line. -/
theorem runsAlong_of_line {G : ℝ × ℝ → S} {g : S → ℝ × ℝ}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G) (ho : IsOpen (range G)) (hg : ∀ q, g (G q) = q)
    (hgs : ∀ x ∈ range G, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ g x) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, HeegaardFloer.velocity c s ≠ 0) {p v : ℝ × ℝ} (hp : G p ∈ range c)
    (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ∀ᶠ q in 𝓝 p, G q ∈ range c → L q = L p)
    (hker : ∀ w, L w = 0 → ∃ μ : ℝ, w = μ • v) : HS.RunsAlong G c p v := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨u, hu⟩ := hp
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  set γ : ℝ → S := fun φ => c (Circle.exp s * Circle.exp φ)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ := by
    have e : γ = (fun θ : ℝ => c (Circle.exp θ)) ∘ fun φ => s + φ :=
      funext fun φ => congrArg c (Circle.exp_add s φ).symm
    rw [e]
    exact hc.comp ((contDiff_const.add contDiff_id).contMDiff)
  have hγ0 : γ 0 = G p := by simp [γ, hu]
  have hev : ∀ᶠ φ in 𝓝 (0 : ℝ), γ φ ∈ range G :=
    hγ.continuous.continuousAt.eventually_mem (ho.mem_nhds (by rw [hγ0]; exact mem_range_self p))
  set q : ℝ → ℝ × ℝ := fun φ => g (γ φ)
  have hq0 : q 0 = p := by simp [q, hγ0, hg]
  have hGq : γ =ᶠ[𝓝 0] G ∘ q := hev.mono fun φ ⟨r, hr⟩ => by
    show γ φ = G (g (γ φ))
    rw [← hr, hg]
  have hqd : DifferentiableAt ℝ q 0 :=
    (((hgs _ (hγ0 ▸ mem_range_self p)).of_le (by simp)).comp (0 : ℝ) (hγ 0)).contDiffAt
      |>.differentiableAt one_ne_zero
  set w := deriv q 0
  have hq : HasDerivAt q w 0 := hqd.hasDerivAt
  have hne : w ≠ 0 := by
    intro h0
    refine hv (Circle.exp s) ?_
    have hd : DifferentiableAt ℝ (fun r => chartAt ℂ (c (Circle.exp s)) (G r)) (q 0) := by
      rw [hq0]
      refine (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
        (n := 1) (IsManifold.chart_mem_maximalAtlas (c (Circle.exp s)))
        (x := G p) (hu ▸ mem_chart_source ℂ _)).comp p
        ((hG.of_le (by simp)) p))).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun φ => chartAt ℂ (c (Circle.exp s)) (G (q φ))) 0 0 := by
      have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
      rw [h0, map_zero] at h2
      exact h2
    exact (h1.congr_of_eventuallyEq (hGq.mono fun φ hφ =>
      congrArg (chartAt ℂ (c (Circle.exp s))) hφ)).deriv
  have hLw : L w = 0 := by
    have h1 : HasDerivAt (fun φ => L (q φ)) (L w) 0 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
    have h2 : (fun φ => L (q φ)) =ᶠ[𝓝 0] fun _ => L p := by
      have ht : Tendsto q (𝓝 0) (𝓝 p) := hq0 ▸ hq.continuousAt
      filter_upwards [ht.eventually hL, hGq] with φ h3 h4
      exact h3 ⟨_, h4⟩
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (L p)).congr_of_eventuallyEq h2)
  obtain ⟨μ, hμ⟩ := hker w hLw
  exact ⟨Circle.exp s, hu, q, μ, fun h => hne (by rw [hμ, h, zero_smul]), hμ ▸ hq, hq0, hGq⟩

end Curve

namespace IsPushedTriple

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {θ : ℝ}
  {a b c : Fin n → Circle → S} {G : Fin n → ℝ × ℝ → S} {g : Fin n → S → ℝ × ℝ}
  (h : IsPushedTriple θ a b c G g)
include h

/-- The first coordinates of the triangle lie where the third family is known. -/
theorem fst_mem {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 θ) : p.1 ∈ Icc (-θ) (2 * θ) :=
  ⟨by linarith [hp.1, h.pos], by linarith [hp.2, h.pos]⟩

/-- Only the circle of its entry meets a triangle. -/
theorem eq_of_mem {k j : Fin n} {z : S} (hz : z ∈ smallTriangle θ G k)
    (hj : z ∈ range (a j) ∪ range (b j) ∪ range (c j)) : j = k := by
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨h1, -, -⟩ := mem_of_mem_wedge h.pos hp
  rcases hj with (hj | hj) | hj
  · exact ((h.mem_first k j p).1 hj).1
  · exact ((h.mem_second k j p).1 hj).1
  · exact ((h.mem_third k j p (h.fst_mem h1)).1 hj).1

/-- The triangles are disjoint. -/
theorem pairwise_disjoint : Pairwise (onFun Disjoint (smallTriangle θ G)) := fun _ _ hij =>
  (h.disjoint hij).mono (image_subset_range _ _) (image_subset_range _ _)

/-- **The region at an entry.** -/
theorem exists_translateRegion [PreconnectedSpace S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (k : Fin n) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      HS.IsTranslateRegion (circleSet a) (a k) (b k) (c k) (smallTriangle θ G k)
          (range (a k) ∩ smallTriangle θ G k) Φ Ψ φ ∧
        Ψ (-I) = G k (0, 0) ∧ Ψ I = G k (0, -θ) ∧ Ψ (-1) = G k (θ, 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ range (b k)) ∧
        ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ range (c k) := by
  have hθ := h.pos
  have hD := isShapeData_line hθ
  have hG := h.contMDiff k
  have hinj : Injective (G k) := (show LeftInverse (g k) (G k) from h.left_inv k).injective
  obtain ⟨Φ, Ψ, pos, hR, hcont, hmaps, hΨ, hx, hv, hy, hright, hupper, hlower⟩ :=
    HS.exists_wedgeRegion (W := univ) isOpen_univ ((hG.of_le (by simp)).contMDiffOn)
      hinj.injOn (fun p _ => h.bandArea_pos k p) hD (subset_univ _) (A := range (a k))
      (B := range (b k) ∪ range (c k))
      (fun p _ hpA => ((h.mem_first k k p).1 hpA).2)
      fun p hp hpB => hpB.imp (fun hb' => ((h.mem_second k k p).1 hb').2)
        fun hc' => ((h.mem_third k k p (h.fst_mem (mem_of_mem_wedge hθ hp).1)).1 hc').2
  have hK : IsCompact (smallTriangle θ G k) := by
    rw [smallTriangle, ← hR.image_eq]
    exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hR.inv_continuousOn
  set O : Set (ℝ × ℝ) := Ioo (-θ) (2 * θ) ×ˢ Ioo (-(2 * θ)) θ
  obtain ⟨φ, hφ, hsrc⟩ := Isotopy.exists_chart_of_injOn (G := G k)
    (K := Icc (-θ) (2 * θ) ×ˢ Icc (-(2 * θ)) θ) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(0, 0), by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith⟩
    hG.continuous.continuousOn hinj.injOn
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hsrc
  set P : Set (ℝ × ℝ) := Icc 0 θ ×ˢ Icc (-θ) 0
  have hPO : P ⊆ O := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsubP : HS.wedge θ 0 (fun _ => 0) (fun s => s - θ) ⊆ P := fun p hp =>
    ⟨(mem_of_mem_wedge hθ hp).1, (mem_of_mem_wedge hθ hp).2.1⟩
  have hd : ∀ s, deriv (fun s : ℝ => s - θ) s = 1 := fun s => by simp
  have hdir := HS.exists_wedgeDirections hφ (isOpen_Ioo.prod isOpen_Ioo) hPO
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    ((hG.of_le (by simp)).contMDiffOn) (mapsTo_iff_image_subset.2 hsrc)
    (fun p _ => h.bandArea_pos k p) hD hsubP hcont hmaps hΨ hv hy hright hupper hlower
    (by simpa using continuousOn_const)
    (by simp only [funext hd]; exact continuousOn_const)
    (by rw [hd]; exact one_pos) (α := a k) (β := b k) (γ := c k)
    (fun p _ _ hp => by
      simp only [deriv_const]
      refine runsAlong_of_line hG (h.isOpen_range k) (h.left_inv k) (h.contMDiffAt_inv k)
        (ha.contMDiff k) (ha.velocity_ne_zero k) ((h.mem_first k k p).2 ⟨rfl, hp⟩)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (Eventually.of_forall fun q hq => ?_)
        fun w hw => ⟨w.2, Prod.ext (by simpa using hw) (by simp)⟩
      show q.1 = p.1
      rw [((h.mem_first k k q).1 hq).2, hp])
    (fun p _ hp => by
      refine runsAlong_of_line hG (h.isOpen_range k) (h.left_inv k) (h.contMDiffAt_inv k)
        (hb.contMDiff k) (hb.velocity_ne_zero k) ((h.mem_second k k p).2 ⟨rfl, hp⟩)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (Eventually.of_forall fun q hq => ?_)
        fun w hw => ⟨w.1, Prod.ext (by simp) (by simpa using hw)⟩
      show q.2 = p.2
      rw [((h.mem_second k k q).1 hq).2, hp])
    (fun p hpw hp => by
      rw [hd]
      have hp1 := (mem_of_mem_wedge hθ hpw).1
      have hn : ∀ᶠ q in 𝓝 p, q.1 ∈ Icc (-θ) (2 * θ) :=
        continuous_fst.continuousAt.eventually_mem
          (Icc_mem_nhds (by linarith [hp1.1]) (by linarith [hp1.2]))
      refine runsAlong_of_line hG (h.isOpen_range k) (h.left_inv k) (h.contMDiffAt_inv k)
        (hc.contMDiff k) (hc.velocity_ne_zero k)
        ((h.mem_third k k p (h.fst_mem hp1)).2 ⟨rfl, hp⟩)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)
        (hn.mono fun q hq hqc => ?_)
        fun w hw => ⟨w.1, Prod.ext (by simp) (by simpa [sub_eq_zero] using hw)⟩
      show q.2 - q.1 = p.2 - p.1
      rw [((h.mem_third k k q hq).1 hqc).2, hp]
      ring)
  have hpm : ∀ z ∈ closedBall (0 : ℂ) 1, pos z ∈ HS.wedge θ 0 (fun _ => 0) fun s => s - θ := hmaps
  refine ⟨Φ, Ψ, φ,
    ⟨{ hR with side_right := fun z hz hzE => hR.side_right z hz hzE.1 },
      hK.inter_left (isCompact_range (ha.continuous k)).isClosed, subset_rfl, ?_, ?_, hφ, ?_,
      hdir⟩, ?_, ?_, ?_, fun z hz hre him => ?_, fun z hz hre him => ?_⟩
  · refine ⟨?_, hR.inv_mapsTo (by simp)⟩
    rw [hΨ _ (by simp), hx]
    exact (h.mem_first k k _).2 ⟨rfl, rfl⟩
  · rw [sdiff_eq_empty.2 fun z hz => ?_]
    · exact isClosed_empty
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz.1
    exact ⟨h.eq_of_mem hz.2 (Or.inl (Or.inl hj)) ▸ hj, hz.2⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hsrc ⟨p, hPO (hsubP hp), rfl⟩
  · rw [hΨ _ (by simp), hx]
  · rw [hΨ _ (by simp), hv, zero_sub]
  · rw [hΨ _ (by simp), hy]
  · rw [hΨ z (mem_closedBall_zero_iff.2 hz.le)]
    exact (h.mem_second k k _).2 ⟨rfl, hlower z hz hre him⟩
  · have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [hΨ z hzb]
    exact (h.mem_third k k _ (h.fst_mem (mem_of_mem_wedge hθ (hmaps hzb)).1)).2
      ⟨rfl, hupper z hz hre him⟩

/-- A region at an entry is a triangular region of the whole families. -/
theorem isTriangleRegion {k : Fin n} {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (hreg : HS.IsTranslateRegion (circleSet a) (a k) (b k) (c k) (smallTriangle θ G k)
      (range (a k) ∩ smallTriangle θ G k) Φ Ψ φ) :
    IsTriangleRegion (smallTriangle θ G k) (⋃ j, range (a j))
      ((⋃ j, range (b j)) ∪ ⋃ j, range (c j)) Φ Ψ :=
  { hreg.region with
    side_right := fun q hq hqA => hreg.region.side_right q hq (by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hqA
      exact ⟨h.eq_of_mem hq (Or.inl (Or.inl hj)) ▸ hj, hq⟩)
    side_left := fun q hq hqB => hreg.region.side_left q hq (by
      rcases hqB with hqB | hqB <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hqB
      · exact Or.inl (h.eq_of_mem hq (Or.inl (Or.inr hj)) ▸ hj)
      · exact Or.inr (h.eq_of_mem hq (Or.inr hj) ▸ hj)) }

end IsPushedTriple

/-! ### In a diagram -/

variable {D : MultiDiagram 3} {θ : ℝ} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {g : Fin D.d → D.Surface → ℝ × ℝ}

variable (D θ G) in
/-- The points off the triangles and the circles. -/
def offTriangles : Set D.Surface :=
  (⋃ k, smallTriangle θ G k)ᶜ ∩ (⋃ l, familySet D.curve l)ᶜ

/-- A point of a coordinate domain off the third family near an entry lies on a circle only on an
axis. -/
theorem IsPushedTriple.notMem_familySet
    (h : IsPushedTriple θ (D.curve 0) (D.curve 1) (D.curve 2) G g) {k : Fin D.d} {q : ℝ × ℝ}
    (hq : q.1 ∈ Icc (-θ) (2 * θ)) (h1 : q.1 ≠ 0) (h2 : q.2 ≠ 0) (h3 : q.2 ≠ q.1 - θ) :
    G k q ∉ ⋃ l, familySet D.curve l := fun hm => by
  obtain ⟨l, hl⟩ := mem_iUnion.1 hm
  obtain ⟨j, hj⟩ := mem_iUnion.1 hl
  fin_cases l
  · exact h1 ((h.mem_first k j q).1 hj).2
  · exact h2 ((h.mem_second k j q).1 hj).2
  · exact h3 ((h.mem_third k j q hq).1 hj).2

/-- **The domains outside determine all.**  A multi-periodic domain that vanishes off the
triangles vanishes off the circles. -/
theorem eq_zero_of_eq_zero_offTriangles
    (h : IsPushedTriple θ (D.curve 0) (D.curve 1) (D.curve 2) G g) {φ : D.Surface → ℤ}
    (hφ : D.IsMultiPeriodicDomain φ) (h0 : ∀ p ∈ offTriangles D θ G, φ p = 0) {p : D.Surface}
    (hp : p ∉ ⋃ l, familySet D.curve l) : φ p = 0 := by
  by_cases hK : p ∈ ⋃ k, smallTriangle θ G k
  swap
  · exact h0 p ⟨hK, hp⟩
  obtain ⟨k, r, hr, rfl⟩ := mem_iUnion.1 hK
  have hθ := h.pos
  obtain ⟨hr1, hr2, hr3⟩ := mem_of_mem_wedge hθ hr
  set T : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.2 < 0 ∧ q.1 - θ < q.2}
  have hTconv : Convex ℝ T := by
    rintro p ⟨p1, p2, p3⟩ q ⟨q1, q2, q3⟩ a b ha hb hab
    simp only [T, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    rcases ha.lt_or_eq with ha | rfl
    · have e : θ = a * θ + b * θ := by rw [← add_mul, hab, one_mul]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_pos ha p1, mul_nonneg hb q1.le,
        mul_pos ha (sub_pos.2 p2), mul_nonneg hb (sub_nonneg.2 q2.le),
        mul_pos ha (sub_pos.2 p3), mul_nonneg hb (sub_nonneg.2 q3.le)]
    · obtain rfl : b = 1 := by simpa using hab
      simp [q1, q2, q3]
  have hrT : r ∈ T := by
    refine ⟨hr1.1.lt_of_ne' ?_, hr2.2.lt_of_ne ?_, hr3.lt_of_ne ?_⟩ <;> intro e <;> apply hp
    · exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨k, (h.mem_first k k r).2 ⟨rfl, e⟩⟩⟩
    · exact mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨k, (h.mem_second k k r).2 ⟨rfl, e⟩⟩⟩
    · exact mem_iUnion.2
        ⟨2, mem_iUnion.2 ⟨k, (h.mem_third k k r (h.fst_mem hr1)).2 ⟨rfl, e.symm⟩⟩⟩
  have hAB : (⋃ c, range (D.curve 0 c)) ∪ ⋃ j ∈ {j : Fin 3 | j ≠ 0}, ⋃ c, range (D.curve j c) =
      ⋃ l, familySet D.curve l := by
    refine Subset.antisymm (union_subset (fun x hx => mem_iUnion.2 ⟨0, hx⟩)
      (iUnion₂_subset fun j _ x hx => mem_iUnion.2 ⟨j, hx⟩)) fun x hx => ?_
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    rcases eq_or_ne l 0 with rfl | hne
    exacts [Or.inl hl, Or.inr (mem_biUnion hne hl)]
  have hconst : ∀ q ∈ T, φ (G k q) = φ (G k r) := fun q hq => by
    have hsub : G k '' T ⊆ (⋃ l, familySet D.curve l)ᶜ := by
      rintro _ ⟨s, ⟨h1, h2, h3⟩, rfl⟩
      exact h.notMem_familySet ⟨by linarith, by linarith⟩ h1.ne' h2.ne h3.ne'
    refine (hφ 0).1 (G k r) ⟨mem_univ _, by rw [hAB]; exact hp⟩ (G k q) ?_
    rw [← compl_eq_univ_sdiff, hAB]
    exact (hTconv.isPreconnected.image _
      (h.contMDiff k).continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hrT) hsub (mem_image_of_mem _ hq)
  -- the four quarters at the corner
  obtain ⟨U, hU, hpU, f₁, f₂, hf₁, hf₂, hsum⟩ := hφ.isSplit 0 (G k (0, 0))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1
    ((h.contMDiff k).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU))
  set s := min ε θ / 4
  have hs : 0 < s := by positivity
  have hs4 : 4 * s = min ε θ := by simp only [s]; ring
  have hsε : s < ε := by linarith [min_le_left ε θ]
  have hsθ : 4 * s ≤ θ := by linarith [min_le_right ε θ]
  set Q : Set (ℝ × ℝ) := Icc (-s) s ×ˢ Icc (-s) s
  have hQU : ∀ q ∈ Q, G k q ∈ U := fun q hq => hεU <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hA : ∀ q ∈ Q, (G k q ∈ ⋃ c, range (D.curve 0 c)) → q.1 = 0 := fun q _ hq => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    exact ((h.mem_first k j q).1 hj).2
  have hB : ∀ q ∈ Q, (G k q ∈ ⋃ j ∈ {j : Fin 3 | j ≠ 0}, ⋃ c, range (D.curve j c)) →
      q.2 = 0 := fun q hq hq' => by
    obtain ⟨l, hl, hlq⟩ := mem_iUnion₂.1 hq'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hlq
    fin_cases l
    · exact absurd rfl hl
    · exact ((h.mem_second k j q).1 hj).2
    · have := ((h.mem_third k j q ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩).1 hj).2
      linarith [hq.1.2, hq.2.1, hq.2.2]
  have hline : ∀ {f : D.Surface → ℤ} {X : Set D.Surface} {a b : ℝ × ℝ},
      ContinuousOn f (U \ X) → segment ℝ a b ⊆ Q → (∀ q ∈ segment ℝ a b, G k q ∉ X) →
      f (G k a) = f (G k b) := fun hf hab hX => by
    refine eq_of_continuousOn_of_isPreconnected hf
      ((convex_segment _ _).isPreconnected.image _ (h.contMDiff k).continuous.continuousOn)
      (by rintro _ ⟨q, hq, rfl⟩; exact ⟨hQU q (hab hq), hX q hq⟩)
      (mem_image_of_mem _ (left_mem_segment ℝ _ _)) (mem_image_of_mem _ (right_mem_segment ℝ _ _))
  have hQc : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
  have hcorner : ∀ x y : ℝ, (x = s ∨ x = -s) → (y = s ∨ y = -s) → (x, y) ∈ Q := fun x y hx hy => by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hside₁ : ∀ x : ℝ, x = s ∨ x = -s → f₁ (G k (x, s)) = f₁ (G k (x, -s)) := fun x hx => by
    refine hline hf₁ (hQc.segment_subset (hcorner x s hx (Or.inl rfl))
      (hcorner x (-s) hx (Or.inr rfl))) fun q hq hm => ?_
    have hq1 : q.1 = x := by
      obtain ⟨a, b, -, -, hab, rfl⟩ := hq
      simp [← add_mul, hab]
    have := hA q (hQc.segment_subset (hcorner x s hx (Or.inl rfl))
      (hcorner x (-s) hx (Or.inr rfl)) hq) hm
    rcases hx with rfl | rfl <;> linarith
  have hside₂ : ∀ y : ℝ, y = s ∨ y = -s → f₂ (G k (s, y)) = f₂ (G k (-s, y)) := fun y hy => by
    refine hline hf₂ (hQc.segment_subset (hcorner s y (Or.inl rfl) hy)
      (hcorner (-s) y (Or.inr rfl) hy)) fun q hq hm => ?_
    have hq2 : q.2 = y := by
      obtain ⟨a, b, -, -, hab, rfl⟩ := hq
      simp [← add_mul, hab]
    have := hB q (hQc.segment_subset (hcorner s y (Or.inl rfl) hy)
      (hcorner (-s) y (Or.inr rfl) hy) hq) hm
    rcases hy with rfl | rfl <;> linarith
  have hval : ∀ x y : ℝ, (x = s ∨ x = -s) → (y = s ∨ y = -s) →
      φ (G k (x, y)) = f₁ (G k (x, y)) + f₂ (G k (x, y)) := fun x y hx hy => by
    refine hsum _ ⟨hQU _ (hcorner x y hx hy), fun hm => ?_⟩
    rcases hm with hm | hm
    · have := hA _ (hcorner x y hx hy) hm
      rcases hx with rfl | rfl <;> simp at this <;> linarith
    · have := hB _ (hcorner x y hx hy) hm
      rcases hy with rfl | rfl <;> simp at this <;> linarith
  have hzero : ∀ x y : ℝ, (x = s ∨ x = -s) → (y = s ∨ y = -s) → (x = -s ∨ y = s) →
      φ (G k (x, y)) = 0 := fun x y hx hy hxy => by
    refine h0 _ ⟨fun hm => ?_, h.notMem_familySet ?_ ?_ ?_ ?_⟩
    · obtain ⟨l, q, hq, he⟩ := mem_iUnion.1 hm
      obtain rfl : l = k := by_contra fun hne =>
        disjoint_left.1 (h.disjoint hne) ⟨q, he⟩ (mem_range_self _)
      have := (show LeftInverse (g l) (G l) from h.left_inv l).injective he
      subst this
      obtain ⟨g1, g2, -⟩ := mem_of_mem_wedge hθ hq
      rcases hxy with rfl | rfl
      · linarith [g1.1]
      · linarith [g2.2]
    · rcases hx with rfl | rfl <;> constructor <;> dsimp only <;> linarith
    · rcases hx with rfl | rfl <;> dsimp only <;> linarith
    · rcases hy with rfl | rfl <;> dsimp only <;> linarith
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> dsimp only <;> linarith
  have hin : ((s, -s) : ℝ × ℝ) ∈ T := ⟨hs, by linarith, by dsimp only; linarith⟩
  rw [← hconst _ hin, hval s (-s) (Or.inl rfl) (Or.inr rfl)]
  have e1 := hzero s s (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  have e2 := hzero (-s) s (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  have e3 := hzero (-s) (-s) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  rw [hval s s (Or.inl rfl) (Or.inl rfl)] at e1
  rw [hval (-s) s (Or.inr rfl) (Or.inl rfl)] at e2
  rw [hval (-s) (-s) (Or.inr rfl) (Or.inr rfl)] at e3
  linarith [hside₁ s (Or.inl rfl), hside₁ (-s) (Or.inr rfl), hside₂ s (Or.inl rfl),
    hside₂ (-s) (Or.inr rfl)]

/-- The points off the triangles and the circles are dense off the triangles. -/
theorem compl_subset_closure_offTriangles (hK : ∀ k, IsClosed (smallTriangle θ G k)) :
    (⋃ k, smallTriangle θ G k)ᶜ ⊆ closure (offTriangles D θ G) :=
  D.dense_compl_curves.open_subset_closure_inter (isClosed_iUnion_of_finite hK).isOpen_compl

/-- **The triangle.**  The products of the vertices of the small triangles are generators joined
by one triangle of the complex structure in the classes of multiplicity zero off the triangles,
and it has index zero. -/
theorem exists_triangle_offTriangles
    (h : IsPushedTriple θ (D.curve 0) (D.curve 1) (D.curve 2) G g) :
    ∃ (Φ : Fin D.d → D.Surface → ℂ)
      (Ψ : Fin D.d → ℂ → D.Surface) (φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ)
      (x : D.Generator 0 1) (y : D.Generator 1 2) (v : D.Generator 0 2)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hu : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
        (torus (range ∘ D.curve 2)) x.1 y.1 v.1 u),
      (∀ k, HS.IsTranslateRegion (circleSet (D.curve 0)) (D.curve 0 k) (D.curve 1 k)
        (D.curve 2 k) (smallTriangle θ G k) (range (D.curve 0 k) ∩ smallTriangle θ G k) (Φ k)
        (Ψ k) (φ k)) ∧
      (∀ k, ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ k z ∈ ⋃ j, range (D.curve 1 j)) ∧
      (∀ k, ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ k z ∈ ⋃ j, range (D.curve 2 j)) ∧
      x.1 = SymmetricProductSpace.mk (fun k => G k (0, 0)) ∧
      y.1 = SymmetricProductSpace.mk (fun k => G k (θ, 0)) ∧
      v.1 = SymmetricProductSpace.mk (fun k => G k (0, -θ)) ∧
      (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) ∧
      IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
        (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v) 0 ∧
      (∀ p ∈ offTriangles D θ G,
        IsTriangleMultiplicity p (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v) 0) ∧
      {w | ∃ χ : D.TriClass x y v, (∀ p ∈ offTriangles D θ G, IsTriangleMultiplicity p χ 0) ∧
        w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) χ} = {u} := by
  choose Φ Ψ φ hreg h1 h2 h3 hside₁ hside₂ using fun k => h.exists_translateRegion
    (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) k
  have hK : ∀ k, IsClosed (smallTriangle θ G k) := fun k =>
    ((hreg k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hreg k).region.inv_continuousOn).isClosed
  have hθ := h.pos
  have hth : ∀ k (q : ℝ × ℝ), q.1 ∈ Icc 0 θ → q.2 = q.1 - θ → G k q ∈ range (D.curve 2 k) :=
    fun k q hq e => (h.mem_third k k q (h.fst_mem hq)).2 ⟨rfl, e⟩
  let x : D.Generator 0 1 := ⟨SymmetricProductSpace.mk fun k => G k (0, 0),
    ⟨_, fun k => (h.mem_first k k _).2 ⟨rfl, rfl⟩, rfl⟩,
    ⟨_, fun k => (h.mem_second k k _).2 ⟨rfl, rfl⟩, rfl⟩⟩
  let y : D.Generator 1 2 := ⟨SymmetricProductSpace.mk fun k => G k (θ, 0),
    ⟨_, fun k => (h.mem_second k k _).2 ⟨rfl, rfl⟩, rfl⟩,
    ⟨_, fun k => hth k (θ, 0) ⟨hθ.le, le_rfl⟩ (by simp), rfl⟩⟩
  let v : D.Generator 0 2 := ⟨SymmetricProductSpace.mk fun k => G k (0, -θ),
    ⟨_, fun k => (h.mem_first k k _).2 ⟨rfl, rfl⟩, rfl⟩,
    ⟨_, fun k => hth k (0, -θ) ⟨le_rfl, hθ.le⟩ (by simp), rfl⟩⟩
  obtain ⟨u, hu, huz, hind, hmult, huniq⟩ := HS.exists_translateTriangle
    (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) 1 hreg
    h.pairwise_disjoint
    (fun k z hz hm => by
      rcases hm with hm | hm <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      · exact Or.inl (h.eq_of_mem hz (Or.inl (Or.inr hj)) ▸ hj)
      · exact Or.inr (h.eq_of_mem hz (Or.inr hj) ▸ hj))
    (x := x.1) (y := y.1) (v := v.1) (D := offTriangles D θ G)
    (congrArg SymmetricProductSpace.mk (funext fun k => (h1 k).symm)) (congrArg SymmetricProductSpace.mk (funext fun k => (h3 k).symm))
    (congrArg SymmetricProductSpace.mk (funext fun k => (h2 k).symm)) (compl_subset_closure_offTriangles hK)
    (fun p hp hm => hp.2 <| mem_iUnion.2 <| by
      rcases hm with (hm | hm) | hm
      exacts [⟨0, hm⟩, ⟨1, hm⟩, ⟨2, hm⟩])
    fun p hp k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)
  exact ⟨Φ, Ψ, φ, x, y, v, u, hu, hreg,
    fun k z h1 h2 h3 => mem_iUnion.2 ⟨k, hside₁ k z h1 h2 h3⟩,
    fun k z h1 h2 h3 => mem_iUnion.2 ⟨k, hside₂ k z h1 h2 h3⟩, rfl, rfl, rfl, huz, hind, hmult, huniq⟩

end FloerAnalysis.MinusParity

end
