/-
Chart families along the triangles of a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiagramFlattening
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBounds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartExists
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceDecay
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSetting

/-!
# Chart families along the triangles of a multi-diagram

Charts at the three vertices make one of the two tori there the real and the other the imaginary
vectors, so a triangle of a multi-diagram that is smooth off the vertices has static coordinates,
hence a chart family in which it is small.  If it lies in a piece it decays there, so it is a
section.  In particular every smooth triangle of a family is a section of some chart family.

## Main results

* `FloerAnalysis.stripForm_mem_openEdge`: the edges of a triangle.
* `FloerAnalysis.MultiAnalyticData.exists_triangleData`: the data of static coordinates.
* `FloerAnalysis.MultiAnalyticData.exists_sectionChart_triangle`: a chart family with a small
  section.
* `FloerAnalysis.MultiAnalyticData.hasTriangleCharts`: the property.
-/

open Set Filter Metric Complex
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The strip form of a triangle carries the three edges to the three sets. -/
theorem stripForm_mem_openEdge {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (a : Fin 3)
    {p : ℝ × ℝ} (hp : p ∈ openEdge a) : stripForm u p ∈ ![Tα, Tβ, Tγ] a := by
  obtain ⟨-, -, -, hα, hβ, hγ⟩ := hu
  obtain ⟨s, t⟩ := p
  set w : ℂ := Complex.equivRealProdCLM.symm (s, t) with hw
  have hre : w.re = s := StripDisc.re_equivRealProdCLM_symm _
  have him : w.im = t := StripDisc.im_equivRealProdCLM_symm _
  rw [StripDisc.stripForm_eq, ← hw]
  fin_cases a <;> simp [openEdge] at hp ⊢
  · obtain rfl := hp
    rw [StripDisc.diskExtension_apply (StripDisc.stripMap_mem_closedBall (by rw [hre]; simp))]
    exact hα _ (norm_stripMap_of_re_eq_one hre) (re_stripMap_pos_of_re_eq_one hre).le
  · obtain ⟨rfl, ht⟩ := hp
    have hI : w.re ∈ Icc (0 : ℝ) 1 := by rw [hre]; simp
    rw [StripDisc.diskExtension_apply (StripDisc.stripMap_mem_closedBall hI)]
    exact hβ _ (norm_stripMap_of_re_eq_zero hre) (re_stripMap_neg_of_re_eq_zero hre).le
      ((im_stripMap_neg_iff hI).2 (him.symm ▸ ht)).le
  · obtain ⟨rfl, ht⟩ := hp
    have hI : w.re ∈ Icc (0 : ℝ) 1 := by rw [hre]; simp
    rw [StripDisc.diskExtension_apply (StripDisc.stripMap_mem_closedBall hI)]
    exact hγ _ (norm_stripMap_of_re_eq_zero hre) (re_stripMap_neg_of_re_eq_zero hre).le
      ((im_stripMap_pos_iff hI).2 (him.symm ▸ ht)).le

/-- Forgetting the vertex at `-1` a triangle is a disc. -/
theorem IsWhitneyTriangle.isWhitneyDisk_union {X : Type*} [TopologicalSpace X]
    {Tα Tβ Tγ : Set X} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) : IsWhitneyDisk Tα (Tβ ∪ Tγ) x v u :=
  ⟨hu.1, hu.2.2.1, hu.2.2.2.1, fun z h1 h2 => (le_total (z : ℂ).im 0).elim
    (fun h => Or.inl (hu.2.2.2.2.1 z h1 h2 h)) fun h => Or.inr (hu.2.2.2.2.2 z h1 h2 h)⟩

/-- Each vertex of a triangle lies in the sets of its two edges. -/
theorem IsWhitneyTriangle.vertices_mem_inter {X : Type*} [TopologicalSpace X]
    {Tα Tβ Tγ : Set X} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) : x ∈ Tα ∩ Tβ ∧ y ∈ Tβ ∩ Tγ ∧ v ∈ Tα ∩ Tγ := by
  obtain ⟨hx, hy, hv, hα, hβ, hγ⟩ := hu
  rw [← hx ⟨-I, by simp⟩ rfl, ← hy ⟨-1, by simp⟩ rfl, ← hv ⟨I, by simp⟩ rfl]
  exact ⟨⟨hα _ (by simp) (by simp), hβ _ (by simp) (by simp) (by simp)⟩,
    ⟨hβ _ (by simp) (by simp) (by simp), hγ _ (by simp) (by simp) (by simp)⟩,
    ⟨hα _ (by simp) (by simp), hγ _ (by simp) (by simp) (by simp)⟩⟩

/-- The vectors that multiplication by `I` makes real. -/
def imaginarySubspace (d : ℕ) : Submodule ℝ (Fin d → ℂ) :=
  (CR.realSubspace d).comap (Complex.I • (LinearMap.id : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)))

/-- The imaginary vectors have dimension `d`. -/
theorem le_finrank_imaginarySubspace (d : ℕ) :
    d ≤ Module.finrank ℝ (imaginarySubspace d) := by
  let f : CR.realSubspace d →ₗ[ℝ] imaginarySubspace d :=
    ((Complex.I • (LinearMap.id : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))).comp
      (CR.realSubspace d).subtype).codRestrict _ fun v k => by
        have := v.2 k
        simp [this]
  have hf : Function.Injective f := fun v w h =>
    Subtype.ext (smul_right_injective _ Complex.I_ne_zero (congrArg Subtype.val h))
  exact finrank_realSubspace.ge.trans (LinearMap.finrank_le_finrank_of_injective hf)

/-- Only zero is real and imaginary. -/
theorem disjoint_real_imaginarySubspace (d : ℕ) :
    Disjoint (CR.realSubspace d) (imaginarySubspace d) :=
  Submodule.disjoint_def.2 fun v hr hi => funext fun k =>
    Complex.ext (by have := hi k; simpa using this) (hr k)

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
include Δ hij hjl hil

/-- **The data of static coordinates.**  Charts at the three vertices flatten the tori there to
the real and the imaginary vectors. -/
theorem exists_triangleData
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle) :
    ∃ e S, IsTriangleData ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l)] ![x, y, v] (stripForm u) e S ∧
      S 2 0 = CR.realSubspace D.d ∧ S 2 2 = imaginarySubspace D.d := by
  obtain ⟨mx, my, mv⟩ := hu.vertices_mem_inter
  obtain ⟨ex, hex, hxe, hx0, hxf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData i j hij).toNearlySymmetricData hJp ⟨x, mx⟩
  obtain ⟨ey, hey, hye, hy0, hyf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData j l hjl).toNearlySymmetricData hJp ⟨y, my⟩
  obtain ⟨ev, hev, hve, hv0, hvf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData i l hil).toNearlySymmetricData hJp ⟨v, mv⟩
  set re := CR.realSubspace D.d
  set im := imaginarySubspace D.d
  have hfr : D.d ≤ Module.finrank ℝ re := finrank_realSubspace.ge
  have hfi : D.d ≤ Module.finrank ℝ im := le_finrank_imaginarySubspace D.d
  obtain ⟨hv, hx⟩ : (∀ U ∈ 𝓝 v, ∃ M, ∀ q ∈ strip, M ≤ q.2 → stripForm u q ∈ U) ∧
      ∀ U ∈ 𝓝 x, ∃ M, ∀ q ∈ strip, q.2 ≤ -M → stripForm u q ∈ U := by
    refine ⟨fun U hU => ?_, fun U hU => ?_⟩
    · obtain ⟨M, hM⟩ := StripDisc.exists_mapsTo_halfStrip_top hu.isWhitneyDisk_union hU
      exact ⟨M, fun q hq hqM => hM ⟨hq.1, hqM⟩⟩
    · obtain ⟨M, hM⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu.isWhitneyDisk_union hU
      exact ⟨M, fun q hq hqM => by simpa using hM (x := (q.1, -q.2)) ⟨hq.1, le_neg.1 hqM⟩⟩
  refine ⟨![ex, ey, ev], ![![re, im, re], ![re, re, im], ![re, re, im]],
    ⟨StripDisc.continuousOn_stripForm u, contMDiffOn_stripForm_triangle hsm, ?_,
      fun a p hp => stripForm_mem_openEdge hu a hp, hx, hv, fun k => ?_, fun k => ?_, fun k => ?_,
      fun a => ?_, fun k a hne z hz => ?_, fun k a _ => ?_, ?_⟩, rfl, rfl⟩
  · rw [StripDisc.stripForm_eq, map_zero, stripMap_zero_eq,
      StripDisc.diskExtension_apply (by simp : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1)]
    exact hu.2.1 _ rfl
  · fin_cases k
    exacts [⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩,
      ⟨contMDiffOn_of_mem_maximalAtlas hey, contMDiffOn_symm_of_mem_maximalAtlas hey⟩,
      ⟨contMDiffOn_of_mem_maximalAtlas hev, contMDiffOn_symm_of_mem_maximalAtlas hev⟩]
  · fin_cases k
    exacts [hxe, hye, hve]
  · fin_cases k
    exacts [hx0, hy0, hv0]
  · fin_cases a
    exacts [GLUA.isFlattened_lowerTorus (Δ.pairData i j hij).toNearlySymmetricData hJp,
      GLUA.isFlattened_upperTorus (Δ.pairData i j hij).toNearlySymmetricData hJp,
      GLUA.isFlattened_upperTorus (Δ.pairData i l hil).toNearlySymmetricData hJp]
  · fin_cases k <;> fin_cases a <;> first
      | exact absurd rfl hne
      | exact (hxf z hz).1 | exact (hxf z hz).2 | exact (hyf z hz).1 | exact (hyf z hz).2
      | exact (hvf z hz).1 | exact (hvf z hz).2
  · fin_cases k <;> fin_cases a <;> first | exact hfr | exact hfi
  · exact disjoint_real_imaginarySubspace D.d

/-- **A chart family along a triangle.**  A triangle of a piece that is smooth off the vertices
is a section of a chart family, of at most a quarter of the radius. -/
theorem exists_sectionChart_triangle
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {x y v : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {K : ℝ} (hK : 0 < K) (hpc : IsPieceTriangle e x y v K u) :
    ∃ Φ Ψ V W₀ ρ R, IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v Φ Ψ V W₀ ρ R ∧
      ∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u ∧
          ∀ q ∈ triangleStrip, ‖Punctured.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨c, S, hd, hS₁, hS₀⟩ := Δ.exists_triangleData hij hjl hil hJp hu hsm
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation D.d
  obtain ⟨Ω, κ, Γ, F, O, R, δ, ε, hF, -⟩ := hd.exists_coordinates_top hA (fun s _ => hAinj s)
    (by rw [hS₁]; intro w hw; rw [hA₁]; exact hw) (by rw [hS₀]; exact fun w hw => hA₀ w hw)
  obtain ⟨ρ, hρ, h⟩ := hF.exists_chart hd
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨Φ, Ψ, W₀, P, hΦ, -, -, -, hread⟩ :=
    h (R₀ + 1) (lt_add_one R₀) (δ / 2) ⟨half_pos hF.delta_pos, le_rfl⟩
  have hr : ρ / 4 < ρ := by linarith
  obtain ⟨K', hK', hdecay⟩ := hΦ.exists_piece_decay he hK hr
  obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := isSpaced_zero) (p := p) hp' hK'
    (one_div_pos.2 hK) (hdecay u hu hsm hpc hread)
  rw [puncturedStrip_zero] at hξ
  exact ⟨Φ, Ψ, _, W₀, ρ, _, hΦ, ξ, ⟨⟨ρ / 4, hr, fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩,
    fun q hq => by rw [hξ hq]; exact (hΦ.right_inv _ (hread q hq).1).2.symm⟩,
    fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩

/-- **Every smooth triangle of a family is a section of some chart family.** -/
theorem hasTriangleCharts
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (T : ℝ) :
    HasTriangleCharts (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T p := by
  intro J x y v u hs
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  obtain ⟨mx, my, mv⟩ := hs.1.vertices_mem_inter
  obtain ⟨-, hx, hy, hv⟩ := Δ.triangle_regularity hij hjl hil hab hbc hac J.2 (x := ⟨x, mx⟩)
    (y := ⟨y, my⟩) (v := ⟨v, mv⟩) (ψ := Quot.mk _ ⟨u, hs.1⟩)
    ⟨hs.1, rfl, hs.2.1.mono hball, hs.2.2⟩
  rw [← stripForm_eq_cornerForm] at hx hv
  obtain ⟨K, hK, hpc⟩ := exists_isPieceTriangle (he i l hil).contMDiff hs.2.1 hx hy hv
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, -⟩ := Δ.exists_sectionChart_triangle hij hjl hil hab
    (he i l hil) hp' hs.1 hs.2.1 hK hpc
  exact ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩

end MultiAnalyticData

end FloerAnalysis
