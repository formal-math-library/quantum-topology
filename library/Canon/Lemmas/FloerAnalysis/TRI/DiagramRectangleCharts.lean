/-
Chart families along the rectangles of a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiagramFlattening
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartExists
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCornerPaths
import Canon.Lemmas.FloerAnalysis.TRI.RectangleRegularity

/-!
# Chart families along the rectangles of a multi-diagram

Charts at the four vertices make one of the two tori there the real and the other the imaginary
vectors, so a holomorphic rectangle of a multi-diagram has static coordinates along it, also when
it has a nearby height and is read through the translation in the band, hence a chart family in
which it has small values.

## Main results

* `FloerAnalysis.stripForm_mem_rectangleOpenEdge`: the edges of a rectangle.
* `FloerAnalysis.MultiAnalyticData.exists_rectangleData`: the data of static coordinates.
* `FloerAnalysis.MultiAnalyticData.exists_rectangleChart`: a chart family along a rectangle.
-/

open Set Filter Metric Complex
open scoped Manifold ContDiff Topology Real
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The strip form of a holomorphic rectangle carries the four edges to the four sets. -/
theorem stripForm_mem_rectangleOpenEdge {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {h : ℝ}
    {J : ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsHolomorphicRectangle Ta Tb Tc Td h J (diskExtension u)) (a : Fin 4) {p : ℝ × ℝ}
    (hp : p ∈ rectangleOpenEdge h a) : stripForm u p ∈ ![Ta, Tb, Tc, Td] a := by
  obtain ⟨s, t⟩ := p
  show diskExtension u (stripMap (s + t * I)) ∈ _
  fin_cases a <;> simp [rectangleOpenEdge] at hp ⊢
  · subst hp
    exact hu.edge_right _ (norm_stripMap_of_re_eq_one (by simp))
      (re_stripMap_pos_of_re_eq_one (by simp)).le
  · obtain ⟨rfl, ht⟩ := hp
    simpa using hu.edge_lower t ht.le
  · obtain ⟨rfl, ht, ht'⟩ := hp
    simpa using hu.edge_middle t ht.le ht'.le
  · obtain ⟨rfl, ht⟩ := hp
    simpa using hu.edge_upper t ht.le

/-- The strip form of a holomorphic rectangle is smooth off the punctures. -/
theorem contMDiffOn_stripForm_rectangle {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {h : ℝ}
    {J : ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsHolomorphicRectangle Ta Tb Tc Td h J (diskExtension u)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) (rectangleStrip h) := by
  rw [stripForm_eq_cornerForm]
  refine hu.smooth.comp
    (fun q hq => (contDiffAt_discChart_coord hq.1.1).contMDiffAt.contMDiffWithinAt)
    fun p hp => ?_
  show discChart 1 (p.1 + p.2 * I) ∈ closedBall 0 1 \ rectangleCorners h
  rw [discChart, one_mul]
  refine ⟨StripDisc.stripMap_mem_closedBall (by simpa using hp.1.1),
    stripMap_notMem_rectangleCorners hp.1.1 fun hs => ?_⟩
  have h2 := hp.2
  simp only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h2
  constructor <;> intro e <;> apply h2
  exacts [Or.inl ⟨hs, e⟩, Or.inr ⟨hs, e⟩]

/-- The translation in the band carries the open edges to those of the moved height. -/
theorem bandPoint_mem_rectangleOpenEdge {h δ : ℝ} (hh : 0 < h) (hδ : |δ| < bandRadius h)
    {a : Fin 4} {p : ℝ × ℝ} (hp : p ∈ rectangleOpenEdge h a) :
    bandPoint h δ p ∈ rectangleOpenEdge (h + δ) a := by
  obtain ⟨s, t⟩ := p
  have hm := strictMono_bandPoint_snd hh hδ
  have h0 : rectangleBandWeight h 0 = 0 := bandWeight_eq_zero hh (Or.inl (by linarith))
  have h1 : rectangleBandWeight h h = 1 := bandWeight_eq_one hh ⟨by linarith, by linarith⟩
  fin_cases a <;> simp [rectangleOpenEdge, bandPoint] at hp ⊢
  · exact hp
  · exact ⟨hp.1, by simpa [h0] using hm hp.2⟩
  · exact ⟨hp.1, by simpa [h0] using hm hp.2.1, by simpa [h1] using hm hp.2.2⟩
  · exact ⟨hp.1, by simpa [h1] using hm hp.2⟩

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
  {J : ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  {h δ : ℝ} (hh : 0 < h) {x y z v : SymmetricProductSpace D.Surface D.d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
include Δ hij hjl hlo hio hJp hh

/-- **The data of static coordinates** along a rectangle of the height `h + δ` read through the
translation in the band.  Charts at the four vertices flatten the tori there to the real and the
imaginary vectors. -/
theorem exists_rectangleData (hδ : |δ| < bandRadius h)
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + δ))) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x y z v) u)
    (hhol : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h + δ) J (diskExtension u)) :
    ∃ e S, IsRectangleData (d := D.d) h ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l), torus (range ∘ D.curve o)] ![x, y, z, v]
        (fun p => stripForm u (bandPoint h δ p)) e S ∧
      (S 0 0 = CR.realSubspace D.d ∧ S 0 1 = imaginarySubspace D.d) ∧
      S 3 0 = CR.realSubspace D.d ∧ S 3 3 = imaginarySubspace D.d := by
  have hf : ∀ {w : ℂ} (hw : ‖w‖ = 1),
      diskExtension u w = u ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ := fun _ =>
    StripDisc.diskExtension_apply _
  obtain ⟨hI, hnI⟩ : ‖(I : ℂ)‖ = 1 ∧ ‖(-I : ℂ)‖ = 1 := by simp
  have hpoint : ∀ t : ℝ, stripForm u (0, t) = u (heightPoint t) := fun t => by
    show diskExtension u (stripMap ((0 : ℝ) + t * I)) = _
    rw [show ((0 : ℝ) : ℂ) + t * I = t * I by simp]
    exact StripDisc.diskExtension_apply (heightPoint t).2
  have hval := apply_rectangleVertex hu
  have hy : stripForm u 0 = y := by
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, hpoint]; exact hval 1
  have hz : stripForm u (0, h + δ) = z := by rw [hpoint]; exact hval 2
  have hy' : stripForm u (bandPoint h δ 0) = y := by
    rw [bandPoint_eq_self hh (x := (0 : ℝ × ℝ)) (Or.inl (show (0 : ℝ) ≤ h / 4 by linarith))]
    exact hy
  have hz' : stripForm u (bandPoint h δ (0, h)) = z := by
    rw [bandPoint_eq_add hh (x := ((0 : ℝ), h)) ⟨show h / 2 ≤ h by linarith,
      show h ≤ 2 * h by linarith⟩]
    simpa using hz
  have hk : 0 < h + δ := by linarith [(add_mem_Icc_of_abs_lt_bandRadius hδ).1]
  obtain ⟨hx, hv⟩ : diskExtension u (-I) = x ∧ diskExtension u I = v :=
    ⟨(hf hnI).trans ((hu ⟨-I, mem_closedBall_zero_iff.2 hnI.le⟩ hnI).1 rfl),
      (hf hI).trans ((hu ⟨I, mem_closedBall_zero_iff.2 hI.le⟩ hI).2.2.2.1 rfl)⟩
  have hth : -1 < Real.tanh (π * (h + δ)) ∧ Real.tanh (π * (h + δ)) < 1 :=
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have mx : x ∈ torus (range ∘ D.curve i) ∧ x ∈ torus (range ∘ D.curve j) := by
    obtain ⟨-, -, -, -, h5, h6, -, -⟩ := hu ⟨-I, mem_closedBall_zero_iff.2 hnI.le⟩ hnI
    rw [← hx, hf hnI]
    exact ⟨h5 (by simp), h6 (by simp) (by simp)⟩
  have mv : v ∈ torus (range ∘ D.curve i) ∧ v ∈ torus (range ∘ D.curve o) := by
    obtain ⟨-, -, -, -, h5, -, -, h8⟩ := hu ⟨I, mem_closedBall_zero_iff.2 hI.le⟩ hI
    rw [← hv, hf hI]
    exact ⟨h5 (by simp), h8 (by simp) (by simpa using hth.2.le)⟩
  have my : y ∈ torus (range ∘ D.curve j) ∧ y ∈ torus (range ∘ D.curve l) := by
    have e : diskExtension u (stripMap (((0 : ℝ) : ℂ) * I)) = y := by
      rw [← hy]; simp [stripForm]
    exact ⟨e ▸ hhol.edge_lower 0 le_rfl, e ▸ hhol.edge_middle 0 le_rfl hk.le⟩
  have mz : z ∈ torus (range ∘ D.curve l) ∧ z ∈ torus (range ∘ D.curve o) := by
    have e : diskExtension u (stripMap (((h + δ : ℝ) : ℂ) * I)) = z := by
      rw [← hz]; simp [stripForm]
    exact ⟨e ▸ hhol.edge_middle _ hk.le le_rfl, e ▸ hhol.edge_upper _ le_rfl⟩
  obtain ⟨ex, hex, hxe, hx0, hxf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData i j hij).toNearlySymmetricData hJp ⟨x, mx⟩
  obtain ⟨ey, hey, hye, hy0, hyf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData j l hjl).toNearlySymmetricData hJp ⟨y, my⟩
  obtain ⟨ez, hez, hze, hz0, hzf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData l o hlo).toNearlySymmetricData hJp ⟨z, mz⟩
  obtain ⟨ev, hev, hve, hv0, hvf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData i o hio).toNearlySymmetricData hJp ⟨v, mv⟩
  set re := CR.realSubspace D.d
  set im := imaginarySubspace D.d
  have hfr : D.d ≤ Module.finrank ℝ re := finrank_realSubspace.ge
  have hfi : D.d ≤ Module.finrank ℝ im := le_finrank_imaginarySubspace D.d
  have hcf : ∀ p : ℝ × ℝ, cornerForm 1 (diskExtension u) p = stripForm u p := fun p => by
    simp [cornerForm, discChart, stripForm]
  have hlimit : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ U ∈ 𝓝 (diskExtension u ((τ : ℂ) * I)),
      ∃ M, ∀ q ∈ strip, M ≤ τ * q.2 → stripForm u q ∈ U := fun τ hτ U hU => by
    obtain ⟨M, hM⟩ := exists_mapsTo_cornerForm (r := 1) norm_one hτ
      (StripDisc.continuousOn_diskExtension (u := u)) (U := U) (by simpa using hU)
    refine ⟨M, fun q hq hqM => ?_⟩
    have h' := hM (show ((q.1, τ * q.2) : ℝ × ℝ) ∈ halfStrip M from ⟨hq.1, hqM⟩)
    have hττ : τ * (τ * q.2) = q.2 := by rcases hτ with rfl | rfl <;> ring
    simpa [hττ, hcf] using h'
  refine ⟨![ex, ey, ez, ev],
    ![![re, im, re, re], ![re, re, im, re], ![re, re, re, im], ![re, re, re, im]],
    ⟨hh, (StripDisc.continuousOn_stripForm u).comp
        ((contDiff_bandPoint h).comp (contDiff_prodMk_right δ)).continuous.continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩),
      (contMDiffOn_stripForm_rectangle hhol).comp
        ((contDiff_bandPoint h).comp (contDiff_prodMk_right δ)).contMDiff.contMDiffOn
        (fun p hp => bandPoint_mem_rectangleStrip hh hδ hp), hy', hz',
      fun a p hp => stripForm_mem_rectangleOpenEdge hhol a
        (bandPoint_mem_rectangleOpenEdge hh hδ hp),
      fun U hU => ?_, fun U hU => ?_,
      fun k => ?_, fun k => ?_, fun k => ?_, fun a => ?_, fun k a hne w hw => ?_,
      fun k a _ => ?_, ?_, ?_⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  · obtain ⟨M, hM⟩ := hlimit (-1) (Or.inr rfl) U (by simpa [hx] using hU)
    refine ⟨max M 0, fun p hp hpM => ?_⟩
    rw [bandPoint_eq_self hh (Or.inl (by linarith [le_max_right M 0]))]
    exact hM p hp (by linarith [le_max_left M 0])
  · obtain ⟨M, hM⟩ := hlimit 1 (Or.inl rfl) U (by simpa [hv] using hU)
    refine ⟨max M (3 * h), fun p hp hpM => ?_⟩
    rw [bandPoint_eq_self hh (Or.inr (le_of_max_le_right hpM))]
    exact hM p hp (by linarith [le_max_left M (3 * h)])
  · fin_cases k
    exacts [⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩,
      ⟨contMDiffOn_of_mem_maximalAtlas hey, contMDiffOn_symm_of_mem_maximalAtlas hey⟩,
      ⟨contMDiffOn_of_mem_maximalAtlas hez, contMDiffOn_symm_of_mem_maximalAtlas hez⟩,
      ⟨contMDiffOn_of_mem_maximalAtlas hev, contMDiffOn_symm_of_mem_maximalAtlas hev⟩]
  · fin_cases k
    exacts [hxe, hye, hze, hve]
  · fin_cases k
    exacts [hx0, hy0, hz0, hv0]
  · fin_cases a
    exacts [GLUA.isFlattened_lowerTorus (Δ.pairData i j hij).toNearlySymmetricData hJp,
      GLUA.isFlattened_upperTorus (Δ.pairData i j hij).toNearlySymmetricData hJp,
      GLUA.isFlattened_upperTorus (Δ.pairData j l hjl).toNearlySymmetricData hJp,
      GLUA.isFlattened_upperTorus (Δ.pairData i o hio).toNearlySymmetricData hJp]
  · fin_cases k <;> fin_cases a <;> first
      | exact absurd hne (by decide)
      | exact (hxf w hw).1 | exact (hxf w hw).2 | exact (hyf w hw).1 | exact (hyf w hw).2
      | exact (hzf w hw).1 | exact (hzf w hw).2 | exact (hvf w hw).1 | exact (hvf w hw).2
  · fin_cases k <;> fin_cases a <;> first | exact hfr | exact hfi
  · exact disjoint_real_imaginarySubspace D.d
  · exact disjoint_real_imaginarySubspace D.d

/-- **A chart family along a rectangle**, in which it has values of norm at most a quarter of
the radius. -/
theorem exists_rectangleChart
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x y z v) u)
    (hhol : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h J (diskExtension u)) :
    ∃ Φ Ψ V W ρ R, IsRectangleChart (d := D.d) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
        h x y z v Φ Ψ V W ρ R ∧
      ∀ q ∈ rectangleStrip h, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ ρ / 4 := by
  obtain ⟨c, S, hd, -, hS₁, hS₀⟩ := Δ.exists_rectangleData hij hjl hlo hio hJp hh (δ := 0)
    (x := x) (y := y) (z := z) (v := v) (u := u) (J := J)
    (by simpa using bandRadius_pos hh) (by simpa using hu) (by simpa using hhol)
  simp only [bandPoint_zero] at hd
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation D.d
  obtain ⟨Ω, κ, Γ, F, O, R, δ, ε, hF, -⟩ := hd.exists_coordinates hA (fun s _ => hAinj s)
    (by rw [hS₁]; intro w hw; rw [hA₁]; exact hw) (by rw [hS₀]; exact fun w hw => hA₀ w hw)
  obtain ⟨ρ, hρ, h₁⟩ := hF.exists_chart hd
  obtain ⟨R₁, -, h₁⟩ := h₁ ρ ⟨hρ, le_rfl⟩
  obtain ⟨Φ, Ψ, W, P, hΦ, -, -, hread⟩ :=
    h₁ (R₁ + 1) (lt_add_one _) (δ / 2) ⟨half_pos hF.delta_pos, le_rfl⟩
  exact ⟨Φ, Ψ, _, W, ρ, R₁ + 1, hΦ, hread⟩

end MultiAnalyticData

end FloerAnalysis
