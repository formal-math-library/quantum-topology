/-
Charts of the spaces of triangles of a path of families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCloseness
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGluedTop
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyParity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliRegular

/-!
# Charts along a path

Let a path of families with the same paths at the vertices be smooth and continuous in the space
of families.  Nearby pairs of a time and a triangle at that time have near sections in a chart
family, so where the equation in time and section has derivative onto, the pairs of a class of
index `μ` have a chart in `ℝ ^ (μ + 1)`.  Those of index minus one are isolated and those of index
zero form a curve (Ozsváth and Szabó, Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.eventually_exists_section_path`: near pairs have near sections.
* `FloerAnalysis.MultiAnalyticData.exists_chart_path`: the chart at a pair.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
    (torus (range ∘ D.curve i)) e)
  {T : ℝ} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ))
  (hHs : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
  (hHc : Continuous H)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₀ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

omit [FiniteDimensional ℝ E] in
include hij hjl hH in
/-- The families of the path have coefficients with one bound. -/
theorem exists_forall_isPuncturedCoeff
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R) :
    ∃ R', ∀ τ, Punctured.IsPuncturedCoeff ({0} : Finset ℝ)
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => H τ)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => H τ) := by
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction T
  refine ⟨M + 1, fun τ => hE.isPuncturedCoeff h (J := fun _ : EuclideanSpace ℝ (Fin 0) => H τ)
    isOpen_univ (fun x₀ => (contDiffOn_coefficients_family (hH τ).1 x₀).comp
      contDiff_snd.contDiffOn fun q hq => hq.2)
    (fun _ _ z hz q w => ((hH τ).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    (fun _ _ => (hH τ).2.2.1) (fun _ _ => (hH τ).2.2.2.1) (fun _ _ => (hH τ).2.2.2.2) ?_⟩
  intro Tk hTk c _ z hz q hq
  have hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      fun _ => H τ z := ((hH τ).2.1 z hz).1.2
  rcases hTk with rfl | rfl | rfl
  · exact TorusChart.exists_straightening_lower (Δ.pairData i j hij).toNearlySymmetricData hP hq
  · exact TorusChart.exists_straightening_upper (Δ.pairData i j hij).toNearlySymmetricData hP hq
  · exact TorusChart.exists_straightening_upper (Δ.pairData j l hjl).toNearlySymmetricData hP hq

include hij hjl hil hab hbc hac he hH hp' in
/-- A pair near one with a section of values inside a radius is a section that solves the equation
at its time. -/
theorem eventually_exists_zero_section
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R)
    (a : pathModuli H k) {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2) :
    ∀ᶠ b in 𝓝 a, ∃ η : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep η) b.1.2 ∧
        Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => H b.1.1)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => H b.1.1) (0, η) = 0 := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    he.isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq : ∀ τ, ∀ c ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), H τ c q (H τ c q t) = -t := fun τ c hc =>
    ((hH τ).2.1 c ⟨ball_subset_closedBall hc, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hc⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨r₀, hr₀, hle⟩ := hξ.1
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₀
  obtain ⟨ε, hε, hinv⟩ := h.exists_dist_inverse_le hr₀ (sub_pos.2 hr)
  have hcont : Continuous fun b : pathModuli H k => b.1.2 :=
    continuous_snd.comp continuous_subtype_val
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds a.1.2 hε)] with b hb
  obtain ⟨hsm, K, hK, hpiece⟩ :=
    Δ.exists_isPieceTriangle_of_mem hij hjl hil hab hbc hac he (hH b.1.1) b.2
  obtain ⟨hW, -, -, heq⟩ := id b.2
  have hread : ∀ q ∈ triangleStrip,
      (q, stripForm b.1.2 q) ∈ W₀ ∧ ‖Ψ (q, stripForm b.1.2 q)‖ ≤ r := fun q hq => by
    have hd : dist (stripForm b.1.2 q) (Φ (q, Punctured.rep ξ q)) ≤ ε := by
      have hmem : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
        (trianglePoint_mem hq).1
      rw [← hξ.2 q hq]
      simp only [stripForm, StripDisc.diskExtension_apply hmem]
      exact (ContinuousMap.dist_apply_le_dist _).trans (le_of_lt hb)
    obtain ⟨hm, hdist⟩ := hinv q hq _ (mem_closedBall_zero_iff.2 (hle q hq)) _ hd
    refine ⟨hm, ?_⟩
    rw [dist_eq_norm] at hdist
    linarith [norm_le_norm_add_norm_sub' (Ψ (q, stripForm b.1.2 q)) (Punctured.rep ξ q),
      hle q hq]
  obtain ⟨η, hη, hzero⟩ := h.exists_section_of_pieceTriangle (p := p) he hp' hrρ hK (hsq _) hW
    hsm heq hpiece hread
  exact ⟨η, ⟨⟨r, hrρ, fun q hq => (hη hq).symm ▸ (hread q hq).2⟩, fun q hq => by
    rw [hη hq]; exact (h.right_inv _ (hread q hq).1).2.symm⟩, hzero⟩

include hij hjl hil hab hbc hac he hH hHs hHc hp hp' hfred in
/-- **Near pairs have near sections.** -/
theorem eventually_exists_section_path
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R)
    (a : pathModuli H k) {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2) {O : Set _} (hO : O ∈ 𝓝 ξ) :
    ∀ᶠ b in 𝓝 a, ∃ η ∈ O, IsTriangleSection Φ ρ (Punctured.rep η) b.1.2 := by
  classical
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    he.isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨R', hco⟩ := Δ.exists_forall_isPuncturedCoeff hij hjl hH h
  have hsq : ∀ τ, ∀ c ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), H τ c q (H τ c q t) = -t := fun τ c hc =>
    ((hH τ).2.1 c ⟨ball_subset_closedBall hc, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hc⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨r₀, hr₀, hle⟩ := hξ.1
  set r₁ := max r₀ 0
  have hr₁ : r₁ < ρ := max_lt hr₀ h.radius_pos
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₁
  have hbound : ∀ q, ‖Punctured.rep ξ q‖ + (r - r₁) ≤ r := fun q => by
    have : ‖Punctured.rep ξ q‖ ≤ r₁ := by
      by_cases hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
      · exact (hle q (puncturedStrip_zero ▸ hq)).trans (le_max_left _ _)
      · rw [Punctured.rep_of_notMem ξ hq, norm_zero]; exact le_max_right _ _
    linarith
  have hcont : Continuous fun b : pathModuli H k => b.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hexists := Δ.eventually_exists_zero_section hij hjl hil hab hbc hac he hH hp' h a hξ
  set η : pathModuli H k → Punctured.PuncturedSections D.d isSpaced_zero p := fun b =>
    if hb : ∃ η : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep η) b.1.2 ∧
        Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => H b.1.1)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => H b.1.1) (0, η) = 0
    then hb.choose else ξ
  have hη : ∀ᶠ b in 𝓝 a, IsTriangleSection Φ ρ (Punctured.rep (η b)) b.1.2 ∧
      Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => H b.1.1)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => H b.1.1) (0, η b) = 0 :=
    hexists.mono fun b hb => by simp only [η, dif_pos hb]; exact hb.choose_spec
  -- zeros with converging values converge
  obtain ⟨hsm₀, -⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hab hbc hac he (hH a.1.1) a.2
  obtain ⟨hW₀, -, -, heq₀⟩ := id a.2
  have hd₀ : DifferentiableAt ℝ (Punctured.puncturedMap
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => H a.1.1)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => H a.1.1)) (0, ξ) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' (hco a.1.1)).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (mem_puncturedDomain_of_isTriangleSection h.radius_pos
          (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hF := hfred ⟨H a.1.1, hH a.1.1⟩ x.1 y.1 v.1 a.1.2 ⟨hW₀, hsm₀, heq₀⟩ Φ Ψ V₀ W₀ ρ R h ξ hξ
  rw [fderiv_comp_inr_eq_slice hd₀] at hF
  have := hF.finite_ker
  have hJs : ∀ τ, ∀ x₀, ContDiffOn ℝ ∞ (FamilySpace.familyCoefficients (H τ) x₀)
      (FamilySpace.familyDomain (Fin D.d → ℂ) x₀) := fun τ x₀ =>
    ((hHs x₀).comp ((contDiff_const (c := τ)).prodMk contDiff_id).contDiffOn fun q hq => ⟨mem_univ τ, hq⟩ :)
  have hlimH : Tendsto (fun b : pathModuli H k => H b.1.1) (𝓝 a) (𝓝 (H a.1.1)) :=
    (hHc.comp (continuous_fst.comp continuous_subtype_val)).tendsto a
  have hends : ∀ (b : pathModuli H k), ∀ z ∈ puncturedTriangle,
      z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T →
        H b.1.1 z = H a.1.1 z := fun b z hz h' => by
    rcases h' with h' | h' | h'
    · exact ((hH b.1.1).2.2.1 z hz h').trans ((hH a.1.1).2.2.1 z hz h').symm
    · exact ((hH b.1.1).2.2.2.1 z hz h').trans ((hH a.1.1).2.2.2.1 z hz h').symm
    · exact ((hH b.1.1).2.2.2.2 z hz h').trans ((hH a.1.1).2.2.2.2 z hz h').symm
  have hclose := fun ε (hε : (0 : ℝ) < ε) => (h.eventually_coefficients_close (T := T)
    (fun b : pathModuli H k => hJs b.1.1) (hJs a.1.1) hends hlimH
    (0 : EuclideanSpace ℝ (Fin 0)) hrρ hε).mono
      fun b hb q hq w hw => And.intro (hb q hq w hw).1
        (And.intro (hb q hq w hw).2.1 (hb q hq w hw).2.2.2)
  have hsup : ∀ m > 0, ∀ᶠ b in 𝓝 a, ∀ q, ‖Punctured.rep (η b) q - Punctured.rep ξ q‖ ≤ m :=
    fun m hm => ((eventually_norm_rep_sub_le h hξ (hcont.tendsto a) hm).and hη).mono
      fun b hb q => hb.1 _ hb.2.1 q
  have hzero₀ := puncturedMap_eq_zero_of_section
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => H a.1.1) (c := 0) h (hsq _) hsm₀ heq₀ hξ
  have hrange := hF.isClosed_range
  have ht : Tendsto η (𝓝 a) (𝓝 ξ) :=
    Punctured.tendsto_section_of_puncturedMap_eq_zero hp hp' (hco a.1.1)
      (fun b : pathModuli H k => hco b.1.1) (mem_univ _) hrρ (sub_pos.2 hr) hbound hzero₀ hrange
      hclose hsup (hη.mono fun b hb => hb.2)
  exact ((ht.eventually_mem hO).and hη).mono fun b hb => ⟨η b, hb.1, hb.2.1⟩

variable (hindex : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
  {μ : ℤ} (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ)

include hij hjl hil hab hbc hac he hH hHs hHc hp hp' hfred hindex hμ in
/-- **The chart at a pair** of a class of index `μ`. -/
theorem exists_chart_path {n : ℕ} (hn : μ + 1 = n)
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R)
    (a : pathModuli H k) {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2)
    (hsurj : Function.Surjective
      (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (a.1.1, ξ))) :
    ∃ c : OpenPartialHomeomorph (pathModuli H k) (EuclideanSpace ℝ (Fin n)), a ∈ c.source := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    he.isClosedEmbedding.isEmbedding.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hF, hI⟩ := Δ.isFredholm_fderiv_path hij hjl hil hab hbc hac hH hHs hp hp' hfred hindex
    hμ a.2 h hξ
  obtain ⟨R', hco⟩ := Δ.exists_isPuncturedCoeff_path hij hjl hH hHs h
  obtain ⟨R'', hco'⟩ := Δ.exists_forall_isPuncturedCoeff hij hjl hH h
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  obtain ⟨hW₀, hcls, -⟩ := id a.2
  have hsq : ∀ τ, ∀ c ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), H τ c q (H τ c q t) = -t := fun τ c hc =>
    ((hH τ).2.1 c ⟨ball_subset_closedBall hc, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hc⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  -- zeros near the pair are pairs of the class
  have hsol : ∀ᶠ z in 𝓝 (a.1.1, ξ),
      Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H) z = 0 →
        ∃ m : pathModuli H k, m.1.1 = z.1 ∧
          IsTriangleSection Φ ρ (Punctured.rep z.2) m.1.2 := by
    obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff.1
      (eventually_triangleClass_eq hNc hNo hNd hW₀)
    have hev := (eventually_forall_triangle_dist_le h hp hp' hW₀ hξ (half_pos hε))
    filter_upwards [(Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (mem_puncturedDomain_of_isTriangleSection h.radius_pos (mem_univ a.1.1) hξ),
      (continuous_snd.tendsto (a.1.1, ξ)).eventually hev] with z hz hzd h0
    obtain ⟨-, r, hrρ, hle⟩ := hz
    obtain ⟨w, hw, hsm, heq, hwξ⟩ := exists_triangle_of_zero hp hp' h (hco' z.1) (hsq z.1)
      hW₀.vertices_mem.1 hW₀.vertices_mem.2.1 hW₀.vertices_mem.2.2 ⟨r, hrρ, hle⟩
      ((puncturedMap_const Φ H z.1 (0 : EuclideanSpace ℝ (Fin 0)) z.2).trans h0)
    exact ⟨⟨(z.1, w), hw, (hεN ((hzd w hw hwξ).trans_lt (half_lt_self hε)) hw).symm.trans hcls,
      hsm, heq⟩, rfl, hwξ⟩
  refine exists_chart_of_regular_triangle (M := pathModuli H k) (par := fun b => b.1.1)
    (tri := fun b => b.1.2) hp hp' h hco Topology.IsInducing.subtypeVal
    Subtype.val_injective (fun b => b.2.choose) (fun b η hη => ⟨mem_univ _, ?_⟩) hξ hsol
    (fun b η hη O hO => Δ.eventually_exists_section_path hij hjl hil hab hbc hac he hH hHs hHc
      hp hp' hfred h b hη hO) hsurj hF (by rw [hI, Module.finrank_self, Nat.cast_one, hn])
  obtain ⟨-, -, -, heq⟩ := id b.2
  exact puncturedMap_eq_zero_of_section h (hsq _)
    (Δ.exists_isPieceTriangle_of_mem hij hjl hil hab hbc hac he (hH b.1.1) b.2).1 heq hη

end FloerAnalysis.MultiAnalyticData
