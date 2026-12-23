/-
The moduli spaces of a family all of whose triangles are regular.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliRegular
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePiecesFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularOpen
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSectionExists
import Canon.Lemmas.FloerAnalysis.TRI.ZeroTriangle

/-!
# Moduli spaces of regular triangles

Triangles near one with a section in a chart family have sections there: each decays as it lies
in some piece, and zeros of one equation whose values converge uniformly converge in the norm.
So when the linearisation at a triangle has the index of its class and is onto, the moduli space
of the class has a chart of that dimension there.  For a family all of whose triangles are regular
the classes of negative index are thus empty, those of index zero discrete and those of index one
curves.

## Main definitions

* `FloerAnalysis.HasTriangleFredholmIndex`: the linearisation has the index of the class.
* `FloerAnalysis.HasRegularTriangles`: all triangles of a family are regular.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasRegularTriangles_of_pieces`: regular pieces suffice.
* `FloerAnalysis.MultiAnalyticData.eventually_exists_section`: nearby triangles have near sections.
* `FloerAnalysis.MultiAnalyticData.exists_chart_regularTriangle`: the chart at a triangle.
* `FloerAnalysis.MultiAnalyticData.triangleModuli_eq_empty_of_index_neg`,
  `FloerAnalysis.MultiAnalyticData.discreteTopology_triangleModuli`: negative index and index zero.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b c : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
  (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)

/-- In every chart family the index of the linearisation at a triangle is the index of its
class. -/
def HasTriangleFredholmIndex (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (J : TriangleFamilySpace a b c B V g Jab Jbc Jac T) (x y v : SymmetricProductSpace S d)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
    IsSmoothTriangle (torus a) (torus b) (torus c) J.1 x y v u →
    ∀ (h : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) (μ : ℤ),
      IsTriangleIndex a b c (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus a) (torus b) (torus c) x y v)
        μ →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsTriangleChart (torus a) (torus b) (torus c) x y v Φ Ψ V₀ W₀ ρ R →
      ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u →
        ((fderiv ℝ (Punctured.puncturedMap
            (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J.1)) (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (Punctured.PuncturedSections d isSpaced_zero p))).toLinearMap.index = μ

/-- All holomorphic triangles of the family `J` on the three tori are regular. -/
def HasRegularTriangles (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  ∀ (x y v : SymmetricProductSpace S d)
    (k : TriangleClass (torus a) (torus b) (torus c) x y v),
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J k,
      IsRegularTriangle p J (torus a) (torus b) (torus c) x y v u

end General

/-- The vertices of a Whitney triangle are common points of its edges' sets. -/
theorem IsWhitneyTriangle.vertices_mem {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X}
    {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)} (h : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tβ ∩ Tγ ∧ v ∈ Tα ∩ Tγ := by
  obtain ⟨hx, hy, hv, ha, hb, hc⟩ := h
  exact ⟨hx ⟨-Complex.I, by simp⟩ rfl ▸ ⟨ha _ (by simp) (by simp),
      hb _ (by simp) (by simp) (by simp)⟩,
    hy ⟨-1, by simp⟩ rfl ▸ ⟨hb _ (by simp) (by simp) (by simp),
      hc _ (by simp) (by simp) (by simp)⟩,
    hv ⟨Complex.I, by simp⟩ rfl ▸ ⟨ha _ (by simp) (by simp),
      hc _ (by simp) (by simp) (by simp)⟩⟩

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {T : ℝ}
  {J : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T}
  (hcoef : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T)
  (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)

omit [Fact (1 ≤ p)] in
include hij hjl hil hab hbc hac in
/-- A holomorphic triangle of a family is smooth off the vertices. -/
theorem isSmoothTriangle_of_mem {x y v : SymmetricProductSpace D.Surface D.d}
    {k : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k) :
    IsSmoothTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) J.1 x y v u := by
  obtain ⟨hW, -, -, heq⟩ := id hu
  obtain ⟨hx, hy, hv⟩ := hW.vertices_mem
  exact ⟨hW, (Δ.triangle_regularity hij hjl hil hab hbc hac J.2 (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
    (v := ⟨v, hv⟩) hu).1, heq⟩

omit [FiniteDimensional ℝ E] in
include hij hjl hil hab hbc hac he in
/-- **Regular pieces suffice**: every holomorphic triangle of the family lies in some piece. -/
theorem hasRegularTriangles_of_pieces
    (h : ∀ k : ℕ, ∀ u ∈ trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e (k + 1) J.1,
      IsRegularPieceTriangle (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p J.1 u) :
    HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p J.1 := by
  intro x y v k u hu
  obtain ⟨hx, hy, hv⟩ := hu.1.vertices_mem
  obtain ⟨n, hn⟩ := Δ.exists_mem_trianglePieceSet hij hjl hil hab hbc hac J.2
    (he j i hij.symm).contMDiff (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) hu
  obtain ⟨x', y', v', hW', hreg⟩ := h n u hn
  obtain ⟨⟨hx₁, hy₁, hv₁, -⟩, -⟩ := hu
  obtain rfl : x' = x := (hW'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hx₁ _ rfl)
  obtain rfl : y' = y := (hW'.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hy₁ _ rfl)
  obtain rfl : v' = v := (hW'.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hv₁ _ rfl)
  exact hreg

variable {x y v : SymmetricProductSpace D.Surface D.d}
  {k : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₀ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ}

include hij hjl hil hab hbc hac he hp hp' hcoef hfred in
/-- **Nearby triangles have near sections.** -/
theorem eventually_exists_section
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V₀ W₀ ρ R)
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {O : Set _} (hO : O ∈ 𝓝 ξ) :
    ∀ᶠ w in 𝓝[triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k] u,
      ∃ η ∈ O, IsTriangleSection Φ ρ (Punctured.rep η) w := by
  classical
  obtain ⟨hx, hy, hv⟩ := hu.1.vertices_mem
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨R', hco⟩ := hcoef.exists_const h J 0
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), J.1 z q (J.1 z q t) = -t := fun z hz =>
    (J.2.2.1 z ⟨ball_subset_closedBall hz, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hsmooth := fun {w} (hw : w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k) =>
    Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac hw
  -- the radii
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
  -- each nearby triangle is a section that is a zero
  obtain ⟨ε, hε, hinv⟩ := h.exists_dist_inverse_le hr₀ (sub_pos.2 hr)
  have hexists : ∀ᶠ w in 𝓝[triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k] u,
      ∃ η : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep η) w ∧ trianglePuncturedMap Φ J.1 (0, η) = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds u hε)]
      with w hw hwu
    obtain ⟨n, hn⟩ := Δ.exists_mem_trianglePieceSet hij hjl hil hab hbc hac J.2
      (he j i hij.symm).contMDiff (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) hw
    obtain ⟨x', -, y', -, v', -, hW', -, -, hpiece⟩ := hn
    obtain ⟨hwW, hwsm, hweq⟩ := hsmooth hw
    obtain rfl : x' = x := (hW'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hwW.1 _ rfl)
    obtain rfl : y' = y := (hW'.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hwW.2.1 _ rfl)
    obtain rfl : v' = v := (hW'.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hwW.2.2.1 _ rfl)
    have hread : ∀ q ∈ triangleStrip,
        (q, stripForm w q) ∈ W₀ ∧ ‖Ψ (q, stripForm w q)‖ ≤ r := fun q hq => by
      have hd : dist (stripForm w q) (Φ (q, Punctured.rep ξ q)) ≤ ε := by
        have hmem : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
          (trianglePoint_mem hq).1
        rw [← hξ.2 q hq]
        simp only [stripForm, StripDisc.diskExtension_apply hmem]
        exact (ContinuousMap.dist_apply_le_dist _).trans (le_of_lt hwu)
      obtain ⟨hm, hdist⟩ := hinv q hq _ (mem_closedBall_zero_iff.2 (hle q hq)) _ hd
      refine ⟨hm, ?_⟩
      rw [dist_eq_norm] at hdist
      linarith [norm_le_norm_add_norm_sub' (Ψ (q, stripForm w q)) (Punctured.rep ξ q), hle q hq,
        le_max_left r₀ 0]
    obtain ⟨η, hη, hzero⟩ := h.exists_section_of_pieceTriangle (p := p) (he j i hij.symm) hp' hrρ
      (by positivity) hsq hwW hwsm hweq hpiece hread
    exact ⟨η, ⟨⟨r, hrρ, fun q hq => (hη hq).symm ▸ (hread q hq).2⟩, fun q hq => by
      rw [hη hq]; exact (h.right_inv _ (hread q hq).1).2.symm⟩, hzero⟩
  set η : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) →
      Punctured.PuncturedSections D.d isSpaced_zero p := fun w =>
    if hw : ∃ η : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep η) w ∧ trianglePuncturedMap Φ J.1 (0, η) = 0
    then hw.choose else ξ
  have hη : ∀ᶠ w in 𝓝[triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k] u,
      IsTriangleSection Φ ρ (Punctured.rep (η w)) w ∧ trianglePuncturedMap Φ J.1 (0, η w) = 0 :=
    hexists.mono fun w hw => by simp only [η, dif_pos hw]; exact hw.choose_spec
  -- zeros with uniformly converging values converge
  obtain ⟨huW, husm, hueq⟩ := hsmooth hu
  have hd₀ : DifferentiableAt ℝ (trianglePuncturedMap Φ J.1) (0, ξ) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' hco).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (mem_puncturedDomain_of_isTriangleSection h.radius_pos
          (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hF := hfred J x y v u ⟨huW, husm, hueq⟩ Φ Ψ V₀ W₀ ρ R h ξ hξ
  rw [fderiv_comp_inr_eq_slice hd₀] at hF
  have := hF.finite_ker
  have ht : Tendsto η (𝓝[triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k] u) (𝓝 ξ) :=
    Punctured.tendsto_section_of_puncturedMap_eq_zero hp hp' hco (fun _ => hco) (mem_univ _) hrρ
      (sub_pos.2 hr) hbound
      (puncturedMap_eq_zero_of_section h hsq husm hueq hξ)
      hF.isClosed_range (fun ε hε => Eventually.of_forall fun _ q _ w _ => by
        simp [hε.le])
      (fun m hm => (eventually_norm_rep_sub_le h hξ
        (tendsto_id'.2 nhdsWithin_le_nhds) hm).and hη |>.mono fun w hw q => hw.1 _ hw.2.1 q)
      (hη.mono fun w hw => hw.2)
  exact ((ht.eventually_mem hO).and hη).mono fun w hw => ⟨η w, hw.1, hw.2.1⟩

variable (hindex : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
  {μ : ℤ} (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ)
  (hreg : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p J.1)

include hij hjl hil hab hbc hac hindex hμ hreg in
/-- A class with a regular triangle has index at least zero. -/
theorem index_nonneg_of_mem (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k) : 0 ≤ μ := by
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ, -, hsurj⟩ := hreg x y v k u hu
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac hu
  obtain ⟨hW, hk, -⟩ := id hu
  subst hk
  rw [← hindex J x y v u hsm hW μ hμ Φ Ψ V₀ W₀ ρ R h ξ hξ]
  exact index_nonneg_of_surjective hsurj

include hij hjl hil hab hbc hac hindex hμ hreg in
/-- **Classes of negative index have no triangles.** -/
theorem triangleModuli_eq_empty_of_index_neg (hneg : μ < 0) :
    triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hu => hneg.not_ge
    (Δ.index_nonneg_of_mem hij hjl hil hab hbc hac hindex hμ hreg hu)

include hij hjl hil hab hbc hac he hp hp' hcoef hfred hindex hreg in
/-- **The chart at a triangle** of a class of index `n`. -/
theorem exists_chart_regularTriangle {n : ℕ}
    (hn : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k n)
    (m : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k) :
    ∃ c : OpenPartialHomeomorph (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k)
      (EuclideanSpace ℝ (Fin n)), m ∈ c.source := by
  obtain ⟨u, hu⟩ := m
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ, -, hsurj⟩ := hreg x y v k u hu
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac hu
  have hvert := hu.1.vertices_mem
  have hF := hfred J x y v u hsm Φ Ψ V₀ W₀ ρ R h ξ hξ
  have hnear := fun w (hw : w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k) η hη O
    (hO : O ∈ 𝓝 η) =>
      Δ.eventually_exists_section hij hjl hil hab hbc hac he hp hp' hcoef hfred h hw hη hO
  have hindex' := fun hW => hindex J x y v u hsm hW (n : ℤ)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨R', hco⟩ := hcoef.exists_const h J 0
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), J.1 z q (J.1 z q t) = -t := fun z hz =>
    (J.2.2.1 z ⟨ball_subset_closedBall hz, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  refine exists_chart_triangleModuli hp hp' h hco hNc hNo hNd ⟨u, hu⟩ hξ
    (fun w hw η hη => ?_) ?_ hnear hsurj hF ?_
  · obtain ⟨-, hwsm, hweq⟩ := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac hw
    exact puncturedMap_eq_zero_of_section h hsq hwsm hweq hη
  · filter_upwards [(Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection h.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ) |> (Continuous.prodMk_right _).continuousAt]
      with η hη h0
    obtain ⟨-, r, hr, hle⟩ := hη
    exact exists_triangle_of_zero hp hp' h hco hsq hvert.1 hvert.2.1 hvert.2.2 ⟨r, hr, hle⟩ h0
  · obtain ⟨hW, hk, -⟩ := id hu
    subst hk
    exact hindex' hW hn Φ Ψ V₀ W₀ ρ R h ξ hξ

include hij hjl hil hab hbc hac he hp hp' hcoef hfred hindex hreg in
/-- **Classes of index zero have isolated triangles.** -/
theorem discreteTopology_triangleModuli
    (h0 : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0) :
    DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J.1 k) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun m => ?_
  obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle hij hjl hil hab hbc hac he hp hp' hcoef hfred
    hindex hreg (n := 0) h0 m
  have : c.source = {m} := eq_singleton_iff_unique_mem.2
    ⟨hc, fun _ hm' => c.injOn hm' hc (Subsingleton.elim _ _)⟩
  exact this ▸ c.open_source

end MultiAnalyticData

end FloerAnalysis
