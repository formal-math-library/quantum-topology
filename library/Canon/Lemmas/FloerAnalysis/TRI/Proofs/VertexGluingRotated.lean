/-
Gluing at the incoming vertices from gluing at the top.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGluedTop
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TopVertexGlue
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePiecesFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationPieces
import Canon.Lemmas.FloerAnalysis.TRI.VertexRotation

/-!
# Gluing at the incoming vertices

The automorphism of the disc that permutes the vertices carries each vertex to the next, and the
holomorphic triangles of a family to those of the rotated family.  So a configuration can be glued
at a vertex when the rotated one can be glued at the vertex before.

## Main results

* `FloerAnalysis.IsVertexGluable.of_rotate`: gluing one vertex further.
* `FloerAnalysis.MultiAnalyticData.isVertexGluable_second`,
  `FloerAnalysis.MultiAnalyticData.isVertexGluable_first`: gluing at `-1` and at `-i`.
* `FloerAnalysis.exists_rotateFamily_abscissa`, `FloerAnalysis.exists_rotateFamily_two_abscissa`:
  near the top a rotated family is a reversed path at an abscissa asymptotic to that of the strip.
-/

open Complex Set Filter Topology HeegaardFloer
open scoped Manifold Real ENNReal ContDiff

noncomputable section

namespace FloerAnalysis

open Duality (reversePath)

/-- The coordinates of the next vertex are the shifted coordinates. -/
theorem vertexReading_add_one (k : Fin 3) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    vertexReading (k + 1) s t = vertexShift (vertexReading k s t) := by
  fin_cases k
  · rfl
  · rfl
  · exact (vertexShift_iterate_three _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Im : ModelWithCorners ℝ E H} {X : Type*} [MetricSpace X] [ChartedSpace H X]
  {Tα Tβ Tγ : Set X} {x y v : X} {J : EndomorphismFamily Im X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {ψ' : TriangleClass Tγ Tα Tβ v x y}

/-- **Gluing one vertex further.**  A configuration can be glued at the vertex after `k` in the
triangles of a class when the rotated one can be glued at `k` in the rotated triangles. -/
theorem IsVertexGluable.of_rotate (hJ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ q w, J z q (J z q w) = -w)
    (hψ : rotateClass ψ = ψ') {k : Fin 3} {U D : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : IsVertexGluable (Subtype.val : triangleModuli Im (rotateFamily J) ψ' → _) k
      (rotateTriangle U) D) :
    IsVertexGluable (Subtype.val : triangleModuli Im J ψ → _) (k + 1) U D := by
  subst hψ
  refine h.transport (rotateModuli hJ ψ) (fun a s t => ?_) fun s t => ?_
  · rw [vertexReading_add_one]
    rfl
  · rw [vertexReading_add_one]
    rfl

section Abscissa

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Near the top an endomorphism family that is a path `P` at the strip coordinate of a point `f q`
in the incoming end is the reversed path at one minus this coordinate. -/
theorem exists_abscissa_of_end {J : EndomorphismFamily Im X} {P : EndomorphismPath Im X}
    {f : ℝ × ℝ → ℂ} {R : ℝ} (hf : ContinuousOn f triangleStrip)
    (hend : ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → ∃ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 ∧
      f q = stripMap w ∧ |w.re - (1 - q.1)| ≤ ε)
    (hJ : ∀ q ∈ triangleStrip, R < q.2 → J (trianglePoint q) = P (stripCoordinate (f q))) :
    ∃ (η : ℝ × ℝ → ℝ) (T₀ : ℝ), ContinuousOn η (triangleStrip ∩ {q | T₀ < q.2}) ∧
      (∀ q ∈ triangleStrip, T₀ < q.2 → η q ∈ Icc (0 : ℝ) 1) ∧
      (∀ q ∈ triangleStrip, T₀ < q.2 → J (trianglePoint q) = reversePath Im P (η q)) ∧
      ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → |η q - q.1| ≤ ε := by
  obtain ⟨M₁, hM₁⟩ := hend 1 one_pos
  have hpt : ∀ q ∈ triangleStrip, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → f q = stripMap w →
      stripCoordinate (f q) = w.re ∧ ‖f q‖ ≤ 1 ∧ f q ≠ -I ∧ f q ≠ I := fun q _ w hw h => by
    refine ⟨?_, ?_⟩
    · simpa [discChart, h] using stripCoordinate_inv_mul_discChart (r := 1) norm_one hw
    · exact h ▸ ⟨norm_stripMap_le hw.1 hw.2,
        stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2), stripMap_ne_I hw⟩
  refine ⟨fun q => 1 - stripCoordinate (f q), max R M₁, ?_, fun q hq hR => ?_, fun q hq hR => ?_,
    fun ε hε => ?_⟩
  · refine continuousOn_const.sub (contDiffOn_stripCoordinate.continuousOn.comp
      (hf.mono inter_subset_left) fun q hq => ?_)
    obtain ⟨w, hw, h, -⟩ := hM₁ q hq.1 ((le_max_right _ _).trans_lt hq.2)
    exact (hpt q hq.1 w hw h).2
  · obtain ⟨w, hw, h, -⟩ := hM₁ q hq ((le_max_right _ _).trans_lt hR)
    simp only [mem_Icc]
    rw [(hpt q hq w hw h).1]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  · dsimp only
    rw [hJ q hq ((le_max_left _ _).trans_lt hR)]
    exact (congrArg P (sub_sub_cancel 1 _)).symm
  · obtain ⟨M, hM⟩ := hend ε hε
    refine ⟨M, fun q hq hR => ?_⟩
    obtain ⟨w, hw, h, he⟩ := hM q hq hR
    simp only
    rw [(hpt q hq w hw h).1, ← abs_neg]
    exact le_trans (le_of_eq (by ring_nf)) he

/-- The point of the disc of a point of the strip, moved by the automorphism, is continuous. -/
theorem continuousOn_vertexShiftFun_trianglePoint :
    ContinuousOn (fun q => vertexShiftFun (trianglePoint q)) triangleStrip :=
  (contDiffOn_vertexShiftFun.mono
    (sdiff_subset : puncturedTriangle ⊆ Metric.closedBall (0 : ℂ) 1)).continuousOn.comp
    (contDiffOn_trianglePoint.continuousOn.mono inter_subset_left) fun _ hq => trianglePoint_mem hq

/-- **A rotated family at the top** is the reversed path of `-1` at an abscissa asymptotic to that
of the strip. -/
theorem exists_rotateFamily_abscissa {J : EndomorphismFamily Im X} {Jbc : EndomorphismPath Im X}
    {T : ℝ} (hbc : ∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd T →
      J z = Jbc (stripCoordinate (I * z))) :
    ∃ (η : ℝ × ℝ → ℝ) (T₀ : ℝ), ContinuousOn η (triangleStrip ∩ {q | T₀ < q.2}) ∧
      (∀ q ∈ triangleStrip, T₀ < q.2 → η q ∈ Icc (0 : ℝ) 1) ∧
      (∀ q ∈ triangleStrip, T₀ < q.2 →
        rotateFamily J (trianglePoint q) = reversePath Im Jbc (η q)) ∧
      ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → |η q - q.1| ≤ ε := by
  obtain ⟨c, T₀, hc, he⟩ := exists_vertexCoordinate_side
  obtain ⟨T₁, hT₁⟩ := hc 1 one_pos
  have hw : ∀ q ∈ triangleStrip, T₀ ≤ q.2 → ∀ hs, I * vertexShiftFun (trianglePoint q) =
      stripMap (((c (⟨q.1, hs⟩, q.2)).1 : ℝ) + ((-1 : ℝ) * (c (⟨q.1, hs⟩, q.2)).2 : ℝ) * I) :=
    fun q _ hT hs => by
      have hv : vertexShiftFun (trianglePoint q) =
          -I * stripMap (((c (⟨q.1, hs⟩, q.2)).1 : ℝ) +
            ((-1 : ℝ) * (c (⟨q.1, hs⟩, q.2)).2 : ℝ) * I) :=
        congrArg Subtype.val (he ⟨q.1, hs⟩ q.2 hT)
      rw [hv, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  refine exists_abscissa_of_end (f := fun q => I * vertexShiftFun (trianglePoint q))
    (R := max (max T₀ T₁) (T + 1 - Real.log 2 / π))
    (continuousOn_const.mul continuousOn_vertexShiftFun_trianglePoint) (fun ε hε => ?_)
    fun q hq hR => ?_
  · obtain ⟨M, hM⟩ := hc ε hε
    exact ⟨max M T₀, fun q hq hR => ⟨_, by simp,
      hw q hq ((le_max_right M T₀).trans hR.le) hq.1.1, by
        simpa [Subtype.dist_eq, Real.dist_eq, sub_sub_eq_add_sub, add_comm] using
          (hM ⟨q.1, hq.1.1⟩ q.2 ((le_max_left M T₀).trans hR.le)).1⟩⟩
  · obtain ⟨⟨h₀, h₁⟩, h₂⟩ := (max_lt_iff.1 hR).imp_left max_lt_iff.1
    refine hbc _ (vertexShiftFun_mem_puncturedTriangle (trianglePoint_mem hq)) ?_
    rw [hw q hq h₀.le hq.1.1]
    exact stripMap_mem_incomingEnd (by simp)
      (by simp; linarith [(abs_le.1 (hT₁ ⟨q.1, hq.1.1⟩ q.2 h₁.le).2).1])

/-- **A family rotated twice at the top** is the reversed path of `-i` at an abscissa asymptotic
to that of the strip. -/
theorem exists_rotateFamily_two_abscissa {J : EndomorphismFamily Im X}
    {Jab : EndomorphismPath Im X} {T : ℝ}
    (hab : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J z = Jab (stripCoordinate z)) :
    ∃ (η : ℝ × ℝ → ℝ) (T₀ : ℝ), ContinuousOn η (triangleStrip ∩ {q | T₀ < q.2}) ∧
      (∀ q ∈ triangleStrip, T₀ < q.2 → η q ∈ Icc (0 : ℝ) 1) ∧
      (∀ q ∈ triangleStrip, T₀ < q.2 →
        rotateFamily (rotateFamily J) (trianglePoint q) = reversePath Im Jab (η q)) ∧
      ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → |η q - q.1| ≤ ε := by
  obtain ⟨c, T₀, hc, he⟩ := exists_vertexCoordinate_bottom
  obtain ⟨T₁, hT₁⟩ := hc 1 one_pos
  have hw : ∀ q ∈ triangleStrip, T₀ ≤ q.2 → ∀ hs,
      vertexShiftFun (vertexShiftFun (trianglePoint q)) =
      stripMap (((c (⟨q.1, hs⟩, q.2)).1 : ℝ) + ((-1 : ℝ) * (c (⟨q.1, hs⟩, q.2)).2 : ℝ) * I) :=
    fun q _ hT hs => (congrArg Subtype.val (he ⟨q.1, hs⟩ q.2 hT)).trans (one_mul _)
  refine exists_abscissa_of_end (f := fun q => vertexShiftFun (vertexShiftFun (trianglePoint q)))
    (R := max (max T₀ T₁) (T + 1))
    ((contDiffOn_vertexShiftFun.mono
    (sdiff_subset : puncturedTriangle ⊆ Metric.closedBall (0 : ℂ) 1)).continuousOn.comp continuousOn_vertexShiftFun_trianglePoint
      fun q hq => vertexShiftFun_mem_puncturedTriangle (trianglePoint_mem hq))
    (fun ε hε => ?_) fun q hq hR => ?_
  · obtain ⟨M, hM⟩ := hc ε hε
    exact ⟨max M T₀, fun q hq hR => ⟨_, by simp,
      hw q hq ((le_max_right M T₀).trans hR.le) hq.1.1, by
        simpa [Subtype.dist_eq, Real.dist_eq, sub_sub_eq_add_sub, add_comm] using
          (hM ⟨q.1, hq.1.1⟩ q.2 ((le_max_left M T₀).trans hR.le)).1⟩⟩
  · obtain ⟨⟨h₀, h₁⟩, h₂⟩ := (max_lt_iff.1 hR).imp_left max_lt_iff.1
    refine hab _ (vertexShiftFun_mem_puncturedTriangle
      (vertexShiftFun_mem_puncturedTriangle (trianglePoint_mem hq))) ?_
    rw [hw q hq h₀.le hq.1.1]
    exact stripMap_mem_incomingEnd (by simp)
      (by simp; linarith [(abs_le.1 (hT₁ ⟨q.1, hq.1.1⟩ q.2 h₁.le).2).1])

end Abscissa

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **The turn of a disc of index one of a regular path** is a regular disc of index one of the
reversed path. -/
theorem turnedDisc_spec
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hij : i ≠ j) (hP : Δ.IsRegularPath p i j hij P) {y y' : D.Generator i j}
    {φ : D.DiscClass y y'} (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    {w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) y.1 y'.1 φ) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        (reversePath 𝓘(ℝ, Fin D.d → ℂ) P) ∧
      Duality.halfTurn w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (reversePath 𝓘(ℝ, Fin D.d → ℂ) P)
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) y'.1 y.1 (Duality.classMap φ) ∧
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve i) (Duality.classMap φ) 1 ∧
      TR.IsRegularDisc p (reversePath 𝓘(ℝ, Fin D.d → ℂ) P) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve i)) y'.1 y.1 (Duality.halfTurn w) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (reversePath 𝓘(ℝ, Fin D.d → ℂ) P) :=
    ⟨Duality.isAlmostComplexPath_reversePath _ hP.path.1, fun s hs => hP.path.2.1 _ (hmem s hs),
      fun s hs => hP.path.2.2 _ (hmem s hs)⟩
  have hh := Duality.halfTurn_mem_moduliSpace 𝓘(ℝ, Fin D.d → ℂ) hw
  obtain ⟨-, hW, hq, -⟩ := hw
  obtain ⟨c, c', hne⟩ := GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.pair i j hij).crosses y.2 hμ one_ne_zero hW hq
  obtain ⟨-, hhW, -, hhol⟩ := id hh
  refine ⟨hrev, hh, ?_, hP.regular_reverse hrev ⟨y'.1, y'.2.2, y'.2.1⟩ ⟨y.1, y.2.2, y.2.1⟩ _
    ⟨hhW, hhol⟩ ⟨⟨-c.1, mem_closedBall_zero_iff.2
      ((norm_neg c.1).trans_le (mem_closedBall_zero_iff.1 c.2))⟩,
    ⟨-c'.1, mem_closedBall_zero_iff.2 ((norm_neg c'.1).trans_le (mem_closedBall_zero_iff.1 c'.2))⟩,
    ?_⟩⟩
  · exact (Duality.hasClassMaslovIndex_classEquiv_iff
      (q := SymmetricProductSpace.mk (S := D.Surface) (d := D.d))
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.pair i j hij).crosses φ 1).2 hμ
  · simpa [Duality.halfTurn, Duality.negDisk] using hne

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The structures of a family over the triangle square to minus one on the open disc. -/
theorem sq_of_isTriangleFamily (hJ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), J z q (J z q t) = -t :=
  fun z hz => (hJ.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩

variable (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
  (torus (range ∘ D.curve a)) e) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hJ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

include hp hp' hij hjl hil hab hac hJ he in
/-- **Gluing at `-1`.**  A triangle of a family whose turned linearisation is bijective and a disc
of index one of a good path leaving it at `-1` can be glued. -/
theorem isVertexGluable_second (hgood : Δ.IsRegularPath p j l hjl Jbc) {y' : D.Generator j l}
    {c : D.TriClass x y' v}
    {U : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c)
    (hbij : ∀ Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) v.1 x.1 y'.1 Φ Ψ V W' ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) (rotateTriangle U) →
        Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily J)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily J)) (0, ξ)).comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
              (Punctured.PuncturedSections D.d isSpaced_zero p))))
    {φ : D.DiscClass y y'} (hμ : IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1)
    {w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y.1 y'.1 φ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsVertexGluable (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (spliceSecond φ c) →
      C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) 1 U
      (Duality.halfTurn w) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq := Δ.sq_of_isTriangleFamily hJ
  have he' := (he i j hij).contMDiff
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := l) (j := i) (l := j)
  obtain ⟨hrev, hh, hμ', hreg⟩ := Δ.turnedDisc_spec hjl hgood hμ hw
  obtain ⟨η, T₀, hηc, hηI, hηJ, hηlim⟩ := exists_rotateFamily_abscissa hJ.2.2.2.1
  obtain ⟨hsm, K, hK, hpc⟩ :=
    Δ.exists_isPieceTriangle_of_mem hij hjl hil hab hgood.path hac (he i l hil) hJ hU
  obtain ⟨K₂, hK₂, hpc₂⟩ := hpc.exists_rotate he' hsm hK
  have hsq' : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      rotateFamily J z q (rotateFamily J z q t) = -t := fun z hz =>
    hsq _ (mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz)))
  have htop := Δ.isVertexGluable_top (i := l) (j := i) (l := j) hil.symm hij hjl.symm
    (he l j hjl.symm) hp hp' hrev hsq' hηc hηI hηJ hηlim
    (fun _ _ _ _ _ _ _ _ _ h =>
      Δ.exists_isPuncturedCoeff_rotateFamily (F := fun _ => ⟨J, hJ⟩) hij hjl h isOpen_univ
        fun x₀ => (contDiffOn_coefficients_family hJ.1 x₀).comp contDiff_snd.contDiffOn
          fun _ hq => hq.2)
    (v := ⟨y'.1, y'.2.2, y'.2.1⟩) (z := ⟨y.1, y.2.2, y.2.1⟩)
    (rotateTriangle_mem_triangleModuli hsq hU) (contMDiffOn_rotateTriangle hsm) hK₂ hpc₂ hbij
    hμ' hh hreg fun a ha => by
      have hk : rotateClass (spliceSecond φ c) =
          spliceThird (rotateClass c) (Duality.classMap φ) :=
        rotateClass_spliceSecond hNc hNo hNd φ c
      obtain ⟨a, rfl⟩ := rotateTriangle.surjective a
      rw [← hk, rotateTriangle_mem_triangleModuli_iff hsq] at ha
      obtain ⟨has, Ka, hKa, hpa⟩ :=
        Δ.exists_isPieceTriangle_of_mem hij hjl hil hab hgood.path hac (he i l hil) hJ ha
      exact ⟨contMDiffOn_rotateTriangle has, hpa.exists_rotate he' has hKa⟩
  exact IsVertexGluable.of_rotate (k := 0) hsq
    (rotateClass_spliceSecond hNc hNo hNd φ c) htop

include hp hp' hij hjl hil hbc hac hJ he in
/-- **Gluing at `-i`.**  A triangle of a family whose twice turned linearisation is bijective and
a disc of index one of a regular path leaving it at `-i` can be glued. -/
theorem isVertexGluable_first (hgood : Δ.IsRegularPath p i j hij Jab) {x' : D.Generator i j}
    {c : D.TriClass x' y v}
    {U : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c)
    (hbij : ∀ Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) y.1 v.1 x'.1 Φ Ψ V W' ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) (rotateTriangle (rotateTriangle U)) →
        Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily J))
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily J)))
            (0, ξ)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
              (Punctured.PuncturedSections D.d isSpaced_zero p))))
    {φ : D.DiscClass x x'} (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    {w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 x'.1 φ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsVertexGluable (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (spliceFirst φ c) →
      C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) 2 U
      (Duality.halfTurn w) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq := Δ.sq_of_isTriangleFamily hJ
  have he' := (he i j hij).contMDiff
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := j) (j := l) (l := i)
  obtain ⟨hrev, hh, hμ', hreg⟩ := Δ.turnedDisc_spec hij hgood hμ hw
  obtain ⟨η, T₀, hηc, hηI, hηJ, hηlim⟩ := exists_rotateFamily_two_abscissa hJ.2.2.1
  obtain ⟨hsm, K, hK, hpc⟩ :=
    Δ.exists_isPieceTriangle_of_mem hij hjl hil hgood.path hbc hac (he i l hil) hJ hU
  obtain ⟨K₁, hK₁, hpc₁⟩ := hpc.exists_rotate he' hsm hK
  obtain ⟨K₂, hK₂, hpc₂⟩ := hpc₁.exists_rotate he' (contMDiffOn_rotateTriangle hsm) hK₁
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, vertexShiftFun z ∈ Metric.ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz))
  have hsq' : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      rotateFamily J z q (rotateFamily J z q t) = -t := fun z hz => hsq _ (hball z hz)
  have hk : rotateClass (rotateClass (spliceFirst φ c)) =
      spliceThird (rotateClass (rotateClass c)) (Duality.classMap φ) :=
    rotateClass_rotateClass_spliceFirst hNc hNo hNd φ c
  have htop := Δ.isVertexGluable_top (i := j) (j := l) (l := i) hjl hil.symm hij.symm
    (he j i hij.symm) hp hp' (J := rotateFamily (rotateFamily J)) hrev
    (fun z hz => hsq' _ (hball z hz)) hηc hηI hηJ hηlim
    (fun _ _ _ _ _ _ _ _ _ h =>
      Δ.exists_isPuncturedCoeff_rotateFamily_two (F := fun _ => ⟨J, hJ⟩) hij hjl h isOpen_univ
        fun x₀ => (contDiffOn_coefficients_family hJ.1 x₀).comp contDiff_snd.contDiffOn
          fun _ hq => hq.2)
    (v := ⟨x'.1, x'.2.2, x'.2.1⟩) (z := ⟨x.1, x.2.2, x.2.1⟩)
    (rotateTriangle_mem_triangleModuli hsq' (rotateTriangle_mem_triangleModuli hsq hU))
    (contMDiffOn_rotateTriangle (contMDiffOn_rotateTriangle hsm)) hK₂ hpc₂ hbij
    hμ' hh hreg fun a ha => by
      obtain ⟨a, rfl⟩ := rotateTriangle.surjective a
      obtain ⟨a, rfl⟩ := rotateTriangle.surjective a
      rw [← hk, rotateTriangle_mem_triangleModuli_iff hsq',
        rotateTriangle_mem_triangleModuli_iff hsq] at ha
      obtain ⟨has, Ka, hKa, hpa⟩ :=
        Δ.exists_isPieceTriangle_of_mem hij hjl hil hgood.path hbc hac (he i l hil) hJ ha
      obtain ⟨Kb, hKb, hpb⟩ := hpa.exists_rotate he' has hKa
      exact ⟨contMDiffOn_rotateTriangle (contMDiffOn_rotateTriangle has),
        hpb.exists_rotate he' (contMDiffOn_rotateTriangle has) hKb⟩
  exact IsVertexGluable.of_rotate (k := 1) hsq rfl (IsVertexGluable.of_rotate (k := 0) hsq' hk htop)

end MultiAnalyticData

end FloerAnalysis
