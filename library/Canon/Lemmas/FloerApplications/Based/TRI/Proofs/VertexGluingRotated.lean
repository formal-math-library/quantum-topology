/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.HomotopyGluedTop
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.GenericPaths
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TopVertexGlue
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleRotationFamily
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleSingleBreak
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.VertexGluingRotated

/-!
# Gluing at the incoming vertices, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.Proofs.VertexGluingRotated`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Complex Set Filter Topology HeegaardFloer
open scoped Manifold Real ENNReal ContDiff

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

open Duality (reversePath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Im : ModelWithCorners ℝ E H} {X : Type*} [MetricSpace X] [ChartedSpace H X]
  {Tα Tβ Tγ : Set X} {x y v : X} {J : EndomorphismFamily Im X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {ψ' : TriangleClass Tγ Tα Tβ v x y}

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

end FarFloer.Based
