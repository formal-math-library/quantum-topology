/-
A regular triangle and a regular disc leaving its top vertex can be glued.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedCoeff
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedMembers
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# Gluing at the top vertex

A triangle with bijective linearisation and a regular disc of index one that leaves its top
vertex are, in joined chart families, two nondegenerate pieces.  So at every late time exactly one
triangle of the spliced class is spliced there with centred disc: the configuration is gluable.
The family is only assumed to be, near the vertex, the path of the disc read at an abscissa that
tends to that of the strip; the turns of a family are of this kind at the two other vertices
(Ozsváth and Szabó, proof of Theorem 8.12).

## Main results

* `FloerAnalysis.IsJoinedTop.mono`: the time of joined chart families can be raised.
* `FloerAnalysis.MultiAnalyticData.exists_abscissa_parameter`: a path read at an abscissa, as a
  family of constant paths near a disc.
* `FloerAnalysis.MultiAnalyticData.isVertexGluable_top`: gluing at the top vertex.
-/

open Set Metric Filter HeegaardFloer MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- The time of joined chart families can be raised. -/
theorem IsJoinedTop.mono {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {Tα Tβ Tγ : Set X} {x y v z : X} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
    (h : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hR : R ≤ R') :
    IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R' where
  fst :=
    { h.fst with
      time_nonneg := h.fst.time_nonneg.trans hR
      static_pos := fun q t hq h₁ h₂ => h.fst.static_pos q t hq (hR.trans_lt h₁) (hR.trans_lt h₂)
      static_neg := fun q t hq h₁ h₂ => h.fst.static_neg q t hq
        (h₁.trans_le (neg_le_neg hR)) (h₂.trans_le (neg_le_neg hR))
      static_corner := fun q a hq hqs hps h₁ h₂ => h.fst.static_corner q a hq hqs hps
        (h₁.trans_le (neg_le_neg hR)) (h₂.trans_le (neg_le_neg hR))
      zero_pos := fun a ha h₁ => h.fst.zero_pos a ha (hR.trans_lt h₁)
      zero_neg := fun a ha h₁ => h.fst.zero_neg a ha (h₁.trans_le (neg_le_neg hR))
      zero_corner := fun a ha h₁ => h.fst.zero_corner a ha (h₁.trans_le (neg_le_neg hR)) }
  snd :=
    { h.snd with
      time_nonneg := h.snd.time_nonneg.trans hR
      static_pos := fun q t hq h₁ h₂ => h.snd.static_pos q t hq (hR.trans_lt h₁) (hR.trans_lt h₂)
      static_neg := fun q t hq h₁ h₂ => h.snd.static_neg q t hq
        (h₁.trans_le (neg_le_neg hR)) (h₂.trans_le (neg_le_neg hR))
      zero_pos := fun a ha h₁ => h.snd.zero_pos a ha (hR.trans_lt h₁)
      zero_neg := fun a ha h₁ => h.snd.zero_neg a ha (h₁.trans_le (neg_le_neg hR)) }
  agree := fun s t t' w h₁ h₂ =>
    h.agree s t t' w (hR.trans_lt h₁) (h₂.trans_le (neg_le_neg hR))

/-- A path of the unit interval onto itself that is smooth on the line. -/
private def abscissaWave (c : ℝ) : ℝ := (1 - Real.cos c) / 2

/-- The wave takes its values in the unit interval. -/
private theorem abscissaWave_mem (c : ℝ) : abscissaWave c ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold abscissaWave; linarith [Real.cos_le_one c],
    by unfold abscissaWave; linarith [Real.neg_one_le_cos c]⟩

/-- The wave is left inverse to an arc cosine. -/
private theorem abscissaWave_arccos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    abscissaWave (Real.arccos (1 - 2 * s)) = s := by
  rw [abscissaWave, Real.cos_arccos (by linarith [hs.2]) (by linarith [hs.1])]
  ring

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- The values of a path of nearly symmetric structures at the wave of the parameter, as constant
paths, give coefficients of the strip equation in a chart family along a disc. -/
theorem isStripCoeff_frozenPath {i l : Fin N} (hil : i ≠ l)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {x y : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : TR.IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) x y Φ Ψ V W ρ R) :
    TR.IsStripCoeff (univ : Set ℝ) ρ (R + 1)
      (TR.chartLead Φ fun c : ℝ => fun _ => Jp (abscissaWave c))
      (TR.chartZero Φ fun c : ℝ => fun _ => Jp (abscissaWave c)) := by
  have hwave : ContDiff ℝ ∞ abscissaWave :=
    ((contDiff_const.sub Real.contDiff_cos).div_const 2)
  have hconst : ∀ c : ℝ,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        (fun _ => Jp (abscissaWave c)) := fun c =>
    ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2
        ⟨fun _ _ => hJp.1.1 _ (abscissaWave_mem c), fun x₀ =>
          ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJp.1).2 x₀).comp
            ((contDiff_const (c := abscissaWave c)).prodMk contDiff_snd).contDiffOn
            fun b hb => ⟨abscissaWave_mem c, hb.2⟩⟩,
      fun _ _ => hJp.2.1 _ (abscissaWave_mem c), fun _ _ => hJp.2.2 _ (abscissaWave_mem c)⟩
  refine TR.isStripCoeff_chart h isOpen_univ _ (fun c _ => (hconst c).1) (fun x₀ => ?_)
    (fun c _ z hz => ?_) fun c _ z hz => ?_
  · exact ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJp.1).2 x₀).comp
      ((hwave.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun b hb => ⟨abscissaWave_mem _, hb.2.2⟩
  · exact TorusChart.exists_straightening_upper (Δ.pairData i l hil).toNearlySymmetricData
      (hconst c) hz
  · exact TorusChart.exists_straightening_lower (Δ.pairData i l hil).toNearlySymmetricData
      (hconst c) hz

variable {i j l : Fin N}

/-- A path of nearly symmetric structures read at an abscissa tending to that of the strip is,
high in the strip, a family of constant paths with coefficients in a chart family along a disc,
read at a parameter that in a compact interval tends to that of the path. -/
theorem exists_abscissa_parameter (hil : i ≠ l)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {η : ℝ × ℝ → ℝ} {T₀ : ℝ}
    (hηc : ContinuousOn η (triangleStrip ∩ {q | T₀ < q.2}))
    (hηI : ∀ q ∈ triangleStrip, T₀ < q.2 → η q ∈ Icc (0 : ℝ) 1)
    (hηJ : ∀ q ∈ triangleStrip, T₀ < q.2 → J (trianglePoint q) = Jp (η q))
    (hηlim : ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → |η q - q.1| ≤ ε)
    {x y : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : TR.IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) x y Φ Ψ V W ρ R)
    (hT₀ : T₀ ≤ R) :
    ∃ (Jc : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (σ₀ : ℝ → ℝ) (τ : ℝ × ℝ → ℝ),
      TR.IsStripCoeff (univ : Set ℝ) ρ (R + 1) (TR.chartLead Φ Jc) (TR.chartZero Φ Jc) ∧
      Continuous σ₀ ∧ (∀ s, σ₀ s ∈ Icc 0 Real.pi) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Jc (σ₀ s) s = Jp s) ∧
      ContinuousOn τ (triangleStrip ∩ {q | R < q.2}) ∧
      (∀ q ∈ triangleStrip, R < q.2 → τ q ∈ Icc 0 Real.pi) ∧
      (∀ q ∈ triangleStrip, R < q.2 → J (trianglePoint q) = Jc (τ q) q.1) ∧
      ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → ‖τ q - σ₀ q.1‖ ≤ ε := by
  have harc : Continuous fun s : ℝ => Real.arccos (1 - 2 * s) :=
    Real.continuous_arccos.comp (by fun_prop)
  refine ⟨fun c _ => Jp (abscissaWave c), fun s => Real.arccos (1 - 2 * s),
    fun q => Real.arccos (1 - 2 * η q), isStripCoeff_frozenPath Δ hil hJp h, harc,
    fun s => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
    fun s hs => by simp only [abscissaWave_arccos hs],
    harc.comp_continuousOn (hηc.mono fun q hq => ⟨hq.1, hT₀.trans_lt hq.2⟩),
    fun q _ _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, fun q hq hqR => ?_, fun ε hε => ?_⟩
  · simp only [abscissaWave_arccos (hηI q hq (hT₀.trans_lt hqR))]
    exact hηJ q hq (hT₀.trans_lt hqR)
  · obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
        harc.continuousOn) ε hε
    obtain ⟨M, hM⟩ := hηlim (δ / 2) (half_pos hδ)
    refine ⟨max M T₀, fun q hq hqM => (dist_eq_norm _ _).symm.trans_le
      (hδε _ (hηI q hq ((le_max_right _ _).trans_lt hqM)) _ hq.1.1 ?_).le⟩
    rw [Real.dist_eq]
    linarith [hM q hq ((le_max_left _ _).trans_lt hqM)]

/-- **Gluing at the top vertex.**  A triangle with bijective linearisations and a regular disc of
index one leaving its top vertex are gluable among the triangles of the spliced class, for a
family that near this vertex is the path of the disc at an abscissa tending to that of the
strip. -/
theorem isVertexGluable_top (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJsq : ∀ w ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), J w q (J w q t) = -t)
    {η : ℝ × ℝ → ℝ} {T₀ : ℝ}
    (hηc : ContinuousOn η (triangleStrip ∩ {q | T₀ < q.2}))
    (hηI : ∀ q ∈ triangleStrip, T₀ < q.2 → η q ∈ Icc (0 : ℝ) 1)
    (hηJ : ∀ q ∈ triangleStrip, T₀ < q.2 → J (trianglePoint q) = Jp (η q))
    (hηlim : ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → |η q - q.1| ≤ ε)
    (hcoef : ∀ x y v Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v Φ Ψ V W' ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} univ ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    {x y : SymmetricProductSpace D.Surface D.d} {v z : D.Generator i l}
    {k₀ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k₀)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {K : ℝ} (hK : 0 < K) (hpc : IsPieceTriangle e x y v.1 K u)
    (hbij : ∀ Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v.1 Φ Ψ V W' ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u →
        Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ)).comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
              (Punctured.PuncturedSections D.d isSpaced_zero p))))
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v.1 z.1}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jp (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) v.1 z.1 φ)
    (hwreg : TR.IsRegularDisc p Jp (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      v.1 z.1 w)
    (hA : ∀ a ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (spliceThird k₀ φ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension a) puncturedTriangle ∧
        ∃ K > 0, IsPieceTriangle e x y z.1 K a) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      he.isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsVertexGluable (Subtype.val : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (spliceThird k₀ φ) →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) 0 u w := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    he.isClosedEmbedding.isEmbedding.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set A := Δ.pairData i l hil
  have hpath : A.IsPath Jp := hJp
  obtain ⟨hW, hq₀, -, heq⟩ := id hu
  obtain ⟨-, hWw, hqw, hhol⟩ := id hw
  obtain ⟨hwsm, hwends⟩ :=
    isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hpath (x := v) (y := z) hWw hhol
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R₁, hJ₁, ⟨ξ, hξ, hξρ⟩, hnear⟩ :=
    Δ.exists_joinedTop (p := p) hij hjl hil hJp he hp' hW hsm hK hpc hWw v.2 z.2 hwsm hwends
  set R := max R₁ T₀
  have hJ := hJ₁.mono (le_max_left R₁ T₀ : R₁ ≤ R)
  have hρ := hJ.fst.radius_pos
  have hT₀ : T₀ ≤ R := le_max_right _ _
  -- the piece of the disc and its centre
  obtain ⟨Kj, hjs⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  obtain ⟨z₁, z₂, hwne⟩ := GLUA.exists_ne_of_isMaslovIndex (D.pair i l hil).isCurveFamily_lower
    (D.pair i l hil).isCurveFamily_upper (D.pair i l hil).crosses v.2 hμ one_ne_zero hWw hqw
  have hnx : ∃ q, w q ≠ v.1 := by
    by_contra! h
    exact hwne ((h z₁).trans (h z₂).symm)
  have hfW : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → (q, stripForm w q) ∈ W₂ := fun q hq =>
    (hnear q ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1
  have hfs := StripDisc.contMDiffOn_stripForm hhol.1
  obtain ⟨p₀, hp₀, hk⟩ := GLUA.exists_chartVelocity_ne_zero_of_disc hJ.snd hWw hnx hfs hfW
  have hfc : Continuous fun q : ℝ × unitInterval => stripForm w ((q.2 : ℝ), q.1) :=
    (StripDisc.continuousOn_stripForm w).comp_continuous (by fun_prop)
      fun q => ⟨q.2.2, mem_univ _⟩
  set S := triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (spliceThird k₀ φ)
  have hUc : Continuous fun q : (S × ℝ) × unitInterval =>
      q.1.1.1 (GLUB.stripPointIn q.2 q.1.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (GLUB.continuous_stripPointIn.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  obtain ⟨ψ, Rc, εc, Φc, hεc, -, hsupp, hψ, hpos, -, hcen, hid⟩ := GLUB.exists_chartCentre
    (U := fun (a : S) s t => a.1 (GLUB.stripPointIn s t))
    hJ.snd.isOpen_target hJ.snd.contMDiffOn_inverse hfs hfc hfW hp₀ hk hUc
  have hsupp' : ∀ q : ℝ × ℝ, Rc < |q.2| → ψ q = 0 := fun q hq =>
    hsupp q fun h => not_le.2 hq (abs_le.2 h.2)
  have habw : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ₂ fun _ => Jp) (TR.chartZero Φ₂ fun _ => Jp) :=
    TR.isStripCoeff_chart hJ.snd isOpen_univ (fun _ => Jp) (fun _ _ => hJp.1)
      (fun x₀ => ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJp.1).2
        x₀).comp contDiff_snd.contDiffOn fun b hb => hb.2)
      (fun _ _ _ hq => TorusChart.exists_straightening_upper A.toNearlySymmetricData hpath hq)
      fun _ _ _ hq => TorusChart.exists_straightening_lower A.toNearlySymmetricData hpath hq
  have hr : ρ / 2 < ρ := half_lt_self hρ
  have hnear' : ∀ q ∈ strip, (q, stripForm w q) ∈ W₂ ∧
      ‖Ψ₂ (q, stripForm w q)‖ ≤ ρ / 2 / 2 := fun q hq =>
    ⟨(hnear q hq).1, (hnear q hq).2.trans_eq (by ring)⟩
  obtain ⟨n, Q, hQn, hQr, hQa, hQb, hQsol, hQfun⟩ := Punctured.exists_piece_of_strip_disc hp hp'
    hJ.snd habw (half_pos hρ) hr hJp.1 hWw hhol hwsm hwends hnear' hjs
    (fun c hc ha hb w' h hw' => GLUA.surjective_and_finrank_ker_deriv_of_isRegularDisc
      (A := A) (J := ⟨Jp, hpath⟩) (n := 1) hp hp' (A.hasDiscIndex hp hp')
      (by exact_mod_cast hμ) hw hwreg hJ.snd hjs c (hc.trans_lt hr) (fun q _ v' _ => ha q v')
      (fun q _ v' _ => hb q v') (fun q hq => hc.symm ▸ hnear' q hq) w' h hw')
    hψ hsupp' hpos.ne'
  -- the piece of the triangle
  obtain ⟨Rt, habt⟩ := hcoef _ _ _ _ _ _ _ _ _ hJ.fst
  have hzero : Punctured.puncturedMap (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ) = 0 :=
    puncturedMap_eq_zero_of_section hJ.fst hJsq hsm heq hξ
  obtain ⟨P, hP, hPtrue, hPa, hPb, hPsol⟩ := Punctured.exists_vertexPieces hp hp' habt
    (half_pos hρ) hr (fun q => by linarith [hξρ q]) hξ hzero
    (hbij _ _ _ _ _ _ hJ.fst ξ hξ) Q hQn hQr
  subst hPtrue
  have hrad : ∀ k, (P k).coeff.radius = ρ / 2 := fun k => (hP k).2
  -- glued zeros
  obtain ⟨Jc, σ₀, τ, hpar, hσ₀, hσ₀S, hσ₀K, hτc, hτS, hτJ, hτlim⟩ :=
    exists_abscissa_parameter Δ hil hJp hηc hηI hηJ hηlim hJ.snd hT₀
  have hglue : Punctured.HasGluedZeros P Φ₁ Φ₂ J :=
    hJ.hasGluedZeros (R₀ := R + 1) (lt_add_one R) rfl rfl hrad hPb hr hpar isCompact_Icc
      (convex_Icc _ _) hσ₀ hσ₀S hσ₀K hτc hτS hτJ hτlim hPa hQa hQb hp hp' (fun k => (hP k).1)
      (max_le le_rfl (by linarith [hJ.fst.time_nonneg]))
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  have hclose : HasCloseTriangles (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y z.1 J (Subtype.val : S → _) u w := by
    have := exists_mem_triangleModuli_of_close (J := J) hNc hNo hNd hW hWw
    rwa [hq₀, hqw] at this
  obtain ⟨hx, hy, -⟩ := IsWhitneyTriangle.vertices_mem hW
  have : Subsingleton (Fin (bif false then n else 0) → ℝ) := ⟨fun f g => funext fun i => i.elim0⟩
  obtain ⟨hex, huniq⟩ := exists_spliced_and_eq_of_centre (Φc := Φc) hJ hr rfl rfl hrad hPsol
    (fun q hq => (hQsol q hq).1) hp hp' hJsq hx hy z.2 hW hglue
    (by
      filter_upwards [eventually_ge_atTop (R + 1)] with T hT
      exact hcoef _ _ _ _ _ _ _ _ _ (hJ.isTriangleChart_glue hT))
    hclose Subtype.val_injective he
    (fun a => by
      obtain ⟨ha, -, -, haeq⟩ := a.2
      exact ⟨ha, (hA a.1 a.2).1, haeq, (hA a.1 a.2).2⟩) hεc hsupp hid hQfun
  refine ⟨Φc, ?_, hex, huniq⟩
  rw [show (fun s t => w (GLUB.stripPointIn s t)) =
    fun (s : unitInterval) t => stripForm w ((s : ℝ), t) from
      funext₂ fun s t => GLUB.apply_stripPointIn w s t]
  exact hcen _

end MultiAnalyticData

end FloerAnalysis
