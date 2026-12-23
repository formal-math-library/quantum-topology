/-
Gluing along a path of families at the three vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGluedTop
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGluedMembers
import Canon.Lemmas.FloerAnalysis.TRI.PathGluable
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegular
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.VertexGluingRotated

/-!
# Gluing along a path at the three vertices

A triangle of one time of a path of families, of index minus one and regular together with the
time, glues with a disc of index one of a good path at each of its three vertices: at every late
neck length exactly one time near the given one has a triangle of the spliced class that is spliced
there with centred disc.  At the top vertex the path only has to be, at the given time, the path of
the disc at an abscissa tending to that of the strip, and to move over a compact set; so the
automorphism of the disc that permutes the vertices gives the other two vertices (Ozsváth and
Szabó, proof of Proposition 8.13).

## Main results

* `FloerAnalysis.IsPathVertexGluable.of_rotate`: gluing one vertex further.
* `FloerAnalysis.MultiAnalyticData.isPathVertexGluable_top`: gluing at the top for paths that are
  asymptotically the path of the disc.
* `FloerAnalysis.MultiAnalyticData.isPathVertexGluable_third`,
  `FloerAnalysis.MultiAnalyticData.isPathVertexGluable_second`,
  `FloerAnalysis.MultiAnalyticData.isPathVertexGluable_first`: gluing at the three vertices.
-/

open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open Duality (reversePath)

/-- The turned coordinate has order three on the strip without the origin. -/
theorem cornerCoord_cornerCoord_cornerCoord {q : ℝ × ℝ} (hq : q ∈ triangleStrip) :
    cornerCoord (cornerCoord (cornerCoord q)) = q := by
  have h₁ := cornerCoord_mem_triangleStrip hq
  have h₂ := cornerCoord_mem_triangleStrip h₁
  have h₃ := cornerCoord_mem_triangleStrip h₂
  have e : trianglePoint (cornerCoord (cornerCoord (cornerCoord q))) = trianglePoint q := by
    rw [← vertexShiftFun_trianglePoint h₂, ← vertexShiftFun_trianglePoint h₁,
      ← vertexShiftFun_trianglePoint hq]
    exact congrArg Subtype.val
      (vertexShift_iterate_three ⟨_, (trianglePoint_mem hq).1⟩)
  have hre : ∀ x ∈ triangleStrip, ((x.1 : ℂ) + x.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 :=
    fun x hx => by simpa using hx.1.1
  have h := congrArg stripInv e
  rw [trianglePoint, trianglePoint, stripInv_stripMap (hre _ h₃),
    stripInv_stripMap (hre _ hq)] at h
  exact Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h)

section Rotate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}

/-- A path of families that moves only over a compact part of the strip does so when rotated. -/
theorem exists_compact_constant_rotateFamily [TopologicalSpace X] [ChartedSpace E X]
    {H : ℝ → EndomorphismFamily 𝓘(ℝ, E) X} {τ₀ : ℝ}
    (h : ∃ K ⊆ triangleStrip, IsCompact K ∧ ∀ q ∈ triangleStrip \ K, ∀ τ,
      H τ (trianglePoint q) = H τ₀ (trianglePoint q)) :
    ∃ K ⊆ triangleStrip, IsCompact K ∧ ∀ q ∈ triangleStrip \ K, ∀ τ,
      rotateFamily (H τ) (trianglePoint q) = rotateFamily (H τ₀) (trianglePoint q) := by
  obtain ⟨K, hKs, hK, he⟩ := h
  have hc := contDiffOn_cornerCoord.continuousOn
  refine ⟨cornerCoord ∘ cornerCoord '' K, image_subset_iff.2 fun q hq =>
      cornerCoord_mem_triangleStrip (cornerCoord_mem_triangleStrip (hKs hq)),
    hK.image_of_continuousOn
      ((hc.comp hc fun q hq => cornerCoord_mem_triangleStrip hq).mono hKs),
    fun q hq τ => ?_⟩
  show H τ (vertexShiftFun (trianglePoint q)) = H τ₀ (vertexShiftFun (trianglePoint q))
  rw [vertexShiftFun_trianglePoint hq.1]
  exact he _ ⟨cornerCoord_mem_triangleStrip hq.1,
    fun h => hq.2 ⟨_, h, cornerCoord_cornerCoord_cornerCoord hq.1⟩⟩ τ

variable [MetricSpace X] [ChartedSpace E X] {Tα Tβ Tγ : Set X} {x y v : X}
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, E) X}

/-- **Gluing one vertex further.**  A configuration can be glued at the vertex after `k` along a
path when the rotated one can be glued at `k` along the rotated path. -/
theorem IsPathVertexGluable.of_rotate
    (hH : ∀ τ, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, H τ z q (H τ z q w) = -w)
    {ψ : TriangleClass Tα Tβ Tγ x y v} {ψ' : TriangleClass Tγ Tα Tβ v x y}
    (hψ : rotateClass ψ = ψ') {τ₀ : ℝ} {k : Fin 3} {U D : C(closedBall (0 : ℂ) 1, X)}
    (h : IsPathVertexGluable (pathModuli (fun τ => rotateFamily (H τ)) ψ') τ₀ k
      (rotateTriangle U) D) :
    IsPathVertexGluable (pathModuli H ψ) τ₀ (k + 1) U D := by
  subst hψ
  let g : pathModuli H ψ ≃ₜ pathModuli (fun τ => rotateFamily (H τ)) (rotateClass ψ) :=
    ((Homeomorph.refl ℝ).prodCongr rotateTriangle).subtype fun a =>
      (rotateTriangle_mem_triangleModuli_iff (hH a.1)).symm
  have hev : ∀ a s t, (g a).1.2 (vertexReading k s t) = a.1.2 (vertexReading (k + 1) s t) :=
    fun a s t => by
      rw [vertexReading_add_one]
      rfl
  have hU : ∀ s t, rotateTriangle U (vertexReading k s t) = U (vertexReading (k + 1) s t) :=
    fun s t => by
      rw [vertexReading_add_one]
      rfl
  obtain ⟨Φ, hΦ, hex, huniq⟩ := h
  simp only [hU] at hΦ hex huniq
  refine ⟨fun a => Φ (g a), ⟨?_, fun a a' c h => hΦ.shift _ _ c (by simpa only [hev] using h), ?_⟩,
    fun ε hε => ?_, ?_⟩
  · exact hΦ.continuous.comp ((g.continuous.comp continuous_fst).prodMk continuous_snd)
  · obtain ⟨δ, hδ, hη⟩ := hΦ.exists_unique
    refine ⟨δ, hδ, fun η hη' => ?_⟩
    obtain ⟨ε, hε, hu⟩ := hη η hη'
    exact ⟨ε, hε, fun a p q hs => hu (g a) p q (by simpa only [hev] using hs)⟩
  · obtain ⟨T₀, hT₀⟩ := hex ε hε
    refine ⟨T₀, fun T hT => ?_⟩
    obtain ⟨b, hbτ, hb, hb₀⟩ := hT₀ T hT
    obtain ⟨a, rfl⟩ := g.surjective b
    exact ⟨a, hbτ, by simpa only [hev] using hb, hb₀⟩
  · obtain ⟨ε, hε, T₀, hT₀⟩ := huniq
    refine ⟨ε, hε, T₀, fun T hT a a' h₁ h₂ h₃ h₄ h₅ h₆ => g.injective
      (hT₀ T hT (g a) (g a') h₁ h₂ ?_ h₄ ?_ h₆)⟩ <;> simpa only [hev]

end Rotate

section Bijective

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' R₁ R₁' : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {τ₀ : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ ξ' : Punctured.PuncturedSections d isSpaced_zero p}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **Bijectivity in time and section is kept under rotation.** -/
theorem bijective_fderiv_path_rotateTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (h' : IsTriangleChart Tγ Tα Tβ v x y Φ' Ψ' V' W' ρ' R')
    (hab : Punctured.IsPuncturedCoeff {0} univ ρ R₁ (triangleLead Φ H) (triangleZero Φ H))
    (hab' : Punctured.IsPuncturedCoeff {0} univ ρ' R₁'
      (triangleLead Φ' fun τ => rotateFamily (H τ))
      (triangleZero Φ' fun τ => rotateFamily (H τ)))
    (hH : ∀ τ, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, H τ z q (H τ z q w) = -w)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (rotateTriangle u))
    (hzero : Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H) (τ₀, ξ) = 0)
    (hbij : Function.Bijective
      (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (τ₀, ξ))) :
    Function.Bijective (fderiv ℝ (Punctured.puncturedMap
      (triangleLead Φ' fun τ => rotateFamily (H τ))
      (triangleZero Φ' fun τ => rotateFamily (H τ))) (τ₀, ξ')) := by
  obtain ⟨-, G, N, hGN⟩ := exists_turnConjugation hp hp' h h' hab hab' (mem_univ τ₀)
    (fun τ _ => hH τ) hu hξ hξ' hzero
  refine (Function.Bijective.of_comp_iff _
    ((Equiv.refl ℝ).prodCongr G.toEquiv).bijective).1 ?_
  convert N.bijective.comp hbij using 1
  exact funext fun z => hGN z.1 z.2

end Bijective

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

/-- **Gluing along a path at the top vertex.**  A triangle of the time `τ₀` at which the derivative
in time and section is bijective and a regular disc of index one leaving its top vertex are
gluable among the triangles of the spliced class, for a path that moves only over a compact set
and at `τ₀` is near this vertex the path of the disc at an abscissa tending to that of the
strip. -/
theorem isPathVertexGluable_top (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hHsq : ∀ τ, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), H τ z q (H τ z q t) = -t)
    {τ₀ : ℝ} {η : ℝ × ℝ → ℝ} {T₀ : ℝ}
    (hηc : ContinuousOn η (triangleStrip ∩ {q | T₀ < q.2}))
    (hηI : ∀ q ∈ triangleStrip, T₀ < q.2 → η q ∈ Icc (0 : ℝ) 1)
    (hηJ : ∀ q ∈ triangleStrip, T₀ < q.2 → H τ₀ (trianglePoint q) = Jp (η q))
    (hηlim : ∀ ε > 0, ∃ M, ∀ q ∈ triangleStrip, M < q.2 → |η q - q.1| ≤ ε)
    (hconst : ∃ K ⊆ triangleStrip, IsCompact K ∧ ∀ q ∈ triangleStrip \ K, ∀ τ,
      H τ (trianglePoint q) = H τ₀ (trianglePoint q))
    (hcoef : ∀ x y v Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v Φ Ψ V W' ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} univ ρ R₁ (triangleLead Φ H) (triangleZero Φ H))
    (hcoef₀ : ∀ τ x y v Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v Φ Ψ V W' ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} univ ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => H τ)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => H τ))
    {x y : SymmetricProductSpace D.Surface D.d} {v z : D.Generator i l}
    {k₀ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ₀) k₀)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {K : ℝ} (hK : 0 < K) (hpc : IsPieceTriangle e x y v.1 K u)
    (hbij : ∀ Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v.1 Φ Ψ V W' ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u → Function.Bijective
          (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (τ₀, ξ)))
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v.1 z.1}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jp (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) v.1 z.1 φ)
    (hwreg : TR.IsRegularDisc p Jp (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      v.1 z.1 w)
    (hA : ∀ a ∈ pathModuli H (spliceThird k₀ φ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension a.2) puncturedTriangle ∧
        ∃ K > 0, IsPieceTriangle e x y z.1 K a.2) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      he.isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsPathVertexGluable (pathModuli H (spliceThird k₀ φ)) τ₀ 0 u w := by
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
  have hr : ρ / 2 < ρ := half_lt_self hρ
  -- the triangle as a piece
  obtain ⟨Rt, habt⟩ := hcoef _ _ _ _ _ _ _ _ _ hJ.fst
  obtain ⟨Q₀, hQ₀, hQ₀sol, hQ₀r, hQ₀a, hQ₀b⟩ := Punctured.exists_pathPiece hp hp' habt
    (mem_univ τ₀) (half_pos hρ) hr (fun q => by linarith [hξρ q])
    (puncturedMap_eq_zero_of_section hJ.fst (hHsq τ₀) hsm heq hξ)
    (hbij _ _ _ _ _ _ hJ.fst ξ hξ)
  -- the disc as a piece, with a centre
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
  set S := pathModuli H (spliceThird k₀ φ)
  have hUc : Continuous fun q : (S × ℝ) × unitInterval =>
      q.1.1.1.2 (GLUB.stripPointIn q.2 q.1.2) :=
    continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp
      (continuous_fst.comp continuous_fst)).prodMk (GLUB.continuous_stripPointIn.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  obtain ⟨ψ, Rw, εw, Φc, hεw, -, hsupp, hψ, hpos, -, hcen, hid⟩ := GLUB.exists_chartCentre
    (U := fun (a : S) s t => a.1.2 (GLUB.stripPointIn s t))
    hJ.snd.isOpen_target hJ.snd.contMDiffOn_inverse hfs hfc hfW hp₀ hk hUc
  have habw : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ₂ fun _ => Jp) (TR.chartZero Φ₂ fun _ => Jp) :=
    TR.isStripCoeff_chart hJ.snd isOpen_univ (fun _ => Jp) (fun _ _ => hJp.1)
      (fun x₀ => ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJp.1).2
        x₀).comp contDiff_snd.contDiffOn fun b hb => hb.2)
      (fun _ _ _ hq => TorusChart.exists_straightening_upper A.toNearlySymmetricData hpath hq)
      fun _ _ _ hq => TorusChart.exists_straightening_lower A.toNearlySymmetricData hpath hq
  have hnear' : ∀ q ∈ strip, (q, stripForm w q) ∈ W₂ ∧
      ‖Ψ₂ (q, stripForm w q)‖ ≤ ρ / 2 / 2 := fun q hq =>
    ⟨(hnear q hq).1, (hnear q hq).2.trans_eq (by ring)⟩
  obtain ⟨n, Q, hQn, hQr, hQa, hQb, hQsol, hQfun⟩ := Punctured.exists_piece_of_strip_disc hp hp'
    hJ.snd habw (half_pos hρ) hr hJp.1 hWw hhol hwsm hwends hnear' hjs
    (fun c hc ha hb w' h hw' => GLUA.surjective_and_finrank_ker_deriv_of_isRegularDisc
      (A := A) (J := ⟨Jp, hpath⟩) (n := 1) hp hp' (A.hasDiscIndex hp hp')
      (by exact_mod_cast hμ) hw hwreg hJ.snd hjs c (hc.trans_lt hr) (fun q _ v' _ => ha q v')
      (fun q _ v' _ => hb q v') (fun q hq => hc.symm ▸ hnear' q hq) w' h hw')
    hψ (fun q hq => hsupp q fun h => not_le.2 hq (abs_le.2 h.2)) hpos.ne'
  let P : ∀ b, Punctured.PuncturedPiece (CR.realSubspace D.d)
      (Punctured.isSpaced_vertexPunctures b) p (Fin (bif b then n else 0) → ℝ) := fun b =>
    match b with
    | false => Q₀
    | true => Q
  have : Subsingleton (Fin (bif false then n else 0) → ℝ) :=
    inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have hrad : ∀ b, (P b).coeff.radius = ρ / 2 := fun b => by
    cases b
    exacts [hQ₀r, hQr]
  have hsol₁ : ∀ q ∈ triangleStrip,
      stripForm u q = Φ₁ (q, Punctured.rep (P false).sol q) := fun q hq => by
    show stripForm u q = Φ₁ (q, Punctured.rep Q₀.sol q)
    rw [hQ₀sol]
    exact hξ.2 q hq
  have hsol₂ : ∀ q ∈ strip, stripForm w q = Φ₂ (q, Punctured.rep (P true).sol q) :=
    fun q hq => (hQsol q hq).1
  -- the glued zeros
  obtain ⟨Jc, σ₀, σ, hpar, hσ₀, hσ₀S, hσ₀K, hσc, hσS, hσJ, hσlim⟩ :=
    exists_abscissa_parameter Δ hil hJp hηc hηI hηJ hηlim hJ.snd hT₀
  obtain ⟨Kc, hKcs, hKc, hKc'⟩ := hconst
  obtain ⟨Rc, hRc⟩ := exists_subset_core hKc hKcs
  have hC₁ : Punctured.vertexPunctures false = {0} := rfl
  have hC₂ : Punctured.vertexPunctures true = ∅ := rfl
  have hglue : Punctured.HasGluedPathZeros P Φ₁ Φ₂ H τ₀ :=
    hJ.hasGluedPathZeros (R₀ := R + 1) hp hp' (lt_add_one R) hr hrad hQ₀b
      (hJ.eventually_glued_coefficients (lt_add_one R) hC₁ hC₂ hrad hQ₀b hr hpar isCompact_Icc
        (convex_Icc _ _) hσ₀ hσ₀S hσ₀K hσc hσS hσJ hσlim hQ₀a hQa hQb
        (max_le le_rfl (by linarith [hJ.fst.time_nonneg])))
      habt (mem_univ τ₀) (fun q hq hn => hKc' q ⟨hq, fun h => hn (hRc h)⟩)
      (hQ₀sol.symm ▸ hQ₀) hQn
  -- pairs and zeros
  have hcen' := exists_centre_iff (P := P) (ev := fun a : S => a.1.2) (Φc := Φc) (u₀ := u) hJ hr
    hC₁ hC₂ hrad hsol₂ hεw hsupp hid hQfun
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  obtain ⟨hx, hy, -⟩ := IsWhitneyTriangle.vertices_mem hW
  have hmem := exists_pair_of_glued_zero (hC := Punctured.isSpaced_vertexPunctures)
    (k := spliceThird k₀ φ) hJ hr hC₁ hC₂ hHsq hNc hNo hNd hp hp' hx hy z.2 hW hWw
    (by rw [← hq₀, ← hqw]) fun τ T hT => hcoef₀ τ _ _ _ _ _ _ _ _ _ (hJ.isTriangleChart_glue hT)
  have hsec := exists_section_of_pair (hC := Punctured.isSpaced_vertexPunctures) (p := p)
    (k := spliceThird k₀ φ) hJ hr hC₁ hC₂ hHsq he hp' fun a => hA a.1 a.2
  refine ⟨Φc, ?_, exists_path_spliced_of_centre hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' hW hglue
    hmem hcen', exists_forall_path_eq_of_centre hJ hr hC₁ hC₂ hrad hsol₁ hsol₂ hp hp' hglue hsec
    hcen'⟩
  rw [show (fun s t => w (GLUB.stripPointIn s t)) =
    fun (s : unitInterval) t => stripForm w ((s : ℝ), t) from
      funext₂ fun s t => GLUB.apply_stripPointIn w s t]
  exact hcen _

variable (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
  (torus (range ∘ D.curve a)) e) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {J : Fin N → Fin N → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJij : Δ.IsGoodPath p i j hij (J i j)) (hJjl : Δ.IsGoodPath p j l hjl (J j l))
  (hJil : Δ.IsGoodPath p i l hil (J i l)) {T : ℝ}
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T (H τ))
  (hHs : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
  (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
  (hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c (-1))
  {τ₀ : ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ₀) c)
  (hsurj : ∀ Φ Ψ V W' ρ R, IsTriangleChart (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W' ρ R →
    ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) u → Function.Surjective
        (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (τ₀, ξ)))
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

include hH in
/-- The families of a path agree over the ends, so outside a compact part of the strip. -/
theorem exists_compact_constant_path (τ₀ : ℝ) :
    ∃ K ⊆ triangleStrip, IsCompact K ∧ ∀ q ∈ triangleStrip \ K, ∀ τ,
      H τ (trianglePoint q) = H τ₀ (trianglePoint q) := by
  obtain ⟨K, hKs, hK, hends⟩ := exists_compact_of_notMem_ends T
  refine ⟨K, hKs, hK, fun q hq τ => ?_⟩
  have hm := trianglePoint_mem hq.1
  rcases hends q hq with he' | he' | he'
  · exact ((hH τ).2.2.1 _ hm he').trans ((hH τ₀).2.2.1 _ hm he').symm
  · exact ((hH τ).2.2.2.1 _ hm he').trans ((hH τ₀).2.2.2.1 _ hm he').symm
  · exact ((hH τ).2.2.2.2 _ hm he').trans ((hH τ₀).2.2.2.2 _ hm he').symm

include he hp hp' hij hjl hil hJij hJjl hJil hH hHs hfred hindex hc hu hsurj

/-- **Gluing along a path at `i`.**  A triangle of index minus one regular with the time and a
disc of index one of the good path leaving it at the top vertex can be glued. -/
theorem isPathVertexGluable_third {z : D.Generator i l} {φ : D.DiscClass v z}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 1)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i l) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) v.1 z.1 φ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsPathVertexGluable (pathModuli H (spliceThird c φ : D.TriClass x y z)) τ₀ 0 u w := by
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) (hH τ₀) hu
  obtain ⟨-, hWw, hqw, hhol⟩ := id hw
  have htop : ∀ q ∈ triangleStrip, T < q.2 → H τ₀ (trianglePoint q) = J i l q.1 :=
      fun q hq hqT => by
    have hre : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1.1
    have hsc : stripCoordinate (trianglePoint q) = q.1 := by
      simpa [discChart, trianglePoint] using
        stripCoordinate_inv_mul_discChart (r := 1) norm_one hre
    rw [(hH τ₀).2.2.2.2 _ (trianglePoint_mem hq)
      (stripMap_mem_outgoingEnd hre (by simpa using hqT)), hsc]
  exact Δ.isPathVertexGluable_top hij hjl hil (he i l hil) hp hp' hJil.path
    (fun τ => Δ.sq_of_isTriangleFamily (hH τ)) (η := Prod.fst) (T₀ := T) continuousOn_fst
    (fun q hq _ => hq.1.1) htop (fun ε hε => ⟨T, fun q _ _ => by simpa using hε.le⟩)
    (Δ.exists_compact_constant_path hH τ₀)
    (fun _ _ _ _ _ _ _ _ _ h => Δ.exists_isPuncturedCoeff_path hij hjl hH hHs h)
    (fun τ _ _ _ _ _ _ _ _ _ h =>
      (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const h ⟨H τ, hH τ⟩ 0)
    hu hsm hK hpc
    (fun _ _ _ _ _ _ h ξ hξ => Δ.bijective_fderiv_path hij hjl hil hJij.path hJjl.path hJil.path
      hH hHs hp hp' hfred hindex hc hu h hξ (hsurj _ _ _ _ _ _ h ξ hξ))
    hφ hw
    (hJil.regular hJil.path v z w ⟨hWw, hhol⟩
      (GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve l)
        (D.transverse i l hil) v.2 hφ one_ne_zero hWw hqw))
    fun a ha => Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path hJil.path
      (he i l hil) (hH a.1) ha

/-- In a chart family of the tori rotated once the derivative in time and section at the rotated
triangle is bijective. -/
theorem bijective_fderiv_path_rotate
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W' : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) v.1 x.1 y.1 Φ Ψ V W' ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (rotateTriangle u)) :
    Function.Bijective (fderiv ℝ (Punctured.puncturedMap
      (triangleLead Φ fun τ => rotateFamily (H τ))
      (triangleZero Φ fun τ => rotateFamily (H τ))) (τ₀, ξ)) := by
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) (hH τ₀) hu
  obtain ⟨hW, -, husm, heq⟩ := id hu
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, h₀, ξ₀, hξ₀, -⟩ :=
    Δ.exists_sectionChart_triangle hij hjl hil hJij.path (he i l hil) hp' hW hsm hK hpc
  obtain ⟨_, hab⟩ := Δ.exists_isPuncturedCoeff_path hij hjl hH hHs h₀
  obtain ⟨_, hab'⟩ := Δ.exists_isPuncturedCoeff_rotateFamily (F := fun τ => ⟨H τ, hH τ⟩) hij hjl h
    isOpen_univ hHs
  exact bijective_fderiv_path_rotateTriangle hp hp' h₀ h hab hab'
    (fun τ => Δ.sq_of_isTriangleFamily (hH τ)) husm hξ₀ hξ
    (puncturedMap_eq_zero_of_section h₀ (Δ.sq_of_isTriangleFamily (hH τ₀)) hsm heq hξ₀)
    (Δ.bijective_fderiv_path hij hjl hil hJij.path hJjl.path hJil.path hH hHs hp hp' hfred hindex
      hc hu h₀ hξ₀ (hsurj _ _ _ _ _ _ h₀ ξ₀ hξ₀))

/-- **Gluing along a path at `-1`.**  A triangle of index minus one regular with the time and a
disc of index one of the good path that ends at its vertex `-1` can be glued. -/
theorem isPathVertexGluable_second {y₀ : D.Generator j l} {φ : D.DiscClass y₀ y}
    (hφ : IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y₀.1 y.1 φ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsPathVertexGluable (pathModuli H (spliceSecond φ c : D.TriClass x y₀ v)) τ₀ 1 u
      (Duality.halfTurn w) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq := fun τ => Δ.sq_of_isTriangleFamily (hH τ)
  have hsq' : ∀ τ, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      rotateFamily (H τ) z q (rotateFamily (H τ) z q t) = -t := fun τ z hz =>
    hsq τ _ (mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz)))
  have he' := (he i j hij).contMDiff
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := l) (j := i) (l := j)
  obtain ⟨hrev, hh, hμ', hreg⟩ := Δ.turnedDisc_spec hjl hJjl.toIsRegularPath hφ hw
  obtain ⟨η, T₀, hηc, hηI, hηJ, hηlim⟩ := exists_rotateFamily_abscissa (hH τ₀).2.2.2.1
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) (hH τ₀) hu
  obtain ⟨K₂, hK₂, hpc₂⟩ := hpc.exists_rotate he' hsm hK
  have hk : rotateClass (spliceSecond φ c) =
      spliceThird (rotateClass c) (Duality.classMap φ) :=
    rotateClass_spliceSecond hNc hNo hNd φ c
  have htop := Δ.isPathVertexGluable_top (i := l) (j := i) (l := j) hil.symm hij hjl.symm
    (he l j hjl.symm) hp hp' hrev (H := fun τ => rotateFamily (H τ)) hsq' hηc hηI hηJ hηlim
    (exists_compact_constant_rotateFamily (Δ.exists_compact_constant_path hH τ₀))
    (fun _ _ _ _ _ _ _ _ _ h =>
      Δ.exists_isPuncturedCoeff_rotateFamily (F := fun τ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ hHs)
    (fun τ _ _ _ _ _ _ _ _ _ h =>
      Δ.exists_isPuncturedCoeff_rotateFamily (F := fun _ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ
        fun x₀ => (contDiffOn_coefficients_family (hH τ).1 x₀).comp contDiff_snd.contDiffOn
          fun _ hq => hq.2)
    (v := ⟨y.1, y.2.2, y.2.1⟩) (z := ⟨y₀.1, y₀.2.2, y₀.2.1⟩)
    (rotateTriangle_mem_triangleModuli (hsq τ₀) hu) (contMDiffOn_rotateTriangle hsm) hK₂ hpc₂
    (fun _ _ _ _ _ _ h ξ hξ => Δ.bijective_fderiv_path_rotate he hp hp' hij hjl hil hJij hJjl hJil
      hH hHs hfred hindex hc hu hsurj h hξ)
    hμ' hh hreg fun a ha => by
      obtain ⟨τ, b⟩ := a
      obtain ⟨b, rfl⟩ := rotateTriangle.surjective b
      have hb : b ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) (spliceSecond φ c) :=
        (rotateTriangle_mem_triangleModuli_iff (hsq τ)).1 (hk.symm ▸ ha)
      obtain ⟨hbs, Kb, hKb, hpb⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path
        hJjl.path hJil.path (he i l hil) (hH τ) hb
      exact ⟨contMDiffOn_rotateTriangle hbs, hpb.exists_rotate he' hbs hKb⟩
  exact IsPathVertexGluable.of_rotate (k := 0) hsq hk htop

/-- **Gluing along a path at `-i`.**  A triangle of index minus one regular with the time and a
disc of index one of the good path that ends at its vertex `-i` can be glued. -/
theorem isPathVertexGluable_first {x₀ : D.Generator i j} {φ : D.DiscClass x₀ x}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x₀.1 x.1 φ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsPathVertexGluable (pathModuli H (spliceFirst φ c : D.TriClass x₀ y v)) τ₀ 2 u
      (Duality.halfTurn w) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq := fun τ => Δ.sq_of_isTriangleFamily (hH τ)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, vertexShiftFun z ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz))
  have hsq' : ∀ τ, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      rotateFamily (H τ) z q (rotateFamily (H τ) z q t) = -t := fun τ z hz => hsq τ _ (hball z hz)
  have he' := (he i j hij).contMDiff
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := j) (j := l) (l := i)
  obtain ⟨hrev, hh, hμ', hreg⟩ := Δ.turnedDisc_spec hij hJij.toIsRegularPath hφ hw
  obtain ⟨η, T₀, hηc, hηI, hηJ, hηlim⟩ := exists_rotateFamily_two_abscissa (hH τ₀).2.2.1
  obtain ⟨hsm, K, hK, hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) (hH τ₀) hu
  obtain ⟨K₁, hK₁, hpc₁⟩ := hpc.exists_rotate he' hsm hK
  have hsm₁ := contMDiffOn_rotateTriangle hsm
  obtain ⟨K₂, hK₂, hpc₂⟩ := hpc₁.exists_rotate he' hsm₁ hK₁
  have hu₁ := rotateTriangle_mem_triangleModuli (hsq τ₀) hu
  obtain ⟨hW₁, -, husm₁, heq₁⟩ := id hu₁
  have hk : rotateClass (rotateClass (spliceFirst φ c)) =
      spliceThird (rotateClass (rotateClass c)) (Duality.classMap φ) :=
    rotateClass_rotateClass_spliceFirst hNc hNo hNd φ c
  have htop := Δ.isPathVertexGluable_top (i := j) (j := l) (l := i) hjl hil.symm hij.symm
    (he j i hij.symm) hp hp' hrev (H := fun τ => rotateFamily (rotateFamily (H τ)))
    (fun τ z hz => hsq' τ _ (hball z hz)) hηc hηI hηJ hηlim
    (exists_compact_constant_rotateFamily (H := fun τ => rotateFamily (H τ))
      (exists_compact_constant_rotateFamily (Δ.exists_compact_constant_path hH τ₀)))
    (fun _ _ _ _ _ _ _ _ _ h => Δ.exists_isPuncturedCoeff_rotateFamily_two
      (F := fun τ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ hHs)
    (fun τ _ _ _ _ _ _ _ _ _ h =>
      Δ.exists_isPuncturedCoeff_rotateFamily_two (F := fun _ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ
        fun x₀ => (contDiffOn_coefficients_family (hH τ).1 x₀).comp contDiff_snd.contDiffOn
          fun _ hq => hq.2)
    (v := ⟨x.1, x.2.2, x.2.1⟩) (z := ⟨x₀.1, x₀.2.2, x₀.2.1⟩)
    (rotateTriangle_mem_triangleModuli (hsq' τ₀) hu₁)
    (contMDiffOn_rotateTriangle hsm₁) hK₂ hpc₂
    (fun _ _ _ _ _ _ h ξ hξ => by
      obtain ⟨Φ₁, Ψ₁, V₁, W₁, ρ₁, R₁, h₁, ξ₁, hξ₁, -⟩ :=
        Δ.exists_sectionChart_triangle (i := l) (j := i) (l := j) hil.symm hij hjl.symm hJij.path
          (he l j hjl.symm) hp' hW₁ hsm₁ hK₁ hpc₁
      obtain ⟨_, hab⟩ := Δ.exists_isPuncturedCoeff_rotateFamily (F := fun τ => ⟨H τ, hH τ⟩) hij
        hjl h₁ isOpen_univ hHs
      obtain ⟨_, hab'⟩ := Δ.exists_isPuncturedCoeff_rotateFamily_two
        (F := fun τ => ⟨H τ, hH τ⟩) hij hjl h isOpen_univ hHs
      exact bijective_fderiv_path_rotateTriangle hp hp' h₁ h hab hab' hsq' husm₁ hξ₁ hξ
        (puncturedMap_eq_zero_of_section h₁ (hsq' τ₀) hsm₁ heq₁ hξ₁)
        (Δ.bijective_fderiv_path_rotate he hp hp' hij hjl hil hJij hJjl hJil hH hHs hfred hindex
          hc hu hsurj h₁ hξ₁))
    hμ' hh hreg fun a ha => by
      obtain ⟨τ, b⟩ := a
      obtain ⟨b, rfl⟩ := rotateTriangle.surjective b
      obtain ⟨b, rfl⟩ := rotateTriangle.surjective b
      have hb : b ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) (spliceFirst φ c) :=
        (rotateTriangle_mem_triangleModuli_iff (hsq τ)).1
          ((rotateTriangle_mem_triangleModuli_iff (hsq' τ)).1 (hk.symm ▸ ha))
      obtain ⟨hbs, Kb, hKb, hpb⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path
        hJjl.path hJil.path (he i l hil) (hH τ) hb
      obtain ⟨Kc, hKc, hpb'⟩ := hpb.exists_rotate he' hbs hKb
      exact ⟨contMDiffOn_rotateTriangle (contMDiffOn_rotateTriangle hbs),
        hpb'.exists_rotate he' (contMDiffOn_rotateTriangle hbs) hKc⟩
  exact IsPathVertexGluable.of_rotate (k := 1) hsq rfl
    (IsPathVertexGluable.of_rotate (k := 0) hsq' hk htop)

end MultiAnalyticData

end FloerAnalysis

end
