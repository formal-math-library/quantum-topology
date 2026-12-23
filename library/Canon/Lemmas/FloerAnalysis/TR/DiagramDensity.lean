/-
Near every non-constant disc finitely many directions make the singular parameters null.
-/
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FloerAnalysis.TR.CoveringFamily
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.TR.DiagramPieces
import Canon.Lemmas.FloerAnalysis.TR.Genericity
import Canon.Lemmas.FloerAnalysis.TR.NullSingular
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.Transversality

/-!
# Singular parameters of the families of a diagram

Let every disc have a chart family and Fredholm linearisation.  At a non-constant disc `u`
finitely many directions of perturbation make the derivative of the equation in parameters and
sections onto; the same directions do so at the sections of the discs near `u`, so does every
family in directions that contain them, and for such families the singular parameters are null.
This is the hypothesis of perturbation of the argument of genericity on the pieces.

## Main results

* `FloerAnalysis.TR.surjective_fderiv_directionFamily_of_subset`: more directions keep ontoness.
* `FloerAnalysis.TR.isNullSingularAt_of_surjective`: null singular parameters at one disc.
* `FloerAnalysis.TR.exists_finset_isNullSingularAt`: near every disc of a piece.
* `FloerAnalysis.TR.hasNullSingularDirections`: the input of the proof of transversality.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.TR

variable {D : PointedDiagram} {A : AnalyticData D}

/-- Whitney discs near a given one have its end points. -/
theorem eventually_ends_eq {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u) :
    ∀ᶠ v in 𝓝 u, ∀ x' y' : D.Generator,
      IsWhitneyDisk (lowerTorus D) (upperTorus D) x'.1 y'.1 v → x' = x ∧ y' = y := by
  have key : ∀ (g : D.Generator) (z : closedBall (0 : ℂ) 1), u z = g.1 →
      ∀ᶠ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) in 𝓝 u,
        ∀ g' : D.Generator, v z = g'.1 → g' = g := by
    intro g z hz
    have hS : IsClosed ((lowerTorus D ∩ upperTorus D) \ {g.1}) :=
      finite_inter_tori.sdiff.isClosed
    refine ((continuous_eval_const z).continuousAt.eventually_mem
      (hS.isOpen_compl.mem_nhds (x := u z) fun h => h.2 hz)).mono fun v hv g' hg' => ?_
    by_contra hne
    exact hv ⟨hg' ▸ g'.2, fun h => hne (Subtype.ext (hg'.symm.trans h))⟩
  filter_upwards [key x ⟨-Complex.I, by simp⟩ (hu.1 _ rfl),
    key y ⟨Complex.I, by simp⟩ (hu.2.1 _ rfl)] with v h₁ h₂ x' y' hv
  exact ⟨h₁ x' (hv.1 _ rfl), h₂ y' (hv.2.1 _ rfl)⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : D.Generator}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ}

/-- In a chart family the family in given directions gives coefficients of the strip equation,
with parameters in an open set about `0`. -/
theorem exists_isStripCoeff_directionFamily
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (J : A.PathsOf) {m : ℕ}
    (Y : Fin m → A.DirectionOf) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin m)) ∈ U ∧
      IsStripCoeff U ρ (R + 1) (chartLead Φ fun c => (A.directionFamily J Y c).1)
        (chartZero Φ fun c => (A.directionFamily J Y c).1) := by
  obtain ⟨hU, h0, -, -, hsm, -⟩ := A.directionFamily_spec J Y
  exact ⟨_, h0, isStripCoeff_of_paths h hU (A.directionFamily J Y) hsm⟩

/-- At a section of a disc the derivative of a family in the section is Fredholm, so its kernel
is finite-dimensional. -/
theorem finiteDimensional_ker_slice_directionFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : HasDiscIndex A p)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) {J : A.PathsOf}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : IsDisc A J x y v) {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ v) {m : ℕ}
    (Y : Fin m → A.DirectionOf) :
    FiniteDimensional ℝ ((fderiv ℝ (stripMap (chartLead Φ fun c => (A.directionFamily J Y c).1)
      (chartZero Φ fun c => (A.directionFamily J Y c).1)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (StripSections D.d p))).ker := by
  obtain ⟨U, h0, hsc⟩ := exists_isStripCoeff_directionFamily h J Y
  have hd := ((contDiffOn_stripMap (p := p) hp hp' hsc).contDiffAt
    ((isOpen_stripDomain hp hp' hsc.isOpen ρ).mem_nhds (x := (0, ξ)) ⟨h0, hξ.1⟩)).differentiableAt
      (by simp)
  have hd' := ((contDiffOn_stripMap (p := p) hp hp' (isStripCoeff_const h (EuclideanSpace ℝ (Fin 0))
    (A.directionFamily J Y 0))).contDiffAt ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
      (x := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⟨mem_univ _, hξ.1⟩)).differentiableAt (by simp)
  rw [fderiv_slice Φ (fun c => (A.directionFamily J Y c).1) 0 ξ hd hd']
  obtain ⟨-, -, hJ, -⟩ := A.directionFamily_spec J Y
  rw [hJ]
  exact (hindex J x y v hv Φ Ψ V W ρ R h ξ hξ).1.finite_ker

/-- A family in directions that contain those of another has an onto derivative where that one
has. -/
theorem surjective_fderiv_directionFamily_of_subset (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (J : A.PathsOf) {m₀ : ℕ}
    {Y₀ : Fin m₀ → A.DirectionOf} {m : ℕ} {Y : Fin m → A.DirectionOf}
    (hcov : ∀ i, ∃ j, Y j = Y₀ i) {ξ : StripSections D.d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (chartLead Φ fun c => (A.directionFamily J Y₀ c).1)
        (chartZero Φ fun c => (A.directionFamily J Y₀ c).1)) (0, ξ))) :
    Function.Surjective (fderiv ℝ (stripMap (chartLead Φ fun c => (A.directionFamily J Y c).1)
      (chartZero Φ fun c => (A.directionFamily J Y c).1)) (0, ξ)) := by
  classical
  obtain ⟨hU₀, h0₀, hJ₀, -, hsm₀, -, hder₀⟩ := A.directionFamily_spec J Y₀
  obtain ⟨hU, h0, hJ, -, hsm, -, hder⟩ := A.directionFamily_spec J Y
  choose σ hσ using hcov
  refine surjective_fderiv_stripMap_of_covering hp hp'
    (isStripCoeff_of_paths h hU₀ (A.directionFamily J Y₀) hsm₀)
    (isStripCoeff_of_paths h hU (A.directionFamily J Y) hsm) h0₀ h0 (by rw [hJ₀, hJ])
    (fun a => WithLp.toLp 2 fun j => ∑ i ∈ Finset.univ.filter (σ · = j), a i)
    (fun a s hs z => ?_) ⟨h0₀, hξ⟩ hsurj
  have hz : (s, extChartAt 𝓘(ℝ, Fin D.d → ℂ) z z) ∈
      Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) z).target :=
    ⟨hs, mem_extChartAt_target z⟩
  have hself : ∀ K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      GLUB.flatPath K s z = coefficients K z (s, extChartAt 𝓘(ℝ, Fin D.d → ℂ) z z) :=
    fun K => (coefficients_self K s z).symm
  simp only [hself]
  refine ⟨_, hder₀ z _ hz a, (hder z _ hz _).congr_deriv ?_⟩
  set T : A.DirectionOf → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun Z =>
    (coefficients Z.1 z (s, extChartAt 𝓘(ℝ, Fin D.d → ℂ) z z)).comp
        (coefficients J.1 z (s, extChartAt 𝓘(ℝ, Fin D.d → ℂ) z z)) -
      (coefficients J.1 z (s, extChartAt 𝓘(ℝ, Fin D.d → ℂ) z z)).comp
        (coefficients Z.1 z (s, extChartAt 𝓘(ℝ, Fin D.d → ℂ) z z))
  show (∑ j, (∑ i ∈ Finset.univ.filter (σ · = j), a i) • T (Y j)) = ∑ i, a i • T (Y₀ i)
  rw [← Finset.sum_fiberwise Finset.univ σ fun i => a i • T (Y₀ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Finset.sum_smul (f := fun i => a i) (x := T (Y j))).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hσ i, (Finset.mem_filter.1 hi).2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}

/-- Where a family in given directions has an onto derivative at the section of a disc, its small
singular parameters near this disc are null. -/
theorem isNullSingularAt_of_surjective (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : HasDiscIndex A p)
    (hreg : ∀ (J : A.PathsOf) (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsDisc A J x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (J : A.PathsOf)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : IsDisc A J x y v) {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ v) {m : ℕ}
    (Y : Fin m → A.DirectionOf)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (chartLead Φ fun c => (A.directionFamily J Y c).1)
        (chartZero Φ fun c => (A.directionFamily J Y c).1)) (0, ξ))) (k : ℕ) :
    IsNullSingularAt (diagramPiece A e k) (IsRegularPieceDisc A p) (A.directionFamily J Y) v := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  obtain ⟨U, h0, hsc⟩ := exists_isStripCoeff_directionFamily h J Y
  obtain ⟨-, -, hFJ, hFc, -⟩ := A.directionFamily_spec J Y
  have := finiteDimensional_ker_slice_directionFamily hp hp' hindex h hv hξ Y
  set F := A.directionFamily J Y
  have hconst : ∀ (c : EuclideanSpace ℝ (Fin m)) (η : StripSections D.d p),
      (c, η) ∈ stripDomain (d := D.d) (p := p) U ρ → DifferentiableAt ℝ
      (stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => (F c).1)
        (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => (F c).1))
      ((0 : EuclideanSpace ℝ (Fin 0)), η) := by
    intro c η hcη
    have hmem : ((0 : EuclideanSpace ℝ (Fin 0)), η) ∈
        stripDomain (d := D.d) (p := p) univ ρ := ⟨mem_univ _, hcη.2⟩
    have hd := (contDiffOn_stripMap (p := p) hp hp'
      (isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) (F c))).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hmem)
    exact hd.differentiableAt (by simp)
  have hsec : ∀ O ∈ 𝓝 ξ, ∃ N ∈ 𝓝 v, ∃ δ > 0, ∀ c, ‖c‖ < δ → ∀ w ∈ N, IsDisc A (F c) x y w →
      ∃ η ∈ O, IsSectionOf Φ ρ η w ∧
        stripMap (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1) (c, η) = 0 := by
    intro O hO
    have ht : Tendsto (fun q : EuclideanSpace ℝ (Fin m) ×
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) => (F q.1, q.2))
        (𝓝 0 ×ˢ 𝓝 v) (𝓝 (J, v)) := by
      rw [nhds_prod_eq]
      exact (hFJ ▸ hFc.tendsto).prodMap tendsto_id
    obtain ⟨s, hs, N, hN, hsub⟩ := mem_prod_iff.1
      (ht.eventually (eventually_exists_section_mem h hp hp' hindex hv hξ hreg hO))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨N, hN, δ, hδ, fun c hc w hw hQ => ?_⟩
    obtain ⟨⟨η, hη⟩, hin⟩ := hsub (mk_mem_prod (hball (mem_ball_zero_iff.2 hc)) hw) hQ
    exact ⟨η, hin η hη, hη, IsDisc.stripMap_eq_zero (F := F) h hQ hη⟩
  have hξD : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := D.d) (p := p) U ρ :=
    ⟨h0, hξ.1⟩
  obtain ⟨N, hN, δ, hδ, hnull⟩ := exists_nhds_null_singular h (J := fun c => (F c).1)
    (isOpen_stripDomain hp hp' hsc.isOpen ρ) (contDiffOn_stripMap hp hp' hsc) hconst hξD hsurj
    (u := v) (fun c w => IsDisc A (F c) x y w) hsec
  have hN' := inter_mem hN (eventually_ends_eq hv.1)
  refine ⟨_, hN', δ, hδ, measure_mono_null ?_ hnull⟩
  rintro c ⟨hc, w, ⟨hwp, hwN, hwends⟩, hnot⟩
  obtain ⟨x', y', hdw⟩ := exists_isDisc_of_mem_diagramPiece hwp
  obtain ⟨rfl, rfl⟩ := hwends x' y' hdw.1
  exact ⟨hc, w, hwN, hdw, fun hw' => hnot ⟨_, _, hdw, hw'⟩⟩

/-- Near a non-constant disc finitely many directions give, at the sections of the discs of the
same path, an onto derivative in every family in directions containing them. -/
theorem exists_finset_surjective (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : HasDiscIndex A p)
    (hreg : ∀ (J : A.PathsOf) (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsDisc A J x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (J : A.PathsOf)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A J x y u) (hne : ∃ z z', u z ≠ u z') {ξ₀ : StripSections D.d p}
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) {S : Set ℝ} (hS : IsClosed S) (hhalf : (1 / 2 : ℝ) ∉ S) :
    ∃ Ys : Finset A.DirectionOf, (∀ Y ∈ Ys, ∀ s ∈ S, ∀ q, Y.1 s q = 0) ∧
      ∀ᶠ v in 𝓝 u, IsDisc A J x y v →
      ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ v ∧ ∀ {m : ℕ} (Y : Fin m → A.DirectionOf),
        ↑Ys ⊆ range Y → Function.Surjective (fderiv ℝ
          (stripMap (chartLead Φ fun c => (A.directionFamily J Y c).1)
            (chartZero Φ fun c => (A.directionFamily J Y c).1)) (0, ξ)) := by
  classical
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  obtain ⟨m₀, Z, hZ, hdir⟩ :=
    exists_directions hp hp' hu hne h hξ₀ (hindex J x y u hu Φ Ψ V W ρ R h ξ₀ hξ₀).1
      hS hhalf
  set Y₀ : Fin m₀ → A.DirectionOf := fun i => ⟨Z i, (hZ i).1⟩
  obtain ⟨hU, h0, hJ, -, hsm, -, hder⟩ := A.directionFamily_spec J Y₀
  have hsurj := hdir Z (fun i => ⟨i, rfl⟩) _ _ hU h0 hJ hsm hder
  have hsc := isStripCoeff_of_paths h hU (A.directionFamily J Y₀) hsm
  set f₀ := stripMap (p := p) (chartLead Φ fun c => (A.directionFamily J Y₀ c).1)
    (chartZero Φ fun c => (A.directionFamily J Y₀ c).1)
  have hopen := isOpen_stripDomain (d := D.d) (p := p) hp hp' hsc.isOpen ρ
  have hmem : ((0 : EuclideanSpace ℝ (Fin m₀)), ξ₀) ∈
      stripDomain (d := D.d) (p := p) (A.directionDomain J Y₀) ρ := ⟨h0, hξ₀.1⟩
  have hι : ContinuousAt (fun ξ : StripSections D.d p =>
      ((0 : EuclideanSpace ℝ (Fin m₀)), ξ)) ξ₀ :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hfd : ContinuousAt (fun ξ => fderiv ℝ f₀ (0, ξ)) ξ₀ :=
    (((contDiffOn_stripMap hp hp' hsc).continuousOn_fderiv_of_isOpen hopen
      (by simp)).continuousAt (hopen.mem_nhds hmem)).comp_of_eq hι rfl
  have := finiteDimensional_ker_slice_directionFamily hp hp' hindex h hu hξ₀ Y₀
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f₀ (0, ξ₀))
  have hO : ∀ᶠ ξ in 𝓝 ξ₀, Function.Surjective (fderiv ℝ f₀ (0, ξ)) :=
    hfd.eventually (eventually_surjective_of_closedComplemented hsurj
      (Submodule.ClosedComplemented.of_finiteDimensional _))
  have hsec := eventually_exists_section_mem h hp hp' hindex hu hξ₀ hreg hO
  rw [nhds_prod_eq] at hsec
  refine ⟨Finset.univ.image Y₀, Finset.forall_mem_image.2 fun i _ => (hZ i).2, hsec.curry.self_of_nhds.mono fun v hv hd => ?_⟩
  obtain ⟨⟨ξ, hξ⟩, hall⟩ := hv hd
  exact ⟨ξ, hξ, fun {m} Y hY => surjective_fderiv_directionFamily_of_subset hp hp' h J
    (fun i => hY (Finset.mem_image_of_mem Y₀ (Finset.mem_univ i))) hξ.1 (hall ξ hξ)⟩

/-- **Null sets of singular parameters.**  Every disc of a piece has a neighbourhood and finitely
many directions, zero at the times in a given closed set without `1 / 2`, so that for all families in directions containing these the singular parameters
are null at every disc of the piece near it. -/
theorem exists_finset_isNullSingularAt (hp : 2 < p) (hp' : p ≠ ⊤) (hcharts : HasDiscCharts A p)
    (hindex : HasDiscIndex A p)
    (hreg : ∀ (J : A.PathsOf) (x y : D.Generator)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsDisc A J x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1)
    (k : ℕ) (J : A.PathsOf) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ diagramPiece A e k J) {S : Set ℝ} (hS : IsClosed S) (hhalf : (1 / 2 : ℝ) ∉ S) :
    ∃ Ys : Finset A.DirectionOf, (∀ Y ∈ Ys, ∀ s ∈ S, ∀ q, Y.1 s q = 0) ∧ ∃ N ∈ 𝓝 u, ∀ {m : ℕ} (Y : Fin m → A.DirectionOf),
      ↑Ys ⊆ range Y → ∀ v ∈ diagramPiece A e k J ∩ N, IsNullSingularAt (diagramPiece A e k)
        (IsRegularPieceDisc A p) (A.directionFamily J Y) v := by
  obtain ⟨x, y, hd⟩ := exists_isDisc_of_mem_diagramPiece hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ₀, hξ₀⟩ := hcharts J x y u hd
  obtain ⟨Ys, hYs, hev⟩ := exists_finset_surjective hp hp' hindex (fun J v => hreg J x y v) h J hd
    (exists_ne_of_mem_diagramPiece hu) hξ₀ hS hhalf
  refine ⟨Ys, hYs, _, hev.and (eventually_ends_eq hd.1), fun {m} Y hY v hv => ?_⟩
  obtain ⟨hvp, hsurj, hends⟩ := hv
  obtain ⟨x', y', hdv⟩ := exists_isDisc_of_mem_diagramPiece hvp
  obtain ⟨rfl, rfl⟩ := hends x' y' hdv.1
  obtain ⟨ξ, hξ, hs⟩ := hsurj hdv
  exact isNullSingularAt_of_surjective hp hp' hindex (fun J v => hreg J x' y' v) h J hdv hξ Y
    (hs Y hY) k

/-- With chart families, Fredholm linearisations and smooth discs, near every disc of every piece
finitely many directions make the singular parameters null. -/
theorem hasNullSingularDirections (hp : 2 < p) (hp' : p ≠ ⊤) (hcharts : HasDiscCharts A p)
    (hindex : HasDiscIndex A p) (hsmooth : HasSmoothDiscs A) : HasNullSingularDirections A p :=
  fun _ _ k J _ hu => by
    obtain ⟨Ys, -, h⟩ := exists_finset_isNullSingularAt hp hp' hcharts hindex
      (fun J x y v => hsmooth x y J v) k J hu isClosed_empty (Set.notMem_empty _)
    exact ⟨Ys, h⟩

end FloerAnalysis.TR
