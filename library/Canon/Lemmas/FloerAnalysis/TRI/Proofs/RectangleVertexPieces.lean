/-
The pieces of a regular rectangle and a regular disc at an infinite end.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandChange
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClassNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuliLocal
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMovedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexHeight
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# The pieces at an infinite end of a rectangle

A regular rectangle of a class of index `-1` and a regular disc of index one at one of the two
infinite ends of its strip are, in joined chart families of a height near that of the rectangle,
the zeros of two nondegenerate pieces.  The rectangle is a zero of the equation with the height as
parameter whose derivative in height and section is bijective, so its piece has the derivative in
the height as column; the piece of the disc is normalised by a given weight (Ozsváth and Szabó,
proof of Theorem 8.16).

## Main results

* `FloerAnalysis.IsRegularRectangle.exists_bijective_fderiv_heightMap`: bijectivity in every chart
  family of one height.
* `FloerAnalysis.MultiAnalyticData.exists_discPiece`: the piece of a disc.
* `FloerAnalysis.MultiAnalyticData.exists_rectangleVertexCharts`: the chart families.
* `FloerAnalysis.MultiAnalyticData.exists_rectangleVertexPieces`: the pieces.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections PuncturedPiece IsPuncturedCoeff heightMap scaledZero bandChange
  rep)

section Regular

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {K : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
    (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- A map onto its target whose part in the second variable is Fredholm of index minus the
dimension of the first is bijective. -/
theorem bijective_of_surjective_of_index_add_finrank {E W L : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {A : E × W →L[ℝ] L} (hA : Function.Surjective A)
    (hF : (A.comp (ContinuousLinearMap.inr ℝ E W)).IsFredholm)
    (hi : (A.comp (ContinuousLinearMap.inr ℝ E W)).toLinearMap.index + Module.finrank ℝ E = 0) :
    Function.Bijective A := by
  obtain ⟨hfin, hker⟩ := finrank_ker_of_surjective A hA hF
  rw [hi, Int.natCast_eq_zero, Submodule.finrank_eq_zero] at hker
  exact ⟨LinearMap.ker_eq_bot.1 hker, hA⟩

/-- **A regular rectangle of index `-1` in the chart families of one height.**  There is a height
near its own such that in every chart family of that height in which it is a band section it is a
zero of the equation with the height as parameter, with bijective derivative in height and
section. -/
theorem IsRegularRectangle.exists_bijective_fderiv_heightMap (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasRectangleCoefficients a b c e V g P σ) (hJ : IsMovedRectangleFamily V g P σ J)
    (hμ : Polygon.IsRectangleClassIndex a b c e K (-1)) (hq : q ∈ rectangleModuli J K)
    (hreg : IsRegularRectangle a b c e p J q) :
    ∃ h δ : ℝ, q.1 = h + δ ∧ 1 / 5 ≤ h ∧ |δ| < bandRadius h ∧
      IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v q.1 q.2 ∧
      ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
        (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
        (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
        IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
          (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R →
        ∀ (C : Finset ℝ) (hC : IsSpaced C), C = {0, h} → ∀ ξ : PuncturedSections d hC p,
          IsBandSection h Φ ρ δ (rep ξ) q.2 →
          (∃ R', IsPuncturedCoeff C (Ioo (-bandRadius h) (bandRadius h)) ρ R' (heightLead h Φ J)
              (heightZero h Φ J)) ∧
            heightMap (heightLead h Φ J) (heightZero h Φ J) (deriv (rectangleBandWeight h)) (δ, ξ) = 0 ∧
            Function.Bijective (fderiv ℝ (heightMap (hC := hC) (p := p) (heightLead h Φ J)
              (heightZero h Φ J) (deriv (rectangleBandWeight h))) (δ, ξ)) := by
  obtain ⟨x', y', z', v', h, δ, Φ₀, Ψ₀, V₁, W₁, ρ₀, R₀, hC₀, ξ₀, hsm, hc, hq0, hh5, hδ, hξ₀,
    hzero, hsurj, hF, hindex⟩ := hreg
  obtain ⟨hh, hu, -, rfl⟩ := hq
  have e₀ := fun k => (apply_rectangleVertex hu k).symm.trans (apply_rectangleVertex hsm.2.1 k)
  obtain rfl : x = x' := e₀ 0
  obtain rfl : y = y' := e₀ 1
  obtain rfl : z = z' := e₀ 2
  obtain rfl : v = v' := e₀ 3
  refine ⟨h, δ, hq0, hh5, hδ, hsm, ?_⟩
  rintro Φ Ψ V₀ W₀ ρ R hch _ hC rfl ξ hξ
  obtain ⟨R', hab⟩ := hcoef x y z v h hh5 Φ Ψ V₀ W₀ ρ R hch univ _ isOpen_univ
    (hJ.isSmoothRectangleFamilies 0)
  obtain ⟨R₁, hab₀⟩ := hcoef x y z v h hh5 Φ₀ Ψ₀ V₁ W₁ ρ₀ R₀ hc univ _ isOpen_univ
    (hJ.isSmoothRectangleFamilies 0)
  have hbij₀ := bijective_of_surjective_of_index_add_finrank hsurj hF (by
    rw [hindex hh hu (-1) hμ]
    simp [Module.finrank_prod])
  obtain ⟨h0, hbij⟩ := hc.bijective_fderiv_rectangleEquation_change hch hp hp' hab₀ hab
    (c := (0 : EuclideanSpace ℝ (Fin 0))) ⟨mem_univ _, abs_lt.1 hδ⟩ (hq0 ▸ hsm) hξ₀ hξ hzero hbij₀
  refine ⟨⟨R', isPuncturedCoeff_height hab⟩, ?_, by
    rw [bijective_fderiv_heightMap_iff δ ξ]
    exact hbij⟩
  rw [← rectangleEquation_eq_heightMap (((0 : EuclideanSpace ℝ (Fin 0)), δ), ξ)]
  exact h0

end Regular

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **The piece of a regular disc of index one in a chart family,** over no punctures, normalised
by a weight in a window that does not vanish on the velocity of the disc. -/
theorem exists_discPiece {s : Fin N} (his : i ≠ s) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {x y : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve s))
    (hy : y ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve s))
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve s)) x y}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve s) φ 1)
    {g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hg : g ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jp (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve s)) x y φ)
    (hgreg : TR.IsRegularDisc p Jp (torus (range ∘ D.curve i)) (torus (range ∘ D.curve s)) x y g)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hdisc : TR.IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve s)) x y Φ Ψ V W ρ R)
    (hnear : ∀ a ∈ strip, (a, stripForm g a) ∈ W ∧ ‖Ψ (a, stripForm g a)‖ ≤ ρ / 4)
    {ψ : ℝ × ℝ → (Fin D.d → ℂ) →L[ℝ] ℝ} (hψ : Integrable ψ (volume.restrict strip)) {T : ℝ}
    (hψT : ∀ a ∉ Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T, ψ a = 0)
    (hne : ∫ a in strip, ψ a (GLUB.chartVelocity Ψ (stripForm g) a) ≠ 0)
    {C : Finset ℝ} (hC : IsSpaced C) (hC₀ : C = ∅) :
    ∃ (n : ℕ) (Q : PuncturedPiece (CR.realSubspace D.d) hC p (Fin n → ℝ)),
      Q.IsNondegenerate ∧ Q.coeff.radius = ρ / 2 ∧
      (∀ a η, Q.coeff.a a η =
        TR.chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => Jp) a (0, η)) ∧
      (∀ a η, Q.coeff.b a η =
        scaledZero C (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp) a (0, η)) ∧
      (∀ a ∈ strip, stripForm g a = Φ (a, rep Q.sol a) ∧ ‖rep Q.sol a‖ ≤ ρ / 2 / 2) ∧
      ∀ η, Q.functional η = 0 ↔ ∫ a in strip, ψ a (rep η a) = 0 := by
  subst hC₀
  set A := Δ.pairData i s his
  have hpath : A.IsPath Jp := hJp
  obtain ⟨-, hgW, -, hghol⟩ := id hg
  obtain ⟨hgsm, hgends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hpath
    (x := ⟨_, hx⟩) (y := ⟨_, hy⟩) hgW hghol
  have hρ : 0 < ρ := hdisc.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  have habw := TR.isStripCoeff_chart hdisc (isOpen_univ (X := EuclideanSpace ℝ (Fin 0)))
    (fun _ => Jp) (fun _ _ => hJp.1)
    (fun x₀ => ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJp.1).2
      x₀).comp contDiff_snd.contDiffOn fun b hb => hb.2)
    (fun _ _ _ ha => TorusChart.exists_straightening_upper A.toNearlySymmetricData hpath ha)
    fun _ _ _ ha => TorusChart.exists_straightening_lower A.toNearlySymmetricData hpath ha
  have hnear' : ∀ a ∈ strip, (a, stripForm g a) ∈ W ∧
      ‖Ψ (a, stripForm g a)‖ ≤ ρ / 2 / 2 := fun a ha =>
    ⟨(hnear a ha).1, (hnear a ha).2.trans_eq (by ring)⟩
  obtain ⟨Kj, hjs⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  exact Punctured.exists_piece_of_strip_disc hp hp' hdisc habw (half_pos hρ) hr hJp.1 hgW
    hghol hgsm hgends hnear' hjs
    (fun c hc ha hb w' h hw' => GLUA.surjective_and_finrank_ker_deriv_of_isRegularDisc
      (A := A) (J := ⟨_, hpath⟩) (x := ⟨_, hx⟩) (y := ⟨_, hy⟩) (φ := φ) (n := 1)
      hp hp' (A.hasDiscIndex hp hp') (by exact_mod_cast hφ) hg hgreg hdisc hjs c
      (hc.trans_lt hr) (fun a _ v' _ => ha a v') (fun a _ v' _ => hb a v')
      (fun a ha => hc.symm ▸ hnear' a ha) w' h hw')
    hψ (fun a ha => hψT a fun hm => not_le.2 ha (abs_le.2 hm.2)) hne

/-- **The chart families at an infinite end.**  A regular rectangle of a class of index `-1` and
a disc at the vertex `v` (`k = false`) or `x` (`k = true`) lie in joined chart families of a
height near that of the rectangle, in which the rectangle is a zero of the equation with the
height as parameter with bijective derivative in height and section. -/
theorem exists_rectangleVertexCharts (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {σ : Fin 4 → ℝ → ℝ}
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P σ)
    {J : RectangleFields D.Surface D.d}
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) (k : Bool)
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {K : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) K (-1))
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : q ∈ rectangleModuli J K)
    (hreg : IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p J q)
    {φ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve (bif k then j else o))) (bif k then w else v) (bif k then x else w)}
    (hw : w ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve (bif k then j else o)))
    {g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hg : g ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P (bif k then 0 else 3))
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve (bif k then j else o)))
      (bif k then w else v) (bif k then x else w) φ) :
    ∃ h c₀ Φ Ψ V W ρ R, q.1 = h + c₀ ∧ 1 / 5 ≤ h ∧ |c₀| < bandRadius h ∧
      IsJoinedRectangleVertex k (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v w Φ Ψ V W ρ R ∧
      (∀ a ∈ strip, (a, stripForm g a) ∈ W (!k) ∧ ‖Ψ (!k) (a, stripForm g a)‖ ≤ ρ / 4) ∧
      ∀ (C : Finset ℝ) (hC : IsSpaced C), C = {0, h} →
        ∃ ξ : PuncturedSections D.d hC p, IsBandSection h (Φ k) ρ c₀ (rep ξ) q.2 ∧
          (∀ a, ‖rep ξ a‖ ≤ ρ / 4) ∧
          (∃ R', IsPuncturedCoeff C (Ioo (-bandRadius h) (bandRadius h)) ρ R'
            (heightLead h (Φ k) J) (heightZero h (Φ k) J)) ∧
          heightMap (heightLead h (Φ k) J) (heightZero h (Φ k) J) (deriv (rectangleBandWeight h))
              (c₀, ξ) = 0 ∧
          Function.Bijective (fderiv ℝ (heightMap (hC := hC) (p := p) (heightLead h (Φ k) J)
            (heightZero h (Φ k) J) (deriv (rectangleBandWeight h))) (c₀, ξ)) := by
  obtain ⟨h, c₀, hq0, hh5, hc₀, hsm, hbij⟩ :=
    hreg.exists_bijective_fderiv_heightMap hp hp' hcoef hJ hμ hq
  have hh : 0 < h := by linarith
  have hu := hsm.2.1
  have hf := hsm.2.2
  rw [hq0] at hu hf
  have his : i ≠ bif k then j else o := by cases k <;> assumption
  obtain ⟨-, hgW, hgq, hghol⟩ := id hg
  obtain ⟨⟨hxT, -⟩, -, hvT⟩ := rectangle_vertices_mem hsm.1 hsm.2.1
  have hends : (bif k then w else v) ∈ torus (range ∘ D.curve i) ∩
        torus (range ∘ D.curve (bif k then j else o)) ∧
      (bif k then x else w) ∈ torus (range ∘ D.curve i) ∩
        torus (range ∘ D.curve (bif k then j else o)) := by
    cases k
    exacts [⟨hvT, hw⟩, ⟨hw, hxT⟩]
  obtain ⟨hgsm, hgends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath
    (Δ.pairData i (bif k then j else o) his) (hP (bif k then 0 else 3))
    (x := ⟨_, hends.1⟩) (y := ⟨_, hends.2⟩) hgW hghol
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨bx, bv, by', bz⟩ := Δ.rectangle_moved_bounds hij hjl hlo hio hJ (h := h + c₀)
    (hq0 ▸ hsm.1) hu hP hf (he i j hij).contMDiff
  obtain ⟨Φ, Ψ, V, W, ρ, R, H, ⟨ξ, hξ, hξle⟩, hnear⟩ :=
    Δ.exists_joinedRectangleVertex hij hjl hlo hio (hP 0) (he i j hij) hp' k hh5 hc₀ hu hf
      bx bv by' bz hgW hw hgsm hgends
  refine ⟨h, c₀, Φ, Ψ, V, W, ρ, R, hq0, hh5, hc₀, H, hnear, ?_⟩
  rintro _ _ rfl
  exact ⟨ξ, hξ, hξle, hbij _ _ _ _ _ _ H.rectangle _ _ rfl ξ hξ⟩

/-- **The pieces at an infinite end.**  In the chart families at an infinite end the rectangle and
a regular disc of index one are, for every weight in a window that does not vanish on the velocity
of the disc, the zeros of two nondegenerate pieces: that of the rectangle with the derivative in
the height as column, and that of the disc normalised by the weight.

Route: the band piece and the piece of a disc in a chart. -/
theorem exists_rectangleVertexPieces (hij : i ≠ j) (hio : i ≠ o)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {J : RectangleFields D.Surface D.d} {k : Bool}
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve (bif k then j else o))) (bif k then w else v) (bif k then x else w)}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve (bif k then j else o)) φ 1)
    (hv : (bif k then w else v) ∈
      torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve (bif k then j else o)))
    (hx : (bif k then x else w) ∈
      torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve (bif k then j else o)))
    {g U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hg : g ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jp
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve (bif k then j else o)))
      (bif k then w else v) (bif k then x else w) φ)
    (hgreg : TR.IsRegularDisc p Jp (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve (bif k then j else o))) (bif k then w else v)
      (bif k then x else w) g)
    {h c₀ : ℝ} (hc₀ : |c₀| < bandRadius h)
    {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (H : IsJoinedRectangleVertex k (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v w Φ Ψ V W ρ R)
    (hnear : ∀ a ∈ strip, (a, stripForm g a) ∈ W (!k) ∧ ‖Ψ (!k) (a, stripForm g a)‖ ≤ ρ / 4)
    {C : Bool → Finset ℝ} {hC : ∀ b, IsSpaced (C b)} (hC₀ : C (!k) = ∅)
    {ξ : PuncturedSections D.d (hC k) p} (hξ : IsBandSection h (Φ k) ρ c₀ (rep ξ) U)
    (hξle : ∀ a, ‖rep ξ a‖ ≤ ρ / 4) {R' : ℝ}
    (hab : IsPuncturedCoeff (C k) (Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (heightLead h (Φ k) J) (heightZero h (Φ k) J))
    (hzero : heightMap (heightLead h (Φ k) J) (heightZero h (Φ k) J) (deriv (rectangleBandWeight h))
      (c₀, ξ) = 0)
    (hbij : Function.Bijective (fderiv ℝ (heightMap (hC := hC k) (p := p) (heightLead h (Φ k) J)
      (heightZero h (Φ k) J) (deriv (rectangleBandWeight h))) (c₀, ξ)))
    {ψ : ℝ × ℝ → (Fin D.d → ℂ) →L[ℝ] ℝ} (hψ : Integrable ψ (volume.restrict strip)) {T : ℝ}
    (hψT : ∀ a ∉ Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T, ψ a = 0)
    (hne : ∫ a in strip, ψ a (GLUB.chartVelocity (Ψ !k) (stripForm g) a) ≠ 0) :
    ∃ (m : Bool → ℕ) (Q : ∀ b, PuncturedPiece (CR.realSubspace D.d) (hC b) p
        (Fin (m b) → ℝ)), m k = 0 ∧ (∀ b, (Q b).coeff.radius = ρ / 2) ∧
      (∀ a ∈ rectangleStrip h,
        stripForm U (bandPoint h c₀ a) = Φ k (a, rep (Q k).sol a)) ∧
      (∀ a ∈ strip, stripForm g a = Φ (!k) (a, rep (Q !k).sol a)) ∧
      (∀ a η, (Q k).coeff.a a η = (1 + c₀ * deriv (rectangleBandWeight h) a.2)⁻¹ •
        heightLead h (Φ k) J a (c₀, η)) ∧
      (∀ a η, (Q k).coeff.b a η = (1 + c₀ * deriv (rectangleBandWeight h) a.2)⁻¹ •
        scaledZero (C k) (heightZero h (Φ k) J) a (c₀, η)) ∧
      ((Q !k).IsNondegenerate ∧
        (∀ a η, (Q !k).coeff.a a η = TR.chartLead (Φ !k)
          (fun _ : EuclideanSpace ℝ (Fin 0) => Jp) a (0, η)) ∧
        (∀ a η, (Q !k).coeff.b a η = scaledZero (C !k) (TR.chartZero (Φ !k)
          fun _ : EuclideanSpace ℝ (Fin 0) => Jp) a (0, η)) ∧
        ∀ η, (Q !k).functional η = 0 ↔ ∫ a in strip, ψ a (rep η a) = 0) ∧
      ∃ col, (Q k).IsNondegenerateWith col ∧
        ∃ B ≥ (0 : ℝ), ∃ δ > 0, δ ≤ ρ / 2 / 2 ∧
          closedBall c₀ δ ⊆ Ioo (-bandRadius h) (bandRadius h) ∧
        ∃ F : PuncturedSections D.d (hC k) p × ℝ →
            Lp (Fin D.d → ℂ) p (puncturedMeasure (C k)),
          F 0 = 0 ∧
          HasStrictFDerivAt F ((ContinuousLinearMap.snd ℝ
            (PuncturedSections D.d (hC k) p) ℝ).smulRight col) 0 ∧
          ∀ ζ, |ζ.2| ≤ δ → (∀ a, ‖rep ζ.1 a‖ ≤ δ) →
            ‖F ζ‖ ≤ B * |ζ.2| * (1 + ‖ζ.1‖) ∧
            F ζ =ᵐ[puncturedMeasure (C k)] fun a =>
              (1 + c₀ * deriv (rectangleBandWeight h) a.2)⁻¹ • bandChange (C k) (heightLead h (Φ k) J)
                (heightZero h (Φ k) J) (deriv (rectangleBandWeight h)) c₀ ζ.2 a
                ((((Q k).sol + ζ.1 : PuncturedSections D.d (hC k) p) :
                  Lp (TR.Jet D.d) p (puncturedMeasure (C k))) a) := by
  have hh : 0 < h := H.rectangle.height_pos
  have hρ : 0 < ρ := H.rectangle.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  have his : i ≠ bif k then j else o := by cases k <;> assumption
  obtain ⟨Bw, -, hBw⟩ := exists_bound_deriv_bandWeight hh
  obtain ⟨Q₁, col, hQ₁, hQ₁sol, hQ₁r, hQ₁a, hQ₁b, hF⟩ := Punctured.exists_band_piece hp hp' hab
    (abs_lt.1 hc₀) (half_pos hρ) hr
    ((contDiff_bandWeight (h := h)).continuous_deriv (by simp)) hBw (half_le_bandSpeed hh hc₀)
    (fun a => by linarith [hξle a]) hzero hbij
  have hdisc : TR.IsDiscChart (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve (bif k then j else o))) (bif k then w else v)
      (bif k then x else w) (Φ !k) (Ψ !k) (V !k) (W !k) ρ R := by
    cases k <;> exact H.disc
  obtain ⟨n₂, Q₂, hQ₂, hQ₂r, hQ₂a, hQ₂b, hQ₂sol, hQ₂fun⟩ := Δ.exists_discPiece his hp hp' hJp
    hv hx hφ hg hgreg hdisc hnear hψ hψT hne (hC !k) hC₀
  -- both as one family
  subst hQ₁sol
  cases k
  · refine ⟨fun b => bif b then n₂ else 0, fun b => match b with
      | false => Q₁
      | true => Q₂, rfl, ?_, fun a ha => hξ.2 a ha, fun a ha => (hQ₂sol a ha).1,
      hQ₁a, hQ₁b, ⟨hQ₂, hQ₂a, hQ₂b, hQ₂fun⟩, col, hQ₁, hF⟩
    rintro (_ | _)
    exacts [hQ₁r, hQ₂r]
  · refine ⟨fun b => bif b then 0 else n₂, fun b => match b with
      | false => Q₂
      | true => Q₁, rfl, ?_, fun a ha => hξ.2 a ha, fun a ha => (hQ₂sol a ha).1,
      hQ₁a, hQ₁b, ⟨hQ₂, hQ₂a, hQ₂b, hQ₂fun⟩, col, hQ₁, hF⟩
    rintro (_ | _)
    exacts [hQ₂r, hQ₁r]

end MultiAnalyticData

end FloerAnalysis
