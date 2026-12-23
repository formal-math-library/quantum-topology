/-
Regularity of rectangles persists in pieces.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCompactChange
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAugmentation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClassNear

/-!
# Regularity of rectangles is open

Along converging families whose coefficients in a chart family agree outside a compact part of
the strip and converge on it with the first derivatives in the translation and the value, the
derivatives of the equation of rectangles converge in operator norm.  So near a regular rectangle
of a piece the nearby rectangles of the piece of nearby families are sections at which the
derivative with the height free is onto and that in the section is Fredholm of the same index,
and the class does not change: they are regular.

## Main definitions

* `FloerAnalysis.HasConvergingRectangleCoefficients`: converging families give converging
  coefficients.

## Main results

* `FloerAnalysis.isRegularityOpen_rectangle`: regularity persists in a piece.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.CloseMaps

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff core)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b c e : Fin d → Circle → S) {𝒥 : Type*} [TopologicalSpace 𝒥]

/-- In every chart family converging members of a space of families give coefficients of the
equation that agree outside a compact part of the strip and converge on it, with the first
derivatives in the translation and the value, near every translation. -/
def HasConvergingRectangleCoefficients (fam : 𝒥 → RectangleFields S d) : Prop :=
  ∀ (x y z v : SymmetricProductSpace S d) (h : ℝ), 1 / 5 ≤ h →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R →
      ∀ (J : ℕ → 𝒥) (J₀ : 𝒥), Tendsto J atTop (𝓝 J₀) → ∃ R',
        (∀ n, ∀ q ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ),
          q ∉ core ({0, h} : Finset ℝ) R' →
          ∀ w ∈ ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ
              Ioo (-bandRadius h) (bandRadius h)) ×ˢ ball (0 : Fin d → ℂ) ρ,
            rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam (J n)) q w =
                rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam J₀) q w ∧
              rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam (J n)) q w =
                rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam J₀) q w) ∧
        ∀ δ₀, |δ₀| < bandRadius h → ∀ r < ρ, ∀ ε > 0,
          ∀ᶠ w : ℕ × (EuclideanSpace ℝ (Fin 0) × ℝ) in atTop ×ˢ 𝓝 (0, δ₀),
          ∀ q ∈ core ({0, h} : Finset ℝ) R' ∩ openStrip, ∀ η ∈ closedBall (0 : Fin d → ℂ) r,
            ‖rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam (J w.1)) q (w.2, η) -
                rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam J₀) q (w.2, η)‖ ≤ ε ∧
            ‖fderiv ℝ (rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam (J w.1)) q)
                  (w.2, η) -
                fderiv ℝ (rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam J₀) q)
                  (w.2, η)‖ ≤ ε ∧
            ‖fderiv ℝ (rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam (J w.1)) q)
                  (w.2, η) -
                fderiv ℝ (rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam J₀) q)
                  (w.2, η)‖ ≤ ε

variable {a b c e} {p : ℝ≥0∞} [Fact (1 ≤ p)] {h ρ : ℝ} {hC : IsSpaced ({0, h} : Finset ℝ)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}

/-- The derivative of the equation is that of the equation of the punctured strip and one that
does not see the family. -/
theorem fderiv_rectangleEquation_eq_add {J : EuclideanSpace ℝ (Fin 0) → RectangleFields S d}
    {z : (EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p}
    (hd : DifferentiableAt ℝ (puncturedMap (hC := hC) (p := p) (rectangleLead h Φ J)
      (rectangleZero h Φ J)) z) :
    fderiv ℝ (rectangleEquation h Φ J) z =
      fderiv ℝ (puncturedMap (rectangleLead h Φ J) (rectangleZero h Φ J)) z +
        fderiv ℝ (fun w : (EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p =>
          w.1.2 • bandTerm (d := d) (deriv (rectangleBandWeight h)) w.2) z := by
  have hB : DifferentiableAt ℝ (fun w : (EuclideanSpace ℝ (Fin 0) × ℝ) ×
      PuncturedSections d hC p => w.1.2 • bandTerm (d := d) (deriv (rectangleBandWeight h)) w.2) z :=
    ((contDiff_snd.comp contDiff_fst).smul
      ((bandTerm (d := d) (hC := hC) (p := p) (deriv (rectangleBandWeight h))).contDiff.comp
        (contDiff_snd (n := ∞)))).contDiffAt.differentiableAt (by simp)
  exact fderiv_fun_add hd hB

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ}
  {fam : 𝒥 → RectangleFields S d} [T2Space (SymmetricProductSpace S d)]

omit [T2Space (SymmetricProductSpace S d)] in
/-- Along converging members the derivatives of the equation converge in operator norm, jointly
with the point. -/
theorem tendsto_fderiv_rectangleEquation (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfam : ∀ J, IsMovedRectangleFamily V g P σ (fam J))
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hconv : HasConvergingRectangleCoefficients a b c e fam) (hh : 1 / 5 ≤ h)
    {x y z v : SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {R : ℝ}
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    {J : ℕ → 𝒥} {J₀ : 𝒥} (hJ : Tendsto J atTop (𝓝 J₀)) {δ₀ : ℝ} (hδ₀ : |δ₀| < bandRadius h)
    {ξ₀ : PuncturedSections d hC p} (hξ₀ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r) :
    Tendsto (fun q : ℕ × ((EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p) =>
        fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam (J q.1)) q.2)
      (atTop ×ˢ 𝓝 ((0, δ₀), ξ₀))
      (𝓝 (fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam J₀)
        ((0, δ₀), ξ₀))) := by
  have hco : ∀ K : 𝒥, ∃ R', IsPuncturedCoeff ({0, h} : Finset ℝ)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam K)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam K) := fun K =>
    hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc univ _ isOpen_univ
      ((hfam K).isSmoothRectangleFamilies 0)
  obtain ⟨R₀, hab⟩ := hco J₀
  obtain ⟨R', hagree, hclose⟩ := hconv x y z v h hh Φ Ψ V₀ W₀ ρ R hc J J₀ hJ
  have hz₀ : (((0 : EuclideanSpace ℝ (Fin 0)), δ₀), ξ₀) ∈ puncturedDomain (p := p)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨⟨mem_univ _, abs_lt.1 hδ₀⟩, hξ₀⟩
  have hopen := Punctured.isOpen_puncturedDomain (d := d) (hC := hC) hp hp' hab.isOpen ρ
  set B := fun w : (EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p =>
    w.1.2 • bandTerm (d := d) (deriv (rectangleBandWeight h)) w.2
  have hB : Continuous (fderiv ℝ B) :=
    (((contDiff_snd.comp contDiff_fst).smul
      ((bandTerm (d := d) (hC := hC) (p := p) (deriv (rectangleBandWeight h))).contDiff.comp
        (contDiff_snd (n := ∞))))).continuous_fderiv (by simp)
  have ht := (Punctured.tendsto_fderiv_puncturedMap_of_agree (hC := hC) (p := p) (l := atTop)
    (an := fun n => rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam (J n))
    (bn := fun n => rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam (J n))
    hp hp' hab (fun n => hco (J n)) (Punctured.isCompact_core _ R').measurableSet
    (Punctured.measure_core_lt_top _ R').ne hagree hz₀
    (fun r hr ε hε => hclose δ₀ hδ₀ r hr ε hε)).add (((hB.tendsto _).comp tendsto_snd))
  rw [fderiv_rectangleEquation_eq_add ((((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
    (hopen.mem_nhds hz₀)).differentiableAt (by simp)))]
  refine ht.congr' ?_
  filter_upwards [tendsto_snd.eventually (hopen.eventually_mem hz₀)] with q hq
  obtain ⟨Rn, hn⟩ := hco (J q.1)
  exact (fderiv_rectangleEquation_eq_add (((Punctured.contDiffOn_puncturedMap hp hp' hn).contDiffAt
    (hopen.mem_nhds hq)).differentiableAt (by simp))).symm

/-- **Regularity is open in a piece.** -/
theorem isRegularityOpen_rectangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : ((torus fun k => range (a k)) ∩ torus fun k => range (b k)).Finite)
    (hfbc : ((torus fun k => range (b k)) ∩ torus fun k => range (c k)).Finite)
    (hfcd : ((torus fun k => range (c k)) ∩ torus fun k => range (e k)).Finite)
    (hfad : ((torus fun k => range (a k)) ∩ torus fun k => range (e k)).Finite)
    {N : Set (SymmetricProductSpace S d × SymmetricProductSpace S d)}
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hfam : ∀ J, IsMovedRectangleFamily V g P σ (fam J))
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hconv : HasConvergingRectangleCoefficients a b c e fam)
    {piece : 𝒥 → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    (hmem : ∀ K, ∀ w ∈ piece K, ∃ x y z v, IsSmoothRectangle (torus fun k => range (a k))
      (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
      (fam K) x y z v w.1 w.2)
    (hsec : HasNearbyRectangleSections a b c e p fam piece) :
    TR.IsRegularityOpen piece fun K => IsRegularRectangle a b c e p (fam K) := by
  rintro J J₀ hJ q ⟨h₁, u⟩ hq hq₀ hlim
    ⟨x, y, z, v, h, δ₀, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ₀, hs, hc, he, hh, hδ₀, hξ₀, hzero, hsurj, hF,
      hμ⟩
  obtain rfl : h₁ = h + δ₀ := he
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  set f₀ := rectangleEquation (hC := hC) (p := p) h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam J₀
  set sl : ((EuclideanSpace ℝ (Fin 0) × ℝ) × PuncturedSections d hC p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0, h} : Finset ℝ))) →
      PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure ({0, h} : Finset ℝ)) :=
    fun L => L.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
      (PuncturedSections d hC p))
  have : FiniteDimensional ℝ (sl (fderiv ℝ f₀ ((0, δ₀), ξ₀))).ker := hF.finite_ker
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f₀ ((0, δ₀), ξ₀))
  have ht := tendsto_fderiv_rectangleEquation hp hp' hfam hcoef hconv hh hc hJ hδ₀
    hξ₀.exists_norm_le
  have hgood := (ht.eventually (eventually_surjective_of_closedComplemented hsurj
    (Submodule.ClosedComplemented.of_finiteDimensional _))).and
      (((continuous_id.clm_comp continuous_const :
        Continuous sl).tendsto _ |>.comp ht).eventually (eventually_isFredholm_index_eq hF))
  obtain ⟨A, hA, O, hO, hAO⟩ := mem_prod_iff.1 hgood
  have hι : Continuous fun w : ℝ × PuncturedSections d hC p =>
      (((0 : EuclideanSpace ℝ (Fin 0)), w.1), w.2) := by fun_prop
  have hO' : {w : ℝ × PuncturedSections d hC p |
      (((0 : EuclideanSpace ℝ (Fin 0)), w.1), w.2) ∈ O ∧ |w.1| < bandRadius h} ∈ 𝓝 (δ₀, ξ₀) :=
    Filter.inter_mem ((hι.continuousAt (x := (δ₀, ξ₀))).preimage_mem_nhds hO)
      ((continuous_fst.abs.continuousAt (x := (δ₀, ξ₀))).eventually (Iio_mem_nhds hδ₀))
  filter_upwards [(hJ.prodMk_nhds hlim).eventually
      (hsec J₀ x y z v h δ₀ hC u hq₀ hh hδ₀ hs Φ Ψ V₀ W₀ ρ R hc ξ₀ hξ₀ hF _ hO'),
    hlim.eventually (eventually_rectangle_vertices_eq hfab hfbc hfcd hfad hs.2.1),
    hlim.eventually (eventually_rectangleClassAt_near hN hopen hdiag hs.1 hs.2.1), hA]
    with n hn hv hcl hnA
  obtain ⟨x', y', z', v', hw⟩ := hmem (J n) (q n) (hq n)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hv x' y' z' v' hw.1 hw.2.1
  obtain ⟨ξ, ⟨hξO, hδ⟩, hξ, hz⟩ := hn (hq n) hw
  obtain ⟨hns, hnF, hni⟩ := hAO (mk_mem_prod hnA hξO)
  exact ⟨x', y', z', v', h, (q n).1 - h, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hw, hc, by ring, hh, hδ, hξ,
    hz, hns, hnF, fun hh' hu' μ hμ' => hni.trans (hμ hs.1 hs.2.1 μ (hcl hh' hu' ▸ hμ'))⟩

end FloerAnalysis
