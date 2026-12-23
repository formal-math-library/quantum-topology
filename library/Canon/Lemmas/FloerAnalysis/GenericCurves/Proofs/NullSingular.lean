/-
Null sets of singular parameters for families of paths without cokernel.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular

/-!
# Null sets of singular parameters from the cokernel

If no functional kills the linearised equation of a disc and the derivatives of the equation in
the given directions of a smooth family of paths, then finitely many of these directions make the
singular parameters near the disc null.

## Main result

* `FloerAnalysis.GenericCurves.exists_finset_isNullSingularAt_of_cokernel`
-/

open FloerAnalysis.TR HeegaardFloer HeegaardFloer.PathCoefficients MeasureTheory Metric Set
open FarFloer
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

section Equation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) {P Q : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {ξ : StripSections d p}

/-- The equation of a family of paths whose parameters are linear in those of another. -/
theorem fderiv_stripMap_comp_linear {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {K : Q → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (S : Q →L[ℝ] P) (hS : ∀ a, K a = J (S a))
    (h : DifferentiableAt ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ)) :
    fderiv ℝ (stripMap (chartLead Φ K) (chartZero Φ K)) (0, ξ) =
      (fderiv ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ)).comp
        (S.prodMap (.id ℝ (StripSections d p))) := by
  obtain rfl : K = fun a => J (S a) := funext hS
  have h0 : S.prodMap (.id ℝ (StripSections d p)) (0, ξ) = (0, ξ) := by simp
  exact (HasFDerivAt.comp (g := stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ)
    (h0.symm ▸ h.hasFDerivAt) (S.prodMap (.id ℝ (StripSections d p))).hasFDerivAt).fderiv

/-- If it is onto for the second family, it is for the first. -/
theorem surjective_fderiv_stripMap_of_comp_linear {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {K : Q → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (S : Q →L[ℝ] P) (hS : ∀ a, K a = J (S a))
    (h : DifferentiableAt ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ))
    (hK : Function.Surjective (fderiv ℝ (stripMap (chartLead Φ K) (chartZero Φ K)) (0, ξ))) :
    Function.Surjective (fderiv ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ)) := by
  rw [fderiv_stripMap_comp_linear Φ S hS h] at hK
  exact fun y => (hK y).imp' _ fun _ h => h

end Equation

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {P ι : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {U : Set P} {G : P → A.PathsOf} {c : P}

/-- A smooth family of paths is smooth in finitely many directions. -/
theorem contDiffOn_directions
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (c : P) {m : ℕ} (e : Fin m → P) (x₀ : SymmetricProductSpace D.Surface D.d) :
    ContDiffOn ℝ ∞ (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (G (c + ∑ i, b.1 i • e i)).1 x₀ b.2)
      ({t | c + ∑ i, t i • e i ∈ U} ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
  have hL : ContDiff ℝ ∞ fun t : EuclideanSpace ℝ (Fin m) => c + ∑ i, t i • e i := by fun_prop
  have h := (hG x₀).comp
    (s := {t : EuclideanSpace ℝ (Fin m) | c + ∑ i, t i • e i ∈ U} ×ˢ
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))
    ((hL.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun b hb => ⟨hb.1, hb.2⟩
  exact h

/-- The same with a name for the family in these directions. -/
theorem exists_contDiffOn_directions (hU : IsOpen U)
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (hc : c ∈ U) {m : ℕ} (e : Fin m → P) :
    ∃ (U' : Set (EuclideanSpace ℝ (Fin m))) (F : EuclideanSpace ℝ (Fin m) → A.PathsOf),
      IsOpen U' ∧ 0 ∈ U' ∧ (∀ t, F t = G (c + ∑ i, t i • e i)) ∧
      ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
        (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) => coefficients (F b.1).1 x₀ b.2)
        (U' ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) :=
  ⟨_, _, hU.preimage (f := fun t : EuclideanSpace ℝ (Fin m) => c + ∑ i, t i • e i) (by fun_prop),
    by simpa using hc, fun _ => rfl, contDiffOn_directions hG c e⟩

/-- Finitely many directions of a smooth family of paths give coefficients of the strip equation. -/
theorem isStripCoeff_lineFamily {x y : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    {ρ R : ℝ} (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R)
    (hU : IsOpen U)
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (c : P) {m : ℕ} (b : Fin m → P) :
    IsStripCoeff {t : EuclideanSpace ℝ (Fin m) | c + ∑ i, t i • b i ∈ U} ρ (R + 1)
      (chartLead Φ fun t : EuclideanSpace ℝ (Fin m) => (G (c + ∑ i, t i • b i)).1)
      (chartZero Φ fun t : EuclideanSpace ℝ (Fin m) => (G (c + ∑ i, t i • b i)).1) :=
  Based.TR.isStripCoeff_of_paths h
    (hU.preimage (f := fun t : EuclideanSpace ℝ (Fin m) => c + ∑ i, t i • b i) (by fun_prop))
    (fun t => G (c + ∑ i, t i • b i)) (contDiffOn_directions hG c b)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Where the linearisation and the derivatives in some directions span, the equation in these
directions is onto. -/
theorem surjective_fderiv_directions (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    {ρ R : ℝ} (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {m : ℕ} {e : Fin m → P} {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (h0 : 0 ∈ U)
    {F : EuclideanSpace ℝ (Fin m) → A.PathsOf}
    (hF : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) => coefficients (F b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (hFG : ∀ t, F t = G (c + ∑ i, t i • e i)) {ξ : StripSections D.d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hspan : ∀ η, ∃ ξ' ∈ (linearisation Φ (G c).1 ξ : StripSections D.d p →ₗ[ℝ]
      Lp (Fin D.d → ℂ) p (volume.restrict strip)).range, ∃ a : Fin m → ℝ,
        ξ' + ∑ i, a i • fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e i)).1)
          (chartZero Φ fun s : ℝ => (G (c + s • e i)).1)) (0, ξ) (1, 0) = η) :
    Function.Surjective (fderiv ℝ
      (stripMap (chartLead Φ fun t => (F t).1) (chartZero Φ fun t => (F t).1)) (0, ξ)) := by
  have hsc := Based.TR.isStripCoeff_of_paths h hU F hF
  have hd := ((contDiffOn_stripMap (p := p) hp hp' hsc).contDiffAt
    ((isOpen_stripDomain hp hp' hU ρ).mem_nhds (x := (0, ξ)) ⟨h0, hξ⟩)).differentiableAt (by simp)
  have hslice := Based.TR.fderiv_stripMap_comp_inr hp hp' h hsc h0 hξ
  rw [show F 0 = G c by simp [hFG]] at hslice
  intro η
  obtain ⟨_, ⟨ξ', rfl⟩, a, rfl⟩ := hspan η
  refine ⟨(0, ξ') + ∑ i, a i • (EuclideanSpace.single i 1, 0), ?_⟩
  rw [map_add, map_sum]
  refine congrArg₂ (· + ·) (DFunLike.congr_fun hslice ξ') (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, fderiv_stripMap_comp_linear Φ (K := fun s : ℝ => (G (c + s • e i)).1)
    (.toSpanSingleton ℝ (EuclideanSpace.single i 1)) (fun s => by simp [hFG]) hd]
  simp

/-- If the equation is onto in some directions, it is onto in all finite families with these. -/
theorem surjective_fderiv_directions_mono (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    {ρ R : ℝ} (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R)
    (hU : IsOpen U)
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (hc : c ∈ U) (e : ι → P) {ξ : StripSections D.d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    {m n : ℕ} {a : Fin m → ι} {b : Fin n → ι} (hab : range a ⊆ range b)
    (ha : Function.Surjective (fderiv ℝ (stripMap
      (chartLead Φ fun t : EuclideanSpace ℝ (Fin m) => (G (c + ∑ i, t i • e (a i))).1)
      (chartZero Φ fun t : EuclideanSpace ℝ (Fin m) => (G (c + ∑ i, t i • e (a i))).1)) (0, ξ))) :
    Function.Surjective (fderiv ℝ (stripMap
      (chartLead Φ fun t : EuclideanSpace ℝ (Fin n) => (G (c + ∑ i, t i • e (b i))).1)
      (chartZero Φ fun t : EuclideanSpace ℝ (Fin n) => (G (c + ∑ i, t i • e (b i))).1))
      (0, ξ)) := by
  classical
  have hsc := isStripCoeff_lineFamily h hU hG c fun i => e (b i)
  have hd := ((contDiffOn_stripMap (p := p) hp hp' hsc).contDiffAt ((isOpen_stripDomain hp hp'
    (hU.preimage (f := fun t : EuclideanSpace ℝ (Fin n) => c + ∑ i, t i • e (b i)) (by fun_prop))
    ρ).mem_nhds (x := (0, ξ)) ⟨by simpa using hc, hξ⟩)).differentiableAt (by simp)
  choose σ hσ using fun i => hab (mem_range_self i)
  refine surjective_fderiv_stripMap_of_comp_linear Φ
    (∑ i, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single (σ i) (1 : ℝ)))
    (fun t => ?_) hd ha
  have h1 : ∑ i, (∑ k, t k * Pi.single (M := fun _ => ℝ) (σ k) 1 i) • e (b i) =
      ∑ k, t k • e (a k) := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [Pi.single_apply, hσ]
  simp [h1]

/-- If the linearisation at a section is Fredholm and no functional kills it together with the
derivatives of the equation in the directions `e i`, then the equation is onto in finitely many of
these directions. -/
theorem exists_finset_surjective_of_cokernel (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    {ρ R : ℝ} (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hU : IsOpen U)
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (hc : c ∈ U) (e : ι → P) {ξ : StripSections D.d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hfred : (linearisation Φ (G c).1 ξ).IsFredholm)
    (hcok : ∀ l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ,
      (∀ η, l (linearisation Φ (G c).1 ξ η) = 0) →
      (∀ i, l (fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e i)).1)
        (chartZero Φ fun s : ℝ => (G (c + s • e i)).1)) (0, ξ) (1, 0)) = 0) → l = 0) :
    ∃ Ys : Finset ι, ∀ {m : ℕ} (b : Fin m → ι), ↑Ys ⊆ range b →
      Function.Surjective (fderiv ℝ (stripMap
        (chartLead Φ fun t : EuclideanSpace ℝ (Fin m) => (G (c + ∑ i, t i • e (b i))).1)
        (chartZero Φ fun t : EuclideanSpace ℝ (Fin m) => (G (c + ∑ i, t i • e (b i))).1))
        (0, ξ)) := by
  classical
  obtain ⟨m₀, y₀, hspan⟩ := exists_finite_augmentation hfred.isClosed_range hfred.finite_coker _
    fun l h1 h2 => hcok l (fun η => h1 _ ⟨η, rfl⟩) h2
  obtain ⟨U₀, F₀, hU₀, h0, hFG₀, hF₀⟩ := exists_contDiffOn_directions hU hG hc fun i => e (y₀ i)
  refine ⟨Finset.univ.image y₀, fun {m} b hb => surjective_fderiv_directions_mono hp hp' h hU hG hc
    e hξ (by simpa using hb) ?_⟩
  simp only [← hFG₀]
  exact surjective_fderiv_directions hp hp' h hU₀ h0 hF₀ hFG₀ hξ hspan

/-- **Null sets from the cokernel.**  If no functional kills the linearisation at a disc and all
derivatives of the equation in the directions `e i`, then finitely many of these directions make
the singular parameters null near the disc. -/
theorem exists_finset_isNullSingularAt_of_cokernel (hp : 2 < p) (hp' : p ≠ ⊤) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {emb : SymmetricProductSpace D.Surface D.d → E}
    (hU : IsOpen U)
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (e : ι → P) (hc : c ∈ U) (k : ℕ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ Based.TR.diagramPiece A emb k (G c))
    (hcok : ∀ x y : D.Generator, Based.TR.IsDisc A (G c) x y u → ∀ Φ Ψ V W ρ R,
      IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R →
      ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u →
      ∀ l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ,
        (∀ η, l (linearisation Φ (G c).1 ξ η) = 0) →
        (∀ i, l (fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e i)).1)
          (chartZero Φ fun s : ℝ => (G (c + s • e i)).1)) (0, ξ) (1, 0)) = 0) → l = 0) :
    ∃ Ys : Finset ι, ∃ N ∈ 𝓝 u, ∀ {m : ℕ} (y : Fin m → ι), ↑Ys ⊆ range y →
      ∀ v ∈ Based.TR.diagramPiece A emb k (G c) ∩ N,
        IsNullSingularAt (Based.TR.diagramPiece A emb k) (Based.TR.IsRegularPieceDisc A p)
          (fun t : EuclideanSpace ℝ (Fin m) => G (c + ∑ i, t i • e (y i))) v := by
  classical
  have hindex := A.hasDiscIndex hp hp'
  have hreg := Based.TR.hasSmoothDiscs A
  obtain ⟨x, y, hd⟩ := Based.TR.exists_isDisc_of_mem_diagramPiece hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ₀, hξ₀⟩ := Based.GLUA.hasDiscCharts A p (G c) x y u hd
  obtain ⟨Ys, hYs⟩ := exists_finset_surjective_of_cokernel hp hp' h hU hG hc e hξ₀.1
    (hindex _ x y u hd Φ Ψ V W ρ R h ξ₀ hξ₀).1 (hcok x y hd Φ Ψ V W ρ R h ξ₀ hξ₀)
  have hr : range (fun i => (Ys.equivFin.symm i : ι)) = Ys := by
    rw [range_comp' Subtype.val, Ys.equivFin.symm.range_eq_univ]
    simp
  obtain ⟨U₀, F₀, hU₀, h0, hFG₀, hF₀⟩ :=
    exists_contDiffOn_directions hU hG hc fun i => e (Ys.equivFin.symm i)
  have hF0 : F₀ 0 = G c := by simp [hFG₀]
  refine ⟨Ys, _, (Based.TR.eventually_exists_surjective hp hp' hindex
    (fun J v => hreg x y J v) h hU₀ h0 hF₀ (hF0 ▸ hd) hξ₀ (funext hFG₀ ▸ hYs _ hr.ge)).and
      (Based.TR.eventually_ends_eq hd.1), fun {m} b hb v ⟨hvp, hv, hends⟩ => ?_⟩
  obtain ⟨x', y', hdv⟩ := Based.TR.exists_isDisc_of_mem_diagramPiece hvp
  obtain ⟨rfl, rfl⟩ := hends x' y' hdv.1
  obtain ⟨ξ, hξ, hs⟩ := hv (hF0 ▸ hdv)
  rw [funext hFG₀] at hs
  have hs' := surjective_fderiv_directions_mono hp hp' h hU hG hc e hξ.1 (hr.trans_subset hb) hs
  obtain ⟨U', F, hU', h0', hFG, hF⟩ := exists_contDiffOn_directions hU hG hc fun i => e (b i)
  simp only [← hFG] at hs' ⊢
  exact Based.TR.isNullSingularAt_of_surjective hp hp' hindex (fun J v => hreg x' y' J v) h hU' h0'
    hF (by simpa [hFG] using hdv) hξ hs' k

end FloerAnalysis.GenericCurves
