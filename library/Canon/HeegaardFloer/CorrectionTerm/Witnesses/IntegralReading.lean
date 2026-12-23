/-
One diagram with one generator decides the correction term over the integers.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.EvenTower
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.Reading

/-!
# One generator decides over the integers

Let nothing be counted on a diagram with one generator in the structure.  An absolute grading makes
`HF⁺` modulo two of every other diagram the same even tower.  Where the signed counts give a complex
that reduces to the counts modulo two, the bottom over the integers is then the degree of the
generator.

## Main results

* `FloerAnalysis.CorrectionTermSanity.isCorrectionTerm_of_generator`.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis HeegaardFloer.PolynomialHomology
open FloerTheory.CorrectionTermTests FloerTheory

noncomputable section

namespace FloerAnalysis.CorrectionTermSanity

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **A diagram with one generator decides over the integers.** -/
theorem isCorrectionTerm_of_generator (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {D₀ : AnalyticDiagram o} (hD₀ : IsCorrectionTermDiagram D₀ t) (hc : CountsNothing D₀)
    {x₀ : D₀.Generator} (hx₀ : ∀ x, x ∈ D₀.spinGenerators t ↔ x = x₀) {q : ℚ}
    (hex : ∃ deg : DegreeFamily, IsAbsoluteGrading deg)
    (hq : ∀ deg : DegreeFamily, IsAbsoluteGrading deg → deg D₀ x₀ = q) :
    IsCorrectionTerm o t q := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  refine ⟨hY, hex, ⟨D₀, hD₀, hasSignedComplexes_of_countsNothing hc t⟩,
    fun deg D hdeg hD hs => ?_⟩
  obtain ⟨M₀, a₀, hl₀⟩ := hdeg.lifts D₀ t hD₀.1 htt
  have hleast : IsLeast (deg D₀ '' D₀.spinGenerators t) q :=
    ⟨⟨x₀, (hx₀ x₀).2 rfl, hq deg hdeg⟩, by
      rintro _ ⟨x, hx, rfl⟩
      rw [(hx₀ x).1 hx, hq deg hdeg]⟩
  have hread : ∀ J, ReadsModTwo deg D₀ t J q := fun J =>
    (readsModTwo_iff_of_countsNothing hc hl₀ J).2 hleast
  obtain ⟨h0, hmod⟩ := holdsForGenericPath_readsModTwo hdeg (Diffeomorph.refl (𝓡 3) Y ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (isCarriedBy_self t) htt htt hD₀ (hc.1 _)
    (AnalyticDiagramSanity.holdsForGenericPath_of_forall _ fun J _ => hread J) hD
  obtain ⟨J₀, hJ₀⟩ := FlavourLevels.exists_path D₀ (hdeg.invariant (Diffeomorph.refl (𝓡 3) Y ∞) t t
    D₀ D (Manifold.Orientation.preserves_diffeomorph_refl _) (isCarriedBy_self t) htt hD₀.1 hD.1
    (isAdmissibleFor_plus_of_infinity hD₀.2) (isAdmissibleFor_plus_of_infinity hD.2))
  obtain ⟨M, a, hl⟩ := hdeg.lifts D t hD.1 htt
  refine ⟨h0, fun or => holdsForGenericPath_mono (FlavourLevels.holdsForGenericPath_and D hmod
    (FlavourLevels.holdsForGenericPath_and D (hs or) hJ₀))
    fun J ⟨⟨M', a', hl', hb'⟩, ⟨hsq, hcast⟩, hiso⟩ => ⟨M, a, hl, ?_⟩⟩
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D₀.Generator := AnalyticBridge.finite_generator D₀
  obtain ⟨x⟩ := nonempty_of_levelTowerBottom hb'
  have : Nonempty (D.spinGenerators t) := ⟨x⟩
  replace hb' := (levelTowerBottom_iff_of_lifts (M := fun y : D.spinGenerators t => M y.1)
    (fun y : D.spinGenerators t => by rw [← hl.2 y y.2, ← hl'.2 y y.2]) q).2 hb'
  obtain ⟨φ, hφ⟩ := hiso
  have hc' : CorrectionTerm.castTwo (integralCoefficients or J (D.spinGenerators t)) =
      fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct) :=
    funext fun x => funext fun y => funext (hcast x y)
  refine EvenTower.isLevelTowerBottom_of_even
    (GradedTower.isGradedBy_integralCoefficients or J hl.1 h0) hsq (hc'.symm ▸ hb') ?_
  rw [hc']
  intro k g hg hne
  obtain ⟨g₀, rfl⟩ := φ.surjective g
  obtain ⟨k', hk', e⟩ := (hasPlusDegree_iff (hc.1 _) ((hx₀ x₀).2 rfl) hl₀ _ g₀).1
    ((hφ _ g₀).2 ((hasPlusDegree_iff h0 x.2 hl _ (φ g₀)).2 ⟨k, hg, rfl⟩))
  have H₀ := GradedTower.isGradedBy_levelCount J₀ hl₀.1 (hc.1 _)
  obtain ⟨⟨y, i, hi⟩, hy⟩ : ∃ b : D₀.spinGenerators t × Flavour.plus.levels,
      levelDegree (fun y : D₀.spinGenerators t => M₀ y.1) b = k' := by
    by_contra! hno
    exact hne ((congrArg φ (eq_zero_of_mem_piece (H₀.commute .plus) hno hk')).trans (map_zero φ))
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ i from hi)
  have hy0 : y.1 = x₀ := (hx₀ _).1 y.2
  have ha₀ := (hl₀.2 _ ((hx₀ x₀).2 rfl)).symm.trans (hq deg hdeg)
  simp only [levelDegree, hy0] at hy
  refine ⟨j, ?_⟩
  rw [e, ← hy]
  push_cast
  linarith

end FloerAnalysis.CorrectionTermSanity

end
