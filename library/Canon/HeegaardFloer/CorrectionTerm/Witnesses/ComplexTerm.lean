/-
The correction term of a structure whose complex is given.
-/
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Choice
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.TowerRelabel

/-!
# The correction term of a structure whose complex is given

When the generators of a structure on a diagram, their degrees and the counts between them are
known, the correction term is the bottom of the tower of that complex.

## Main definitions

* `FloerAnalysis.CorrectionTermSanity.HasComplex`: the complex of a structure on a diagram.
* `FloerAnalysis.CorrectionTermSanity.IsTermOfComplexModTwo`,
  `FloerAnalysis.CorrectionTermSanity.IsTermOfComplex`: the correction term of a complex.

## Main results

* `FloerAnalysis.CorrectionTermSanity.isTermOfComplexModTwo_iff`,
  `FloerAnalysis.CorrectionTermSanity.isTermOfComplex_iff`: it is the bottom of the tower.
-/

noncomputable section

namespace FloerAnalysis.CorrectionTermSanity

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open FloerTheory.CorrectionTermTests GradedTower
open scoped Manifold ContDiff Polynomial

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The counts modulo two between the generators of a structure on a diagram. -/
abbrev countsModTwo (D : AnalyticDiagram o) (J : D.StructurePath)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.spinGenerators t → D.spinGenerators t → ℤ → ZMod 2 :=
  fun x y => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
    D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)

/-- On `D`, a diagram to read its correction term from, the structure `t` has the complex with the
counts `c` and the degrees `M + a`: its generators have these degrees in every absolute grading, and
at generic paths the counts `C` are `c`. -/
def HasComplex (D : AnalyticDiagram o) (t : Manifold.VectorFieldClass (𝓡 3) Y) {R G : Type}
    (C : D.StructurePath → D.spinGenerators t → D.spinGenerators t → ℤ → R) (c : G → G → ℤ → R)
    (M : G → ℤ) (a : ℚ) : Prop :=
  IsCorrectionTermDiagram D t ∧ ∃ e : D.spinGenerators t ≃ G,
    (∀ deg : DegreeFamily, IsAbsoluteGrading deg → ∀ x, deg D x.1 = M (e x) + a) ∧
      D.HoldsForGenericPath fun J => ∀ x y, C J x y = c (e x) (e y)

end Diagram

/-- The number `d` is the bottom of the tower of the complex, and the correction term modulo two of
every structure that has this complex. -/
def IsTermOfComplexModTwo {G : Type} (c : G → G → ℤ → ZMod 2) (M : G → ℤ) (a d : ℚ) : Prop :=
  IsTowerBottomModTwo c M a d ∧
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y) (D : AnalyticDiagram o)
      (t : Manifold.VectorFieldClass (𝓡 3) Y) (d' : ℚ),
      HasComplex D t (fun J => countsModTwo D J t) c M a → IsCorrectionTermModTwo o t d' → d' = d

/-- The same over the integers, for some system of orientations, where the signed counts give
complexes. -/
def IsTermOfComplex {G : Type} (c : G → G → ℤ → ℤ) (M : G → ℤ) (a d : ℚ) : Prop :=
  IsTowerBottomIntegral c M a d ∧
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y) (D : AnalyticDiagram o) (or : D.Orientations)
      (t : Manifold.VectorFieldClass (𝓡 3) Y) (d' : ℚ),
      HasComplex D t (fun J => integralCoefficients or J (D.spinGenerators t)) c M a →
        HasSignedComplexes D t → IsCorrectionTerm o t d' → d' = d

/-- Relabelled generators and another lift of the degrees give the same bottom. -/
theorem isLevelTowerBottom_of_equiv {R S G : Type*} [CommRing R] [Nontrivial R] [Finite S]
    (e : S ≃ G) {C : S → S → ℤ → R} {c : G → G → ℤ → R} (hC : ∀ x y, C x y = c (e x) (e y))
    {M' : S → ℤ} {M : G → ℤ} {a' a d : ℚ} (hM : ∀ x, (M' x : ℚ) + a' = M (e x) + a)
    (H : IsGradedBy C M') (h : IsLevelTowerBottom C M' a' d) : IsLevelTowerBottom c M a d := by
  have : Finite G := Finite.of_equiv S e
  have := nonempty_of_levelTowerBottom h
  have hsub : ∀ x y, M' x - M' y = M (e x) - M (e y) := fun x y => by
    have : ((M' x - M' y : ℤ) : ℚ) = (M (e x) - M (e y) : ℤ) := by
      have h₁ := hM x
      have h₂ := hM y
      push_cast
      linarith
    exact_mod_cast this
  have hc : ∀ x y n, c (e x) (e y) n = C x y n := fun x y n => by rw [hC]
  have H' : IsGradedBy C fun x => M (e x) :=
    ⟨H.eq_zero_of_neg, fun x y n hn => by rw [← hsub]; exact H.degree_eq x y n hn⟩
  refine (isLevelTowerBottom_equiv_iff e hc (fun _ => rfl) H' ⟨fun x y n hn => ?_,
    fun x y n hn => ?_⟩ a d).2 ((levelTowerBottom_iff_of_lifts hM d).1 h) <;>
    obtain ⟨x, rfl⟩ := e.surjective x <;> obtain ⟨y, rfl⟩ := e.surjective y
  · rw [hc, H.eq_zero_of_neg x y n hn]
  · exact H'.degree_eq x y n (hc x y n ▸ hn)

variable {G : Type} {M : G → ℤ} {a d : ℚ}

/-- **The correction term modulo two of a complex is the bottom of its tower.** -/
theorem isTermOfComplexModTwo_iff {c : G → G → ℤ → ZMod 2} :
    IsTermOfComplexModTwo c M a d ↔ IsTowerBottomModTwo c M a d := by
  refine ⟨And.left, fun hd => ⟨hd, fun Y _ _ _ _ _ o D t d' ⟨hD, e, hM, hC⟩ h => ?_⟩⟩
  obtain ⟨deg, hdeg⟩ := h.2.1
  obtain ⟨h0, hr⟩ := (h.2.2 deg hdeg).2 D hD
  obtain ⟨J, ⟨M', a', hl, hb⟩, hJ⟩ := FlavourLevels.exists_path_and D hr hC
  have := AnalyticBridge.finite_generator D
  exact (isLevelTowerBottom_of_equiv e hJ (fun x => (hl.2 x.1 x.2).symm.trans (hM deg hdeg x))
    (isGradedBy_levelCount J hl.1 h0) hb).unique hd

/-- **The correction term of a complex is the bottom of its tower.** -/
theorem isTermOfComplex_iff {c : G → G → ℤ → ℤ} :
    IsTermOfComplex c M a d ↔ IsTowerBottomIntegral c M a d := by
  refine ⟨And.left, fun hd => ⟨hd, fun Y _ _ _ _ _ o D or t d' ⟨hD, e, hM, hC⟩ hs h => ?_⟩⟩
  obtain ⟨deg, hdeg⟩ := h.2.1
  obtain ⟨h0, hr⟩ := h.2.2.2 deg D hdeg hD hs
  obtain ⟨J, ⟨M', a', hl, hb⟩, hJ⟩ := FlavourLevels.exists_path_and D (hr or) hC
  have := AnalyticBridge.finite_generator D
  exact (isLevelTowerBottom_of_equiv e hJ (fun x => (hl.2 x.1 x.2).symm.trans (hM deg hdeg x))
    (isGradedBy_integralCoefficients or J hl.1 h0) hb).unique hd

end FloerAnalysis.CorrectionTermSanity

end
