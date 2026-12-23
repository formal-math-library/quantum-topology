/-
The complexes of the flavours of a diagram with analytic data at a regular path.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# The complexes of the flavours of a diagram with analytic data

Generic paths of a diagram with analytic data are regular for all classes.  At such a path of an
admissible diagram the counts of discs are coefficients of finite numbers of discs whose
convolution with themselves vanishes, given vanishing degeneration parities, so the differential
of hat and `+` squares to zero (Ozsváth and Szabó, Theorem 4.1 and Lemma 4.13).

## Main definitions

* `FloerAnalysis.AnalyticBridge.IsRegular D hd J`: a regular path of the data.

## Main results

* `FloerAnalysis.AnalyticBridge.holdsForGenericPath_isRegular`: such paths are generic.
* `FloerAnalysis.AnalyticBridge.isAdmissible_pointed`: admissibility of the pointed diagram.
* `FloerAnalysis.AnalyticBridge.levelInputs`: the inputs of the flavours.
* `FloerAnalysis.AnalyticBridge.levelMap_sq_eq_zero`: the squares vanish.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis

namespace AnalyticData

/-- Paths regular for all classes are generic. -/
theorem holdsForGenericPath_isMinusRegular {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    A.HoldsForGenericPath fun J => A.IsPath J ∧ D.IsMinusRegular p J := by
  refine TR.holdsForGenericPath_regularDiscs A hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A))
    fun J hJ => ⟨J.2, fun x y φ u hu ⟨z, hz⟩ => ?_⟩
  obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
  exact hJ x y u hd ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩

end AnalyticData

namespace AnalyticBridge

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)

/-- The path is one of the data of the diagram and all its non-constant discs are regular. -/
def IsRegular (J : D.StructurePath) : Prop :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  (data D hd).IsPath J ∧ (pointed D hd).IsMinusRegular 3 J

/-- **Regular paths are generic.** -/
theorem holdsForGenericPath_isRegular : D.HoldsForGenericPath (IsRegular D hd) :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  holdsForGenericPath_of_data D hd
    ((data D hd).holdsForGenericPath_isMinusRegular (by norm_num) ENNReal.ofNat_ne_top)

/-- The pointed diagram of an admissible diagram with analytic data is admissible. -/
theorem isAdmissible_pointed (hadm : D.IsAdmissible) : (pointed D hd).IsAdmissible := by
  have hι := D.isDiagram.complexStructure
  refine Diag.isAdmissibleDiagram_of_image hι.isEmbedding ?_
  rw [image_univ, hι.range_eq, ← range_comp]
  rwa [show range (D.inclusion ∘ fun _ : Fin 1 => D.basepoint) = {D.inclusion D.basepoint} from
    range_const]

variable {D hd}

/-- **The inputs of the flavours** at a regular path of an admissible diagram with vanishing
parities. -/
theorem levelInputs {J : D.StructurePath} (hJ : IsRegular D hd J) (hadm : D.IsAdmissible)
    (hparity : ∀ x, parity D.lower D.upper J x = 0) :
    DiscLevels.Inputs D.lower D.upper D.basepoint J univ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  exact (data D hd).levelInputs_univ (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 rfl (0 : Fin 1)
    hw (isAdmissible_pointed D hd hadm) hparity

/-- The count of discs of a diagram at a drop of levels, on the generators in `G`. -/
abbrev count (D : AnalyticDiagram o) (J : D.StructurePath) (G : Set D.Generator) (x y : G)
    (n : ℤ) : ZMod 2 :=
  DiscLevels.count D.lower D.upper D.basepoint J x.1 y.1 n

/-- The differential of a flavour is the map given by the counts. -/
theorem levelDifferential_eq_levelMap {R G : Type*} [CommRing R] (c : G → G → ℤ → R)
    (L : Set ℤ) : levelDifferential c L = levelMap c L := rfl

/-- The homology of a diagram is that of the counts. -/
theorem homology_eq (J : D.StructurePath) (f : Flavour) (G : Set D.Generator) :
    D.homology J f G = levelHomology (count D J G) f.levels := rfl

/-- The circles of a diagram with analytic data are curve families that cross. -/
theorem isCurveFamily_and_crosses :
    CurveFamily.IsCurveFamily D.lower ∧ CurveFamily.IsCurveFamily D.upper ∧
      CurveFamily.Crosses D.lower D.upper :=
  DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
    fun _ _ => ⟨rfl, rfl⟩

/-- **The square vanishes in each flavour in which the sums are finite.** -/
theorem levelMap_sq_eq_zero {J : D.StructurePath} {G : Set D.Generator}
    (h : DiscLevels.Inputs D.lower D.upper D.basepoint J G) (f : Flavour)
    (hL : FlavourLevels.IsSummable (count D J G) f.levels) (v : G × f.levels →₀ ZMod 2) :
    levelMap (count D J G) f.levels (levelMap (count D J G) f.levels v) = 0 := by
  have : Finite D.Generator := finite_generator D
  obtain ⟨ha, hb, hab⟩ := isCurveFamily_and_crosses (D := D)
  have : f.levels.OrdConnected := FlavourLevels.ordConnected_levels f
  have hneg : ∀ x y n, n < 0 → count D J G x y n = 0 := fun x y _ hn =>
    DiscLevels.count_of_neg x.1 y.1 hn
  have hz : FlavourLevels.convolve (count D J G) (count D J G) = fun _ _ _ => 0 :=
    funext fun x => funext fun y => funext fun n => h.convolve_eq_zero ha hb hab x y n
  have := FlavourLevels.levelMap_comp hneg hneg hL hL
    (by rw [hz]; intro x y i _; simp)
  rw [hz] at this
  rw [← LinearMap.comp_apply, this]
  classical
  exact Finsupp.ext fun p => by
    rw [FlavourLevels.levelMap_apply (fun x y i _ => by simp)]
    simp

end AnalyticBridge

end FloerAnalysis
