/-
The number read from one diagram is read from every other one.
-/
import Canon.HeegaardFloer.InfinityImage.Sanity
import Canon.HeegaardFloer.IntegralHomology.Sanity
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Transfer
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.FurtherNotions.GenericPaths.Membership

/-!
# One diagram decides modulo two

An absolute grading is a grading of `HF⁺`.  So where the relative grading of one diagram is by the
integers, that of every other one is, and every other one reads the same number modulo two.  Where
nothing is counted the number read is the least degree of a generator, over any domain.

## Main results

* `FloerAnalysis.CorrectionTermSanity.holdsForGenericPath_readsModTwo`: every other diagram reads
  the same number, across diffeomorphisms too.
* `FloerAnalysis.CorrectionTermSanity.isLevelTowerBottom_zero_iff`: the bottom where nothing is
  counted.
-/

noncomputable section

namespace FloerAnalysis

namespace CorrectionTermSanity

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology FlavourLevels
open FloerTheory.CorrectionTermTests InfinityImageSanity
open scoped Manifold ContDiff Polynomial

section Transfer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}

/-- An isomorphism of `HF⁺` that keeps the degrees keeps their being integers up to a constant: a
non-zero class has one degree on the first diagram, so it has one on the second. -/
theorem gradingIndeterminacy_eq_zero_of_degreeEquiv {deg deg' : DegreeFamily}
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} {J : D.StructurePath}
    {J' : D'.StructurePath} {d : ℚ} (hiso : HasDegreeEquiv deg D t J deg' D' t' J')
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) (hd : ReadsModTwo deg D t J d) :
    D'.gradingIndeterminacy (D'.spinGenerators t') = 0 := by
  obtain ⟨φ, hφ⟩ := hiso
  obtain ⟨M, a, hM, hb⟩ := hd
  obtain ⟨x₀, hx₀⟩ := (nonempty_of_levelTowerBottom hb).some
  obtain ⟨⟨k, g, hg, -, hne, -⟩, -⟩ := id hb
  have hg0 : g ≠ 0 := fun h => hne 1 one_ne_zero (by rw [h, smul_zero])
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have H := GradedTower.isGradedBy_levelCount J hM.1 h0
  obtain ⟨M', a', k', hM', hk', e⟩ :=
    (hφ _ g).1 ((hasPlusDegree_iff h0 hx₀ hM _ g).2 ⟨k, hg, rfl⟩)
  set δ := D'.gradingIndeterminacy (D'.spinGenerators t') with hδ
  obtain ⟨k₂, hk₂, e₂⟩ := (hasPlusDegree_iff h0 hx₀ hM (k' + δ + a') g).1 ((hφ _ g).2
    ⟨M', a', k' + δ, hM', by
      rwa [AnalyticDiagram.homologyDegree, ← hδ, Int.add_emod_right, hδ,
        ← AnalyticDiagram.homologyDegree], by push_cast; ring⟩)
  by_contra hne0
  have hk : k ≠ k₂ := fun h => hne0 (by
    have : (δ : ℚ) = 0 := by rw [← h] at e₂; linarith
    exact_mod_cast this)
  exact hg0 (AddSubgroup.disjoint_def.1 ((GradedTower.isInternal_piece H
    Flavour.plus).addSubgroup_iSupIndep.pairwiseDisjoint hk) hg hk₂)

/-- **Every other diagram reads the same number** modulo two for generic paths, and has an integral
relative grading, also across an orientation preserving diffeomorphism. -/
theorem holdsForGenericPath_readsModTwo [ConnectedSpace Y] [ConnectedSpace Y'] {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (hs : IsCarriedBy Φ t t') (htt : HasTorsionChernClass o t)
    (htt' : HasTorsionChernClass o' t') {D : AnalyticDiagram o}
    (hD : IsCorrectionTermDiagram D t) (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0)
    {d : ℚ} (hd : D.HoldsForGenericPath fun J => ReadsModTwo deg D t J d)
    {D' : AnalyticDiagram o'} (hD' : IsCorrectionTermDiagram D' t') :
    D'.gradingIndeterminacy (D'.spinGenerators t') = 0 ∧
      D'.HoldsForGenericPath fun J' => ReadsModTwo deg D' t' J' d := by
  have h0' : D'.gradingIndeterminacy (D'.spinGenerators t') = 0 := by
    obtain ⟨J, hJ, hiso⟩ := exists_path_and D hd
      (hdeg.invariant Φ t t' D D' hΦ hs htt hD.1 hD'.1 (isAdmissibleFor_plus_of_infinity hD.2)
        (isAdmissibleFor_plus_of_infinity hD'.2))
    obtain ⟨J', hJ'⟩ := exists_path D' hiso
    exact gradingIndeterminacy_eq_zero_of_degreeEquiv hJ' h0 hJ
  exact ⟨h0', holdsForGenericPath_readsModTwo_of_diffeomorph hdeg Φ hΦ hs htt htt' hD hD'.1
    (isAdmissibleFor_plus_of_infinity hD'.2) h0' hd⟩

end Transfer

section Zero

variable {R : Type*} [CommRing R] [_root_.IsDomain R] {G : Type*} [Finite G]
  {c : G → G → ℤ → R}

/-- Where nothing is counted the bottom is the least degree of a generator. -/
theorem isLevelTowerBottom_zero_iff (hc : ∀ x y n, c x y n = 0) (M : G → ℤ) (a d : ℚ) :
    IsLevelTowerBottom c M a d ↔ IsLeast (Set.range fun x => (M x : ℚ) + a) d := by
  classical
  obtain rfl : c = fun _ _ _ => 0 := funext fun x => funext fun y => funext (hc x y)
  have hf : ∀ _ _ : G, {n : ℤ | (0 : R) ≠ 0}.Finite := fun _ _ => by simp
  have hn : ∀ (_ _ : G) (n : ℤ), n < 0 → (0 : R) = 0 := fun _ _ _ _ => rfl
  have hd : ∀ (L : Set ℤ) (v : G × L →₀ R),
      levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) L v = 0 := fun L v => by
    rw [FlavourSanity.levelDifferential_zero, LinearMap.zero_apply]
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  let j₀ : Flavour.infinity.levels := ⟨0, trivial⟩
  rcases isEmpty_or_nonempty G with hG | hG
  · exact iff_of_false (not_isTowerBottom_of_isEmpty hn M a d) fun h =>
      isEmptyElim h.1.choose
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min M
  have h : IsLevelTowerBottom (fun (_ _ : G) (_ : ℤ) => (0 : R)) M a (M x₀ + a) := by
    refine ⟨⟨M x₀, plusClass (commute_plus hn) (Finsupp.single (x₀, i₀) 1) (hd _ _),
      cycleClass_mem_piece (commute_plus hn)
        (Finsupp.single_mem_supported R 1 (by simp [levelDegree, i₀])),
      (mem_infinityImage_iff _).2 ⟨_, mapsToPlus_of_projection hf hn
        (Finsupp.single (x₀, j₀) 1) (hd _ _) _ _ (Finsupp.ext fun ⟨u, k⟩ => ?_)⟩,
      fun r hr h0 => ?_, rfl⟩, ?_⟩
    · rw [plusProjection_apply, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr (by simp [j₀, i₀, Prod.ext_iff, Subtype.ext_iff]) rfl rfl
    · obtain ⟨u, hu⟩ := (C_smul_plusClass_eq_zero r).1 h0
      rw [hd, Finsupp.smul_single, smul_eq_mul, mul_one] at hu
      exact hr (Finsupp.single_eq_zero.1 hu.symm)
    · rintro q ⟨k, g, hg, -, hne, rfl⟩
      obtain ⟨x, i, rfl⟩ := exists_pair_of_mem_plusPiece hn hg fun h0 =>
        hne 1 one_ne_zero (by simp [h0])
      have h1 : (M x₀ : ℚ) ≤ M x := by exact_mod_cast hx₀ x
      have : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      push_cast
      linarith
  have h' : IsLeast (Set.range fun x => (M x : ℚ) + a) (M x₀ + a) := by
    refine ⟨⟨x₀, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : (M x₀ : ℚ) ≤ M x := by exact_mod_cast hx₀ x
    linarith
  exact ⟨fun hd => hd.unique h ▸ h', fun hd => hd.unique h' ▸ h⟩

end Zero

section CountsNothing

/-- Nothing is counted on the diagram: its relative gradings are by the integers and no class of
disks has the Maslov index one. -/
def CountsNothing {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) : Prop :=
  (∀ G, D.gradingIndeterminacy G = 0) ∧
    ∀ (x y : D.Generator) (φ : WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) x.1 y.1), ¬ HasClassMaslovIndex SymmetricProductSpace.mk
        (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}
  {D : AnalyticDiagram o} {deg : DegreeFamily} {M : D.Generator → ℤ} {a d : ℚ}

/-- The degrees of the generators of the structure, as a set of rational numbers. -/
theorem range_lift_eq (hl : IsLiftedGrading deg D t M a) :
    (Set.range fun x : D.spinGenerators t => (M x : ℚ) + a) = deg D '' D.spinGenerators t := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, hl.2 x x.2⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (hl.2 x hx).symm⟩

/-- Where nothing is counted the number read modulo two is the least degree of a generator. -/
theorem readsModTwo_iff_of_countsNothing (h : CountsNothing D) (hl : IsLiftedGrading deg D t M a)
    (J : D.StructurePath) :
    ReadsModTwo deg D t J d ↔ IsLeast (deg D '' D.spinGenerators t) d := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have key : ∀ {M a}, IsLiftedGrading deg D t M a → (IsTowerBottomModTwo
      (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
      (fun x => M x) a d ↔ IsLeast (deg D '' D.spinGenerators t) d) := fun hl => by
    rw [← range_lift_eq hl]
    refine isLevelTowerBottom_zero_iff (fun x y n => ?_) _ _ _
    unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero J (h.2 x.1 y.1) _
  exact ⟨fun ⟨_, _, hl, hb⟩ => (key hl).1 hb, fun hd => ⟨M, a, hl, (key hl).2 hd⟩⟩

/-- Nor is anything counted with signs. -/
theorem integralCoefficients_eq_zero_of_countsNothing (h : CountsNothing D) (or : D.Orientations)
    (J : D.StructurePath) (x y : D.spinGenerators t) (n : ℤ) :
    integralCoefficients or J (D.spinGenerators t) x y n = 0 :=
  IntegralHomologySanity.count_eq_zero_of_index (h.2 x.1 y.1) n

/-- Where nothing is counted the signed counts give complexes. -/
theorem hasSignedComplexes_of_countsNothing (h : CountsNothing D)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : HasSignedComplexes D t := fun or =>
  AnalyticDiagramSanity.holdsForGenericPath_of_forall _ fun J _ => ⟨fun v => by
    rw [show integralCoefficients or J (D.spinGenerators t) = fun _ _ _ => 0 from
      funext fun x => funext fun y => funext
        (integralCoefficients_eq_zero_of_countsNothing h or J x y),
      FlavourSanity.levelDifferential_zero, LinearMap.zero_apply], fun x y n => by
    rw [integralCoefficients_eq_zero_of_countsNothing h, Int.cast_zero]
    unfold levelCount
    split_ifs
    · rfl
    · exact (VanishingDifferential.diskCount_eq_zero J (h.2 x.1 y.1) _).symm⟩

/-- Over the integers as well the number read is the least degree of a generator. -/
theorem isReadFrom_iff_of_countsNothing (h : CountsNothing D) (hl : IsLiftedGrading deg D t M a) :
    IsReadFrom deg D t d ↔ IsLeast (deg D '' D.spinGenerators t) d := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have key : ∀ {M a}, IsLiftedGrading deg D t M a → ∀ (or : D.Orientations) (J : D.StructurePath),
      (IsTowerBottomIntegral (integralCoefficients or J (D.spinGenerators t)) (fun x => M x) a d ↔
        IsLeast (deg D '' D.spinGenerators t) d) := fun hl or J => by
    rw [← range_lift_eq hl]
    exact isLevelTowerBottom_zero_iff (integralCoefficients_eq_zero_of_countsNothing h or J) _ _ _
  refine ⟨fun hd => ?_, fun hd => ⟨h.1 _, fun or =>
    AnalyticDiagramSanity.holdsForGenericPath_of_forall _ fun J _ =>
      ⟨M, a, hl, (key hl or J).2 hd⟩⟩⟩
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  obtain ⟨J, M', a', hl', hb⟩ := FlavourLevels.exists_path D (hd.2 or)
  exact (key hl' or J).1 hb

/-- So is the bottom of the tower, for every system of orientations and path. -/
theorem isTowerBottomIn_iff_of_countsNothing (h : CountsNothing D)
    (hl : IsLiftedGrading deg D t M a) (or : D.Orientations) (J : D.StructurePath) :
    IsTowerBottomIn deg or J t d ↔ IsLeast (deg D '' D.spinGenerators t) d := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have key : ∀ {M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators t) M ∧
      D.gradingIndeterminacy (D.spinGenerators t) = 0}} {a}, IsLiftedGrading deg D t M.1 a →
      (IsLeastFreeDegree (plusPiece or J (D.spinGenerators t) M)
        (infinityImage or J (D.spinGenerators t)) a d ↔
          IsLeast (deg D '' D.spinGenerators t) d) := fun hl => by
    rw [← range_lift_eq hl]
    exact isLevelTowerBottom_zero_iff (integralCoefficients_eq_zero_of_countsNothing h or J) _ _ _
  exact ⟨fun ⟨_, _, hl, hb⟩ => (key hl).1 hb, fun hd => ⟨⟨M, hl.1, h.1 _⟩, a, hl, (key hl).2 hd⟩⟩

/-- Over the integers a correction term is the least degree of a generator of the structure, on
every diagram where nothing is counted. -/
theorem isLeast_of_isCorrectionTerm (h : IsCorrectionTerm o t d) (hdeg : IsAbsoluteGrading deg)
    (hD : IsCorrectionTermDiagram D t) (h0 : CountsNothing D) :
    IsLeast (deg D '' D.spinGenerators t) d := by
  obtain ⟨M, a, hl⟩ := hdeg.lifts D t hD.1
    (hasTorsionChernClass_of_isRationalHomologySphere o h.1 t)
  exact (isReadFrom_iff_of_countsNothing h0 hl).1
    (h.2.2.2 deg D hdeg hD (hasSignedComplexes_of_countsNothing h0 t))

/-- The same over the field with two elements. -/
theorem isLeast_of_isCorrectionTermModTwo (h : IsCorrectionTermModTwo o t d)
    (hdeg : IsAbsoluteGrading deg) (hD : IsCorrectionTermDiagram D t) (h0 : CountsNothing D) :
    IsLeast (deg D '' D.spinGenerators t) d := by
  obtain ⟨J, hJ⟩ := FlavourLevels.exists_path D ((h.2.2 deg hdeg).2 D hD).2
  obtain ⟨M, a, hl⟩ := hdeg.lifts D t hD.1
    (hasTorsionChernClass_of_isRationalHomologySphere o h.1 t)
  exact (readsModTwo_iff_of_countsNothing h0 hl J).1 hJ

/-- Over the field with two elements one diagram where nothing is counted decides: given an absolute
grading, the correction term is the number that every grading has as the least degree there. -/
theorem isCorrectionTermModTwo_iff_of_countsNothing
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hdeg : IsAbsoluteGrading deg)
    (hD : IsCorrectionTermDiagram D t) (h0 : CountsNothing D) :
    IsCorrectionTermModTwo o t d ↔
      ∀ deg : DegreeFamily, IsAbsoluteGrading deg → IsLeast (deg D '' D.spinGenerators t) d := by
  refine ⟨fun h deg hdeg => isLeast_of_isCorrectionTermModTwo h hdeg hD h0, fun h =>
    ⟨hY, ⟨deg, hdeg⟩, fun deg' hdeg' => ⟨⟨D, hD⟩, fun D' hD' => ?_⟩⟩⟩
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  obtain ⟨M, a, hl⟩ := hdeg'.lifts D t hD.1 htt
  exact holdsForGenericPath_readsModTwo hdeg' (Diffeomorph.refl (𝓡 3) Y ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (isCarriedBy_self t) htt htt hD (h0.1 _)
    (AnalyticDiagramSanity.holdsForGenericPath_of_forall _ fun J _ =>
      (readsModTwo_iff_of_countsNothing h0 hl J).2 (h deg' hdeg')) hD'

end CountsNothing

end CorrectionTermSanity

end FloerAnalysis

end
