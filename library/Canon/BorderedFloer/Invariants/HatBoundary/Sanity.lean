import Canon.BorderedFloer.Invariants.HatBoundary
import Canon.BorderedFloer.Invariants.HatBoundary.Witnesses.Disks
import Canon.FloerAnalysis.Naturality.Vertex.Sanity
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerTheory.HatBoundary.LensGenerators
import Canon.Lemmas.FloerTheory.HatBoundary.SpinSummands
import Canon.Lemmas.FloerTheory.HatBoundary.StraightCircles
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Canon.Models.FurtherTheory.LensDegree.SphereGenerator

/-!
# Tests for the differential of the hat complex

* Two waves on a torus are a diagram of the three-sphere with three crossings.  For a generic path
  the differential sends the middle crossing to the last one and the others to zero, since the
  bigon from the middle crossing to the first one covers the basepoint.
* The homology has dimension one for the three-sphere, `p` for the lens space `L(p, 1)` and two for
  `S² × S¹`.  Constant disks have index zero and are not counted.
* The one class between two crossings is counted if it has index one and misses the basepoint, and
  not if it covers the basepoint; it is not counted backwards.  On the diagram of `S² × S¹` with two
  crossings one bigon is counted if the basepoint lies in the other, and the two cancel if the
  basepoint lies in neither.
* The coefficients are the numbers of disks if these are finite.  The differential squares to zero
  if the broken disks are even in number, counts only classes without negative multiplicities,
  lowers the relative grading by one and splits by Spin^c structures.  A path that is not almost
  complex counts nothing.
* The signs that a coherent system of orientations gives to the disks play no part modulo two.
* Disks are holomorphic for the structure in which the quotient map to the symmetric product is.
* The homology is `HeegaardFloer.hatFloerHomology`, and the differential is that of the pointed
  diagram.
-/

namespace BorderedFloer.HatBoundaryTest

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis Set

section Examples

open FurtherTheory.TrefoilDiagram

/-- **Real example.**  On the diagram of the three-sphere of two waves with three crossings the
differential for a generic path sends the middle crossing to the last one, and the others to
zero. -/
theorem hatBoundaryMap_twoWaves :
    analyticDiagram.HoldsForGenericPath fun J =>
      analyticDiagram.hatBoundaryMap J = Finsupp.lsingle (gen 2) ∘ₗ Finsupp.lapply (gen 1) := by
  obtain ⟨U, hU, hU0, G, hG, hGd, h⟩ := holdsForGenericPath_isRegularPath
  exact ⟨U, hU, hU0, G, hG, hGd, fun J hJ => HatBoundaryModels.hatBoundaryMap_eq_hat (h J hJ)⟩

/-- **Value.**  The homology of this differential has dimension one, as for the three-sphere. -/
theorem finrank_homology_twoWaves :
    analyticDiagram.HoldsForGenericPath fun J =>
      Module.finrank (ZMod 2) (differentialHomology (analyticDiagram.hatBoundaryMap J)) = 1 := by
  obtain ⟨U, hU, hU0, G, hG, hGd, h⟩ := hatBoundaryMap_twoWaves
  exact ⟨U, hU, hU0, G, hG, hGd, fun J hJ =>
    (congrArg (fun δ => Module.finrank (ZMod 2) (differentialHomology δ)) (h J hJ)).trans
      HatBoundaryModels.finrank_homology_hat⟩

/-- **A class that is counted.**  The bigon from the middle crossing to the last one is in the only
class between them, which has index one and misses the basepoint. -/
theorem hatBoundaryMap_freeClass (J : analyticDiagram.StructurePath) :
    (∀ μ, IsMaslovIndex (range ∘ lowerCurve) (range ∘ upperCurve) freeClass μ ↔ μ = 1) ∧
      (∀ n, IsClassMultiplicity (range ∘ lowerCurve) (range ∘ upperCurve) wPoint freeClass n ↔
        n = 0) ∧
      analyticDiagram.hatBoundaryMap J (Finsupp.single (gen 1) 1) (gen 2) =
        (unparametrizedModuli 𝓘(ℝ, Fin (analyticDiagram.genus + 1 - 1) → ℂ) J
          (torus (range ∘ analyticDiagram.lower)) (torus (range ∘ analyticDiagram.upper))
          (gen 1).1 (gen 2).1 freeClass).ncard := by
  have hμ := fun μ => isMaslovIndex_iff (i := 1) (j := 2) freeClass μ
  have hn := fun n => multiplicity_wPoint_iff (i := 1) (j := 2) freeClass n
  refine ⟨hμ, hn, HatBoundaryModels.hatBoundaryMap_apply_of_unique (D := analyticDiagram)
    (x := gen 1) (y := gen 2) freeClass fun ψ => ?_⟩
  obtain rfl : freeClass = ψ := @Subsingleton.elim _ (subsingleton_whitneyClass 1 2) freeClass ψ
  exact ⟨fun _ => rfl, fun _ => ⟨(hμ 1).2 rfl, (hn 0).2 rfl⟩⟩

/-- **A class that is not counted.**  The bigon from the middle crossing to the first one is in the
only class between them, which has index one and covers the basepoint. -/
theorem hatBoundaryMap_pointedClass (J : analyticDiagram.StructurePath) :
    (∀ μ, IsMaslovIndex (range ∘ lowerCurve) (range ∘ upperCurve) pointedClass μ ↔ μ = 1) ∧
      (∀ n, IsClassMultiplicity (range ∘ lowerCurve) (range ∘ upperCurve) wPoint pointedClass n ↔
        n = 1) ∧
      analyticDiagram.hatBoundaryMap J (Finsupp.single (gen 1) 1) (gen 0) = 0 := by
  have hn := fun n => multiplicity_wPoint_iff (i := 1) (j := 0) pointedClass n
  refine ⟨fun μ => isMaslovIndex_iff (i := 1) (j := 0) pointedClass μ, hn, ?_⟩
  by_contra h
  obtain ⟨φ, -, h0, -⟩ := HatBoundaryModels.exists_class_of_hatBoundaryMap_ne_zero h
  obtain rfl : pointedClass = φ := @Subsingleton.elim _ (subsingleton_whitneyClass 1 0) _ φ
  exact zero_ne_one ((hn 0).1 h0)

/-- **Value.**  The standard diagram of the three-sphere has one generator.  Its differential is
zero for every path, and the homology has dimension one. -/
theorem hatBoundaryMap_sphereDiagram (J : LensDiagram.sphereDiagram.StructurePath) :
    LensDiagram.sphereDiagram.hatBoundaryMap J = 0 ∧
      Module.finrank (ZMod 2)
        (differentialHomology (LensDiagram.sphereDiagram.hatBoundaryMap J)) = 1 := by
  have h := HatBoundaryModels.hatBoundaryMap_eq_zero_of_forall_not_isMaslovIndex (J := J)
    fun x y φ hμ => one_ne_zero (LensDiagram.eq_zero_of_isMaslovIndex x.2 y.2 φ hμ)
  exact ⟨h, (HatBoundaryModels.finrank_homology_of_eq_zero h).trans
    FloerTheory.HatBoundary.natCard_generator_sphereDiagram⟩

section LensSpace

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : ℕ}
  {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- **Value.**  The diagram of genus one of the lens space `L(p, 1)` has `p` generators.  Its
differential is zero for every path, and the homology has dimension `p`. -/
theorem hatBoundaryMap_lensDiagram (h : Manifold3.IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ Manifold3.coordSphere.symm))
    (J : (LensDiagram.lensDiagram h hp ho).StructurePath) :
    (LensDiagram.lensDiagram h hp ho).hatBoundaryMap J = 0 ∧
      Module.finrank (ZMod 2)
        (differentialHomology ((LensDiagram.lensDiagram h hp ho).hatBoundaryMap J)) = p := by
  have h0 := HatBoundaryModels.hatBoundaryMap_eq_zero_of_forall_not_isMaslovIndex (J := J)
    fun x y φ hμ => one_ne_zero ((FloerTheory.HatBoundary.isMaslovIndex_iff_eq_zero
      LensDiagram.isStraight_curveA (LensDiagram.isStraight_curveC (-p))
      LensDiagram.injective_curveA (LensDiagram.injective_curveC (-p)) (by simpa using hp.ne')
      φ).1 hμ)
  exact ⟨h0, (HatBoundaryModels.finrank_homology_of_eq_zero h0).trans
    (FloerTheory.HatBoundary.natCard_generator_lensDiagram h hp ho)⟩

end LensSpace

/-- **Value.**  In genus zero there are no circles, and the symmetric product is a point with its
constant disk, which has index zero and is not counted. -/
theorem exists_genus_eq_zero :
    ∃ D : AnalyticDiagram (Manifold.sphereOrientation 3),
      D.genus = 0 ∧ Nat.card D.Generator = 1 ∧ ∀ J, D.hatBoundaryMap J = 0 := by
  obtain ⟨u⟩ := PointModel.nonempty_unique_torus_inter
    (range ∘ SphereDiagram.analyticDiagram.lower) (range ∘ SphereDiagram.analyticDiagram.upper)
  refine ⟨SphereDiagram.analyticDiagram, rfl, Nat.card_eq_one_iff_unique.2
    ⟨⟨fun x y => (u.uniq x).trans (u.uniq y).symm⟩, ⟨u.default⟩⟩, fun J => ?_⟩
  exact HatBoundaryModels.hatBoundaryMap_eq_zero_of_forall_not_isMaslovIndex fun _ _ =>
    HatBoundaryModels.not_isMaslovIndex_one rfl _ _

/-- **Real example.**  The only class from `x` to `y` has index one and misses the basepoint, and
its disks are counted. -/
theorem exists_class_counted :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (J : D.StructurePath)
      (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      x ≠ y ∧ (∀ φ', φ' = φ) ∧
        (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ↔ μ = 1) ∧
        (∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n ↔ n = 0) ∧
        D.hatBoundaryMap J (Finsupp.single x 1) = Finsupp.single y 1 := by
  obtain ⟨J, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath holdsForGenericPath_isRegularPath
  exact ⟨analyticDiagram, J, gen 1, gen 2, freeClass,
    fun h => absurd (gen_bijective.1 h) (by decide),
    fun _ => @Subsingleton.elim _ (subsingleton_whitneyClass 1 2) _ _,
    fun μ => isMaslovIndex_iff (i := 1) (j := 2) freeClass μ,
    fun n => multiplicity_wPoint_iff (i := 1) (j := 2) freeClass n,
    HatBoundaryModels.hatBoundaryMap_gen_one hJ⟩

/-- **Real example.**  The direction: every class from `y` back to `x` has index minus one, and
`y` is the image of `x`. -/
theorem exists_class_back_not_counted :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (J : D.StructurePath)
      (x y : D.Generator),
      (∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 x.1) (μ : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ = -1) ∧
        D.hatBoundaryMap J (Finsupp.single x 1) = Finsupp.single y 1 := by
  obtain ⟨J, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath holdsForGenericPath_isRegularPath
  exact ⟨analyticDiagram, J, gen 1, gen 2, fun φ μ => (isMaslovIndex_iff (i := 2) (j := 1) φ μ).1,
    HatBoundaryModels.hatBoundaryMap_gen_one hJ⟩

/-- **Non-example.**  The only class from `x` to `y` has index one and an odd number of disks, but
it covers the basepoint once, so they are not counted. -/
theorem exists_class_over_basepoint_not_counted :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (J : D.StructurePath)
      (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∀ φ', φ' = φ) ∧
        (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ↔ μ = 1) ∧
        (∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n ↔ n = 1) ∧
        Odd (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard ∧
        D.hatBoundaryMap J (Finsupp.single x 1) y = 0 := by
  obtain ⟨J, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath holdsForGenericPath_isRegularPath
  exact ⟨analyticDiagram, J, gen 1, gen 0, pointedClass,
    fun _ => @Subsingleton.elim _ (subsingleton_whitneyClass 1 0) _ _,
    fun μ => isMaslovIndex_iff (i := 1) (j := 0) pointedClass μ,
    fun n => multiplicity_wPoint_iff (i := 1) (j := 0) pointedClass n, hJ.odd_pointed,
    HatBoundaryModels.hatBoundaryMap_gen_apply hJ 1 0⟩

end Examples

section SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **Real example.**  On the diagram of `S² × S¹` with two crossings and the basepoint in one of
the two bigons, the other bigon is counted. -/
theorem exists_bigon_counted :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (x y : D.Generator),
      x ≠ y ∧ (∀ u, u = x ∨ u = y) ∧
        D.hatBoundaryMap (complexStructurePath D.SymProduct) (Finsupp.single x 1) =
          Finsupp.single y 1 ∧
        D.hatBoundaryMap (complexStructurePath D.SymProduct) (Finsupp.single y 1) = 0 :=
  FloerTheory.HatBoundary.exists_hatBoundaryMap_bigon

/-- **Value.**  With the basepoint off both bigons the differential is zero for the complex
structure, and the homology has dimension two, as that of `S² × S¹`. -/
theorem hatBoundaryMap_sphereCircle :
    HatBoundaryModels.bigonsDiagram.hatBoundaryMap (complexStructurePath _) = 0 ∧
      Module.finrank (ZMod 2) (differentialHomology
        (HatBoundaryModels.bigonsDiagram.hatBoundaryMap (complexStructurePath _))) = 2 :=
  ⟨HatBoundaryModels.hatBoundaryMap_bigonsDiagram, (HatBoundaryModels.finrank_homology_of_eq_zero
    HatBoundaryModels.hatBoundaryMap_bigonsDiagram).trans
      HatBoundaryModels.natCard_generator_bigonsDiagram⟩

/-- **Real example.**  With the basepoint off both bigons the diagram is admissible.  The bigons
are in two classes from `x` to `y` with one disk each, which cancel. -/
theorem exists_bigons_cancel :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (x y : D.Generator)
      (φ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      D.IsAdmissible ∧ φ ≠ ψ ∧ (∀ χ ∈ ({φ, ψ} : Set _),
        (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ μ ↔ μ = 1) ∧
        (∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint χ n ↔ n = 0) ∧
        (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (complexStructurePath D.SymProduct)
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ).ncard = 1) ∧
        D.hatBoundaryMap (complexStructurePath D.SymProduct) = 0 := by
  obtain ⟨x, y, φ, ψ, hne, h⟩ := HatBoundaryModels.exists_two_bigons
    FloerTheory.BoundaryGenerators.range_comp_lowerCurve
    FloerTheory.BoundaryGenerators.range_comp_upperCurve
  exact ⟨HatBoundaryModels.bigonsDiagram, x, y, φ, ψ,
    FloerTheory.BoundaryGenerators.isAdmissible_diagram, hne, h, hatBoundaryMap_sphereCircle.1⟩

end SphereCircle

section Properties

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (J : D.StructurePath)

/-- **The source's formula.**  If `φ` is the one class from `x` to `y` that has index one and misses
the basepoint, the coefficient of `y` in `∂x` is the number of its disks. -/
theorem hatBoundaryMap_apply_of_unique {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (hφ : ∀ ψ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint ψ 0 ↔ ψ = φ) :
    D.hatBoundaryMap J (Finsupp.single x 1) y =
      (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard :=
  HatBoundaryModels.hatBoundaryMap_apply_of_unique φ hφ

/-- **Signs.**  With a coherent system of orientations the source counts disks with signs.  On an
admissible diagram with a generic path such systems exist, and for each of them the signed number of
disks in the one class from `x` to `y` that has index one and misses the basepoint reduces modulo
two to the coefficient of `y` in `∂x`. -/
theorem hatBoundaryMap_apply_eq_signed {X : BasedThreeManifold}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (n : FloerVertex X .hat s) :
    Nonempty n.diagram.Orientations ∧
      ∀ (or : n.diagram.Orientations) {x y : n.diagram.Generator}
        (φ : VertexSanity.DiscClass n x y),
        (∀ ψ : VertexSanity.DiscClass n x y,
          IsMaslovIndex (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) ψ 1 ∧
            IsClassMultiplicity (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
              n.diagram.basepoint ψ 0 ↔ ψ = φ) →
        n.diagram.hatBoundaryMap n.path (Finsupp.single x 1) y =
          ((∑ᶠ O ∈ VertexSanity.discs n φ, CoherentOrientation.diskSign or n.path φ O : ℤ) :
            ZMod 2) := by
  obtain ⟨hne, h⟩ := VertexSanity.sum_diskSign_cast n
  exact ⟨hne, fun or x y φ hφ => (HatBoundaryModels.hatBoundaryMap_apply_of_unique φ hφ).trans
    (h or ((hφ φ).2 rfl).1).symm⟩

/-- **The source's notion.**  If finitely many disks from `x` to `y` are in classes of index one
that miss the basepoint, their number modulo two is the coefficient of `y` in `∂x`. -/
theorem hatBoundaryMap_apply_eq_ncard {x y : D.Generator}
    (h : (HatBoundaryModels.countedDisks J x y).Finite) :
    D.hatBoundaryMap J (Finsupp.single x 1) y = (HatBoundaryModels.countedDisks J x y).ncard :=
  HatBoundaryModels.hatBoundaryMap_apply_eq_ncard h

/-- **Property.**  The differential squares to zero if finitely many disks are counted and the
broken disks of every class of index two that misses the basepoint are even in number, as the
boundary points of a compact one-manifold are. -/
theorem hatBoundaryMap_comp_self
    (hfin : ∀ x y, (HatBoundaryModels.countedDisks J x y).Finite)
    (h : ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 →
          Even (HatBoundaryModels.brokenDisks J φ).ncard) :
    D.hatBoundaryMap J ∘ₗ D.hatBoundaryMap J = 0 :=
  HatBoundaryModels.hatBoundaryMap_comp_self_eq_zero hfin h

/-- **Property.**  Only classes without negative multiplicities contribute, for a path of nearly
symmetric almost complex structures. -/
theorem exists_nonneg_isDomain
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {x y : D.Generator} (hxy : D.hatBoundaryMap J (Finsupp.single x 1) y ≠ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ f D.basepoint = 0 ∧
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p :=
  HatBoundaryModels.exists_nonneg_isDomain hJ hxy

/-- **Property.**  The differential lowers the relative grading by one. -/
theorem hatBoundaryMap_lowers_grading {G : Set D.Generator} {gr : D.Generator → ℤ}
    (h : D.IsRelativeGrading G gr) {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G)
    (hxy : D.hatBoundaryMap J (Finsupp.single x 1) y ≠ 0) :
    gr x - gr y ≡ 1 [ZMOD D.gradingIndeterminacy G] := by
  obtain ⟨φ, hμ, hn, -⟩ := HatBoundaryModels.exists_class_of_hatBoundaryMap_ne_zero hxy
  exact h x hx y hy φ 1 0 hμ hn

/-- **Property.**  On a manifold with a frame the differential sends the span of the generators of
one Spin^c structure to itself, so the complex is the sum of the complexes `CF-hat(α, β, s)`. -/
theorem hatBoundaryMap_mem_supported [CompactSpace M] {e : Fin 3 → (q : M) → TangentSpace (𝓡 3) q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (s : Manifold.VectorFieldClass (𝓡 3) M) {x : D.Generator} (hx : x ∈ D.spinGenerators s) :
    D.hatBoundaryMap J (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) (D.spinGenerators s) :=
  FloerTheory.HatBoundary.hatBoundaryMap_mem_supported he D J s hx

/-- **The complex structure.**  Disks are taken in the symmetric product with the complex structure
for which the quotient map from the product of the surface is holomorphic.  Its derivative is
bijective at the tuples of distinct points. -/
theorem mdifferentiable_mk :
    MDifferentiable (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℂ))
        𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace.mk : (Fin (D.genus + 1 - 1) → D.Surface) → D.SymProduct) ∧
      ∀ p : Fin (D.genus + 1 - 1) → D.Surface, Function.Injective p →
        Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℂ))
          𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace.mk : (Fin (D.genus + 1 - 1) → D.Surface) → D.SymProduct) p) :=
  ⟨SymmetricProductSpace.mdifferentiable_mk, fun _ => SymmetricProductSpace.bijective_mfderiv_mk⟩

/-- **Default.**  A path which is not one of almost complex structures counts nothing. -/
theorem hatBoundaryMap_eq_zero_of_not_isAlmostComplexPath
    (hJ : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) : D.hatBoundaryMap J = 0 :=
  HatBoundaryModels.hatBoundaryMap_eq_zero_of_not_isAlmostComplexPath hJ

/-- **Link.**  On a diagram with circles this is the differential of the hat complex of its pointed
diagram. -/
theorem hatBoundaryMap_eq_hatDifferential (hd : 0 < D.genus + 1 - 1) :
    D.hatBoundaryMap J = (AnalyticBridge.pointed D hd).hatDifferential J :=
  FloerTheory.HatBoundary.hatBoundaryMap_eq_hatFloerDifferential D J

/-- **Link.**  The homology of `hatBoundaryMap` is the hat Floer homology. -/
theorem differentialHomology_hatBoundaryMap :
    differentialHomology (D.hatBoundaryMap J) =
      hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) J :=
  (congrArg differentialHomology
    (FloerTheory.HatBoundary.hatBoundaryMap_eq_hatFloerDifferential D J)).trans
      (HatDifferential.hatFloerHomology_eq _ _ _ J).symm

end Properties

end BorderedFloer.HatBoundaryTest
