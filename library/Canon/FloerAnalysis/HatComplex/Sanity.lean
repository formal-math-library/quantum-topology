/-
Tests for the hat complex of a pointed diagram and the equivalence of two hat complexes.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.GridConcordance.HolomorphicHatComplex
import Canon.FloerAnalysis.Diagram.Sanity
import Canon.FloerAnalysis.FilteredEquivalence.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatTransitivity
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Canon.Lemmas.FloerAnalysis.BP.CliffordGrading
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.LevelExistence
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOne
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex
import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Models.FurtherTheory.TrefoilDiagram.Complex
import Canon.Models.FurtherTheory.TrefoilDiagram.Count
import Canon.Models.FloerAnalysis.SineBigonDifferential
import Canon.Models.FloerAnalysis.SpherePairInequivalent

/-!
# Tests for the hat complex

* For every diagram: the homology of the differential is the hat Heegaard Floer homology; its
  coefficients come from positive domains that satisfy Lipshitz's formula in index one; a
  class that avoids the basepoints gives back its index as the degree and its multiplicity at
  `z` as the difference of levels; no points filter trivially; a point on a circle never filters.
  For one basepoint levels are the source's `n_z - n_w` on all classes, the relative Alexander
  grading of several pairs gives levels, and the normalised hat complex of a knot is a copy.
* Two great circles on the sphere with two basepoints: the differential of the complex structure
  is zero; the degrees are `0` and `-1`; a point in each free bigon gives the levels `0` and `-1`
  and a point in one of them no levels; the hat complex is the two-dimensional space of a pair of
  basepoints, with no freedom but one shift of each grading; its levels obey the Alexander formula
  on all classes; it is not equivalent to itself with other filtering points.
* The torus with a meridian and a longitude: one generator and no differential, for every path.
  It is not equivalent to the sphere pair, for any paths.
* A meridian and a sine wave with the basepoint in one of their two bigons: the other bigon gives
  the coefficient one.
* The diagram of genus one of the trefoil: for a generic path one of its two bigons is counted.
-/

namespace FloerAnalysis
namespace HatComplexSanity

open scoped Manifold ContDiff Real

open HeegaardFloer HeegaardFloer.SphereMaslov

/-! ### Every diagram -/

section General

variable (D : PointedDiagram)
  (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)

/-- The homology of the differential is the hat Heegaard Floer homology. -/
theorem homology_hatDifferential :
    differentialHomology (D.hatDifferential J) =
      hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w J :=
  (HatDifferential.hatFloerHomology_eq _ _ _ _).symm

/-- The coefficient of `y` in the differential of `x` counts the discs in the classes of index one
alone that avoid the basepoints. -/
theorem hatDifferential_single_apply (x y : D.Generator) :
    D.hatDifferential J (Finsupp.single x 1) y =
      diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) J x.1 y.1
        fun φ => (∀ μ, IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ → μ = 1) ∧
          IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ :=
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := D.finite_generator
  HatDifferential.single_apply x y

variable {D} {x y : D.Generator}
  {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) y}

/-- A class that avoids the basepoints has its Maslov index as degree. -/
theorem hasDegreeDifference_of_isWFree {μ : ℤ}
    (hμ : IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ)
    (hw : IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ) :
    D.HasDegreeDifference x y μ :=
  ⟨φ, μ, fun _ => 0, hμ, fun i => (hw i 0).2 rfl, by simp [maslovDifference]⟩

/-- A class that avoids the basepoints has its total multiplicity at `z` as difference of
levels. -/
theorem isLevel_apply_of_isWFree {Γ : Type*} [AddCommGroupWithOne Γ] {z : Finset D.Surface}
    {A : D.Generator → Γ} (hA : D.IsLevel z A) {n : D.Surface → ℤ}
    (hw : IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ)
    (hn : ∀ p ∈ z, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ (n p)) :
    A x - A y = ((∑ p ∈ z, n p : ℤ) : Γ) := by
  have h := hA x y φ 0 n (fun i => (hw i 0).2 rfl) hn
  simpa using h

variable (D)

/-- Levels may be shifted. -/
theorem isLevel_add {Γ : Type*} [AddCommGroupWithOne Γ] {z : Finset D.Surface}
    {A : D.Generator → Γ} (hA : D.IsLevel z A) (c : Γ) : D.IsLevel z fun x => A x + c :=
  fun x y φ e n hw hn => by
    rw [add_sub_add_right_eq_sub]
    exact hA x y φ e n hw hn

/-- Integer levels are rational levels. -/
theorem isLevel_ratCast {z : Finset D.Surface} {A : D.Generator → ℤ} (hA : D.IsLevel z A) :
    D.IsLevel z fun x => (A x : ℚ) := fun x y φ e n hw hn => by
  rw [← Int.cast_sub, hA x y φ e n hw hn]
  simp

/-- No points filter trivially, with constant levels. -/
theorem vanishesOnPeriodic_empty_and_isLevel_const {Γ : Type*} [AddCommGroupWithOne Γ] (c : Γ) :
    D.VanishesOnPeriodic ∅ ∧ D.IsLevel ∅ fun _ => c :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩

/-- A point on a circle never filters. -/
theorem not_vanishesOnPeriodic_of_mem {p : D.Surface} {z : Finset D.Surface} (hz : p ∈ z)
    (hp : p ∈ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :
    ¬ D.VanishesOnPeriodic z := fun h =>
  notMem_of_vanishes_periodic
    (Set.disjoint_left.2 (by rintro _ ⟨m, rfl⟩; exact D.w_notMem m)) h p hz hp

/-- In equivalent hat complexes both sets of points filter. -/
theorem vanishesOnPeriodic_iff_of_areEquivalent {D' : PointedDiagram} {z : Finset D.Surface}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
    {z' : Finset D'.Surface} (h : AreEquivalent D J z D' J' z') :
    D.VanishesOnPeriodic z ↔ D'.VanishesOnPeriodic z' :=
  ⟨fun _ => h.2.1, fun _ => h.1⟩

/-- Source's notion given back: without points the equivalence is chain homotopy equivalence of
the complexes with their relative gradings. -/
theorem areEquivalent_empty_iff {D' : PointedDiagram}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x} :
    AreEquivalent D J ∅ D' J' ∅ ↔
      AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference (fun _ => (0 : ℤ))
        (D'.hatDifferential J') D'.HasDegreeDifference (fun _ => (0 : ℤ)) :=
  ⟨fun ⟨_, _, _, _, _, _, e⟩ => areFilteredHomotopyEquivalent_unfiltered e,
    fun e => ⟨fun _ _ => Finset.sum_empty, fun _ _ => Finset.sum_empty, fun _ => 0, fun _ => 0,
      (vanishesOnPeriodic_empty_and_isLevel_const D (0 : ℤ)).2,
      (vanishesOnPeriodic_empty_and_isLevel_const D' (0 : ℤ)).2, e⟩⟩

/-- Equivalence of hat complexes is symmetric, and without points it is transitive. -/
theorem areEquivalent_symm_trans {D' D'' : PointedDiagram} {z : Finset D.Surface}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
    {J'' : ℝ → ∀ x : SymmetricProductSpace D''.Surface D''.d,
      TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x}
    {z' : Finset D'.Surface} :
    (AreEquivalent D J z D' J' z' → AreEquivalent D' J' z' D J z) ∧
      (AreEquivalent D J ∅ D' J' ∅ → AreEquivalent D' J' ∅ D'' J'' ∅ →
        AreEquivalent D J ∅ D'' J'' ∅) :=
  ⟨fun ⟨hv, hv', A, A', hA, hA', e⟩ => ⟨hv', hv, A', A, hA', hA, e.symm⟩, fun h h' =>
    (areEquivalent_empty_iff D J).2
      (((areEquivalent_empty_iff D J).1 h).trans ((areEquivalent_empty_iff D' J').1 h'))⟩

/-- Source's notion of a type of filtered complexes: also with filtering points equivalence is
transitive, although the levels on the middle diagram may be chosen twice, differently. -/
theorem areEquivalent_trans {D' D'' : PointedDiagram} {z : Finset D.Surface}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
    {J'' : ℝ → ∀ x : SymmetricProductSpace D''.Surface D''.d,
      TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x}
    {z' : Finset D'.Surface} {z'' : Finset D''.Surface} (h : AreEquivalent D J z D' J' z')
    (h' : AreEquivalent D' J' z' D'' J'' z'') : AreEquivalent D J z D'' J'' z'' :=
  h.trans h'

/-- A generator in the differential of another lies one degree below it. -/
theorem hasDegreeDifference_of_mem_support {x y : D.Generator}
    (hy : y ∈ (D.hatDifferential J (Finsupp.single x 1)).support) :
    D.HasDegreeDifference x y 1 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := D.finite_generator
  rw [Finsupp.mem_support_iff] at hy
  obtain ⟨φ, hμ, ⟨-, hw⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hy)
  exact hasDegreeDifference_of_isWFree hμ hw

omit x y φ in
/-- Source's properties: for a path of nearly symmetric structures a coefficient that is not zero
comes from a class whose domain `f` vanishes at the basepoints, has no negative coefficient and, by
Lipshitz's formula, satisfies `e(f) + μ_x(f) + μ_y(f) = 1`. -/
theorem exists_domain_of_hatDifferential_ne_zero (A : NearlySymmetricData D) (hJ : A.IsPath J)
    {x y : D.Generator} (h : D.hatDifferential J (Finsupp.single x 1) y ≠ 0) :
    ∃ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
      IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f ∧ (∀ i, f (D.w i) = 0) ∧
      (∀ p ∈ offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper), 0 ≤ f p) ∧
      eulerMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f +
        pointMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f x.1 +
        pointMeasure (Set.range ∘ D.lower) (Set.range ∘ D.upper) f y.1 = 1 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := D.finite_generator
  obtain ⟨φ, hμ, ⟨-, hw⟩, -, u, hu, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne h)
  obtain ⟨K, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
  exact ⟨φ, f, hf, (hf.isWFree_iff D.w_notMem).1 hw, hpos,
    (D.maslovIndex_eq_measures x y hμ hf).symm.trans Int.cast_one⟩

omit x y φ in
/-- Source's convention: discs are counted for paths of almost complex structures alone, so the
differential of any other family of endomorphisms is zero. -/
theorem hatDifferential_eq_zero_of_not_isAlmostComplexPath
    (hJ : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J) : D.hatDifferential J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  refine (hatDifferential_single_apply D J x y).trans ?_
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · have he : unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 y.1 φ = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, hu, _⟩ => hJ hu.1
    exact (congrArg (fun s : Set _ => ((s.ncard : ℕ) : ZMod 2)) he).trans (by simp)
  · rfl

/-! #### One basepoint, several pairs of basepoints, and the knot complex -/

/-- Source's notion: with a single basepoint `w` and a single further point `p`, levels are exactly
the functions with `A x - A y = n_p(φ) - n_w(φ)` for every class `φ`, whatever `n_w(φ)` is. -/
theorem isLevel_singleton_iff {Γ : Type*} [AddCommGroupWithOne Γ] {i₀ : Fin D.k}
    (hk : ∀ i, i = i₀) {p : D.Surface} {A : D.Generator → Γ} :
    D.IsLevel {p} A ↔ ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (nw nz : ℤ),
      IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i₀) φ nw →
      IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ nz →
      A x - A y = ((nz - nw : ℤ) : Γ) := by
  refine ⟨fun h x y φ nw nz hw hz => ?_, fun h x y φ c n hw hn => ?_⟩
  · simpa using h x y φ nw (fun _ => nz) (fun i => hk i ▸ hw)
      fun q hq => Finset.mem_singleton.1 hq ▸ hz
  · simpa using h x y φ c (n p) (hw i₀) (hn p (Finset.mem_singleton_self p))

/-- Source's notion: for as many further points as basepoints, as on the diagram of a knot, a
relative Alexander grading, the difference of the two totals of multiplicities on every class, is
a level for the further points. -/
theorem isLevel_range_of_alexanderDifference {z : Fin D.k → D.Surface}
    (hz : Function.Injective z) {A : D.Generator → ℚ}
    (hA : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (nw nz : Fin D.k → ℤ),
      (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ (nw i)) →
      (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (z i) φ (nz i)) →
      A x - A y = alexanderDifference (fun _ => (0 : Fin 1)) nw nz 0) :
    D.IsLevel (Set.finite_range z).toFinset A := fun x y φ c n hw hn => by
  classical
  have himage : (Set.finite_range z).toFinset = Finset.univ.image z := by ext; simp
  rw [hA x y φ (fun _ => c) (fun i => n (z i)) hw fun i => hn _ (by simp), himage,
    Finset.sum_image fun i _ j _ h => hz h]
  simp [alexanderDifference]

/-- With one basepoint the filtered hat complex of a knot with normalised gradings is a copy of
the hat complex filtered by the second point, where the powers of `U` in the differential are
finitely many. -/
theorem isHatComplex_of_isHolomorphicHatComplex {i₀ : Fin D.k} (hk : ∀ i, i = i₀)
    {p : D.Surface} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : GridConcordance.FilteredComplex}
    (hfin : ∀ x y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
      (Function.support fun m : Fin 1 →₀ ℕ =>
        diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) J
          (x : SymmetricProductSpace D.Surface D.d) y fun φ =>
          (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
              (Set.range ∘ D.upper) φ μ → μ = 1) ∧
            ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
              (Set.range ∘ D.upper) (D.w i₀) φ n ↔ n = m i).Finite)
    (h : GridConcordance.IsHolomorphicHatComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      (D.w i₀) p J K C) :
    IsHatComplex D J {p} C := by
  have : Subsingleton (Fin D.k) := ⟨fun i j => (hk i).trans (hk j).symm⟩
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := D.finite_generator
  obtain ⟨M, A, δ, P, F, hF, e, hM, hA, hd⟩ := h
  refine ⟨e, fun x y m hm => ?_, (isLevel_singleton_iff D hk).2 fun x y φ nw nz hw hz => ?_,
    fun x y => ?_⟩
  · obtain ⟨φ, μ, nw, hμ, hw, rfl⟩ := hm
    rw [hM, hM, hF.relative.1 _ _ φ μ (nw i₀) hμ (hw i₀)]
    simp [maslovDifference, Fintype.sum_subsingleton _ i₀]
  · simpa [hA] using hF.relative.2 x y φ nw nz hw hz
  · rw [hd, hF.differential_eq, Grid.hatDifferential_eq_one i₀]
    exact LinkComplexSanity.constantCoeff_minusDifferential_single SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J hfin _ _

/-- Source's property: equivalent hat complexes have isomorphic homology. -/
theorem nonempty_homologyEquiv_of_areEquivalent {D' : PointedDiagram} {z : Finset D.Surface}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
    {z' : Finset D'.Surface} (h : AreEquivalent D J z D' J' z') :
    Nonempty (differentialHomology (D.hatDifferential J) ≃ₗ[ZMod 2]
      differentialHomology (D'.hatDifferential J')) := by
  obtain ⟨-, -, A, A', -, -, e⟩ := h
  exact (areFilteredHomotopyEquivalent_unfiltered e).nonempty_homologyEquiv

/-- Property: having equivalent hat complexes for generic paths is symmetric, and without points
transitive, as two generic sets of paths of the middle diagram meet. -/
theorem areEquivalentForGenericPaths_symm_trans {D' D'' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} {A : AnalyticData D}
    {A' : AnalyticData D'} {A'' : AnalyticData D''} :
    (AreEquivalentForGenericPaths A z A' z' → AreEquivalentForGenericPaths A' z' A z) ∧
      (AreEquivalentForGenericPaths A ∅ A' ∅ → AreEquivalentForGenericPaths A' ∅ A'' ∅ →
        AreEquivalentForGenericPaths A ∅ A'' ∅) := by
  refine ⟨fun ⟨P, P', hP, hP', he⟩ => ⟨P', P, hP', hP, fun J' J hJ' hJ => ?_⟩, ?_⟩
  · obtain ⟨hv, hv', B, B', hB, hB', e⟩ := he J J' hJ hJ'
    exact ⟨hv', hv, B', B, hB', hB, e.symm⟩
  rintro ⟨P, Q₁, hP, h₁, he⟩ ⟨Q₂, P'', h₂, hP'', he'⟩
  obtain ⟨I, -, -, hI⟩ := A'.exists_generic_near_complexStructure
    (A'.toNearlySymmetricData.holdsForGenericPath_forall (P := fun i : Bool => cond i Q₁ Q₂)
      (Bool.forall_bool.2 ⟨h₂, h₁⟩)) Filter.univ_mem
  exact ⟨P, P'', hP, hP'', fun J J'' hJ hJ'' => (areEquivalent_empty_iff D J).2
    (((areEquivalent_empty_iff D J).1 (he J I hJ (hI true))).trans
      ((areEquivalent_empty_iff D' I).1 (he' I J'' (hI false) hJ'')))⟩

end General

/-! ### Two great circles on the sphere -/

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  SphereMaslov.powerCharted SphereMaslov.power_isManifold SphereMaslov.power_isManifold_real

open SpherePair (plus minus regionMark bigonPoints exists_bigon_class
  plus_ne_minus generator_cases grade grade_plus grade_minus pairComplex pairEquiv arrowComplex)

/-- Value: the relative degree is the difference of `0` at `1` and `-1` at `-1`, and nothing
else. -/
theorem hasDegreeDifference_iff (x y : SpherePair.diagram.Generator) (m : ℤ) :
    SpherePair.diagram.HasDegreeDifference x y m ↔ grade x - grade y = m := by
  constructor
  · rintro ⟨φ, μ, nw, hμ, hw, rfl⟩
    exact (SpherePair.maslovDifference_eq hμ hw).symm
  · rintro rfl
    obtain ⟨φ, μ, nw, hμ, hw⟩ := SpherePair.exists_class x y
    exact ⟨φ, μ, nw, hμ, hw, (SpherePair.maslovDifference_eq hμ hw).symm⟩

/-- Values: `1` lies one degree above `-1`, and `-1` not one degree above `1`. -/
theorem hasDegreeDifference_values :
    SpherePair.diagram.HasDegreeDifference plus minus 1 ∧
      ¬ SpherePair.diagram.HasDegreeDifference minus plus 1 := by
  simp only [hasDegreeDifference_iff, grade_plus, grade_minus]
  decide

/-- Values: a point in each free bigon filters, and a point in one of them alone does not. -/
theorem vanishesOnPeriodic_values :
    SpherePair.diagram.VanishesOnPeriodic bigonPoints ∧
      ¬ SpherePair.diagram.VanishesOnPeriodic {regionMark 1} :=
  ⟨SpherePair.vanishesOnPeriodic_bigonPoints, SpherePair.not_vanishesOnPeriodic_singleton⟩

/-- Value: the levels for a point in each free bigon are those with difference one. -/
theorem isLevel_bigonPoints_iff (A : SpherePair.diagram.Generator → ℤ) :
    SpherePair.diagram.IsLevel bigonPoints A ↔ A plus - A minus = 1 := by
  refine ⟨SpherePair.sub_eq_one_of_isLevel, fun h x y φ c n hw hn => ?_⟩
  rw [Int.cast_id, SpherePair.multiplicity_sub_eq hw hn]
  rcases generator_cases x with rfl | rfl <;> rcases generator_cases y with rfl | rfl <;>
    simp only [grade_plus, grade_minus] <;> omega

/-- Every class of the sphere pair has the total at the two bigons exceed that at the two
basepoints by the difference of the gradings. -/
theorem sum_sub_sum_eq {x y : SpherePair.diagram.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ SpherePair.diagram.lower))
      (torus (Set.range ∘ SpherePair.diagram.upper))
      (x : SymmetricProductSpace SpherePair.diagram.Surface SpherePair.diagram.d) y}
    {nw : Fin SpherePair.diagram.k → ℤ} {n : SpherePair.diagram.Surface → ℤ}
    (hw : ∀ i, IsClassMultiplicity (Set.range ∘ SpherePair.diagram.lower)
      (Set.range ∘ SpherePair.diagram.upper) (SpherePair.diagram.w i) φ (nw i))
    (hn : ∀ p ∈ bigonPoints, IsClassMultiplicity (Set.range ∘ SpherePair.diagram.lower)
      (Set.range ∘ SpherePair.diagram.upper) p φ (n p)) :
    ∑ p ∈ bigonPoints, n p - ∑ i, nw i = grade x - grade y := by
  classical
  obtain ⟨t, hd, -, hm⟩ := SpherePair.exists_turns x y φ
  have h0 : nw (0 : Fin 2) = t 0 := hm 0 _ (hw (0 : Fin 2))
  have h3 : nw (1 : Fin 2) = t 3 := hm 3 _ (hw (1 : Fin 2))
  have hs : ∑ i, nw i = t 0 + t 3 :=
    (Fin.sum_univ_two (f := fun i : Fin 2 => nw i)).trans (by rw [← h0, ← h3])
  have hmem : ∀ p : OnePoint ℂ, p = regionMark 1 ∨ p = regionMark 2 → p ∈ bigonPoints :=
    fun p hp => show p ∈ ({regionMark 1, regionMark 2} : Finset (OnePoint ℂ)) by simpa using hp
  have h1 : n (regionMark 1) = t 1 := hm 1 _ (hn _ (hmem _ (Or.inl rfl)))
  have h2 : n (regionMark 2) = t 2 := hm 2 _ (hn _ (hmem _ (Or.inr rfl)))
  have hsum : ∑ p ∈ bigonPoints, n p = t 1 + t 2 :=
    (Finset.sum_pair (f := n) SpherePair.regionMark_one_ne_two).trans (by rw [h1, h2])
  omega

/-- Source's notion: on this diagram of the unknot with two pairs of basepoints levels are exactly
the relative Alexander gradings, tested on all classes, also those with different multiplicities
at the two basepoints. -/
theorem isLevel_bigonPoints_iff_forall_class (A : SpherePair.diagram.Generator → ℤ) :
    SpherePair.diagram.IsLevel bigonPoints A ↔
      ∀ (x y : SpherePair.diagram.Generator)
        (φ : WhitneyClass (torus (Set.range ∘ SpherePair.diagram.lower))
          (torus (Set.range ∘ SpherePair.diagram.upper))
          (x : SymmetricProductSpace SpherePair.diagram.Surface SpherePair.diagram.d) y)
        (nw : Fin SpherePair.diagram.k → ℤ) (n : SpherePair.diagram.Surface → ℤ),
        (∀ i, IsClassMultiplicity (Set.range ∘ SpherePair.diagram.lower)
          (Set.range ∘ SpherePair.diagram.upper) (SpherePair.diagram.w i) φ (nw i)) →
        (∀ p ∈ bigonPoints, IsClassMultiplicity (Set.range ∘ SpherePair.diagram.lower)
          (Set.range ∘ SpherePair.diagram.upper) p φ (n p)) →
        A x - A y = ∑ p ∈ bigonPoints, n p - ∑ i, nw i := by
  constructor
  · intro h x y φ nw n hw hn
    have h1 := (isLevel_bigonPoints_iff A).1 h
    rw [sum_sub_sum_eq hw hn]
    rcases generator_cases x with rfl | rfl <;> rcases generator_cases y with rfl | rfl <;>
      simp only [grade_plus, grade_minus] <;> omega
  · intro h x y φ c n hw hn
    rw [h x y φ (fun _ => c) n hw hn, Int.cast_id, SpherePair.multiplicity_sub_eq hw hn,
      sum_sub_sum_eq hw hn]

/-- Value: levels for no points are equal on the two generators. -/
theorem isLevel_empty_iff (A : SpherePair.diagram.Generator → ℤ) :
    SpherePair.diagram.IsLevel ∅ A ↔ A plus = A minus := by
  constructor
  · intro h
    obtain ⟨φ, -, hn⟩ := exists_bigon_class SpherePair.curves_eq.1 SpherePair.curves_eq.2 1
      (p := pt 1) (q := pt (-1)) (by simp [corner]) (by simp [corner])
    have e : ∀ i : Fin 2, (if (![0, 3] i : Fin 4) = 1 then (1 : ℤ) else 0) = 0 := by
      intro i; fin_cases i <;> rfl
    exact sub_eq_zero.1 ((h plus minus φ 0 (fun _ => 0) (fun i => e i ▸ hn (![0, 3] i))
      (by simp)).trans (by simp))
  · intro h x y φ c n hw hn
    rcases generator_cases x with rfl | rfl <;> rcases generator_cases y with rfl | rfl <;>
      simp [h]

/-- Non-example: a point in one of the free bigons has no levels. -/
theorem not_isLevel_singleton (A : SpherePair.diagram.Generator → ℤ) :
    ¬ SpherePair.diagram.IsLevel {regionMark 1} A := by
  intro h
  have key : ∀ i : Fin 4, i = 1 ∨ i = 2 → A plus - A minus = if (1 : Fin 4) = i then 1 else 0 := by
    intro i hi
    have hc : corner i = 1 := by rcases hi with rfl | rfl <;> rfl
    obtain ⟨φ, -, hn⟩ := exists_bigon_class SpherePair.curves_eq.1 SpherePair.curves_eq.2 i
      (p := pt 1) (q := pt (-1)) (by rw [hc]) (by rw [hc])
    refine (h plus minus φ 0 (fun _ => if (1 : Fin 4) = i then 1 else 0) (fun j => ?_)
      (fun p hp => ?_)).trans ((congrArg Int.cast (Finset.sum_singleton _ _)).trans (by simp))
    · have e : ∀ j : Fin 2, (if (![0, 3] j : Fin 4) = i then (1 : ℤ) else 0) = 0 := by
        intro j; rcases hi with rfl | rfl <;> fin_cases j <;> rfl
      exact e j ▸ hn (![0, 3] j)
    · obtain rfl := Finset.mem_singleton.1 hp
      exact hn 1
  have h1 := key 1 (Or.inl rfl)
  have h2 := key 2 (Or.inr rfl)
  rw [if_pos rfl] at h1
  rw [if_neg (by decide)] at h2
  omega

/-- Value: for the complex structure the two disks from `1` to `-1` cancel. -/
theorem hatDifferential_spherePair :
    SpherePair.diagram.hatDifferential
      (complexStructurePath (SymmetricProductSpace SpherePair.diagram.Surface
        SpherePair.diagram.d)) = 0 :=
  SpherePair.hatDifferential_eq_zero

variable (J : ℝ → ∀ x : SymmetricProductSpace SpherePair.diagram.Surface SpherePair.diagram.d,
  TangentSpace 𝓘(ℝ, Fin SpherePair.diagram.d → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin SpherePair.diagram.d → ℂ) x)

/-- Only the entry from `1` to `-1` can be non-zero. -/
theorem eq_of_mem_support {x y : SpherePair.diagram.Generator}
    (hy : y ∈ (SpherePair.diagram.hatDifferential J (Finsupp.single x 1)).support) :
    x = plus ∧ y = minus := by
  have h := (hasDegreeDifference_iff x y 1).1 (hasDegreeDifference_of_mem_support _ J hy)
  rcases generator_cases x with rfl | rfl <;> rcases generator_cases y with rfl | rfl <;>
    simp only [grade_plus, grade_minus] at h <;> first | exact ⟨rfl, rfl⟩ | omega

/-- For every path the sphere pair has a relatively graded complex, for levels that do not rise
from `1` to `-1`. -/
theorem isRelativelyGradedComplex_spherePair {A : SpherePair.diagram.Generator → ℤ}
    (hA : A minus ≤ A plus) :
    IsRelativelyGradedComplex (SpherePair.diagram.hatDifferential J)
      SpherePair.diagram.HasDegreeDifference A where
  d_comp_d := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨z, hz, hzy⟩ := FilteredEquivalenceSanity.exists_mem_support_of_mem_support_apply
      (SpherePair.diagram.hatDifferential J) _ hy
    exact plus_ne_minus ((eq_of_mem_support J hzy).1.symm.trans (eq_of_mem_support J hz).2)
  exists_grading := exists_grading_of_laws (fun x => (hasDegreeDifference_iff x x 0).2 (sub_self _))
    (fun x y m h => by rw [hasDegreeDifference_iff] at *; omega)
    fun x y z m n h h' => by rw [hasDegreeDifference_iff] at *; omega
  deg_of_mem_support x y hy := hasDegreeDifference_of_mem_support _ J hy
  level_le_of_mem_support x y hy := by
    obtain ⟨rfl, rfl⟩ := eq_of_mem_support J hy
    exact hA
  exists_level_le := by
    have := SpherePair.diagram.finite_generator
    exact (Set.finite_range A).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩

/-- Example: the sphere pair filtered by its two bigons is equivalent to itself. -/
theorem areEquivalent_spherePair :
    AreEquivalent SpherePair.diagram J bigonPoints SpherePair.diagram J bigonPoints := by
  have hl : SpherePair.diagram.IsLevel bigonPoints grade :=
    (isLevel_bigonPoints_iff _).2 (by rw [grade_plus, grade_minus]; rfl)
  exact ⟨SpherePair.vanishesOnPeriodic_bigonPoints, SpherePair.vanishesOnPeriodic_bigonPoints,
    grade, grade, hl, hl, AreFilteredHomotopyEquivalent.refl
      (isRelativelyGradedComplex_spherePair J (by rw [grade_plus, grade_minus]; decide))⟩

/-- Example: the sphere pair without filtering points is equivalent to itself. -/
theorem areEquivalent_spherePair_empty :
    AreEquivalent SpherePair.diagram J ∅ SpherePair.diagram J ∅ :=
  (areEquivalent_empty_iff SpherePair.diagram J).2
    (AreFilteredHomotopyEquivalent.refl (isRelativelyGradedComplex_spherePair J le_rfl))

/-- Non-example: the complex without points is not equivalent to itself with points of which one
is on a circle, although at such a point no multiplicity constrains the levels. -/
theorem not_areEquivalent_empty_of_mem_circle {p : SpherePair.diagram.Surface}
    {z : Finset SpherePair.diagram.Surface} (hz : p ∈ z)
    (hp : p ∈ Manifold3.circleSet SpherePair.diagram.lower ∪
      Manifold3.circleSet SpherePair.diagram.upper) :
    ¬ AreEquivalent SpherePair.diagram J ∅ SpherePair.diagram J z := fun h =>
  not_vanishesOnPeriodic_of_mem _ hz hp h.2.1

/-- Non-example: the filtration is seen. -/
theorem not_areEquivalent_bigonPoints_empty :
    ¬ AreEquivalent SpherePair.diagram
      (complexStructurePath (SymmetricProductSpace SpherePair.diagram.Surface
        SpherePair.diagram.d)) bigonPoints SpherePair.diagram
      (complexStructurePath (SymmetricProductSpace SpherePair.diagram.Surface
        SpherePair.diagram.d)) ∅ :=
  SpherePair.not_areEquivalent_bigonPoints_empty

/-- Non-example: a set without levels has no partner. -/
theorem not_areEquivalent_singleton_empty
    (J' : ℝ → ∀ x : SymmetricProductSpace SpherePair.diagram.Surface SpherePair.diagram.d,
      TangentSpace 𝓘(ℝ, Fin SpherePair.diagram.d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin SpherePair.diagram.d → ℂ) x) :
    ¬ AreEquivalent SpherePair.diagram J {regionMark 1} SpherePair.diagram J' ∅ := fun h => by
  obtain ⟨-, -, A, -, hA, -⟩ := h
  exact not_isLevel_singleton A hA

/-- Example: this complex is the hat complex of the sphere pair filtered by the two bigons. -/
theorem isHatComplex_pairComplex :
    IsHatComplex SpherePair.diagram
      (complexStructurePath (SymmetricProductSpace SpherePair.diagram.Surface
        SpherePair.diagram.d)) bigonPoints pairComplex := by
  refine ⟨pairEquiv, fun i j m h => ?_, (isLevel_bigonPoints_iff _).2 ?_, fun i j => ?_⟩
  · rw [hasDegreeDifference_iff] at h
    have hg : ∀ i : Fin 2, grade (pairEquiv i) = -(i : ℤ) := by
      intro i
      fin_cases i
      · exact grade_plus
      · exact grade_minus
    rw [hg, hg] at h
    exact h
  · show -((pairEquiv.symm plus : Fin 2) : ℤ) - -((pairEquiv.symm minus : Fin 2) : ℤ) = 1
    rw [show pairEquiv.symm plus = (0 : Fin 2) from pairEquiv.symm_apply_eq.2 rfl,
      show pairEquiv.symm minus = (1 : Fin 2) from pairEquiv.symm_apply_eq.2 rfl]
    simp
  · rw [hatDifferential_spherePair]
    simp

/-- Value: the copies of the hat complex of the sphere pair are the complexes on two generators
without differential in bidegrees `(m, a)` and `(m - 1, a - 1)`: nothing is free but one shift of
each grading, which a normalisation removes. -/
theorem isHatComplex_spherePair_iff (C : GridConcordance.FilteredComplex) :
    IsHatComplex SpherePair.diagram
      (complexStructurePath (SymmetricProductSpace SpherePair.diagram.Surface
        SpherePair.diagram.d)) bigonPoints C ↔
      C.d = 0 ∧ ∃ (e : Fin 2 ≃ C.Generator) (m a : ℤ),
        ∀ i, C.maslov (e i) = m - (i : ℤ) ∧ C.level (e i) = a - (i : ℤ) := by
  have hg : ∀ i : Fin 2, grade (pairEquiv i) = -(i : ℤ) := by
    intro i; fin_cases i
    exacts [grade_plus, grade_minus]
  constructor
  · rintro ⟨e, hM, hA, hd⟩
    refine ⟨Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
      (hd x y).trans (by rw [hatDifferential_spherePair]; rfl)),
      pairEquiv.trans e.symm, C.maslov (e.symm plus), C.level (e.symm plus), fun i => ?_⟩
    have h1 := hM (e.symm plus) (e.symm minus) 1
      (by simpa using hasDegreeDifference_values.1)
    have h2 := (isLevel_bigonPoints_iff _).1 hA
    have h0 : C.maslov (e.symm plus) - C.maslov (e.symm minus) = 1 := h1
    simp only [Function.comp_apply] at h2
    fin_cases i
    · exact ⟨(sub_zero _).symm, (sub_zero _).symm⟩
    · refine ⟨?_, ?_⟩
      · show C.maslov (e.symm minus) = _
        simp; omega
      · show C.level (e.symm minus) = _
        simp; omega
  · rintro ⟨hd, e, m, a, h⟩
    refine ⟨e.symm.trans pairEquiv, fun x y k hk => ?_, (isLevel_bigonPoints_iff _).2 ?_,
      fun x y => ?_⟩
    · rw [hasDegreeDifference_iff] at hk
      simp only [Equiv.trans_apply, hg] at hk
      have hx := (h (e.symm x)).1
      have hy := (h (e.symm y)).1
      rw [e.apply_symm_apply] at hx hy
      omega
    · have hplus : pairEquiv.symm plus = (0 : Fin 2) := pairEquiv.symm_apply_eq.2 rfl
      have hminus : pairEquiv.symm minus = (1 : Fin 2) := pairEquiv.symm_apply_eq.2 rfl
      simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_symm, hplus, hminus,
        (h 0).2, (h 1).2]
      simp
    · rw [hd, hatDifferential_spherePair]
      simp

/-- Non-example: it is not the hat complex without filtering points. -/
theorem not_isHatComplex_pairComplex_empty :
    ¬ IsHatComplex SpherePair.diagram J ∅ pairComplex := by
  rintro ⟨e, -, h, -⟩
  have h0 := (isLevel_empty_iff _).1 h
  simp only [Function.comp_apply] at h0
  have hne : (e.symm plus : Fin 2) ≠ e.symm minus := fun he =>
    plus_ne_minus (e.symm.injective he)
  generalize (e.symm plus : Fin 2) = a at h0 hne
  generalize (e.symm minus : Fin 2) = b at h0 hne
  fin_cases a <;> fin_cases b <;> simp at h0 hne

/-- Non-example: an arrow of degree one is not the hat complex without filtering points, whose
differential is zero. -/
theorem not_isHatComplex_arrowComplex :
    ¬ IsHatComplex SpherePair.diagram
      (complexStructurePath (SymmetricProductSpace SpherePair.diagram.Surface
        SpherePair.diagram.d)) ∅ arrowComplex := by
  rintro ⟨e, -, -, h⟩
  have h1 := h (0 : Fin 2) (1 : Fin 2)
  rw [hatDifferential_spherePair] at h1
  simp at h1

end Sphere

/-! ### The torus -/

section Torus

open DiagramSanity TorusCircles TorusCross
open SpherePair (plus minus generator_cases plus_ne_minus pairEquiv)

/-- Between a meridian and a longitude every class has index zero, and multiplicity zero off
them. -/
theorem index_and_multiplicity_eq_zero {A B : Fin 1 → Set AngleTorus} {c₁ c₂ : Circle}
    {w : AngleTorus} (hA : A = TorusModel.meridian c₂) (hB : B = TorusModel.longitude c₁)
    (h1 : w.1 ≠ c₁) (h2 : w.2 ≠ c₂) {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus A ∩ torus B) (hy : y ∈ torus A ∩ torus B)
    (φ : WhitneyClass (torus A) (torus B) x y) :
    (∀ μ, IsMaslovIndex A B φ μ ↔ μ = 0) ∧ ∀ n, IsClassMultiplicity A B w φ n → n = 0 := by
  obtain ⟨b₁, rfl⟩ : ∃ b, Circle.exp b = c₁ := ⟨_, Circle.exp_arg c₁⟩
  obtain ⟨b₂, rfl⟩ : ∃ b, Circle.exp b = c₂ := ⟨_, Circle.exp_arg c₂⟩
  subst hA hB
  exact ⟨TorusModel.isMaslovIndex_iff hx hy φ,
    fun n hn => LinkComplexSanity.eq_zero_of_hasClassMultiplicity_angleTorus ⟨h2, h1⟩ hn⟩

/-- The circles of the diagram of `S³` are the meridian and the longitude of angle `0`. -/
theorem threeSphere_curves :
    Set.range ∘ threeSphere.lower = TorusModel.meridian (Circle.exp 0) ∧
      Set.range ∘ threeSphere.upper = TorusModel.longitude (Circle.exp 0) := by
  rw [Circle.exp_zero]
  exact ⟨funext fun _ => Set.ext fun _ => mem_range_meridianCurve (i := 0),
    funext fun _ => Set.ext fun _ => mem_range_longitudeCurve (i := 0)⟩

/-- Value: the diagram of `S³` has one generator, of degree zero over itself and no other. -/
theorem threeSphere_degree :
    (∀ x y : threeSphere.Generator, x = y) ∧
      ∀ x y m, threeSphere.HasDegreeDifference x y m ↔ m = 0 := by
  obtain ⟨hsub, hcard⟩ := Nat.card_eq_one_iff_unique.1 card_generator_threeSphere
  have key := @index_and_multiplicity_eq_zero _ _ (Circle.exp 0) (Circle.exp 0)
    (AngleTorus.mk (-1) (-1))
    threeSphere_curves.1 threeSphere_curves.2
    (by rw [Circle.exp_zero]; exact neg_one_ne_one) (by rw [Circle.exp_zero]; exact neg_one_ne_one)
  refine ⟨fun x y => Subsingleton.elim x y, fun x y m => ?_⟩
  constructor
  · rintro ⟨φ, μ, nw, hμ, hw, rfl⟩
    obtain ⟨hi, hm⟩ := key x.2 y.2 φ
    show μ - 2 * ∑ i : Fin 1, nw i = 0
    rw [Fin.sum_univ_one, (hi μ).1 hμ, hm _ (hw (0 : Fin 1))]
    rfl
  · rintro rfl
    obtain rfl := Subsingleton.elim x y
    refine ⟨Quot.mk _ ⟨ContinuousMap.const _ x.1, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩, 0, fun _ => 0,
      ((key x.2 x.2 _).1 0).2 rfl, fun i => ?_,
      by simp [maslovDifference]⟩
    refine ⟨ContinuousMap.const _ x.1, _, rfl, ∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro r hr k hk
    obtain ⟨s, hs, he⟩ := x.2.1
    have hext : diskExtension (ContinuousMap.const _ x.1) z = x.1 := by
      unfold diskExtension
      split_ifs
      rfl
    obtain rfl := TorusModel.mk_injective ((hr.trans hext).trans he.symm)
    have h := hs k
    rw [hk] at h
    exact threeSphere.w_notMem i (Or.inl (Set.mem_iUnion.2 ⟨k, h⟩))

/-- Value: for every path the differential of the diagram of `S³` is zero. -/
theorem hatDifferential_threeSphere
    (J : ℝ → ∀ x : SymmetricProductSpace threeSphere.Surface threeSphere.d,
      TangentSpace 𝓘(ℝ, Fin threeSphere.d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin threeSphere.d → ℂ) x) :
    threeSphere.hatDifferential J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun y hy => ?_)
  exact one_ne_zero ((threeSphere_degree.2 x y 1).1 (hasDegreeDifference_of_mem_support _ J hy))

/-- Value: for every path the differential of a meridian and a longitude is zero: the constant disc
at the crossing has index zero. -/
theorem hatDifferential_cliffordDiagram
    (J : ℝ → ∀ x : SymmetricProductSpace CliffordDiagram.diagram.Surface
        CliffordDiagram.diagram.d,
      TangentSpace 𝓘(ℝ, Fin CliffordDiagram.diagram.d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin CliffordDiagram.diagram.d → ℂ) x) :
    CliffordDiagram.diagram.hatDifferential J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun y hy => ?_)
  exact one_ne_zero (CliffordDiagram.eq_zero_of_hasDegreeDifference
    (hasDegreeDifference_of_mem_support _ J hy))

/-- Example: for generic paths the diagram of `S³` is equivalent to itself. -/
theorem areEquivalentForGenericPaths_threeSphere :
    AreEquivalentForGenericPaths threeSphereData ∅ threeSphereData ∅ := by
  refine ⟨threeSphereData.IsPath, threeSphereData.IsPath, (holdsForGenericPath_trivial _).1,
    (holdsForGenericPath_trivial _).1, fun J J' _ _ => ?_⟩
  have e : threeSphere.hatDifferential J' = threeSphere.hatDifferential J := by
    rw [hatDifferential_threeSphere, hatDifferential_threeSphere]
  have hc : IsRelativelyGradedComplex (threeSphere.hatDifferential J)
      threeSphere.HasDegreeDifference fun _ => (0 : ℤ) := by
    refine ⟨by rw [hatDifferential_threeSphere, LinearMap.zero_comp],
      exists_grading_of_laws (fun x => (threeSphere_degree.2 x x 0).2 rfl) (fun x y m h => ?_)
        (fun x y z m n h h' => ?_), fun x y hy => ?_, fun x y hy => ?_, 0, fun _ => le_rfl⟩
    · rw [threeSphere_degree.2] at *; omega
    · rw [threeSphere_degree.2] at *; omega
    all_goals simp [hatDifferential_threeSphere] at hy
  have h := (areEquivalent_empty_iff threeSphere J).2 (AreFilteredHomotopyEquivalent.refl hc)
  simp only [AreEquivalent, e] at h ⊢
  exact h

/-- The sphere pair is not chain homotopy equivalent to one generator without differential,
whatever the paths. -/
theorem not_areEquivalent_of_card_eq_one
    (J : ℝ → ∀ x : SymmetricProductSpace SpherePair.diagram.Surface SpherePair.diagram.d,
      TangentSpace 𝓘(ℝ, Fin SpherePair.diagram.d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin SpherePair.diagram.d → ℂ) x)
    (D : PointedDiagram)
    (J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (hd' : D.hatDifferential J' = 0) (hone : Nat.card D.Generator = 1)
    (z : Finset SpherePair.diagram.Surface) (z' : Finset D.Surface) :
    ¬ AreEquivalent SpherePair.diagram J z D J' z' := by
  intro h
  obtain ⟨-, -, A, A', -, -, he⟩ := h
  have hu := areFilteredHomotopyEquivalent_unfiltered he
  obtain ⟨-, -, f, g, k, k', R, hf, hg, hR, -, -, hfd, hgd, hgf, hfg⟩ := hu
  have : Finite SpherePair.diagram.Generator := Finite.of_equiv _ pairEquiv
  have : Finite D.Generator := Nat.finite_of_card_ne_zero (hone.trans_ne one_ne_zero)
  by_cases hd : SpherePair.diagram.hatDifferential J = 0
  · have hcard := FilteredEquivalenceSanity.card_eq_of_equivalent
      (hd ▸ hd' ▸ areFilteredHomotopyEquivalent_unfiltered he)
    rw [Nat.card_congr pairEquiv.symm, hone] at hcard
    simp at hcard
  obtain ⟨e⟩ : Nonempty D.Generator := (Nat.card_eq_one_iff_unique.1 hone).2
  have h1 : f (g (Finsupp.single e 1)) = Finsupp.single e 1 := by
    have := LinearMap.congr_fun hfg (Finsupp.single e 1)
    rw [hd'] at this
    exact sub_eq_zero.1 (by simpa using this.symm)
  have h2 : SpherePair.diagram.hatDifferential J (g (Finsupp.single e 1)) = 0 := by
    have := LinearMap.congr_fun hgd (Finsupp.single e 1)
    rw [hd'] at this
    simpa using this.symm
  -- a cycle of the sphere pair is a multiple of `-1`, which is then a boundary
  obtain ⟨v, hv⟩ : ∃ v, SpherePair.diagram.hatDifferential J v = g (Finsupp.single e 1) := by
    classical
    have hplus : (Finsupp.single minus (1 : ZMod 2)) =
        SpherePair.diagram.hatDifferential J (Finsupp.single plus 1) := by
      by_contra hne
      refine hd (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_)
      refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun y hy => ?_)
      obtain ⟨rfl, rfl⟩ := eq_of_mem_support J hy
      refine hne (Finsupp.ext fun y => ?_)
      rcases generator_cases y with rfl | rfl
      · rw [Finsupp.single_eq_of_ne plus_ne_minus, Finsupp.notMem_support_iff.1 fun hp =>
          plus_ne_minus (eq_of_mem_support J hp).2]
      · rw [Finsupp.single_eq_same]
        exact (Fin.eq_one_of_ne_zero _ (Finsupp.mem_support_iff.1 hy)).symm
    generalize hv : g (Finsupp.single e 1) = v at h2
    refine ⟨Finsupp.single plus (v minus), ?_⟩
    have hm : SpherePair.diagram.hatDifferential J (Finsupp.single minus 1) = 0 :=
      Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun y hy =>
        plus_ne_minus (eq_of_mem_support J hy).1.symm)
    have hsum : v = v plus • Finsupp.single plus 1 + v minus • Finsupp.single minus 1 := by
      refine Finsupp.ext fun y => ?_
      rcases generator_cases y with rfl | rfl <;>
        simp [Finsupp.single_eq_of_ne plus_ne_minus, Finsupp.single_eq_of_ne plus_ne_minus.symm]
    have hp0 : v plus = 0 := by
      have h3 := h2
      rw [hsum, map_add, map_smul, map_smul, hm, smul_zero, add_zero, ← hplus] at h3
      simpa using DFunLike.congr_fun h3 minus
    rw [← mul_one (v minus), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, ← hplus]
    conv_rhs => rw [hsum, hp0, zero_smul, zero_add]
  have h3 := LinearMap.congr_fun hfd v
  rw [hd'] at h3
  simp only [LinearMap.comp_apply, hv, h1, LinearMap.zero_apply] at h3
  simp at h3

/-- Non-example: for generic paths the sphere pair is not equivalent to the diagram of `S³`. -/
theorem not_areEquivalentForGenericPaths_spherePair_threeSphere :
    ¬ AreEquivalentForGenericPaths SpherePair.data ∅ threeSphereData ∅ := by
  rintro ⟨P, P', hP, hP', h⟩
  refine (holdsForGenericPath_trivial SpherePair.data.toNearlySymmetricData).2
    (holdsForGenericPath_mono _ (fun J _ hJ => ?_) hP)
  exact (holdsForGenericPath_trivial threeSphereData.toNearlySymmetricData).2
    (holdsForGenericPath_mono _ (fun J' _ hJ' =>
      not_areEquivalent_of_card_eq_one J _ J' (hatDifferential_threeSphere J')
        card_generator_threeSphere ∅ ∅ (h J J' hJ hJ')) hP')

/-- Non-example: points that do not filter give no equivalence between two different complexes. -/
theorem not_areEquivalent_singleton_cross
    (J : ℝ → ∀ x : SymmetricProductSpace SpherePair.diagram.Surface SpherePair.diagram.d,
      TangentSpace 𝓘(ℝ, Fin SpherePair.diagram.d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin SpherePair.diagram.d → ℂ) x)
    {a : ℝ} (ha : Circle.exp a ≠ 1)
    (J' : ℝ → ∀ x : SymmetricProductSpace (GenusOneDiagrams.crossDiagram a ha).Surface
        (GenusOneDiagrams.crossDiagram a ha).d,
      TangentSpace 𝓘(ℝ, Fin (GenusOneDiagrams.crossDiagram a ha).d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (GenusOneDiagrams.crossDiagram a ha).d → ℂ) x) :
    ¬ AreEquivalent SpherePair.diagram J {SpherePair.regionMark 1}
      (GenusOneDiagrams.crossDiagram a ha) J' {AngleTorus.mk 1 (Circle.exp π)} := by
  set D := GenusOneDiagrams.crossDiagram a ha
  have hA : Set.range ∘ D.lower = TorusModel.meridian (Circle.exp π) :=
    funext fun _ => Set.ext fun _ => mem_range_meridianCurve (i := 0)
  have hB : Set.range ∘ D.upper = TorusModel.longitude (Circle.exp a) :=
    funext fun _ => Set.ext fun _ => mem_range_longitudeCurve (i := 0)
  have hone : Nat.card D.Generator = 1 := by
    refine card_eq _ _ (Set.ncard_eq_one.2 ⟨AngleTorus.mk (Circle.exp a) (Circle.exp π), ?_⟩)
    ext q
    rw [hA, hB]
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩
  refine not_areEquivalent_of_card_eq_one J D J' ?_ hone _ _
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun y hy => ?_)
  obtain ⟨φ, μ, nw, hμ, hw, h⟩ := hasDegreeDifference_of_mem_support D J' hy
  obtain ⟨hi, hm⟩ := index_and_multiplicity_eq_zero (w := AngleTorus.mk 1 (Circle.exp (-(π / 2))))
    hA hB (fun e => ha e.symm) (fun e => by
      have e' := congrArg (fun u : Circle => (u : ℂ).im) e
      simp [AngleTorus.mk, Circle.coe_exp] at e') x.2 y.2 φ
  have hs : ∑ i, nw i = 0 := (Fin.sum_univ_one (f := fun i : Fin 1 => nw i)).trans (hm _ (hw 0))
  rw [maslovDifference, hs, (hi μ).1 hμ] at h
  exact one_ne_zero h

/-- Non-example: for generic paths a set without levels has no partner. -/
theorem not_areEquivalentForGenericPaths_singleton_empty :
    ¬ AreEquivalentForGenericPaths SpherePair.data {SpherePair.regionMark 1} SpherePair.data ∅ := by
  rintro ⟨P, P', hP, hP', h⟩
  refine (holdsForGenericPath_trivial SpherePair.data.toNearlySymmetricData).2
    (holdsForGenericPath_mono _ (fun J _ hJ => ?_) hP)
  exact (holdsForGenericPath_trivial SpherePair.data.toNearlySymmetricData).2
    (holdsForGenericPath_mono _ (fun J' _ hJ' =>
      not_areEquivalent_singleton_empty J J' (h J J' hJ hJ')) hP')

end Torus

/-! ### One free bigon on the torus -/

/-- Value: with the basepoint in one bigon the other one is counted, so the differential of the
complex structure sends the angle `0` to the angle `π` with coefficient one. -/
theorem hatDifferential_sineBigon :
    SineBigon.diagram.hatDifferential
      (complexStructurePath (SymmetricProductSpace SineBigon.diagram.Surface SineBigon.diagram.d))
      (Finsupp.single SineBigon.startGenerator 1) SineBigon.finishGenerator = 1 :=
  SineBigon.hatDifferential_startGenerator_finishGenerator

/-- Some diagram has a coefficient one for its complex structure. -/
theorem exists_hatDifferential_apply_eq_one :
    ∃ (D : PointedDiagram) (x y : D.Generator),
      D.hatDifferential (complexStructurePath (SymmetricProductSpace D.Surface D.d))
        (Finsupp.single x 1) y = 1 :=
  ⟨SineBigon.diagram, SineBigon.startGenerator, SineBigon.finishGenerator,
    hatDifferential_sineBigon⟩

/-! ### The trefoil -/

section Trefoil

open FurtherTheory

/-- Value: on the genus one diagram of the trefoil, for a generic path, the differential sends the
middle crossing to the last one; the other bigon holds the basepoint. -/
theorem holdsForGenericPath_hatDifferential_trefoil (A : AnalyticData TrefoilDiagram.diagram) :
    A.HoldsForGenericPath fun J => ∀ i j : Fin 3,
      TrefoilDiagram.diagram.hatDifferential J (Finsupp.single (TrefoilDiagram.gen i) 1)
        (TrefoilDiagram.gen j) = if i = 1 ∧ j = 2 then 1 else 0 := by
  refine DiagramSanity.holdsForGenericPath_mono A.toNearlySymmetricData (fun J _ hJ i j => ?_)
    (TrefoilDiagram.holdsForGenericPath_odd_lensClass (mem_connectedComponentIn
      (TrefoilDiagram.mem_offCurves_of_mem_markedPoints (Or.inl rfl))) A)
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ TrefoilDiagram.diagram.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ TrefoilDiagram.diagram.upper)) :=
    TrefoilDiagram.diagram.finite_generator
  refine (HatDifferential.single_apply (TrefoilDiagram.gen i) (TrefoilDiagram.gen j)).trans ?_
  have := TrefoilDiagram.subsingleton_whitneyClass i j
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    refine (finsum_eq_single _ TrefoilDiagram.freeClass
      fun ψ hψ => absurd (Subsingleton.elim ψ _) hψ).trans ?_
    rw [if_pos ⟨(TrefoilDiagram.isMaslovIndex_iff _ 1).2 rfl,
      fun μ h => (TrefoilDiagram.isMaslovIndex_iff _ μ).1 h, fun _ n =>
        (TrefoilDiagram.multiplicity_wPoint_iff _ n).trans (by simp)⟩]
    exact (ZMod.natCast_mod _ 2).symm.trans
      ((congrArg (fun m : ℕ => (m : ZMod 2)) (Nat.odd_iff.1 hJ.2)).trans Nat.cast_one)
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
    rintro ⟨hμ, -, hw⟩
    have h1 := (TrefoilDiagram.isMaslovIndex_iff φ 1).1 hμ
    have h2 := (TrefoilDiagram.multiplicity_wPoint_iff φ 0).1 ((hw 0 0).2 rfl)
    revert h h1 h2
    fin_cases i <;> fin_cases j <;> simp [TrefoilDiagram.height]

end Trefoil

end HatComplexSanity
end FloerAnalysis
