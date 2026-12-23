/-
Tests of the top generators over the integers and of the coefficients of the maps with them.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.FloerApplications.ContactIndependence.TriangleOrientation.Sanity
import Canon.Lemmas.FloerTheory.StripExamples.PointTransverse
import Canon.Models.FloerApplications.TopGenerator.LensSpace
import Canon.Models.FurtherNotions.GenusOneTriangles.FingerSigns
import Canon.FloerApplications.ContactIndependence.OrientationTransport.Sanity
import Canon.FloerAnalysis.Naturality.TopGenerator.Sanity
import Canon.FloerAnalysis.Naturality.TriangleStep.Sanity
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.FloerApplications.ContactIndependence.DifferentialSquare
import Canon.Lemmas.FloerApplications.ContactIndependence.ScalarMaps
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Canon.Lemmas.FloerTheory.TriangleStepTests.CopyTriples
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroTriangles
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularLevel
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ReducedMap
import Canon.Models.FloerApplications.TopGenerator.SphereCircle
import Mathlib.Tactic
import Canon.Models.FurtherNotions.ContactIndependence.ThreeCrossings
import Canon.Models.FloerApplications.TopGenerator.ThreeCrossings

/-!
# Tests for `Canon.FloerApplications.ContactIndependence.IntegralTriangleMap`

* **Example: `S² × S¹`.**  In the diagram of genus one of two isotopic circles a system of
  orientations has a top generator exactly when the hat homology is `ℤ²`; it is then the first
  crossing, up to sign, and modulo two the top generator of `FloerAnalysis.IsTopGenerator`.  With
  the other systems, where the homology is `ℤ/2`, nothing is one.
* **Example: terms at two levels.**  In a diagram of the 3-sphere with three crossings the
  top generators have one term at each of two crossings and levels.
* Non-examples: a lens space `L(p, 1)` with `p ≠ 1`, which has several torsion structures; a
  structure that is not torsion; a crossing of order two in homology; a path that does not consist
  of almost complex structures; a diagram without generators.
* So the signs, the path, the degrees and the torsion structures all matter, each for some diagram.
* A top generator is not zero, its negative is one, and two of them are homologous up to sign.
* The square of the differential is zero on the chains in question where the signed counts of discs
  square to zero, as they do for admissible diagrams.
* `U` lowers the degree by two, so that `U` applied to a top generator is none.
* Example: a diagram of the three-sphere with three crossings, where a disc covers the basepoint.
  Its top generators are the two signs of a combination of two crossings at two levels.
* With no circles the top generators are `[x, 0]` and `-[x, 0]` alone.
* Values of the coefficients with no circles: for the triangle of sign `δ` the chain `k [q, j]` in
  either corner gives the coefficient `ε k δ` at the multiplicity `-j` and zero elsewhere.
* Values in genus one, for the complex structure: at the finger of a circle the coefficients are
  `± ε k` at one multiplicity.  A circle and a parallel copy of it have no top generator.
-/

noncomputable section

namespace FarFloer.ContactIndependence.IntegralTriangleMapSanity

open scoped Manifold ContDiff Polynomial Real
open Set HeegaardFloer FloerAnalysis

section Square

open scoped ENNReal
open FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels FloerTheory FloerTheory.Differences
open FurtherProofs.ContactClass FurtherProofs.OpenBook Published2.Links.FloerAnalysis

variable {P : PointedDiagram} {B : Set P.Surface} {V : Set (SymmetricProductSpace P.Surface P.d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : P.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  {o : CoherentOrientation (nearlySymmetricFor V g) (torus (range ∘ P.lower))
    (torus (range ∘ P.upper))}
  {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
  {θ v : ↥(torus (range ∘ P.lower) ∩ torus (range ∘ P.upper)) × ↥(Iic (0 : ℤ)) →₀ ℤ}

/-- **The homology is defined** where the signed counts of discs of index one square to zero, as
they do for an admissible diagram: there the square of the differential is zero on the torsion
generators, at every path for which there is a top generator. -/
theorem signedNonPositiveDifferential_sq_eq_zero (m : Fin P.k)
    (hsq : convolve (discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J)
      (discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J) = 0)
    (h : IsIntegralTopGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) B o J θ)
    (hv : ∀ p ∈ v.support, IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) p.1) :
    signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J
      (signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J v) = 0 :=
  signedNonPositiveDifferential_sq_eq_zero_of_convolve m hsq h hv

/-- For an admissible diagram with one basepoint the square of the differential is zero on the
torsion generators, at every path for which there is a top generator. -/
theorem signedNonPositiveDifferential_sq_eq_zero_of_isAdmissible {A : AnalyticData P}
    (hk : P.k = 1) (hadm : P.IsAdmissible) (m : Fin P.k)
    {o' : CoherentOrientation (nearlySymmetricFor A.nearDiagonal A.metric)
      (torus (range ∘ P.lower)) (torus (range ∘ P.upper))}
    (h : IsIntegralTopGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) A.marked o' J θ)
    (hv : ∀ p ∈ v.support, IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) p.1) :
    signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o' J
      (signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o' J v) = 0 := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := P.finite_generator
  have hJ := h.1
  exact signedNonPositiveDifferential_sq_eq_zero m
    (convolve_discCount_self hk (isRegularPath_iff.1 hJ) m
      (hasDomainAntichain_of_isAdmissible hadm univ) o') h hv

end Square

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {θ θ' : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ}

/-- A top generator is not zero. -/
theorem ne_zero_of_isIntegralTopGenerator (h : IsIntegralTopGenerator a b z B o J θ) : θ ≠ 0 := by
  obtain ⟨-, -, M, e, -, -, -, hne, -, -⟩ := h
  rintro rfl
  exact one_ne_zero (hne 1 (by simp))

/-- With a top generator its negative is one. -/
theorem isIntegralTopGenerator_neg (h : IsIntegralTopGenerator a b z B o J θ) :
    IsIntegralTopGenerator a b z B o J (-θ) := by
  obtain ⟨hJ, hs, M, e, hM, hhom, hcyc, hne, hgen, hmax⟩ := h
  refine ⟨hJ, hs, M, e, hM, fun p hp => hhom p (by rwa [Finsupp.support_neg] at hp), ?_,
    fun k hk => ?_, fun θ' h1 h2 => ?_, hmax⟩
  · rw [map_neg, hcyc, neg_zero]
  · exact neg_eq_zero.1 (hne (-k) (by rwa [smul_neg, ← neg_smul] at hk))
  · obtain ⟨k, hk⟩ := hgen θ' h1 h2
    exact ⟨-k, by rwa [neg_smul_neg]⟩

/-- Two top generators are, up to one sign, homologous. -/
theorem exists_sign_of_isIntegralTopGenerator (h : IsIntegralTopGenerator a b z B o J θ)
    (h' : IsIntegralTopGenerator a b z B o J θ') :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      θ' - k • θ ∈ LinearMap.range (signedNonPositiveDifferential a b z o J) := by
  obtain ⟨-, hconn, M, e, hM, hhom, hcyc, hne, hgen, hmax⟩ := h
  obtain ⟨-, -, M', e', hM', hhom', hcyc', hne', hgen', hmax'⟩ := h'
  obtain ⟨p, hp⟩ : θ.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 =>
    one_ne_zero (hne 1 (by simp [h0]))
  have hy := (hhom p hp).1
  have key : ∀ q : ↥(torus a ∩ torus b), IsTorsionGenerator a b z q →
      M' q - M q = M' p.1 - M p.1 := fun q hq =>
    TopGeneratorSanity.sub_eq_sub hM hM' hq hy (hconn q p.1 hq hy)
  have hto : ∀ (v : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) (i : ℤ),
      IsHomogeneousTorsionChain a b z M' i v →
        IsHomogeneousTorsionChain a b z M (i - (M' p.1 - M p.1)) v := fun v i hv q hq =>
    ⟨(hv q hq).1, by have := key q.1 (hv q hq).1; have := (hv q hq).2; omega⟩
  have hfrom : ∀ (v : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) (i : ℤ),
      IsHomogeneousTorsionChain a b z M i v →
        IsHomogeneousTorsionChain a b z M' (i + (M' p.1 - M p.1)) v := fun v i hv q hq =>
    ⟨(hv q hq).1, by have := key q.1 (hv q hq).1; have := (hv q hq).2; omega⟩
  have he : e' - (M' p.1 - M p.1) = e := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact one_ne_zero (hne' 1 (by rw [one_smul]; exact hmax _ θ' hlt (hto θ' e' hhom') hcyc'))
    · exact one_ne_zero (hne 1 (by
        rw [one_smul]; exact hmax' (e + (M' p.1 - M p.1)) θ (by omega) (hfrom θ e hhom) hcyc))
  obtain ⟨k, hk⟩ := hgen θ' (he ▸ hto θ' e' hhom') hcyc'
  obtain ⟨l, hl⟩ := hgen' θ (by
    have := hfrom θ e hhom
    rwa [show e + (M' p.1 - M p.1) = e' by omega] at this) hcyc
  have hkl : (1 - l * k) • θ ∈ LinearMap.range (signedNonPositiveDifferential a b z o J) := by
    have h2 := add_mem hl (Submodule.smul_mem _ l hk)
    rw [show θ - l • θ' + l • (θ' - k • θ) = (1 - l * k) • θ by
      rw [smul_sub, smul_smul, sub_smul, one_smul]; abel] at h2
    exact h2
  exact ⟨k, Int.eq_one_or_neg_one_of_mul_eq_one (show k * l = 1 by
    linarith [hne _ hkl, mul_comm k l]), hk⟩

/-- Multiplication by `U` lowers the degree by two. -/
theorem isHomogeneousTorsionChain_lowerLevel {M : ↥(torus a ∩ torus b) → ℤ} {e : ℤ}
    (h : IsHomogeneousTorsionChain a b z M e θ) :
    IsHomogeneousTorsionChain a b z M (e - 2) (lowerLevel ℤ _ (Set.Iic 0) θ) := by
  classical
  intro p hp
  rw [lowerLevel, Finsupp.linearCombination_apply, Finsupp.sum] at hp
  obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
  split_ifs at hpq with hl
  · have h1 := Finset.mem_singleton.1
      (Finsupp.support_single_subset (Finsupp.support_smul hpq))
    obtain ⟨h2, h3⟩ := h q hq
    subst h1
    exact ⟨h2, by simp only at h3 ⊢; omega⟩
  · simp at hpq

end General

section NoGenerators

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- Without generators nothing, zero included, represents `± Θ`: its class has to be free. -/
theorem not_isIntegralTopGenerator_of_isEmpty [IsEmpty ↥(torus a ∩ torus b)]
    (θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) :
    ¬ IsIntegralTopGenerator a b z B o J θ := fun h =>
  ne_zero_of_isIntegralTopGenerator h (Subsingleton.elim _ _)

/-- Non-example in genus one: a circle and a parallel copy of it do not cross, so the pair of them
has no top generator. -/
theorem not_isIntegralTopGenerator_of_disjoint {a b : Fin 1 → Set S} (hab : Disjoint (a 0) (b 0))
    {V : Set (SymmetricProductSpace S 1)}
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace S 1)}
    (θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) :
    ¬ IsIntegralTopGenerator a b z B o J θ := by
  have : IsEmpty ↥(torus a ∩ torus b) := by
    refine ⟨?_⟩
    rintro ⟨_, ⟨p, hp, rfl⟩, q, hq, hqp⟩
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 hqp
    have h0 : p 0 = q 0 := by
      rw [hσ]
      exact congrArg q (Subsingleton.elim _ _)
    exact disjoint_left.1 hab (hp 0) (h0 ▸ hq 0)
  exact not_isIntegralTopGenerator_of_isEmpty θ

end NoGenerators

section Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (a b : Fin 0 → Set S) (z : S)

/-- With no circles every path is regular. -/
theorem isRegular_point {B : Set S} {V : Set (SymmetricProductSpace S 0)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ∃ J, IsNearlySymmetric a b B V g J)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :
    Published2.RegularPath.IsRegular a b B V g J :=
  have ⟨_, hD, _⟩ := h
  have hJ := fun J => PointOrientation.isNearlySymmetricPathFor_zeroDim
    (X := SymmetricProductSpace S 0) rfl SymmetricProductSpace.mk V g J
  ⟨⟨hJ J, fun _ _ => ⟨hD, hJ _⟩⟩, FloerTheory.StripExamples.isTransverseStripFamily_point a b _⟩

/-- With no circles the signed differential is zero. -/
theorem signedNonPositiveDifferential_eq_zero
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :
    signedNonPositiveDifferential a b z o J = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  have hc : ∀ (x y : ↥(torus a ∩ torus b)) (n : ℤ),
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk a b z J
        (x : SymmetricProductSpace S 0) y
        (fun φ O => CoherentOrientation.diskSign o (x := x) (y := y) J φ O) n = 0 := by
    intro x y n
    unfold AnalyticDiagram.integralHomology.count
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 ((h.1 1).2 rfl))
  rw [signedNonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
  simp [hc]

variable {B : Set S} {V : Set (SymmetricProductSpace S 0)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b))
  {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)}

/-- **Value.**  With no circles the top generators are `[x, 0]` and `-[x, 0]`. -/
theorem isIntegralTopGenerator_point_iff (hJ : Published2.RegularPath.IsRegular a b B V g J)
    (θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) :
    IsIntegralTopGenerator a b z B o J θ ↔
      θ = Finsupp.single (TopGeneratorSanity.origin a b, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1 ∨
      θ = -Finsupp.single (TopGeneratorSanity.origin a b, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1 := by
  have hd := signedNonPositiveDifferential_eq_zero a b z o J
  set θ₀ := Finsupp.single (TopGeneratorSanity.origin a b,
    (⟨0, Set.mem_Iic.2 le_rfl⟩ : ↥(Set.Iic (0 : ℤ)))) (1 : ℤ) with hθ₀
  have h₀ : IsIntegralTopGenerator a b z B o J θ₀ := by
    refine ⟨hJ, fun y y' _ _ => TopGeneratorSanity.areInOneSpinClass a b z y y', fun _ => 0, 0,
      fun y y' _ _ φ μ n hμ hn => ?_, fun p hp => ?_, by simp [hd], fun k hk => ?_,
      fun θ' hhom _ => ?_, fun e' θ' he' hhom _ => ?_⟩
    · rw [(PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 hμ,
        (PointModel.hasClassMultiplicity_iff _ a b z φ n).1 hn]
      simp
    · rw [hθ₀, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
      subst hp
      exact ⟨TopGeneratorSanity.isTorsionGenerator a b z _, by simp⟩
    · rw [hd, LinearMap.range_zero, Submodule.mem_bot, hθ₀, Finsupp.smul_single_one,
        Finsupp.single_eq_zero] at hk
      exact hk
    · have hsupp : θ'.support ⊆ {(TopGeneratorSanity.origin a b, ⟨0, Set.mem_Iic.2 le_rfl⟩)} :=
        fun p hp => Finset.mem_singleton.2 (Prod.ext (TopGeneratorSanity.eq_origin a b p.1)
          (Subtype.ext (show (p.2 : ℤ) = 0 by
            have h1 : (0 : ℤ) + 2 * (p.2 : ℤ) = 0 := (hhom p hp).2
            omega)))
      obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsupp
      exact ⟨r, by simp [hθ₀]⟩
    · have : θ' = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2
        fun p hp => by
          have h1 : (0 : ℤ) + 2 * (p.2 : ℤ) = e' := (hhom p hp).2
          have hi : (p.2 : ℤ) ≤ 0 := p.2.2
          omega)
      rw [this]
      exact zero_mem _
  constructor
  · intro h
    obtain ⟨k, hk, hr⟩ := exists_sign_of_isIntegralTopGenerator h₀ h
    rw [hd, LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at hr
    rcases hk with rfl | rfl
    · exact Or.inl (by simpa using hr)
    · exact Or.inr (by simpa using hr)
  · rintro (rfl | rfl)
    · exact h₀
    · exact isIntegralTopGenerator_neg h₀

end Point

section SphereCircle

open TopGeneratorModel
open FurtherTheory.OrientationSystems.SphereCircle (eq_source_or_eq_target source_ne_target)

/-- **Example: `S² × S¹`.**  In the diagram of genus one of two isotopic circles that cross twice,
with the complex structure as path, a system of orientations has a top generator exactly when the
hat homology is `ℤ²`, and then it is, up to sign, the first crossing at level zero.  When the
homology is `ℤ/2` nothing is one. -/
theorem isIntegralTopGenerator_sphereCircle_iff (o : sphereCircle.Orientations)
    (θ : sphereCircle.Generator × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) :
    IsIntegralTopGenerator (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
        sphereCircle.basepoint sphereCircle.marked o constantPath θ ↔
      Nonempty (hatHomology o ≃+ ℤ × ℤ) ∧
        (θ = Finsupp.single (first, levelZero) 1 ∨ θ = Finsupp.single (first, levelZero) (-1)) := by
  have hd : signedNonPositiveDifferential (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
    sphereCircle.basepoint o constantPath = differential o := rfl
  rcases differential_cases o with ⟨hfree, h0⟩ | ⟨-, hfree, k, hk, h1⟩
  · have htop : IsIntegralTopGenerator (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
        sphereCircle.basepoint sphereCircle.marked o constantPath
        (Finsupp.single (first, levelZero) 1) := by
      refine ⟨isRegular_complexPath inclusion_outerPoint_mem,
        fun y y' _ _ => areInOneSpinClass y y', height, 1, isTorsionDegree_height, fun p hp => ?_,
        by rw [hd, h0, LinearMap.zero_apply], fun r hr => ?_, fun v hv _ => ?_,
        fun e v he hv _ => ?_⟩
      · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
        subst hp
        exact ⟨isTorsionGenerator _, by rw [height_first]; rfl⟩
      · rw [hd, h0, LinearMap.range_zero, Submodule.mem_bot, Finsupp.smul_single_one,
          Finsupp.single_eq_zero] at hr
        exact hr
      · obtain ⟨r, rfl⟩ := exists_eq_single height_first height_eq_zero fun p hp => (hv p hp).2
        exact ⟨r, by rw [Finsupp.smul_single_one, sub_self]; exact zero_mem _⟩
      · rw [eq_zero_of_degree height_first height_eq_zero he fun p hp => (hv p hp).2]
        exact zero_mem _
    refine ⟨fun h => ⟨hfree, ?_⟩, ?_⟩
    · obtain ⟨l, hl, v, hv⟩ := exists_sign_of_isIntegralTopGenerator htop h
      rw [hd, h0, LinearMap.zero_apply] at hv
      rcases hl with rfl | rfl <;> rw [eq_comm, sub_eq_zero] at hv <;> simp [hv]
    · rintro ⟨-, rfl | rfl⟩
      · exact htop
      · rw [Finsupp.single_neg]
        exact isIntegralTopGenerator_neg htop
  · refine iff_of_false (fun h => ?_) fun h => hfree h.1
    obtain ⟨-, -, M, e, -, hhom, hcyc, hne, -⟩ := h
    have hk0 : k ≠ 0 := by omega
    obtain ⟨i, r, rfl⟩ := exists_eq_single_of_isCycle (eq_source_or_eq_target _)
      (fun i r => (h1 i r).1) (fun i r => (h1 i r).2) (source_ne_target _) hk0 hcyc
      fun p hp => (hhom p hp).2
    refine hk0 (hne k ⟨Finsupp.single (first, i) r, (h1 i r).1.trans ?_⟩)
    rw [Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- **Modulo two** a top generator of that diagram is the top generator of
`FloerAnalysis.IsTopGenerator`. -/
theorem isTopGenerator_mapRange_sphereCircle {o : sphereCircle.Orientations}
    {θ : sphereCircle.Generator × ↥(Set.Iic (0 : ℤ)) →₀ ℤ}
    (h : IsIntegralTopGenerator (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
      sphereCircle.basepoint sphereCircle.marked o constantPath θ) :
    IsTopGenerator (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper) sphereCircle.basepoint
      constantPath (θ.mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero) := by
  have key : ∀ a b : Fin 1 → Set AngleTorus, a = range ∘ TorusSlopes.flat →
      b = range ∘ SineBigon.wave 1 → ∀ hx : SineBigon.upperGen.1 ∈ torus a ∩ torus b,
        IsTopGenerator a b SineBigon.outerPoint
          (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1))
          (Finsupp.single (⟨SineBigon.upperGen.1, hx⟩, levelZero) 1) := by
    rintro _ _ rfl rfl hx
    exact (TopGeneratorSanity.isTopGenerator_genusOne_iff _).2 rfl
  have h1 := key _ _ (FurtherTheory.OrientationSystems.SphereCircle.curves_eq _).1
    (FurtherTheory.OrientationSystems.SphereCircle.curves_eq _).2 first.2
  rcases ((isIntegralTopGenerator_sphereCircle_iff o θ).1 h).2 with rfl | rfl <;>
    rw [Finsupp.mapRange_single]
  · rw [Int.cast_one]
    exact h1
  · rw [show ((-1 : ℤ) : ZMod 2) = 1 from by decide]
    exact h1

/-- Non-example: on that diagram nothing is a top generator for the path `J = 0`, which does not
consist of almost complex structures. -/
theorem not_isIntegralTopGenerator_zeroPath (o : sphereCircle.Orientations)
    (θ : sphereCircle.Generator × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) :
    ¬ IsIntegralTopGenerator (range ∘ sphereCircle.lower) (range ∘ sphereCircle.upper)
      sphereCircle.basepoint sphereCircle.marked o (fun _ _ => 0) θ := fun h => by
  have h1 := h.1.1.1.1.1 0 ⟨le_rfl, zero_le_one⟩ first.1 (fun _ => 1)
  exact one_ne_zero (congrFun (neg_eq_zero.1 (h1.symm.trans (map_zero 0))) ⟨0, Nat.one_pos⟩)

/-- **Value** where nothing is counted: of two torsion crossings of a diagram the one of the higher
degree is, up to sign, the only top generator. -/
theorem exists_isIntegralTopGenerator_iff : ∃ (X : BasedThreeManifold)
    (D : AnalyticDiagram X.orientation) (o : D.Orientations) (J : D.StructurePath)
    (x y : D.Generator), x ≠ y ∧
      IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint y ∧
      signedNonPositiveDifferential (range ∘ D.lower) (range ∘ D.upper) D.basepoint o J = 0 ∧
      ∀ θ, IsIntegralTopGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint D.marked o J θ ↔
        θ = Finsupp.single (x, levelZero) 1 ∨ θ = Finsupp.single (x, levelZero) (-1) := by
  obtain ⟨o, ho⟩ := exists_orientations.1
  exact ⟨_, sphereCircle, o, constantPath, first, second, source_ne_target _, isTorsionGenerator _,
    ((differential_cases o).resolve_right fun h => h.2.1 ho).2,
    fun θ => (isIntegralTopGenerator_sphereCircle_iff o θ).trans (and_iff_right ho)⟩

/-- **Multiplication by `U`**, which lowers the level by one, lowers the degree by two: so it does for
a crossing of a torsion structure. -/
theorem exists_isHomogeneousTorsionChain_lower : ∃ (X : BasedThreeManifold)
    (D : AnalyticDiagram X.orientation) (x : D.Generator),
      IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint x ∧
      ∀ M e, IsHomogeneousTorsionChain (range ∘ D.lower) (range ∘ D.upper) D.basepoint M e
          (Finsupp.single (x, levelZero) 1) →
        IsHomogeneousTorsionChain (range ∘ D.lower) (range ∘ D.upper) D.basepoint M (e - 2)
          (Finsupp.single (x, ⟨-1, by simp⟩) 1) := by
  refine ⟨_, sphereCircle, first, isTorsionGenerator _, fun M e h p hp => ?_⟩
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
  subst hp
  obtain ⟨ht, he⟩ := h (first, levelZero) (by simp)
  exact ⟨ht, by simp only at he ⊢; omega⟩

/-- **The signs matter**: what is a top generator for one system of orientations need not be one for
another. -/
theorem exists_orientations_not_isIntegralTopGenerator : ∃ (X : BasedThreeManifold)
    (D : AnalyticDiagram X.orientation) (o o' : D.Orientations) (J : D.StructurePath)
    (θ : D.Generator × ↥(Set.Iic (0 : ℤ)) →₀ ℤ),
      IsIntegralTopGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint D.marked o J θ ∧
      ¬ IsIntegralTopGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint D.marked o' J θ := by
  obtain ⟨⟨o, ho⟩, o', ho'⟩ := exists_orientations
  exact ⟨_, sphereCircle, o, o', constantPath, Finsupp.single (first, levelZero) 1,
    (isIntegralTopGenerator_sphereCircle_iff o _).2 ⟨ho, .inl rfl⟩,
    fun h => not_hatHomology o' ho' ((isIntegralTopGenerator_sphereCircle_iff o' _).1 h).1⟩

/-- **The path has to be regular**: the path `J = 0` gives the same differential as a regular one
and no top generator. -/
theorem exists_path_not_isIntegralTopGenerator : ∃ (X : BasedThreeManifold)
    (D : AnalyticDiagram X.orientation) (o : D.Orientations) (J J' : D.StructurePath)
    (θ : D.Generator × ↥(Set.Iic (0 : ℤ)) →₀ ℤ),
      signedNonPositiveDifferential (range ∘ D.lower) (range ∘ D.upper) D.basepoint o J =
        signedNonPositiveDifferential (range ∘ D.lower) (range ∘ D.upper) D.basepoint o J' ∧
      IsIntegralTopGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint D.marked o J θ ∧
      ¬ IsIntegralTopGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint D.marked o J' θ := by
  obtain ⟨o, ho⟩ := exists_orientations.1
  exact ⟨_, sphereCircle, o, constantPath, fun _ _ => 0, Finsupp.single (first, levelZero) 1,
    ((differential_cases o).resolve_right fun h => h.2.1 ho).2.trans (differential_zeroPath o).symm,
    (isIntegralTopGenerator_sphereCircle_iff o _).2 ⟨ho, .inl rfl⟩,
    not_isIntegralTopGenerator_zeroPath o _⟩

/-- **A class of order two is no top generator**: with two crossings, the boundary of the upper one
being twice the lower one, there is none, although the lower one is no boundary. -/
theorem exists_boundary_eq_two_smul : ∃ (X : BasedThreeManifold)
    (D : AnalyticDiagram X.orientation) (o : D.Orientations) (J : D.StructurePath)
    (x y : D.Generator) (M : D.Generator → ℤ) (k : ℤ),
      Published2.RegularPath.IsRegular (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
        D.metric J ∧
      x ≠ y ∧ (∀ w, w = x ∨ w = y) ∧
      (∀ w, IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint w) ∧
      (∀ w w', AreInOneSpinClass (range ∘ D.lower) (range ∘ D.upper) D.basepoint w w') ∧
      IsTorsionDegree (range ∘ D.lower) (range ∘ D.upper) D.basepoint M ∧ M y = 0 ∧
      (k = 2 ∨ k = -2) ∧
      (∀ i r, signedNonPositiveDifferential (range ∘ D.lower) (range ∘ D.upper) D.basepoint o J
        (Finsupp.single (x, i) r) = Finsupp.single (y, i) (r * k)) ∧
      (∀ i r, signedNonPositiveDifferential (range ∘ D.lower) (range ∘ D.upper) D.basepoint o J
        (Finsupp.single (y, i) r) = 0) ∧
      ∀ θ, ¬ IsIntegralTopGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint D.marked o J
        θ := by
  obtain ⟨o, ho⟩ := exists_orientations.2
  obtain ⟨-, hno, k, hk, h1⟩ :=
    (differential_cases o).resolve_left fun h => not_hatHomology o ho h.1
  exact ⟨_, sphereCircle, o, constantPath, first, second, height, k,
    isRegular_complexPath inclusion_outerPoint_mem, source_ne_target _, eq_source_or_eq_target _,
    isTorsionGenerator, areInOneSpinClass, isTorsionDegree_height,
    height_eq_zero _ (source_ne_target _).symm, hk, fun i r => (h1 i r).1, fun i r => (h1 i r).2,
    fun θ h => hno ((isIntegralTopGenerator_sphereCircle_iff o θ).1 h).1⟩

/-- **Non-example: a structure that is not torsion.**  With the basepoint in a bigon the crossings
of that diagram are not torsion, and nothing is a top generator, for any orientations and path. -/
theorem not_isIntegralTopGenerator_bigon {B : Set AngleTorus}
    {V : Set (SymmetricProductSpace AngleTorus 1)} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (o : CoherentOrientation (nearlySymmetricFor V g) (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ SineBigon.wave 1)))
    (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))
    (θ : ↥(torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ SineBigon.wave 1)) ×
      ↥(Set.Iic (0 : ℤ)) →₀ ℤ) :
    ¬ IsIntegralTopGenerator (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1)
      (SineBigon.shape 0) B o J θ := fun h => by
  obtain ⟨ha, hb, hab⟩ := RelativeGradingSanity.isCurveFamily_wave
  have hz : SineBigon.shape 0 ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) :=
    SineBigon.shape_mem_offCurves (by simp)
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 (ne_zero_of_isIntegralTopGenerator h)
  obtain ⟨-, -, M, e, -, hhom, -⟩ := h
  obtain ⟨φ, μ, -, hμ, -⟩ := SineBigon.exists_class_outerPoint p.1 SineBigon.upperGen
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun k hk => hz (.inl (mem_iUnion.2 ⟨k, hk⟩)))
    (fun k hk => hz (.inr (mem_iUnion.2 ⟨k, hk⟩))) φ
  exact TopGeneratorSanity.not_isTorsionGenerator_genusOne
    (TopGeneratorSanity.isTorsionGenerator_of_spinClass ha hb hab hz (hhom p hp).1
      ⟨φ, μ, n, hμ, hn⟩)

end SphereCircle

section LensSpace

open Manifold3 FloerAnalysis.LensDiagram TopGeneratorModel

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- **Non-example: lens spaces.**  A lens space `L(p, 1)` that is not the sphere has several torsion
structures and so no top generator, for any system of orientations and any path. -/
theorem not_isIntegralTopGenerator_lens {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {p : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p) (hp1 : p ≠ 1)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm))
    (o' : (lensDiagram h hp ho).Orientations) (J : (lensDiagram h hp ho).StructurePath)
    (θ : (lensDiagram h hp ho).Generator × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) :
    ¬ IsIntegralTopGenerator (range ∘ (lensDiagram h hp ho).lower)
      (range ∘ (lensDiagram h hp ho).upper) (lensDiagram h hp ho).basepoint
      (lensDiagram h hp ho).marked o' J θ := fun hθ => by
  obtain ⟨x, y, hxy⟩ := exists_generators_ne h hp ho (by omega)
  obtain ⟨φ, -⟩ := hθ.2.1 x y (isTorsionGenerator_lens h _ ho x) (isTorsionGenerator_lens h _ ho y)
  exact hxy (eq_of_whitneyClass h _ ho φ)

/-- **One torsion structure**: on a diagram of `L(2, 1)` each of the two crossings is a torsion
structure of its own and nothing is counted, and yet there is no top generator. -/
theorem exists_torsion_not_isIntegralTopGenerator : ∃ (X : BasedThreeManifold)
    (D : AnalyticDiagram X.orientation) (o : D.Orientations) (J : D.StructurePath),
      Published2.RegularPath.IsRegular (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
        D.metric J ∧
      Nonempty D.Generator ∧
      (∀ w, IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint w) ∧
      (∀ w w', AreInOneSpinClass (range ∘ D.lower) (range ∘ D.upper) D.basepoint w w' → w = w') ∧
      signedNonPositiveDifferential (range ∘ D.lower) (range ∘ D.upper) D.basepoint o J = 0 ∧
      ∀ θ, ¬ IsIntegralTopGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint D.marked o J
        θ := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth 2 two_pos 1
    isCoprime_one_right
  have h : IsLensSpaceProjection (𝓡 3) 2 1 (LensSpace.mk 2 1) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, ho⟩ := h.exists_orientation
  have := h.compactSpace
  have := h.connectedSpace
  have := h.t2Space two_pos
  obtain ⟨o'⟩ := (lensDiagram h two_pos ho).nonempty_orientations
  obtain ⟨x, -⟩ := exists_generators_ne h two_pos ho le_rfl
  obtain ⟨b⟩ : Nonempty (LensSpace 2 1) := inferInstance
  let X : BasedThreeManifold := { carrier := LensSpace 2 1, orientation := o, basepoint := b }
  refine ⟨X, lensDiagram h two_pos ho, o', complexStructurePath _, isRegular_lens h two_pos ho, ⟨x⟩,
    isTorsionGenerator_lens h two_pos ho, fun w w' ⟨φ, _⟩ => eq_of_whitneyClass h two_pos ho φ, ?_,
    not_isIntegralTopGenerator_lens h two_pos (by norm_num) ho o' _⟩
  exact Finsupp.lhom_ext fun p r => (levelDifferential_single_of_forall_eq_zero _ _ _ _ fun q =>
    count_lens h two_pos ho p.1 q.1 _ _ _).trans rfl

end LensSpace

section Values

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin 0 → Set S}

open HeegaardFloer.PointOrientation (pointOrientation nullSign isFraming_empty relSign_self_null
  convergesAtEnd_subsingleton)

/-- On the point every representative lies over every class of triangles. -/
theorem isOverTriangle_zero {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
    {v : ↥(torus a ∩ torus c)} (r : StripRep 0 (SymmetricProductSpace S 0))
    (K : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))
    (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S 0) y v) :
    IsOverTriangle r K ψ := by
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
    ⟨fun v w => Bundle.TotalSpace.ext (Subsingleton.elim _ _)
      (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))⟩
  have hv : ∀ (T : Set (SymmetricProductSpace S 0)) (q p : SymmetricProductSpace S 0), p ∈ T →
      tangentVectors (d := 0) T q = univ := fun T q p hp =>
    eq_univ_of_forall fun v => ⟨fun _ => q, contMDiff_const,
      range_subset_iff.2 fun _ => Subsingleton.elim p q ▸ hp, rfl, Subsingleton.elim _ _⟩
  have hi : ∀ A : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ), A '' realVectors 0 = univ := fun A =>
    eq_univ_of_forall fun v => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
  have he : ∀ (r : StripRep 0 (SymmetricProductSpace S 0)) (z : SymmetricProductSpace S 0)
      (σ : ℤˣ), r.HasEnd z σ := fun r z σ =>
    ⟨0, 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const,
      ⟨0, fun _ _ _ => by
        convert mem_extChartAt_source (I := 𝓘(ℝ, Fin 0 → ℂ)) z
        exact Subsingleton.elim _ _⟩,
      convergesAtEnd_subsingleton _ _ σ, convergesAtEnd_subsingleton _ _ σ,
      convergesAtEnd_subsingleton _ _ σ⟩
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  exact ⟨⟨u, hu, rfl, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    contMDiffOn_of_subsingleton, contDiffOn_const.congr fun _ _ => Subsingleton.elim _ (0 : _),
    fun t => ⟨(hi _).trans (hv _ _ _ x.2.1).symm, fun _ => (hi _).trans (hv _ _ _ x.2.2).symm,
      fun _ => (hi _).trans (hv _ _ _ v.2.2).symm⟩, he _ _ _, he _ _ _, he _ _ _⟩

variable {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}
  (G : Set ↥(torus a ∩ torus b)) (δ : ℤˣ)
  {K : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)}

/-- The system of determinants times `δ` on the point. -/
def pointTriangles : TriangleOrientation (pointOrientation 𝒥ab (torus a) (torus b))
    (pointOrientation 𝒥bc (torus b) (torus c)) (pointOrientation 𝒥ac (torus a) (torus c))
    Jab Jbc Jac 𝒦 G :=
  TriangleOrientationTest.pointSystem δ G

/-- The system `τ` counts one triangle connecting `x`, `y`, `v`, at multiplicity zero, with the
sign `1` or `-1` that it gives to the empty framing of an operator over it. -/
def CountsEmptyFraming {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
    {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
    {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
    (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (z : S)
    (K : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))
    (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) : Prop :=
  ∃ (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S 0) y v)
    (r : StripRep 0 (SymmetricProductSpace S 0)),
    (τ.sign ψ K r PointOrientation.emptyBorder = 1 ∨
      τ.sign ψ K r PointOrientation.emptyBorder = -1) ∧
    ∀ n, τ.levelCount z K x y v n =
      if n = 0 then τ.sign ψ K r PointOrientation.emptyBorder else 0

/-- With no circles every system counts the one triangle at multiplicity zero, with the sign that
it gives to the empty framing. -/
theorem exists_levelCount_eq {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
    {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
    {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
    (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (z : S) (hK : K ∈ 𝒦)
    (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) :
    CountsEmptyFraming G τ z K x y v := by
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
    ⟨fun v w => Bundle.TotalSpace.ext (Subsingleton.elim _ _)
      (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))⟩
  let ψ₀ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S 0) y v :=
    Quot.mk _ ⟨PointModel.disk SymmetricProductSpace.mk, GenusZeroTriangles.isWhitneyTriangle _⟩
  let r : StripRep 0 (SymmetricProductSpace S 0) :=
    (fun _ => (x : SymmetricProductSpace S 0), 0, 0, 0)
  have hfr := (TrianglePoint.isFraming_triangle_iff r K PointOrientation.emptyBorder).2
    isFraming_empty
  refine ⟨ψ₀, r, τ.sign_eq_one_or ψ₀ K r _ hK (isOverTriangle_zero r K ψ₀) hfr, fun n => ?_⟩
  have hall : ∀ ψ, ψ = ψ₀ := fun ψ => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
    exact congrArg _ (Subtype.ext (PointModel.disk_eq SymmetricProductSpace.mk u))
  unfold TriangleOrientation.levelCount TriangleOrientation.signedCount
  rw [finsum_eq_single _ ψ₀ fun ψ hψ => absurd (hall ψ) hψ]
  have hiff : ((∀ μ, IsTriangleIndex a b c ψ₀ μ ↔ μ = 0) ∧
      ∀ m, IsTriangleMultiplicity z ψ₀ m ↔ m = n) ↔ n = 0 := by
    refine ⟨fun h => ((h.2 0).1
      ((GenusZeroTriangles.isTriangleMultiplicity_iff z ψ₀ 0).2 rfl)).symm, ?_⟩
    rintro rfl
    exact ⟨GenusZeroTriangles.isTriangleIndex_iff ψ₀,
      GenusZeroTriangles.isTriangleMultiplicity_iff z ψ₀⟩
  simp only [hiff]
  split_ifs
  · have hset : triangleModuli 𝓘(ℝ, Fin 0 → ℂ) K ψ₀ = {PointModel.disk SymmetricProductSpace.mk} :=
      eq_singleton_iff_unique_mem.2 ⟨⟨GenusZeroTriangles.isWhitneyTriangle _, rfl,
        contMDiffOn_of_subsingleton, fun _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩,
        fun u _ => PointModel.disk_eq _ u⟩
    rw [hset, finsum_mem_singleton]
    exact τ.triangleSign_eq ⟨hK, hset ▸ mem_singleton _, r, PointOrientation.emptyBorder,
      isOverTriangle_zero r K ψ₀, fun _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _, rfl, rfl, hfr, rfl⟩
  · rfl

/-- Value: with no circles the one triangle is counted with its sign at multiplicity zero. -/
theorem levelCount_point (z : S) (hK : K ∈ 𝒦) (x : ↥(torus a ∩ torus b))
    (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) (n : ℤ) :
    (pointTriangles (𝒥ab := 𝒥ab) (𝒥bc := 𝒥bc) (𝒥ac := 𝒥ac) (Jab := Jab) (Jbc := Jbc)
      (Jac := Jac) (𝒦 := 𝒦) G δ).levelCount z K x y v n = if n = 0 then (δ : ℤ) else 0 := by
  obtain ⟨ψ, r, -, hn⟩ := exists_levelCount_eq G (pointTriangles (𝒥ab := 𝒥ab) (𝒥bc := 𝒥bc)
    (𝒥ac := 𝒥ac) (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (𝒦 := 𝒦) G δ) z hK x y v
  rw [hn]
  show (if n = 0 then (δ : ℤ) * nullSign PointOrientation.emptyBorder else 0) = _
  rw [show nullSign PointOrientation.emptyBorder = 1 from relSign_self_null isFraming_empty,
    mul_one]

variable {S' : Type*} [TopologicalSpace S'] {d' : ℕ} (h : S → S') (k : ℤ)
  (j : ↥(Set.Iic (0 : ℤ))) (y' : SymmetricProductSpace S' d') (n : ℤ)

/-- Value: `k [q, j]` in the middle corner gives `ε k δ` at the multiplicity `-j`. -/
theorem middleCoefficient_point (z : S) (hK : K ∈ 𝒦) (q : ↥(torus b ∩ torus c))
    (ε : ↥(torus a ∩ torus c) → ℤˣ) (x : ↥(torus a ∩ torus b)) (v : ↥(torus a ∩ torus c))
    (hv : Carries h v.1 y') :
    middleCoefficient (pointTriangles (𝒥ab := 𝒥ab) (𝒥bc := 𝒥bc) (𝒥ac := 𝒥ac) (Jab := Jab)
      (Jbc := Jbc) (Jac := Jac) (𝒦 := 𝒦) G δ) z K h (Finsupp.single (q, j) k) ε x y' n =
      if n + (j : ℤ) = 0 then (ε v : ℤ) * k * δ else 0 := by
  unfold middleCoefficient
  rw [finsum_eq_single _ v fun v' hv' => absurd (Subtype.ext (Subsingleton.elim _ _)) hv',
    if_pos hv, Finsupp.sum_single_index (zero_mul _), levelCount_point G δ z hK]
  split_ifs <;> ring

/-- Value: `k [q, j]` in the first corner gives `ε k δ` at the multiplicity `-j`. -/
theorem firstCoefficient_point (z : S) (hK : K ∈ 𝒦) (q : ↥(torus a ∩ torus b))
    (ε : ↥(torus a ∩ torus c) → ℤˣ) (x : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (hv : Carries h v.1 y') :
    firstCoefficient (pointTriangles (𝒥ab := 𝒥ab) (𝒥bc := 𝒥bc) (𝒥ac := 𝒥ac) (Jab := Jab)
      (Jbc := Jbc) (Jac := Jac) (𝒦 := 𝒦) G δ) z K h (Finsupp.single (q, j) k) ε x y' n =
      if n + (j : ℤ) = 0 then (ε v : ℤ) * k * δ else 0 := by
  unfold firstCoefficient
  rw [finsum_eq_single _ v fun v' hv' => absurd (Subtype.ext (Subsingleton.elim _ _)) hv',
    if_pos hv, Finsupp.sum_single_index (zero_mul _), levelCount_point G δ z hK]
  split_ifs <;> ring

/-- For each sign some orientation of the point's triangles gives these values in the middle
corner. -/
theorem exists_middleCoefficient_point (hK : K ∈ 𝒦) :
    ∃ τ : TriangleOrientation (pointOrientation 𝒥ab (torus a) (torus b))
        (pointOrientation 𝒥bc (torus b) (torus c)) (pointOrientation 𝒥ac (torus a) (torus c))
        Jab Jbc Jac 𝒦 G,
      ∀ (z : S) (k : ℤ) (j : ↥(Set.Iic (0 : ℤ))) (q : ↥(torus b ∩ torus c))
        (ε : ↥(torus a ∩ torus c) → ℤˣ) (x : ↥(torus a ∩ torus b)) (v : ↥(torus a ∩ torus c))
        (n : ℤ),
        Carries id (v.1 : SymmetricProductSpace S 0) v.1 →
          middleCoefficient τ z K id (Finsupp.single (q, j) k) ε x v.1 n =
            if n + (j : ℤ) = 0 then (ε v : ℤ) * k * δ else 0 :=
  ⟨pointTriangles G δ, fun z k j q ε x v n hv =>
    middleCoefficient_point G δ id k j v.1 n z hK q ε x v hv⟩

/-- For each sign some orientation of the point's triangles gives these values in the first
corner. -/
theorem exists_firstCoefficient_point (hK : K ∈ 𝒦) :
    ∃ τ : TriangleOrientation (pointOrientation 𝒥ab (torus a) (torus b))
        (pointOrientation 𝒥bc (torus b) (torus c)) (pointOrientation 𝒥ac (torus a) (torus c))
        Jab Jbc Jac 𝒦 G,
      ∀ (z : S) (k : ℤ) (j : ↥(Set.Iic (0 : ℤ))) (q : ↥(torus a ∩ torus b))
        (ε : ↥(torus a ∩ torus c) → ℤˣ) (x : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
        (n : ℤ),
        Carries id (v.1 : SymmetricProductSpace S 0) v.1 →
          firstCoefficient τ z K id (Finsupp.single (q, j) k) ε x v.1 n =
            if n + (j : ℤ) = 0 then (ε v : ℤ) * k * δ else 0 :=
  ⟨pointTriangles G δ, fun z k j q ε x v n hv =>
    firstCoefficient_point G δ id k j v.1 n z hK q ε x v hv⟩

end Values

section Identity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {P : Set ↥(torus a ∩ torus b)} (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 P) (z : S)
  (L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
  (ε : ↥(torus a ∩ torus c) → ℤˣ) (v : ↥(torus a ∩ torus c)) (n : ℤ)

/-- Through the identity of the surface the coefficient at a point is the signed count of the
triangles with that point in the last corner, weighted by the chain in the middle one. -/
theorem middleCoefficient_id (θ : ↥(torus b ∩ torus c) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ)
    (x : ↥(torus a ∩ torus b)) :
    middleCoefficient τ z L id θ ε x v.1 n =
      (ε v : ℤ) * θ.sum fun q k => k * τ.levelCount z L x q.1 v (n + (q.2 : ℤ)) := by
  unfold middleCoefficient
  rw [finsum_eq_single _ v fun w hw => if_neg fun e =>
      hw (Subtype.ext ((DiagramImageSanity.carries_id_iff _ _).1 e).symm),
    if_pos ((DiagramImageSanity.carries_id_iff _ _).2 rfl)]

/-- The same with the chain in the first corner. -/
theorem firstCoefficient_id (θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ)
    (x : ↥(torus b ∩ torus c)) :
    firstCoefficient τ z L id θ ε x v.1 n =
      (ε v : ℤ) * θ.sum fun q k => k * τ.levelCount z L q.1 x v (n + (q.2 : ℤ)) := by
  unfold firstCoefficient
  rw [finsum_eq_single _ v fun w hw => if_neg fun e =>
      hw (Subtype.ext ((DiagramImageSanity.carries_id_iff _ _).1 e).symm),
    if_pos ((DiagramImageSanity.carries_id_iff _ _).2 rfl)]

end Identity

section Finger

open CliffordFinger FloerTheory.CliffordMoves

/-- The middle corners of triangles of a triple on the standard diagram. -/
abbrev MiddleCorner (σ : TripleData upperBase) : Type :=
  ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third))

/-- Their last corners. -/
abbrev LastCorner (σ : TripleData upperBase) : Type :=
  ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ σ.third))

/-- Systems of orientations for such a triple, with the complex structure at the corners: one for
each pair of its three circles, and one for its triangles. -/
abbrev UpperSystem (σ : TripleData upperBase) : Type :=
  Σ (o : upperBase.Orientations)
    (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ upperBase.upper)) (torus (range ∘ σ.third)))
    (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ upperBase.lower)) (torus (range ∘ σ.third))),
    TriangleOrientation o oβ oγ (complexStructurePath upperBase.SymProduct)
      (complexStructurePath upperBase.SymProduct) (complexStructurePath upperBase.SymProduct)
      (triangleFamilies (range ∘ upperBase.lower) (range ∘ upperBase.upper) (range ∘ σ.third)
        σ.marked σ.nearDiagonal σ.metric (complexStructurePath upperBase.SymProduct)
        (complexStructurePath upperBase.SymProduct) (complexStructurePath upperBase.SymProduct)) ∅

/-- Values in genus one: the upper circle of the standard diagram of the three-sphere moves to its
finger, and the crossing `q` next to it is a top generator.  For the complex structure the chain
`k [q, j]` in the middle corner gives `± ε k` at the multiplicity `-j` and zero elsewhere. -/
theorem exists_middleCoefficient_finger :
    ∃ (σ : TripleData upperBase) (s : UpperSystem σ) (x : upperBase.Generator)
      (q : MiddleCorner σ) (v : LastCorner σ) (c : ℤˣ),
      σ.third = finger ∧
      IsIntegralTopGenerator _ _ upperBase.basepoint σ.marked s.2.1
        (complexStructurePath upperBase.SymProduct) (Finsupp.single (q, ⟨0, self_mem_Iic⟩) 1) ∧
      ∀ (k : ℤ) (j : ↥(Iic (0 : ℤ))) (ε : LastCorner σ → ℤˣ) (n : ℤ),
        middleCoefficient s.2.2.2 upperBase.basepoint
            (fun _ => complexStructure upperBase.SymProduct) id (Finsupp.single (q, j) k) ε x v.1
              n =
          if n + (j : ℤ) = 0 then (ε v : ℤ) * k * c else 0 := by
  obtain ⟨σ, o, oβ, oγ, τ, x, q, v, c, hσ, htop, -, h⟩ :=
    FloerTheory.ContactIndependence.exists_sign_upperFinger
  refine ⟨σ, ⟨o, oβ, oγ, τ⟩, x, q, v, c, hσ, htop, fun k j ε n => ?_⟩
  have h1 := middleCoefficient_id τ upperBase.basepoint
    (fun _ => complexStructure upperBase.SymProduct) ε v n (Finsupp.single (q, j) k) x
  rw [Finsupp.sum_single_index (zero_mul _), h] at h1
  refine h1.trans ?_
  split_ifs <;> ring

/-- The first corners of triangles of a triple whose third family comes first. -/
abbrev FirstCorner (σ : TripleData lowerBase) : Type :=
  ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower))

/-- Their last corners. -/
abbrev LastCorner' (σ : TripleData lowerBase) : Type :=
  ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.upper))

/-- Systems of orientations for such a triple and triangles with the first corner `q`. -/
abbrev LowerSystem (σ : TripleData lowerBase) (q : FirstCorner σ) : Type :=
  Σ (o : lowerBase.Orientations)
    (oα : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower)))
    (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.upper))),
    TriangleOrientation oα o oγ (complexStructurePath lowerBase.SymProduct)
      (complexStructurePath lowerBase.SymProduct) (complexStructurePath lowerBase.SymProduct)
      (triangleFamilies (range ∘ σ.third) (range ∘ lowerBase.lower) (range ∘ lowerBase.upper)
        σ.marked σ.nearDiagonal σ.metric (complexStructurePath lowerBase.SymProduct)
        (complexStructurePath lowerBase.SymProduct) (complexStructurePath lowerBase.SymProduct))
      {p | ∃ k, (p, k) ∈ (Finsupp.single (q, (⟨0, self_mem_Iic⟩ : ↥(Iic (0 : ℤ))))
        (1 : ℤ)).support}

/-- The same for the lower circle, with the top generator in the first corner. -/
theorem exists_firstCoefficient_finger :
    ∃ (σ : TripleData lowerBase) (q : FirstCorner σ) (s : LowerSystem σ q)
      (x : lowerBase.Generator) (v : LastCorner' σ) (c : ℤˣ),
      σ.third = finger' ∧
      IsIntegralTopGenerator _ _ lowerBase.basepoint σ.marked s.2.1
        (complexStructurePath lowerBase.SymProduct) (Finsupp.single (q, ⟨0, self_mem_Iic⟩) 1) ∧
      ∀ (k : ℤ) (j : ↥(Iic (0 : ℤ))) (ε : LastCorner' σ → ℤˣ) (n : ℤ),
        firstCoefficient s.2.2.2 lowerBase.basepoint
            (fun _ => complexStructure lowerBase.SymProduct) id (Finsupp.single (q, j) k) ε x v.1
              n =
          if n + (j : ℤ) = 0 then (ε v : ℤ) * k * c else 0 := by
  obtain ⟨σ, o, oα, oγ, q, τ, x, v, c, hσ, htop, -, h⟩ :=
    FloerTheory.ContactIndependence.exists_sign_lowerFinger
  refine ⟨σ, q, ⟨o, oα, oγ, τ⟩, x, v, c, hσ, htop, fun k j ε n => ?_⟩
  have h1 := firstCoefficient_id τ lowerBase.basepoint
    (fun _ => complexStructure lowerBase.SymProduct) ε v n (Finsupp.single (q, j) k) x
  rw [Finsupp.sum_single_index (zero_mul _), h] at h1
  refine h1.trans ?_
  split_ifs <;> ring

end Finger

section ThreeCrossings

open FarFloer.ThreeCrossings FurtherTheory.TrefoilDiagram FurtherNotions.KnotFloer
open TopGeneratorModel (levelZero)

/-- The chain `[a, 0] + ε [c, -1]` of the crossings `a`, `b`, `c`. -/
def twoLevels (ε : ℤˣ) :
    ↥(torus firstCircles ∩ torus secondCircles) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ :=
  Finsupp.single (corner 0, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1 +
    Finsupp.single (corner 2, ⟨-1, by simp⟩) (ε : ℤ)

/-- **Example: terms at two levels.**  In the diagram with three crossings, `a`, `b`, `c`, and discs
from `a` to `b` over the basepoint and from `c` to `b` off it, the top generators are, up to sign,
`[a, 0] + [c, -1]` or `[a, 0] - [c, -1]`, by the system of orientations. -/
theorem exists_isIntegralTopGenerator_twoLevels_iff (o : CoherentOrientation
      (nearlySymmetricFor data.nearDiagonal data.metric) (torus firstCircles)
      (torus secondCircles)) :
    ∃ ε : ℤˣ, ∀ θ, IsIntegralTopGenerator firstCircles secondCircles wPoint data.marked o wavePath
      θ ↔ θ = twoLevels ε ∨ θ = -twoLevels ε := by
  classical
  obtain ⟨ε, ε', hd⟩ := exists_levelDifferential_eq o fun _ h => h
  have he : signedNonPositiveDifferential firstCircles secondCircles wPoint o wavePath =
    levelDifferential (signedCount o) (Iic 0) := rfl
  set d := levelDifferential (signedCount o) (Iic 0)
  have hne : ∀ {i j : Fin 3}, i ≠ j → corner i ≠ corner j := fun h h' => h (corner_bijective.1 h')
  -- a cycle with one term at `c` is zero
  have hc : ∀ (v : ↥(torus firstCircles ∩ torus secondCircles) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) l,
      (∀ p ∈ v.support, p = (corner 2, l)) → d v = 0 → v = 0 := fun v l hv h => by
    obtain ⟨s, rfl⟩ := Finsupp.support_subset_singleton'.1 fun p hp =>
      Finset.mem_singleton.2 (hv p hp)
    rw [(hd l s).2.2, Finsupp.single_eq_zero] at h
    rw [(mul_eq_zero.1 h).resolve_right (Units.ne_zero _), Finsupp.single_zero]
  -- boundaries are supported at `b`
  have hoff : ∀ v i l, i ≠ 1 → d v (corner i, l) = 0 := fun v i l hi => by
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, Finsupp.zero_apply]
    | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, add_zero]
    | single p r =>
      obtain ⟨y, k⟩ := p
      obtain ⟨j, rfl⟩ := corner_bijective.2 y
      have hs : ∀ m s, Finsupp.single (corner 1, m) s (corner i, l) = (0 : ℤ) := fun m s =>
        Finsupp.single_eq_of_ne fun h => hne hi (congrArg Prod.fst h)
      fin_cases j
      · exact (DFunLike.congr_fun ((hd k r).1 ⟨k - 1, Set.mem_Iic.2
          ((sub_le_self _ zero_le_one).trans k.2)⟩ rfl)
          _).trans (hs _ _)
      · exact DFunLike.congr_fun (hd k r).2.1 _
      · exact (DFunLike.congr_fun (hd k r).2.2 _).trans (hs _ _)
  set θ₀ := twoLevels (-ε * ε') with hθ₀
  have hat : θ₀ (corner 0, ⟨0, Set.mem_Iic.2 le_rfl⟩) = 1 := by
    rw [hθ₀, twoLevels, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne fun h => hne (by decide) (congrArg Prod.fst h), add_zero]
  have hdeg : ∀ i (l : ↥(Set.Iic (0 : ℤ))), θ₀ (corner i, l) ≠ 0 → (i : ℕ) + 2 * (l : ℤ) = 0 :=
    fun i l h => by
      by_contra hi
      refine h ?_
      rw [hθ₀, twoLevels, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        add_zero] <;> intro h' <;> obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h' <;>
        obtain rfl := corner_bijective.1 h1 <;> simp at hi
  have h₀ : IsIntegralTopGenerator firstCircles secondCircles wPoint data.marked o wavePath θ₀ := by
    have hcyc : d θ₀ = 0 := by
      rw [hθ₀, twoLevels, map_add, (hd _ _).1 ⟨-1, by simp⟩ rfl, (hd _ _).2.2,
        ← Finsupp.single_add, Finsupp.single_eq_zero]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp
    refine ⟨isRegular_wavePath, fun y y' _ _ => areInOneSpinClass y y', degree, 0,
      isTorsionDegree_degree, fun p hp => ⟨isTorsionGenerator _, ?_⟩, he ▸ hcyc, ?_,
      fun v hv hv' => ?_, fun e v he' hv hv' => ?_⟩
    · obtain ⟨y, l⟩ := p
      obtain ⟨i, rfl⟩ := corner_bijective.2 y
      rw [degree_corner]
      exact hdeg i l (Finsupp.mem_support_iff.1 hp)
    · rintro k ⟨v, hv⟩
      have := DFunLike.congr_fun hv (corner 0, ⟨0, Set.mem_Iic.2 le_rfl⟩)
      rw [he, hoff v 0 _ (by decide), Finsupp.smul_apply, hat, smul_eq_mul, mul_one] at this
      exact this.symm
    · -- a cycle of degree zero is the multiple by its coefficient at `[a, 0]`
      refine ⟨v (corner 0, ⟨0, Set.mem_Iic.2 le_rfl⟩), ?_⟩
      set k := v (corner 0, ⟨0, Set.mem_Iic.2 le_rfl⟩)
      rw [hc (v - k • θ₀) ⟨-1, by simp⟩ (fun p hp => ?_)
        (by rw [map_sub, map_smul, hcyc, smul_zero, sub_zero]; exact hv')]
      · exact zero_mem _
      obtain ⟨y, l⟩ := p
      obtain ⟨i, rfl⟩ := corner_bijective.2 y
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hp
      have h1 : (i : ℕ) + 2 * (l : ℤ) = 0 := by
        by_cases h : v (corner i, l) = 0
        · exact hdeg i l fun h' => hp (by rw [h, h', mul_zero, sub_zero])
        · exact degree_corner i ▸ (hv _ (Finsupp.mem_support_iff.2 h)).2
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · obtain rfl : l = ⟨0, Set.mem_Iic.2 le_rfl⟩ := Subtype.ext (by simpa using h1)
        exact absurd (by rw [hat, mul_one]; exact sub_self _) hp
      · simp at h1
        omega
      · exact Prod.ext rfl (Subtype.ext (by simp at h1; dsimp only; omega))
    · -- a cycle of higher degree is a multiple of `[b, 0]`, a boundary
      have key : ∀ p ∈ v.support, ∃ i : Fin 3, p = (corner i, ⟨0, Set.mem_Iic.2 le_rfl⟩) ∧
          ((i : ℕ) : ℤ) = e := fun p hp => by
        obtain ⟨y, l⟩ := p
        obtain ⟨i, rfl⟩ := corner_bijective.2 y
        have h1 := (hv _ hp).2
        rw [degree_corner] at h1
        have hl : (l : ℤ) ≤ 0 := l.2
        have hi := i.2
        dsimp only at h1
        exact ⟨i, Prod.ext rfl (Subtype.ext (by dsimp only; omega)), by omega⟩
      by_cases h1 : e = 1
      · have hsupp : v.support ⊆ {(corner 1, ⟨0, Set.mem_Iic.2 le_rfl⟩)} := fun p hp => by
          obtain ⟨i, rfl, hi⟩ := key p hp
          obtain rfl : i = 1 := Fin.ext (by simp; omega)
          exact Finset.mem_singleton_self _
        obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsupp
        refine ⟨Finsupp.single (corner 2, ⟨0, Set.mem_Iic.2 le_rfl⟩) (r * ε'), ?_⟩
        rw [he, (hd _ _).2.2, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          mul_one]
      · rw [hc v ⟨0, Set.mem_Iic.2 le_rfl⟩ (fun p hp => ?_) hv']
        · exact zero_mem _
        obtain ⟨i, rfl, hi⟩ := key p hp
        obtain rfl : i = 2 := Fin.ext (by simp; omega)
        rfl
  refine ⟨-ε * ε', fun θ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨k, hk, v, hv⟩ := exists_sign_of_isIntegralTopGenerator h₀ h
    rw [he] at hv
    obtain ⟨-, -, M, e, hM, hhom, -⟩ := h
    have h1 := hoff v 0 ⟨0, Set.mem_Iic.2 le_rfl⟩ (by decide)
    rw [hv, Finsupp.sub_apply, Finsupp.smul_apply, hat, smul_eq_mul, mul_one, sub_eq_zero] at h1
    have h2 := (hhom (corner 0, ⟨0, Set.mem_Iic.2 le_rfl⟩)
      (Finsupp.mem_support_iff.2 (by rw [h1]; omega))).2
    have hv0 : θ - k • θ₀ = 0 := Finsupp.ext fun ⟨y, l⟩ => by
      obtain ⟨i, rfl⟩ := corner_bijective.2 y
      by_cases hi : i = 1
      · subst hi
        obtain ⟨φ⟩ := nonempty_discClass 0 1
        have h3 := hM _ _ (isTorsionGenerator _) (isTorsionGenerator _) φ _ _
          ((isMaslovIndex_iff_height φ _).2 rfl) ((multiplicity_iff_eq φ _).2 rfl)
        simp only [height, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
        have h4 : θ₀ (corner 1, l) = 0 := by_contra fun h => by
          have := hdeg 1 l h
          simp at this
          omega
        rw [Finsupp.sub_apply, Finsupp.smul_apply, h4, smul_zero, sub_zero]
        by_contra h
        have := (hhom _ (Finsupp.mem_support_iff.2 h)).2
        dsimp only at this h2
        omega
      · exact hv ▸ hoff v i l hi
    rcases hk with rfl | rfl
    · exact .inl (by rwa [one_smul, sub_eq_zero] at hv0)
    · exact .inr (by rwa [neg_smul, one_smul, sub_neg_eq_add, add_eq_zero_iff_eq_neg] at hv0)
  · rintro (rfl | rfl)
    exacts [h₀, isIntegralTopGenerator_neg h₀]

/-- **One level counts for two degrees**: a top generator with terms at the levels `0` and `-1`, at
generators whose degrees differ by two. -/
theorem exists_isIntegralTopGenerator_degree_add_two : ∃ (D : PointedDiagram) (A : AnalyticData D)
    (i : Fin D.k) (o : CoherentOrientation (nearlySymmetricFor A.nearDiagonal A.metric)
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (θ : D.Generator × ↥(Set.Iic (0 : ℤ)) →₀ ℤ) (M : D.Generator → ℤ),
      IsIntegralTopGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w i) A.marked o J θ ∧
      IsTorsionDegree (range ∘ D.lower) (range ∘ D.upper) (D.w i) M ∧
      ∃ p ∈ θ.support, ∃ q ∈ θ.support,
        (p.2 : ℤ) = 0 ∧ (q.2 : ℤ) = -1 ∧ M q.1 = M p.1 + 2 := by
  obtain ⟨o⟩ := nonempty_orientation
  obtain ⟨ε, hε⟩ := exists_isIntegralTopGenerator_twoLevels_iff o
  have hne : corner 0 ≠ corner 2 := fun h => absurd (corner_bijective.1 h) (by decide)
  refine ⟨waves, data, 0, o, wavePath, twoLevels ε, degree, (hε _).2 (.inl rfl),
    isTorsionDegree_degree, (corner 0, ⟨0, Set.mem_Iic.2 le_rfl⟩), ?_, (corner 2, ⟨-1, by simp⟩),
    ?_, rfl, rfl, by rw [degree_corner, degree_corner]; rfl⟩
  · rw [Finsupp.mem_support_iff, twoLevels, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne fun h => hne (congrArg Prod.fst h), add_zero]
    exact one_ne_zero
  · rw [Finsupp.mem_support_iff, twoLevels, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne fun h => hne (congrArg Prod.fst h).symm, zero_add]
    exact Units.ne_zero ε

end ThreeCrossings

end FarFloer.ContactIndependence.IntegralTriangleMapSanity

namespace Supplements.IntegralTopGenerator

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence
  FarFloer.ContactIndependence.IntegralTriangleMapSanity

/-- **`U` lowers the degree by two**: it takes the homogeneous chains of degree `e` to homogeneous
chains of degree `e - 2`. -/
theorem isHomogeneousTorsionChain_lowerLevel {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S}
    {θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ} {M : ↥(torus a ∩ torus b) → ℤ} {e : ℤ}
    (h : IsHomogeneousTorsionChain a b z M e θ) :
    IsHomogeneousTorsionChain a b z M (e - 2) (lowerLevel ℤ _ (Set.Iic 0) θ) := by
  classical
  intro p hp
  rw [lowerLevel, Finsupp.linearCombination_apply] at hp
  obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hp)
  have hq' : (q.2 : ℤ) ≤ 0 := q.2.2
  have hpq := Finsupp.support_smul hpq
  rw [dif_pos (Set.mem_Iic.2 (by omega)), Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hpq
  subst hpq
  obtain ⟨h1, h2⟩ := h q hq
  exact ⟨h1, by simp only; omega⟩

/-- **Modulo two** the degree is that of `FloerAnalysis.IsHomogeneousTorsion`. -/
theorem isHomogeneousTorsion_mapRange {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S}
    {θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ} {M : ↥(torus a ∩ torus b) → ℤ} {e : ℤ}
    (h : IsHomogeneousTorsionChain a b z M e θ) :
    IsHomogeneousTorsion a b z M e (θ.mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero) :=
  fun p hp => h p (Finsupp.support_mapRange hp)

/-- **The highest degree**: `U` applied to a top generator, a chain of lower degree, is none. -/
theorem not_isIntegralTopGenerator_lowerLevel {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ℤ}
    (h : IsIntegralTopGenerator a b z B o J θ) :
    ¬ IsIntegralTopGenerator a b z B o J (lowerLevel ℤ _ (Set.Iic 0) θ) := fun h' => by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 (ne_zero_of_isIntegralTopGenerator h')
  obtain ⟨-, hconn, M, e, hM, hhom, hcyc, hne, -⟩ := h
  obtain ⟨-, -, M', e', hM', hhom', -, -, -, hmax'⟩ := h'
  have h1 := isHomogeneousTorsionChain_lowerLevel hhom p hp
  have h2 := hhom' p hp
  have key : ∀ q : ↥(torus a ∩ torus b), IsTorsionGenerator a b z q →
      M' q - M q = M' p.1 - M p.1 := fun q hq =>
    TopGeneratorSanity.sub_eq_sub hM hM' hq h1.1 (hconn q p.1 hq h1.1)
  refine one_ne_zero (hne 1 ?_)
  rw [one_smul]
  refine hmax' (e' + 2) θ (by omega) (fun q hq => ?_) hcyc
  have h3 := hhom q hq
  have := key q.1 h3.1
  exact ⟨h3.1, by omega⟩

section ThreeCrossings

open Supplements.ThreeCrossings FurtherTheory.TrefoilDiagram
open FurtherNotions.KnotFloer (wavePath)

/-- **Example: a disc over the basepoint.**  In a diagram of the three-sphere with three crossings
`a`, `b`, `c` one disc leads from `c` to `b` and one from `a` to `b`, the latter over the basepoint.
With their signs `s` and `t` the top generators are `± ([a, 0] - s t [c, -1])`. -/
theorem exists_isIntegralTopGenerator_iff_pair (A : AnalyticData exchanged)
    (o : CoherentOrientation (nearlySymmetricFor A.nearDiagonal A.metric)
      (torus (range ∘ upperCurve)) (torus (range ∘ lowerCurve))) :
    ∃ s t : ℤˣ,
      (∀ i : ↥(Set.Iic (0 : ℤ)), signedNonPositiveDifferential (range ∘ upperCurve)
        (range ∘ lowerCurve) wPoint o wavePath (Finsupp.single (corner 2, i) 1) =
          Finsupp.single (corner 1, i) (s : ℤ)) ∧
      (∀ i j : ↥(Set.Iic (0 : ℤ)), (j : ℤ) = i - 1 →
        signedNonPositiveDifferential (range ∘ upperCurve)
          (range ∘ lowerCurve) wPoint o wavePath (Finsupp.single (corner 0, i) 1) =
            Finsupp.single (corner 1, j) (t : ℤ)) ∧
      ∀ θ, IsIntegralTopGenerator (range ∘ upperCurve) (range ∘ lowerCurve) wPoint A.marked o
          wavePath θ ↔ ∃ ε : ℤˣ, θ = Finsupp.single (corner 0, ⟨0, by simp⟩) (ε : ℤ) -
            Finsupp.single (corner 2, ⟨-1, by simp⟩) (ε * (s * t) : ℤ) := by
  obtain ⟨s, t, h, hθ⟩ := exists_isIntegralTopGenerator_iff A o
  refine ⟨s, t, fun i => by simpa using h.last i 1, fun i j hj => ?_, fun θ => (hθ θ).trans ?_⟩
  · obtain rfl : j = ThreeStepChains.below i := Subtype.ext hj
    simpa using h.first i 1
  · have key : ∀ ε : ℤˣ, Finsupp.single (corner 0, ⟨0, by simp⟩) (ε : ℤ) -
        Finsupp.single (corner 2, ⟨-1, by simp⟩) (ε * (s * t) : ℤ) =
          (ε : ℤ) • ThreeStepChains.topCycle (corner 0) (corner 2) s t := fun ε => by
      rw [ThreeStepChains.topCycle, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
        smul_eq_mul, mul_one]
      rfl
    simp only [key]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
    · rintro ⟨ε, rfl⟩
      rcases Int.units_eq_one_or ε with rfl | rfl
      exacts [.inl (by simp), .inr (by simp)]

/-- That diagram has systems of orientations, hence top generators of two terms. -/
theorem exists_isIntegralTopGenerator_pair : ∃ (A : AnalyticData exchanged)
    (o : CoherentOrientation (nearlySymmetricFor A.nearDiagonal A.metric)
      (torus (range ∘ upperCurve)) (torus (range ∘ lowerCurve))) (ε : ℤˣ),
    IsIntegralTopGenerator (range ∘ upperCurve) (range ∘ lowerCurve) wPoint A.marked o wavePath
      (Finsupp.single (corner 0, ⟨0, by simp⟩) 1 -
        Finsupp.single (corner 2, ⟨-1, by simp⟩) (ε : ℤ)) := by
  obtain ⟨A, -⟩ := exists_analyticData_exchanged
  obtain ⟨o⟩ := nonempty_orientation A
  obtain ⟨s, t, -, -, h⟩ := exists_isIntegralTopGenerator_iff_pair A o
  exact ⟨A, o, s * t, (h _).2 ⟨1, by simp⟩⟩

end ThreeCrossings

end Supplements.IntegralTopGenerator

end
