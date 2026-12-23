/-
A regular joining family makes the link minus complexes of its ends equivalent up to shifts.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Continuation.Equivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Joining
import Canon.Lemmas.FloerAnalysis.MINUS.DifferentialLaws

/-!
# Continuation for any number of pairs of basepoints

The solutions of index zero of a regular joining family, counted with their multiplicities at the
numbered basepoints, give a chain map between the link minus complexes of the two paths, and on a
valid diagram an equivalence up to shifts when the squares vanish.

## Main results

* `FloerAnalysis.Link.Continuation.map_comp_differential_of_joining`: the chain map.
* `FloerAnalysis.Link.Continuation.scalar_eq_of_joining`: the multiples in the squares agree.
* `FloerAnalysis.Link.Continuation.areRelativelyEquivalent_of_joining`: the equivalence.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- The minus complex of a path of structures is filtered for every relative grading, when its
discs of index one are finitely many and its square vanishes. -/
theorem LinkPointed.IsRelativeGrading.isFilteredComplex {M : P.D.Generator → ℤ}
    {L : P.D.Generator → Fin r → ℚ} (h : P.IsRelativeGrading comp M L)
    (hz : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (A : AnalyticData P.D)
    {J : P.Path} (hJ : A.IsPath J)
    (hfin : ∀ x y : P.D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) J x.1 y.1))
    (hsq : P.differential J ∘ₗ P.differential J = 0) :
    Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp L) (P.differential J) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  refine MinusDifferential.isFilteredComplex (w := P.w) (z := P.z) comp M L hfin h.1 h.2 ?_ hsq
  rintro x y φ ⟨-, u, hu, -⟩ i
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (hz i)
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ
  exact ⟨m, GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (hz i) hm, hm⟩

namespace Continuation

open MinusContinuation (IsRegularJoining Members)

variable {A : AnalyticData P.D} {K : ℝ → P.Path} {J₀ J₁ : P.Path} {W : Type*} [MetricSpace W]
  {e : SymmetricProductSpace P.D.Surface P.D.d → W} (H : IsRegularJoining A K J₀ J₁ e)
include H

/-- **The chain map of a regular joining family**, with all multiplicities at the basepoints. -/
theorem map_comp_differential_of_joining (he : IsEmbedding e) :
    P.differential J₁ ∘ₗ map (Members K) = map (Members K) ∘ₗ P.differential J₀ := by
  have hJ₀ : A.IsPath J₀ := H.joins.eq_bot (-1) le_rfl ▸ H.isPath (-1)
  have hJ₁ : A.IsPath J₁ := H.joins.eq_top 1 le_rfl ▸ H.isPath 1
  have horb : ∀ {J : P.Path}, A.IsPath J → ∀ (x y : P.D.Generator) (φ : Cls x y),
      (Orbits J φ).Nonempty → ∀ i, ∃ n, 0 ≤ n ∧ Mult i φ n := by
    rintro J hJ x y φ ⟨-, u, hu, -⟩ i
    obtain ⟨n, hn, -⟩ := existsUnique_mult i φ
    exact ⟨n, GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu
      (P.w_mem_offCurves i) hn, hn⟩
  refine map_comp_differential H.finite_bot H.finite_top (horb hJ₀) (horb hJ₁)
    H.finite_mem (fun x y φ h i => ?_) (H.natCard_broken_pairs he)
  obtain ⟨f, hf, hf0⟩ := H.exists_nonneg_domain h
  exact ⟨f (P.w i), hf0 _ (P.w_mem_offCurves i), (hf _ (P.w_mem_offCurves i) _).2 rfl⟩

/-- The constant term at a generator of its image is one in an admissible diagram. -/
theorem coeff_zero_map_self_of_joining (hD : P.D.IsAdmissible) (x : P.D.Generator) :
    MvPolynomial.coeff 0 (map (Members K) (Finsupp.single x 1) x) = 1 := by
  refine coeff_zero_map_self H.finite_mem (fun y => ?_) x
  have h := natCard_continuation_self A.toNearlySymmetricData hD
    (J := fun s t => K t s) H.joins.isAlmostComplexFamily H.isPath H.eq_clamp
    (fun G p q φ u hu => H.energy_ne_top G hu) y
  exact (congrArg (Nat.cast (R := ZMod 2)) h).trans Nat.cast_one

/-- **The multiples in the squares agree** at the two ends. -/
theorem scalar_eq_of_joining (he : IsEmbedding e) (hD : P.D.IsAdmissible)
    {u u' : P.D.Generator → MvPolynomial (Fin k) (ZMod 2)}
    (hu : ∀ x, P.differential J₀ (P.differential J₀ (Finsupp.single x 1)) = Finsupp.single x (u x))
    (hu' : ∀ x, P.differential J₁ (P.differential J₁ (Finsupp.single x 1)) =
      Finsupp.single x (u' x))
    (x : P.D.Generator) : u x = u' x :=
  scalar_eq (map_comp_differential_of_joining H he) (coeff_zero_map_self_of_joining H hD) hu hu' x

/-- **Continuation up to shifts.**  The minus complexes at the two ends of a regular joining
family on a valid diagram are equivalent up to shifts when their squares vanish. -/
theorem areRelativelyEquivalent_of_joining (he : IsEmbedding e) (hP : P.IsValid comp)
    (hsq₀ : P.differential J₀ ∘ₗ P.differential J₀ = 0)
    (hsq₁ : P.differential J₁ ∘ₗ P.differential J₁ = 0) :
    LinkPointed.AreRelativelyEquivalent comp P J₀ P J₁ := by
  intro M L hML M' L' hML'
  obtain ⟨a, b, ha, hb⟩ := hML'.exists_eq_shift hP hML
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb]
  have hJ₀ : A.IsPath J₀ := H.joins.eq_bot (-1) le_rfl ▸ H.isPath (-1)
  have hJ₁ : A.IsPath J₁ := H.joins.eq_top 1 le_rfl ▸ H.isPath 1
  have : CompactSpace (SymmetricProductSpace P.D.Surface P.D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace P.D.Surface P.D.d)
    (E := Fin P.D.d → ℂ)
  exact filteredHomotopyEquivalent hP.isAdmissible hML
    (hML.isFilteredComplex hP.z_mem_offCurves A hJ₀ H.finite_bot hsq₀)
    (hML.isFilteredComplex hP.z_mem_offCurves A hJ₁ H.finite_top hsq₁)
    hP.z_mem_offCurves H.finite_mem (fun x y φ h => H.exists_nonneg_domain h)
    (fun x y φ f ⟨u, hu⟩ hf hf0 => Subtype.ext (eq_const_of_continuation A.toNearlySymmetricData
      (J := fun s t => K t s) G H.isPath H.eq_clamp hu (H.energy_ne_top G hu) hf hf0).2)
    (coeff_zero_map_self_of_joining H hP.isAdmissible) (map_comp_differential_of_joining H he)

end Continuation

end FloerAnalysis.Link

end
