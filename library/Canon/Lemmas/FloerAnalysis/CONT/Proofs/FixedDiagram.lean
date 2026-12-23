/-
Two paths of one diagram that are regular for the hat complex give equivalent hat complexes.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantMember
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegularComplex
import Canon.Lemmas.FloerAnalysis.CONT.RegularFamily
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget

/-!
# The fixed diagram

At paths regular for the hat complex the index one counts are finite and the index bounds hold,
so a joining family with regular solutions makes the two hat complexes equivalent.

## Main results

* `FloerAnalysis.AnalyticData.areEquivalent_of_isHatRegular`: the equivalence, from a regular
  family.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.AnalyticData

open Continuation (IsPathJoining discs IsRegularMember)
open TR (lowerTorus upperTorus)

variable {D : PointedDiagram}

/-- The classes of Whitney discs between two generators. -/
private abbrev Cls (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)

/-- The classes of a given index that avoid the basepoints. -/
private abbrev Avoids {x y : D.Generator} (μ : ℤ) (φ : Cls x y) : Prop :=
  IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ

/-- The solutions of a class. -/
private abbrev Members
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x y : D.Generator} (φ : Cls x y) :=
  discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d) φ

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Two paths regular for the hat complex are equivalent**, class by class, when a family whose
non-constant solutions are regular joins them. -/
theorem areEquivalent_of_isHatRegular (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D.IsAdmissible) (hr₀ : D.IsHatRegular p J₀) (hr₁ : D.IsHatRegular p J₁)
    (h : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → ∀ u ∈ Members K φ,
        (∃ c c', u c ≠ u c') → IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (z : Finset D.Surface) :
    AreHatEquivalent D J₀ z D J₁ z ∧ HaveIsomorphicClasses D J₀ J₁ := by
  have hJ₀ : A.IsPath J₀ := h.eq_bot (-1) le_rfl ▸ hK (-1)
  have hJ₁ : A.IsPath J₁ := h.eq_top 1 le_rfl ▸ hK 1
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  have hI := A.hasDiscIndex hp hp'
  have he := Tg.isClosedEmbedding.isEmbedding
  have hmem : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → ∀ u ∈ Members K φ,
        IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u := fun x y φ hf u hu =>
    Continuation.isRegularMember_of_nonconstant
      (Continuation.isRegularMember_const A.toNearlySymmetricData hp hp' h hK x) hu
      (hreg x y φ hf u hu)
  exact areEquivalent_of_regularFamily A hp hp' hD h hK z
    (A.hatComplex_of_isHatRegular hp hp' hD hJ₀ hr₀).2.1
    (A.hatComplex_of_isHatRegular hp hp' hD hJ₁ hr₁).2.1
    (fun x y => (A.finite_classes_of_isPath hJ₀ hD x y 1).subset
      fun φ hφ => ⟨hφ.1.1, hφ.1.2, hφ.2⟩)
    (fun _ _ _ hφ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ₀ hr₀ hφ.1 hφ.2)
    (fun x y => (A.finite_classes_of_isPath hJ₁ hD x y 1).subset
      fun φ hφ => ⟨hφ.1.1, hφ.1.2, hφ.2⟩)
    (fun _ _ _ hφ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ₁ hr₁ hφ.1 hφ.2)
    (fun _ _ _ hf _ hu hn _ hμ => A.one_le_index_of_isHatRegular hp hp' hJ₀ hr₀ hf hu hn hμ)
    (fun _ _ _ hf _ hu hn _ hμ => A.one_le_index_of_isHatRegular hp hp' hJ₁ hr₁ hf hu hn hμ)
    hmem
    (fun _ _ _ _ hu _ _ _ _ _ _ hc _ hξ hs _ hμ =>
      Continuation.finrank_ker_of_surjective h hK hp hp' hu hc hξ hs hμ)
    Tg
    (fun _ _ _ _ φ ψ hφ hψ hχ r hr q hq => by
      obtain ⟨-, hw, -, hhol⟩ := id hr
      obtain ⟨hsm, hends⟩ :=
        isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hw hhol
      exact Continuation.exists_gluing_disc_member h hK hp hp' hI he hφ.2 hχ hr hsm hends
        (A.isRegularDisc_of_isMaslovIndex hJ₀ hr₀ hφ.1 hφ.2 one_ne_zero hr) hq
        (hmem _ _ ψ hψ.1 q hq) hψ.2)
    (fun _ _ _ _ φ ψ hφ hψ hχ q hq r hr => by
      obtain ⟨-, hw, -, hhol⟩ := id hr
      obtain ⟨hsm, hends⟩ :=
        isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₁ hw hhol
      exact Continuation.exists_gluing_member_disc h hK hp hp' hI he hψ.2 hχ hq
        (hmem _ _ φ hφ.1 q hq) hφ.2 hr hsm hends
        (A.isRegularDisc_of_isMaslovIndex hJ₁ hr₁ hψ.1 hψ.2 one_ne_zero hr))

end FloerAnalysis.AnalyticData
