/-
Partners of the coherent systems of based diagrams with marks, with the groups of all levels.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.FilteredMatching
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups

/-!
# Partners for diagrams with marks

A based diagram with basepoints `w` may carry further marks `z` off its circles.  A graded part is a
set of generators which no class of disks leaves, with a Maslov and an Alexander grading: along a
class with Maslov index `μ` they fall by `μ - 2 n_w` and by `n_z - n_w`.  The signed hat complex,
which counts the disks that avoid `w`, does not raise the Alexander grading on it.  So the
generators whose Alexander gradings lie in an order-connected set of integers give a group in every
Maslov grading.  For all integers these are the groups of the disks that avoid `w`, for one integer
those of the disks that avoid `w` and `z`.

A marked diagram has partners for another one when every coherent system of the second has one of
the first with the same groups of all graded parts, for generic paths.

## Main definitions

* `ComparisonTheorems.HatHomology.GradedPart D z`: the graded parts.
* `ComparisonTheorems.HatHomology.GradedPart.HaveSameGroups`: systems and paths with the same groups.
* `ComparisonTheorems.HatHomology.HasPartners P Q`: the relation.
* `ComparisonTheorems.HatHomology.IsPathIndependent P`: the groups do not depend on paths and data.

## Main results

* `ComparisonTheorems.HatHomology.HasPartners.trans`: transitivity.
* `ComparisonTheorems.HatHomology.hasPartners_of_pairs`: partners from single pairs of paths.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FarFloer.Based

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- A *graded part* of the diagram `D` with the marks `z`: a set of generators that no class of
disks leaves, with a Maslov grading and an Alexander grading. -/
structure GradedPart (D : BasedDiagram) (z : Finset D.Surface) where
  /-- The generators. -/
  gens : Set D.Generator
  /-- The Maslov grading. -/
  maslov : D.Generator → ℤ
  /-- The Alexander grading. -/
  alexander : D.Generator → ℤ
  /-- No class of disks leaves the part. -/
  mem_of_class : ∀ {x y : D.Generator}, WhitneyClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 → x ∈ gens → y ∈ gens
  /-- The gradings along a class of disks with a Maslov index and a domain. -/
  sub_eq : ∀ {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ} {f : D.Surface → ℤ}, x ∈ gens →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      maslov x - maslov y = μ - 2 * ∑ i, f (D.w i) ∧
        alexander x - alexander y = ∑ p ∈ z, f p - ∑ i, f (D.w i)

namespace GradedPart

variable {D : BasedDiagram} {z : Finset D.Surface} (N : GradedPart D z)

/-- The generators of the part whose Alexander gradings lie in `U`. -/
def levels (U : Set ℤ) : Set ↥(univ : Set D.Generator) :=
  {x | x.1 ∈ N.gens ∧ N.alexander x.1 ∈ U}

/-- The homology, in Maslov grading `m`, of the signed hat complex on the generators of the part
whose Alexander gradings lie in `U`. -/
abbrev group {A : AnalyticData D} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (U : Set ℤ)
    (m : ℤ) : Type :=
  partHomology (hatSigned o J) (N.levels U) (fun x => N.maslov x.1) m

/-- Two systems with two paths have the same groups on two graded parts. -/
def HaveSameGroups {A : AnalyticData D} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {D' : BasedDiagram} {z' : Finset D'.Surface} (N' : GradedPart D' z') {A' : AnalyticData D'}
    (o' : Systems A')
    (J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)) : Prop :=
  ∀ U : Set ℤ, U.OrdConnected → ∀ m, Nonempty (N.group o J U m ≃ₗ[ℤ] N'.group o' J' U m)

end GradedPart

/-- A based diagram with finitely many further marks. -/
abbrev MarkedDiagram : Type 1 :=
  Σ D : BasedDiagram, Finset D.Surface

/-- The diagram `P` *has partners* for `Q`: every coherent system of `Q` has one of `P`, chosen
before the paths and the gradings, such that every graded part of `Q` has one of `P` with the same
groups for generic paths. -/
def HasPartners (P Q : MarkedDiagram) : Prop :=
  ∀ (A : AnalyticData P.1) (A' : AnalyticData Q.1) (o' : Systems A'), ∃ o : Systems A,
    ∀ N' : GradedPart Q.1 Q.2, ∃ N : GradedPart P.1 P.2,
      A'.HoldsForGenericPath fun J' => A.HoldsForGenericPath fun J =>
        N'.HaveSameGroups o' J' N o J

/-- Partners compose through a middle diagram. -/
theorem HasPartners.trans {P Q S : MarkedDiagram} (h : HasPartners P Q) (h' : HasPartners Q S) :
    HasPartners P S := fun A A'' o'' => by
  obtain ⟨A'⟩ := nonempty_analyticData Q.1
  obtain ⟨o', ho'⟩ := h' A' A'' o''
  obtain ⟨o, ho⟩ := h A A' o'
  refine ⟨o, fun N'' => ?_⟩
  obtain ⟨N', hN'⟩ := ho' N''
  obtain ⟨N, hN⟩ := ho N'
  refine ⟨N, NearlySymmetricData.HoldsForGenericPath.mono hN' fun J'' hJ'' => ?_⟩
  obtain ⟨J', hJ', e⟩ := A'.exists_of_holdsForGenericPath hN hJ''
  exact NearlySymmetricData.HoldsForGenericPath.mono hJ' fun J f U hU m =>
    ⟨(e U hU m).some.trans (f U hU m).some⟩

/-- The groups of the marked diagram `P` *do not depend on paths and data*: for any two data every
system of one has a system of the other with the same groups of every graded part. -/
def IsPathIndependent (P : MarkedDiagram) : Prop :=
  ∀ (A A' : AnalyticData P.1) (o' : Systems A'), ∃ o : Systems A, ∀ N : GradedPart P.1 P.2,
    A'.HoldsForGenericPath fun J' => A.HoldsForGenericPath fun J => N.HaveSameGroups o' J' N o J

/-- **Partners from pairs of paths.**  For diagrams whose groups do not depend on paths and data it
is enough that, for one choice of data, every system of the second has one of the first with the
same groups at some pair of paths in any two generic sets. -/
theorem hasPartners_of_pairs {P Q : MarkedDiagram} (hP : IsPathIndependent P)
    (hQ : IsPathIndependent Q) (A : AnalyticData P.1) (A' : AnalyticData Q.1)
    (h : ∀ o' : Systems A', ∃ o : Systems A, ∀ N' : GradedPart Q.1 Q.2, ∃ N : GradedPart P.1 P.2,
      ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
        ∃ J J', Good J ∧ Good' J' ∧ N'.HaveSameGroups o' J' N o J) : HasPartners P Q :=
  fun B B' u' => by
  obtain ⟨o', hu'⟩ := hQ A' B' u'
  obtain ⟨o, ho⟩ := h o'
  obtain ⟨u, hu⟩ := hP B A o
  refine ⟨u, fun N' => ?_⟩
  obtain ⟨N, hN⟩ := ho N'
  refine ⟨N, NearlySymmetricData.HoldsForGenericPath.mono (hu' N') fun K' hK' => ?_⟩
  obtain ⟨J, J', hJ, e', f⟩ := hN _ _ (hu N) hK'
  exact NearlySymmetricData.HoldsForGenericPath.mono hJ fun K e U hU m =>
    ⟨((e' U hU m).some.trans (f U hU m).some).trans (e U hU m).some⟩

end ComparisonTheorems.HatHomology

end
