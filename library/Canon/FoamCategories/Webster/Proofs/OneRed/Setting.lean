/-
The corner of the diagrams with one red strand that end with a black strand.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.GradedCorner
import Canon.Lemmas.FloerLinks.Homology.BoundedResolution
import Canon.Lemmas.GradedModule.Abelian
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedCorner
import Canon.GradedModule.Restriction

/-!
# One red strand and the corner with a black strand on the right

Among the Stendhal diagrams with one red strand, the corner of the triples whose rightmost strand
is black maps onto the cyclotomic quotient. Resolutions of slope one over the corner are the
input of those over the quotient.

## Main definitions

* `FloerLinks.Webster.OneRed.endsBlack`: the idempotent of these triples.
* `FloerLinks.Webster.OneRed.cornerDegree`: the grading of its corner.
* `FloerLinks.Webster.OneRed.IsLowFinite`: finitely generated modules that vanish up to a
  degree.
* `FloerLinks.Webster.OneRed.HasCornerResolutions`: finite-dimensional modules over the corner
  have resolutions of the given slope.
-/

noncomputable section

universe u v w

open CategoryTheory
open scoped Classical

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (ν : I →₀ ℕ)

/-- The sum of the idempotents of the triples whose rightmost strand is black. -/
def endsBlack : StendhalAlgebra P lam ν :=
  ∑ w ∈ Finset.univ.filter (fun w : Triple ν 1 => w.1.getLast? ≠ some none),
    StendhalAlgebra.e P lam w

/-- The sum of these orthogonal idempotents is one. -/
theorem isIdempotentElem_endsBlack : IsIdempotentElem (endsBlack P lam ν) := by
  show endsBlack P lam ν * endsBlack P lam ν = endsBlack P lam ν
  rw [endsBlack, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single w]
  · exact StendhalAlgebra.e_mul_self P lam w
  · exact fun z _ hz => StendhalAlgebra.e_mul_of_ne P lam hz.symm
  · exact fun h => absurd hw h

/-- The idempotent has degree zero. -/
theorem endsBlack_mem_degreePiece :
    endsBlack P lam ν ∈ StendhalAlgebra.degreePiece P lam ν 0 :=
  sum_mem fun w _ => Submodule.subset_span (Stendhal.HasDegree.e w)

/-- The corner of the triples whose rightmost strand is black. -/
abbrev CornerRing : Type (max u v) := (isIdempotentElem_endsBlack P lam ν).Corner

/-- The grading of the corner. -/
abbrev cornerDegree : ℤ → Submodule k (CornerRing P lam ν) :=
  cornerPiece (StendhalAlgebra.degreePiece P lam ν) (isIdempotentElem_endsBlack P lam ν)
    (endsBlack_mem_degreePiece P lam ν)

/-- The finitely generated graded modules that vanish in all degrees up to `m`. -/
def IsLowFinite {A : Type w} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℤ → σ) [GradedRing 𝒜] (m : ℤ) : ObjectProperty (GradedModuleCatB 𝒜) :=
  fun M => Module.Finite A M ∧ ∀ j ≤ m, M.deg j = ⊥

/-- Every finite-dimensional module over the corner that vanishes up to `m` has a resolution by
finitely generated projectives whose `p`-th term vanishes up to `m - c + p s`, with one `c`. -/
def HasCornerResolutions (s : ℤ) : Prop :=
  ∃ c : ℤ, ∀ (m : ℤ) (X : GradedModuleCatB (cornerDegree P lam ν)),
    GradedModuleCatB.isFiniteDimensional k (cornerDegree P lam ν) X → (∀ j ≤ m, X.deg j = ⊥) →
      FloerLinks.IsResolvable (IsLowFinite (cornerDegree P lam ν)) s (m - c) X

end FloerLinks.Webster.OneRed

end
