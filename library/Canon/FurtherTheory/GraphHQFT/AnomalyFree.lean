/-
Anomaly free modular crossed categories and their canonical rank.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.TensorCat.ModularGraded

/-!
# Anomaly free modular categories

## Main definitions

* `FurtherTheory.IsAnomalyFree`: a `G`-modular category with `Δ₊ = Δ₋`.
* `FurtherTheory.IsAnomalyFree.canonicalRank`: the common value `Δ`.
-/

universe w w' v u

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- A `G`-modular category is **anomaly free** if the Gauss sums `Δ₊` and `Δ₋` of its neutral
component are equal.

See more: turaev-virelizier-3-dimensional-homotopy p.8
See more: turaev-virelizier-3-dimensional-homotopy p.7 -/
structure IsAnomalyFree (S : BraidedGCrossed k G C) : Prop where
  /-- The category is `G`-modular. -/
  isModularGraded : IsModularGraded S
  /-- The two sums over a set of representatives of the simple objects of degree `1` agree. -/
  neutralGaussSum_eq : ∀ {n : ℕ} {I : Fin n → C} (hI : S.grading.IsRepresentativeSimples k 1 I),
    neutralGaussSum S I hI.mem true = neutralGaussSum S I hI.mem false

/-- The **canonical rank** `Δ = Δ₊ = Δ₋` of an anomaly free `G`-modular category.

See more: turaev-virelizier-3-dimensional-homotopy p.8
Convention: the sum is taken over one set of representatives of the simple objects, chosen once for all. -/
def IsAnomalyFree.canonicalRank {S : BraidedGCrossed k G C} (hS : IsAnomalyFree S) : k :=
  let h := hS.isModularGraded.isFusionGraded.exists_representativeSet.choose_spec.choose_spec
  neutralGaussSum S _ (h.isRepresentativeSimples 1).mem true

end FurtherTheory
