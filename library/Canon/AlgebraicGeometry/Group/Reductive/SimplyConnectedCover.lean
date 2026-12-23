import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Canon.AlgebraicGeometry.Group.Reductive

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

/-- `φ : G' → G` is a central isogeny: surjective on `K̄`-points, with finitely many `K̄`-points in
its kernel, and scheme-theoretically central kernel (`ker φ(R) ⊆ Z(G')(R)` for every `R`).
See more: glc-v-multiplicity-one, §2.3.8.
Catalogue: rt-con-simply-connected-cover. -/
def IsCentralIsogeny {G' G : CommAlgCat.{u} K ⥤ GrpCat.{u}} (φ : G' ⟶ G) : Prop :=
  Function.Surjective (φ.app K̄).hom ∧ Finite (φ.app K̄).hom.ker ∧
    ∀ R, (φ.app R).hom.ker ≤ AlgebraicGroup.center G' R

end AlgebraicGeometry.AffineGroupScheme
