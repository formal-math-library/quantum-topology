import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators


open CategoryTheory MonoidalCategory ClosedOrientedManifold

noncomputable section

universe u

namespace OpenClosedCobordismCategory

open OpenClosedObject OpenClosedGenerator

variable (C : OpenClosedCobordismCategory.{u, 0} Unit)

def IsOpenWindow (f : Hom.{u} (ofSeq [1].get) (ofSeq [1].get)) : Prop :=
  ∃ d m, comulOpen.IsRealisedBy d ∧ mulOpen.IsRealisedBy m ∧ C.comp d m = f

end OpenClosedCobordismCategory

namespace ClosedOrientedManifold.DisjointUnionMonoidal

variable {C : OrientedBordismCategory.{u} 1} {S : DisjointUnionMonoidal C}

def IsElementaryClass (j k : ℕ) {Y Y' : S.Cob} (f : Y ⟶ Y') : Prop :=
  ∃ W : Cobordism Y Y', W.IsElementary j k ∧ W.toClass = f

end ClosedOrientedManifold.DisjointUnionMonoidal
