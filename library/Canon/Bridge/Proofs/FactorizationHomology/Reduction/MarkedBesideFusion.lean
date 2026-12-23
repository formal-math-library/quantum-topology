/-
Unions of discs beside the marked plane as fusions of first-marked families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusedIso
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRound
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedKanExtension

/-!
# Unions of discs beside the marked plane

A union of discs beside the marked plane is the fusion of the first-marked family of the marked
plane and its discs, and every first-marked family over a surface beside the marked plane factors
through one of these fusions.
-/

universe w

open CategoryTheory Set TopologicalSpace InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor MarkedPointSurface

/-- The marked plane beside a surface without marks, functorially in the surface. -/
abbrev besideMarked : Surface.{w + 1} false ⥤ coveringClass.{w + 1}.Wide :=
  besideFunctor markedPlane

end FactorizationHomology.Bridge

end
