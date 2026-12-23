/-
Disjoint unions of surfaces and bordisms with p₁-structure.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.P1.EndVector
import Canon.Lemmas.Bordism.P1.Sum

/-!
# Disjoint unions of surfaces and bordisms with `p₁`-structure

The disjoint union of two surfaces, or of two bordisms, carries the `p₁`-structure that is given on
both parts.

## Main definitions

* `BordismB.P1Surface.sum M N`, `BordismB.P1Cobordism.sum W W'`: disjoint unions.
* `BordismB.P1Surface.empty`: the empty surface.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace BordismB

namespace P1Surface

/-- The disjoint union of two surfaces with `p₁`-structure. -/
def sum (M N : P1Surface) : P1Surface :=
  ⟨M.manifold.sum N.manifold, M.p1Structure.sum N.p1Structure⟩

/-- The empty surface with its only `p₁`-structure. -/
def empty : P1Surface where
  manifold := ClosedOrientedManifold.empty 2
  p1Structure :=
    { toFun := fun x => isEmptyElim x
      continuous_toFun := continuous_iff_continuousAt.2 fun q => isEmptyElim q.2.proj
      add_finrank := by simp
      det_sign := fun x => isEmptyElim x }

instance : IsEmpty empty.manifold.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

end P1Surface

/-- The disjoint union of two bordisms with `p₁`-structure. -/
def P1Cobordism.sum {M N M' N' : P1Surface} (W : P1Cobordism M N) (W' : P1Cobordism M' N') :
    P1Cobordism (M.sum M') (N.sum N') where
  bordism := W.bordism.sum W'.bordism
  p1Structure := W.p1Structure.sum W'.p1Structure
  restrict_inCollar
    | Sum.inl y, u => (congrArg (fun v => W.p1Structure.toFun _ (0, v))
        (stableEndMap_sumCollar_inl W.bordism.isLocalDiffeomorph_inCollar
          W'.bordism.isLocalDiffeomorph_inCollar 1 y u)).trans (W.restrict_inCollar y u)
    | Sum.inr y, u => (congrArg (fun v => W'.p1Structure.toFun _ (0, v))
        (stableEndMap_sumCollar_inr W.bordism.isLocalDiffeomorph_inCollar
          W'.bordism.isLocalDiffeomorph_inCollar 1 y u)).trans (W'.restrict_inCollar y u)
  restrict_outCollar
    | Sum.inl y, u => (congrArg (fun v => W.p1Structure.toFun _ (0, v))
        (stableEndMap_sumCollar_inl W.bordism.isLocalDiffeomorph_outCollar
          W'.bordism.isLocalDiffeomorph_outCollar (-1) y u)).trans (W.restrict_outCollar y u)
    | Sum.inr y, u => (congrArg (fun v => W'.p1Structure.toFun _ (0, v))
        (stableEndMap_sumCollar_inr W.bordism.isLocalDiffeomorph_outCollar
          W'.bordism.isLocalDiffeomorph_outCollar (-1) y u)).trans (W'.restrict_outCollar y u)

end BordismB
