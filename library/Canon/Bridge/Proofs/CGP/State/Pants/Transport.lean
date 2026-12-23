import Canon.Bridge.Proofs.CGP.State.Pants.Laws
import Canon.Bridge.Proofs.CGP.State.Recolour.Composite
import Canon.Bridge.Proofs.CGP.State.Reflect.Sum
import Canon.Bridge.Proofs.CGP.State.RelabelProduct
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyCylinderMaps

/-!
# Reflecting and recolouring as a transport

Reflection followed by recolouring respects diffeomorphisms, composites, identity cylinders,
relabellings and disjoint sums.

## Main definitions

* `Canon.CobordismTransport.reflectRecolour`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface
open UnrolledWeightModule (Recolouring)

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

/-- Two reflected and recoloured surfaces side by side are their union, reflected and
recoloured. -/
def reflectRecolourSum (S T : DecoratedSurface r) (θ : Recolouring r) :
    Relabelling ((S.reflect.recolour θ).disjointUnion (T.reflect.recolour θ))
      ((S.disjointUnion T).reflect.recolour θ) :=
  (Relabelling.recolourUnion S.reflect T.reflect θ).symm.trans ((reflectSum S T).recolour θ)

/-- The empty surface is its reflection recoloured. -/
def emptyReflectRecolour (θ : Recolouring r) :
    Relabelling (DecoratedSurface.empty r) ((DecoratedSurface.empty r).reflect.recolour θ) :=
  haveI : IsEmpty (DecoratedSurface.empty r).surface.carrier := inferInstanceAs (IsEmpty Empty)
  haveI : IsEmpty ((DecoratedSurface.empty r).reflect.recolour θ).surface.carrier :=
    inferInstanceAs (IsEmpty Empty)
  Relabelling.ofIsEmpty (Diffeomorph.refl _ _ _) fun x ↦ isEmptyElim x

end DecoratedSurface

/-- Reflection followed by recolouring, as a transport of cobordisms. -/
def CobordismTransport.reflectRecolour (θ : Recolouring r) : CobordismTransport r where
  obj S := S.reflect.recolour θ
  map M := M.reflect.recolour θ
  map_isDiffeomorphic h := h.reflect.recolour θ
  map_isComposite h := h.reflect.recolour θ
  map_identity S :=
    (S.isDiffeomorphic_reflect_identityCylinder.recolour θ).trans
      (isDiffeomorphic_recolour_identityCylinder θ)
  mapLabel L := L.reflect.recolour θ
  map_relabelIn M L := (isDiffeomorphic_reflect_relabelIn M L).recolour θ
  map_relabel M L := (isDiffeomorphic_reflect_relabel M L).recolour θ
  pair S T := reflectRecolourSum S T θ
  empty := emptyReflectRecolour θ
  map_disjointSum {S T S' T'} M N := by
    let X := (M.reflect.disjointSum N.reflect).recolour θ
    let v := (reflectSum T T').recolour θ
    have h := (isDiffeomorphic_reflect_disjointSum M N).recolour θ
    rw [recolour_relabel, recolour_relabelIn] at h
    refine ((h.relabelIn (reflectRecolourSum S S' θ)).trans ?_)
    refine ((isDiffeomorphic_relabelIn_relabel X _ v).relabelIn _).trans ?_
    refine (isDiffeomorphic_relabelIn_relabelIn (X.relabel v) _ _).trans ?_
    refine (isDiffeomorphic_relabelIn_congr (X.relabel v)
      (L' := (Relabelling.recolourUnion S.reflect S'.reflect θ).symm) fun _ ↦ rfl).trans ?_
    refine IsDiffeomorphic.trans ?_
      ((isDiffeomorphic_recolour_disjointSum θ M.reflect N.reflect).relabel _)
    refine IsDiffeomorphic.trans ?_ (isDiffeomorphic_relabelIn_relabel _ _ _).symm
    refine IsDiffeomorphic.relabelIn ?_ _
    refine IsDiffeomorphic.trans ?_ (isDiffeomorphic_relabel_relabel X _ _).symm
    exact isDiffeomorphic_relabel_congr X fun _ ↦ rfl
  pair_sumAssoc R S T x := by
    rcases x with (x | x) | x <;> rfl
  pair_sumAssoc_symm R S T x := by
    rcases x with x | x | x <;> rfl
  pair_sumEmpty_symm S x := rfl
  pair_ofEmptyLeft S x := rfl

end Canon

end
