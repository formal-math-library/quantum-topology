/-
Decorated cobordisms of the other part of the library entered and left through surfaces without points.
-/
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Monoidal

/-!
# Changing surfaces without points

Two surfaces without points of the other part of the library differ by one relabelling only, so a cobordism
that begins or ends at one of them counts as one at any other, and composites follow.

## Main results

* `Canon.DecoratedCobordism.IsDiffeomorphic.changeEmptyIn`,
  `Canon.DecoratedCobordism.IsComposite.changeEmptyIn`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace CGP.DecoratedSurface

/-- A surface without points stays one in the other part of the library. -/
instance isEmpty_carrier_toOther {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)
    [IsEmpty S.surface.carrier] : IsEmpty S.toOther.surface.carrier :=
  inferInstanceAs (IsEmpty S.surface.carrier)

end CGP.DecoratedSurface

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

/-- The relabelling of two surfaces without points. -/
private def DecoratedSurface.Relabelling.betweenEmpty (A B : DecoratedSurface r)
    [IsEmpty A.surface.carrier] [IsEmpty B.surface.carrier] : Relabelling A B :=
  Relabelling.ofIsEmpty
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := isEmptyElim
      contMDiff_invFun := isEmptyElim }
    isEmptyElim

namespace DecoratedCobordism

open DecoratedSurface

variable {A B S T : DecoratedSurface r} [IsEmpty A.surface.carrier] [IsEmpty B.surface.carrier]

/-- Diffeomorphic cobordisms stay so when entered from another surface without points. -/
theorem IsDiffeomorphic.changeEmptyIn {M N : DecoratedCobordism A T} (h : M.IsDiffeomorphic N) :
    (M.changeEmptyIn (B := B)).IsDiffeomorphic N.changeEmptyIn :=
  let L := Relabelling.betweenEmpty B A
  ((isDiffeomorphic_relabelIn_changeEmptyIn M L).symm.trans (h.relabelIn L)).trans
    (isDiffeomorphic_relabelIn_changeEmptyIn N L)

/-- Entering from another surface without points commutes with composition. -/
theorem IsComposite.changeEmptyIn {M : DecoratedCobordism A S} {N : DecoratedCobordism S T}
    {K : DecoratedCobordism A T} (h : IsComposite M N K) :
    IsComposite (M.changeEmptyIn (B := B)) N K.changeEmptyIn := by
  let L := Relabelling.betweenEmpty B A
  exact (h.relabelIn exists_isComposite (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
    isComposite_identityCylinder_left L).of_isDiffeomorphic
      (isDiffeomorphic_relabelIn_changeEmptyIn M L) (isDiffeomorphic_refl N)
      (isDiffeomorphic_relabelIn_changeEmptyIn K L)

end DecoratedCobordism

end Canon

end
