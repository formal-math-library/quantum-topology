import Canon.Lemmas.CobordismLow.Transfer.DisjUnion
import Canon.Lemmas.CobordismLow.Transfer.Relabelling

/-!
# Functoriality of unions of bijections and relabellings

Unions of identities are identities and unions of composites of bijections are composites of unions.

## Main results

* `CobordismLow.FramedPoints.Bijection.disjUnion_refl`, `disjUnion_trans`, `disjUnion_symm`.
* `CobordismLow.FramedBordism.Relabelling.disjUnion_refl`: a union of identities.
-/

open Set

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X X' X'' Y Y' Y'' Z Z' Z'' W W' W'' : FramedPoints}

namespace FramedPoints.Bijection

/-- A bijection of a union is fixed by its values on the two summands. -/
theorem ext_disjUnion {e f : (X.disjUnion Y).Bijection Z}
    (h₀ : ∀ u ∈ X.carrier, e.toFun (pointTag 0 u) = f.toFun (pointTag 0 u))
    (h₁ : ∀ u ∈ Y.carrier, e.toFun (pointTag 1 u) = f.toFun (pointTag 1 u)) : e = f :=
  ext_toFun fun x hx ↦ by
    rcases mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    exacts [h₀ u hu, h₁ u hu]

/-- A union of identities is the identity. -/
@[simp]
theorem disjUnion_refl (X Y : FramedPoints) :
    (Bijection.refl X).disjUnion (Bijection.refl Y) = Bijection.refl (X.disjUnion Y) :=
  ext_disjUnion (fun u hu ↦ by simp [toFun_disjUnion_left _ _ hu, toFun_refl])
    fun u hu ↦ by simp [toFun_disjUnion_right _ _ hu, toFun_refl]

/-- A union of composites is the composite of the unions. -/
theorem disjUnion_trans (e : X.Bijection X') (f : X'.Bijection X'') (g : Y.Bijection Y')
    (h : Y'.Bijection Y'') :
    (e.disjUnion g).trans (f.disjUnion h) = (e.trans f).disjUnion (g.trans h) :=
  ext_disjUnion
    (fun u hu ↦ by
      rw [toFun_trans _ _ (mem_carrier_disjUnion.2 (.inl ⟨u, hu, rfl⟩)),
        toFun_disjUnion_left _ _ hu, toFun_disjUnion_left _ _ (e.mapsTo_toFun hu),
        toFun_disjUnion_left _ _ hu, toFun_trans _ _ hu])
    fun u hu ↦ by
      rw [toFun_trans _ _ (mem_carrier_disjUnion.2 (.inr ⟨u, hu, rfl⟩)),
        toFun_disjUnion_right _ _ hu, toFun_disjUnion_right _ _ (g.mapsTo_toFun hu),
        toFun_disjUnion_right _ _ hu, toFun_trans _ _ hu]

/-- The inverse of a union is the union of the inverses. -/
theorem disjUnion_symm (e : X.Bijection X') (g : Y.Bijection Y') :
    (e.disjUnion g).symm = e.symm.disjUnion g.symm :=
  ext fun _ ↦ rfl

end FramedPoints.Bijection

namespace FramedBordism.Relabelling

variable {e : X.Bijection X'} {e' : Y.Bijection Y'} {c : Z.Bijection Z'} {d : W.Bijection W'}
  {M : FramedBordism X Y} {M' : FramedBordism X' Y'} {A : FramedBordism Z W}
  {A' : FramedBordism Z' W'}

/-- A union of identities has the map of the identity. -/
theorem disjUnion_refl (M : FramedBordism X Y) (A : FramedBordism Z W) :
    EqOn ((Relabelling.refl M).disjUnion (Relabelling.refl A)).toFun
      (Relabelling.refl (M.disjUnion A)).toFun (M.disjUnion A).toSurface.carrier := by
  intro q hq
  rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
  · rw [toFun_disjUnion_left]
    rfl
  · rw [toFun_disjUnion_right]
    rfl

end FramedBordism.Relabelling

end CobordismLow
