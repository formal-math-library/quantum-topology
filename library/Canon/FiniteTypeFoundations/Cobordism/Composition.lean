/-
Composition of classes of cobordisms and of Lagrangian cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnique

/-!
# Composition of cobordisms

A composite of two cobordisms exists and its class depends only on the classes of the two, so
classes of cobordisms compose; Lagrangian classes compose to Lagrangian classes.

## Main definitions

* `FiniteTypeFoundations.CobordismClass.comp`: the composite of two classes, the first on top.
* `FiniteTypeFoundations.LagrangianClass.comp`: the same for Lagrangian cobordisms.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {g h f : ℕ}

namespace CobordismClass

/-- The **composite of two classes of cobordisms**: the class of a cobordism obtained by stacking
the first, from `F_g` to `F_h`, on the second, from `F_h` to `F_f`.  Any such cobordism gives the
same class.

See more: chm-functorial-lmo-invariant p.9
Convention: the arguments are in the order of composition of arrows, the first on top; the source writes this N ∘ M for a first M and a second N. -/
def comp : CobordismClass g h → CobordismClass h f → CobordismClass g f :=
  Quot.lift₂ (fun M N => mk (Cobordism.exists_isComposite M N).choose)
    (fun M N N' e => Quot.sound ((Cobordism.exists_isComposite M N).choose_spec.equivalent
      (Cobordism.exists_isComposite M N').choose_spec (Cobordism.Equivalent.refl M) e))
    (fun M M' N e => Quot.sound ((Cobordism.exists_isComposite M N).choose_spec.equivalent
      (Cobordism.exists_isComposite M' N).choose_spec e (Cobordism.Equivalent.refl N)))

/-- Every composite of two cobordisms represents the composite of their classes. -/
theorem comp_mk {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hP : Cobordism.IsComposite M N P) : comp (mk M) (mk N) = mk P :=
  Quot.sound ((Cobordism.exists_isComposite M N).choose_spec.equivalent hP
    (Cobordism.Equivalent.refl M) (Cobordism.Equivalent.refl N))

end CobordismClass

namespace LagrangianClass

/-- The class of a Lagrangian cobordism. -/
def mk (M : Cobordism g f) (hM : M.IsLagrangian) : LagrangianClass g f :=
  ⟨CobordismClass.mk M, M, rfl, hM⟩

/-- The **composite of two classes of Lagrangian cobordisms**, the first on top: it is that of the
classes of cobordisms, and it is again Lagrangian.

See more: chm-functorial-lmo-invariant p.10
Convention: the arguments are in the order of composition of arrows, the first on top, as for all cobordisms here. -/
def comp (a : LagrangianClass g h) (b : LagrangianClass h f) : LagrangianClass g f :=
  ⟨CobordismClass.comp a.1 b.1, by
    obtain ⟨M, hMe, hM⟩ := a.2
    obtain ⟨N, hNe, hN⟩ := b.2
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M N
    refine ⟨P, ?_, hM.of_isComposite hP hN⟩
    rw [← hMe, ← hNe]
    exact (CobordismClass.comp_mk hP).symm⟩

end LagrangianClass

end FiniteTypeFoundations

end
