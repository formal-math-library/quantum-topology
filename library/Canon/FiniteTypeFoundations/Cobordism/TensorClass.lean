/-
The tensor product of classes of cobordisms, after Cheptea–Habiro–Massuyeau, A functorial LMO
invariant for Lagrangian cobordisms, §2.1–2.2.
-/
import Canon.FiniteTypeFoundations.Cobordism.Tensor
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorExists
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorLagrangian
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses

/-!
# The tensor product of cobordisms

Sums along the side exist and respect equivalence, so they give an operation on classes of
cobordisms, which keeps the Lagrangian ones as `A_(g + h) = A_g ⊕ A_h`.

## Main definitions

* `FiniteTypeFoundations.CobordismClass.tensor`: `M ⊗ N` on classes.
* `FiniteTypeFoundations.LagrangianClass.tensor`: `M ⊗ N` on Lagrangian classes.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k : ℕ}

/-- The tensor product `M ⊗ N` of classes of cobordisms: the class of a sum along the side of
representatives, `M` on the left.

See more: chm-functorial-lmo-invariant p.9
Convention: a sum of the representatives is chosen; any two are equivalent, by `CobordismClass.tensor_mk`. -/
def CobordismClass.tensor (c : CobordismClass g f) (d : CobordismClass h k) :
    CobordismClass (g + h) (f + k) :=
  Quot.liftOn₂ c d (fun M N => Quot.mk _ (Classical.choose (Cobordism.exists_isTensor M N)))
    (fun M _ _ hN => Quot.sound ((Classical.choose_spec (Cobordism.exists_isTensor M _)).equivalent
      (Classical.choose_spec (Cobordism.exists_isTensor M _))
      (Cobordism.Equivalent.refl _) hN))
    fun _ _ N hM => Quot.sound ((Classical.choose_spec (Cobordism.exists_isTensor _ N)).equivalent
      (Classical.choose_spec (Cobordism.exists_isTensor _ N)) hM
      (Cobordism.Equivalent.refl _))

/-- The product of two classes is the class of any sum of their representatives. -/
theorem CobordismClass.tensor_mk {M : Cobordism g f} {N : Cobordism h k}
    {P : Cobordism (g + h) (f + k)} (hP : Cobordism.IsTensor M N P) :
    tensor (Quot.mk _ M) (Quot.mk _ N) = Quot.mk _ P :=
  Quot.sound ((Classical.choose_spec (Cobordism.exists_isTensor M N)).equivalent hP
    (Cobordism.Equivalent.refl _)
    (Cobordism.Equivalent.refl _))

/-- The tensor product `M ⊗ N` of classes of Lagrangian cobordisms.

See more: chm-functorial-lmo-invariant p.10 -/
def LagrangianClass.tensor (c : LagrangianClass g f) (d : LagrangianClass h k) :
    LagrangianClass (g + h) (f + k) :=
  ⟨c.1.tensor d.1, by
    obtain ⟨M, hM, hM'⟩ := c.2
    obtain ⟨N, hN, hN'⟩ := d.2
    obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
    exact ⟨P, by rw [← hM, ← hN, CobordismClass.tensor_mk hP], hP.isLagrangian hM' hN'⟩⟩

end FiniteTypeFoundations

end
