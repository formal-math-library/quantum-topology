/-
Pushes of loops tied to the base point.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Pushing

/-!
# Inserting a loop into a pushed loop

A member of the group that inserts a loop `δ` into a pushed loop at the end of a path `u` from
the base point shows that `u δ u⁻¹` is a push.

* `Surface.DehnLickorish.tied`: a loop tied to the base point by a path.
* `Surface.DehnLickorish.insert_mem_pushes`: the tied loop is a push.
* `Surface.DehnLickorish.tiedHom`: tying as a homomorphism of the fundamental groups.
-/

open scoped unitInterval
open Path.Homotopic (Quotient)
open FundamentalGroup (fromPath)

noncomputable section

namespace Surface.DehnLickorish

variable {X : Type*} [TopologicalSpace X] {Γ : Subgroup (X ≃ₜ X)} {x : X}

/-- The class of a loop tied to the base point by a path. -/
def tied {z : X} (u : Quotient x z) (δ : Quotient z z) : FundamentalGroup X x :=
  fromPath ((u.trans δ).trans u.symm)

/-- If a member of `Γ` fixing `x` sends the push `u v` to `u δ v`, then `u δ u⁻¹` is a push. -/
theorem insert_mem_pushes {h : X ≃ₜ X} (hh : h ∈ Γ) (hx : h x = x) {z : X} {u : Quotient x z}
    {v : Quotient z x} {δ : Quotient z z} (huv : fromPath (u.trans v) ∈ pushes Γ x)
    (he : FundamentalGroup.mapOfEq (h : C(X, X)) hx (fromPath (u.trans v)) =
      fromPath ((u.trans δ).trans v)) :
    tied u δ ∈ pushes Γ x := by
  have h' : fromPath ((u.trans δ).trans v) ∈ pushes Γ x := he ▸
    mapOfEq_mem_pushes h (fun g hg => Γ.mul_mem (Γ.mul_mem hh hg) (Γ.inv_mem hh)) hx huv
  have e : fromPath (u.trans v) * tied u δ = fromPath ((u.trans δ).trans v) := by
    rw [FundamentalGroup.mul_def]
    change ((u.trans δ).trans u.symm).trans (u.trans v) = (u.trans δ).trans v
    rw [Quotient.trans_assoc, ← Quotient.trans_assoc u.symm, Quotient.symm_trans,
      Quotient.refl_trans]
  exact (Subgroup.mul_mem_cancel_left _ huv).1 (e ▸ h')

/-- Tied loops multiply like the loops. -/
theorem tied_mul {z : X} (u : Quotient x z) (δ δ' : Quotient z z) :
    tied u δ' * tied u δ = tied u (δ.trans δ') := by
  rw [FundamentalGroup.mul_def]
  change ((u.trans δ).trans u.symm).trans ((u.trans δ').trans u.symm) = _
  simp only [Quotient.trans_assoc]
  rw [← Quotient.trans_assoc u.symm u, Quotient.symm_trans, Quotient.refl_trans, tied]
  simp only [Quotient.trans_assoc]

/-- Tying a loop at `z` to the base point, as a homomorphism of the fundamental groups. -/
def tiedHom {z : X} (u : Quotient x z) : FundamentalGroup X z →* FundamentalGroup X x where
  toFun δ := tied u δ
  map_one' := by
    change (u.trans (Quotient.refl z)).trans u.symm = _
    rw [Quotient.trans_refl, Quotient.trans_symm]
    rfl
  map_mul' δ δ' := (tied_mul u δ' δ).symm

/-- The homomorphism is the tying. -/
theorem tiedHom_apply {z : X} (u : Quotient x z) (δ : FundamentalGroup X z) :
    tiedHom u δ = tied u δ := rfl

end Surface.DehnLickorish
