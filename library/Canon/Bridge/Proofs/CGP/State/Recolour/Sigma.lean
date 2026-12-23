import Canon.Bridge.Proofs.CGP.State.PantsScalar
import Canon.Bridge.Proofs.CGP.State.Recolour.Cobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsEdges
import Canon.Other.Proofs.QuantumGroup.Unrolled.Periodicity
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# The recolouring of the periodicity modules

The periodicity module of index `k` is isomorphic, by the coordinate, to the image of `σ^k` and
not equal to it. The recolouring puts the image of `σ^k` in its place and keeps all other colours,
`V₀` among them.

## Main definitions

* `CGP.sigmaRecolouring`.

## Main results

* `CGP.sigmaRecolouring_colour_periodicity`, `CGP.sigmaRecolouring_colour_highestWeightModule`
* `CGP.sigmaRecolouring_iso_periodicity`: the isomorphism is the coordinate.
-/

noncomputable section

open CategoryTheory
open QuantumGroup UnrolledSl2
open Canon.UnrolledWeightModule (periodicity lineModule lineModule_injective highestWeightModule
  Recolouring)

namespace CGP

variable {r : ℕ}

/-- The index of the line determines the degree. -/
theorem sigmaIndex_injective : Function.Injective (Bridge.sigmaIndex r) := fun a b h ↦ by
  unfold Bridge.sigmaIndex at h
  split_ifs at h <;> omega

variable [r.AtLeastTwo]

open Classical in
/-- A colour with the isomorphism to its new colour. -/
def sigmaChoice (Y : Canon.UnrolledWeightModule r) : Σ Z, Y ≅ Z :=
  if h : ∃ k : ℤ, Y = lineModule r (Bridge.sigmaIndex r k) then
    ⟨Bridge.toOtherObj (sigmaModule r h.choose),
      eqToIso h.choose_spec ≪≫ (Bridge.sigmaLineIso h.choose).symm⟩
  else ⟨Y, Iso.refl Y⟩

variable (r) in
/-- The image of `σ^k` in place of the periodicity module of index `k`, all other colours kept. -/
def sigmaRecolouring : Recolouring r where
  colour Y := (sigmaChoice Y).1
  iso Y := (sigmaChoice Y).2

theorem sigmaChoice_lineModule (k : ℤ) :
    sigmaChoice (lineModule r (Bridge.sigmaIndex r k)) =
      ⟨Bridge.toOtherObj (sigmaModule r k), (Bridge.sigmaLineIso k).symm⟩ := by
  have h : ∃ k' : ℤ, lineModule r (Bridge.sigmaIndex r k) =
      lineModule r (Bridge.sigmaIndex r k') := ⟨k, rfl⟩
  rw [sigmaChoice, dif_pos h]
  have key : ∀ k' (e : lineModule r (Bridge.sigmaIndex r k) =
        lineModule r (Bridge.sigmaIndex r k')), k' = k →
      (⟨Bridge.toOtherObj (sigmaModule r k'), eqToIso e ≪≫ (Bridge.sigmaLineIso k').symm⟩ :
        Σ Z, lineModule r (Bridge.sigmaIndex r k) ≅ Z) =
        ⟨Bridge.toOtherObj (sigmaModule r k), (Bridge.sigmaLineIso k).symm⟩ := by
    rintro k' e rfl
    rw [eqToIso_refl, Iso.refl_trans]
  exact key _ h.choose_spec (sigmaIndex_injective (lineModule_injective h.choose_spec)).symm

/-- The periodicity module of index `k` becomes the image of `σ^k`. -/
theorem sigmaRecolouring_colour_periodicity (k : ℤ) :
    (sigmaRecolouring r).colour ((periodicity r).obj ⟨k⟩) = Bridge.toOtherObj (sigmaModule r k) :=
  congrArg Sigma.fst (sigmaChoice_lineModule k)

/-- The line of the index of `σ^k` becomes the image of `σ^k`. -/
theorem sigmaRecolouring_colour_lineModule (k : ℤ) :
    (sigmaRecolouring r).colour (lineModule r (Bridge.sigmaIndex r k)) =
      Bridge.toOtherObj (sigmaModule r k) :=
  congrArg Sigma.fst (sigmaChoice_lineModule k)

/-- The isomorphism from a periodicity module is the coordinate. -/
theorem sigmaRecolouring_iso_periodicity (k : ℤ) :
    ((sigmaRecolouring r).iso ((periodicity r).obj ⟨k⟩)).hom ≫
        eqToHom (sigmaRecolouring_colour_periodicity k) = (Bridge.sigmaLineIso k).inv := by
  have key : ∀ (c : Σ Z, lineModule r (Bridge.sigmaIndex r k) ≅ Z)
      (hc : c = ⟨Bridge.toOtherObj (sigmaModule r k), (Bridge.sigmaLineIso k).symm⟩),
      c.2.hom ≫ eqToHom (congrArg Sigma.fst hc) = (Bridge.sigmaLineIso k).inv := by
    rintro _ rfl
    exact Category.comp_id _
  exact key _ (sigmaChoice_lineModule k)

/-- A colour that is no periodicity module is kept. -/
theorem sigmaRecolouring_colour_of_ne {Y : Canon.UnrolledWeightModule r}
    (h : ∀ k : ℤ, Y ≠ (periodicity r).obj ⟨k⟩) : (sigmaRecolouring r).colour Y = Y := by
  show (sigmaChoice Y).1 = Y
  rw [sigmaChoice, dif_neg fun ⟨k, hk⟩ ↦ h k hk]

/-- `V₀` is kept. -/
theorem sigmaRecolouring_colour_highestWeightModule (α : ℂ) :
    (sigmaRecolouring r).colour (highestWeightModule r α) = highestWeightModule r α := by
  refine sigmaRecolouring_colour_of_ne fun k h ↦ ?_
  have h1 : Module.finrank ℂ (highestWeightModule r α).obj =
      Module.finrank ℂ ((periodicity r).obj ⟨k⟩).obj :=
    congrArg (fun X : Canon.UnrolledWeightModule r ↦ Module.finrank ℂ X.obj) h
  change Module.finrank ℂ (Fin r → ℂ) = Module.finrank ℂ ℂ at h1
  rw [Module.finrank_fin_fun, Module.finrank_self] at h1
  have := Nat.AtLeastTwo.prop (n := r)
  omega

end CGP

end
