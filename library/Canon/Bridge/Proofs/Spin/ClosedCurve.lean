/-
Classes of closed curves and homomorphisms to the group with two elements.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.FundamentalGroup.FreeLoop
import Canon.Other.Proofs.Manifold.ManifoldSpinStructure

/-!
# Classes of closed curves and homomorphisms to the group with two elements

`Canon.closedCurveClass` is the Hurewicz class of every element of the fundamental group that
represents the closed curve, so on a path-connected space the homomorphisms from the fundamental
group to `ℤˣ` are the homomorphisms from the first homology group to `ℤ/2`.

## Main results

* `Canon.toHomology_eq_loopClass`: the Hurewicz map of the other part of the library is the loop class.
* `Canon.signEquiv`: the group `ℤˣ` as the integers modulo two.
* `Canon.signHomEquiv`: homomorphisms to `ℤˣ` as homomorphisms to `ℤ/2` on homology.
-/

noncomputable section

open CategoryTheory

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The integral Hurewicz class of a loop, with values in the homology group of the other
part of the library. -/
def loopClassHom (x : X) : Additive (FundamentalGroup X x) →+ singularHomology 1 X :=
  _root_.Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x

/-- The Hurewicz map of the other part of the library sends the class of a loop to its loop class. -/
theorem toHomology_eq_loopClass (x : X) (p : FundamentalGroup X x) :
    (Hurewicz.toHomology x).hom (abelianizedClass p) = loopClassHom x (Additive.ofMul p) := by
  induction p using Quotient.inductionOn with
  | h γ =>
    have hinj : Function.Injective ((singularChainComplex X).homologyι 1).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    refine hinj ?_
    rw [← ModuleCat.comp_apply, Hurewicz.toHomology_ι]
    exact (_root_.Hurewicz.homologyι_loopClass_mk (A₀ := ModuleCat.of ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ) γ).symm

/-- The class of a closed curve is the loop class of every element representing it. -/
theorem closedCurveClass_eq_loopClassHom {x₀ : X} {g : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    closedCurveClass γ = loopClassHom x₀ (Additive.ofMul g) := by
  obtain ⟨q, hq⟩ := hg
  rw [closedCurveClass, toHomology_eq_loopClass]
  have h : curveClass γ = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop γ)) :=
    congrArg (Quotient.mk _) (Path.ext (funext fun _ => rfl))
  rw [h, ← hq]
  exact _root_.Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q (Additive.ofMul g)

/-- The group `ℤˣ` with two elements, written additively as the integers modulo two. -/
def signEquiv : Additive ℤˣ ≃+ ZMod 2 where
  toFun u := if u.toMul = 1 then 0 else 1
  invFun a := Additive.ofMul (if a = 0 then 1 else -1)
  left_inv u := by
    induction u using Additive.rec with
    | ofMul u => rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv := by decide
  map_add' u v := by
    induction u using Additive.rec with
    | ofMul u =>
      induction v using Additive.rec with
      | ofMul v =>
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;> decide

/-- The sign `-1` is `1` modulo two. -/
@[simp] theorem signEquiv_neg_one : signEquiv (Additive.ofMul (-1 : ℤˣ)) = 1 := by decide

/-- The residue `1` modulo two is the sign `-1`. -/
@[simp] theorem signEquiv_symm_one : signEquiv.symm 1 = Additive.ofMul (-1 : ℤˣ) := by decide

/-- The homomorphism from the fundamental group to `ℤˣ` given by a class modulo two on first
homology. -/
def signHom (x : X) (φ : singularHomology 1 X →+ ZMod 2) : FundamentalGroup X x →* ℤˣ :=
  MonoidHom.toAdditive.symm (signEquiv.symm.toAddMonoidHom.comp (φ.comp (loopClassHom x)))

theorem signHom_apply (x : X) (φ : singularHomology 1 X →+ ZMod 2) (p : FundamentalGroup X x) :
    signHom x φ p = (signEquiv.symm (φ (loopClassHom x (Additive.ofMul p)))).toMul :=
  rfl

variable [PathConnectedSpace X]

/-- The class map from the abelianised fundamental group onto first homology. -/
def loopClassEquiv (x : X) :
    Additive (Abelianization (FundamentalGroup X x)) ≃+ singularHomology 1 X :=
  _root_.Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x

/-- The class map of the abelianised fundamental group extends the loop class. -/
theorem loopClassEquiv_of (x : X) (p : FundamentalGroup X x) :
    loopClassEquiv x (Additive.ofMul (Abelianization.of p)) = loopClassHom x (Additive.ofMul p) :=
  _root_.Hurewicz.hurewiczAddEquiv_apply _ x p

/-- The class modulo two on first homology given by a homomorphism from the fundamental group to
`ℤˣ`. -/
def parityHom (x : X) (ξ : FundamentalGroup X x →* ℤˣ) : singularHomology 1 X →+ ZMod 2 :=
  (signEquiv.toAddMonoidHom.comp (MonoidHom.toAdditive (Abelianization.lift ξ))).comp
    (loopClassEquiv x).symm.toAddMonoidHom

theorem parityHom_loopClassHom (x : X) (ξ : FundamentalGroup X x →* ℤˣ)
    (p : FundamentalGroup X x) :
    parityHom x ξ (loopClassHom x (Additive.ofMul p)) = signEquiv (Additive.ofMul (ξ p)) := by
  rw [← loopClassEquiv_of]
  simp [parityHom]

/-- On a path-connected space a homomorphism from the fundamental group to `ℤˣ` is a class
modulo two on first homology. -/
def signHomEquiv (x : X) :
    (FundamentalGroup X x →* ℤˣ) ≃ (singularHomology 1 X →+ ZMod 2) where
  toFun := parityHom x
  invFun := signHom x
  left_inv ξ := MonoidHom.ext fun p => by
    rw [signHom_apply, parityHom_loopClassHom, AddEquiv.symm_apply_apply]
    rfl
  right_inv φ := AddMonoidHom.ext fun c => by
    obtain ⟨a, rfl⟩ := (loopClassEquiv x).surjective c
    induction a using Additive.rec with
    | ofMul a =>
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
      show parityHom x (signHom x φ) (loopClassEquiv x (Additive.ofMul (Abelianization.of p))) =
        φ (loopClassEquiv x (Additive.ofMul (Abelianization.of p)))
      rw [loopClassEquiv_of, parityHom_loopClassHom, signHom_apply, ofMul_toMul,
        AddEquiv.apply_symm_apply]

end Canon
