import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismGeneral.Slices.Proofs.Suspension
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Tilt
import Canon.CobordismGeneral.Values.Proofs.Overlap.HalfSpace

/-!
# Products with the interval, tilted into the band

A bordism with sliced values gives, by the product with the interval and the tilt, one of the next
dimension with sliced values whose last times, the height dropped, are the old ones.  So last times
in a set go to last times in the preimage of that set.

## Main definitions

* `CobordismGeneral.Values.bandSet C`: the last times which lie in a set without their height.
* `CobordismGeneral.Values.bandMap`: the tilted products.
* `CobordismGeneral.Values.bandPart`: the tilted products over a set.

## Main results

* `CobordismGeneral.Values.convex_bandSet`, `castSucc_ne_zero_of_mem_bandSet`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord valueSub value)

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType)

variable {k : ℕ}

/-- The vectors whose coordinates but the last form a vector in a set. -/
def bandSet (C : Set (Fin (k + 1) → ℝ)) : Set (Fin (k + 1 + 1) → ℝ) :=
  {b | b ∘ Fin.castSucc ∈ C}

/-- The band over a convex set is convex. -/
theorem convex_bandSet {C : Set (Fin (k + 1) → ℝ)} (hC : Convex ℝ C) : Convex ℝ (bandSet C) :=
  hC.linear_preimage (LinearMap.funLeft ℝ ℝ Fin.castSucc)

/-- A band avoids the hyperplanes which its set avoids. -/
theorem castSucc_ne_zero_of_mem_bandSet {C : Set (Fin (k + 1) → ℝ)} {a : Fin (k + 1)}
    (hCa : ∀ b ∈ C, b a ≠ 0) : ∀ b ∈ bandSet C, b a.castSucc ≠ 0 :=
  fun b hb ↦ hCa (b ∘ Fin.castSucc) hb

variable (ε : ℝ) (h : ε ≠ 0)

variable (k) in
/-- **The tilted products with the interval.** -/
def bandMap :
    Slices.forgetLast k ⋙ fieldBord (slicedType k) ⟶ fieldBord (slicedType (k + 1)) :=
  Slices.suspension ≫ (Assembly.framesIso (k + 1)).hom ≫ tilt k ε h

/-- The tilted products of bordisms over a set lie over its band. -/
def bandPart (C : Set (Fin (k + 1) → ℝ)) :
    Slices.forgetLast k ⋙ (timesOver k C).toDiagram ⟶
      (timesOver (k + 1) (bandSet C)).toDiagram :=
  CobordismLow.Local.Sub.lift
    (Functor.whiskerLeft (Slices.forgetLast k) (timesOver k C).ι ≫ bandMap k ε h) _
    fun {d L} z p ↦ by
      let kd : Fin (k + 1) → ℕ := fun i ↦ (d.2.unop i).len
      let τ : StructuredFamily (fieldStructure (slicedType k)) _
        (fun j : Fin k ↦ kd j.castSucc) L.unop := z.1
      let q : τ.family.total := Slices.suspBase (k := kd) τ.family p
      let w : Fin (k + 1) → Ambient (k + 1) := Slices.suspFrame (value τ q)
      change (tiltValue ε h w).2.1 ∘ Fin.castSucc ∈ C
      have e : (tiltValue ε h w).2.1 ∘ Fin.castSucc = (value τ q).2.1 :=
        funext fun i ↦ (tiltValue_castSucc ε h w i).trans (Slices.suspFrame_last _ i)
      exact e.symm ▸ z.2 q

end CobordismGeneral.Values
