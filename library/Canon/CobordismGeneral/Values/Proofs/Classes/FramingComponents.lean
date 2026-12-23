import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Canon.Lemmas.CobordismGeneral.Values.IndependentPaths
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.Path

/-!
# Representatives of the components of the parameters of a step

Points joined by a path are vertices in one component of the singular set. So each parameter of a
step of index `k < n` is in the component of the first `k` coordinate vectors, and for `k = n` in
that or in the one with a coordinate vector reversed.

## Main definitions

* `CobordismGeneral.Values.coordinateFraming`, `reflectedFraming`: the representatives.

## Main results

* `CobordismGeneral.Values.π₀_mk_eq_of_joined`
* `CobordismGeneral.Values.π₀_mk_framing_of_lt`, `exists_π₀_mk_framing`
-/

open CategoryTheory Simplicial Opposite Set CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.Values

/-- Points joined by a path are vertices in one component of the singular set. -/
theorem π₀_mk_eq_of_joined {X : TopCat.{0}} {x y : X} (h : Joined x y) :
    SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x) = SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm y) := by
  obtain ⟨γ⟩ := h
  let σ : (TopCat.toSSet.obj X) _⦋1⦌ := (X.toSSetObjEquiv _).symm
    ⟨fun z ↦ γ ⟨z.1 1, z.2.1 1, stdSimplex.le_one z 1⟩,
      γ.continuous.comp (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)⟩
  refine SSet.π₀.sound (SSet.Edge.mk σ ?_ ?_) <;> refine TopCat.toSSetObj₀Equiv.injective ?_ <;>
    rw [Equiv.apply_symm_apply, TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_δ_apply] <;>
    simp only [σ, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
  · refine (congrArg γ (Subtype.ext ?_)).trans γ.source
    simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  · refine (congrArg γ (Subtype.ext ?_)).trans γ.target
    simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, Finset.filter_singleton]

variable {k n : ℕ}

/-- The coordinate vectors are independent. -/
theorem coordinateTuple_mem (h : k ≤ n) : coordinateTuple h ∈ independentTuples k n :=
  ((Pi.linearIndependent_single_one (Fin n) ℝ).comp _ (Fin.castLE_injective h) :)

/-- The framing by the first `k` coordinate vectors, as a parameter. -/
def coordinateFraming (h : k ≤ n) : (framingSimplices k n) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (⟨coordinateTuple h, coordinateTuple_mem h⟩ : FramingSpace k n)

/-- The coordinate vectors with one of them reversed are independent. -/
theorem update_coordinateTuple_mem (i₀ : Fin n) :
    Function.update (coordinateTuple le_rfl) i₀ (-coordinateTuple le_rfl i₀) ∈
      independentTuples n n := by
  change LinearIndependent ℝ _
  convert (coordinateTuple_mem le_rfl).units_smul fun i ↦ if i = i₀ then (-1 : ℝˣ) else 1
    using 1
  funext i
  by_cases hi : i = i₀ <;> simp [hi]

/-- The framing by all coordinate vectors, one of them reversed, as a parameter. -/
def reflectedFraming (i₀ : Fin n) : (framingSimplices n n) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (⟨_, update_coordinateTuple_mem i₀⟩ : FramingSpace n n)

/-- Framings joined through independent tuples are in one component. -/
theorem π₀_mk_framing_eq {B B' : FramingSpace k n}
    (h : JoinedIn (independentTuples k n) B.1 B'.1) :
    SSet.π₀.mk (X := framingSimplices k n) (TopCat.toSSetObj₀Equiv.symm B) =
      SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm B') :=
  π₀_mk_eq_of_joined (X := TopCat.of (FramingSpace k n)) h.joined_subtype

/-- **Below the dimension the parameters are connected.** -/
theorem π₀_mk_framing_of_lt (h : k < n) (s : (framingSimplices k n) _⦋0⦌) :
    SSet.π₀.mk (coordinateFraming h.le) = SSet.π₀.mk s := by
  obtain ⟨B, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
  exact (π₀_mk_framing_eq (B' := ⟨_, coordinateTuple_mem h.le⟩)
    (joinedIn_coordinateTuple h B.2)).symm

/-- **In the top index there are two components.** -/
theorem exists_π₀_mk_framing (i₀ : Fin n) (s : (framingSimplices n n) _⦋0⦌) :
    ∃ b : Bool, SSet.π₀.mk (if b then coordinateFraming le_rfl else reflectedFraming i₀) =
      SSet.π₀.mk s := by
  obtain ⟨B, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
  rcases joinedIn_coordinateTuple_or_update i₀ B.2 with h | h
  · exact ⟨true, (π₀_mk_framing_eq (B' := ⟨_, coordinateTuple_mem le_rfl⟩) h).symm⟩
  · exact ⟨false, (π₀_mk_framing_eq (B' := ⟨_, update_coordinateTuple_mem i₀⟩) h).symm⟩

end CobordismGeneral.Values
