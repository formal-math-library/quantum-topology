/-
The state space of a closed oriented surface for a group 3-cocycle written as a function of
three arguments, and its identification with the state space in dimension two.
-/
import Canon.FiniteGauge.StateSpace
import Canon.GroupCohomology.Cocycle3

/-!
# The state space of a surface, for a cocycle of three arguments

The state space `FiniteGauge.StateSpace` is defined in every dimension `d`, for a cocycle of
degree `d + 1` given as a function of tuples of group elements.  The lemmas on the field theory
in dimension three work with a `3`-cocycle given as a function of three arguments, with the
cochain `PathTransport.cochain₃` and the prism cochain `PathTransport.prism₃`.  This file has
the state space of a surface in that form and the linear isomorphism between the two.

## Main definitions

* `FiniteGauge.StateSpace₃ α hα S`: the states of the closed oriented surface `S` for the
  function `α` of three group elements.
* `FiniteGauge.StateSpace₃.IsInner B`: the form `B` is its hermitian form.
* `FiniteGauge.StateSpace.equivThree`: the identification of `FiniteGauge.StateSpace α` in
  dimension two with `FiniteGauge.StateSpace₃ fun a b c => α ![a, b, c]`; it does not change
  the states as functions (`FiniteGauge.StateSpace.equivThree_apply`).

## Main results

* `PathTransport.prism_three`: the prism cochain of a function on triples is
  `PathTransport.prism₃`.
* `FiniteGauge.stateSubmodule_eq_three`: the two spaces of functions are equal.
* `FiniteGauge.StateSpace.isInner_iff_isInner_three`: the hermitian forms correspond.
-/

open AlgebraicTopology
open scoped ComplexConjugate

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G]

open BordismB in
/-- The functions of a path transport and a singular `2`-chain on the surface `S` which are
states of the gauge theory twisted by a function `α` of three group elements: they vanish
unless the chain is a fundamental cycle, and on fundamental cycles they transform by the prism
cochain `PathTransport.prism₃` under gauge transformations and by the cochain
`PathTransport.cochain₃` of the path transport under a change of the cycle by a boundary. -/
def stateSubmodule₃ (α : G → G → G → Circle) (S : ClosedOrientedManifold 2) :
    Submodule ℂ (PathTransport S.carrier G → singularChain S.carrier 2 → ℂ) where
  carrier := {f |
    (∀ τ y, ¬ Manifold.IsFundamentalCycle S.orientation y → f τ y = 0) ∧
    (∀ τ (h : S.carrier → G) y, Manifold.IsFundamentalCycle S.orientation y →
      f (τ.gauge h) y = (chainPhase (τ.prism₃ α h) y : ℂ) * f τ y) ∧
    ∀ τ y (a : singularChain S.carrier 3), Manifold.IsFundamentalCycle S.orientation y →
      f τ (y + singularChainBoundary S.carrier 3 a) =
        (chainPhase (τ.cochain₃ α) a : ℂ) * f τ y}
  add_mem' := by
    rintro f g ⟨hf₀, hf₁, hf₂⟩ ⟨hg₀, hg₁, hg₂⟩
    refine ⟨fun τ y hy => ?_, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, hf₀ τ y hy, hg₀ τ y hy, add_zero]
    · simp only [Pi.add_apply]
      rw [hf₁ τ h y hy, hg₁ τ h y hy, mul_add]
    · simp only [Pi.add_apply]
      rw [hf₂ τ y a hy, hg₂ τ y a hy, mul_add]
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => (mul_zero _).symm,
    fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' := by
    rintro c f ⟨hf₀, hf₁, hf₂⟩
    refine ⟨fun τ y hy => ?_, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, hf₀ τ y hy, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hf₁ τ h y hy, mul_left_comm]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hf₂ τ y a hy, mul_left_comm]

open BordismB in
/-- The state space of a closed oriented surface `S` for a circle-valued `3`-cocycle `α` of `G`
written as a function of three arguments: the functions `f` of a path transport `τ` and of a
singular `2`-chain `y`, equal to `0` unless `y` is a fundamental cycle of `S`, with
`f (τ.gauge h) y = ⟨τ.prism₃ α h, y⟩ * f τ y` and `f τ (y + ∂a) = ⟨τ.cochain₃ α, a⟩ * f τ y` on
fundamental cycles.  It is the state space `FiniteGauge.StateSpace` of dimension two for the
function of triples that `α` gives (`FiniteGauge.StateSpace.equivThree`). -/
def StateSpace₃ (α : G → G → G → Circle) (_hα : groupCohomology.IsMulCocycle₃B α)
    (S : ClosedOrientedManifold 2) : Type _ :=
  stateSubmodule₃ α S
deriving AddCommGroup, Module ℂ

namespace StateSpace₃

open BordismB

variable {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S : ClosedOrientedManifold 2}

/-- A state is a function of a path transport and a singular `2`-chain. -/
instance instCoeFun : CoeFun (StateSpace₃ α hα S)
    fun _ => PathTransport S.carrier G → singularChain S.carrier 2 → ℂ :=
  ⟨fun f => f.1⟩

/-- The form `B` on the state space of the closed oriented surface `S` is its hermitian form:
on every fundamental cycle `y` of `S`, `B f f'` is the integral of `conj (f τ y) * f' τ y` over
the flat bundles `τ` on `S`. -/
def IsInner (B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ) : Prop :=
  ∀ y : singularChain S.carrier 2, Manifold.IsFundamentalCycle S.orientation y →
    ∀ f f' : StateSpace₃ α hα S,
      B f f' = bundleIntegral ∅ Set.univ fun τ => conj (f τ y) * f' τ y

end StateSpace₃

end FiniteGauge

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {A : Type*} [CommGroup A]

/-- In degree two the prism cochain of a function on triples of group elements is the prism
cochain of the function of three arguments that it gives. -/
theorem prism_three (τ : PathTransport X G) (ω : (Fin 3 → G) → A) (h : X → G) :
    τ.prism ω h = τ.prism₃ (fun a b c => ω ![a, b, c]) h := by
  have e : ω = fun g : Fin 3 → G => (fun a b c => ω ![a, b, c]) (g 0) (g 1) (g 2) :=
    funext fun g => congrArg ω (funext fun i => by fin_cases i <;> rfl)
  conv_lhs => rw [e]
  exact τ.prism_two (fun a b c => ω ![a, b, c]) h

end PathTransport

namespace FiniteGauge

variable {G : Type*} [Group G]

open BordismB

/-- In dimension two, the states for a function `α` of triples of group elements are the states
for the function `fun a b c => α ![a, b, c]` of three arguments. -/
theorem stateSubmodule_eq_three (α : (Fin 3 → G) → Circle) (S : ClosedOrientedManifold 2) :
    stateSubmodule α S = stateSubmodule₃ (fun a b c => α ![a, b, c]) S := by
  refine Submodule.ext fun f => ⟨?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
    · rw [← PathTransport.prism_three]
      exact h1 τ h y hy
    · rw [← PathTransport.cochain_three]
      exact h2 τ y a hy
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
    · rw [PathTransport.prism_three]
      exact h1 τ h y hy
    · rw [PathTransport.cochain_three]
      exact h2 τ y a hy

namespace StateSpace

variable [Finite G] {α : (Fin 3 → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold 2}

/-- The state space of a surface, for a cocycle `α` of degree three on triples of group
elements, is the state space for the function `fun a b c => α ![a, b, c]` of three arguments:
the identity on states as functions of a path transport and a chain. -/
def equivThree (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ClosedOrientedManifold 2) :
    StateSpace α hα S ≃ₗ[ℂ] StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S :=
  LinearEquiv.ofEq _ _ (stateSubmodule_eq_three α S)

/-- The identification of the two state spaces of a surface does not change the values of a
state. -/
@[simp]
theorem equivThree_apply (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
    (y : singularChain S.carrier 2) : equivThree hα S f τ y = f τ y :=
  rfl

/-- The inverse identification of the two state spaces of a surface does not change the values
of a state. -/
@[simp]
theorem equivThree_symm_apply
    (f : StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S)
    (τ : PathTransport S.carrier G) (y : singularChain S.carrier 2) :
    (equivThree hα S).symm f τ y = f τ y :=
  rfl

/-- A form on the state space of a surface is its hermitian form exactly when the form that it
induces on the state space for the function of three arguments is. -/
theorem isInner_iff_isInner_three (B : StateSpace α hα S → StateSpace α hα S → ℂ) :
    IsInner B ↔ StateSpace₃.IsInner
      fun f f' : StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S =>
        B ((equivThree hα S).symm f) ((equivThree hα S).symm f') := by
  constructor
  · intro h y hy f f'
    exact h y hy _ _
  · intro h y hy f f'
    have := h y hy (equivThree hα S f) (equivThree hα S f')
    beta_reduce at this
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at this
    exact this

/-- The hermitian form of the state space for the function of three arguments gives the
hermitian form of the state space of the surface. -/
theorem isInner_of_isInner_three
    {B : StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S →
      StateSpace₃ (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B S → ℂ}
    (hB : StateSpace₃.IsInner B) :
    IsInner fun f f' : StateSpace α hα S => B (equivThree hα S f) (equivThree hα S f') :=
  fun y hy _ _ => hB y hy _ _

end StateSpace

end FiniteGauge
