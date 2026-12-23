import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Deformation
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents

/-!
# Examples of adic `E∞`-rings

## Main definitions

* `ComplementaryLemmas.indiscreteRing P S`: a commutative ring with the indiscrete topology.

## Main results

* `ComplementaryLemmas.isIdealOfDefinition_bot`, `ComplementaryLemmas.isIdealOfDefinition_top`: ideals of
  definition of the discrete and of the indiscrete topology.
* `ComplementaryLemmas.isComplete_of_subsingleton`: an adic `E∞`-ring with one point is complete.
-/

universe u

open EInfinityRingSpace

noncomputable section

namespace ComplementaryLemmas

section Topologies

variable (S : Type u) [CommRing S]

/-- The zero ideal is an ideal of definition of the discrete topology. -/
theorem isIdealOfDefinition_bot : @IsIdealOfDefinition S _ ⊥ ⊥ :=
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  ⟨Submodule.fg_bot, is_bot_adic_iff.2 this⟩

/-- The unit ideal is an ideal of definition of the indiscrete topology. -/
theorem isIdealOfDefinition_top : @IsIdealOfDefinition S _ (⊤ : Ideal S).adicTopology ⊤ :=
  let _ : TopologicalSpace S := (⊤ : Ideal S).adicTopology
  ⟨Module.Finite.fg_top, rfl⟩

/-- A commutative ring with the indiscrete topology. -/
abbrev indiscreteRing (P : Operad.EInfinityPair.{u}) : AdicEInfinityRing P where
  ring := ofCommRing P S
  pi0 := discretePi0 P S
  top := (⊤ : Ideal S).adicTopology
  isAdicTopology := ⟨⊤, isIdealOfDefinition_top S⟩

end Topologies

variable {P : Operad.EInfinityPair.{u}}

/-- The zero spectrum as a module. -/
abbrev zeroModule (A : EInfinityRingSpace P) : A.RingSpaceHomotopyModule where
  seq :=
    { space := fun _ => PUnit
      base := fun _ => .unit
      toLoop := fun _ =>
        have : Unique (Path PUnit.unit PUnit.unit) := ⟨⟨.refl _⟩, fun _ => Path.ext rfl⟩
        .homeomorphOfUnique _ _
      toLoop_base := fun _ => Path.ext rfl }
  act _ := .const _ .unit
  act_base _ _ := rfl
  toLoop_act _ _ _ _ := rfl
  act_one _ := .refl _
  act_zero _ := .refl _
  act_mul _ _ := .refl _
  act_add _ _ := Eq.subst (motive := ContinuousMap.Homotopic _)
    (ContinuousMap.ext fun _ => Path.ext rfl) (.refl _)

/-- An adic `E∞`-ring with one point is complete. -/
theorem isComplete_of_subsingleton (A : AdicEInfinityRing P) [Subsingleton A.ring.carrier] :
    A.IsComplete := by
  have : Unique A.ring.carrier := ⟨⟨A.ring.zero⟩, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨I, hI⟩ := A.isAdicTopology
  refine ⟨I, hI, zeroModule A.ring, ⟨.const _ .unit, (P.isEInfinity_mul.2 2).choose .unit,
    ContinuousMap.isWeakHomotopyEquiv_of_unique _, rfl, .refl _,
    fun _ => ⟨fun a b => by induction a; induction b; rfl⟩⟩, fun _ _ a _ i => ?_⟩
  have : Unique ((zeroModule A.ring).towerLimit a i) :=
    ⟨⟨(fun _ => .unit, fun _ => .const _ .unit), fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩
  exact ContinuousMap.isWeakHomotopyEquiv_of_unique _

end ComplementaryLemmas
