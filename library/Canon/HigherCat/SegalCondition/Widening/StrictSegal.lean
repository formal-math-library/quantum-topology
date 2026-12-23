import Canon.HigherCat.SegalCondition.Widening.DiscreteLevels
import Canon.AlgebraicTopology.LoopSpace.Recognition.Sanity
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ArrowOverInterval

/-!
# Strict fibre products and the Segal condition

Support for the tests of the Segal condition.  The strict Segal map of a simplicial space `X`
sends a simplex to the chain of its consecutive edges, a point of the strict fibre product
`X_1 ×_{X_0} ⋯ ×_{X_0} X_1`, in which the target of each arrow is equal to the source of the
next one.

When the space of objects `X_0` is discrete, the paths of a chain are constant, the spaces of
chains are the strict fibre products, and the Segal maps are the strict Segal maps.

In general the two differ.  For the nerve of the topological category with the unit interval
as its space of objects and a single arrow from `0` to `1` beside the identities, the strict
Segal maps are homeomorphisms, while the second Segal map misses the path component of the
chain made of the arrow, a path from `1` back to `0`, and the arrow again.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite
open scoped unitInterval

/-- The strict Segal map of level `m + 1` of a simplicial space `X`, from `X_{m+1}` to the
strict fibre product of `m + 1` copies of `X_1` over `X_0`: it sends a simplex to the chain of
its consecutive edges, in which the target of each edge is the source of the next one. -/
def strictSegalMapTop (X : SimplicialObject TopCat.{u}) (m : ℕ) :
    C(X _⦋m + 1⦌, {a : Fin (m + 1) → X _⦋1⦌ // ∀ i : Fin m,
      SatisfiesSegalCondition.target X (a i.castSucc) =
        SatisfiesSegalCondition.source X (a i.succ)}) where
  toFun x := ⟨(SatisfiesSegalCondition.segalMap X m x).1.1, fun i =>
    ((SatisfiesSegalCondition.segalMap X m x).2 i).1.symm.trans
      ((SatisfiesSegalCondition.segalMap X m x).2 i).2⟩
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).comp
      (SatisfiesSegalCondition.segalMap X m).continuous) _

section DiscreteObjects

variable (X : SimplicialObject TopCat.{u}) [DiscreteTopology (X _⦋0⦌)]

/-- When the space of objects `X_0` is discrete, the paths of a chain are constant and the
space of chains, the homotopy fibre product, is the strict fibre product. -/
def chainSpaceHomeomorphOfDiscrete (m : ℕ) :
    SatisfiesSegalCondition.ChainSpace X m ≃ₜ
      {a : Fin (m + 1) → X _⦋1⦌ // ∀ i : Fin m,
        SatisfiesSegalCondition.target X (a i.castSucc) =
          SatisfiesSegalCondition.source X (a i.succ)} where
  toFun c := ⟨c.1.1, fun i => ((c.2 i).1.symm.trans
    (PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace I))
      (c.1.2 i).continuous)).trans (c.2 i).2⟩
  invFun a := ⟨(a.1, fun i => ContinuousMap.const I
    (SatisfiesSegalCondition.target X (a.1 i.castSucc))), fun i => ⟨rfl, a.2 i⟩⟩
  left_inv _ := chain_fst_injective X m rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.prodMk continuous_subtype_val
      (continuous_pi fun i : Fin m => ContinuousMap.continuous_const'.comp
        ((SatisfiesSegalCondition.target X).continuous.comp
          ((continuous_apply i.castSucc).comp continuous_subtype_val)))) _

/-- When the space of objects is discrete, a Segal map is a weak homotopy equivalence exactly
when the strict Segal map of the same level is one. -/
theorem isWeakHomotopyEquiv_segalMap_iff_strictSegalMapTop (m : ℕ) :
    (SatisfiesSegalCondition.segalMap X m).IsWeakHomotopyEquiv ↔
      (strictSegalMapTop X m).IsWeakHomotopyEquiv := by
  have e : strictSegalMapTop X m = (chainSpaceHomeomorphOfDiscrete X m : C(_, _)).comp
      (SatisfiesSegalCondition.segalMap X m) := rfl
  rw [e]
  exact ⟨fun h => WeakHomotopyEquivSanity.comp (WeakHomotopyEquivSanity.homeomorph _) h,
    fun h => WeakHomotopyEquivSanity.of_comp_left (WeakHomotopyEquivSanity.homeomorph _) h⟩

end DiscreteObjects

open CategoryTheory.SimplicialObject

theorem target_eq_source_arrowChains_iff (f g : ArrowChain 1) :
    SatisfiesSegalCondition.target arrowChains f = SatisfiesSegalCondition.source arrowChains g ↔
      f.1 1 = g.1 0 :=
  ⟨fun h => congrFun (congrArg Subtype.val h) 0, fun h => Subtype.ext (funext fun j => by
    rw [Subsingleton.elim (α := Fin 1) j 0]
    exact h)⟩

/-- The strict Segal maps of the nerve of the arrow over the interval are homeomorphisms. -/
theorem isHomeomorph_strictSegalMapTop_arrowChains (m : ℕ) :
    IsHomeomorph (strictSegalMapTop arrowChains m) :=
  (Homeomorph.subtype (Homeomorph.refl (Fin (m + 1) → ArrowChain 1)) fun _ =>
    forall_congr' fun _ =>
      (target_eq_source_arrowChains_iff _ _).symm).isHomeomorph.comp
    (ArrowChain.isHomeomorph_spine m)

/-- The nerve of the arrow over the interval is not a Segal space: no `2`-simplex has a chain
in the path component of the chain made of the arrow, the path `t ↦ 1 - t` from its target
back to its source, and the arrow again. -/
theorem not_satisfiesSegalCondition_arrowChains : ¬ SatisfiesSegalCondition arrowChains := by
  intro h
  let γ : C(I, ArrowChain 0) :=
    ⟨fun t => ⟨fun _ => unitInterval.symm t, Or.inl fun _ _ => rfl⟩,
      Continuous.subtype_mk (continuous_pi fun _ => unitInterval.continuous_symm) _⟩
  have h₀ : γ 0 = SatisfiesSegalCondition.target arrowChains ArrowChain.arrow :=
    Subtype.ext (funext fun j => by
      rw [Subsingleton.elim (α := Fin 1) j 0]
      exact unitInterval.symm_zero)
  have h₁ : γ 1 = SatisfiesSegalCondition.source arrowChains ArrowChain.arrow :=
    Subtype.ext (funext fun j => by
      rw [Subsingleton.elim (α := Fin 1) j 0]
      exact unitInterval.symm_one)
  obtain ⟨s, hs⟩ := (h 1).exists_joined_apply
    ⟨(fun _ => ArrowChain.arrow, fun _ => γ), fun _ => ⟨h₀, h₁⟩⟩
  have key : ∀ i : Fin 2,
      ArrowChain.gap (ArrowChain.pull (SimplexCategory.mkOfSucc i).toOrderHom s) = 1 :=
    fun i => (ArrowChain.gap_eq_of_joined
      (hs.map (f := fun c : SatisfiesSegalCondition.ChainSpace arrowChains 1 => c.1.1 i)
        ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)))).trans
      ArrowChain.gap_arrow
  have k₀ : ((s.1 1 : I) : ℝ) - (s.1 0 : ℝ) = 1 := key 0
  have k₁ : ((s.1 2 : I) : ℝ) - (s.1 1 : ℝ) = 1 := key 1
  linarith [(s.1 2).2.2, (s.1 0).2.1]

end HigherCat
