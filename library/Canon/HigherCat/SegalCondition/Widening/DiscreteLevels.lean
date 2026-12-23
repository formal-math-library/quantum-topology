import Canon.HigherCat.SegalCondition
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents
import Canon.Lemmas.HigherCat.DiscreteChains

/-!
# The Segal maps of a simplicial set with discrete levels

Support for the tests of the Segal condition.  When the spaces of objects and of arrows of a
simplicial space are discrete, the paths of a chain are constant and the spaces of chains are
discrete, so a Segal map is a weak homotopy equivalence exactly when it is a bijection.  For a
simplicial set `Y` with the discrete topology on its levels the chains are the paths of edges
of `Y`, and the Segal map of level `m + 1` is a bijection exactly when the spine map
`Y.spine (m + 1)` of Mathlib is one.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite
open scoped unitInterval

/-- A continuous map between discrete spaces is a weak homotopy equivalence exactly when it is
a bijection. -/
theorem isWeakHomotopyEquiv_iff_bijective_of_discrete {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B] (f : C(A, B)) :
    f.IsWeakHomotopyEquiv ↔ Function.Bijective f := by
  constructor
  · intro h
    refine ⟨fun a a' e => ?_, fun b => ?_⟩
    · exact Joined.eq_in_totallyDisconnectedSpace
        (h.joined_of_joined_apply (e ▸ Joined.refl (f a)))
    · obtain ⟨a, ha⟩ := h.exists_joined_apply b
      exact ⟨a, Joined.eq_in_totallyDisconnectedSpace ha⟩
  · intro h
    exact Homeomorph.isWeakHomotopyEquiv
      { toEquiv := Equiv.ofBijective f h
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }

variable (X : SimplicialObject TopCat.{u})

/-- When the space of objects `X_0` is discrete, a chain is determined by its arrows: its paths
are constant. -/
theorem chain_fst_injective [DiscreteTopology (X _⦋0⦌)] (m : ℕ) :
    Function.Injective fun c : SatisfiesSegalCondition.ChainSpace X m => c.1.1 := by
  intro c c' h
  refine Subtype.ext (Prod.ext h (funext fun i => ContinuousMap.ext fun t => ?_))
  have e : ∀ γ : C(I, X _⦋0⦌), γ t = γ 0 := fun γ =>
    PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace I)) γ.continuous
  rw [e (c.1.2 i), e (c'.1.2 i), (c.2 i).1, (c'.2 i).1]
  exact congrArg (fun a : Fin (m + 1) → X _⦋1⦌ => SatisfiesSegalCondition.target X (a i.castSucc)) h

/-- When the spaces `X_0` and `X_1` are discrete, so are the spaces of chains. -/
theorem discreteTopology_chainSpace [DiscreteTopology (X _⦋0⦌)] [DiscreteTopology (X _⦋1⦌)]
    (m : ℕ) : DiscreteTopology (SatisfiesSegalCondition.ChainSpace X m) :=
  DiscreteTopology.of_continuous_injective
    (continuous_fst.comp continuous_subtype_val) (chain_fst_injective X m)

variable (Y : SSet.{u})

instance discreteTopology_comp_discrete (n : SimplexCategoryᵒᵖ) :
    DiscreteTopology ((Y ⋙ TopCat.discrete).obj n) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (Y.obj n)))

/-- The source of an arrow of a simplicial set with discrete levels is its face `d₁`. -/
theorem source_apply_comp_discrete (f : Y _⦋1⦌) :
    SatisfiesSegalCondition.source (Y ⋙ TopCat.discrete) f = Y.δ 1 f :=
  congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => Y.map g.op f)
    SimplexCategory.δ_one_eq_const.symm

/-- The target of an arrow of a simplicial set with discrete levels is its face `d₀`. -/
theorem target_apply_comp_discrete (f : Y _⦋1⦌) :
    SatisfiesSegalCondition.target (Y ⋙ TopCat.discrete) f = Y.δ 0 f :=
  congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => Y.map g.op f)
    SimplexCategory.δ_zero_eq_const.symm

/-- The arrows of a chain of a simplicial set with the discrete topology on its levels: each
arrow ends where the next one starts. -/
def chainArrows (m : ℕ) (c : SatisfiesSegalCondition.ChainSpace (Y ⋙ TopCat.discrete) m) :
    {a : Fin (m + 1) → Y _⦋1⦌ // ∀ i j : Fin (m + 1), i.val + 1 = j.val →
      Y.δ 0 (a i) = Y.δ 1 (a j)} :=
  ⟨c.1.1, fun i j h => by
    have hi : i.val < m := by omega
    have e₁ : i = (⟨i.val, hi⟩ : Fin m).castSucc := rfl
    have e₂ : j = (⟨i.val, hi⟩ : Fin m).succ := Fin.ext h.symm
    have h₀ : c.1.2 ⟨i.val, hi⟩ 1 = c.1.2 ⟨i.val, hi⟩ 0 :=
      PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace I))
        (c.1.2 ⟨i.val, hi⟩).continuous
    have h₁ := (c.2 ⟨i.val, hi⟩).1.trans (target_apply_comp_discrete Y _)
    have h₂ := (c.2 ⟨i.val, hi⟩).2.trans (source_apply_comp_discrete Y _)
    rw [e₂]
    exact h₁.symm.trans (h₀.symm.trans h₂)⟩

theorem bijective_chainArrows (m : ℕ) : Function.Bijective (chainArrows Y m) := by
  constructor
  · intro c c' h
    exact chain_fst_injective (Y ⋙ TopCat.discrete) m (congrArg Subtype.val h)
  · intro a
    refine ⟨⟨(a.1, fun i => ContinuousMap.const I (Y.δ 0 (a.1 i.castSucc))), fun i => ⟨?_, ?_⟩⟩,
      rfl⟩
    · exact (target_apply_comp_discrete Y _).symm
    · exact (a.2 i.castSucc i.succ rfl).trans (source_apply_comp_discrete Y _).symm

/-- The Segal map of level `m + 1` of a simplicial set `Y` with the discrete topology on its
levels is a weak homotopy equivalence exactly when the spine map of `Y` in dimension `m + 1` is
a bijection. -/
theorem isWeakHomotopyEquiv_segalMap_comp_discrete_iff (m : ℕ) :
    (SatisfiesSegalCondition.segalMap (Y ⋙ TopCat.discrete) m).IsWeakHomotopyEquiv ↔
      Function.Bijective (Y.spine (m + 1)) := by
  have := discreteTopology_chainSpace (Y ⋙ TopCat.discrete) m
  rw [isWeakHomotopyEquiv_iff_bijective_of_discrete,
    ← bijective_chain_iff_bijective_spine Y (Nat.succ_pos m)
      (chainArrows Y m ∘ SatisfiesSegalCondition.segalMap (Y ⋙ TopCat.discrete) m)
      (fun _ _ => rfl)]
  exact (Function.Bijective.of_comp_iff' (bijective_chainArrows Y m) _).symm

end HigherCat
