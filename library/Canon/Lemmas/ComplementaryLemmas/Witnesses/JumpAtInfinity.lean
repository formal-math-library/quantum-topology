import Canon.AlgebraicTopology.Quasicategory.IndCompletion.Sanity
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind.Sanity
import Canon.InfinityFoundations.AccessibleCategory.Sanity
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.SatakeTheory.CardinalFilteredColimits.Sanity

/-!
# A functor of Ind-categories that does not preserve filtered colimits

The Ind-category of the natural numbers has one object more than the natural numbers, the colimit of
all of them.  The functor to the Ind-category of `{0 < 1}` that is `0` on the natural numbers and
`1` on this object extends a constant functor and does not preserve filtered colimits.

## Main results

* `ComplementaryLemmas.JumpAtInfinity.comp_jump`: the functor is constant on the natural numbers.
* `ComplementaryLemmas.JumpAtInfinity.not_isCardinalContinuous`: it does not preserve filtered colimits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas.JumpAtInfinity

/-- The Ind-category of the natural numbers. -/
abbrev IndNat : SSet.{u + 1} :=
  indCategory PresheafChain.N.{u} Cardinal.aleph0 Cardinal.isRegular_aleph0

instance : Quasicategory IndNat.{u} :=
  InfinityCat.AccessibleCategorySanity.quasicategory_indCategory _ _ _

/-- The two-element order. -/
abbrev Two : Type (u + 1) := ULift.{u + 1} (Fin 2)

instance (n : SimplexCategoryᵒᵖ) : Small.{u} ((nerve Two.{u}).obj n) :=
  small_of_injective (f := fun σ : (nerve Two.{u}).obj n =>
    (⟨fun i => (σ.obj i).down⟩ : ULift.{u} (Fin (n.unop.len + 1) → Fin 2)))
    fun σ τ h => nerve.ext_of_isThin (funext fun i =>
      ULift.ext _ _ (congrFun (congrArg ULift.down h) i))

/-- The objects `0` and `1` of the two-element order. -/
def vertex (i : Fin 2) : (nerve Two.{u}) _⦋0⦌ := nerveEquiv.symm ⟨i⟩

variable (j : PresheafChain.N.{u} ⟶ IndNat.{u})

/-- An object of the Ind-category has an arrow to one of the natural numbers, embedded by `j`. -/
def IsBounded (x : IndNat.{u} _⦋0⦌) : Prop :=
  ∃ n, Nonempty (Edge x (j.app _ n))

open Classical in
/-- The functor from the Ind-category of the natural numbers to `{0 < 1}` that is `0` on the natural
numbers and `1` at infinity. -/
def jump : IndNat.{u} ⟶ nerve Two.{u} :=
  InfinityCat.nerveHomMk (fun x => if IsBounded j x then ⟨0⟩ else ⟨1⟩) fun e => by
    by_cases hy : IsBounded j (IndNat.{u}.δ 0 e)
    · obtain ⟨n, ⟨a⟩⟩ := hy
      have hx : IsBounded j (IndNat.{u}.δ 1 e) :=
        ⟨n, InfinityCat.nonempty_edge_trans (Edge.mk e rfl rfl) a⟩
      simp only [hx, if_true]
      exact ULift.up_le.2 (Fin.zero_le _)
    · simp only [hy, if_false]
      exact ULift.up_le.2 (Fin.le_last _)

variable {j}

theorem jump_app_of_isBounded {x : IndNat.{u} _⦋0⦌} (h : IsBounded j x) :
    (jump j).app _ x = vertex 0 := by
  refine (InfinityCat.nerveHomMk_app_zero _ _ x).trans ?_
  rw [if_pos h]
  rfl

theorem jump_app_of_not_isBounded {x : IndNat.{u} _⦋0⦌} (h : ¬ IsBounded j x) :
    (jump j).app _ x = vertex 1 := by
  refine (InfinityCat.nerveHomMk_app_zero _ _ x).trans ?_
  rw [if_neg h]
  rfl

variable (j) in
/-- On the natural numbers the functor is constant. -/
theorem comp_jump : j ≫ jump j = const (vertex 0) :=
  nerve_hom_ext_of_vertices fun n =>
    (jump_app_of_isBounded ⟨n, ⟨Edge.id _⟩⟩).trans (const_app_vertex _ _).symm

/-- No arrow leads from `1` to `0`. -/
theorem isEmpty_edge : IsEmpty (Edge (vertex.{u} 1) (vertex.{u} 0)) :=
  ⟨fun e => by
    have h : (⟨1⟩ : Two.{u}) ≤ ⟨0⟩ := leOfHom (nerve.homEquiv e)
    exact absurd (ULift.up_le.1 h) (by decide)⟩

/-- Arrows between representable presheaves come from arrows. -/
theorem nonempty_edge_of_yo {C : SSet.{u + 1}} (Y : YonedaEmbedding.{u} C) {a b : C _⦋0⦌}
    (e : Edge (Y.yo.app _ a) (Y.yo.app _ b)) : Nonempty (Edge a b) := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  obtain ⟨p⟩ := (StableIndSanity.nonempty_value_iff Y a a).2 ⟨Edge.id a⟩
  exact (StableIndSanity.nonempty_value_iff Y a b).1
    (InfinityCat.nonempty_edge_trans p (e.map (evalAt _ (opObjEquiv.symm a))))

/-- The functor does not preserve filtered colimits. -/
theorem not_isCardinalContinuous (Y : YonedaEmbedding.{u} PresheafChain.N.{u})
    (hj : j ≫ Subcomplex.ι _ = Y.yo) (Y' : YonedaEmbedding.{u} (nerve Two.{u}))
    {j' : nerve Two.{u} ⟶ (indCategory (nerve Two.{u}) Cardinal.aleph0
      Cardinal.isRegular_aleph0 : SSet)} (hj' : j' ≫ Subcomplex.ι _ = Y'.yo) :
    ¬ SatakeTheory.IsCardinalContinuous Cardinal.aleph0.{u} (jump j ≫ j') := by
  intro h
  have hcolim := SatakeTheory.CardinalFilteredColimitsSanity.hasCardinalFilteredColimits_indCategory
    PresheafChain.N.{u} Cardinal.isRegular_aleph0
  obtain ⟨c, hc⟩ := hcolim.1 _ IndCompletionSanity.small_chain
    IndCompletionSanity.isCardinalFiltered_chain j
  have hb : ¬ IsBounded j (coconeApex c) := by
    rintro ⟨n, ⟨e⟩⟩
    let m : PresheafChain.N.{u} _⦋0⦌ := nerveEquiv.symm ⟨(nerveEquiv n).down + 1⟩
    obtain ⟨a⟩ := InfinityCat.nonempty_edge_trans (InfinityCat.coconeLeg c m) e
    have a' : Edge (Y.yo.app _ m) (Y.yo.app _ n) := by
      rw [← hj]
      exact a.map (Subcomplex.ι _)
    obtain ⟨a⟩ := nonempty_edge_of_yo Y a'
    have h₀ := leOfHom (nerve.homEquiv a)
    have h : (nerveEquiv n).down + 1 ≤ (nerveEquiv n).down := h₀
    exact absurd h (Nat.not_succ_le_self _)
  obtain ⟨c', hc', -, hcol⟩ := h _ IndCompletionSanity.small_chain j c
    IndCompletionSanity.isCardinalFiltered_chain hc
  obtain ⟨d, hd⟩ := exists_coconeApex_eq_of_upperBound (j ≫ jump j) (⟨0⟩ : Two.{u}) fun n =>
    le_of_eq ((congrArg nerveEquiv (jump_app_of_isBounded ⟨n, ⟨Edge.id _⟩⟩)).trans
      (Equiv.apply_symm_apply _ _))
  have d' : ∃ d' : (coconeSpace (j ≫ jump j ≫ j')) _⦋0⦌, coconeApex d' = j'.app _ (vertex 0) := by
    rw [← Category.assoc]
    exact ⟨(coconeSpaceMap j' _).app _ d, (coconeApex_coconeSpaceMap _ _ _).trans
      (congrArg (j'.app _) (nerveEquiv.injective (hd.trans (Equiv.apply_symm_apply _ _).symm)))⟩
  obtain ⟨d', hd'⟩ := d'
  obtain ⟨e⟩ := IsHomInitial.nonempty_edge hcol d'
  have e' : Edge (coconeApex c') (coconeApex d') := e.map (pullback.snd _ _)
  rw [hc', hd', show (jump j ≫ j').app _ (coconeApex c) = j'.app _ (vertex 1) from
    congrArg (j'.app _) (jump_app_of_not_isBounded hb)] at e'
  have e'' : Edge (Y'.yo.app _ (vertex 1)) (Y'.yo.app _ (vertex 0)) := by
    rw [← hj']
    exact e'.map (Subcomplex.ι _)
  exact (nonempty_edge_of_yo Y' e'').elim isEmpty_edge.false

end ComplementaryLemmas.JumpAtInfinity
