/-
Graphs with a portion shaped like the letter H and the weight system of the cross product.
-/
import Canon.Jacobi.InnerProduct
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.StateSumLoops

/-!
# Portions of trivalent graphs

A trivalent graph with a marked portion is a graph `E` with some legs, closed up by a graph `T` with
the same legs: every leg of `E` is glued to the leg of `T` with the same name.  A circle without
vertices that closes counts as a scalar.  For the scalar `3` the weight system of the cross product
is the sum, over the colours of the legs, of the products of the weights of `E` and of `T`.

The portions of the `A₁` relations have the four ends `0` (top left), `1` (bottom left), `2` (bottom
right) and `3` (top right): the letter H, two parallel strands and two crossed strands.

## Main definitions and results

* `Checks.SlTwoReduction.fill δ E T`: the graph `E` closed up by `T`.
* `Checks.SlTwoReduction.epsilonWeight_fill`: its weight.
* `Checks.SlTwoReduction.letterH`, `parallel`, `crossed`: the portions.
* `Checks.SlTwoReduction.epsilonWeight_fill_letterH`: the relation between them.
-/

open Jacobi Jacobi.Diagram

noncomputable section

namespace Checks.SlTwoReduction

variable (R : Type*) [CommRing R] {L : Type*} [Fintype L] [DecidableEq L]

/-- The graph `E` closed up by the graph `T` with the same legs: each leg of `E` is glued to the leg
of `T` with the same name, and a circle without vertices that closes counts as the scalar `δ`. -/
def fill (δ : R) : Space R L →ₗ[R] Space R L →ₗ[R] Space R Empty :=
  (Space.union R).compr₂ ((Space.relabelLegs R (Equiv.equivEmpty _)).comp
    (Space.contract R δ (pairLegs (Equiv.refl L)) (pairLegs_pairLegs _)))

/-- Closing up the classes of two graphs. -/
theorem fill_cls_cls (δ : R) {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (E : Diagram V L) (T : Diagram W L) :
    fill R δ (E.cls R) (T.cls R) = δ ^ (E.sum T).glueLoops (pairLegs (Equiv.refl L)) •
      (((E.sum T).glue (pairLegs (Equiv.refl L)) ((E.sum T).glueValid_of_involutive
        (pairLegs_pairLegs _))).relabelLegs (Equiv.equivEmpty _)).cls R := by
  rw [fill, LinearMap.compr₂_apply, Space.union_cls_cls, LinearMap.comp_apply, Space.contract_cls,
    map_smul, Space.relabelLegs_cls]

/-- **The weight of a graph closed up by a portion**, a circle counting as `3`: the sum over the
colours of the legs of the products of the two weights. -/
theorem epsilonWeight_fill (x y : Space R L) :
    Space.epsilonWeight R Empty.elim (fill R 3 x y) =
      ∑ a : L → Fin 3, Space.epsilonWeight R a x * Space.epsilonWeight R a y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul,
      Finset.sum_add_distrib]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_assoc,
      Finset.mul_sum]
  | hof n E =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy', mul_add, Finset.sum_add_distrib]
    | hsmul r y hy => simp only [map_smul, hy, smul_eq_mul, mul_left_comm, Finset.mul_sum]
    | hof n' T =>
      have h := card_pow_mul_stateSum_glue (ι := Fin 3) (E.sum T)
        (pairLegs_pairLegs (Equiv.refl L)) ((E.sum T).glueValid_of_involutive
          (pairLegs_pairLegs _)) (epsilon R) fun l => isEmptyElim l
      rw [Fintype.card_fin, Nat.cast_ofNat] at h
      rw [← Diagram.cls_fin, ← Diagram.cls_fin (R := R) n' T, fill_cls_cls, map_smul, smul_eq_mul]
      simp only [Space.epsilonWeight, Space.weight_cls, stateSum_relabelLegs]
      refine (congrArg _ (congrArg _ (Subsingleton.elim _ _))).trans (h.trans ?_)
      rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow L L (Fin 3)) _
        (fun p => if p.2 = p.1 then stateSum (epsilon R) E p.1 * stateSum (epsilon R) T p.2 else 0)
        fun a => ?_, Fintype.sum_prod_type]
      · exact Finset.sum_congr rfl fun a _ => Fintype.sum_ite_eq' _ _
      · rw [← Sum.elim_comp_inl_inr a, stateSum_sum]
        refine if_congr ⟨fun h => funext fun l => h.1 (Sum.inl l), fun h => ⟨?_, isEmptyElim⟩⟩ rfl
          rfl
        have h' : ∀ l, a (Sum.inr l) = a (Sum.inl l) := congrFun h
        rintro (l | l)
        · exact h' l
        · exact (h' l).symm

/-! ### The portions of the `A₁` relations -/

/-- The partner of a half-edge of the letter H. -/
def letterHPair : HalfEdge (Fin 2) (Fin 4) → HalfEdge (Fin 2) (Fin 4)
  | Sum.inl (v, i) => ![![Sum.inl (1, 0), Sum.inr 0, Sum.inr 1],
      ![Sum.inl (0, 0), Sum.inr 2, Sum.inr 3]] v i
  | Sum.inr l => ![Sum.inl (0, 1), Sum.inl (0, 2), Sum.inl (1, 1), Sum.inl (1, 2)] l

/-- The letter H: two trivalent vertices joined by the bar, the left one with the ends `0` (top) and
`1` (bottom), the right one with the ends `2` (bottom) and `3` (top), each vertex with its
counterclockwise cyclic order. -/
def letterH : Diagram (Fin 2) (Fin 4) where
  pair := Function.Involutive.toPerm letterHPair (by unfold Function.Involutive; decide)
  pair_pair := by decide
  pair_ne := by decide

/-- Two parallel strands: one joins the ends `0` and `3` at the top, the other the ends `1` and `2`
at the bottom. -/
def parallel : Diagram Empty (Fin 4) := SmallDiagram.nestedChords.graph

/-- Two crossed strands: one joins the ends `0` and `2`, the other the ends `1` and `3`. -/
def crossed : Diagram Empty (Fin 4) := SmallDiagram.crossedChords.graph

/-- The edge of the letter H to which a half-edge belongs: the bar is `0`. -/
def letterHEdge : HalfEdge (Fin 2) (Fin 4) → Fin 5
  | Sum.inl (v, i) => ![![0, 1, 2], ![0, 3, 4]] v i
  | Sum.inr l => l.succ

/-- The state sum of the letter H is the difference of the scalar products along the crossed and
along the parallel strands: the product of two cross products. -/
theorem stateSum_letterH (c : Fin 4 → Fin 3) : letterH.stateSum epsilonInt c =
    (if c 0 = c 2 ∧ c 1 = c 3 then 1 else 0) - if c 0 = c 3 ∧ c 1 = c 2 then 1 else 0 := by
  have key : ∀ i j k l : Fin 3, ∑ a, epsilonInt a i j * epsilonInt a k l =
      (if i = k ∧ j = l then 1 else 0) - if i = l ∧ j = k then 1 else 0 := by decide
  rw [stateSum_eq_sum_comp epsilonInt letterH c letterHEdge (by decide) (by decide),
    sum_fin_succ_fun, ← key]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single c]
  · exact (if_pos fun l => rfl).trans (Fin.prod_univ_two _)
  · exact fun k _ hk => if_neg fun h => hk (funext h)
  · exact fun h => absurd (Finset.mem_univ c) h

/-- The state sum of a graph without vertices. -/
theorem stateSum_of_pair_inr {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ι → R)
    {G : Diagram Empty L} {σ : L → L} (hG : ∀ l, G.pair (Sum.inr l) = Sum.inr (σ l)) (c : L → ι) :
    stateSum f G c = if ∀ l, c (σ l) = c l then 1 else 0 := by
  refine (Finset.sum_eq_single (Sum.elim (fun x => x.1.elim) c) ?_ ?_).trans ?_
  · refine fun col _ hcol => if_neg fun h => hcol (funext ?_)
    rintro (x | l)
    · exact x.1.elim
    · exact h.2 l
  · exact fun h => absurd (Finset.mem_univ _) h
  · refine if_congr ⟨fun h l => ?_, fun h => ⟨?_, fun l => rfl⟩⟩ (Fintype.prod_empty _) rfl
    · have := h.1 (Sum.inr l)
      rwa [hG] at this
    · rintro (x | l)
      · exact x.1.elim
      · rw [hG]
        exact h l

/-- **The `A₁` relation for the weight system of the cross product.** -/
theorem epsilonWeight_fill_letterH (x : Space R (Fin 4)) :
    Space.epsilonWeight R Empty.elim (fill R 3 x (letterH.cls R)) =
      Space.epsilonWeight R Empty.elim (fill R 3 x (crossed.cls R)) -
        Space.epsilonWeight R Empty.elim (fill R 3 x (parallel.cls R)) := by
  have hc : ∀ a : Fin 4 → Fin 3, crossed.stateSum epsilonInt a =
      if a 0 = a 2 ∧ a 1 = a 3 then 1 else 0 := fun a => by
    refine (stateSum_of_pair_inr ℤ epsilonInt (σ := ![2, 3, 0, 1]) (by decide) a).trans
      (ite_congr (propext ⟨fun h => ⟨h 2, h 3⟩, fun h l => ?_⟩) (fun _ => rfl) fun _ => rfl)
    fin_cases l <;> simp [h.1, h.2]
  have hp : ∀ a : Fin 4 → Fin 3, parallel.stateSum epsilonInt a =
      if a 0 = a 3 ∧ a 1 = a 2 then 1 else 0 := fun a => by
    refine (stateSum_of_pair_inr ℤ epsilonInt (σ := ![3, 2, 1, 0]) (by decide) a).trans
      (ite_congr (propext ⟨fun h => ⟨h 3, h 2⟩, fun h l => ?_⟩) (fun _ => rfl) fun _ => rfl)
    fin_cases l <;> simp [h.1, h.2]
  rw [epsilonWeight_fill, epsilonWeight_fill, epsilonWeight_fill, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_sub, Space.epsilonWeight_cls, Space.epsilonWeight_cls, Space.epsilonWeight_cls,
    stateSum_letterH, ← Int.cast_sub, hc, hp]

end Checks.SlTwoReduction

end
