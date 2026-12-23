import Canon.Jacobi.PartiallyMarkedSpace
import Canon.Jacobi.MarkedSpace.Sanity
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.CycleDiagrams
import Canon.Lemmas.Jacobi.TangleSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tests of the space of partially marked diagrams

The relations hold between the classes of partially marked diagrams, and a function on partially
marked diagrams that respects them gives a linear map on the space.

The two ends are the spaces `B` and `B^m`. The unmarked diagrams span a copy of the space `B` of
Chinese characters: sending a Chinese character to itself, unmarked, is an injective linear map
from `B`. The fully marked diagrams span a copy of the space `B^m` of marked diagrams: sending a
marked diagram to itself is an injective linear map from `B^m`.

The relations of `B` and of `B^m` are told apart: the unmarked tripod vanishes over the rational
numbers and the tripod marked `=` three times does not. No marked AS is imposed at a vertex with
an unmarked loop: there the third arc marked `=` and the third arc marked `×` give different
elements, while with a marked loop they give the same element; the class still depends only on
the cyclic order at such a vertex. The unmarked strut and the strut marked `=` differ. No IH is
imposed on an `I` with unmarked outer arcs, nor on a fully marked `I` whose middle arc is marked
`×`: each differs from its `H`.
-/

noncomputable section

namespace Jacobi

namespace PartiallyMarkedSpaceTest

open Finsupp PartiallyMarkedDiagram PartiallyMarkedSpace SmallDiagram

/-! ### The relations -/

section Relations

variable (k : Type*) [CommRing k]

/-- Identified partially marked diagrams have the same class. -/
theorem of_eq_of_iso {M N : PartiallyMarkedDiagram} (h : M.Iso N) : of k N = of k M :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨M, N, h, rfl⟩))))))

/-- The class of a diagram depends only on the cyclic order at a trivalent vertex, whatever the
marks of its half-edges: a turn of the three slots does not change it. -/
theorem of_swapSlots_swapSlots (M : PartiallyMarkedDiagram) (v : M.diagram.V) :
    of k ((M.swapSlots v 0 1).swapSlots v 1 2) = of k M :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨M, v, rfl⟩))))))

/-- AS of `B`: reversing the cyclic order at a trivalent vertex with three unmarked half-edges
changes the sign. -/
theorem of_swapSlots_eq_neg (M : PartiallyMarkedDiagram) (v : M.diagram.V) {i j : Fin 3}
    (hij : i ≠ j) (hv : ∀ a, M.mark (Sum.inl (v, a)) = none) :
    of k (M.swapSlots v i j) = - of k M :=
  eq_neg_of_add_eq_zero_left ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨M, v, i, j, hij, hv, rfl⟩))))))

/-- IHX of `B`, for an unmarked arc between slots `0` of two different vertices whose other
half-edges are unmarked. -/
theorem of_eq_add_ihxSwap (M : PartiallyMarkedDiagram) {v w : M.diagram.V}
    (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w)
    (hm : ∀ a, M.mark (Sum.inl (v, a)) = none ∧ M.mark (Sum.inl (w, a)) = none) :
    of k M = of k (M.ihxSwap v w 1 hD (by decide)) + of k (M.ihxSwap v w 2 hD (by decide)) := by
  have h0 : of k M - of k (M.ihxSwap v w 1 hD (by decide))
      - of k (M.ihxSwap v w 2 hD (by decide)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
      (Or.inl (Or.inl (Or.inr ⟨M, v, w, hD, hvw, hm, rfl⟩))))
  rw [sub_sub, sub_eq_zero] at h0
  exact h0

/-- AS of `B^m`: at a trivalent vertex with three marked half-edges, reversing the cyclic order
and adding a `×` on each of the three half-edges does not change the class. -/
theorem of_addCrosses_swapSlots (M : PartiallyMarkedDiagram) (v : M.diagram.V) {i j : Fin 3}
    (hij : i ≠ j) (hv : ∀ a, M.mark (Sum.inl (v, a)) ≠ none) :
    of k ((M.swapSlots v i j).addCrosses v) = of k M :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span
    (Or.inl (Or.inr ⟨M, v, i, j, hij, hv, rfl⟩)))

/-- IH of `B^m`: for an arc marked `=` between slots `0` of two different vertices whose other
half-edges are marked, the `I` and the `H` have the same class. -/
theorem of_turn (M : PartiallyMarkedDiagram) {v w : M.diagram.V}
    (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w)
    (hc : M.mark (Sum.inl (v, 0)) = some false)
    (hm : ∀ a, M.mark (Sum.inl (v, a)) ≠ none ∧ M.mark (Sum.inl (w, a)) ≠ none) :
    of k (M.turn v w hD) = of k M :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span (Or.inr ⟨M, v, w, hD, hvw, hc, hm, rfl⟩))

/-- A function on partially marked diagrams with values in a module that respects the
identifications and the four relations gives a linear map on the space of partially marked
diagrams. -/
theorem exists_lift {A : Type*} [AddCommGroup A] [Module k A] (F : PartiallyMarkedDiagram → A)
    (hiso : ∀ M N : PartiallyMarkedDiagram, M.Iso N → F N = F M)
    (hrot : ∀ (M : PartiallyMarkedDiagram) (v : M.diagram.V),
      F ((M.swapSlots v 0 1).swapSlots v 1 2) = F M)
    (has : ∀ (M : PartiallyMarkedDiagram) (v : M.diagram.V) (i j : Fin 3), i ≠ j →
      (∀ a, M.mark (Sum.inl (v, a)) = none) → F (M.swapSlots v i j) = - F M)
    (hihx : ∀ (M : PartiallyMarkedDiagram) (v w : M.diagram.V)
      (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      (∀ a, M.mark (Sum.inl (v, a)) = none ∧ M.mark (Sum.inl (w, a)) = none) →
      F M = F (M.ihxSwap v w 1 hD (by decide)) + F (M.ihxSwap v w 2 hD (by decide)))
    (hasm : ∀ (M : PartiallyMarkedDiagram) (v : M.diagram.V) (i j : Fin 3), i ≠ j →
      (∀ a, M.mark (Sum.inl (v, a)) ≠ none) → F ((M.swapSlots v i j).addCrosses v) = F M)
    (hih : ∀ (M : PartiallyMarkedDiagram) (v w : M.diagram.V)
      (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      M.mark (Sum.inl (v, 0)) = some false →
      (∀ a, M.mark (Sum.inl (v, a)) ≠ none ∧ M.mark (Sum.inl (w, a)) ≠ none) →
      F (M.turn v w hD) = F M) :
    ∃ φ : PartiallyMarkedSpace k →ₗ[k] A, ∀ M, φ (of k M) = F M := by
  have hker : Submodule.span k (PartiallyMarkedSpace.relators k) ≤ LinearMap.ker (Finsupp.linearCombination k F) := by
    rw [Submodule.span_le]
    rintro x (((((⟨M, N, h, rfl⟩ | ⟨M, v, rfl⟩) | ⟨M, v, i, j, hij, hv, rfl⟩) |
      ⟨M, v, w, hD, hvw, hm, rfl⟩) | ⟨M, v, i, j, hij, hv, rfl⟩) |
        ⟨M, v, w, hD, hvw, hc, hm, rfl⟩)
    · simp [hiso M N h]
    · simp [hrot M v]
    · simp [has M v i j hij hv]
    · simp [hihx M v w hD hvw hm]
    · simp [hasm M v i j hij hv]
    · simp [hih M v w hD hvw hc hm]
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination k F) hker, fun M => ?_⟩
  change Submodule.liftQ _ (Finsupp.linearCombination k F) hker
    (Submodule.Quotient.mk (single M 1)) = F M
  simp

end Relations

/-! ### The unmarked diagrams: the space `B` -/

section Open

variable (k : Type*) [CommRing k]

/-- Chinese characters whose graphs correspond under bijections of the vertices are identified
in `B`: the order in which the univalent vertices are listed plays no role. -/
theorem iso_of_graph {D E : TangleDiagram Unit} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (h : E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) :
    TangleDiagram.Iso (fun _ : Unit => SiteKind.asterisk) D E := by
  refine ⟨f, g, h, fun s => ?_⟩
  refine (List.perm_ext_iff_of_nodup (E.legs_nodup s)
    ((D.legs_nodup s).map g.injective)).mpr fun a => ⟨fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨t, ht⟩ := D.legs_cover (g.symm a)
    exact List.mem_map.mpr ⟨g.symm a, ht, by simp⟩
  · obtain ⟨t, ht⟩ := E.legs_cover a
    exact ht

/-- The marks of a diagram are all `none` before a permutation of the half-edges when they are
so after it. -/
theorem forall_mark_comp {α : Type*} (m : α → Option Bool) (σ : Equiv.Perm α)
    (p : Option Bool → Prop) : (∀ x, p (m (σ x))) ↔ ∀ x, p (m x) :=
  ⟨fun h x => by simpa using h (σ.symm x), fun h x => h (σ x)⟩

/-- A diagram with no marked arc is a diagram of `B`: sending a Chinese character to itself,
with no arc marked, is a linear map from `B` to the space of partially marked diagrams. -/
theorem exists_ofOpen : ∃ φ : OpenSpace k →ₗ[k] PartiallyMarkedSpace k,
    ∀ D : TangleDiagram Unit, φ (TangleSpace.of k _ D) =
      PartiallyMarkedSpace.of k ⟨D, fun _ => none, fun _ => rfl⟩ := by
  refine ⟨TangleSpace.lift
    (fun D => PartiallyMarkedSpace.of k ⟨D, fun _ => none, fun _ => rfl⟩) ?_ ?_ ?_ ?_ ?_,
    fun D => TangleSpace.lift_of _ _ _ _ _ _ D⟩
  · rintro D E ⟨f, g, hg, -⟩
    exact of_eq_of_iso k ⟨f, g, hg, fun _ => rfl⟩
  · intro D v i j hij
    exact of_swapSlots_eq_neg k ⟨D, fun _ => none, fun _ => rfl⟩ v hij fun _ => rfl
  · intro D v w hD hvw
    exact of_eq_add_ihxSwap k ⟨D, fun _ => none, fun _ => rfl⟩ hD hvw fun _ => ⟨rfl, rfl⟩
  · intro D s l₁ l₂ p q hpq hs
    rcases hs with hs | hs <;> cases hs
  · intro D s ℓ hs
    cases hs

open Classical in
/-- The unmarked diagrams are told apart from the others and obey the relations of `B` only: the
linear map that sends an unmarked diagram to its Chinese character in `B`, and every diagram with
a marked arc to zero, is defined on the space of partially marked diagrams. -/
theorem exists_toOpen : ∃ ρ : PartiallyMarkedSpace k →ₗ[k] OpenSpace k,
    (∀ D : TangleDiagram Unit,
      ρ (PartiallyMarkedSpace.of k ⟨D, fun _ => none, fun _ => rfl⟩) = TangleSpace.of k _ D) ∧
    ∀ M : PartiallyMarkedDiagram, (∃ x, M.mark x ≠ none) →
      ρ (PartiallyMarkedSpace.of k M) = 0 := by
  have key : ∃ ρ : PartiallyMarkedSpace k →ₗ[k] OpenSpace k, ∀ M : PartiallyMarkedDiagram,
      ρ (PartiallyMarkedSpace.of k M) = if ∀ x, M.mark x = none then
        TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) M.diagram else 0 := by
    refine exists_lift k _ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro M N ⟨f, g, hg, hc⟩
      have hiff : (∀ x, N.mark x = none) ↔ ∀ x, M.mark x = none :=
        ⟨fun h x => by rw [← hc]; exact h _, fun h y => by
          have h1 := hc ((Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).symm y)
          rw [Equiv.apply_symm_apply] at h1
          rw [h1]; exact h _⟩
      by_cases hM : ∀ x, M.mark x = none
      · rw [if_pos (hiff.mpr hM), if_pos hM]
        exact TangleSpace.of_iso (iso_of_graph f g hg)
      · rw [if_neg (mt hiff.mp hM), if_neg hM]
    · intro M v
      have hiff : (∀ x, ((M.swapSlots v 0 1).swapSlots v 1 2).mark x = none) ↔
          ∀ x, M.mark x = none :=
        (forall_mark_comp (fun x => M.mark (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) x))
          (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) (· = none)).trans
          (forall_mark_comp M.mark (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1))) (· = none))
      by_cases hM : ∀ x, M.mark x = none
      · rw [if_pos (hiff.mpr hM), if_pos hM]
        refine (TangleSpace.of_swapSlots (M.diagram.swapSlots v 0 1) v (by decide)).trans ?_
        rw [TangleSpace.of_swapSlots M.diagram v (by decide), neg_neg]
      · rw [if_neg (mt hiff.mp hM), if_neg hM]
    · intro M v i j hij _
      have hiff : (∀ x, (M.swapSlots v i j).mark x = none) ↔ ∀ x, M.mark x = none :=
        forall_mark_comp M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) (· = none)
      by_cases hM : ∀ x, M.mark x = none
      · rw [if_pos (hiff.mpr hM), if_pos hM]
        exact TangleSpace.of_swapSlots M.diagram v hij
      · rw [if_neg (mt hiff.mp hM), if_neg hM, neg_zero]
    · intro M v w hD hvw _
      have hiff : ∀ (j : Fin 3) (hj : j ≠ 0), (∀ x, (M.ihxSwap v w j hD hj).mark x = none) ↔
          ∀ x, M.mark x = none := fun j _ =>
        forall_mark_comp M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))) (· = none)
      by_cases hM : ∀ x, M.mark x = none
      · rw [if_pos ((hiff 1 (by decide)).mpr hM), if_pos ((hiff 2 (by decide)).mpr hM), if_pos hM]
        exact TangleSpace.of_ihx M.diagram hD hvw
      · rw [if_neg (mt (hiff 1 (by decide)).mp hM), if_neg (mt (hiff 2 (by decide)).mp hM),
          if_neg hM, add_zero]
    · intro M v i j hij hv
      rw [if_neg, if_neg fun h => hv 0 (h _)]
      intro h
      have h1 := h (Sum.inl (v, i))
      change (M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, i)))).map _
        = none at h1
      rw [Equiv.swap_apply_left, Option.map_eq_none_iff] at h1
      exact hv j h1
    · intro M v w hD hvw hc _
      rw [if_neg, if_neg fun h => by simpa [hc] using h (Sum.inl (v, 0))]
      intro h
      have h1 := h (Sum.inl (v, 0))
      change M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))
        (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))
          (Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2)) (Sum.inl (v, 0))))) = none at h1
      have e : ∀ (a b : M.diagram.V) (i j : Fin 3), i ≠ 0 → j ≠ 0 →
          Equiv.swap (Sum.inl (a, i)) (Sum.inl (b, j))
            (Sum.inl (v, 0) : HalfEdge M.diagram.V M.diagram.L) = Sum.inl (v, 0) :=
        fun a b i j hi hj => Equiv.swap_apply_of_ne_of_ne
          (fun h => hi (congrArg Prod.snd (Sum.inl_injective h)).symm)
          (fun h => hj (congrArg Prod.snd (Sum.inl_injective h)).symm)
      rw [e w w 1 2 (by decide) (by decide), e v v 1 2 (by decide) (by decide),
        e v w 2 2 (by decide) (by decide), hc] at h1
      exact Option.some_ne_none _ h1
  obtain ⟨ρ, hρ⟩ := key
  refine ⟨ρ, fun D => ?_, fun M hM => ?_⟩
  · rw [hρ, if_pos fun _ => rfl]
  · rw [hρ, if_neg (not_forall.mpr hM)]

/-- The unmarked part of the space of partially marked diagrams is the space `B`: the linear map
from `B` that sends a Chinese character to itself, unmarked, is injective. -/
theorem exists_ofOpen_injective : ∃ φ : OpenSpace k →ₗ[k] PartiallyMarkedSpace k,
    Function.Injective φ ∧ ∀ D : TangleDiagram Unit, φ (TangleSpace.of k _ D) =
      PartiallyMarkedSpace.of k ⟨D, fun _ => none, fun _ => rfl⟩ := by
  obtain ⟨φ, hφ⟩ := exists_ofOpen k
  obtain ⟨ρ, hρ, -⟩ := exists_toOpen k
  refine ⟨φ, ?_, hφ⟩
  have h : ρ ∘ₗ φ = LinearMap.id := TangleSpace.hom_ext fun D => by
    rw [LinearMap.comp_apply, hφ, hρ, LinearMap.id_apply]
  have hl : Function.LeftInverse ρ φ := fun x => by
    rw [← LinearMap.comp_apply, h, LinearMap.id_apply]
  exact hl.injective

end Open

/-! ### The fully marked diagrams: the space `B^m` -/

/-- A diagram with every arc marked is a marked diagram: sending a marked diagram to itself is a
linear map from the space `B^m` of marked diagrams to the space of partially marked diagrams. The
relations of `B^m` are the relations imposed here on marked arcs. -/
theorem exists_ofMarked (k : Type*) [CommRing k] :
    ∃ ψ : MarkedSpace k →ₗ[k] PartiallyMarkedSpace k, ∀ M : MarkedDiagram,
      ψ (MarkedSpace.of k M) = PartiallyMarkedSpace.of k
        ⟨M.diagram, fun x => some (M.cross x), fun x => congrArg some (M.cross_pair x)⟩ := by
  refine MarkedSpaceTest.exists_lift k _ ?_ ?_ ?_
  · rintro M N ⟨f, g, hg, hc⟩
    exact of_eq_of_iso k ⟨f, g, hg, fun x => congrArg some (hc x)⟩
  · intro M v i j hij
    exact of_addCrosses_swapSlots k
      ⟨M.diagram, fun x => some (M.cross x), fun x => congrArg some (M.cross_pair x)⟩ v hij
      fun _ => Option.some_ne_none _
  · intro M v w hD hvw hc
    exact of_turn k
      ⟨M.diagram, fun x => some (M.cross x), fun x => congrArg some (M.cross_pair x)⟩ hD hvw
      (congrArg some hc) fun _ => ⟨Option.some_ne_none _, Option.some_ne_none _⟩

/-! ### Identified diagrams -/

/-- Identification is symmetric. -/
theorem iso_symm {M N : PartiallyMarkedDiagram} (h : M.Iso N) : N.Iso M := by
  obtain ⟨f, g, hg, hc⟩ := h
  refine ⟨f.symm, g.symm, ?_, fun y => ?_⟩
  · have he : (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).trans
        (Equiv.sumCongr (Equiv.prodCongr f.symm (Equiv.refl (Fin 3))) g.symm) = Equiv.refl _ := by
      ext x
      rcases x with ⟨v, i⟩ | l <;> simp
    rw [hg, Diagram.map_map, he, Diagram.map_refl]
  · have h := hc (Equiv.sumCongr (Equiv.prodCongr f.symm (Equiv.refl (Fin 3))) g.symm y)
    rw [← h]
    rcases y with ⟨v, i⟩ | l <;> simp

/-! ### Marked and unmarked arcs obey different relations -/

open Classical in
/-- The fully marked diagrams are told apart from the others: the linear functional with value
`1` on the diagrams all of whose arcs are marked, and `0` on the diagrams with an unmarked arc, is
defined on the space of partially marked diagrams. The relations on marked arcs have coefficient
`+1`. -/
theorem exists_fullyMarked (k : Type*) [CommRing k] :
    ∃ φ : PartiallyMarkedSpace k →ₗ[k] k, ∀ M : PartiallyMarkedDiagram,
      φ (PartiallyMarkedSpace.of k M) = if ∀ x, M.mark x ≠ none then 1 else 0 := by
  have hcomp : ∀ (M : PartiallyMarkedDiagram) (a b : HalfEdge M.diagram.V M.diagram.L),
      (∀ x, M.mark (Equiv.swap a b x) ≠ none) ↔ ∀ x, M.mark x ≠ none := fun M a b =>
    forall_mark_comp M.mark (Equiv.swap a b) (· ≠ none)
  refine exists_lift k _ ?_ ?_ ?_ ?_ ?_ ?_
  · have key : ∀ M N : PartiallyMarkedDiagram, M.Iso N → (∀ x, M.mark x ≠ none) →
        ∀ x, N.mark x ≠ none := by
      rintro M N ⟨f, g, -, hc⟩ h y
      have h1 := hc ((Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).symm y)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1]
      exact h _
    exact fun M N h => if_congr ⟨key N M (iso_symm h), key M N h⟩ rfl rfl
  · intro M v
    exact if_congr ((forall_mark_comp
      (fun x => M.mark (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) x))
      (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) (· ≠ none)).trans (hcomp M _ _)) rfl rfl
  · intro M v i j _ hv
    have hn : ¬∀ x, M.mark x ≠ none := fun h => h _ (hv 0)
    have h1 : ¬∀ x, (M.swapSlots v i j).mark x ≠ none := mt (hcomp M _ _).mp hn
    rw [if_neg h1, if_neg hn, neg_zero]
  · intro M v w hD _ hm
    have hn : ¬∀ x, M.mark x ≠ none := fun h => h _ (hm 0).1
    have h1 : ∀ (j : Fin 3) (hj : j ≠ 0), ¬∀ x, (M.ihxSwap v w j hD hj).mark x ≠ none :=
      fun j _ => mt (hcomp M _ _).mp hn
    rw [if_neg (h1 1 (by decide)), if_neg (h1 2 (by decide)), if_neg hn, add_zero]
  · intro M v i j _ _
    refine if_congr (Iff.trans (forall_congr' fun x => ?_) (hcomp M (Sum.inl (v, i))
      (Sum.inl (v, j)))) rfl rfl
    change (M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)).map _ ≠ none ↔ _
    rw [Ne, Option.map_eq_none_iff]
  · intro M v w hD _ _ _
    exact if_congr (((forall_mark_comp
      (fun x => M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))
        (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) x)))
      (Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2))) (· ≠ none)).trans (forall_mark_comp
      (fun x => M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) x))
      (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) (· ≠ none))).trans (hcomp M _ _)) rfl rfl

/-- The unmarked tripod vanishes over the rational numbers, as in `B`: reversing the cyclic
order at its vertex gives the same diagram and changes the sign. -/
theorem of_tripod_unmarked :
    PartiallyMarkedSpace.of ℚ ⟨tripod, fun _ => none, fun _ => rfl⟩ = 0 := by
  have h1 := of_swapSlots_eq_neg ℚ ⟨tripod, fun _ => none, fun _ => rfl⟩ () (i := 1) (j := 2)
    (by decide) fun _ => rfl
  have h2 : PartiallyMarkedDiagram.Iso
      (PartiallyMarkedDiagram.swapSlots ⟨tripod, fun _ => none, fun _ => rfl⟩ () 1 2)
      ⟨tripod, fun _ => none, fun _ => rfl⟩ := by
    refine ⟨Equiv.refl Unit, (Equiv.swap 1 2 : Equiv.Perm (Fin 3)), ?_, fun _ => rfl⟩
    ext x
    rcases x with ⟨⟨⟩, i⟩ | l
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  rw [← of_eq_of_iso ℚ h2] at h1
  have h3 : (2 : ℚ) • PartiallyMarkedSpace.of ℚ ⟨tripod, fun _ => none, fun _ => rfl⟩ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The tripod marked `=` three times does not vanish: on marked arcs AS has no sign. -/
theorem of_tripod_marked_ne_zero :
    PartiallyMarkedSpace.of ℚ ⟨tripod, fun _ => some false, fun _ => rfl⟩ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_fullyMarked ℚ
  intro h
  have h1 := hφ ⟨tripod, fun _ => some false, fun _ => rfl⟩
  rw [h, map_zero, if_pos fun _ => Option.some_ne_none _] at h1
  exact zero_ne_one h1

/-- The unmarked strut and the strut marked `=` are different elements. -/
theorem of_strut_ne :
    PartiallyMarkedSpace.of ℤ ⟨strut, fun _ => none, fun _ => rfl⟩ ≠
      PartiallyMarkedSpace.of ℤ ⟨strut, fun _ => some false, fun _ => rfl⟩ := by
  obtain ⟨φ, hφ⟩ := exists_fullyMarked ℤ
  intro h
  have h1 := congrArg φ h
  rw [hφ, hφ, if_neg fun h => h (Sum.inr (0 : Fin 2)) rfl,
    if_pos fun _ => Option.some_ne_none _] at h1
  exact zero_ne_one h1

/-! ### A vertex with an unmarked loop -/

/-- The marks of a graph with one trivalent vertex at which an unmarked half-edge and a half-edge
marked `×` meet. -/
def IsMixedStar {V L : Type} [Fintype V] (m : HalfEdge V L → Option Bool) : Prop :=
  Fintype.card V = 1 ∧ (∃ p : V × Fin 3, m (Sum.inl p) = none) ∧
    ∃ p : V × Fin 3, m (Sum.inl p) = some true

/-- An exchange of two half-edges at trivalent vertices permutes the marks read at trivalent
vertices. -/
theorem exists_inl_comp_swap {V L : Type} [DecidableEq V] [DecidableEq L]
    (m : HalfEdge V L → Option Bool) (a b : V × Fin 3) (c : Option Bool) :
    (∃ p : V × Fin 3, m (Equiv.swap (Sum.inl a) (Sum.inl b) (Sum.inl p)) = c) ↔
      ∃ p : V × Fin 3, m (Sum.inl p) = c := by
  constructor
  · rintro ⟨p, hp⟩
    rw [Sum.inl_injective.swap_apply] at hp
    exact ⟨_, hp⟩
  · rintro ⟨p, hp⟩
    refine ⟨Equiv.swap a b p, ?_⟩
    rw [Sum.inl_injective.swap_apply, Equiv.swap_apply_self]
    exact hp

/-- An exchange of two half-edges at trivalent vertices keeps the kind. -/
theorem isMixedStar_comp_swap {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (m : HalfEdge V L → Option Bool) (a b : V × Fin 3) :
    IsMixedStar (fun x => m (Equiv.swap (Sum.inl a) (Sum.inl b) x)) ↔ IsMixedStar m :=
  and_congr Iff.rfl (and_congr (exists_inl_comp_swap m a b none)
    (exists_inl_comp_swap m a b (some true)))

/-- When the three half-edges of the one trivalent vertex are marked, they stay marked under an
exchange of two of them and a change of the marks, and the kind is excluded. -/
theorem not_isMixedStar_map {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (m : HalfEdge V L → Option Bool) (v : V) (i j : Fin 3) (F : HalfEdge V L → Bool → Bool)
    (hv : ∀ a, m (Sum.inl (v, a)) ≠ none) :
    ¬IsMixedStar fun x => (m (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)).map (F x) := by
  rintro ⟨hV, ⟨p, hp⟩, -⟩
  rw [Option.map_eq_none_iff, Sum.inl_injective.swap_apply] at hp
  generalize Equiv.swap (v, i) (v, j) p = q at hp
  have h2 : q = (v, q.2) := Prod.ext (Fintype.card_le_one_iff.mp hV.le _ _) rfl
  rw [h2] at hp
  exact hv q.2 hp

/-- Identified diagrams are of this kind together. -/
theorem isMixedStar_of_iso {M N : PartiallyMarkedDiagram} (h : M.Iso N)
    (hM : IsMixedStar M.mark) : IsMixedStar N.mark := by
  obtain ⟨f, g, -, hc⟩ := h
  obtain ⟨hV, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hM
  exact ⟨by rw [← Fintype.card_congr f]; exact hV,
    ⟨(f p.1, p.2), (hc (Sum.inl p)).trans hp⟩, ⟨(f q.1, q.2), (hc (Sum.inl q)).trans hq⟩⟩

open Classical in
/-- No marked AS is imposed at a vertex with an unmarked half-edge: at a vertex with an unmarked
loop, the third arc marked `=` and the third arc marked `×` give different elements. The
functional that tells them apart takes the value `1` on the diagrams with one trivalent vertex
at which an unmarked half-edge and a half-edge marked `×` meet. -/
theorem of_lollipop_ne :
    PartiallyMarkedSpace.of ℤ ⟨lollipop (),
        Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some false else none)
          (fun _ : Unit => some false), by decide⟩ ≠
      PartiallyMarkedSpace.of ℤ ⟨lollipop (),
        Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some true else none)
          (fun _ : Unit => some true), by decide⟩ := by
  have key : ∃ φ : PartiallyMarkedSpace ℤ →ₗ[ℤ] ℤ, ∀ M : PartiallyMarkedDiagram,
      φ (PartiallyMarkedSpace.of ℤ M) = if IsMixedStar M.mark then 1 else 0 := by
    refine exists_lift ℤ _ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun M N h => if_congr ⟨isMixedStar_of_iso (iso_symm h), isMixedStar_of_iso h⟩ rfl rfl
    · intro M v
      exact if_congr ((isMixedStar_comp_swap
        (fun x => M.mark (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) x)) (v, 1) (v, 2)).trans
        (isMixedStar_comp_swap M.mark (v, 0) (v, 1))) rfl rfl
    · intro M v i j _ hv
      have hn : ¬IsMixedStar M.mark := by
        rintro ⟨hV, -, ⟨p, hp⟩⟩
        obtain rfl : p.1 = v := Fintype.card_le_one_iff.mp hV.le _ _
        rw [hv p.2] at hp
        exact Option.some_ne_none _ hp.symm
      have h1 : ¬IsMixedStar (M.swapSlots v i j).mark :=
        mt (isMixedStar_comp_swap M.mark (v, i) (v, j)).mp hn
      rw [if_neg h1, if_neg hn, neg_zero]
    · intro M v w hD hvw _
      have h1 : ∀ (j : Fin 3) (hj : j ≠ 0), ¬IsMixedStar (M.ihxSwap v w j hD hj).mark :=
        fun j _ h => hvw (Fintype.card_le_one_iff.mp h.1.le v w)
      rw [if_neg (h1 1 (by decide)), if_neg (h1 2 (by decide)),
        if_neg fun h => hvw (Fintype.card_le_one_iff.mp h.1.le v w), add_zero]
    · intro M v i j _ hv
      have hn : ¬IsMixedStar M.mark := by
        rintro ⟨hV, ⟨p, hp⟩, -⟩
        obtain rfl : p.1 = v := Fintype.card_le_one_iff.mp hV.le _ _
        exact hv p.2 hp
      have h1 : ¬IsMixedStar ((M.swapSlots v i j).addCrosses v).mark :=
        not_isMixedStar_map M.mark v i j _ hv
      rw [if_neg h1, if_neg hn]
    · intro M v w hD hvw _ _
      have h1 : ¬IsMixedStar (M.turn v w hD).mark :=
        fun h => hvw (Fintype.card_le_one_iff.mp h.1.le v w)
      rw [if_neg h1, if_neg fun h => hvw (Fintype.card_le_one_iff.mp h.1.le v w)]
  obtain ⟨φ, hφ⟩ := key
  intro h
  have h1 := congrArg φ h
  rw [hφ, hφ, if_neg, if_pos] at h1
  · exact zero_ne_one h1
  · exact ⟨rfl, ⟨((), 0), rfl⟩, ⟨((), 2), rfl⟩⟩
  · rintro ⟨-, -, ⟨⟨⟩, i⟩, h2⟩
    fin_cases i <;> exact absurd h2 (by decide)

/-- At a vertex with a marked loop the marked AS is imposed: the third arc marked `=` and the
third arc marked `×` give the same element, and the loop, which receives two `×`, keeps its
mark `×`. -/
theorem of_lollipop_eq :
    PartiallyMarkedSpace.of ℤ ⟨lollipop (),
        Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some false else some true)
          (fun _ : Unit => some false), by decide⟩ =
      PartiallyMarkedSpace.of ℤ ⟨lollipop (),
        Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some true else some true)
          (fun _ : Unit => some true), by decide⟩ := by
  rw [← of_addCrosses_swapSlots ℤ ⟨lollipop (),
    Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some false else some true)
      (fun _ : Unit => some false), by decide⟩ () (i := 0) (j := 1) (by decide) (by decide)]
  have h : PartiallyMarkedDiagram.Iso
      (PartiallyMarkedDiagram.addCrosses (PartiallyMarkedDiagram.swapSlots ⟨lollipop (),
        Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some false else some true)
          (fun _ : Unit => some false), by decide⟩ () 0 1) ())
      ⟨lollipop (), Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some true else some true)
        (fun _ : Unit => some true), by decide⟩ := by
    refine ⟨Equiv.refl Unit, Equiv.refl Unit, ?_, ?_⟩
    · ext x
      rcases x with ⟨⟨⟩, i⟩ | ⟨⟨⟩⟩
      · fin_cases i <;> rfl
      · rfl
    · rintro (⟨⟨⟩, i⟩ | ⟨⟨⟩⟩)
      · fin_cases i <;> rfl
      · rfl
  exact (of_eq_of_iso ℤ h).symm

/-- At the vertex of the lollipop with an unmarked loop and the third arc marked `×`, where no AS
relation is imposed, the class still depends only on the cyclic order: the lollipop with its
slots turned, the loop at the slots `1` and `2`, is the same element. -/
theorem of_lollipop_turn :
    PartiallyMarkedSpace.of ℤ (PartiallyMarkedDiagram.swapSlots
        (PartiallyMarkedDiagram.swapSlots ⟨lollipop (),
          Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some true else none)
            (fun _ : Unit => some true), by decide⟩ () 0 1) () 1 2) =
      PartiallyMarkedSpace.of ℤ ⟨lollipop (),
        Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some true else none)
          (fun _ : Unit => some true), by decide⟩ :=
  of_swapSlots_swapSlots ℤ ⟨lollipop (),
    Sum.elim (fun p : Unit × Fin 3 => if p.2 = 2 then some true else none)
      (fun _ : Unit => some true), by decide⟩ ()

/-! ### The fully marked diagrams are the space `B^m` -/

/-- A partially marked diagram read as a marked diagram, an unmarked arc being read as `=`. -/
def toMarkedDiagram (M : PartiallyMarkedDiagram) : MarkedDiagram :=
  ⟨M.diagram, fun x => (M.mark x).getD false,
    fun x => congrArg (fun o => Option.getD o false) (M.mark_pair x)⟩

open Classical in
/-- The fully marked diagrams are told apart from the others and obey the relations of `B^m`
only: the linear map that sends a diagram all of whose arcs are marked to itself in the space
`B^m` of marked diagrams, and every diagram with an unmarked arc to zero, is defined on the space
of partially marked diagrams. -/
theorem exists_toMarked (k : Type*) [CommRing k] :
    ∃ ρ : PartiallyMarkedSpace k →ₗ[k] MarkedSpace k,
      (∀ M : MarkedDiagram, ρ (PartiallyMarkedSpace.of k
        ⟨M.diagram, fun x => some (M.cross x), fun x => congrArg some (M.cross_pair x)⟩) =
          MarkedSpace.of k M) ∧
      ∀ M : PartiallyMarkedDiagram, (∃ x, M.mark x = none) →
        ρ (PartiallyMarkedSpace.of k M) = 0 := by
  have hcomp : ∀ (M : PartiallyMarkedDiagram) (a b : HalfEdge M.diagram.V M.diagram.L),
      (∀ x, M.mark (Equiv.swap a b x) ≠ none) ↔ ∀ x, M.mark x ≠ none := fun M a b =>
    forall_mark_comp M.mark (Equiv.swap a b) (· ≠ none)
  have key : ∃ ρ : PartiallyMarkedSpace k →ₗ[k] MarkedSpace k, ∀ M : PartiallyMarkedDiagram,
      ρ (PartiallyMarkedSpace.of k M) =
        if ∀ x, M.mark x ≠ none then MarkedSpace.of k (toMarkedDiagram M) else 0 := by
    refine exists_lift k _ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro M N ⟨f, g, hg, hc⟩
      have hiff : (∀ x, N.mark x ≠ none) ↔ ∀ x, M.mark x ≠ none :=
        ⟨fun h x => by rw [← hc]; exact h _, fun h y => by
          have h1 := hc ((Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).symm y)
          rw [Equiv.apply_symm_apply] at h1
          rw [h1]; exact h _⟩
      by_cases hM : ∀ x, M.mark x ≠ none
      · rw [if_pos (hiff.mpr hM), if_pos hM]
        exact MarkedSpaceTest.of_eq_of_iso k (M := toMarkedDiagram M) (N := toMarkedDiagram N)
          ⟨f, g, hg, fun x => congrArg (fun o => Option.getD o false) (hc x)⟩
      · rw [if_neg (mt hiff.mp hM), if_neg hM]
    · intro M v
      have hiff : (∀ x, ((M.swapSlots v 0 1).swapSlots v 1 2).mark x ≠ none) ↔
          ∀ x, M.mark x ≠ none :=
        (forall_mark_comp (fun x => M.mark (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) x))
          (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) (· ≠ none)).trans (hcomp M _ _)
      by_cases hM : ∀ x, M.mark x ≠ none
      · rw [if_pos (hiff.mpr hM), if_pos hM]
        exact MarkedSpaceTest.of_swapSlots_swapSlots k (toMarkedDiagram M) v
      · rw [if_neg (mt hiff.mp hM), if_neg hM]
    · intro M v i j _ hv
      have hn : ¬∀ x, M.mark x ≠ none := fun h => h _ (hv 0)
      have h1 : ¬∀ x, (M.swapSlots v i j).mark x ≠ none := mt (hcomp M _ _).mp hn
      rw [if_neg h1, if_neg hn, neg_zero]
    · intro M v w hD _ hm
      have hn : ¬∀ x, M.mark x ≠ none := fun h => h _ (hm 0).1
      have h1 : ∀ (j : Fin 3) (hj : j ≠ 0), ¬∀ x, (M.ihxSwap v w j hD hj).mark x ≠ none :=
        fun j _ => mt (hcomp M _ _).mp hn
      rw [if_neg (h1 1 (by decide)), if_neg (h1 2 (by decide)), if_neg hn, add_zero]
    · intro M v i j hij _
      have hiff : (∀ x, ((M.swapSlots v i j).addCrosses v).mark x ≠ none) ↔
          ∀ x, M.mark x ≠ none := by
        refine Iff.trans (forall_congr' fun x => ?_) (hcomp M (Sum.inl (v, i)) (Sum.inl (v, j)))
        change (M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)).map _ ≠ none ↔ _
        rw [Ne, Option.map_eq_none_iff]
      by_cases hM : ∀ x, M.mark x ≠ none
      · rw [if_pos (hiff.mpr hM), if_pos hM]
        have e : toMarkedDiagram ((M.swapSlots v i j).addCrosses v) =
            ((toMarkedDiagram M).swapSlots v i j).addCrosses v := by
          refine MarkedSpaceTest.mk_congr (D := M.diagram.swapSlots v i j)
            fun (x : HalfEdge M.diagram.V M.diagram.L) => ?_
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp
            (hM (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x))
          change ((M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)).map _).getD false =
            xor ((M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)).getD false) _
          rw [hb]
          rfl
        rw [e]
        exact MarkedSpaceTest.of_addCrosses_swapSlots k (toMarkedDiagram M) v hij
      · rw [if_neg (mt hiff.mp hM), if_neg hM]
    · intro M v w hD hvw hc _
      have hiff : (∀ x, (M.turn v w hD).mark x ≠ none) ↔ ∀ x, M.mark x ≠ none :=
        ((forall_mark_comp
          (fun x => M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))
            (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) x)))
          (Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2))) (· ≠ none)).trans (forall_mark_comp
          (fun x => M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) x))
          (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) (· ≠ none))).trans (hcomp M _ _)
      by_cases hM : ∀ x, M.mark x ≠ none
      · rw [if_pos (hiff.mpr hM), if_pos hM]
        exact MarkedSpaceTest.of_turn k (toMarkedDiagram M) hD hvw (by
          change (M.mark (Sum.inl (v, 0))).getD false = false
          rw [hc]
          rfl)
      · rw [if_neg (mt hiff.mp hM), if_neg hM]
  obtain ⟨ρ, hρ⟩ := key
  refine ⟨ρ, fun M => ?_, fun M hM => ?_⟩
  · rw [hρ, if_pos fun _ => Option.some_ne_none _]
    rfl
  · rw [hρ, if_neg fun h => by obtain ⟨x, hx⟩ := hM; exact h x hx]

/-- The fully marked part of the space of partially marked diagrams is the space `B^m`: the
linear map from `B^m` that sends a marked diagram to itself is injective. So no relation between
fully marked diagrams is imposed beyond those of `B^m`. -/
theorem exists_ofMarked_injective (k : Type*) [CommRing k] :
    ∃ ψ : MarkedSpace k →ₗ[k] PartiallyMarkedSpace k, Function.Injective ψ ∧
      ∀ M : MarkedDiagram, ψ (MarkedSpace.of k M) = PartiallyMarkedSpace.of k
        ⟨M.diagram, fun x => some (M.cross x), fun x => congrArg some (M.cross_pair x)⟩ := by
  obtain ⟨ψ, hψ⟩ := exists_ofMarked k
  obtain ⟨ρ, hρ, -⟩ := exists_toMarked k
  refine ⟨ψ, ?_, hψ⟩
  let q : (MarkedDiagram →₀ k) →ₗ[k] MarkedSpace k :=
    Submodule.mkQ (Submodule.span k (MarkedSpace.relators k))
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have h2 : (ρ ∘ₗ ψ) ∘ₗ q = q := by
    apply Finsupp.lhom_ext
    intro M c
    have h1 : q (single M c) = c • MarkedSpace.of k M := by
      rw [← Finsupp.smul_single_one M c, map_smul]
      rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, map_smul, map_smul, hψ, hρ]
  have hl : Function.LeftInverse ρ ψ := by
    intro x
    obtain ⟨y, rfl⟩ := hq x
    exact LinearMap.congr_fun h2 y
  exact hl.injective

/-! ### Where marked and unmarked arcs meet no IH is imposed -/

/-- The marks of a graph at each of whose trivalent vertices a marked and an unmarked half-edge
meet, one of whose arcs is a loop at a trivalent vertex. -/
def IsMixedWithLoop {V L : Type} (G : Diagram V L) (m : HalfEdge V L → Option Bool) : Prop :=
  (∀ v : V, (∃ a, m (Sum.inl (v, a)) = none) ∧ ∃ a, m (Sum.inl (v, a)) ≠ none) ∧
    ∃ (v : V) (a b : Fin 3), G.pair (Sum.inl (v, a)) = Sum.inl (v, b)

/-- An exchange of two half-edges of a trivalent vertex keeps every half-edge at its vertex. -/
theorem swap_inl_slot {V L : Type} [DecidableEq V] [DecidableEq L] (v : V) (i j : Fin 3) (u : V)
    (a : Fin 3) : ∃ b, Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j))
      (Sum.inl (u, a)) = Sum.inl (u, b) := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · obtain rfl : u = v := congrArg Prod.fst (Sum.inl_injective h1)
    exact ⟨j, rfl⟩
  · obtain rfl : u = v := congrArg Prod.fst (Sum.inl_injective h2)
    exact ⟨i, rfl⟩
  · exact ⟨a, rfl⟩

/-- An exchange of two half-edges of a trivalent vertex permutes the marks read at each
vertex. -/
theorem exists_slot_comp_swap {V L : Type} [DecidableEq V] [DecidableEq L]
    (m : HalfEdge V L → Option Bool) (v : V) (i j : Fin 3) (u : V) (p : Option Bool → Prop) :
    (∃ a, p (m (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (u, a))))) ↔
      ∃ a, p (m (Sum.inl (u, a))) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := swap_inl_slot (L := L) v i j u a
    exact ⟨b, hb ▸ ha⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := swap_inl_slot (L := L) v i j u b
    refine ⟨a, ?_⟩
    rw [← ha, Equiv.swap_apply_self]
    exact hb

/-- An exchange of two half-edges of a trivalent vertex keeps the kind. -/
theorem isMixedWithLoop_conj_swap {V L : Type} [DecidableEq V] [DecidableEq L] (G : Diagram V L)
    (m : HalfEdge V L → Option Bool) (v : V) (i j : Fin 3) :
    IsMixedWithLoop (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))
        (fun x => m (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)) ↔
      IsMixedWithLoop G m := by
  refine and_congr (forall_congr' fun u => and_congr
    (exists_slot_comp_swap m v i j u (· = none)) (exists_slot_comp_swap m v i j u (· ≠ none))) ?_
  constructor
  · rintro ⟨u, a, b, h⟩
    obtain ⟨a', ha'⟩ := swap_inl_slot (L := L) v i j u a
    obtain ⟨b', hb'⟩ := swap_inl_slot (L := L) v i j u b
    refine ⟨u, a', b', ?_⟩
    rw [Diagram.conj, Diagram.map_pair, Equiv.symm_swap, ha'] at h
    rw [← hb', ← h, Equiv.swap_apply_self]
  · rintro ⟨u, a, b, h⟩
    obtain ⟨a', ha'⟩ := swap_inl_slot (L := L) v i j u a
    obtain ⟨b', hb'⟩ := swap_inl_slot (L := L) v i j u b
    refine ⟨u, a', b', ?_⟩
    rw [Diagram.conj, Diagram.map_pair, Equiv.symm_swap, ← ha', Equiv.swap_apply_self, h, hb']

/-- Identified diagrams are of this kind together. -/
theorem isMixedWithLoop_of_iso {M N : PartiallyMarkedDiagram} (h : M.Iso N)
    (hM : IsMixedWithLoop M.diagram.graph M.mark) :
    IsMixedWithLoop N.diagram.graph N.mark := by
  obtain ⟨f, g, hg, hc⟩ := h
  obtain ⟨hm, u, a, b, hl⟩ := hM
  refine ⟨fun v' => ?_, f u, a, b, ?_⟩
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := hm (f.symm v')
    have e : ∀ c : Fin 3, N.mark (Sum.inl (v', c)) = M.mark (Sum.inl (f.symm v', c)) :=
      fun c => by
        rw [← hc]
        simp
    exact ⟨⟨a, by rw [e]; exact ha⟩, b, by rw [e]; exact hb⟩
  · have h1 := Diagram.map_pair_apply
      (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) M.diagram.graph
      (Sum.inl (u, a))
    rw [hl, ← hg] at h1
    simpa using h1

open Classical in
/-- The relations keep the diagrams with a marked and an unmarked half-edge at every trivalent
vertex among themselves: the unmarked and the marked relations are imposed only at vertices all
of whose half-edges are unmarked, respectively marked. The linear functional with value `1` on
such diagrams with a loop at a trivalent vertex, and `0` on every other diagram, is defined on
the space of partially marked diagrams. -/
theorem exists_mixedWithLoop (k : Type*) [CommRing k] :
    ∃ φ : PartiallyMarkedSpace k →ₗ[k] k, ∀ M : PartiallyMarkedDiagram,
      φ (PartiallyMarkedSpace.of k M) =
        if IsMixedWithLoop M.diagram.graph M.mark then 1 else 0 := by
  have hno : ∀ {V L : Type} (G : Diagram V L) (m : HalfEdge V L → Option Bool) (v : V),
      ((∀ a, m (Sum.inl (v, a)) = none) ∨ ∀ a, m (Sum.inl (v, a)) ≠ none) →
        ¬IsMixedWithLoop G m := by
    rintro V L G m v (h | h) ⟨hm, -⟩
    · obtain ⟨-, a, ha⟩ := hm v
      exact ha (h a)
    · obtain ⟨⟨a, ha⟩, -⟩ := hm v
      exact h a ha
  refine exists_lift k _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun M N h =>
      if_congr ⟨isMixedWithLoop_of_iso (iso_symm h), isMixedWithLoop_of_iso h⟩ rfl rfl
  · intro M v
    exact if_congr ((isMixedWithLoop_conj_swap
      (M.diagram.graph.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1))))
      (fun x => M.mark (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) x)) v 1 2).trans
      (isMixedWithLoop_conj_swap M.diagram.graph M.mark v 0 1)) rfl rfl
  · intro M v i j _ hv
    rw [if_neg, if_neg (hno _ _ v (Or.inl hv)), neg_zero]
    refine hno _ _ v (Or.inl fun a => ?_)
    change M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, a))) = none
    rw [Equiv.swap_apply_def]
    split_ifs <;> exact hv _
  · intro M v w hD hvw hm
    have h1 : ∀ (j : Fin 3) (hj : j ≠ 0), ¬IsMixedWithLoop
        (M.ihxSwap v w j hD hj).diagram.graph (M.ihxSwap v w j hD hj).mark := by
      intro j hj
      refine hno _ _ v (Or.inl fun a => ?_)
      change M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (Sum.inl (v, a))) = none
      rw [Equiv.swap_apply_def]
      split_ifs
      · exact (hm _).2
      · exact (hm _).1
      · exact (hm _).1
    rw [if_neg (h1 1 (by decide)), if_neg (h1 2 (by decide)),
      if_neg (hno _ _ v (Or.inl fun a => (hm a).1)), add_zero]
  · intro M v i j _ hv
    rw [if_neg, if_neg (hno _ _ v (Or.inr hv))]
    refine hno _ _ v (Or.inr fun a => ?_)
    change (M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, a)))).map _
      ≠ none
    rw [Ne, Option.map_eq_none_iff, Equiv.swap_apply_def]
    split_ifs <;> exact hv _
  · intro M v w hD hvw _ hm
    rw [if_neg, if_neg (hno _ _ v (Or.inr fun a => (hm a).1))]
    refine hno _ _ v (Or.inr fun a => ?_)
    change M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))
      (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))
        (Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2)) (Sum.inl (v, a))))) ≠ none
    simp only [Equiv.swap_apply_def]
    split_ifs <;> first | exact (hm _).1 | exact (hm _).2

/-- IH is imposed only on an `I` all of whose arcs are marked. Two trivalent vertices are joined
by an arc marked `=` and by an unmarked arc, and each carries an unmarked leg: this `I`, whose
outer arcs are unmarked, and the `H` on the same outer arcs, in which the unmarked arc has become
a loop, are different elements, over every non-trivial ring. -/
theorem of_turn_mixed_ne (k : Type*) [CommRing k] [Nontrivial k] :
    PartiallyMarkedSpace.of k (PartiallyMarkedDiagram.turn
        (PartiallyMarkedDiagram.swapSlots ⟨doubleEdge () (),
          Sum.elim (fun p : Fin 2 × Fin 3 => if p.2 = 0 then some false else none)
            (fun _ : Fin 2 => none), by decide⟩ (0 : Fin 2) 1 2) (0 : Fin 2) (1 : Fin 2)
          (by decide)) ≠
      PartiallyMarkedSpace.of k (PartiallyMarkedDiagram.swapSlots ⟨doubleEdge () (),
        Sum.elim (fun p : Fin 2 × Fin 3 => if p.2 = 0 then some false else none)
          (fun _ : Fin 2 => none), by decide⟩ (0 : Fin 2) 1 2) := by
  obtain ⟨φ, hφ⟩ := exists_mixedWithLoop k
  intro h
  have h1 := congrArg φ h
  rw [hφ, hφ, if_pos, if_neg] at h1
  · exact one_ne_zero h1
  · rintro ⟨-, u, a, b, hl⟩
    revert u a b
    decide
  · exact ⟨by decide, (1 : Fin 2), 1, 2, by decide⟩

/-- The same over the integers. -/
theorem of_turn_mixed_ne_int :
    PartiallyMarkedSpace.of ℤ (PartiallyMarkedDiagram.turn
        (PartiallyMarkedDiagram.swapSlots ⟨doubleEdge () (),
          Sum.elim (fun p : Fin 2 × Fin 3 => if p.2 = 0 then some false else none)
            (fun _ : Fin 2 => none), by decide⟩ (0 : Fin 2) 1 2) (0 : Fin 2) (1 : Fin 2)
          (by decide)) ≠
      PartiallyMarkedSpace.of ℤ (PartiallyMarkedDiagram.swapSlots ⟨doubleEdge () (),
        Sum.elim (fun p : Fin 2 × Fin 3 => if p.2 = 0 then some false else none)
          (fun _ : Fin 2 => none), by decide⟩ (0 : Fin 2) 1 2) :=
  of_turn_mixed_ne ℤ

/-- IH is not imposed for a middle arc marked `×`, even when every arc is marked. Two trivalent
vertices are joined by two arcs and each carries a leg, all arcs being marked: the first joining
arc `×`, the others `=`. The map to the space `B^m` of marked diagrams sends this `I` and its
`H` to the two marked diagrams of `MarkedSpaceTest.of_turn_cross_ne`, which orientability tells
apart; so they are different elements, over every non-trivial ring. -/
theorem of_turn_cross_ne (k : Type*) [CommRing k] [Nontrivial k] :
    PartiallyMarkedSpace.of k (PartiallyMarkedDiagram.turn
        ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
          fun x : HalfEdge (Fin 2) (Fin 2) =>
            some (decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0))),
          by decide⟩ (0 : Fin 2) (1 : Fin 2) (by decide)) ≠
      PartiallyMarkedSpace.of k ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
        fun x : HalfEdge (Fin 2) (Fin 2) =>
          some (decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0))),
        by decide⟩ := by
  obtain ⟨ρ, hρ, -⟩ := exists_toMarked k
  intro h
  have h1 := hρ ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
    fun x : HalfEdge (Fin 2) (Fin 2) => decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0)),
    by decide⟩
  have h2 := hρ (MarkedDiagram.turn ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
    fun x : HalfEdge (Fin 2) (Fin 2) => decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0)),
    by decide⟩ (0 : Fin 2) (1 : Fin 2) (by decide))
  exact MarkedSpaceTest.of_turn_cross_ne k (h2.symm.trans ((congrArg ρ h).trans h1))

/-- The same over the integers. -/
theorem of_turn_cross_ne_int :
    PartiallyMarkedSpace.of ℤ (PartiallyMarkedDiagram.turn
        ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
          fun x : HalfEdge (Fin 2) (Fin 2) =>
            some (decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0))),
          by decide⟩ (0 : Fin 2) (1 : Fin 2) (by decide)) ≠
      PartiallyMarkedSpace.of ℤ ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
        fun x : HalfEdge (Fin 2) (Fin 2) =>
          some (decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0))),
        by decide⟩ :=
  of_turn_cross_ne ℤ

end PartiallyMarkedSpaceTest

end Jacobi

end
