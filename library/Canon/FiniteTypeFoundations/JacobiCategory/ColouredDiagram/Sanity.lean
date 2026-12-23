import Canon.FiniteTypeFoundations.JacobiCategory.ColouredDiagram
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree
import Canon.Lemmas.Jacobi.BasedTripod

/-!
# Tests for the spaces of coloured diagrams

The space is the library's space of based diagrams with no skeleton, the relations hold in it, and
linear forms show that small diagrams do not vanish.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategoryColouredDiagramSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

/-- The vectors `e₀`, `e₁`, `e₂`. -/
def unit (i a : Fin 3) : k := if i = a then 1 else 0

/-- The space is the library's space of diagrams based on no skeleton and the labels `C`, a graph
with coloured legs going to the diagram that lists the legs of each colour. -/
theorem exists_linearEquiv_basedSpace :
    ∃ e : DiagramSpace k C ≃ₗ[k] BasedSpace k (Empty.elim : Empty → Bool) C,
      ∀ D : ListedDiagram (Empty ⊕ C), ∀ col : D.L → C,
        (∀ l, l ∈ D.legs (Sum.inr (col l))) →
          e (of k D.graph col) = BasedSpace.of k _ C D := by
  refine ⟨LinearEquiv.refl k _, fun D col hcol => ?_⟩
  have h : colour D = col := funext fun l => colour_eq_of_mem (hcol l)
  subst h
  exact (basedOf_eq (k := k) D).symm

/-- Renaming vertices and legs does not change a class. -/
theorem of_renamed {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (G : Diagram V L) (f : V ≃ W) (g : L ≃ M) (col : M → C) :
    of k (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) col =
      of k G (col ∘ g) :=
  of_map G f g (col ∘ g) col fun _ => rfl

/-- The mirror image of the tripod is its negative. -/
theorem tripod_mirror (col : Fin 3 → C) :
    of k (Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2)))) col =
      - of k Diagram.tripod col :=
  of_swap_slots Diagram.tripod col 0 (by decide)

/-- A tripod with three different colours is not zero. -/
theorem tripod_ne_zero [Nontrivial k] : of k Diagram.tripod (id : Fin 3 → Fin 3) ≠ 0 := by
  intro h
  have h' := congrArg (crossEval k unit) h
  rw [map_zero, crossEval_tripod, Finset.sum_eq_single id] at h'
  · simp [unit, epsilon, epsilonInt_zero_one_two] at h'
  · intro c _ hc
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun e => hl e.symm), zero_mul]
  · exact fun hm => absurd (Finset.mem_univ _) hm

/-- IHX: a graph with an edge between two vertices is the sum of the two graphs in which the four
outer half-edges are regrouped. -/
theorem ihx_relation {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (G : Diagram V L) (col : L → C) {v w : V} (hvw : v ≠ w)
    (h : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k G col = of k (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col
      + of k (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col :=
  of_ihx G col hvw h

/-- Legs of one colour are unordered, so a tripod with two legs of one colour is its own mirror
image and vanishes. -/
theorem tripod_two_equal_colours (a b : C) : of ℚ Diagram.tripod ![a, a, b] = 0 := by
  classical
  have h := of_swap_slots (k := ℚ) Diagram.tripod ![a, a, b] 0 (show (0 : Fin 3) ≠ 1 by decide)
  have h' := of_map (k := ℚ) Diagram.tripod (Equiv.refl (Fin 1)) (Equiv.swap (0 : Fin 3) 1)
    ![a, a, b] ![a, a, b] (fun l => by fin_cases l <;> rfl)
  have hg : Diagram.tripod.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 1))
      (Equiv.refl (Fin 3))) (Equiv.swap (0 : Fin 3) 1)) =
      Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1))) :=
    Diagram.ext fun x => by revert x; decide
  rw [hg] at h'
  rw [h'] at h
  have h2 : (2 : ℚ) • of ℚ Diagram.tripod ![a, a, b] = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  simpa [smul_smul] using congrArg ((2⁻¹ : ℚ) • ·) h2

/-- The theta graph, a component without legs, is kept and is not zero. -/
theorem theta_ne_zero [CharZero k] : of k Diagram.theta (Empty.elim : Empty → C) ≠ 0 := by
  intro h
  have h' := congrArg (crossEval k fun _ _ => 0) h
  rw [map_zero, crossEval_theta] at h'
  norm_num at h'

/-- Reversing the vertex of the tripod with three colours negates its class. -/
theorem swapped_tripod :
    of ℚ (Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))))
        (id : Fin 3 → Fin 3) = - of ℚ Diagram.tripod (id : Fin 3 → Fin 3) :=
  of_swap_slots Diagram.tripod id 0 (by decide)

/-- In the library's count of the diagrams with one leg of colour `0` and no vertex, the strut
between the colours `0` and `1` counts once. -/
theorem lengthIndicator_strut :
    BasedSpace.lengthIndicator ℚ (Empty.elim : Empty → Bool) (Fin 2) (Sum.inr 0) 1
      (of ℚ (V := Empty) (L := Fin 2) SmallDiagram.strut.graph ![0, 1]) = 1 := by
  classical
  rw [DiagramSpace.of_eq (V := Empty) (L := Fin 2) SmallDiagram.strut.graph]
  refine (BasedSpace.lengthIndicator_of _ _ _).trans (if_pos ⟨⟨fun e : Empty => e.elim⟩, ?_⟩)
  refine (List.toFinset_card_of_nodup ((ofColoured _ _).legs_nodup _)).symm.trans
    ((congrArg Finset.card (?_ : _ = ({0} : Finset (Fin 2)))).trans rfl)
  ext (l : Fin 2)
  refine List.mem_toFinset.trans ((mem_ofColoured_legs _ _ l 0).trans ?_)
  fin_cases l
  · exact iff_of_true rfl (Finset.mem_singleton.mpr rfl)
  · exact iff_of_false (fun h => Fin.zero_ne_one (Eq.symm h))
      fun h => Fin.zero_ne_one (Finset.mem_singleton.mp h).symm

/-- The slots are read in the cyclic order `0, 1, 2`: the tripod whose legs, met in that order,
carry the colours `0, 1, 2` has the tripod form `1`, and not the `-1` of its mirror image. -/
theorem tripodForm_tripod :
    BasedSpace.tripodForm ℚ (Empty.elim : Empty → Bool) (of ℚ Diagram.tripod (id : Fin 3 → Fin 3))
      = 1 := by
  classical
  rw [DiagramSpace.of_eq Diagram.tripod]
  refine (BasedSpace.tripodForm_of _ _ _).trans ?_
  rw [ListedDiagram.tripodSign_of_pair (ofColoured Diagram.tripod (id : Fin 3 → Fin 3))
    (0 : Fin 1) (id : Fin 3 → Fin 3) id
    (fun u : Fin 1 => Subsingleton.elim u 0) (fun i : Fin 3 => ?_)
    (fun i => (mem_ofColoured_legs _ _ _ _).2 rfl)]
  · simp [cyclicSign]
  · show Diagram.tripod.pair (Sum.inl (0, i)) = Sum.inr i
    revert i
    decide

/-- Exchanging two colours of the tripod changes the sign of its tripod form: the colours are
read at the legs that carry them. -/
theorem tripodForm_tripod_swap :
    BasedSpace.tripodForm ℚ (Empty.elim : Empty → Bool)
      (of ℚ Diagram.tripod (⇑(Equiv.swap 1 2) : Fin 3 → Fin 3)) = -1 := by
  classical
  rw [DiagramSpace.of_eq Diagram.tripod]
  refine (BasedSpace.tripodForm_of _ _ _).trans ?_
  rw [ListedDiagram.tripodSign_of_pair
    (ofColoured Diagram.tripod (⇑(Equiv.swap 1 2) : Fin 3 → Fin 3))
    (0 : Fin 1) (id : Fin 3 → Fin 3) ⇑(Equiv.swap 1 2)
    (fun u : Fin 1 => Subsingleton.elim u 0) (fun i : Fin 3 => ?_)
    (fun i => (mem_ofColoured_legs _ _ _ _).2 rfl)]
  · simp [cyclicSign, Equiv.swap_apply_def]
  · show Diagram.tripod.pair (Sum.inl (0, i)) = Sum.inr i
    revert i
    decide

/-- The class has the degree of the graph, half the number of all its vertices. -/
theorem of_mem_degreePart_based {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) {d : ℕ} (hd : Fintype.card V + Fintype.card L = 2 * d) :
    of k G col ∈ degreePart k C d :=
  DiagramSpace.of_mem_degreePart G col hd

/-- The theta graph has the value `-6` of the cross product, as a graph with two vertices of the
one orientation. -/
theorem crossEval_theta_value (v : C → Fin 3 → ℚ) :
    crossEval ℚ v (of ℚ Diagram.theta (Empty.elim : Empty → C)) = -6 :=
  crossEval_theta v _

/-- **The relations hold inside a disconnected diagram:** mirroring a vertex of one component
negates the disjoint union, and a tripod with two equal colours kills whatever stands beside it. -/
theorem relations_in_disjoint_union {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (H : Diagram V L) (col : Fin 3 → C) (col' : L → C) (a b : C) :
    of k ((Diagram.tripod.sum H).conj
        (Equiv.swap (Sum.inl (Sum.inl 0, 1)) (Sum.inl (Sum.inl 0, 2)))) (Sum.elim col col') =
        - of k (Diagram.tripod.sum H) (Sum.elim col col') ∧
      of ℚ (Diagram.tripod.sum H) (Sum.elim ![a, a, b] col') = 0 :=
  ⟨of_swap_slots _ _ _ (by decide),
    by rw [← of_mul_of, tripod_two_equal_colours, zero_mul]⟩

/-- **The spaces form a commutative algebra under disjoint union:** the product of two classes is
the class of the union, and the empty diagram is the unit. -/
theorem commutative_algebra {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (G : Diagram V L) (col : L → C) (H : Diagram W M) (col' : M → C) (x y z : DiagramSpace k C) :
    of k G col * of k H col' = of k (G.sum H) (Sum.elim col col') ∧ x * y = y * x ∧
      x * y * z = x * (y * z) ∧ of k (Diagram.nil (Fin 0) (Fin 0)) Fin.elim0 * x = x :=
  ⟨of_mul_of G col H col', mul_comm x y, mul_assoc x y z, by rw [← one_def, one_mul]⟩

/-- A tripod beside a theta graph is not zero. -/
theorem tripod_theta_ne_zero :
    of ℚ (Diagram.tripod.sum Diagram.theta) (Sum.elim (id : Fin 3 → Fin 3) Empty.elim) ≠ 0 := by
  intro h
  have h' := congrArg (crossEval ℚ unit) h
  rw [← of_mul_of, map_zero, crossEval_mul, crossEval_theta, crossEval_tripod,
    Finset.sum_eq_single id] at h'
  · simp [unit, epsilon, epsilonInt_zero_one_two] at h'
  · intro c _ hc
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun e => hl e.symm), zero_mul]
  · exact fun hm => absurd (Finset.mem_univ _) hm

end JacobiCategoryColouredDiagramSanity

end FiniteTypeFoundations

end
