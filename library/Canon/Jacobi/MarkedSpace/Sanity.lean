import Canon.Jacobi.MarkedSpace
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.CycleDiagrams
import Canon.Lemmas.Jacobi.TreeValues
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tests of the space of marked diagrams

The relations hold between the classes of marked diagrams, and a function on marked diagrams
that respects them gives a linear map on the space. The class of a diagram depends only on the
cyclic orders at its vertices: AS applied twice turns the slots of a vertex and changes no mark.
Every marked diagram has a non-zero class, since both relations have coefficient `+1`. The strut
marked `=` and the strut marked `×` differ. The tripod with three marks `=` equals the tripod
with three marks `×`, and differs from the tripod with one mark `×`.

The relations keep the orientability of a marked diagram: whether its vertices can be coloured
with two colours so that the arcs marked `×` are those that join two colours. An `I` whose middle
arc is marked `×` can therefore differ from the `H` on the same outer arcs: IH holds only for a
middle arc marked `=`. On the tree with four univalent vertices the `H` of the `I` is the planar
one (`of_turn_hTree`).
-/

noncomputable section

namespace Jacobi

namespace MarkedSpaceTest

open Finsupp MarkedDiagram MarkedSpace SmallDiagram

/-! ### The relations -/

section Relations

variable (k : Type*) [CommRing k]

/-- The two sides of a relation have the same class. -/
theorem of_eq_of_mem_relators {M N : MarkedDiagram}
    (h : single N (1 : k) - single M 1 ∈ MarkedSpace.relators k) : of k N = of k M :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span h)

/-- Identified marked diagrams have the same class. -/
theorem of_eq_of_iso {M N : MarkedDiagram} (h : M.Iso N) : of k N = of k M :=
  of_eq_of_mem_relators k (Or.inl (Or.inl ⟨M, N, h, rfl⟩))

/-- AS: reversing the cyclic order at a trivalent vertex and adding a `×` on each of its three
half-edges does not change the class. -/
theorem of_addCrosses_swapSlots (M : MarkedDiagram) (v : M.diagram.V) {i j : Fin 3}
    (hij : i ≠ j) : of k ((M.swapSlots v i j).addCrosses v) = of k M :=
  of_eq_of_mem_relators k (Or.inl (Or.inr ⟨M, v, i, j, hij, rfl⟩))

/-- IH: for an arc marked `=` between slots `0` of two different vertices, the `I` and the `H`
have the same class. -/
theorem of_turn (M : MarkedDiagram) {v w : M.diagram.V}
    (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w)
    (hc : M.cross (Sum.inl (v, 0)) = false) : of k (M.turn v w hD) = of k M :=
  of_eq_of_mem_relators k (Or.inr ⟨M, v, w, hD, hvw, hc, rfl⟩)

/-- A function on marked diagrams with values in a module that takes the same value on the two
sides of every relation gives a linear map on the space of marked diagrams. -/
theorem exists_lift {A : Type*} [AddCommGroup A] [Module k A] (F : MarkedDiagram → A)
    (hiso : ∀ M N : MarkedDiagram, M.Iso N → F N = F M)
    (has : ∀ (M : MarkedDiagram) (v : M.diagram.V) (i j : Fin 3), i ≠ j →
      F ((M.swapSlots v i j).addCrosses v) = F M)
    (hih : ∀ (M : MarkedDiagram) (v w : M.diagram.V)
      (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      M.cross (Sum.inl (v, 0)) = false → F (M.turn v w hD) = F M) :
    ∃ φ : MarkedSpace k →ₗ[k] A, ∀ M, φ (of k M) = F M := by
  have hker : Submodule.span k (MarkedSpace.relators k) ≤ LinearMap.ker (Finsupp.linearCombination k F) := by
    rw [Submodule.span_le]
    rintro x ((⟨M, N, h, rfl⟩ | ⟨M, v, i, j, hij, rfl⟩) | ⟨M, v, w, hD, hvw, hc, rfl⟩)
    · simp [hiso M N h]
    · simp [has M v i j hij]
    · simp [hih M v w hD hvw hc]
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination k F) hker, fun M => ?_⟩
  change Submodule.liftQ _ (Finsupp.linearCombination k F) hker
    (Submodule.Quotient.mk (single M 1)) = F M
  simp

end Relations

/-! ### The cyclic order -/

/-- Exchanging two half-edges of a vertex keeps every half-edge at its vertex. -/
theorem vertexOf_swap {V L : Type*} [DecidableEq V] [DecidableEq L] (v : V) (i j : Fin 3)
    (x : HalfEdge V L) :
    Diagram.vertexOf (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x) = Diagram.vertexOf x := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rfl

/-- Two marked diagrams on the same Chinese character with the same marks are equal. -/
theorem mk_congr {D : TangleDiagram Unit} {c c' : HalfEdge D.V D.L → Bool}
    {hc : ∀ x, c (D.graph.pair x) = c x} {hc' : ∀ x, c' (D.graph.pair x) = c' x}
    (h : ∀ x, c x = c' x) : (⟨D, c, hc⟩ : MarkedDiagram) = ⟨D, c', hc'⟩ := by
  obtain rfl : c = c' := funext h
  rfl

/-- Adding a `×` on each half-edge of a vertex before and after an exchange of two of its slots
changes no mark: two `×` on an arc cancel. -/
theorem addCrosses_swapSlots_addCrosses (M : MarkedDiagram) (v : M.diagram.V) (i j : Fin 3) :
    ((M.addCrosses v).swapSlots v i j).addCrosses v = M.swapSlots v i j := by
  refine mk_congr (D := M.diagram.swapSlots v i j)
    fun (x : HalfEdge M.diagram.V M.diagram.L) => ?_
  change xor (xor (M.cross (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x))
      (xor (decide (Diagram.vertexOf (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)
          = Sum.inl v))
        (decide (Diagram.vertexOf (M.diagram.graph.pair
          (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)) = Sum.inl v))))
    (xor (decide (Diagram.vertexOf x = Sum.inl v))
      (decide (Diagram.vertexOf (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
        (M.diagram.graph.pair ((Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))).symm x)))
          = Sum.inl v))) = M.cross (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)
  rw [vertexOf_swap, vertexOf_swap, Equiv.symm_swap]
  generalize M.cross (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x) = a
  generalize decide (Diagram.vertexOf x = Sum.inl v) = b
  generalize decide (Diagram.vertexOf (M.diagram.graph.pair
    (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)) = Sum.inl v) = c
  cases a <;> cases b <;> cases c <;> rfl

/-- The class of a marked diagram depends only on the cyclic order of the half-edges at a
trivalent vertex: turning the three slots, every arc keeping its mark, is AS applied twice, and
the further `×` cancel in pairs. So a relation stated at the slots `0` holds at all slots. -/
theorem of_swapSlots_swapSlots (k : Type*) [CommRing k] (M : MarkedDiagram)
    (v : M.diagram.V) : MarkedSpace.of k ((M.swapSlots v 0 1).swapSlots v 1 2) =
      MarkedSpace.of k M := by
  rw [← addCrosses_swapSlots_addCrosses (M.swapSlots v 0 1) v 1 2,
    of_addCrosses_swapSlots k ((M.swapSlots v 0 1).addCrosses v) v (by decide),
    of_addCrosses_swapSlots k M v (by decide)]

/-! ### Identified diagrams -/

/-- A marked diagram is identified with itself. -/
theorem iso_refl (M : MarkedDiagram) : M.Iso M := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, ?_⟩
  · ext x
    rcases x with ⟨v, i⟩ | l <;> simp
  · rintro (⟨v, i⟩ | l) <;> rfl

/-- Identification is symmetric. -/
theorem iso_symm {M N : MarkedDiagram} (h : M.Iso N) : N.Iso M := by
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

/-! ### Coefficient `+1` -/

/-- Both relations have coefficient `+1`: the linear functional with value `1` on every marked
diagram is defined on the space. -/
theorem exists_augmentation :
    ∃ ε : MarkedSpace ℤ →ₗ[ℤ] ℤ, ∀ M : MarkedDiagram, ε (MarkedSpace.of ℤ M) = 1 :=
  exists_lift ℤ (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl)

/-- No marked diagram vanishes in the space of marked diagrams over a non-trivial ring, unlike
in the space of open diagrams, where a diagram with a loop at a trivalent vertex is zero. -/
theorem of_ne_zero (k : Type*) [CommRing k] [Nontrivial k] (M : MarkedDiagram) :
    MarkedSpace.of k M ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_lift k (fun _ => (1 : k)) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  intro h
  have h1 := hε M
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-! ### The strut -/

open Classical in
/-- The strut marked `=` and the strut marked `×` are different elements: the marks are part of
the diagram. The functional that tells them apart takes the value `1` on the diagrams without
trivalent vertices all of whose arcs are marked `×`. -/
theorem of_strut_ne (k : Type*) [CommRing k] [Nontrivial k] :
    MarkedSpace.of k ⟨strut, fun _ => false, fun _ => rfl⟩ ≠
      MarkedSpace.of k ⟨strut, fun _ => true, fun _ => rfl⟩ := by
  have key : ∀ M N : MarkedDiagram, M.Iso N →
      (IsEmpty M.diagram.V ∧ ∀ l, M.cross (Sum.inr l) = true) →
      (IsEmpty N.diagram.V ∧ ∀ l, N.cross (Sum.inr l) = true) := by
    rintro M N ⟨f, g, -, hc⟩ ⟨hV, hl⟩
    refine ⟨f.symm.isEmpty, fun l => ?_⟩
    have h := hc (Sum.inr (g.symm l))
    rw [hl] at h
    simpa using h
  obtain ⟨φ, hφ⟩ := exists_lift k
    (fun M : MarkedDiagram =>
      if IsEmpty M.diagram.V ∧ ∀ l, M.cross (Sum.inr l) = true then (1 : k) else 0)
    (fun M N h => if_congr ⟨key N M (iso_symm h), key M N h⟩ rfl rfl)
    (fun M v i j _ => by
      rw [if_neg fun h => h.1.elim v, if_neg fun h => h.1.elim v])
    (fun M v w hD _ _ => by
      rw [if_neg fun h => h.1.elim v, if_neg fun h => h.1.elim v])
  intro h
  have h1 := congrArg φ h
  rw [hφ, hφ, if_neg, if_pos] at h1
  · exact zero_ne_one h1
  · exact ⟨inferInstanceAs (IsEmpty Empty), fun _ => rfl⟩
  · rintro ⟨-, h2⟩
    exact Bool.false_ne_true (h2 (0 : Fin 2))

/-- The strut marked `=` and the strut marked `×` are different elements over the integers. -/
theorem of_strut_ne_int :
    MarkedSpace.of ℤ ⟨strut, fun _ => false, fun _ => rfl⟩ ≠
      MarkedSpace.of ℤ ⟨strut, fun _ => true, fun _ => rfl⟩ :=
  of_strut_ne ℤ

/-! ### The tripod -/

/-- The tripod with its three arcs marked `=` equals the tripod with its three arcs marked `×`:
reversing the cyclic order at the vertex gives the same diagram, and puts a `×` on each arc. -/
theorem of_tripod_eq (k : Type*) [CommRing k] :
    MarkedSpace.of k ⟨tripod, fun _ => false, fun _ => rfl⟩ =
      MarkedSpace.of k ⟨tripod, fun _ => true, fun _ => rfl⟩ := by
  rw [← of_addCrosses_swapSlots k ⟨tripod, fun _ => false, fun _ => rfl⟩ () (i := 1) (j := 2)
    (by decide)]
  have h : MarkedDiagram.Iso
      (MarkedDiagram.addCrosses
        (MarkedDiagram.swapSlots ⟨tripod, fun _ => false, fun _ => rfl⟩ () 1 2) ())
      ⟨tripod, fun _ => true, fun _ => rfl⟩ := by
    refine ⟨Equiv.refl Unit, (Equiv.swap 1 2 : Equiv.Perm (Fin 3)), ?_, ?_⟩
    · ext x
      rcases x with ⟨⟨⟩, i⟩ | l
      · fin_cases i <;> rfl
      · fin_cases l <;> rfl
    · rintro (⟨⟨⟩, i⟩ | l)
      · fin_cases i <;> rfl
      · fin_cases l <;> rfl
  exact (of_eq_of_iso k h).symm

/-- The tripod with three marks `=` equals the tripod with three marks `×` over the integers. -/
theorem of_tripod_eq_int :
    MarkedSpace.of ℤ ⟨tripod, fun _ => false, fun _ => rfl⟩ =
      MarkedSpace.of ℤ ⟨tripod, fun _ => true, fun _ => rfl⟩ :=
  of_tripod_eq ℤ

/-- The marked graphs with one trivalent vertex, to which every univalent vertex is joined, whose
arcs at the univalent vertices all carry the same mark: the tripods marked `=` three times or `×`
three times, and the diagrams made of a loop and one further arc. -/
def IsEvenStar {V L : Type} [Fintype V] (G : Diagram V L) (c : HalfEdge V L → Bool) : Prop :=
  Fintype.card V = 1 ∧ (∀ l, ∃ u, Diagram.vertexOf (G.pair (Sum.inr l)) = Sum.inl u) ∧
    ((∀ l, c (Sum.inr l) = false) ∨ ∀ l, c (Sum.inr l) = true)

/-- Identified marked diagrams are of this kind together. -/
theorem isEvenStar_of_iso {M N : MarkedDiagram} (h : M.Iso N)
    (hM : IsEvenStar M.diagram.graph M.cross) : IsEvenStar N.diagram.graph N.cross := by
  obtain ⟨f, g, hg, hc⟩ := h
  obtain ⟨hV, hl, hm⟩ := hM
  have hc' : ∀ l, N.cross (Sum.inr l) = M.cross (Sum.inr (g.symm l)) := fun l => by
    rw [← hc]; simp
  refine ⟨by rw [← Fintype.card_congr f]; exact hV, fun l => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hl (g.symm l)
    refine ⟨f u, ?_⟩
    rw [hg, Diagram.map_pair]
    generalize hy : M.diagram.graph.pair
      ((Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).symm (Sum.inr l)) = y
    have hy' : M.diagram.graph.pair (Sum.inr (g.symm l)) = y := by rw [← hy]; rfl
    rw [hy'] at hu
    rcases y with ⟨u', i⟩ | l'
    · obtain rfl : u' = u := Sum.inl_injective hu
      rfl
    · exact absurd hu (by simp [Diagram.vertexOf])
  · rcases hm with hm | hm
    · exact Or.inl fun l => by rw [hc', hm]
    · exact Or.inr fun l => by rw [hc', hm]

/-- AS keeps this kind: the arcs at the univalent vertices all change their marks. -/
theorem isEvenStar_conj {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : Diagram V L) (c : HalfEdge V L → Bool) (v : V) (i j : Fin 3) :
    IsEvenStar (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))
        (fun x => xor (c (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x))
          (xor (decide (Diagram.vertexOf x = Sum.inl v))
            (decide (Diagram.vertexOf
              ((G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair x) = Sum.inl v)))) ↔
      IsEvenStar G c := by
  have hp : ∀ l : L,
      Diagram.vertexOf ((G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair
        (Sum.inr l)) = Diagram.vertexOf (G.pair (Sum.inr l)) := fun l => by
    rw [Diagram.map_pair, vertexOf_swap, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
  have hx : ∀ l : L, Fintype.card V = 1 →
      (∃ u, Diagram.vertexOf (G.pair (Sum.inr l)) = Sum.inl u) →
      xor (c (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inr l)))
        (xor (decide (Diagram.vertexOf (Sum.inr l : HalfEdge V L) = Sum.inl v))
          (decide (Diagram.vertexOf
            ((G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair (Sum.inr l))
              = Sum.inl v))) = !c (Sum.inr l) := by
    rintro l hV ⟨u, hu⟩
    have huv : u = v := Fintype.card_le_one_iff.mp hV.le u v
    rw [hp, hu, huv, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    simp [Diagram.vertexOf]
  constructor
  · rintro ⟨hV, hl, hm⟩
    have hl' : ∀ l, ∃ u, Diagram.vertexOf (G.pair (Sum.inr l)) = Sum.inl u :=
      fun l => by rw [← hp]; exact hl l
    refine ⟨hV, hl', ?_⟩
    rcases hm with hm | hm
    · exact Or.inr fun l => by
        have h := hm l
        beta_reduce at h
        rw [hx l hV (hl' l)] at h
        simpa using h
    · exact Or.inl fun l => by
        have h := hm l
        beta_reduce at h
        rw [hx l hV (hl' l)] at h
        simpa using h
  · rintro ⟨hV, hl, hm⟩
    refine ⟨hV, fun l => by rw [hp]; exact hl l, ?_⟩
    rcases hm with hm | hm
    · exact Or.inr fun l => by beta_reduce; rw [hx l hV (hl l), hm]; rfl
    · exact Or.inl fun l => by beta_reduce; rw [hx l hV (hl l), hm]; rfl

open Classical in
/-- The tripod with its three arcs marked `=` differs from the tripod with exactly one arc marked
`×`, the arc at the univalent vertex `0`: AS changes the three marks of a tripod together. The
functional that tells them apart takes the value `1` on the diagrams with one trivalent vertex,
to which every univalent vertex is joined, whose arcs at the univalent vertices all carry the
same mark. -/
theorem of_tripod_ne (k : Type*) [CommRing k] [Nontrivial k] :
    MarkedSpace.of k ⟨tripod, fun _ => false, fun _ => rfl⟩ ≠
      MarkedSpace.of k ⟨tripod,
        Sum.elim (fun p : Unit × Fin 3 => decide (p.2 = 0)) (fun l : Fin 3 => decide (l = 0)),
        by decide⟩ := by
  obtain ⟨φ, hφ⟩ := exists_lift k
    (fun M : MarkedDiagram => if IsEvenStar M.diagram.graph M.cross then (1 : k) else 0)
    (fun M N h => if_congr ⟨isEvenStar_of_iso (iso_symm h), isEvenStar_of_iso h⟩ rfl rfl)
    (fun M v i j _ => if_congr (isEvenStar_conj M.diagram.graph M.cross v i j) rfl rfl)
    (fun M v w hD hvw _ => by
      rw [if_neg fun h => hvw (Fintype.card_le_one_iff.mp h.1.le v w),
        if_neg fun h => hvw (Fintype.card_le_one_iff.mp h.1.le v w)])
  intro h
  have h1 := congrArg φ h
  rw [hφ, hφ, if_pos, if_neg] at h1
  · exact one_ne_zero h1
  · rintro ⟨-, -, h2 | h2⟩
    · exact absurd (h2 (0 : Fin 3)) (by decide)
    · exact absurd (h2 (1 : Fin 3)) (by decide)
  · exact ⟨rfl, fun l => ⟨(), rfl⟩, Or.inl fun _ => rfl⟩

/-! ### Orientability and the relation IH -/

/-- A marking `c` of the arcs of a graph is orientable when the vertices can be coloured with two
colours so that the arcs marked `×` are those that join two vertices of different colours. Then
every cycle of the graph has an even number of arcs marked `×`: the surface got by thickening the
graph, with a half twist in each band marked `×`, is orientable. -/
def Orientable {V L : Type*} (G : Diagram V L) (c : HalfEdge V L → Bool) : Prop :=
  ∃ s : V ⊕ L → Bool, ∀ x, c x = xor (s (Diagram.vertexOf x)) (s (Diagram.vertexOf (G.pair x)))

/-- A colouring with the same colour at the vertices of two half-edges is suited to a marking
exactly when it is suited to the marking carried along when these two half-edges exchange their
partners. -/
theorem orients_conj_swap {V L : Type*} [DecidableEq V] [DecidableEq L] (G : Diagram V L)
    (c : HalfEdge V L → Bool) (a b : HalfEdge V L) (s : V ⊕ L → Bool)
    (hs : s (Diagram.vertexOf a) = s (Diagram.vertexOf b)) :
    (∀ x, c (Equiv.swap a b x) = xor (s (Diagram.vertexOf x))
        (s (Diagram.vertexOf ((G.conj (Equiv.swap a b)).pair x)))) ↔
      ∀ x, c x = xor (s (Diagram.vertexOf x)) (s (Diagram.vertexOf (G.pair x))) := by
  have hs' : ∀ x, s (Diagram.vertexOf (Equiv.swap a b x)) = s (Diagram.vertexOf x) := fun x => by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hs]
    · rw [h2, hs]
    · rfl
  constructor
  · intro h x
    have hx := h (Equiv.swap a b x)
    rw [Diagram.map_pair, Equiv.symm_swap, Equiv.swap_apply_self, hs', hs'] at hx
    exact hx
  · intro h x
    rw [Diagram.map_pair, Equiv.symm_swap, hs', h (Equiv.swap a b x), hs']

/-- Exchanging two slots of a vertex, every arc keeping its mark, keeps orientability, with the
same colouring. -/
theorem orientable_conj_swap {V L : Type*} [DecidableEq V] [DecidableEq L] (G : Diagram V L)
    (c : HalfEdge V L → Bool) (v : V) (i j : Fin 3) :
    Orientable (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))
        (fun x => c (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)) ↔ Orientable G c :=
  exists_congr fun s => orients_conj_swap G c _ _ s rfl

/-- Exchanging two slots of a vertex of a marked diagram keeps orientability. -/
theorem orientable_swapSlots (M : MarkedDiagram) (v : M.diagram.V) (i j : Fin 3) :
    Orientable (M.swapSlots v i j).diagram.graph (M.swapSlots v i j).cross ↔
      Orientable M.diagram.graph M.cross :=
  orientable_conj_swap M.diagram.graph M.cross v i j

/-- A further `×` on each half-edge of a vertex keeps orientability: the vertex changes its
colour. -/
theorem orientable_addCrosses (M : MarkedDiagram) (v : M.diagram.V) :
    Orientable (M.addCrosses v).diagram.graph (M.addCrosses v).cross ↔
      Orientable M.diagram.graph M.cross := by
  have key : ∀ c₀ sa sb da db : Bool,
      xor c₀ (xor da db) = xor sa sb → c₀ = xor (xor sa da) (xor sb db) := by decide
  have key' : ∀ c₀ sa sb da db : Bool,
      c₀ = xor sa sb → xor c₀ (xor da db) = xor (xor sa da) (xor sb db) := by decide
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨fun a : M.diagram.V ⊕ M.diagram.L => xor (s a) (decide (a = Sum.inl v)),
      fun x => key _ _ _ _ _ (hs x)⟩
  · rintro ⟨s, hs⟩
    exact ⟨fun a : M.diagram.V ⊕ M.diagram.L => xor (s a) (decide (a = Sum.inl v)),
      fun x => key' _ _ _ _ _ (hs x)⟩

/-- Identified marked diagrams are orientable together. -/
theorem orientable_of_iso {M N : MarkedDiagram} (h : M.Iso N)
    (hM : Orientable M.diagram.graph M.cross) : Orientable N.diagram.graph N.cross := by
  obtain ⟨f, g, hg, hc⟩ := h
  obtain ⟨s, hs⟩ := hM
  have hv : ∀ z : HalfEdge M.diagram.V M.diagram.L,
      (Equiv.sumCongr f g).symm (Diagram.vertexOf
        (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g z)) = Diagram.vertexOf z := by
    rintro (⟨u, i⟩ | l) <;> simp [Diagram.vertexOf]
  refine ⟨fun a => s ((Equiv.sumCongr f g).symm a), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).surjective y
  beta_reduce
  rw [hc x, hs x, hg, Diagram.map_pair, Equiv.symm_apply_apply, hv, hv]

/-- IH keeps orientability: the two vertices joined by an arc marked `=` have the same colour, so
the colouring of the `I` is suited to the `H`. -/
theorem orientable_turn (M : MarkedDiagram) {v w : M.diagram.V}
    (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hc : M.cross (Sum.inl (v, 0)) = false) :
    Orientable (M.turn v w hD).diagram.graph (M.turn v w hD).cross ↔
      Orientable M.diagram.graph M.cross := by
  have hb : ∀ a b : Bool, false = xor a b → a = b := by decide
  have e1 : Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) (Sum.inl (v, 0)) =
      (Sum.inl (v, 0) : HalfEdge M.diagram.V M.diagram.L) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have e2 : Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) (Sum.inl (w, 0)) =
      (Sum.inl (w, 0) : HalfEdge M.diagram.V M.diagram.L) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  refine (orientable_conj_swap
    ((M.diagram.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).conj
      (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))))
    (fun x => M.cross (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))
      (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) x))) w 1 2).trans ?_
  refine (orientable_conj_swap (M.diagram.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))
    (fun x => M.cross (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) x)) v 1 2).trans ?_
  refine exists_congr fun s => ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := h (Sum.inl (v, 0))
    beta_reduce at h0
    rw [Diagram.map_pair, Equiv.symm_swap, e1, hD, e2, hc] at h0
    exact (orients_conj_swap M.diagram.graph M.cross (Sum.inl (v, 2)) (Sum.inl (w, 2)) s
      (hb _ _ h0)).mp h
  · have h0 := h (Sum.inl (v, 0))
    rw [hc, hD] at h0
    exact (orients_conj_swap M.diagram.graph M.cross (Sum.inl (v, 2)) (Sum.inl (w, 2)) s
      (hb _ _ h0)).mpr h

open Classical in
/-- Orientability depends only on the class of a marked diagram: the linear functional with
value `1` on the orientable marked diagrams and `0` on the others is defined on the space. -/
theorem exists_orientable_functional (k : Type*) [CommRing k] :
    ∃ φ : MarkedSpace k →ₗ[k] k, ∀ M : MarkedDiagram,
      φ (MarkedSpace.of k M) = if Orientable M.diagram.graph M.cross then 1 else 0 :=
  exists_lift k (fun M => if Orientable M.diagram.graph M.cross then (1 : k) else 0)
    (fun _ _ h => if_congr ⟨orientable_of_iso (iso_symm h), orientable_of_iso h⟩ rfl rfl)
    (fun M v i j _ =>
      if_congr ((orientable_addCrosses (M.swapSlots v i j) v).trans
        (orientable_swapSlots M v i j)) rfl rfl)
    (fun M _ _ hD _ hc => if_congr (orientable_turn M hD hc) rfl rfl)

/-- IH is not imposed for a middle arc marked `×`. Take two trivalent vertices joined by two
arcs, each with one further arc to a univalent vertex, the slots at the vertex `0` being the
first joining arc, the arc to the univalent vertex and the second joining arc, and those at the
vertex `1` the first joining arc, the second one and the arc to the univalent vertex. Mark the
first joining arc `×` and the other arcs `=`. This `I` is not orientable, its two joining arcs
forming a cycle with one `×`; in the `H` on the same outer arcs the second joining arc is a loop
and the two univalent vertices hang at the other vertex, which is orientable. So the two are
different elements. -/
theorem of_turn_cross_ne (k : Type*) [CommRing k] [Nontrivial k] :
    MarkedSpace.of k (MarkedDiagram.turn
        ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
          fun x : HalfEdge (Fin 2) (Fin 2) => decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0)),
          by decide⟩ (0 : Fin 2) (1 : Fin 2) (by decide)) ≠
      MarkedSpace.of k ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
        fun x : HalfEdge (Fin 2) (Fin 2) => decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0)),
        by decide⟩ := by
  obtain ⟨φ, hφ⟩ := exists_orientable_functional k
  intro h
  have h1 := congrArg φ h
  rw [hφ, hφ, if_pos, if_neg] at h1
  · exact one_ne_zero h1
  · rintro ⟨s, hs⟩
    have h0 := hs (Sum.inl ((0 : Fin 2), 0))
    have h2 := hs (Sum.inl ((0 : Fin 2), 2))
    have e0 : ((doubleEdge () ()).swapSlots (0 : Fin 2) 1 2).graph.pair
        (Sum.inl ((0 : Fin 2), 0)) = Sum.inl ((1 : Fin 2), 0) := rfl
    have e2 : ((doubleEdge () ()).swapSlots (0 : Fin 2) 1 2).graph.pair
        (Sum.inl ((0 : Fin 2), 2)) = Sum.inl ((1 : Fin 2), 1) := rfl
    rw [e0] at h0
    rw [e2] at h2
    exact absurd (h0.trans h2.symm) (by decide)
  · exact ⟨fun a : Fin 2 ⊕ Fin 2 => !decide (a = Sum.inl 1), by decide⟩

/-- IH is not imposed for a middle arc marked `×`, over the integers. -/
theorem of_turn_cross_ne_int :
    MarkedSpace.of ℤ (MarkedDiagram.turn
        ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
          fun x : HalfEdge (Fin 2) (Fin 2) => decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0)),
          by decide⟩ (0 : Fin 2) (1 : Fin 2) (by decide)) ≠
      MarkedSpace.of ℤ ⟨(doubleEdge () ()).swapSlots (0 : Fin 2) 1 2,
        fun x : HalfEdge (Fin 2) (Fin 2) => decide (x = Sum.inl (0, 0) ∨ x = Sum.inl (1, 0)),
        by decide⟩ :=
  of_turn_cross_ne ℤ

/-! ### The `H` of an `I` -/

/-- IH on the tree with two trivalent vertices and four univalent vertices, all arcs marked `=`.
In the `I` the vertex `0` carries, after the middle arc, the univalent vertices `0` and `1`, and
the vertex `1` the univalent vertices `2` and `3`: drawn with the vertex `0` above the vertex `1`
and counterclockwise cyclic orders, the univalent vertices `0`, `1`, `2`, `3` sit at the corners
NE, NW, SW, SE. The `I` equals its `H`, in which the vertex `0` carries, after the middle arc,
the univalent vertices `3` and `0`, and the vertex `1` the univalent vertices `1` and `2`: the
vertex `0` on the right is joined to the corners SE and NE, the vertex `1` on the left to the
corners NW and SW, each corner keeps its place, and the cyclic orders are counterclockwise. -/
theorem of_turn_hTree :
    MarkedSpace.of ℤ (MarkedDiagram.turn ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩
        (0 : Fin 2) (1 : Fin 2) rfl) =
      MarkedSpace.of ℤ ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩ ∧
    (MarkedDiagram.turn ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩
        (0 : Fin 2) (1 : Fin 2) rfl).diagram.graph.pair (Sum.inl ((0 : Fin 2), 1)) =
      Sum.inr (3 : Fin 4) ∧
    (MarkedDiagram.turn ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩
        (0 : Fin 2) (1 : Fin 2) rfl).diagram.graph.pair (Sum.inl ((0 : Fin 2), 2)) =
      Sum.inr (0 : Fin 4) ∧
    (MarkedDiagram.turn ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩
        (0 : Fin 2) (1 : Fin 2) rfl).diagram.graph.pair (Sum.inl ((1 : Fin 2), 1)) =
      Sum.inr (1 : Fin 4) ∧
    (MarkedDiagram.turn ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩
        (0 : Fin 2) (1 : Fin 2) rfl).diagram.graph.pair (Sum.inl ((1 : Fin 2), 2)) =
      Sum.inr (2 : Fin 4) :=
  ⟨of_turn ℤ ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩ rfl
      (by decide : (0 : Fin 2) ≠ 1) rfl, rfl, rfl, rfl, rfl⟩

/-- The class of that `I` equals the class of its `H`, and the second trivalent vertex of the `H`
carries the univalent vertex `1` first after the middle arc (the corner NW), not the univalent
vertex `2`. -/
theorem of_turn_hTree_second :
    MarkedSpace.of ℤ (MarkedDiagram.turn ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩
        (0 : Fin 2) (1 : Fin 2) rfl) =
      MarkedSpace.of ℤ ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩ ∧
    (MarkedDiagram.turn ⟨strandHTree () () () (), fun _ => false, fun _ => rfl⟩
        (0 : Fin 2) (1 : Fin 2) rfl).diagram.graph.pair (Sum.inl ((1 : Fin 2), 1)) =
      Sum.inr (1 : Fin 4) :=
  ⟨of_turn_hTree.1, rfl⟩

end MarkedSpaceTest

end Jacobi

end
