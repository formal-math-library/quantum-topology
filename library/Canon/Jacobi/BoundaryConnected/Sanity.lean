import Canon.Jacobi.BoundaryConnected
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.VertexFreeLinked

/-!
# Tests of the boundary-connected part of a space of Jacobi diagrams

When every site is a component of the skeleton, every diagram is boundary-connected, since
every component of a diagram has a leg: the part is the whole space, and a chord on an interval
or on a circle is an example. When no site is a component of the skeleton, only the empty
diagram is boundary-connected, and the strut with legs of a free colour is not in the part.

For an interval and one free colour, the chord from the interval to the free colour is
boundary-connected. The strut with both legs of the free colour is not in the part, and neither
is that strut together with a chord from the interval to the free colour: one component meeting
the skeleton is not enough.
-/

noncomputable section

namespace Jacobi

namespace BoundaryConnectedTest

open TangleDiagram TangleSpace

section General

variable {S : Type} (κ : S → SiteKind)

/-- The empty diagram is boundary-connected: it has no component. -/
theorem isBoundaryConnected_empty : (empty S).IsBoundaryConnected κ := by
  rintro (v | l)
  · exact v.elim
  · exact l.elim

/-- When every site is a component of the skeleton, every diagram is boundary-connected: each
of its components has a leg. -/
theorem isBoundaryConnected_of_forall
    (h : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D : TangleDiagram S) :
    D.IsBoundaryConnected κ := by
  rintro (v | l)
  · obtain ⟨l, hl⟩ := D.linked_leg v
    obtain ⟨s, hs⟩ := D.legs_cover l
    exact ⟨s, l, h s, hs, hl⟩
  · obtain ⟨s, hs⟩ := D.legs_cover l
    exact ⟨s, l, h s, hs, Diagram.Linked.refl _ _⟩

/-- When no site is a component of the skeleton, a boundary-connected diagram has no vertex and
no leg. -/
theorem isEmpty_of_isBoundaryConnected {D : TangleDiagram S} (hD : D.IsBoundaryConnected κ)
    (h : ∀ s, κ s ≠ SiteKind.interval ∧ κ s ≠ SiteKind.circle) : IsEmpty (D.V ⊕ D.L) :=
  ⟨fun a => by
    obtain ⟨s, l, hs, -, -⟩ := hD a
    rcases hs with hs | hs
    · exact (h s).1 hs
    · exact (h s).2 hs⟩

/-- A leg of a boundary-connected diagram without trivalent vertices lies on the skeleton, or
it is an end of a chord whose other end does. -/
theorem exists_mem_legs_of_isBoundaryConnected {D : TangleDiagram S}
    (hD : D.IsBoundaryConnected κ) (hV : IsEmpty D.V) (l : D.L) :
    ∃ s, (κ s = SiteKind.interval ∨ κ s = SiteKind.circle) ∧
      (l ∈ D.legs s ∨ ∃ m ∈ D.legs s, D.graph.pair (Sum.inr l) = Sum.inr m) := by
  obtain ⟨s, m, hs, hm, hlm⟩ := hD (Sum.inr l)
  refine ⟨s, hs, ?_⟩
  rcases hlm.eq_or_eq_of_isEmpty with h | h
  · left
    rwa [Sum.inr_injective h] at hm
  · right
    refine ⟨m, hm, ?_⟩
    have hy : ∀ y : HalfEdge D.V D.L, Sum.inr m = Diagram.vertexOf y → y = Sum.inr m := by
      rintro (⟨v, _⟩ | m') hm'
      · exact isEmptyElim v
      · exact congrArg Sum.inr (Sum.inr_injective hm').symm
    exact hy _ h

variable (k : Type*) [CommRing k]

/-- The class of a boundary-connected diagram lies in the boundary-connected part. -/
theorem of_mem_boundaryConnected {D : TangleDiagram S} (hD : D.IsBoundaryConnected κ) :
    of k κ D ∈ boundaryConnected k κ :=
  Submodule.subset_span ⟨D, hD, rfl⟩

/-- The class of the empty diagram lies in the boundary-connected part. -/
theorem of_empty_mem_boundaryConnected : of k κ (empty S) ∈ boundaryConnected k κ :=
  of_mem_boundaryConnected κ k (isBoundaryConnected_empty κ)

/-- Without free colours the boundary-connected part is the whole space: in this library every
component of a diagram has a leg, which then lies on the skeleton. -/
theorem boundaryConnected_eq_top (h : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) :
    boundaryConnected k κ = ⊤ := by
  have key : ∀ x : TangleSpace k κ, x ∈ boundaryConnected k κ := by
    intro x
    induction x using TangleSpace.induction_on with
    | h0 => exact zero_mem _
    | hof D => exact of_mem_boundaryConnected κ k (isBoundaryConnected_of_forall κ h D)
    | hadd a b ha hb => exact add_mem ha hb
    | hsmul r a ha => exact Submodule.smul_mem _ r ha
  exact eq_top_iff.mpr fun x _ => key x

/-- A linear functional that vanishes on the classes of the boundary-connected diagrams vanishes
on the boundary-connected part. -/
theorem boundaryConnected_le_ker (φ : TangleSpace k κ →ₗ[k] k)
    (h : ∀ D : TangleDiagram S, D.IsBoundaryConnected κ → φ (of k κ D) = 0) :
    boundaryConnected k κ ≤ LinearMap.ker φ :=
  Submodule.span_le.mpr (by rintro _ ⟨D, hD, rfl⟩; exact h D hD)

end General

/-- A chord on an interval lies in the boundary-connected part. -/
theorem of_strut_mem_boundaryConnected_interval :
    of ℚ (fun _ : Unit => SiteKind.interval) SmallDiagram.strut ∈
      boundaryConnected ℚ (fun _ : Unit => SiteKind.interval) :=
  of_mem_boundaryConnected _ ℚ (isBoundaryConnected_of_forall _ (fun _ => Or.inl rfl) _)

/-- A chord on a circle lies in the boundary-connected part. -/
theorem of_strut_mem_boundaryConnected_circle :
    of ℚ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut ∈
      boundaryConnected ℚ (fun _ : Unit => SiteKind.circle) :=
  of_mem_boundaryConnected _ ℚ (isBoundaryConnected_of_forall _ (fun _ => Or.inr rfl) _)

/-- The strut with legs of a free colour, an open diagram, is not in the boundary-connected
part: there is no skeleton for it to meet. -/
theorem of_strut_notMem_boundaryConnected_asterisk :
    of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ∉
      boundaryConnected ℚ (fun _ : Unit => SiteKind.asterisk) := by
  intro h
  have h1 := boundaryConnected_le_ker (fun _ : Unit => SiteKind.asterisk) ℚ
    (vertexFree ℚ (fun _ : Unit => SiteKind.asterisk) 2) (fun D hD => by
      have he := isEmpty_of_isBoundaryConnected _ hD fun _ => ⟨by decide, by decide⟩
      have hL : Fintype.card D.L = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun l => he.false (Sum.inr l)⟩
      rw [vertexFree_of, if_neg fun h => absurd (hL.symm.trans h.2) (by decide)]) h
  rw [LinearMap.mem_ker, vertexFree_of, if_pos ⟨rfl, rfl⟩] at h1
  exact one_ne_zero h1

/-- The strut with legs of a free colour is not boundary-connected. -/
theorem not_isBoundaryConnected_strut_asterisk :
    ¬ SmallDiagram.strut.IsBoundaryConnected (fun _ : Unit => SiteKind.asterisk) := fun h =>
  of_strut_notMem_boundaryConnected_asterisk (of_mem_boundaryConnected _ ℚ h)

/-- For an interval and a free colour, the chord from the interval to the free colour is
boundary-connected. -/
theorem isBoundaryConnected_strandChord_zero_one :
    (SmallDiagram.strandChord (0 : Fin 2) 1).IsBoundaryConnected
      ![SiteKind.interval, SiteKind.asterisk] := by
  have h0 : (0 : Fin 2) ∈ (SmallDiagram.strandChord (0 : Fin 2) 1).legs 0 :=
    List.mem_append_left _ (List.mem_singleton.mpr rfl)
  rintro (v | l)
  · exact v.elim
  · refine ⟨0, (0 : Fin 2), Or.inl rfl, h0, ?_⟩
    fin_cases l
    · exact Diagram.Linked.refl _ _
    · exact Diagram.linked_pair (SmallDiagram.strandChord (0 : Fin 2) 1).graph
        (Sum.inr (1 : Fin 2))

/-- The class of the chord from the interval to the free colour lies in the boundary-connected
part. -/
theorem of_strandChord_zero_one_mem_boundaryConnected :
    of ℚ ![SiteKind.interval, SiteKind.asterisk] (SmallDiagram.strandChord (0 : Fin 2) 1) ∈
      boundaryConnected ℚ ![SiteKind.interval, SiteKind.asterisk] :=
  of_mem_boundaryConnected _ ℚ isBoundaryConnected_strandChord_zero_one

/-- For an interval and a free colour, the strut with both legs of the free colour is not in
the boundary-connected part: a leg of a free colour is not on the skeleton. -/
theorem of_strandChord_one_one_notMem_boundaryConnected :
    of ℚ ![SiteKind.interval, SiteKind.asterisk] (SmallDiagram.strandChord (1 : Fin 2) 1) ∉
      boundaryConnected ℚ ![SiteKind.interval, SiteKind.asterisk] := by
  intro h
  have h1 := boundaryConnected_le_ker ![SiteKind.interval, SiteKind.asterisk] ℚ
    (legCount ℚ ![SiteKind.interval, SiteKind.asterisk]
      fun n => if n 0 = 0 ∧ n 1 = 2 then 1 else 0) (fun D hD => by
      rw [legCount_of]
      split_ifs with hV hn
      · exfalso
        have hV' : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
        obtain ⟨l, hl⟩ : ∃ l, l ∈ D.legs 1 := by
          apply List.exists_mem_of_length_pos
          have := hn.2
          unfold numLegs at this
          omega
        have h0 : D.legs 0 = [] := List.length_eq_zero_iff.mp hn.1
        obtain ⟨s, hs, hm⟩ := exists_mem_legs_of_isBoundaryConnected _ hD hV' l
        rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
        · rcases hm with hm | ⟨m, hm, -⟩
          · rw [h0] at hm
            exact List.not_mem_nil hm
          · rw [h0] at hm
            exact List.not_mem_nil hm
        · rcases hs with hs | hs <;> exact absurd hs (by decide)
      · rfl
      · rfl) h
  have hV : Fintype.card (SmallDiagram.strandChord (1 : Fin 2) 1).V = 0 := rfl
  have hn : (SmallDiagram.strandChord (1 : Fin 2) 1).numLegs 0 = 0 ∧
      (SmallDiagram.strandChord (1 : Fin 2) 1).numLegs 1 = 2 := ⟨rfl, rfl⟩
  rw [LinearMap.mem_ker, legCount_of, if_pos hV, if_pos hn] at h1
  exact one_ne_zero h1

/-- For an interval and a free colour, the chord from the interval to the free colour together
with a strut of the free colour is not in the boundary-connected part: the strut is a component
that does not meet the skeleton, although the chord does. -/
theorem of_stack_strandChord_notMem_boundaryConnected :
    of ℚ ![SiteKind.interval, SiteKind.asterisk]
        ((SmallDiagram.strandChord (0 : Fin 2) 1).stack (SmallDiagram.strandChord 1 1)) ∉
      boundaryConnected ℚ ![SiteKind.interval, SiteKind.asterisk] := by
  intro h
  have h1 := boundaryConnected_le_ker ![SiteKind.interval, SiteKind.asterisk] ℚ
    (legCount ℚ ![SiteKind.interval, SiteKind.asterisk]
      fun n => if n 0 = 1 ∧ n 1 = 3 then 1 else 0) (fun D hD => by
      rw [legCount_of]
      split_ifs with hV hn
      · exfalso
        have hV' : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
        obtain ⟨l₀, h0⟩ : ∃ l₀, D.legs 0 = [l₀] := List.length_eq_one_iff.mp hn.1
        obtain ⟨a, b, c, habc⟩ : ∃ a b c, D.legs 1 = [a, b, c] :=
          List.length_eq_three.mp hn.2
        have key : ∀ l ∈ D.legs 1, D.graph.pair (Sum.inr l) = Sum.inr l₀ := by
          intro l hl
          obtain ⟨s, hs, hm⟩ := exists_mem_legs_of_isBoundaryConnected _ hD hV' l
          rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
          · rcases hm with hm | ⟨m, hm, hpair⟩
            · exact absurd hl (D.legs_disjoint 0 1 (by decide) hm)
            · rw [h0, List.mem_singleton] at hm
              rw [hpair, hm]
          · rcases hs with hs | hs <;> exact absurd hs (by decide)
        have hab : a = b := by
          have ha := key a (by rw [habc]; exact List.mem_cons_self)
          have hb := key b (by rw [habc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          exact Sum.inr_injective (D.graph.pair.injective (ha.trans hb.symm))
        have hnd := D.legs_nodup 1
        rw [habc, hab] at hnd
        exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
      · rfl
      · rfl) h
  have hV : Fintype.card ((SmallDiagram.strandChord (0 : Fin 2) 1).stack
      (SmallDiagram.strandChord 1 1)).V = 0 := rfl
  have hn : ((SmallDiagram.strandChord (0 : Fin 2) 1).stack
        (SmallDiagram.strandChord 1 1)).numLegs 0 = 1 ∧
      ((SmallDiagram.strandChord (0 : Fin 2) 1).stack
        (SmallDiagram.strandChord 1 1)).numLegs 1 = 3 := ⟨rfl, rfl⟩
  rw [LinearMap.mem_ker, legCount_of, if_pos hV, if_pos hn] at h1
  exact one_ne_zero h1

/-- The chord from the interval to the free colour together with a strut of the free colour is
not boundary-connected. -/
theorem not_isBoundaryConnected_stack_strandChord :
    ¬ ((SmallDiagram.strandChord (0 : Fin 2) 1).stack
      (SmallDiagram.strandChord 1 1)).IsBoundaryConnected
        ![SiteKind.interval, SiteKind.asterisk] := fun h =>
  of_stack_strandChord_notMem_boundaryConnected (of_mem_boundaryConnected _ ℚ h)

end BoundaryConnectedTest

end Jacobi

end
