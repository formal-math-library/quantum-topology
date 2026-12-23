/-
Feynman graphs with the same diagram.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.GraphFace
import Canon.Lemmas.FieldTheory.BVBFV.GraphIsomorphisms
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.FieldTheory.BVBFV.HalfEdges

/-!
# Feynman graphs with the same diagram

To have the same diagram is an equivalence relation on Feynman graphs, so a sum over graphs vanishes
if the sums over the graphs with each diagram do.  Graphs whose edges join the same vertices and
whose leaves are at the same vertices have the same diagram.

## Main results

* `BVBFV.FeynmanGraph.sameDiagram_iff`: their oriented graphs are isomorphic.
* `BVBFV.FeynmanGraph.SameDiagram.length_edges_eq`: such graphs have equally many edges.
* `BVBFV.FeynmanGraph.sum_eq_zero_of_sameDiagram`: **sums over all graphs with a diagram.**
* `BVBFV.FeynmanGraph.sameDiagram_of_perm`: **graphs with the same edges and leaves.**
-/

open scoped Manifold ContDiff

noncomputable section

/-- The elements of a list without repetition that are sent to `c`. -/
theorem _root_.List.Nodup.card_fibre {α γ : Type*} [DecidableEq α] [DecidableEq γ] {L : List α}
    (hL : L.Nodup) (f : α → γ) (c : γ) :
    Fintype.card {a : {a // a ∈ L} // f a.1 = c} = (L.map f).count c := by
  rw [List.count, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hL.filter _), ← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun a => f a = c).trans
    (Equiv.subtypeEquivRight fun a => by simp))

/-- Lists without repetition with the same images have a bijection that respects these. -/
theorem _root_.List.Nodup.exists_equiv_of_perm_map {α β γ : Type*} {L : List α} {L' : List β}
    (hL : L.Nodup) (hL' : L'.Nodup) {f : α → γ} {g : β → γ} (h : (L.map f).Perm (L'.map g)) :
    ∃ φ : {a // a ∈ L} ≃ {b // b ∈ L'}, ∀ a, g (φ a).1 = f a.1 := by
  classical
  exact ⟨Equiv.ofFiberEquiv (f := fun a => f a.1) (g := fun b => g b.1) fun c =>
    Fintype.equivOfCardEq ((hL.card_fibre f c).trans ((h.count_eq c).trans
      (hL'.card_fibre g c).symm)), fun a => Equiv.ofFiberEquiv_map
        (f := fun a : {a // a ∈ L} => f a.1) (g := fun b : {b // b ∈ L'} => g b.1) _ a⟩

namespace BVBFV.FeynmanGraph

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {V : BFLikeTheory n M (1 : ι → ℤ)} {k m : ℕ}
  {J : Fin m → Bool × List ι} {Γ Γ' Γ'' : FeynmanGraph V k J}

/-- Two graphs have **the same diagram** if and only if their oriented graphs are isomorphic. -/
theorem sameDiagram_iff : Γ.SameDiagram Γ' ↔
    Nonempty (Supplements.FeynmanDiagram.Iso Γ.toFeynmanDiagram Γ'.toFeynmanDiagram) :=
  ⟨fun ⟨v, b, f, hv, hl, hp⟩ => ⟨⟨v, b, f, hv, hl, hp⟩⟩, fun ⟨φ⟩ => ⟨φ.vertex, φ.boundary,
    φ.halfEdge, φ.vertex_halfEdge, φ.isLeft_halfEdge, φ.partner_halfEdge⟩⟩

/-- A graph has the same diagram as itself. -/
theorem SameDiagram.refl (Γ : FeynmanGraph V k J) : Γ.SameDiagram Γ :=
  sameDiagram_iff.2 ⟨.refl _⟩

/-- Having the same diagram is symmetric. -/
theorem SameDiagram.symm (h : Γ.SameDiagram Γ') : Γ'.SameDiagram Γ :=
  sameDiagram_iff.2 ((sameDiagram_iff.1 h).map .symm)

/-- Having the same diagram is transitive. -/
theorem SameDiagram.trans (h : Γ.SameDiagram Γ') (h' : Γ'.SameDiagram Γ'') :
    Γ.SameDiagram Γ'' :=
  sameDiagram_iff.2 ((sameDiagram_iff.1 h).map2 .trans (sameDiagram_iff.1 h'))

/-- The edges are listed once. -/
theorem nodup_edges (Γ : FeynmanGraph V k J) : Γ.edges.Nodup :=
  Γ.nodup_halfEdges.filterMap fun h h' e he he' => by
    split at he <;> [skip; cases he]
    split at he' <;> [skip; cases he']
    obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 he
    obtain ⟨g', -, h1⟩ := Option.map_eq_some_iff.1 he'
    exact (congrArg Prod.fst h1).symm

/-- Graphs with the same diagram have equally many edges. -/
theorem SameDiagram.length_edges_eq (h : Γ.SameDiagram Γ') :
    Γ.edges.length = Γ'.edges.length := by
  obtain ⟨v, b, f, -, hl, hp⟩ := h
  refine (List.length_map (Prod.map f f)).symm.trans (List.Perm.length_eq ?_)
  refine (List.perm_ext_iff_of_nodup (Γ.nodup_edges.map (f.injective.prodMap f.injective))
    Γ'.nodup_edges).2 fun e => ?_
  obtain ⟨⟨h, h'⟩, rfl⟩ := (f.prodCongr f).surjective e
  refine (List.mem_map_of_injective (f.injective.prodMap f.injective) (a := (h, h'))).trans ?_
  simp [mem_edges, hl, hp]

open Classical in
/-- A sum over graphs with a given number of edges vanishes if the sums over the graphs with each
diagram do. -/
theorem sum_eq_zero_of_sameDiagram {R : Type*} [AddCommMonoid R] {F : FeynmanGraph V k J → R}
    (h : ∀ Γ₀ : FeynmanGraph V k J, ∑ Γ : FeynmanGraph V k J with Γ₀.SameDiagram Γ, F Γ = 0)
    (e : ℕ) : ∑ Γ : FeynmanGraph V k J with Γ.edges.length = e, F Γ = 0 := by
  refine Finset.sum_cancels_of_partition_cancels
    (⟨fun Γ Γ' : FeynmanGraph V k J => Γ.SameDiagram Γ', SameDiagram.refl, SameDiagram.symm,
      SameDiagram.trans⟩ : Setoid (FeynmanGraph V k J)) fun Γ₀ hΓ₀ => ?_
  refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) (h Γ₀)
  ext Γ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΓ₀ ⊢
  exact ⟨fun h => h.2.symm, fun h => ⟨h.length_edges_eq.symm.trans hΓ₀, h.symm⟩⟩

/-- The second half of an edge is incoming. -/
theorem isLeft_snd_of_mem_edges {e : HalfEdge V Γ.monomial J × HalfEdge V Γ.monomial J}
    (he : e ∈ Γ.edges) : e.2.field.isLeft = false := by
  rw [Γ.field_partner (Γ.mem_edges.1 he).2, Sum.isLeft_swap]
  exact Sum.isRight_eq_false.2 (Γ.mem_edges.1 he).1

/-- The half-edges are the halves of the edges and the leaves. -/
def halvesEquiv (Γ : FeynmanGraph V k J) :
    ({e // e ∈ Γ.edges} × Bool) ⊕ {h // Γ.partner h = none} ≃ HalfEdge V Γ.monomial J :=
  Equiv.ofBijective (Sum.elim (fun e => if e.2 then e.1.1.1 else e.1.1.2) Subtype.val) <| by
    have he := fun e : {e // e ∈ Γ.edges} => Γ.mem_edges.1 e.2
    have hp := fun e : {e // e ∈ Γ.edges} => Γ.partner_partner (he e).2
    have hr := fun e : {e // e ∈ Γ.edges} => isLeft_snd_of_mem_edges e.2
    refine ⟨Function.Injective.sumElim ?_ Subtype.val_injective ?_, fun h => ?_⟩
    · rintro ⟨e, _ | _⟩ ⟨e', _ | _⟩ (h : _ = _)
      · exact congrArg (·, false) (Subtype.ext (Prod.ext (Option.some.inj
          ((hp e).symm.trans ((congrArg Γ.partner h).trans (hp e')))) h))
      · exact (Bool.false_ne_true ((hr e).symm.trans
          ((congrArg (·.field.isLeft) h).trans (he e').1))).elim
      · exact (Bool.false_ne_true ((hr e').symm.trans
          ((congrArg (·.field.isLeft) h).symm.trans (he e).1))).elim
      · exact congrArg (·, true) (Subtype.ext (Prod.ext h (Option.some.inj
          ((he e).2.symm.trans ((congrArg Γ.partner h).trans (he e').2)))))
    · rintro ⟨e, _ | _⟩ h hh
      · exact Option.some_ne_none _ ((hp e).symm.trans ((congrArg Γ.partner hh).trans h.2))
      · exact Option.some_ne_none _ ((he e).2.symm.trans ((congrArg Γ.partner hh).trans h.2))
    · cases h' : Γ.partner h with
      | none => exact ⟨Sum.inr ⟨h, h'⟩, rfl⟩
      | some g =>
        cases hl : h.field.isLeft with
        | true => exact ⟨Sum.inl (⟨(h, g), Γ.mem_edges.2 ⟨hl, h'⟩⟩, true), rfl⟩
        | false =>
          refine ⟨Sum.inl (⟨(g, h), Γ.mem_edges.2 ⟨?_, Γ.partner_partner h'⟩⟩, false), rfl⟩
          rw [Γ.field_partner h', Sum.isLeft_swap]
          exact Sum.isLeft_eq_false.1 hl

/-- **Graphs with the same edges and leaves** have the same diagram: their edges join the same
vertices, and a bijection of their leaves respects the vertices and directions. -/
theorem sameDiagram_of_perm
    (he : (Γ.edges.map fun e => (e.1.vertex, e.2.vertex)).Perm
      (Γ'.edges.map fun e => (e.1.vertex, e.2.vertex)))
    (σ : {h // Γ.partner h = none} ≃ {h // Γ'.partner h = none})
    (hσ : ∀ h, (σ h).1.vertex = h.1.vertex ∧ (σ h).1.field.isLeft = h.1.field.isLeft) :
    Γ.SameDiagram Γ' := by
  obtain ⟨φ, hφ⟩ := Γ.nodup_edges.exists_equiv_of_perm_map Γ'.nodup_edges he
  set F := Γ.halvesEquiv.symm.trans
    (((φ.prodCongr (Equiv.refl Bool)).sumCongr σ).trans Γ'.halvesEquiv)
  have hv : ∀ a : Fin k ⊕ Fin m, a.map (1 : Equiv.Perm (Fin k)) (1 : Equiv.Perm (Fin m)) = a := by
    rintro (_ | _) <;> rfl
  have hE := fun e : {e // e ∈ Γ.edges} => Γ.mem_edges.1 e.2
  have hE' := fun e : {e // e ∈ Γ'.edges} => Γ'.mem_edges.1 e.2
  have hF : ∀ z, F (Γ.halvesEquiv z) =
      Γ'.halvesEquiv ((φ.prodCongr (Equiv.refl Bool)).sumCongr σ z) := fun z => by simp [F]
  have h1 : ∀ e : {e // e ∈ Γ.edges}, F e.1.1 = (φ e).1.1 := fun e => hF (Sum.inl (e, true))
  have h2 : ∀ e : {e // e ∈ Γ.edges}, F e.1.2 = (φ e).1.2 := fun e => hF (Sum.inl (e, false))
  suffices h : ∀ h, (F h).vertex = h.vertex ∧ (F h).field.isLeft = h.field.isLeft ∧
      Γ'.partner (F h) = (Γ.partner h).map F from
    ⟨1, 1, F, fun g => (h g).1.trans (hv _).symm, fun g => (h g).2.1, fun g => (h g).2.2⟩
  intro h
  obtain ⟨⟨e, _ | _⟩ | h, rfl⟩ := Γ.halvesEquiv.surjective h
  · refine ⟨(congrArg HalfEdge.vertex (h2 e)).trans (congrArg Prod.snd (hφ e)),
      (congrArg (·.field.isLeft) (h2 e)).trans ((isLeft_snd_of_mem_edges (φ e).2).trans
        (isLeft_snd_of_mem_edges e.2).symm), (congrArg Γ'.partner (h2 e)).trans ?_⟩
    exact (Γ'.partner_partner (hE' (φ e)).2).trans ((congrArg some (h1 e)).symm.trans
      (congrArg (Option.map F) (Γ.partner_partner (hE e).2)).symm)
  · refine ⟨(congrArg HalfEdge.vertex (h1 e)).trans (congrArg Prod.fst (hφ e)),
      (congrArg (·.field.isLeft) (h1 e)).trans ((hE' (φ e)).1.trans (hE e).1.symm),
      (congrArg Γ'.partner (h1 e)).trans ?_⟩
    exact (hE' (φ e)).2.trans ((congrArg some (h2 e)).symm.trans
      (congrArg (Option.map F) (hE e).2).symm)
  · have h3 : F h.1 = (σ h).1 := hF (Sum.inr h)
    refine ⟨(congrArg HalfEdge.vertex h3).trans (hσ h).1,
      (congrArg (·.field.isLeft) h3).trans (hσ h).2, (congrArg Γ'.partner h3).trans ?_⟩
    exact (σ h).2.trans (congrArg (Option.map F) h.2).symm

end

end BVBFV.FeynmanGraph
