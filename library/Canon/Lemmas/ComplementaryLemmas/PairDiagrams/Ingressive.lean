import Canon.AlgebraicTopology.KTheory.Waldhausen.PairInfty
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.InfinityCat.HomotopicEdges

/-!
# Ingressive edges up to equivalence

The ingressive edges of a pair contain the equivalences and are closed under composition, so an
edge can be replaced by one that differs from it by equivalences at its ends.

## Main results

* `ComplementaryLemmas.ingressive_right_iff`, `ComplementaryLemmas.ingressive_left_iff`: composites with
  equivalences.
* `ComplementaryLemmas.ingressive_app_iff`: naturally equivalent functors have the same edges with
  ingressive image.
* `ComplementaryLemmas.comapStructure`: the pair structure of the edges with ingressive image.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas

variable {C : SSet.{u}} [C.Quasicategory] (P : PairStructure C) {x y z : C _⦋0⦌} {f : Edge x y}
  {g : Edge y z} {h : Edge x z}

/-- An invertible edge of a quasicategory is ingressive. -/
theorem ingressive_of_isInvertibleEdge (hf : IsInvertibleEdge f) : P.mem f.edge :=
  P.equivalence_mem _ ((isInvertibleEdge_iff_isIso_homMk (Edge.mk' f.edge)).1
    ((isInvertibleEdge_iff_edge f).1 hf))

omit [C.Quasicategory] in
/-- A composite of ingressive edges is ingressive. -/
theorem ingressive_comp (s : Nonempty (Edge.CompStruct f g h)) (hf : P.mem f.edge)
    (hg : P.mem g.edge) : P.mem h.edge := by
  obtain ⟨s⟩ := s
  have := P.comp_mem s.simplex (s.d₂ ▸ hf) (s.d₀ ▸ hg)
  exact s.d₁ ▸ this

/-- A composite that starts with an equivalence is ingressive exactly when the rest of it is. -/
theorem ingressive_right_iff (s : Nonempty (Edge.CompStruct f g h)) (hf : IsInvertibleEdge f) :
    P.mem g.edge ↔ P.mem h.edge := by
  refine ⟨ingressive_comp P s (ingressive_of_isInvertibleEdge P hf), fun hh => ?_⟩
  obtain ⟨I⟩ := hf.nonempty_invStruct
  have hi : IsInvertibleEdge I.inv := ⟨f, f, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  refine ingressive_comp P (f := I.inv) (g := h) ?_ (ingressive_of_isInvertibleEdge P hi) hh
  refine (compStruct_assoc ⟨I.invHomId⟩ s g).1 ?_
  exact ⟨Edge.CompStruct.idComp g⟩

/-- A composite that ends with an equivalence is ingressive exactly when the rest of it is. -/
theorem ingressive_left_iff (s : Nonempty (Edge.CompStruct f g h)) (hg : IsInvertibleEdge g) :
    P.mem f.edge ↔ P.mem h.edge := by
  refine ⟨fun hf => ingressive_comp P s hf (ingressive_of_isInvertibleEdge P hg), fun hh => ?_⟩
  obtain ⟨I⟩ := hg.nonempty_invStruct
  have hi : IsInvertibleEdge I.inv := ⟨g, g, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  refine ingressive_comp P (f := h) (g := I.inv) ?_ hh (ingressive_of_isInvertibleEdge P hi)
  refine (compStruct_assoc s ⟨I.homInvId⟩ f).2 ?_
  exact ⟨Edge.CompStruct.compId f⟩

/-- Naturally equivalent functors have the same edges with ingressive image. -/
theorem ingressive_app_iff {A : SSet.{u}} {F G : A ⟶ C} (h : AreNaturallyEquivalent F G)
    (a : A _⦋1⦌) : P.mem (F.app _ a) ↔ P.mem (G.app _ a) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨d, s, t⟩ := exists_compStruct_of_homotopy H h₀ h₁ (Edge.mk' a)
  exact (ingressive_left_iff P s (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH _))).trans
    (ingressive_right_iff P t (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH _))).symm

/-- The edges that a functor takes to ingressive edges form a pair structure. -/
def comapStructure {A : SSet.{u}} [A.Quasicategory] (F : A ⟶ C) : PairStructure A where
  mem e := P.mem (F.app _ e)
  equivalence_mem e he := ingressive_of_isInvertibleEdge P (f := (Edge.mk' e).map F)
    (((isInvertibleEdge_iff_edge _).2 ((isInvertibleEdge_iff_isIso_homMk (Edge.mk' e)).2 he)).map F)
  comp_mem σ h₂ h₀ := by
    rw [δ_naturality_apply] at h₂ h₀ ⊢
    exact P.comp_mem _ h₂ h₀

end ComplementaryLemmas
