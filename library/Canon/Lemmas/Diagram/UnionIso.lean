/-
Link diagrams composed of two tangle diagrams with four ends.
-/
import Canon.Lemmas.Diagram.UnionArcs
import Canon.Lemmas.LinkPoly.CableIso

/-!
# Link diagrams composed of two tangle diagrams

A link diagram whose darts are those of two tangle diagrams `S` and `T` with four ends, and whose
arcs are the arcs of `S`, the arcs of `T` and four arcs that join the ends of `S` to the ends of
`T`, is the union of `S` and `T`.

## Main result

* `Diagram.iso_union`: the link diagram is a relabelling of `numerator (tangleSum S T)`.
-/

namespace Diagram

variable {S T : TangleB.PD 2 2}

/-- Every dart of the union belongs to exactly one of the tangle diagrams. -/
theorem bijective_union_dart :
    Function.Bijective (Sum.elim (unionLeft S T) (unionRight S T)) := by
  refine ⟨Function.Injective.sumElim (fun x y h => ?_) (fun x y h => ?_) fun x y h => ?_,
    fun d => ?_⟩
  · exact Prod.ext (Fin.castAdd_injective _ _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · exact Prod.ext (Fin.natAdd_injective _ _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · have h1 := congrArg Fin.val (Prod.mk.inj h).1
    have h2 := x.1.2
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := exists_union_dart d
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr y, rfl⟩

/-- **A link diagram composed of two tangle diagrams** is their union: its darts are those of the
tangle diagrams, and its arcs are the arcs of the tangle diagrams and four arcs between their
ends. -/
theorem iso_union {D : PD} (hS : ∀ p, ∃ x, S.edge (.inr p) = .inl x)
    (hT : ∀ p, ∃ y, T.edge (.inr p) = .inl y) (hl : D.loops = S.loops + T.loops)
    (f : S.Crossing × ZMod 4 → D.Dart) (g : T.Crossing × ZMod 4 → D.Dart)
    (hfg : Function.Bijective (Sum.elim f g))
    (hf : ∀ x, f (x.1, x.2 + 1) = D.rot (f x)) (hg : ∀ y, g (y.1, y.2 + 1) = D.rot (g y))
    (hfo : ∀ x, D.isOver (f x) = S.isOver x) (hgo : ∀ y, D.isOver (g y) = T.isOver y)
    (hfe : ∀ x x', S.edge (.inl x) = .inl x' → D.edge (f x) = f x')
    (hge : ∀ y y', T.edge (.inl y) = .inl y' → D.edge (g y) = g y')
    (hcross : ∀ p x y, S.edge (.inr (p.map Fin.rev Fin.rev)) = .inl x → T.edge (.inr p) = .inl y →
      D.edge (f x) = g y) :
    D.Iso (numerator (tangleSum S T)) := by
  let u := Equiv.ofBijective _ (bijective_union_dart (S := S) (T := T))
  let v := Equiv.ofBijective _ hfg
  have hu : ∀ z, v.symm.trans u (v z) = u z := fun z => by simp
  have across : ∀ p x y, S.edge (.inr (p.map Fin.rev Fin.rev)) = .inl x → T.edge (.inr p) = .inl y →
      v.symm.trans u (D.edge (v (.inl x))) = (numerator (tangleSum S T)).edge (u (.inl x)) ∧
      v.symm.trans u (D.edge (v (.inr y))) = (numerator (tangleSum S T)).edge (u (.inr y)) := by
    intro p x y hx hy
    have h1 : D.edge (v (.inl x)) = v (.inr y) := hcross p x y hx hy
    have h2 : (numerator (tangleSum S T)).edge (u (.inl x)) = u (.inr y) := edge_across hx hy
    refine ⟨by rw [h1, h2, hu], ?_⟩
    rw [← h1, D.edge_edge, hu, ← h2, PD.edge_edge]
  refine PD.iso_of_dartEquiv (v.symm.trans u) (hl.trans (loops_union hS).symm) (fun d => ?_)
    (fun d => ?_) fun d => ?_
  · obtain ⟨x | y, rfl⟩ := v.surjective d
    · rw [hu, show D.rot (v (.inl x)) = v (.inl (x.1, x.2 + 1)) from (hf x).symm, hu]
      rfl
    · rw [hu, show D.rot (v (.inr y)) = v (.inr (y.1, y.2 + 1)) from (hg y).symm, hu]
      rfl
  · obtain ⟨x | y, rfl⟩ := v.surjective d
    · rw [hu]
      rcases hx : S.edge (.inl x) with x' | p
      · rw [show D.edge (v (.inl x)) = v (.inl x') from hfe x x' hx, hu]
        exact (edge_unionLeft hx).symm
      · obtain ⟨y, hy⟩ := hT (p.map Fin.rev Fin.rev)
        refine (across _ x y ?_ hy).1
        rw [Sum.map_map, Fin.rev_involutive.comp_self, Sum.map_id_id, id, ← hx, S.edge_edge]
    · rw [hu]
      rcases hy : T.edge (.inl y) with y' | p
      · rw [show D.edge (v (.inr y)) = v (.inr y') from hge y y' hy, hu]
        exact (edge_unionRight hy).symm
      · obtain ⟨x, hx⟩ := hS (p.map Fin.rev Fin.rev)
        exact (across p x y hx (by rw [← hy, T.edge_edge])).2
  · obtain ⟨x | y, rfl⟩ := v.surjective d
    · rw [hu]
      exact (isOver_unionLeft x).trans (hfo x).symm
    · rw [hu]
      exact (isOver_unionRight y).trans (hgo y).symm

end Diagram
