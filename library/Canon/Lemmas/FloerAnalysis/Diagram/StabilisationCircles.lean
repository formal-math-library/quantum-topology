/-
The two new circles of a stabilised diagram.
-/
import Canon.FloerAnalysis.Moves

/-!
# The new circles of a stabilisation

The point of the connected sum of a stabilisation lies off the circles of the old diagram, so the
two circles of the torus meet each other in one point and no circle of the other family besides.
-/

open Set

namespace FloerAnalysis.PointedDiagram.IsStabilisation

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

/-- In a stabilised diagram one lower and one upper circle meet in exactly one point, and neither
of them meets another circle of the other family. -/
theorem exists_new_circles (h : IsStabilisation D z D' z') :
    ∃ a b c, range (D'.lower a) ∩ range (D'.upper b) = {c} ∧
      (∀ j, j ≠ b → Disjoint (range (D'.lower a)) (range (D'.upper j))) ∧
      ∀ i, i ≠ a → Disjoint (range (D'.lower i)) (range (D'.upper b)) := by
  obtain ⟨p, a, b, c, f, hp, hab, hs, ht, -, -, -, hl, hu, -⟩ := h
  simp only [mem_union, not_or, mem_iUnion, not_exists] at hp
  have off : ∀ (δ : Fin D.d → Circle → D.Surface) (δ' : Fin D'.d → Circle → D'.Surface) (m),
      (∀ i, p ∉ range (δ i)) → Pairwise (fun i j => Disjoint (range (δ' i)) (range (δ' j))) →
      range (range ∘ δ') = insert (range (δ' m)) (range fun i => range (f ∘ δ i)) →
      ∀ j, j ≠ m → range (δ' j) ⊆ f.target := by
    intro δ δ' m hδ hd he j hj
    rcases (he ▸ mem_range_self j :
      range (δ' j) ∈ insert (range (δ' m)) (range fun i => range (f ∘ δ i))) with e | ⟨i, e⟩
    · exact absurd (e ▸ mem_range_self 1 : δ' j 1 ∈ range (δ' m))
        (disjoint_left.1 (hd hj) (mem_range_self 1))
    · rw [← e]
      rintro _ ⟨u, rfl⟩
      exact f.map_source (hs ▸ fun e => hδ i ⟨u, e⟩)
  refine ⟨a, b, c, hab, fun j hj => disjoint_right.2 fun x hx hxa => ?_,
    fun i hi => disjoint_left.2 fun x hx hxb => ?_⟩
  · exact (ht ▸ off D.upper D'.upper b hp.1.1.2 D'.upper_disjoint hu j hj hx) (Or.inl hxa)
  · exact (ht ▸ off D.lower D'.lower a hp.1.1.1 D'.lower_disjoint hl i hi hx) (Or.inr hxb)

end FloerAnalysis.PointedDiagram.IsStabilisation
