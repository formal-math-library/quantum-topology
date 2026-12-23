/-
Right fibrations reflect equivalences.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted

/-!
# Right fibrations reflect equivalences

An edge of the source of a right fibration over an equivalence has a left inverse over a given
one, by filling the horn at its last vertex; the left inverse has one as well, so the edge is an
equivalence.

See more: Lurie, *Higher topos theory*, Proposition 2.1.1.5.

## Main results

* `SSet.IsRightFibration_o.isEquivalenceEdge_of_map`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {E B : SSet.{u}} {p : E ⟶ B}

/-- In a right fibration an edge over an edge with a left inverse has a left inverse over it. -/
theorem IsRightFibration_o.exists_leftInverse (hp : IsRightFibration_o p) {x y : E _⦋0⦌}
    (e : Edge x y) {h : Edge (p.app _ y) (p.app _ x)}
    (c : Edge.CompStruct h (e.map p) (Edge.id (p.app _ y))) :
    ∃ g : Edge y x, Nonempty (Edge.CompStruct g e (Edge.id y)) ∧ p.app _ g.edge = h.edge := by
  have := hp 1 2 (by decide)
  let F : ∀ j : Fin 3, j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ E) := fun j _ ↦
    if j = 0 then yonedaEquiv.symm e.edge else yonedaEquiv.symm (Edge.id y).edge
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by
      fin_cases j <;> fin_cases k <;> simp_all
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    simp only [F, if_pos, if_neg (by decide : (1 : Fin 3) ≠ 0), Equiv.apply_symm_apply]
    exact e.tgt_eq.trans (Edge.id y).tgt_eq.symm
  have hw : CommSq hF.desc Λ[2, 2].ι p (yonedaEquiv.symm c.simplex) := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hF.ι_desc, ← Category.assoc, horn.ι_ι]
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    · simp only [F, if_pos, Equiv.apply_symm_apply]
      exact c.d₀.symm
    · simp only [F, if_neg (by decide : (1 : Fin 3) ≠ 0), Equiv.apply_symm_apply]
      exact Eq.trans (congrArg Edge.edge (Edge.map_id y p)) c.d₁.symm⟩
  let t := yonedaEquiv hw.lift
  have ht : ∀ j hj, E.δ j t = yonedaEquiv (F j hj) := fun j hj ↦ by
    rw [← hF.ι_desc j hj, ← hw.fac_left, ← Category.assoc, horn.ι_ι]
    exact (stdSimplex.yonedaEquiv_δ_comp hw.lift j).symm
  have ht₀ : E.δ 0 t = e.edge := (ht 0 (by decide)).trans (Equiv.apply_symm_apply _ _)
  have ht₁ : E.δ 1 t = (Edge.id y).edge := (ht 1 (by decide)).trans (Equiv.apply_symm_apply _ _)
  have hpt : p.app _ t = c.simplex := by
    rw [← yonedaEquiv_comp, hw.fac_right, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (E.δ 2 t) ?_ ?_, ⟨Edge.CompStruct.mk t rfl ht₀ ht₁⟩, ?_⟩
  · exact (E.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 from le_rfl) t).trans
      ((congrArg (E.δ 1) ht₁).trans (Edge.id y).src_eq)
  · refine ((E.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 from Fin.zero_le _) t)).trans ?_
    exact (congrArg (E.δ 1) ht₀).trans e.src_eq
  · exact (δ_naturality_apply p (2 : Fin 3) t).trans ((congrArg (B.δ 2) hpt).trans c.d₂)

/-- A right fibration of quasicategories reflects equivalences. -/
theorem IsRightFibration_o.isEquivalenceEdge_of_map [Quasicategory E] (hp : IsRightFibration_o p)
    {x y : E _⦋0⦌} (e : Edge x y) (he : IsEquivalenceEdge_o (e.map p)) :
    IsEquivalenceEdge_o e := by
  obtain ⟨I⟩ := he
  obtain ⟨g, ⟨cg⟩, hg⟩ := hp.exists_leftInverse e I.invHomId
  obtain ⟨l, ⟨cl⟩, -⟩ := hp.exists_leftInverse g
    (h := e.map p) (I.homInvId.ofEq rfl hg.symm rfl)
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
  have hc := cg.toTruncated.homotopyCategory₂_fac
  have hd := cl.toTruncated.homotopyCategory₂_fac
  refine ⟨⟨Truncated.HomotopyCategory₂.homMk g.toTruncated, ?_, hc⟩⟩
  calc _ = (Truncated.HomotopyCategory₂.homMk l.toTruncated ≫
        Truncated.HomotopyCategory₂.homMk g.toTruncated) ≫
        Truncated.HomotopyCategory₂.homMk e.toTruncated ≫
        Truncated.HomotopyCategory₂.homMk g.toTruncated := by
          rw [hd]; exact (Category.id_comp _).symm
    _ = _ := by
      rw [Category.assoc, ← Category.assoc (Truncated.HomotopyCategory₂.homMk g.toTruncated)]
      erw [hc, Category.id_comp]
      exact hd

end SSet
