import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells

/-!
# Zigzags of a unit of an adjunction

In a pinned bisimplicial space the triangle identities of a unit and a counit may be read with
any identifications of the two copies of the sides, after changing the counit. So a counit whose
zigzag on the right adjoint is the identification has an invertible zigzag on the left adjoint.

## Main results

* `HigherFusion.DualizablePart.exists_isTriangleData_of_isTriangleData`
* `HigherFusion.DualizablePart.isIso_leftZigzag`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace HigherFusion.DualizablePart

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W) {ω : levelPoint W 4}
  {a₀ : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)} {b₀ : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)}
  [IsIso a₀] [IsIso b₀] {η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
  {ε₀ : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}

/-- Triangle identities hold for any two identifications after a change of the counit. -/
theorem exists_isTriangleData_of_isTriangleData (h : hW.IsTriangleData a₀ b₀ η ε₀)
    (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
    (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso a] [IsIso b] :
    ∃ ε, hW.IsTriangleData a b η ε := by
  let f : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 0 1) := b ≫ inv b₀
  let ε := hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) f (𝟙 _) ≫ ε₀
  refine ⟨ε, ?_, ?_⟩
  · have hc : hW.copyCounit a b ε =
        hW.hcomp (ω := ω) (i := 2) (j := 3) (k := 4) (i' := 2) (j' := 3) (k' := 4)
          (by decide) (by decide) (by decide) (by decide) (𝟙 _) (inv a ≫ a₀) ≫
        hW.copyCounit a₀ b₀ ε₀ := by
      simp only [IsPinned.copyCounit, ε, f]
      rw [← Category.assoc, ← Category.assoc, hW.hcomp_comp, hW.hcomp_comp]
      simp
    have hs : hW.sourceCell (i := 3) (j := 4) (i' := 1) (j' := 2) (by decide) (by decide) (inv a) =
        hW.sourceCell (by decide) (by decide) (inv a₀) :=
      congrArg (hW.degenerateCell _ _) (hW.cell_zero_eq _ _)
    have hz : hW.leftZigzag a b η ε = (inv a ≫ a₀) ≫ hW.leftZigzag a₀ b₀ η ε₀ := by
      rw [IsPinned.leftZigzag, IsPinned.leftZigzag, hc, hs]
      conv_lhs =>
        rw [← Category.comp_id (𝟙 (⟨edgeOf W ω 1 2⟩ : HoPoint (hW.segal 1))),
          ← hW.hcomp_comp (i' := 1) (j' := 2) (k' := 4) (hij' := by decide)
            (hjk' := by decide),
          ← hW.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide)
            (hjk' := by decide), hW.hcomp_id, ← Category.assoc, hW.hcomp_comp, Category.comp_id,
          Category.id_comp]
      conv_rhs =>
        rw [← hW.hcomp_id_left (i := 3) (k := 4) (k' := 4) (by decide) (by decide)
          (inv a ≫ a₀), ← Category.assoc, hW.hcomp_comp, Category.comp_id, Category.id_comp]
    rw [hz]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    exact h.left
  · simp only [ε]
    rw [hW.rightZigzag_hcomp_comp, h.right]
    simp [f]

/-- A counit whose zigzag on the right adjoint is the identification has an invertible zigzag on
the left adjoint when its unit has some counit with the triangle identities. -/
theorem isIso_leftZigzag (h : hW.IsTriangleData a₀ b₀ η ε₀)
    (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
    (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso a] [IsIso b]
    (g : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)) (hg : hW.rightZigzag η g = b) :
    IsIso (hW.leftZigzag a b η g) := by
  obtain ⟨ε, hε⟩ := exists_isTriangleData_of_isTriangleData hW h a b
  have e : ε = g := by
    have := hW.hcomp_rightZigzag_comp a b η ε hε.left g
    rwa [hg, IsIso.hom_inv_id, hW.hcomp_id, Category.id_comp] at this
  subst e
  rw [(IsIso.eq_inv_of_hom_inv_id hε.left : hW.leftZigzag a b η ε = inv a)]
  infer_instance

end HigherFusion.DualizablePart
