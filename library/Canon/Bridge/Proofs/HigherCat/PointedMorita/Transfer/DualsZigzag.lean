import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Zigzag

/-!
# Adjunctions from two invertible zigzags with unrelated counits

On a 4-simplex of a pinned bisimplicial space with sides `r', l, r, l'` let a unit be given, a
counit on the first copies of the sides and a second one on the second copies. When the zigzag
of the first is invertible and so is that of the second, and the copies are isomorphic in any
way, the identifications of the copies can be chosen so that the simplex presents an adjunction:
the two counits need not be related.

## Main results

* `HigherCat.Bridge.IsPinned.isAdjunctionCell_of_isIso_zigzags`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge.IsPinned

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)
  {ω : levelPoint W 4}

/-- The zigzag on the left adjoint depends on the identifications through the copy of the counit
alone. -/
theorem leftZigzag_eq_hcomp (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
    (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso a] [IsIso b]
    (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
    (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω))
    {ε' : hW.Cell (edgeOf W ω 2 4) (edgeOf W ω 2 2)} (h : hW.copyCounit a b ε = ε') :
    hW.leftZigzag a b η ε =
      hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
          (by decide) (by decide) (by decide) (by decide) (hW.degenerateCell 3 1 κ ≫ η) (𝟙 _) ≫
        hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) (𝟙 _) ε' := by
  rw [leftZigzag, sourceCell, h, hW.cell_zero_eq κ]

include hW in
/-- A unit, a counit on the first copies and a counit on the second copies of the sides, each
with an invertible zigzag, make the simplex present an adjunction when the copies are
isomorphic. -/
theorem isAdjunctionCell_of_isIso_zigzags
    (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
    (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2))
    (ε' : hW.Cell (edgeOf W ω 2 4) (edgeOf W ω 2 2))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω))
    (ha : Nonempty ((⟨edgeOf W ω 1 2⟩ : HoPoint (hW.segal 1)) ≅ ⟨edgeOf W ω 3 4⟩))
    (hb : Nonempty ((⟨edgeOf W ω 0 1⟩ : HoPoint (hW.segal 1)) ≅ ⟨edgeOf W ω 2 3⟩))
    (hr : IsIso (hW.rightZigzag η ε))
    (hl : IsIso (hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
          (by decide) (by decide) (by decide) (by decide) (hW.degenerateCell 3 1 κ ≫ η) (𝟙 _) ≫
        hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) (𝟙 _) ε')) :
    AdmitsAdjoints.IsAdjunctionCell W ω := by
  obtain ⟨A₀⟩ := ha
  obtain ⟨B₀⟩ := hb
  set L := hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
      (by decide) (by decide) (by decide) (by decide) (hW.degenerateCell 3 1 κ ≫ η) (𝟙 _) ≫
    hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
      (by decide) (by decide) (by decide) (by decide) (𝟙 _) ε' with hL
  -- the counit on the first copies whose copy along `L⁻¹` and `B₀` is `ε'`
  let b₀ : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3) := B₀.hom
  have : IsIso b₀ := B₀.isIso_hom
  let ε₁ : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2) :=
    hW.hcomp (i := 0) (j := 1) (k := 2) (i' := 2) (j' := 3) (k' := 4)
      (by decide) (by decide) (by decide) (by decide) b₀ (inv L) ≫ ε'
  have hc : hW.copyCounit (inv L) b₀ ε₁ = ε' := by
    rw [copyCounit, ← Category.assoc, hW.hcomp_comp]
    simp [hW.hcomp_id]
  have h₁ : inv L ≫ hW.leftZigzag (inv L) b₀ η ε₁ = 𝟙 _ := by
    rw [hW.leftZigzag_eq_hcomp (inv L) b₀ η ε₁ κ hc, ← hL, IsIso.inv_hom_id]
  -- the given counit differs from it by the zigzag on the right
  have key := hW.hcomp_rightZigzag_comp (inv L) b₀ η ε₁ h₁ ε
  let b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3) := hW.rightZigzag η ε
  have : IsIso b := hr
  have hc' : hW.copyCounit (inv L) b ε = ε' := by
    rw [copyCounit, ← key, ← Category.assoc, hW.hcomp_comp, Category.comp_id]
    have : inv b ≫ b ≫ inv b₀ = inv b₀ := IsIso.inv_hom_id_assoc b _
    rw [this]
    exact hc
  refine hW.isAdjunctionCell_of_isIso_zigzag (inv L) b η ε ?_ hr
  rw [hW.leftZigzag_eq_hcomp (inv L) b η ε κ hc', ← hL]
  infer_instance

end HigherCat.Bridge.IsPinned
