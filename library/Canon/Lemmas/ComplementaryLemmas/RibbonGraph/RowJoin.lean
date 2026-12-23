/-
The ribbons that join two sequences placed by equal strips to the concatenated sequence, up to
isotopies in which ribbons may slide along coupons.
-/
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.IsotopySystem
import Canon.Lemmas.RibbonGraph.RowJoin

/-!
# Joining ribbons in the category of isotopy classes

Two sequences of coloured signs are placed by equal strips, set side by side in the two halves of
the square, and joined by straight ribbons to the concatenated sequence placed by equal strips. In
the category `Published3.RibbonIsotopyCat` of isotopy classes of ribbon graphs the joining ribbons
form an isomorphism.

## Main results

* `ComplementaryLemmas.exists_join`: the joining ribbons form a diagram.
* `ComplementaryLemmas.isIso_mk_join`: they are an isomorphism.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.RibbonCat
open Published3 (RibbonIsotopyCat)

universe v u

noncomputable section

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- If the stack of two diagrams is the identity up to motions of space, their isotopy classes are
inverse to each other on this side. -/
theorem mk_comp_mk_eq_id {F : Diagram A B} {G : Diagram B A}
    (h : stackHom ℤ (F.toHom ℤ) (G.toHom ℤ) = idHom ℤ A) :
    RibbonIsotopyCat.mk F.toSurface ≫ RibbonIsotopyCat.mk G.toSurface = 𝟙 _ := by
  obtain ⟨H, hH⟩ := F.exists_isStack G
  obtain ⟨E, hE⟩ := A.exists_isVertical
  rw [mk_comp_mk hH, ← mk_eq_id hE]
  refine mk_eq_mk (isomorphic_of_toHom_eq ?_)
  rw [← stackHom_toHom ℤ hH, h, idHom_eq ℤ hE]

variable {L L' : List (C × Bool)} {X X' Z : Boundary C}

/-- The ribbons that join two placed sequences to the concatenated sequence form a diagram. -/
theorem exists_join (hX : X.IsPlaced L (Block.strip L.length))
    (hX' : X'.IsPlaced L' (Block.strip L'.length))
    (hZ : Z.IsPlaced (L ++ L') (Block.strip (L ++ L').length)) :
    ∃ S : Diagram (X.tensor X') Z, S.figure = X.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (L.length / (L.length + L'.length)))) ⊔
        X'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (L.length / (L.length + L'.length))
            (L'.length / (L.length + L'.length)))) := by
  obtain ⟨S, hS⟩ := exists_diagram_slide
    (A := fun j : Fin (L ++ L').length => Boundary.centre ((L ++ L').get j))
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    (Block.isStrip_strip _) (hX.tensor hX') hZ
  exact ⟨S, hS.trans (hX.tubeFigure_join hX').symm⟩

/-- The ribbons that join two placed sequences to the concatenated sequence are an isomorphism in
the category of isotopy classes. -/
theorem isIso_mk_join (hX : X.IsPlaced L (Block.strip L.length))
    (hX' : X'.IsPlaced L' (Block.strip L'.length))
    (hZ : Z.IsPlaced (L ++ L') (Block.strip (L ++ L').length)) {S : Diagram (X.tensor X') Z}
    (hS : S.figure = X.tubeFigure (Block.slide Block.lHalf
          (Block.rect 0 1 0 (L.length / (L.length + L'.length)))) ⊔
        X'.tubeFigure (Block.slide Block.rHalf
          (Block.rect 0 1 (L.length / (L.length + L'.length))
            (L'.length / (L.length + L'.length))))) :
    IsIso (RibbonIsotopyCat.mk S.toSurface) := by
  obtain ⟨R, hR⟩ := exists_diagram_slide
    (A := fun j : Fin (L ++ L').length => Boundary.centre ((L ++ L').get j))
    (Block.isStrip_strip _)
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    hZ (hX.tensor hX')
  have eS := lineHom_join_eq (k := ℤ) hX hX' hZ hS
  have eR := slideHom_eq ℤ (Block.isStrip_strip _)
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    hZ (hX.tensor hX') hR
  refine ⟨RibbonIsotopyCat.mk R.toSurface, mk_comp_mk_eq_id ?_, mk_comp_mk_eq_id ?_⟩ <;>
    rw [← eS, ← eR] <;> exact (stackHom_lineHom _ _ _ _ _ _).trans (lineHom_self _ _)

end ComplementaryLemmas

end
