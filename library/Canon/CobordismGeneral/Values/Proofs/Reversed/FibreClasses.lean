import Canon.CobordismGeneral.Values.Proofs.Reversed.EdgeClasses
import Canon.CobordismGeneral.Values.Proofs.Reversed.Sections
import Canon.CobordismGeneral.Values.Proofs.Reversed.Zigzag
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration

/-!
# The cells of the 1-morphisms of the fibres over chains

A 1-morphism of the homotopy bicategory of the fibre over a chain gives a cell between two
simplices of the pinned plane with the objects of the chain as marks: every cell is given, and
two 1-morphisms are isomorphic exactly when their cells are equal. Composites go to composites and
the images along maps of chains to the faces.

## Main definitions and results

* `CobordismGeneral.Values.fibreClass`, with `fibreClass_eq_iff`, `exists_fibreClass_eq`
* `CobordismGeneral.Values.fibreClass_comp`, `fibreClass_id`, `arrow_fibreClass_imageHom`
* `CobordismGeneral.Values.AreAdjointCells`: two opposite cells given by an adjunction, with
  `AreAdjointCells.unique`, `comp`, `of_iso`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W)

include hW in
/-- The rows of the plane are Segal spaces. -/
theorem isSegalSpace_plane_row (k : SimplexCategoryᵒᵖ) : IsSegalSpace ((plane W).obj k) :=
  hW.column k (op ⦋0⦌)

include hW in
/-- The columns of the plane are Segal spaces. -/
theorem isSegalSpace_plane_column (p : SimplexCategoryᵒᵖ) :
    IsSegalSpace (plane W ⋙ (evaluation _ _).obj p) :=
  hW.depth p (op ⦋0⦌)

include hW in
/-- The marks of the pinned plane. -/
theorem isMarked_plane : IsMarked (pinnedMark (plane W)) :=
  isMarked_pinned (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW)

/-- The objects and the morphisms of the two first directions, up to invertible cells. -/
abbrev PlaneBicat : Type :=
  MarkedBicat (isMarked_plane hW)

/-- The bicategory of the fibre over a chain. -/
abbrev FibreBicat (c : ChainShape (Objects W)) : Type :=
  ShapeBicat (isSegalFamily_chainFibre hW) c

variable {c d : ChainShape (Objects W)}

/-- The point of the pinned plane of an object of a fibre. -/
abbrev sectionHo (a : FibreBicat hW c) : HoPoint ((isMarked_plane hW).isPinned.segal c.len) :=
  ⟨sectionPoint c a.mark⟩

/-- The cell of a 1-morphism of a fibre. -/
def fibreClass {a b : FibreBicat hW c} (A : a ⟶ b) : sectionHo hW a ⟶ sectionHo hW b :=
  let F : HoPoint ((isSegalFamily_chainFibre hW).column c (op ⦋0⦌)) ⥤
      HoPoint ((isMarked_plane hW).isPinned.segal c.len) := HoPoint.map (sectionCells c)
  F.map (X := edgeHoPoint _ a.mark) (Y := edgeHoPoint _ b.mark)
    (edgeClass ((isSegalFamily_chainFibre hW).row c) ((isSegalFamily_chainFibre hW).column c) A)

/-- Its arrow. -/
theorem arrow_fibreClass {a b : FibreBicat hW c} (A : a ⟶ b) :
    HoPoint.arrow (fibreClass hW A) = (HoPoint.arrow (edgeClass
      ((isSegalFamily_chainFibre hW).row c) ((isSegalFamily_chainFibre hW).column c) A)).map
        (sectionCells c) :=
  HoPoint.arrow_map (sectionCells c) _

include hW in
/-- The levels of the pinned plane are Kan complexes. -/
theorem kanComplex_pinned_plane (m n : ℕ) :
    SSet.KanComplex (((pinned (plane W)) _⦋m⦌) _⦋n⦌) :=
  ((isMarked_plane hW).isPinned.segal m).1 n

/-- Every cell between objects of a fibre is given by a 1-morphism. -/
theorem exists_fibreClass_eq {a b : FibreBicat hW c} (α : sectionHo hW a ⟶ sectionHo hW b) :
    ∃ A : a ⟶ b, fibreClass hW A = α := by
  obtain ⟨v, hs, ht, hv⟩ := exists_hoArrow_lift (φ := sectionCells c)
    (isComponentInclusion_sectionCells c) (containsArrows_sectionCells c) (HoPoint.arrow α)
    (x := a.mark) (y := b.mark) rfl rfl
  obtain ⟨u, rfl⟩ := HoPoint.exists_arrow_eq (hZ := (isSegalFamily_chainFibre hW).column c (op ⦋0⦌))
    v (p := ⟨a.mark⟩) (q := ⟨b.mark⟩) hs ht
  obtain ⟨A, rfl⟩ := exists_edgeClass_eq ((isSegalFamily_chainFibre hW).row c)
    ((isSegalFamily_chainFibre hW).column c) u
  exact ⟨A, HoPoint.arrow_injective ((arrow_fibreClass hW A).trans hv)⟩

variable (hcomp : ∀ c p, IsCompleteSegalSpace (((chainFibre W).obj c).obj p))

include hcomp in
/-- **1-morphisms are isomorphic exactly when their cells are equal.** -/
theorem fibreClass_eq_iff {a b : FibreBicat hW c} {A A' : a ⟶ b} :
    fibreClass hW A = fibreClass hW A' ↔ Nonempty (A ≅ A') := by
  rw [← edgeClass_eq_iff ((isSegalFamily_chainFibre hW).row c)
    ((isSegalFamily_chainFibre hW).column c) (hcomp c)]
  refine ⟨fun e => HoPoint.arrow_injective (hoArrow_map_injective
    (isComponentInclusion_sectionCells c) (fun n => kanComplex_pinned_plane hW c.len n) ?_),
    fun e => by simp only [fibreClass, e]; rfl⟩
  rw [← arrow_fibreClass, ← arrow_fibreClass, e]

include hcomp in
/-- Composites go to composites. -/
theorem fibreClass_comp {a b e : FibreBicat hW c} (A : a ⟶ b) (B : b ⟶ e) :
    fibreClass hW (A ≫ B) = fibreClass hW A ≫ fibreClass hW B := by
  simp only [fibreClass, edgeClass_comp _ _ (hcomp c)]
  exact Functor.map_comp _ _ _

include hcomp in
/-- Identities go to identities. -/
theorem fibreClass_id (a : FibreBicat hW c) : fibreClass hW (𝟙 a) = 𝟙 (sectionHo hW a) := by
  simp only [fibreClass, edgeClass_id _ _ (hcomp c)]
  exact CategoryTheory.Functor.map_id _ _

/-- The cell of an image along a map of chains is the face of the cell. -/
theorem arrow_fibreClass_imageHom (f : c ⟶ d) {a b : FibreBicat hW c} {a' b' : FibreBicat hW d}
    (ha : (shapeMap (isSegalFamily_chainFibre hW) f).obj a = a')
    (hb : (shapeMap (isSegalFamily_chainFibre hW) f).obj b = b') (A : a ⟶ b) :
    HoPoint.arrow (fibreClass hW ((imageHom (isSegalFamily_chainFibre hW) f ha hb).obj A)) =
      (HoPoint.arrow (fibreClass hW A)).map ((pinned (plane W)).map f.index.op) := by
  rw [arrow_fibreClass, arrow_fibreClass, HoArrow.map_map, ← sectionCells_comp, ← HoArrow.map_map]
  refine congrArg (HoArrow.map (sectionCells d)) (arrow_map_edgeClass _ _ _ _ _ ?_ ?_ A _ ?_).symm
  · exact congrArg MarkedBicat.mark ha
  · exact congrArg MarkedBicat.mark hb
  · exact (edge_imageHom _ f ha hb A).symm

/-- Two opposite cells between objects of a fibre given by an adjunction. -/
def AreAdjointCells {a b : FibreBicat hW c} (α : sectionHo hW a ⟶ sectionHo hW b)
    (β : sectionHo hW b ⟶ sectionHo hW a) : Prop :=
  ∃ (A : a ⟶ b) (B : b ⟶ a), Nonempty (A ⊣ B) ∧ fibreClass hW A = α ∧ fibreClass hW B = β

namespace AreAdjointCells

variable {hW} {a b e : FibreBicat hW c}

include hcomp in
/-- The second cell is determined by the first. -/
theorem unique {α : sectionHo hW a ⟶ sectionHo hW b} {β β' : sectionHo hW b ⟶ sectionHo hW a}
    (h : AreAdjointCells hW α β) (h' : AreAdjointCells hW α β') : β = β' := by
  obtain ⟨A, B, ⟨adj⟩, rfl, rfl⟩ := h
  obtain ⟨A', B', ⟨adj'⟩, hA, rfl⟩ := h'
  obtain ⟨i⟩ := (fibreClass_eq_iff hW hcomp).1 hA
  exact (fibreClass_eq_iff hW hcomp).2 ⟨Bicategory.conjugateIsoEquiv adj adj' i⟩

include hcomp in
/-- The cells of composites of adjunctions. -/
theorem comp {α : sectionHo hW a ⟶ sectionHo hW b} {β : sectionHo hW b ⟶ sectionHo hW a}
    {α' : sectionHo hW b ⟶ sectionHo hW e} {β' : sectionHo hW e ⟶ sectionHo hW b}
    (h : AreAdjointCells hW α β) (h' : AreAdjointCells hW α' β') :
    AreAdjointCells hW (α ≫ α') (β' ≫ β) := by
  obtain ⟨A, B, ⟨adj⟩, rfl, rfl⟩ := h
  obtain ⟨A', B', ⟨adj'⟩, rfl, rfl⟩ := h'
  exact ⟨A ≫ A', B' ≫ B, ⟨adj.comp adj'⟩, fibreClass_comp hW hcomp A A',
    fibreClass_comp hW hcomp B' B⟩

include hcomp in
/-- An invertible cell and its inverse. -/
theorem of_iso (i : sectionHo hW a ≅ sectionHo hW b) : AreAdjointCells hW i.hom i.inv := by
  obtain ⟨A, hA⟩ := exists_fibreClass_eq hW i.hom
  obtain ⟨B, hB⟩ := exists_fibreClass_eq hW i.inv
  obtain ⟨η⟩ : Nonempty (𝟙 a ≅ A ≫ B) := (fibreClass_eq_iff hW hcomp).1 <| by
    rw [fibreClass_comp hW hcomp, fibreClass_id hW hcomp, hA, hB, i.hom_inv_id]
  obtain ⟨ε⟩ : Nonempty (B ≫ A ≅ 𝟙 b) := (fibreClass_eq_iff hW hcomp).1 <| by
    rw [fibreClass_comp hW hcomp, fibreClass_id hW hcomp, hA, hB, i.inv_hom_id]
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  exact ⟨A, B, ⟨⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩⟩, hA, hB⟩

end AreAdjointCells

end CobordismGeneral.Values
