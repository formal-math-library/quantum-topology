import Canon.DerivedGeometry.QuotientStack
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# The projection to a quotient stack is affine

The projection of a quotient stack is, up to an equivalence of its source, the base change of the
slice of the classifying stack under the base point along the structure map.  So it is affine as
soon as that slice is affine over the classifying stack.

## Main results

* `DerivedGeometry.isAffineMorphism_of_isEquivalence`: equivalences are affine.
* `DerivedGeometry.isAffineMorphism_basePointFibre_fst`: fibres at a point with affine slice.
* `DerivedGeometry.IsQuotientStack.isAffineMorphism`: the projection to a quotient stack.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

open InfinityCat

/-- An equivalence of infinity-categories is an affine morphism: the unit of an inverse gives a
universal arrow out of every vertex. -/
theorem isAffineMorphism_of_isEquivalence {X Y : SSet.{u}} {j : X ⟶ Y} (hj : IsEquivalence j) :
    IsAffineMorphism j := by
  obtain ⟨hX, hY, g, -, hgj⟩ := id hj
  obtain ⟨h, h₀, h₁, hh⟩ := hgj.symm
  refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
  let w : Edge y (j.app _ (g.app _ y)) := MapEdge.component h h₀ h₁ y
  have hw : IsInvertibleEdge w := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hh y)
  exact ⟨underObjects.ofEdge w, underObjects.isStronglyInitial_of_isUniversalArrow
    (IsUniversalArrow.comp_left (f := w) hw
      (isUniversalArrow_id_of_isHomotopyEquivalence j
        (isFullyFaithful_iff.1 hj.isFullyFaithful_mapSpace (g.app _ y)))
      ((congrArg (HomotopyCategory.homMk w.toTruncated ≫ ·)
        (HomotopyCategory.homMk_id (V := (truncation 2).obj Y) _)).trans (Category.comp_id _)))⟩

variable {k : Type u} [CommRing k]

/-- If the slice under a point `b` is affine over `BG`, the fibre of a map of prestacks at `b` is
affine over the source. -/
theorem isAffineMorphism_basePointFibre_fst {Z BG : Prestack k} (f : Z.obj ⟶ BG.obj)
    (b : BG.obj.left _⦋0⦌)
    (hb : IsAffineMorphism (altSlice.forget (SSet.const b : Δ[0] ⟶ BG.obj.left))) :
    IsAffineMorphism (basePointFibre.fst f b).left := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  refine hb.of_isPullback_over (altSlice.leftFibrations_forget _) BG.property ?_
    (isPullback_fibreProduct f.left (altSlice.forget _)).flip
  rw [Over.w f]
  exact Z.property

/-- **The projection to a quotient stack is affine** if the slice under the trivial torsor is
affine over every classifying stack. -/
theorem IsQuotientStack.isAffineMorphism {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X Z : Prestack k} {q : X ⟶ Z} (hq : IsQuotientStack k H q)
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      IsAffineMorphism (altSlice.forget
        (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left))) :
    IsAffineMorphism q.hom.left := by
  obtain ⟨-, BG, η, f, e, hη, he, hq⟩ := hq
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.obj.hom := Z.property.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.obj.hom
  obtain ⟨-, hF, -⟩ := id he
  rw [← hq, Over.comp_left]
  exact (isAffineMorphism_of_isEquivalence he).comp
    (isAffineMorphism_basePointFibre_fst f _ (hBG BG η hη))

end DerivedGeometry

end
