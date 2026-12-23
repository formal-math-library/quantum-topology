import Canon.AlgebraicGeometry.Perverse.SixFunctor.SchemeCategory
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.Families
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# t-structures on families

A t-structure on a triangulated category gives one on the families of its objects, that is, on the
sheaves on a discrete space: everything is read at each index.
-/

universe v u

open CategoryTheory Limits Pretriangulated Triangulated

noncomputable section

namespace ComplementaryLemmas.Family

variable {T : Type u} [Category.{v} T] [Preadditive T]

/-- A family is zero if and only if its members are. -/
theorem isZero_iff {I : Type} (K : Family T I) : IsZero K ↔ ∀ i, IsZero (K.obj i) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h i => congrArg (fun a => Hom.app a i) h, fun h => hom_ext h⟩

variable [HasShift T ℤ]

/-- A line in `T` is a line in the families indexed by a point. -/
theorem isLine_point {E : T} (hE : Perverse.IsLine E) :
    Perverse.IsLine (⟨fun _ => E⟩ : Family T PUnit) where
  not_isZero h := hE.not_isZero ((isZero_iff _).1 h ⟨⟩)
  eq_zero i f hi := hom_ext fun j => hE.eq_zero i (f.app j) hi
  isZero_of_eq_zero K h := (isZero_iff K).2 fun j => hE.isZero_of_eq_zero _ fun i f =>
    congrArg (fun a => Hom.app a j) (h i ⟨fun _ => f⟩)

variable [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The t-structure on families that is read at each index. -/
def tStructure (t : TStructure T) (I : Type) : TStructure (Family T I) where
  le n K := ∀ i, t.le n (K.obj i)
  ge n K := ∀ i, t.ge n (K.obj i)
  le_isClosedUnderIsomorphisms n :=
    ⟨fun e h i => (t.le n).prop_of_iso ((eval T i).mapIso e) (h i)⟩
  ge_isClosedUnderIsomorphisms n :=
    ⟨fun e h i => (t.ge n).prop_of_iso ((eval T i).mapIso e) (h i)⟩
  le_shift n a n' h K hK i := t.le_shift n a n' h _ (hK i)
  ge_shift n a n' h K hK i := t.ge_shift n a n' h _ (hK i)
  zero' K L f hK hL := hom_ext fun i => t.zero' (f.app i) (hK i) (hL i)
  le_zero_le K hK i := t.le_zero_le _ (hK i)
  ge_one_le K hK i := t.ge_one_le _ (hK i)
  exists_triangle_zero_one K := by
    choose X Y hX hY f g h hT using fun i => t.exists_triangle_zero_one (K.obj i)
    exact ⟨⟨X⟩, ⟨Y⟩, hX, hY, ⟨f⟩, ⟨g⟩, ⟨h⟩, hT⟩

end ComplementaryLemmas.Family
