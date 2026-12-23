import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Values of right adjoints across squares of equivalences

An object `w` represents `x ↦ (G x ⟶ u)` when it is a value at `u` of a right adjoint of `G`.
Such values are carried forwards and backwards across a square whose two sides are equivalences.
For a monoidal functor the square of tensoring with an invertible object gives the projection
formula, and iterated values along a retraction return the object.

## Main results

* `CategoryTheory.Functor.RepresentableBy.nonempty_of_square`, `nonempty_of_square'`.
* `CategoryTheory.Functor.RepresentableBy.nonempty_tensor`: the projection formula.
* `CategoryTheory.Functor.RepresentableBy.nonempty_iso_of_retraction`.
-/

universe v u₁ u₂ u₃ u₄

noncomputable section

namespace CategoryTheory.Functor.RepresentableBy

open Opposite MonoidalCategory

variable {D : Type u₁} [Category.{v} D] {C : Type u₂} [Category.{v} C]
  {D' : Type u₃} [Category.{v} D'] {C' : Type u₄} [Category.{v} C']
  {G : D ⥤ C} {G' : D' ⥤ C'} {A : D ⥤ D'} {B : C ⥤ C'}

/-- Values are reflected by a square with fully faithful sides. -/
theorem nonempty_of_square' [A.Full] [A.Faithful] [B.Full] [B.Faithful]
    (τ : A ⋙ G' ≅ G ⋙ B) {w : D} {u : C}
    (e : (G'.op ⋙ yoneda.obj (B.obj u)).RepresentableBy (A.obj w)) :
    Nonempty ((G.op ⋙ yoneda.obj u).RepresentableBy w) :=
  ⟨{ homEquiv := fun {X} => (FullyFaithful.ofFullyFaithful A).homEquiv.trans (e.homEquiv.trans
      (((τ.app X).homFromEquiv (Z := B.obj u)).trans (FullyFaithful.ofFullyFaithful B).homEquiv.symm))
     homEquiv_comp := fun {X X'} f g => B.map_injective (by
      have h := e.homEquiv_comp (A.map f) (A.map g)
      simp only [Functor.comp_map, Functor.op_map, yoneda_obj_map] at h
      simp [h, reassoc_of% τ.inv.naturality f]) }⟩

/-- Values are carried along a square with equivalences as sides. -/
theorem nonempty_of_square [A.IsEquivalence] [B.IsEquivalence]
    (τ : A ⋙ G' ≅ G ⋙ B) {w : D} {u : C} (e : (G.op ⋙ yoneda.obj u).RepresentableBy w) :
    Nonempty ((G'.op ⋙ yoneda.obj (B.obj u)).RepresentableBy (A.obj w)) :=
  let EA := A.asEquivalence
  let EB := B.asEquivalence
  let e' : (G.op ⋙ yoneda.obj (EB.inverse.obj (B.obj u))).RepresentableBy
      (EA.inverse.obj (A.obj w)) :=
    (e.ofIsoObj (EA.unitIso.app w).symm).ofIso
      (Functor.isoWhiskerLeft G.op (yoneda.mapIso (EB.unitIso.app u)))
  nonempty_of_square' (A := EA.inverse) (B := EB.inverse)
    ((Functor.isoWhiskerLeft (EA.inverse ⋙ G) EB.unitIso ≪≫
      Functor.isoWhiskerLeft EA.inverse (Functor.isoWhiskerRight τ.symm EB.inverse) ≪≫
      Functor.isoWhiskerRight EA.counitIso (G' ⋙ EB.inverse))) e'

/-- **Values along a retraction**: for `F ⋙ G ≅ 𝟭 C`, a value of a right adjoint of `F` at a value
of one of `G` at `u` is isomorphic to `u`. -/
theorem nonempty_iso_of_retraction {F : C ⥤ D} (h : F ⋙ G ≅ 𝟭 C) {u d : C} {t : D}
    (et : (G.op ⋙ yoneda.obj u).RepresentableBy t)
    (ed : (F.op ⋙ yoneda.obj t).RepresentableBy d) : Nonempty (d ≅ u) := by
  let e : (yoneda.obj u).RepresentableBy d :=
    { homEquiv := fun {X} => ed.homEquiv.trans (et.homEquiv.trans (h.app X).homFromEquiv)
      homEquiv_comp := fun {X X'} f g => by
        have h₁ := ed.homEquiv_comp f g
        have h₂ := et.homEquiv_comp (F.map f) (ed.homEquiv g)
        simp only [Functor.comp_map, Functor.op_map, yoneda_obj_map] at h₁ h₂
        simp [h₁, h₂, reassoc_of% h.inv.naturality f] }
  exact ⟨e.uniqueUpToIso (RepresentableBy.yoneda u)⟩

/-- Tensoring with an invertible object is an equivalence. -/
theorem isEquivalence_tensorRight_of_iso [MonoidalCategory D] {p q : D} (i : p ⊗ q ≅ 𝟙_ D)
    (j : q ⊗ p ≅ 𝟙_ D) : (tensorRight p).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (tensorRight p) (tensorRight q)
    ((rightUnitorNatIso D).symm ≪≫ (tensoringRight D).mapIso i.symm ≪≫ tensorRightTensor p q)
    ((tensorRightTensor q p).symm ≪≫ (tensoringRight D).mapIso j ≪≫
      rightUnitorNatIso D)).isEquivalence_functor

section Monoidal

variable [MonoidalCategory D] [MonoidalCategory C] [G.Monoidal]

/-- **The projection formula at an invertible object**: if `w` is a value at `o` of a right adjoint
of the monoidal functor `G` and `P` is invertible, then `w ⊗ P` is one at `o ⊗ G P`. -/
theorem nonempty_tensor {w : D} {o : C} (e : (G.op ⋙ yoneda.obj o).RepresentableBy w)
    {P Q : D} (i : P ⊗ Q ≅ 𝟙_ D) (j : Q ⊗ P ≅ 𝟙_ D) :
    Nonempty ((G.op ⋙ yoneda.obj (o ⊗ G.obj P)).RepresentableBy (w ⊗ P)) := by
  have := isEquivalence_tensorRight_of_iso i j
  have := isEquivalence_tensorRight_of_iso
    ((Functor.Monoidal.μIso G P Q) ≪≫ G.mapIso i ≪≫ (Functor.Monoidal.εIso G).symm)
    ((Functor.Monoidal.μIso G Q P) ≪≫ G.mapIso j ≪≫ (Functor.Monoidal.εIso G).symm)
  exact nonempty_of_square (G := G) (G' := G) (A := tensorRight P) (B := tensorRight (G.obj P))
    (NatIso.ofComponents (fun x => (Functor.Monoidal.μIso G x P).symm)) e

end Monoidal

end CategoryTheory.Functor.RepresentableBy

end
