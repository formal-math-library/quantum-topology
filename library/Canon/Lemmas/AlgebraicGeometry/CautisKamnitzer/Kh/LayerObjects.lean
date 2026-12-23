/-
The transforms of the layers at objects.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.BubbleBeside
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftTwist
import Canon.Lemmas.Diagram.CapModels

/-!
# The transforms of the layers at objects

At a bounded coherent object the transform of a shifted and twisted diagonal shifts and twists,
and that of a shifted and twisted turn back is a cup followed by a cap, shifted and twisted.
Transforms of caps and cups keep shifts and twists, so the layers take models to models as soon as
the base objects are kept by shifts and twists.

## Main results

* `Diagram.FlatWord.FlatFunctors.IsModel.map_of_commutes`
* `CautisKamnitzer.nonempty_stillTransform_obj`, `CautisKamnitzer.nonempty_turnTransform_obj`
* `CautisKamnitzer.nonempty_capTransform_shiftTwist`,
  `CautisKamnitzer.nonempty_cupTransform_shiftTwist`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace Diagram.FlatWord.FlatFunctors

universe w v v' u

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {F : FlatFunctors.{w, v, v'} K C} {Base : C 0 → Prop}

/-- Functors that keep the base objects and commute with the maxima at models keep the models. -/
theorem IsModel.map_of_commutes (G : ∀ n, C n ⥤ C n) (hbase : ∀ X, Base X → Base ((G 0).obj X))
    (hup : ∀ n i (X : C n), IsModel F Base n X → i ≤ n →
      Nonempty ((G (n + 2)).obj ((F.pairUp i n).obj X) ≅ (F.pairUp i n).obj ((G n).obj X)))
    {n : ℕ} {X : C n} (h : IsModel F Base n X) : IsModel F Base n ((G n).obj X) := by
  induction h with
  | base hX hY => exact .base (hbase _ hX) (hY.map (G 0).mapIso)
  | @pairUp n i X Y hX hi hY ih =>
    obtain ⟨e⟩ := hY
    exact .pairUp ih hi ((hup n i X hX hi).map fun g => (G (n + 2)).mapIso e ≪≫ g)

end Diagram.FlatWord.FlatFunctors

namespace CautisKamnitzer

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N)

/-- Shifts and twists keep bounded coherent objects. -/
theorem isBoundedCoherent_shiftTwist {a : ℕ} {ha : a ≤ N}
    {X : DerivedCategory (chartDiagram ha 2 w).Modules} (hX : isBoundedCoherent _ X) (s t : ℤ) :
    isBoundedCoherent _ (((chartDiagram ha 2 w).shiftTwist s t).obj X) :=
  isBoundedCoherent_derivedTwist (isBoundedCoherent_shift hX s) t

/-- **The vertical resolution fixes bounded coherent objects.** -/
theorem nonempty_stillTransform_obj {X : DerivedCategory (chartDiagram hn 2 w).Modules}
    (hX : isBoundedCoherent _ X) :
    Nonempty ((kernelTransform w ((DerivedCategory.singleFunctor _ 0).obj
      (diagonalSheaf hn 2 w))).obj X ≅ X) :=
  ⟨(fourierMukaiDiagonalSheafIso hn 2 w).app ⟨X, hX⟩⟩

/-- The shifted and twisted vertical resolution shifts and twists bounded coherent objects. -/
theorem nonempty_stillTransform_shiftTwist_obj (s t : ℤ)
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (hX : isBoundedCoherent _ X) :
    Nonempty ((kernelTransform w ((shiftTwist _ s t).obj
      ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)))).obj X ≅
        ((chartDiagram hn 2 w).shiftTwist s t).obj X) := by
  obtain ⟨e⟩ := nonempty_stillTransform_obj w hn hX
  exact ⟨fourierMukaiShiftTwistAppIso _ _ _ s t X ≪≫ (shiftTwist _ s t).mapIso e⟩

/-- **The turn back is a cup and a cap, shifted and twisted, at every object.** -/
theorem nonempty_turnTransform_obj (i : Fin (n + 1)) {s t u : ℤ} (h : u + 1 = t)
    (X : DerivedCategory (chartDiagram hn₂ 2 w).Modules) :
    Nonempty ((kernelTransform w ((shiftTwist _ s t).obj
        (inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i)))).obj X ≅
      ((chartDiagram hn₂ 2 w).shiftTwist s u).obj
        ((capTransform w hn hn₂ i).obj ((cupTransform w hn₂ hn i).obj X))) := by
  obtain ⟨e⟩ := nonempty_turnTransform_iso w hn hn₂ i (s := s) h
  exact ⟨e.app X ≪≫ fourierMukaiShiftTwistAppIso _ _ _ s u _⟩

/-- The transform of a cap keeps shifts and twists. -/
theorem nonempty_capTransform_shiftTwist (i : Fin (n + 1)) (s t : ℤ)
    (X : DerivedCategory (chartDiagram hn 2 w).Modules) :
    Nonempty ((capTransform w hn hn₂ i).obj (((chartDiagram hn 2 w).shiftTwist s t).obj X) ≅
      ((chartDiagram hn₂ 2 w).shiftTwist s t).obj ((capTransform w hn hn₂ i).obj X)) :=
  ⟨(kernelTransformShiftTwistIso w (capKernel w hn hn₂ i) s t).app X⟩

/-- The transform of a cup keeps shifts and twists. -/
theorem nonempty_cupTransform_shiftTwist (i : Fin (n + 1)) (s t : ℤ)
    (X : DerivedCategory (chartDiagram hn₂ 2 w).Modules) :
    Nonempty ((cupTransform w hn₂ hn i).obj (((chartDiagram hn₂ 2 w).shiftTwist s t).obj X) ≅
      ((chartDiagram hn 2 w).shiftTwist s t).obj ((cupTransform w hn₂ hn i).obj X)) :=
  ⟨(kernelTransformShiftTwistIso w (cupKernel w hn₂ hn i) s t).app X⟩

end CautisKamnitzer

end
