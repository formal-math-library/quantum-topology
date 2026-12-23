/-
Smoothings and embedded cobordisms placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.PlacingIsotopy
import Mathlib.Data.Fintype.Quotient

/-!
# Smoothings and cobordisms in the holes of a picture

A picture of a planar arc diagram takes smoothings into its holes and cobordisms into the cylinders
over its holes. Isotopic cobordisms give isotopic ones, and stacks give stacks, so this is a functor
on the categories `BarNatan.EmbeddedCob3`.

## Main definitions

* `RefinedNotions.ArcPicture.placing`: the functor.
-/

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3 CylinderCobordism

noncomputable section

namespace RefinedNotions

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)
  {S S' : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))} {C : Fin d → Set (ℂ × ℝ)}

/-- Smoothings placed into the holes. -/
def placeObj (S : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))) : EmbeddedCob3 (range p) :=
  of (P.curve fun i => EmbeddedCob3.curve (S i)) (P.isSmoothing_curve fun i => (S i).2)

/-- A surface placed into the cylinder over each hole. -/
def placeMk (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (EmbeddedCob3.curve (S' i))
      (EmbeddedCob3.curve (S i)) (C i))
    (hv : ∀ i, IsVertical (C i)) : P.placeObj S ⟶ P.placeObj S' :=
  homMk (P.surface C) (P.isCobordism_surface hC) (P.isVertical_surface (fun i => (hC i).2.2.2.1) hv)

/-- A cobordism, a surface up to isotopy, placed into the cylinder over each hole. -/
def placeMap (f : ∀ i, S i ⟶ S' i) : P.placeObj S ⟶ P.placeObj S' :=
  Quotient.finLiftOn
    (S := fun i => EmbeddedCob3.setoid (range (markedPoint (ks i))) (S i).1 (S' i).1) f
    (fun C => P.placeMk (fun i => (C i).2.1) fun i => (C i).2.2)
    fun C D h => Quotient.sound (P.boundaryIsotopic_surface_of_boundaryIsotopic
      (fun i => (C i).2.1) (fun i => (D i).2.1) (fun i => (C i).2.2) (fun i => (D i).2.2) h)

theorem placeMap_homMk (hC : ∀ i, IsCobordism (range (markedPoint (ks i)))
      (EmbeddedCob3.curve (S' i)) (EmbeddedCob3.curve (S i)) (C i))
    (hv : ∀ i, IsVertical (C i)) :
    P.placeMap (fun i => homMk (C i) (hC i) (hv i)) = P.placeMk hC hv :=
  congrFun₂ (Quotient.finLiftOn_mk
    (S := fun i => EmbeddedCob3.setoid (range (markedPoint (ks i))) (S i).1 (S' i).1)
    fun i => ⟨C i, hC i, hv i⟩) _ _

/-- Families of cobordisms are classes of families of surfaces. -/
theorem exists_eq_homMk (f : ∀ i, S i ⟶ S' i) : ∃ (C : Fin d → Set (ℂ × ℝ))
    (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (EmbeddedCob3.curve (S' i))
      (EmbeddedCob3.curve (S i)) (C i)) (hv : ∀ i, IsVertical (C i)),
    f = fun i => homMk (C i) (hC i) (hv i) := by
  choose C hC using fun i => Quotient.exists_rep (f i)
  exact ⟨fun i => (C i).1, fun i => (C i).2.1, fun i => (C i).2.2, funext fun i => (hC i).symm⟩

/-- **Placing into the holes** of a picture: smoothings go into the holes, and cobordisms into the
cylinders over the holes. -/
def placing : (∀ i, EmbeddedCob3 (range (markedPoint (ks i)))) ⥤ EmbeddedCob3 (range p) where
  obj := P.placeObj
  map := P.placeMap
  map_id S := (P.placeMap_homMk (fun i => isCobordism_curtain (S i).2) fun i =>
    isVertical_curtain _).trans (congrArg (Quotient.mk _) (Subtype.ext (P.surface_curtain _)))
  map_comp f g := by
    obtain ⟨C, hC, hCv, rfl⟩ := exists_eq_homMk f
    obtain ⟨D, hD, hDv, rfl⟩ := exists_eq_homMk g
    refine (P.placeMap_homMk (fun i => isCobordism_stack (hC i) (hCv i) (hD i) (hDv i))
      fun i => isVertical_stack (hC i).2.2.2.1 (hD i).2.2.2.1 (hCv i) (hDv i)).trans ?_
    rw [P.placeMap_homMk, P.placeMap_homMk]
    exact congrArg (Quotient.mk _) (Subtype.ext P.surface_stack)

end ArcPicture

end RefinedNotions
