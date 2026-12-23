/-
Exact pairings reflected by monoidal functors on classes of 1-morphisms.
-/
import Canon.Lemmas.StatementNotions.GammaReading
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ClassDiagram
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.Criterion
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.ExactPairing

/-!
# Exact pairings reflected by monoidal functors on classes of 1-morphisms

The objects and the classes of 1-morphisms of a symmetric monoidal 3-fold Segal space form a
monoidal category, equivalent to its homotopy category. A monoidal functor on it that is full and
faithful reflects exact pairings.

## Main definitions

* `FieldTheoryResults.classes hA`: the categories of classes of 1-morphisms, as a diagram over `Γ`.

## Main results

* `FieldTheoryResults.exists_exactPairing_of_classes`
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open StatementNotions StatementNotions.HomotopyOneCategory HigherCat.SegalDiagram

noncomputable section

namespace FieldTheoryResults

variable {N : Type*} [Category N] [MonoidalCategory N]

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)

/-- The homotopy categories of `A`, as classes of 1-morphisms. -/
abbrev classes : SegalGamma ⥤ Cat.{0, 0} := classDiagram fun m => (hA.2 m).1

/-- Their Segal functors are invertible. -/
theorem segalDiagram_classes : SegalDiagram (classes hA) :=
  segalDiagram_classDiagram hA.2 (FusionFieldTheory.segalDiagram_hoDiagram hA)

omit [MonoidalCategory N] in
/-- The image of a class of 1-morphisms, between isomorphisms. -/
theorem isClassIn_of_classes {F : HomotopyOneCategory (Bicat.of (OneBicat hA)) ⥤ N} {χ : Arrow N}
    {u v : HomotopyOneCategory (Bicat.of (OneBicat hA))} (φ : u ⟶ v) {s t : hoCat (A.obj (1 : ℕ))}
    (k : s ≅ (toHoCat (hA.2 (1 : ℕ))).obj u) (l : (toHoCat (hA.2 (1 : ℕ))).obj v ≅ t)
    (h : Nonempty (Arrow.mk (F.map φ) ≅ χ)) {ψ : s ⟶ t}
    (e : ψ = k.hom ≫ (toHoCat (hA.2 (1 : ℕ))).map φ ≫ l.hom) :
    IsClassIn (hA := hA) (fun f => Nonempty (Arrow.mk (F.map (homMk f)) ≅ χ)) ψ := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
  exact ⟨u.as, v.as, f, k, l, h, e⟩

/-- **An object has a dual when its image has one.** -/
theorem exists_exactPairing_of_classes (F : gammaLevel (classes hA) 1 ⥤ N) [F.Full] [F.Faithful]
    (hF : letI := (segalDiagram_classes hA).monoidalCategory; Nonempty F.Monoidal) {a b : N}
    (p : ExactPairing a b) {x y : (A.obj (1 : ℕ)).Obj} (i : F.obj ⟨⟨x⟩⟩ ≅ a)
    (j : F.obj ⟨⟨y⟩⟩ ≅ b) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
      (FusionFieldTheory.segalDiagram_hoDiagram hA).monoidalCategory
    ∃ q : ExactPairing (hoCat.mk x) (hoCat.mk y),
      IsClassIn (hA := hA) (fun f => Nonempty (Arrow.mk (F.map (homMk f)) ≅
        Arrow.mk p.coevaluation')) q.coevaluation' ∧
      IsClassIn (hA := hA) (fun f => Nonempty (Arrow.mk (F.map (homMk f)) ≅
        Arrow.mk p.evaluation')) q.evaluation' := by
  obtain ⟨q, ⟨u, v, φ, k, l, h, e⟩, u', v', φ', k', l', h', e'⟩ :=
    exists_exactPairing_levelFunctor (classDiagramMap hA.2) (segalDiagram_classes hA)
      (FusionFieldTheory.segalDiagram_hoDiagram hA) F hF p i j
  exact ⟨q, isClassIn_of_classes hA φ k l h e, isClassIn_of_classes hA φ' k' l' h' e'⟩

end FieldTheoryResults
