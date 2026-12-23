import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.HigherCat.Nerve

/-!
# Infinitely many copies of the point

The derived prestack of countably many copies of the point.  Every point of it lies in one copy,
and edges of points stay in their copy, so no finite family of points meets all copies.

## Main definitions and results

* `DerivedGeometry.CopiesOfPoint.copies`: the prestack, with its points `copyPoint`;
* `DerivedGeometry.CopiesOfPoint.copyOf_eq`: an edge stays in one copy.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace DerivedGeometry.CopiesOfPoint

variable (k : Type u) [CommRing k]

/-- Discretely many copies of the base. -/
abbrev copiesSpace : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1} ℕ)) ⊗ animatedAlgebras k

/-- Infinitely many copies of the point. -/
def copies : Prestack k :=
  ⟨Over.mk (snd (nerve (Discrete (ULift.{u + 1} ℕ))) (animatedAlgebras k) :
    copiesSpace k ⟶ _), by
    let : Groupoid (Discrete (ULift.{u + 1} ℕ)) := Groupoid.ofIsGroupoid
    have := HigherCat.kanComplex_nerve_of_groupoid (Discrete (ULift.{u + 1} ℕ))
    intro _ _ _ ⟨i, hi⟩
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (f ≫ fst _ _)
    exact ⟨⟨{ l := lift τ g
              fac_left := CartesianMonoidalCategory.hom_ext _ _
                (by rw [Category.assoc, lift_fst]; exact hτ.symm)
                (by rw [Category.assoc, lift_snd]; exact sq.w.symm)
              fac_right := lift_snd _ _ }⟩⟩⟩

/-- The copy in which a point lies. -/
def copyOf (x : (copiesSpace k) _⦋0⦌) : ℕ :=
  (nerveEquiv x.1).as.down

variable {k}

/-- An edge of copies stays in one copy. -/
theorem copyOf_eq {x y : (copiesSpace k) _⦋0⦌} (e : Edge x y) : copyOf k x = copyOf k y :=
  congrArg ULift.down (Discrete.eq_of_hom (nerve.homEquiv
    (e.map (fst (nerve (Discrete (ULift.{u + 1} ℕ))) (animatedAlgebras k)))))

/-- The point of a copy over an animated algebra. -/
def copyPoint (N : ℕ) (A : (animatedAlgebras k) _⦋0⦌) : (copies k).points _⦋0⦌ :=
  show (copiesSpace k) _⦋0⦌ from (nerveEquiv.symm (Discrete.mk (ULift.up N)), A)

/-- The copy of the point of a copy. -/
theorem copyOf_copyPoint (N : ℕ) (A : (animatedAlgebras k) _⦋0⦌) :
    copyOf k (copyPoint N A) = N :=
  congrArg (fun a : Discrete (ULift.{u + 1} ℕ) => a.as.down) (nerveEquiv.apply_symm_apply _)

end DerivedGeometry.CopiesOfPoint
