import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.DerivedGeometry.ModuleComponents

/-!
# Ranks of free modules

The free module of rank zero over an animated algebra is the zero module, and the space of the free
module of rank `m + n` is the product of those of the free modules of ranks `m` and `n`.

## Main results

* `DerivedGeometry.animatedModules.isZeroVertex_free_zero`.
* `DerivedGeometry.animatedModules.exists_isHomotopyEquivalence_free_add`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MvPolynomial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Adjoining no coordinates forgets the module of a pair. -/
theorem PolynomialModuleCat.coordinates_zero : coordinates k 0 = Cotangent.algebraPart k :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun P Q f => heq_of_eq <| by
    refine coordinateHom_ext (m := 0) (P := P) (f := coordinateHom f) (g := f.algebraMap)
      (fun x => ?_) fun _ l => l.elim0
    rw [coordinateHom_rename]
    refine (rename_id_apply _).trans (congrArg f.algebraMap (rename_id_apply _).symm)

namespace animatedModules

open PolynomialModuleCat

variable (B : (animatedAlgebras k) _⦋0⦌)

/-- The free module of rank zero is the zero module. -/
theorem free_zero : free 0 B = (Cotangent.zeroObject B).1 := by
  have e : (free 0 B).1 = ((MonoidalClosed.pre (opIndexMap (Cotangent.algebraPart k))).app
      SSet.infinityCategoryOfSpaces.{u}).app _ B.1 := by
    rw [← coordinates_zero]
    rfl
  exact Subtype.ext (e.trans (Cotangent.modulesOverInclusion_zeroObject B).symm)

/-- The free module of rank zero is a zero object among the modules over an animated algebra. -/
theorem isZeroVertex_free_zero (h) :
    SSet.IsZeroVertex (modulesOver B : SSet.{u + 1}) ⟨free 0 B, h⟩ := by
  have e : (⟨free 0 B, h⟩ : (modulesOver B : SSet.{u + 1}) _⦋0⦌) = Cotangent.zeroObject B :=
    Subtype.ext (free_zero B)
  rw [e]
  exact Cotangent.isZeroVertex_zeroObject B

/-- The space of the free module of rank `m + n` is the product of those of the free modules of
ranks `m` and `n`. -/
theorem exists_isHomotopyEquivalence_free_add (m n : ℕ) :
    ∃ h : spaceAt (SSet.homOfVertex (free (m + n) B).1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) ⟶
      spaceAt (SSet.homOfVertex (free m B).1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) ⊗
        spaceAt (SSet.homOfVertex (free n B).1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k),
      InfinityCat.IsHomotopyEquivalence h := by
  have hB := ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 B.2).2
    (coordinateAlgebra m ⟨⟨0⟩, 1⟩) (coordinateAlgebra n ⟨⟨0⟩, 1⟩)
  have e : coordinateAlgebra (m + n) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) =
      (coordinateAlgebra m ⟨⟨0⟩, 1⟩).sum (coordinateAlgebra n ⟨⟨0⟩, 1⟩) :=
    congrArg PolynomialAlgebraCat.mk (show 0 + 1 * (m + n) = 0 + 1 * m + (0 + 1 * n) by omega)
  rw [spaceAt_free, spaceAt_free, spaceAt_free, e]
  exact ⟨_, hB⟩

end animatedModules

end DerivedGeometry
