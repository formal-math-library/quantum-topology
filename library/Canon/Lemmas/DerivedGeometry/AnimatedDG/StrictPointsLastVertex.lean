import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsRestriction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsVertex
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Strict families on a simplex are those at its last vertex

Over a `ℚ`-algebra the last vertex of `Δⁿ` is reached from `Δⁿ` by faces `0`, and restriction to
such a face is a trivial Kan fibration, so restriction of strict families from `Δⁿ` to the last
vertex is a trivial Kan fibration and an equivalence.

* `DerivedGeometry.rlp_I_strictPointsRestrict_lastVertex`: the lifting property.
* `DerivedGeometry.isHomotopyEquivalence_strictPointsRestrict_lastVertex`,
  `DerivedGeometry.isWeakEquivalence_strictPointsRestrict_lastVertex`: the equivalence.
-/

universe u

open CategoryTheory Opposite Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S : CommDGAlgCat.{u} k} {n : ℕ}

/-- Restriction along the face `0` is a trivial Kan fibration. -/
theorem rlp_I_strictPointsRestrict_δ
    (p : (Δ[n + 1] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k)) :
    I.rlp (strictPointsRestrict (p := p) (S := S)
      (SSet.stdSimplex.δ.{u} (0 : Fin (n + 2)))) := by
  have := isIso_strictPointsRestrict
    (p := (SSet.stdSimplex.face.{u} ({0}ᶜ : Finset (Fin (n + 2)))).ι ≫ p) (S := S)
    (SSet.stdSimplex.faceSingletonComplIso.{u} (0 : Fin (n + 2))).hom
  show I.rlp (strictPointsRestrict (p := p) (S := S)
    (SSet.stdSimplex.face.{u} ({0}ᶜ : Finset (Fin (n + 2)))).ι ≫
      strictPointsRestrict (p := (SSet.stdSimplex.face.{u} ({0}ᶜ : Finset (Fin (n + 2)))).ι ≫ p)
        (S := S) (SSet.stdSimplex.faceSingletonComplIso.{u} (0 : Fin (n + 2))).hom)
  exact MorphismProperty.comp_mem _ _ _ (rlp_I_strictPointsRestrict_face p S)
    (MorphismProperty.of_isIso _ _)

/-- **Restriction of strict families from `Δⁿ` to its last vertex is a trivial Kan fibration.** -/
theorem rlp_I_strictPointsRestrict_lastVertex
    (p : (Δ[n] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k)) :
    I.rlp (strictPointsRestrict (p := p) (S := S)
      (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))) := by
  induction n with
  | zero =>
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun x => Subsingleton.elim (α := Fin 1) _ _))
    have : IsIso (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0))) := by
      have e : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0)) = 𝟙 _ :=
        (congrArg SSet.stdSimplex.{u}.map h).trans (SSet.stdSimplex.{u}.map_id _)
      rw [e]
      infer_instance
    have := isIso_strictPointsRestrict (p := p) (S := S)
      (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0)))
    exact MorphismProperty.of_isIso _ _
  | succ n ih =>
    have h : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)) =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n) ≫ SimplexCategory.δ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.succ_last n |>.symm))
    rw [(congrArg SSet.stdSimplex.{u}.map h).trans (SSet.stdSimplex.{u}.map_comp _ _)]
    show I.rlp (strictPointsRestrict (p := p) (S := S) (SSet.stdSimplex.δ.{u} (0 : Fin (n + 2))) ≫
      strictPointsRestrict (p := SSet.stdSimplex.δ.{u} (0 : Fin (n + 2)) ≫ p) (S := S)
        (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))))
    exact MorphismProperty.comp_mem _ _ _ (rlp_I_strictPointsRestrict_δ p) (ih _)

/-- Restriction of strict families from `Δⁿ` to its last vertex is a homotopy equivalence. -/
theorem isHomotopyEquivalence_strictPointsRestrict_lastVertex
    (p : (Δ[n] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k)) :
    InfinityCat.IsHomotopyEquivalence (strictPointsRestrict (p := p) (S := S)
      (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))) :=
  InfinityCat.isHomotopyEquivalence_of_hasLiftingProperty_boundary _ fun m =>
    rlp_I_strictPointsRestrict_lastVertex p _ (boundary_ι_mem_I m)

/-- Restriction of strict families from `Δⁿ` to its last vertex is a weak equivalence. -/
theorem isWeakEquivalence_strictPointsRestrict_lastVertex
    (p : (Δ[n] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k)) :
    HigherCat.IsWeakEquivalence (strictPointsRestrict (p := p) (S := S)
      (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))) :=
  (isHomotopyEquivalence_strictPointsRestrict_lastVertex p).isWeakEquivalence

end DerivedGeometry
