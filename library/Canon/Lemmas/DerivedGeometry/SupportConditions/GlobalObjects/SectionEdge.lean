import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Correcting the edge of a section

Let `h` be a homotopy from `s ≫ p` to the identity.  Edges `a : x ⟶ p v` and `e : v ⟶ s x` whose
composite with `h` is invertible become compatible after moving `e` by an automorphism of `x`.

## Main results

* `InfinityCat.exists_section_correction`: the corrected edge.
* `InfinityCat.isIso_homMk_of_map_leftFibration`: invertibility is read in the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated.HomotopyCategory (homMk)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace InfinityCat

/-- In a left fibration a class is invertible when its image in the base is. -/
theorem isIso_homMk_of_map_leftFibration {X B : SSet.{u}} [Quasicategory X] [Quasicategory B]
    {q : X ⟶ B} (hq : leftFibrations q) {x y : X _⦋0⦌} (e : Edge x y)
    [IsIso (homMk (e.map q).toTruncated)] : IsIso (homMk e.toTruncated) :=
  (CoreKan.isInvertibleEdge_iff_isIso e).1 ((isInvertibleEdge_iff_edge e).2
    (hq.isInvertibleEdge_of_map ((isInvertibleEdge_iff_edge (e.map q)).1
      ((CoreKan.isInvertibleEdge_iff_isIso (e.map q)).2 inferInstance))))

variable {X V : SSet.{u}} [Quasicategory X] [Quasicategory V]

/-- **Correcting an edge to a section.**  If the composite of `a`, the image of `e` and the
component of `h` is invertible, moving `e` by an automorphism makes it trivial. -/
theorem exists_section_correction (s : X ⟶ V) (p : V ⟶ X) (h : X ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ h = s ≫ p) (h₁ : ι₁ ≫ h = 𝟙 X) {x : X _⦋0⦌} {v : V _⦋0⦌}
    (a : Edge x (p.app _ v)) (e : Edge v (s.app _ x))
    [hα : IsIso (homMk a.toTruncated ≫ homMk (e.map p).toTruncated ≫
      homMk (MapEdge.component h h₀ h₁ x).toTruncated)] :
    ∃ (r : Edge x x) (e' : Edge v (s.app _ x)), IsIso (homMk r.toTruncated) ∧
      homMk e'.toTruncated = homMk e.toTruncated ≫ homMk (r.map s).toTruncated ∧
      homMk a.toTruncated ≫ homMk (e'.map p).toTruncated ≫
        homMk (MapEdge.component h h₀ h₁ x).toTruncated = 𝟙 _ := by
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq (inv (homMk a.toTruncated ≫
    homMk (e.map p).toTruncated ≫ homMk (MapEdge.component h h₀ h₁ x).toTruncated))
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq
    (homMk e.toTruncated ≫ homMk (r.map s).toTruncated)
  refine ⟨r, e', (congrArg IsIso hr).mpr (@IsIso.inv_isIso _ _ _ _ _ hα), he', ?_⟩
  have he'' : homMk (e'.map p).toTruncated =
      homMk (e.map p).toTruncated ≫ homMk (r.map (s ≫ p)).toTruncated :=
    (congrArg (mapHomotopyCategory ((SSet.truncation 2).map p)).map he').trans
      (Functor.map_comp _ _ _)
  have sq : homMk (MapEdge.component h h₀ h₁ x).toTruncated ≫ homMk r.toTruncated =
      homMk (r.map (s ≫ p)).toTruncated ≫ homMk (MapEdge.component h h₀ h₁ x).toTruncated :=
    homMk_component_square h h₀ h₁ r
  have key := IsIso.hom_inv_id (homMk a.toTruncated ≫ homMk (e.map p).toTruncated ≫
    homMk (MapEdge.component h h₀ h₁ x).toTruncated)
  rw [← hr] at key
  refine Eq.trans ?_ key
  simp only [Category.assoc]
  refine congrArg (homMk a.toTruncated ≫ ·) ?_
  refine (congrArg (· ≫ _) he'').trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (homMk (e.map p).toTruncated ≫ ·) sq.symm

end InfinityCat
