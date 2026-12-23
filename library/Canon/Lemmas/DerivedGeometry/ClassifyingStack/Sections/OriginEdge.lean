import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Origin
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The resolution of the field is equivalent to the field

The map from the resolution of the field to the field and the map back from the ground ring are
inverse in the homotopy category of semifree algebras, and bound triangles whose long edges are
degenerate.

## Main definitions and results

* `DerivedGeometry.TrivialTorsors.resolvedToGround`: the map from the resolution;
* `DerivedGeometry.TrivialTorsors.exists_inverse_triangles`: the triangles.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.TrivialTorsors

variable (k : Type u) [Field k] [CharZero k]

/-- The map from the resolution of the field to the ground ring. -/
abbrev resolvedToGround : (resolvedGround k).1 ⟶ groundAlgebra k :=
  resolutionProj _ ≫ toGround

/-- The map from the resolution is bijective on homology. -/
theorem isHomologyBijective_resolvedToGround :
    IsHomologyBijective (resolvedToGround k) :=
  isHomologyBijective_of_surjective _
    (fun b => surjective_resolutionProj (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k))
      (fun _ hm _ ha => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha) b)
    fun a ha hda => resolutionProj_exists_primitive _ a ha hda

/-- The two maps bound triangles with degenerate long edges. -/
theorem exists_inverse_triangles :
    ∃ x y : (DGAlgebra k) _⦋2⦌,
      ((DGAlgebra k).δ 2 x =
          (algebraEdge (R := resolvedGround k) (S := groundSemifree k) (resolvedToGround k)).edge ∧
        (DGAlgebra k).δ 0 x =
          (algebraEdge (R := groundSemifree k) (S := resolvedGround k) (toResolvedGround k)).edge ∧
        (DGAlgebra k).δ 1 x = (DGAlgebra k).σ 0 (algebraVertex (resolvedGround k))) ∧
      ((DGAlgebra k).δ 2 y =
          (algebraEdge (R := groundSemifree k) (S := resolvedGround k) (toResolvedGround k)).edge ∧
        (DGAlgebra k).δ 0 y =
          (algebraEdge (R := resolvedGround k) (S := groundSemifree k) (resolvedToGround k)).edge ∧
        (DGAlgebra k).δ 1 y = (DGAlgebra k).σ 0 (algebraVertex (groundSemifree k))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := this
  let Q : (semifreeAlgebras k).Obj := resolvedGround k
  let G : (semifreeAlgebras k).Obj := groundSemifree k
  let φ : Q ⟶ G := homOfMap (X := Q) (Y := G) (resolvedToGround k)
  let ψ : G ⟶ Q := homOfMap (X := G) (Y := Q) (toResolvedGround k)
  have hψφ : classOfHom ψ ≫ classOfHom φ = 𝟙 _ := by
    rw [classOfHom_comp, show ψ ≫ φ = 𝟙 G from
      ((homOfMap_comp _ _).symm.trans (congrArg homOfMap (groundAlgebra_hom_ext _ (𝟙 G.1)))).trans
        homOfMap_id, classOfHom, edgeOfHom_id]
    exact HomotopyCategory.homMk_id _
  have hφ : IsIso (classOfHom φ) := (isInvertibleEdge_iff_isIso_class _).1
    (isHomologyBijective_resolvedToGround k).isInvertibleEdge
  have hφψ : classOfHom φ ≫ classOfHom ψ = 𝟙 _ := by
    rw [← cancel_mono (classOfHom φ), Category.assoc, hψφ, Category.comp_id, Category.id_comp]
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (edgeOfHom Q G φ) (edgeOfHom G Q ψ)
    (Edge.id _)).2 (hφψ.trans (HomotopyCategory.homMk_id _).symm)
  obtain ⟨d⟩ := (TwoCells.nonempty_compStruct_iff (edgeOfHom G Q ψ) (edgeOfHom Q G φ)
    (Edge.id _)).2 (hψφ.trans (HomotopyCategory.homMk_id _).symm)
  exact ⟨c.simplex, d.simplex, ⟨c.d₂, c.d₀, c.d₁⟩, d.d₂, d.d₀, d.d₁⟩

end DerivedGeometry.TrivialTorsors
