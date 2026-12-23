import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumPoint
import Canon.Lemmas.DefectTQFT.TrivialRT.TetrahedronSphere

/-!
# The point labels of a spherical category exist

The sphere of the points is a sphere of the defect data, and for either sign the prescribed
element is the element of a point label.

## Main results

* `DefectTQFT.DatumSphere.exists_pointLabel`: the point labels of given roots.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u v₁ u₁

namespace DefectTQFT

namespace DatumSphere

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} (S : Fin n → C) (ψ : Fin n → kˣ) (φ : kˣ)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The sphere of the points is a sphere of the defect data. -/
theorem isDefectSphere_datumSphere :
    StratifiedComplex.IsDefectSphere (higherAdjacency k) (i := 0) (datumSphere S ψ φ) := by
  have hreg : (fun i : ℕ => (ULift.up (if h : i < (sphericalLine S ψ φ).size then
      ((sphericalLine S ψ φ).sheet ⟨i, h⟩).after else (sphericalLine S ψ φ).bulk) :
      ULift.{u + 1} kˣ)) = fun _ => ULift.up φ := funext fun i => by
    split_ifs <;> simp [sphericalLine, sphericalSurface, Sheet.after]
  have h₁ : ∀ x, higherAdjacency k 2 x (1 : ℤˣ) = .mk (surfaceSphere x) := fun x => by
    simp only [higherAdjacency, trivialRTAdjacency, if_pos]
  have h₂ : ∀ x, higherAdjacency k 2 x (-1 : ℤˣ) = .mk (surfaceSphere x).reverse := fun x => by
    simp only [higherAdjacency, trivialRTAdjacency]
    exact if_neg (by decide)
  have h₃ : ∀ x, higherAdjacency k 1 x (1 : ℤˣ) =
      .mk (LineMultimodule.lineSphere x).reverse := fun x => by
    simp only [higherAdjacency, trivialRTAdjacency, if_pos]
  have h₄ : ∀ x, higherAdjacency k 1 x (-1 : ℤˣ) = (higherAdjacency k 1 x 1).reverse :=
    (eulerRTData k).adjacency_neg 1
  have h₅ : higherAdjacency k 1 (sphericalLine S ψ φ) 1 = .mk (circleSphere
      (L := trivialRTLabels k PEmpty.{u + 2}) (fun i : Fin 3 => (sphericalSurface ψ φ,
        if i = 0 then 1 else -1)) fun _ => ULift.up φ) := by
    refine (h₃ _).trans (Eq.trans ?_ (TetrahedronModel.class_turnedCircle
      (L := trivialRTLabels k PEmpty.{u + 2}) _ _ (sphericalLine S ψ φ)))
    unfold LineMultimodule.lineSphere
    erw [hreg]
    rfl
  refine isDefectSphere_tetrahedronSphere (L := trivialRTLabels k PEmpty.{u + 2}) _ _ _ _
    (h₁ _) (h₂ _) h₅ ((h₄ _).trans (congrArg StratifiedComplex.Class.reverse h₅))

variable {S} (hS : ∀ i, IsSimpleObject k (S i))

/-- For either sign there is a point label with the element of the datum. -/
theorem exists_pointLabel (ε : ℤˣ) : ∃ x : PointLabel k, IsSphericalPointLabel S hS ψ φ ε x := by
  classical
  refine ⟨{
    sphere := datumSphere S ψ φ
    isDefectSphere := isDefectSphere_datumSphere S ψ φ
    exists_joined_point := exists_joined_point S ψ φ
    marking := fun p => (exists_marking S ψ φ p).choose
    element := fun δ y => if δ = ε then datumElement hS ε y else 0
    isBalanced := fun δ => ?_
    isInvariant := fun δ => isSphereInvariant_of_marking _
      (fun p => (exists_marking S ψ φ p).choose_spec) δ _ }, rfl,
    fun p t => (exists_marking S ψ φ p).choose_spec t,
    funext fun y => if_neg fun h => ?_, fun y => (if_pos rfl).trans rfl⟩
  · by_cases h : δ = ε
    · subst h
      simp only [if_true]
      exact isBalanced_datumElement hS _ (fun p => (exists_marking S ψ φ p).choose_spec) δ
    · simp only [if_neg h]
      intro p q t t' _ _ b _ y
      simp [actAt]
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> exact absurd h (by decide)

end DatumSphere

end DefectTQFT

end
