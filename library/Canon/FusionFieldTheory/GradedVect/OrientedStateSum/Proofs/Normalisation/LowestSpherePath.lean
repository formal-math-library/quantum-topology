/-
The vector of the lowest level of a tower and that of the round sphere.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathHom
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.LowestSphere
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceMotion
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells

/-!
# The lowest level moved to the round sphere

The lowest level of a tower is diffeomorphic to the sphere, so a path of structured surfaces
moves the sphere of the plane to it.  So where vectors are natural along paths, the vector of the
lowest level at one colour is not zero as soon as that of the sphere of the plane is not; along
the path the sphere of the plane has the value of the unit with the lowest level.

## Main results

* `FusionFieldTheory.Normalisation.hasUnitFaces_of_gap`: a surface in the gap is closed.
* `FusionFieldTheory.Handles.Tower.LevelChains.colouredCell_lowest_ne_zero`: **the lowest level
  at one colour.**
-/

open CategoryTheory Simplicial Opposite Bundle Set Module HigherBord CobordismLow BordismB
  FiniteGauge
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- A planar surface with its points in the gap of its intervals is a closed cell. -/
theorem Normalisation.hasUnitFaces_of_gap
    {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌}
    {S : Type} {e : S → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hI : ∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (e x).2 i ∧
      (e x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (fun x =>
      Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)))) :
    closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p := by
  refine hasUnitFaces_of_avoids (k := 2) (m := 0) fun y hy i _ j => ?_
  rw [hsupp] at hy
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨hb, ha⟩ := hI x i
  fin_cases i <;>
  · fin_cases j
    · exact Or.inr hb.le
    · exact Or.inl ha.le

/-- Where a morphism of cells carries the vector of one coloured surface to that of another, the
second cell has non-zero vector if the first has. -/
theorem colouredCell_ne_zero_of_comp {B : Type} [TopologicalSpace B] {m : ℕ}
    {D : NUpleSimplicialSpace.{0} (m + 1)}
    (g : (closedCells 2 (n := 0) (planar E)).obj (op (zeroIndex 0)) ⟶
      D.obj (op (zeroIndex (m + 1))))
    {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {one : C} (Λ : hoCat D ⥤ C)
    (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B g).app (op ⦋0⦌) c)))
    {p p' : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌}
    {hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p}
    {hp' : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p'}
    {K K' : TotalInf 2 0 → B}
    {hK : ∀ β, ContinuousOn K (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β))}
    {hK' : ∀ β, ContinuousOn K' (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p'.1.2 β))}
    (hb : v (colouredCell hp K hK) ≠ 0)
    {f : hoCat.mk (g.app (op ⦋0⦌)
        (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp)) ⟶
      hoCat.mk (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p' hp'))}
    [IsIso f] (key : colouredVector g Λ v hp K hK ≫ Λ.map f = colouredVector g Λ v hp' K' hK') :
    v (colouredCell hp' K' hK') ≠ 0 := by
  unfold colouredVector at key
  intro h
  rw [h, Limits.zero_comp] at key
  exact hb (Limits.zero_of_comp_mono _ (Limits.zero_of_comp_mono _ key))

namespace Handles.Tower.LevelChains

open Stabilise

variable {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {M : SlabMargins σ lam c η} {X' Q Q' : Type} [TopologicalSpace X']
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} (T : LevelChains φ φ' hΦ M)
  {D : NUpleSimplicialSpace.{0} 1} (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
  {B : Type} [TopologicalSpace B]
  {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {one : C} (Λ : hoCat D ⥤ C)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)

include hv in
omit [TopologicalSpace Q'] [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **The lowest level at one colour has non-zero vector** when its object is the unit and the
sphere of the plane at that colour has, once its object is the unit. -/
theorem colouredCell_lowest_ne_zero
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌}
    {g₀ : (ClosedOrientedManifold.sphere 2).carrier → X}
    {A₀ : ∀ x, ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g₀ x)}
    (hI : ∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (Normalisation.sphereEmbedding x).2 i ∧
      (Normalisation.sphereEmbedding x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (fun x =>
      Total.toInf ((Normalisation.sphereEmbedding x).1, (Normalisation.sphereEmbedding x).2,
        ExtSimplex.vertex (0 : Fin 1))))
    (hg₀ : Continuous g₀)
    (hA₀ : Continuous (fun z : (ClosedOrientedManifold.sphere 2).carrier ×
        ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g₀ z.1) (A₀ z.1 z.2)))
    (hpos₀ : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)),
      b.orientation = (ClosedOrientedManifold.sphere 2).orientation.toFun x →
      ∃ y : PositiveFrame φ, ∀ i, (⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
        Normalisation.sphereEmbedding x (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩)
    (hmem₀ : ∀ x w, ((Total.toInf ((Normalisation.sphereEmbedding x).1,
        (Normalisation.sphereEmbedding x).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd 2 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
          Normalisation.sphereEmbedding x w)),
      (⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
        Normalisation.sphereEmbedding x w)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0)
    (hone : Nonempty ((hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.x (levelIndex g 0))) ≅ one)) (b : B)
    (hb : Nonempty (Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌)
        (colouredCell (Normalisation.hasUnitFaces_of_gap hI hsupp) (fun _ => b)
          fun _ => continuousOn_const))) ≅ one) →
      v (colouredCell (Normalisation.hasUnitFaces_of_gap hI hsupp) (fun _ => b)
        fun _ => continuousOn_const) ≠ 0) :
    v (colouredCell (T.p_faces 0) (fun _ => b) fun _ => continuousOn_const) ≠ 0 := by
  obtain ⟨γ, hγ⟩ := T.exists_lowest_diffeomorph
  obtain ⟨γA, AA, hγA, hAA, hposA, hmemA⟩ := T.structured 0
  have hinjP : Function.Injective planeCoords :=
    Function.LeftInverse.injective spaceCoords_planeCoords
  have hdS : ∀ z, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
      (fun z => planeCoords (T.Ψ 0 z)) z) := fun z => by
    rw [show (fun z => planeCoords (T.Ψ 0 z)) = planeCoords ∘ T.Ψ 0 from rfl,
      mfderiv_comp z planeCoords.mdifferentiableAt ((T.smooth 0).mdifferentiable (by simp) z),
      planeCoords.mfderiv_eq]
    exact hinjP.comp (T.mfderiv_injective 0 z)
  obtain ⟨σ, R, H, gH, AH, hσ, hσ₀, hσ₁, -, -, -, -, -, -, -, -, -, -, -, -, Φ₁, hinj, hrange,
      htime, -, -⟩ :=
    exists_surfaceMotion hφ Normalisation.contMDiff_sphereEmbedding
      Normalisation.injective_sphereEmbedding Normalisation.injective_mfderiv_sphereEmbedding
      (planeCoords.contMDiff.comp (T.smooth 0)) (hinjP.comp (T.injective 0)) hdS
      (p := p) (p' := T.p 0) hI (T.between 0) hsupp (T.support 0) hg₀ A₀ hA₀ hpos₀ hmem₀
      hγA AA hAA hposA hmemA γ hγ
  have e₀ := intervalVertex_comp_familyLift_comp (stabilisedObj hΦ Z) (Normalisation.hasUnitFaces_of_gap hI hsupp) σ hσ 0 hσ₀
  have e₁ := intervalVertex_comp_familyLift_comp (stabilisedObj hΦ Z) (T.p_faces 0) σ hσ 1 hσ₁
  have key := colouredVector_comp_pathHom (stabilisedObj hΦ Z) Λ v hv (Normalisation.hasUnitFaces_of_gap hI hsupp) (T.p_faces 0) σ hσ hσ₀ hσ₁ Φ₁ hinj hrange
    htime
    (hC₀ := fun β => (continuousOn_const : ContinuousOn (fun _ : TotalInf 2 0 => b)
      (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β))))
    (hC₁ := fun β => (continuousOn_const : ContinuousOn (fun _ : TotalInf 2 0 => b)
      (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p 0).1.2 β))))
    (ContinuousMap.const _ b) (ContinuousMap.const _ b)
    (fun _ => rfl) (fun _ => rfl) (ContinuousMap.Homotopic.refl _) e₀ e₁
  have := isIso_pathHom _ e₀ e₁
  have h0 : levelIndex g 0 = (0 : Fin (g + 1)).succ := Fin.ext (by simp [levelIndex])
  rw [h0] at hone
  obtain ⟨i⟩ := hone
  refine colouredCell_ne_zero_of_comp (stabilisedObj hΦ Z) Λ v (hb ⟨?_⟩) key
  exact Λ.mapIso (eqToIso (congrArg hoCat.mk
    (colourlessObj_app_colouredCell (stabilisedObj hΦ Z) _ _ _)) ≪≫ asIso (pathHom _ e₀ e₁) ≪≫
    eqToIso (congrArg hoCat.mk (stabilisedObj_app_ofCell hΦ Z (T.p_faces 0) (T.stabilise 0)
      (T.surface 0).hasUnitFaces))) ≪≫ (hoCat.map Z ⋙ Λ).mapIso (T.sh 0) ≪≫ i

end Handles.Tower.LevelChains

end FusionFieldTheory
