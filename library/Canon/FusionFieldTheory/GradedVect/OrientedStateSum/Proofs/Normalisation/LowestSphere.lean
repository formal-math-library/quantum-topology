/-
The lowest level of a tower is a sphere with the value of the unit.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LevelChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.HandleClause
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SphereLevel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.StandardTower
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.LevelSphere

/-!
# The lowest level of a tower

The lowest level of a tower is the oriented sphere, with or without holes above it.  So for the
theory of a selected fixed point the object of the chain of the height there is the unit, and as
a sphere has one class of bundles, all the vectors at that level are non-zero as soon as the one
of a constant colour is.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.exists_lowest_diffeomorph`: the sphere.
* `FusionFieldTheory.Handles.Tower.LevelChains.nonempty_lowest_iso`: **the lowest level is the
  unit.**
* `FusionFieldTheory.Handles.Tower.LevelChains.vec_lowest_ne_zero`: **its vectors do not
  vanish.**
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherBord Canon.Bordism TensorCat CobordismLow BordismB
  FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim
open Surface.StandardModel (carrier)
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower.LevelChains

open Stabilise

variable {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {M : SlabMargins σ lam c η} {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} (T : LevelChains φ φ' hΦ M)

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The surface of the lowest level is the oriented sphere. -/
theorem exists_lowest_diffeomorph :
    ∃ γ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (T.S 0).carrier,
      (ClosedOrientedManifold.sphere 2).orientation.Preserves (T.S 0).orientation γ := by
  have hr : range (T.Ψ 0) = {q | height g lam q = c 0} := by rw [T.range_eq, T.succ_eq]
  rcases g.eq_zero_or_pos with rfl | hg
  · refine Normalisation.exists_diffeomorph_sphere_of_range_eq (T.smooth 0) (T.injective 0)
      (T.mfderiv_injective 0) (hr.trans (Set.ext fun q => ?_))
    rw [mem_ofPred_eq, show c 0 = 0 from M.last]
    exact height_eq_zero_iff (fun j => j.elim0) q
  · exact M.sphere hg (T.smooth 0).continuous (T.injective 0) hr

section Unit

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hD₃ : IsSymmetricMonoidalComplete D} {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {f : TwoDim.planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {ptd : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G]
  {ω₀ : groupCohomology.mulCocycles₃ G kˣ} {E₀ : FinTensorCat.{0, 0, 1} k}
  {T₀ : FinTensorCat.Product (VecG.finTensorCat k ω₀) (VecG.finTensorCat k ω₀).mop E₀}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c₀ : FinBimodCat k (FinTensorCat.vect k) E₀} {x₀ : (A.obj (1 : ℕ)).Obj}
  [ContinuousSMul (Matrix.rotationGroup 3) Q'] {pr' : Q' → X'}

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- **The lowest level is the unit** in the looped target, for the theory of a selected fixed
point, read by any functor that takes the image of the identity to one object. -/
theorem nonempty_lowest_iso (hA : IsSymmetricMonoidalComplete A)
    (S₀ : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u f ptd ω₀ T₀ pp L h₁ h₂ c₀)
    (hcut : TwoDim.planeInclusion ≫ f = Functor.whiskerLeft forgetLast TwoDim.planeSlice ≫
      RotationSphere.forgetColour ≫ strictHom u)
    (hf : TwoDim.emptyPlane.ι ≫ f = toPoint TwoDim.emptyPlane.toDiagram ≫ ptd)
    (F : SelectedFixedPoint ι u ptd S₀.plane S₀.plane_restrict x₀)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
    (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
        ((targetFixedPoints ι).app (op ⦋0⦌) F.spatial))
    {C : Type*} [Category C] {one : C}
    (Λ : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤ C)
    (hΛ : Nonempty (Λ.obj ((loopedTarget P hP).obj
      (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) ≅ one)) :
    Nonempty ((hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
      (hoCat.mk (T.x (levelIndex g 0))) ≅ one) := by
  obtain ⟨γ, hγ⟩ := T.exists_lowest_diffeomorph
  obtain ⟨p, r, e', -, -, hp⟩ :=
    exists_isSurface hφ' (ClosedOrientedManifold.sphere 2).orientation
  obtain ⟨j⟩ := Normalisation.nonempty_loopedTarget_iso_of_preserves P hP
    (symmMonoidalFun.strictify Z) hφ' hp (T.surface 0) γ hγ
    (Normalisation.nonempty_loopedTarget_iso_sphere hP hA S₀ hcut hf F hφ' hZ hp)
  obtain ⟨i⟩ := hΛ
  have h0 : levelIndex g 0 = (0 : Fin (g + 1)).succ := Fin.ext (by simp [levelIndex])
  rw [h0]
  exact ⟨(hoCat.map _ ⋙ Λ).mapIso (T.sh 0).symm ≪≫ Λ.mapIso j.symm ≪≫ i⟩

end Unit

section Vectors

variable {D : NUpleSimplicialSpace.{0} 1} (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
  {G : Type} [Group G] [Finite G] {B : Type} [TopologicalSpace B]
  {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {one : C} (Λ : hoCat D ⥤ C)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
  (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
  (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
include hv in
/-- **The vectors of the lowest level do not vanish** when that of a constant colour does not. -/
theorem vec_lowest_ne_zero (b : B)
    (hb : v (colouredCell (T.p_faces 0) (fun _ => b) fun _ => continuousOn_const) ≠ 0)
    (K : BundleClass G (T.S (levelPlace g 0)).carrier) :
    T.vec Z Λ v W₀ hW₀ (levelPlace g 0) K ≠ 0 := by
  have h0 : levelPlace g 0 = 0 := Fin.ext (by simp [levelPlace])
  revert K
  rw [h0]
  intro K
  obtain ⟨P, hP⟩ := exists_surfaceVector_ne_zero hΦ Z (T.p_faces 0) (T.stabilise 0)
    (T.surface 0).hasUnitFaces (T.sh 0) Λ v hv W₀ hW₀
    (fun y => exists_chart_fin (S := (T.S 0).carrier) y) (T.injective_coords 0) (T.support_eq 0)
    b hb
  obtain ⟨γ, -⟩ := T.exists_lowest_diffeomorph
  let s : (T.S 0).carrier ≃ₜ carrier 0 :=
    γ.toHomeomorph.symm.trans (Homeomorph.setCongr Normalisation.carrier_zero_eq_sphere.symm)
  have := (subsingleton_bundleClass_carrier_zero (G := G)).2
  have hK : K = P := by
    rw [← classPullback_classPullback_symm s K, ← classPullback_classPullback_symm s P]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [hK]
  exact hP

end Vectors

end FusionFieldTheory.Handles.Tower.LevelChains
