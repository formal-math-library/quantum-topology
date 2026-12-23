/-
The scalars of the theory of a selected point from the slabs of the steps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.HandleSlabs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LoopedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.LowestSphere

/-!
# The scalars of a selected point from its slabs

For the theory of a selected fixed point, read in the looped target, the sphere, the sphere
beside its reverse and the lowest level of every tower are the identity of vector spaces.  So if
the vectors of coloured surfaces are natural along paths and not zero at a sphere of constant
colour, and the steps of the towers are cut along slabs, the theory has at every closed oriented
manifold the scalar of the gauge theory.

## Main results

* `FusionFieldTheory.nonempty_seamSphere_iso`: the two spheres at seams are the unit.
* `FusionFieldTheory.isScalarValue_partitionFunction_of_slabs`: **the scalars from the slabs.**
-/

open CategoryTheory Module Simplicial Opposite Bundle Set HigherBord Canon.Bordism TensorCat
  CobordismLow BordismB FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 MonoidalCategory
open TensorCat.FinBimodCat (regular)
open TensorCat.FinTensorCat (vect)
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim
open FusionFieldTheory.Handles.Tower (halfWidth levelPlace SlabMargins LevelChains)
open Surface.StandardModel (carrier radius)
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

open Stabilise

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {e₀ : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e₀)
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hD₃ : IsSymmetricMonoidalComplete D} {ι : D ⟶ A}
  {u₁ : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {f : TwoDim.planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {ptd : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G]
  {ω₀ : groupCohomology.mulCocycles₃ G kˣ} {E₀ : FinTensorCat.{0, 0, 1} k}
  {T₀ : FinTensorCat.Product (VecG.finTensorCat k ω₀) (VecG.finTensorCat k ω₀).mop E₀}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L₀ 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L₀ 1 2}
  {c₀ : FinBimodCat k (vect k) E₀} {x₀ : (A.obj (1 : ℕ)).Obj}
  {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] [ContinuousSMul (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E} {pr' : Q' → X'}
  {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hA : IsSymmetricMonoidalComplete A)
  (S₀ : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u₁ f ptd ω₀ T₀ pp L₀ h₁ h₂ c₀)
  (hcut : TwoDim.planeInclusion ≫ f = Functor.whiskerLeft forgetLast TwoDim.planeSlice ≫
    RotationSphere.forgetColour ≫ strictHom u₁)
  (hf : TwoDim.emptyPlane.ι ≫ f = toPoint TwoDim.emptyPlane.toDiagram ≫ ptd)
  (F : SelectedFixedPoint ι u₁ ptd S₀.plane S₀.plane_restrict x₀)
  (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
  {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
  (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
    PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
      ((targetFixedPoints ι).app (op ⦋0⦌) F.spatial))
  (Λ : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
    (regular (vect k) ⟶ regular (vect k)))
  (hΛ : Nonempty (Λ.obj ((loopedTarget P hP).obj (𝟙 (regular (vect k)))) ≅ 𝟙 (regular (vect k))))

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
include hA S₀ hcut hf hZ hΛ in
/-- The sphere, and the sphere beside its reverse, go to the identity. -/
theorem nonempty_seamSphere_iso
    {p q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌} {r s : ℕ}
    {e : (ClosedOrientedManifold.sphere 2).carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
    {e' : (ClosedOrientedManifold.sphere 2 ⊗ (ClosedOrientedManifold.sphere 2).reverse).carrier →
      (Fin s → ℝ) × (Fin 2 → ℝ)}
    (hp : IsSurface φ' p (ClosedOrientedManifold.sphere 2).orientation e)
    (hq : IsSurface φ' q
      (ClosedOrientedManifold.sphere 2 ⊗ (ClosedOrientedManifold.sphere 2).reverse).orientation
      e') :
    Nonempty ((hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
        (hoCat.mk (surfaceObj p hp.hasUnitFaces)) ≅ 𝟙 (regular (vect k))) ∧
      Nonempty ((hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
        (hoCat.mk (surfaceObj q hq.hasUnitFaces)) ≅ 𝟙 (regular (vect k))) := by
  have hs := Normalisation.nonempty_loopedTarget_iso_sphere hP hA S₀ hcut hf F hφ' hZ hp
  obtain ⟨i⟩ := hΛ
  exact ⟨hs.map fun j => Λ.mapIso j.symm ≪≫ i,
    (Normalisation.nonempty_loopedTarget_iso_spherePair P hP _ hφ' hp hq hs).map
      fun j => Λ.mapIso j.symm ≪≫ i⟩

include hA S₀ hcut hf hZ hΛ in
/-- **The scalars from the slabs.** See the module's doc. -/
theorem isScalarValue_partitionFunction_of_slabs [Fintype G] [Λ.IsEquivalence]
    (i : ∀ d, (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
      (hoCat.mk (unitObject (oriented E') d)) ≅ 𝟙 (regular (vect k)))
    (hi : ∀ {d d'} (p₁ : (((oriented E').obj (1 : ℕ)).obj
        (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
      (q : (((oriented E').obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌)
      (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q) (hs) (ht) (z : k), p₁ ≍ q →
      (P.IsScalarValue Z p₁ z ↔
        (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
            (loopedHom (x := unitObject (oriented E') d) (y := unitObject (oriented E') d')
              q h hs ht) ≫ (i d').hom =
          (i d).hom ≫ TCPresentation.IsScalarValue.scalar (regular (vect k)) z))
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    {B : Type} [TopologicalSpace B]
    (v : ∀ c, 𝟙 (regular (vect k)) ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ
      (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)))).app (op ⦋0⦌) c)))
    (hv : IsPathNatural B
      (stabilisedObj hΦ (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z))) Λ v)
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    {b₀ : B} (e₁ : W₀.proj ⁻¹' {b₀}) (ℓ : G → Path b₀ b₀)
    (hℓ : ∀ g, W₀.holonomy e₁
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ g))) = g)
    (hconst : ∀ {g : ℕ} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M),
      v (colouredCell (T.p_faces 0) (fun _ => b₀) fun _ => continuousOn_const) ≠ 0)
    (hsnoc : ∀ {g : ℕ} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M)
      (_ : T.ε ≤ halfWidth g / 2)
      (ha : 0 < halfWidth g / 2) (har : halfWidth g / 2 < radius g), ∀ j < g,
        T.IsSnocCut (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) Λ v W₀ hW₀ ℓ ha har j)
    (hinit : ∀ {g : ℕ} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M)
      (_ : T.ε ≤ halfWidth g / 2)
      (ha : 0 < halfWidth g / 2) (har : halfWidth g / 2 < radius g), ∀ j < g,
        T.IsInitCut (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) Λ v W₀ hW₀ ℓ ha har j)
    (hslab : ∀ {g : ℕ} (i₀ last : Fin g), (last : ℕ) + 1 = g → ∀ {lam : Fin g → ℝ}
      {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins (Equiv.swap i₀ last) lam c η}
      (T : LevelChains φ φ' hΦ M) (σ₀ : (T.S (levelPlace g g)).carrier ≃ₜ carrier g),
      T.ε ≤ halfWidth g / 2 → (∀ q, (σ₀ q : EuclideanSpace ℝ (Fin 3)) = T.Ψ _ q) →
      ∀ hi : |-halfWidth g| ≤ radius g,
        T.IsKillCut (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) Λ v W₀ hW₀ σ₀ i₀ hi)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (q : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌)
    (hq : PBordStrGamma.IsClosedOrientedManifold pr' φ' q M o) :
    P.IsScalarValue Z q ((FiniteGauge.partitionFunction G M : ℚ) : k) := by
  obtain ⟨r, eL, p, gL, AL, m, τ, h, hm, lower, upper, hlower, hupper⟩ :=
    exists_surfaceCuts hφ hφ' hΦ hframe
  obtain ⟨hs, hpair⟩ := nonempty_seamSphere_iso hP hA S₀ hcut hf F hφ' hZ Λ hΛ
    (h (ClosedOrientedManifold.sphere 2)).2.2.2.2.1.2.2
    (h (ClosedOrientedManifold.sphere 2 ⊗
      (ClosedOrientedManifold.sphere 2).reverse)).2.2.2.2.1.2.2
  refine isScalarValue_partitionFunction_of_cuts P hP Z Λ i hi G hφ' h hm lower hlower upper
    hupper hs hpair (fun g L W ⟨N, H, j, hH, hj⟩ => ?_) M o q hq
  exact exists_handleVectors_of_slabs hφ hφ' hΦ hframe
    (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) Λ i v hv W₀ hW₀ e₁ ℓ hℓ h hm lower
    hlower upper hupper hH hj
    (fun {_ _ _ _} T => ⟨T.nonempty_lowest_iso hP hA S₀ hcut hf F hφ' hZ Λ hΛ,
      T.vec_lowest_ne_zero _ Λ v hv W₀ hW₀ b₀ (hconst T)⟩)
    (fun {_ _ _ _} T => hsnoc T) (fun {_ _ _ _} T => hinit T)
    fun i₀ last hl {_ _ _ _} T => hslab i₀ last hl T

end FusionFieldTheory
