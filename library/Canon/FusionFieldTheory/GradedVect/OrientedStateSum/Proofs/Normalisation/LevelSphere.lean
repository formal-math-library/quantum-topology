/-
The standard surface of genus zero as the unit of the looped target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereObject
import Canon.Lemmas.Bordism.SphereReflection
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Surface.StandardModel

/-!
# The standard sphere is the unit

The standard surface of genus zero is the unit sphere of space.  So a closed oriented surface
immersed bijectively onto it is the oriented sphere up to a diffeomorphism which preserves the
orientations, and the bimodule functor of every such surface is the identity of `Vect`.

## Main results

* `FusionFieldTheory.Normalisation.exists_diffeomorph_sphere_of_range_eq`: **the sphere.**
* `FusionFieldTheory.Normalisation.nonempty_loopedTarget_iso_of_range_eq_carrier`: **the unit.**
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord Canon.Bordism TensorCat CobordismLow
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim
open BordismB (ClosedOrientedManifold)
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Normalisation

/-- The standard surface of genus zero is the unit sphere. -/
theorem carrier_zero_eq_sphere :
    Surface.StandardModel.carrier 0 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  ext q
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Surface.StandardModel.carrier, Surface.StandardModel.profile, mem_ofPred_eq,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs, sq_abs]
  constructor <;> intro h <;> linarith

/-- **The sphere.** A closed oriented surface immersed bijectively onto the standard surface of
genus zero is the oriented sphere. -/
theorem exists_diffeomorph_sphere_of_range_eq {S : ClosedOrientedManifold 2}
    {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)} (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ)
    (hΨi : Injective Ψ) (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x))
    (hΨr : range Ψ = Surface.StandardModel.carrier 0) :
    ∃ γ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier,
      (ClosedOrientedManifold.sphere 2).orientation.Preserves S.orientation γ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hmem : ∀ y, Ψ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y =>
    carrier_zero_eq_sphere.subset (hΨr.subset (mem_range_self y))
  let τ : S.carrier → (ClosedOrientedManifold.sphere 2).carrier := codRestrict _ _ hmem
  have hτ : ContMDiff (𝓡 2) (𝓡 2) ∞ τ := hΨ.codRestrict_sphere hmem
  have hbij : Bijective τ := ⟨fun a b h => hΨi (congrArg Subtype.val h), fun q => by
    obtain ⟨y, hy⟩ := hΨr.superset (carrier_zero_eq_sphere.superset q.2)
    exact ⟨y, Subtype.ext hy⟩⟩
  have hd : ∀ y, Injective (mfderiv (𝓡 2) (𝓡 2) τ y) := fun y v w h => hΨd y (by
    change mfderiv (𝓡 2) (𝓡 3) (Subtype.val ∘ τ) y v = mfderiv (𝓡 2) (𝓡 3) (Subtype.val ∘ τ) y w
    rw [mfderiv_comp y ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _)
      (hτ.mdifferentiable (by simp) _)]
    exact congrArg (fun z => mfderiv (𝓡 2) (𝓡 3) Subtype.val (τ y) z) h)
  have hsur : ∀ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Injective A → Function.Surjective A := fun A hA =>
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA
  obtain ⟨δ, -⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp) hτ hbij
    fun y => ⟨hd y, hsur _ (hd y)⟩
  have : ConnectedSpace (ClosedOrientedManifold.sphere 2).carrier := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (ClosedOrientedManifold.sphere 2).orientation S.orientation (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => δ.symm.isLocalDiffeomorph x) with hp | hn
  · exact ⟨δ.symm, fun x => hp x (mem_univ x)⟩
  let ρ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier := BordismB.sphereReflection 2
  have hρ : (ClosedOrientedManifold.sphere 2).orientation.Preserves
      (-(ClosedOrientedManifold.sphere 2).orientation) ρ := BordismB.preserves_sphereReflection 2
  refine ⟨ρ.trans δ.symm, fun x => ?_⟩
  have h1 := (hn (ρ x) (mem_univ _)).neg
  rw [Manifold.Orientation.neg_neg] at h1
  exact Manifold.Orientation.PreservesAt.comp (f := ρ) (g := δ.symm) h1 (hρ x)
    (δ.symm.mdifferentiable (by simp) _) (ρ.mdifferentiable (by simp) _)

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
  {g : TwoDim.planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G]
  {ω₀ : groupCohomology.mulCocycles₃ G kˣ} {E₀ : FinTensorCat.{0, 0, 1} k}
  {T₀ : FinTensorCat.Product (VecG.finTensorCat k ω₀) (VecG.finTensorCat k ω₀).mop E₀}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c₀ : FinBimodCat k (FinTensorCat.vect k) E₀}
  {x : (A.obj (1 : ℕ)).Obj}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] [ContinuousSMul (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace}

/-- **The unit.** Every vertex which is a closed oriented surface immersed bijectively onto the
standard surface of genus zero has the functor of the unit. -/
theorem nonempty_loopedTarget_iso_of_range_eq_carrier (hA : IsSymmetricMonoidalComplete A)
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω₀ T₀ pp L h₁ h₂ c₀)
    (hcut : TwoDim.planeInclusion ≫ g = Functor.whiskerLeft forgetLast TwoDim.planeSlice ≫
      RotationSphere.forgetColour ≫ strictHom u)
    (hg : TwoDim.emptyPlane.ι ≫ g = toPoint TwoDim.emptyPlane.toDiagram ≫ π)
    (F : SelectedFixedPoint ι u π S.plane S.plane_restrict x)
    (hφ : Bundle.IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj}
    (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E hφ Z
        ((targetFixedPoints ι).app (op ⦋0⦌) F.spatial))
    {M : ClosedOrientedManifold 2} {Ψ : M.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ z))
    (hΨr : range Ψ = Surface.StandardModel.carrier 0)
    {q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌} {r : ℕ}
    {f : M.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)} (hq : IsSurface φ q M.orientation f) :
    Nonempty ((loopedTarget P hP).obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) ≅
      (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z))).obj
        (hoCat.mk (surfaceObj q hq.hasUnitFaces))) := by
  obtain ⟨γ, hγ⟩ := exists_diffeomorph_sphere_of_range_eq hΨ hΨi hΨd hΨr
  obtain ⟨p, r', e', -, -, hp⟩ :=
    exists_isSurface hφ (ClosedOrientedManifold.sphere 2).orientation
  exact nonempty_loopedTarget_iso_of_preserves P hP (symmMonoidalFun.strictify Z) hφ hp hq γ hγ
    (nonempty_loopedTarget_iso_sphere hP hA S hcut hg F hφ hZ hp)

end Unit

end FusionFieldTheory.Normalisation
