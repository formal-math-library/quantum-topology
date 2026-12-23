/-
The values of a theory at closed manifolds cut at surfaces, in the looped target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.ConnectedScalars
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.ConnectedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BordismCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PlanarSeam
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ScalarFunctor
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereThree
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Scalar.Components
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Scalar.Unique

/-!
# Values at closed manifolds cut at surfaces

A theory gives in the looped target to every closed surface, laid at the middle of a seam, an
object, and to a bordism from or to the empty surface a morphism from or to the identity of the
category of vector spaces.  The scalar of a closed manifold cut at a surface is their composite.
So the scalars are the numbers of the gauge theory once the clause of the handlebodies holds, the
sphere beside its reverse is the unit and so is the sphere.

## Main results

* `FusionFieldTheory.scalar_eq_smul_id`: a scalar is a multiple of the identity.
* `FusionFieldTheory.exists_surfaceCuts`: the surfaces at seams and the cells of bordisms.
* `FusionFieldTheory.smul_id_eq_of_isScalarValue`: **the cut law.**
* `FusionFieldTheory.isScalarValue_partitionFunction_of_cuts`: **the scalars of a theory** from
  the clause of the handlebodies and the sphere.
-/

open CategoryTheory Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
open TensorCat.FinBimodCat (regular)
open TensorCat.FinTensorCat (vect)
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

open Stabilise

variable {k : Type} [Field k]

/-- A scalar is a multiple of the identity. -/
theorem scalar_eq_smul_id (z : k) :
    TCPresentation.IsScalarValue.scalar (regular (vect k)) z = z • 𝟙 (𝟙 (regular (vect k))) :=
  BimoduleFunctor.hom_ext rfl

/-- The identity of vector spaces is not zero. -/
theorem id_id_regular_ne_zero : 𝟙 (𝟙 (regular (vect k))) ≠ 0 := fun h =>
  one_ne_zero (α := k) (scalar_vect_injective (by
    rw [scalar_eq_smul_id, scalar_eq_smul_id, h, smul_zero, smul_zero]))

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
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

/-- **The surfaces at seams and the cells of bordisms.** Every closed surface lies at the middle
of a seam, and every bordism from or to the empty surface has its cell there. -/
theorem exists_surfaceCuts
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y))) :
    ∃ (r : ClosedOrientedManifold 2 → ℕ)
      (eL : ∀ L : ClosedOrientedManifold 2, C(L.carrier, (Fin (r L) → ℝ) × (Fin 2 → ℝ)))
      (p : ClosedOrientedManifold 2 →
        (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (gL : ∀ L : ClosedOrientedManifold 2, L.carrier → X')
      (AL : ∀ (L : ClosedOrientedManifold 2) y,
        ((Fin (r L) → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (gL L y))
      (m : ClosedOrientedManifold 2 → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
      (τ : ClosedOrientedManifold 2 → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌)
      (_ : ∀ L, IsPlanarSeam Φ φ φ' L.orientation (eL L) (p L) (gL L) (AL L) (m L) (τ L))
      (hm : ∀ L, closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) (m L))
      (lower : ∀ L, (ClosedOrientedManifold.empty 2 ⟶ L) →
        (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶
          hoCat.mk (surfaceObj (m L) (hm L))))
      (upper : ∀ L, (L ⟶ ClosedOrientedManifold.empty 2) →
        (hoCat.mk (surfaceObj (m L) (hm L)) ⟶
          hoCat.mk (unitObject (oriented E') (seamUnit E' 2)))),
      (∀ L f, IsLowerCell (x := surfaceObj (m L) (hm L)) φ' (eL L) (gL L) (AL L) f (lower L f)) ∧
        ∀ L f, IsUpperCell (x := surfaceObj (m L) (hm L)) φ' (eL L) (gL L) (AL L) f
          (upper L f) := by
  choose r e p gL AL m τ h using fun L => exists_planarSeamSurface hΦ hφ hframe L
  have hm : ∀ L, closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) (m L) :=
    fun L => (h L).2.2.2.2.1.2.2.hasUnitFaces
  choose lower hlower using fun L => exists_isLowerCell hφ' (h L).1.1 (h L).1.2.1 (h L).1.2.2.1
    (h L).1.2.2.2 (h L).2.2.2.1 (hm L) (h L).2.2.2.2.1.1 (h L).2.2.2.2.1.2.1
  choose upper hupper using fun L => exists_isUpperCell hφ' (h L).1.1 (h L).1.2.1 (h L).1.2.2.1
    (h L).1.2.2.2 (h L).2.2.2.1 (hm L) (h L).2.2.2.2.1.1 (h L).2.2.2.2.1.2.1
  exact ⟨r, fun L => ⟨e L, (h L).1.1.continuous⟩, p, gL, AL, m, τ, h, hm, lower, upper, hlower,
    hupper⟩

variable [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e₀ : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e₀)
  (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj)
  (Λ : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
    (regular (vect k) ⟶ regular (vect k)))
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

omit [TopologicalSpace X] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
include hi in
/-- **The cut law.** The scalar of a closed manifold is, as an endomorphism of the identity of
vector spaces, the composite of the cells of two bordisms which compose to it. -/
theorem smul_id_eq_of_isScalarValue
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {L : ClosedOrientedManifold 2} {r : ℕ} {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (he : Function.Injective e) {g : L.carrier → X'}
    {A' : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g y)}
    {p : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) p)
    (hpI : p.1.1 = seamSurfaceIntervals)
    (hpG : p.1.2 0 = productGraph (l := 0) (fun _ => e) seamSurfaceIntervals (fun q => g q.2.1)
      fun q => A' q.2.1)
    {f : ClosedOrientedManifold.empty 2 ⟶ L} {f' : L ⟶ ClosedOrientedManifold.empty 2} {a} {b}
    (ha : IsLowerCell (x := surfaceObj p hp) φ' e g A' f a)
    (hb : IsUpperCell (x := surfaceObj p hp) φ' e g A' f' b)
    (M : ClosedOrientedManifold 3) [SecondCountableTopology M.carrier] {z : k}
    (hz : ∀ q, PBordStrGamma.IsClosedOrientedManifold pr' φ' q
      (Manifold.OverHalfSpace 3 M.carrier) (Manifold.OverHalfSpace.orientation 3 M.orientation) →
        P.IsScalarValue Z q z)
    (hM : f ≫ f' = BordismB.Hom.mk M.toBordism) :
    z • 𝟙 (𝟙 (regular (vect k))) = ((i (seamUnit E' 0)).inv ≫
        (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map a) ≫
      (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map b ≫
        (i (seamUnit E' 2)).hom := by
  obtain ⟨q, h, hs, ht, p₁, hp₁, hcl, hab⟩ := ha.exists_comp_eq hφ' he hp hpI hpG hb hM
  have key := (hi p₁ q h hs ht z hp₁).1 (hz p₁ hcl)
  rw [← hab, Functor.map_comp, Category.assoc] at key
  rw [Category.assoc, key, Iso.inv_hom_id_assoc, scalar_eq_smul_id]

variable
  {r : ClosedOrientedManifold 2 → ℕ}
  {eL : ∀ L : ClosedOrientedManifold 2, C(L.carrier, (Fin (r L) → ℝ) × (Fin 2 → ℝ))}
  {p : ClosedOrientedManifold 2 →
    (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {gL : ∀ L : ClosedOrientedManifold 2, L.carrier → X'}
  {AL : ∀ (L : ClosedOrientedManifold 2) y,
    ((Fin (r L) → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (gL L y)}
  {m : ClosedOrientedManifold 2 → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {τ : ClosedOrientedManifold 2 → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
-- the cells of the resolution are compared up to unfolding
set_option maxHeartbeats 800000 in
include hP in
include hi in
/-- **The scalars of a theory.** If the sphere and the sphere beside its reverse go to the
identity and the clause of the handlebodies holds, the theory has at every closed oriented
manifold the scalar of the gauge theory. -/
theorem isScalarValue_partitionFunction_of_cuts [Λ.IsEquivalence] (G : Type) [Group G] [Finite G]
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (h : ∀ L, IsPlanarSeam Φ φ φ' L.orientation (eL L) (p L) (gL L) (AL L) (m L) (τ L))
    (hm : ∀ L, closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) (m L))
    (lower : ∀ L, (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶
        hoCat.mk (surfaceObj (m L) (hm L))))
    (hlower : ∀ L f, IsLowerCell (x := surfaceObj (m L) (hm L)) φ' (eL L) (gL L) (AL L) f
      (lower L f))
    (upper : ∀ L, (L ⟶ ClosedOrientedManifold.empty 2) →
      (hoCat.mk (surfaceObj (m L) (hm L)) ⟶
        hoCat.mk (unitObject (oriented E') (seamUnit E' 2))))
    (hupper : ∀ L f, IsUpperCell (x := surfaceObj (m L) (hm L)) φ' (eL L) (gL L) (AL L) f
      (upper L f))
    (hsphere : Nonempty ((hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙
      Λ).obj (hoCat.mk (surfaceObj _ (hm (ClosedOrientedManifold.sphere 2)))) ≅
        𝟙 (regular (vect k))))
    (hpair : Nonempty ((hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙
      Λ).obj (hoCat.mk (surfaceObj _ (hm (ClosedOrientedManifold.sphere 2 ⊗
        (ClosedOrientedManifold.sphere 2).reverse)))) ≅ 𝟙 (regular (vect k))))
    (hhandle : ∀ (g : ℕ) (L : ClosedOrientedManifold 2)
      (W : BordismB (ClosedOrientedManifold.empty 2) L),
      (∃ (D : ClosedOrientedManifold 3) (H : Set D.carrier)
          (j : W.carrier → D.toBordism.carrier), IsSmoothHandlebody g H ∧
        IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 D.orientation) H W j) →
      ∃ (b : BundleClass G L.carrier → (𝟙 (regular (vect k)) ⟶
          (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
            (hoCat.mk (surfaceObj (m L) (hm L))))) (c d : k),
        (i (seamUnit E' 0)).inv ≫
            (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
              (lower L (Hom.mk W)) =
          c • ∑ᶠ Q ∈ extendingClasses W, (classMass Q : k) • b Q ∧
        (∀ Q, b Q ≫
            (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
              (upper L (Hom.mk W.reverse)) ≫ (i (seamUnit E' 2)).hom =
          Set.indicator (extendingClasses W) (fun _ => d) Q • 𝟙 (𝟙 (regular (vect k)))) ∧
        ∀ (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
          (hψ : L.orientation.Preserves L.orientation ψ),
          ∃ T : (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
                (hoCat.mk (surfaceObj (m L) (hm L))) ⟶
              (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
                (hoCat.mk (surfaceObj (m L) (hm L))),
            (∀ Q, b Q ≫ T = b (classPullback (ContinuousMap.mk ψ.symm ψ.symm.continuous) Q)) ∧
            (i (seamUnit E' 0)).inv ≫
                (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
                (lower L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
                  (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom)) =
              ((i (seamUnit E' 0)).inv ≫
                (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
                  (lower L (Hom.mk W))) ≫ T)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (q : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌)
    (hq : PBordStrGamma.IsClosedOrientedManifold pr' φ' q M o) :
    P.IsScalarValue Z q ((FiniteGauge.partitionFunction G M : ℚ) : k) := by
  obtain ⟨value, hvalue, hmul⟩ := exists_closedValues P hP Z hφ'
  have hcut : ∀ (L : ClosedOrientedManifold 2) (N : ClosedOrientedManifold 3)
      (f : ClosedOrientedManifold.empty 2 ⟶ L) (g : L ⟶ ClosedOrientedManifold.empty 2),
      f ≫ g = Hom.mk N.toBordism → value N • 𝟙 (𝟙 (regular (vect k))) =
        ((i (seamUnit E' 0)).inv ≫
          (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
            (lower L f)) ≫
        (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
            (upper L g) ≫ (i (seamUnit E' 2)).hom := fun L N f g hfg => by
    have : SecondCountableTopology N.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
    exact smul_id_eq_of_isScalarValue P Z Λ i hi hφ' (h L).1.2.1 (hm L)
      (h L).2.2.2.2.1.1 (h L).2.2.2.2.1.2.1 (hlower L f) (hupper L g) N (hvalue N) hfg
  have hne : value (ClosedOrientedManifold.sphere 3) ≠ 0 :=
    Normalisation.value_sphereThree_ne_zero P hP (symmMonoidalFun.strictify Z) Λ rfl hφ'
      id_id_regular_ne_zero hsphere (i _) (i _) (hlower _) (hupper _)
      fun f g hfg => hcut _ _ f g hfg
  refine isScalarValue_partitionFunction_of_connected P hP Z hφ'
    (fun M _ _ _ _ _ _ _ _ o q hq => ?_) M o q hq
  exact isScalarValue_partitionFunction_of_closedValues P Z G value hvalue
    (fun N _ => value_eq_partitionFunction_of_surfaceVectors G (𝟙 (regular (vect k)))
      (fun f => Normalisation.exists_eq_smul_id_regular f) id_id_regular_ne_zero
      (fun L => (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
        (hoCat.mk (surfaceObj (m L) (hm L))))
      (fun L f => (i (seamUnit E' 0)).inv ≫
        (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map (lower L f))
      (fun L f => (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
        (upper L f) ≫ (i (seamUnit E' 2)).hom)
      value hcut (fun g L W _ _ _ _ hreg _ => hhandle g L W hreg) hpair (hmul _ _) hne N)
    M o q hq

end FusionFieldTheory
