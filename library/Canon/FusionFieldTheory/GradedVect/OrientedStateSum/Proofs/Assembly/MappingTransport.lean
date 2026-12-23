/-
The transport clause at a planar surface of a seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SurfaceVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.MappingCell

/-!
# Diffeomorphisms at a planar surface of a seam

Let cells of bordisms end at the middle of a seam with the framing made from a planar surface.
Every orientation-preserving diffeomorphism of the surface is a motion of the planar surface, and
the cell of a bordism composed with it is the cell followed by the shifted stabilisation of the
motion: this is the hypothesis of the transport clause.

## Main results

* `FusionFieldTheory.exists_planarSeam_transport`: the hypothesis of the transport clause.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [TopologicalSpace Q'] [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E} {pr' : Q' → X'}
  {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {L : ClosedOrientedManifold 2} {r : ℕ} {e : C(L.carrier, (Fin r → ℝ) × (Fin 2 → ℝ))}
  {p₀ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {g : L.carrier → X'} {A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g x)}
  {p : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {s : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}

/-- **The hypothesis of the transport clause**: the cell of a bordism composed with a
diffeomorphism is the cell followed by the shifted stabilisation of a motion along it. -/
theorem exists_planarSeam_transport (hΦ : Stabilise.IsStabilisingIso Φ)
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hframe : ∀ q, Stabilise.IsStabilisedFrame Φ (φ q) (φ' (u q)))
    (h : IsPlanarSeam Φ φ φ' L.orientation e p₀ g A p s)
    (hp : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) p)
    (a : (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶ hoCat.mk (surfaceObj p hp)))
    (ha : ∀ f, IsLowerCell (x := surfaceObj p hp) φ' e g A f (a f))
    (f : ClosedOrientedManifold.empty 2 ⟶ L)
    (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
    (hψ : L.orientation.Preserves L.orientation ψ) :
    ∃ (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
      (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
      (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p₀)
      (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p₀)
      (Φ₁ : C(ℝ × L.carrier, TotalInf 2 1)),
      Function.Injective Φ₁ ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ₁ ∧
      (∀ t y, (Φ₁ (t, y)).2.2.1 1 = t) ∧
      (∀ y, atVertex (Φ₁ (0, y)) = surfacePoints e y) ∧
      (∀ y, atVertex (Φ₁ (1, y)) = surfacePoints e (ψ y)) ∧
      a (f ≫ (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom) = a f ≫
        shiftedPathHom hΦ h.hasUnitFaces_planar h.hasUnitFaces_planar rfl rfl
          (Stabilise.hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar)
          (Stabilise.hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ
          (asIso (shiftHom hΦ h hp)) (asIso (shiftHom hΦ h hp)) hσ₀ hσ₁ := by
  obtain ⟨σ, hσ, hσ₀, hσ₁, Φ₁, h₁, h₂, h₃, h₄, h₅, _, _, key⟩ :=
    exists_mappingEdge hΦ hφ hφ' hframe h h hp hp ψ hψ
  exact ⟨σ, hσ, hσ₀, hσ₁, Φ₁, h₁, h₂, h₃, h₄, h₅, key f _ _ (ha f) (ha _)⟩

end FusionFieldTheory
