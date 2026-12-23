/-
A vector of a surface from the vector of a constant colour.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SurfaceVectors

/-!
# Vectors of surfaces with constant colours

A surface coloured at one point of the colours has a coloured vector, and it is the vector of the
class of the pull-back along the constant map, up to the isomorphisms of the objects.  So when the
vector of the coloured surface is not zero, neither is one of the vectors of the classes.

## Main results

* `FusionFieldTheory.exists_surfaceVector_ne_zero`: **a vector that does not vanish.**
-/

open CategoryTheory Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Topology Set

noncomputable section

namespace FusionFieldTheory

open Stabilise

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hΦ : IsStabilisingIso Φ)
  {D : NUpleSimplicialSpace.{0} 1} (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
  {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p)
  {q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  (hpq : (stabiliseLevel hΦ).app (op ⦋0⦌) p = q)
  (hq : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) q)
  {x : hoCat (closedCells 2 (n := 1) (oriented E'))} (s : hoCat.mk (surfaceObj q hq) ≅ x)
  {B : Type} [TopologicalSpace B] {G : Type} [Group G]
  {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {one : C} (Λ : hoCat D ⥤ C)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
  (W : PrincipalBundleB G B) [Nonempty W.TotalSpace]
  (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
  {d : ℕ} {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  (hS : ∀ y : S, ∃ c : OpenPartialHomeomorph S (Fin d → ℝ), y ∈ c.source)
  {r : ℕ} {e : C(S, (Fin r → ℝ) × (Fin 2 → ℝ))} (he : Function.Injective e)
  (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (surfacePoints e))

include hv in
/-- **A vector that does not vanish.** If the vector of the surface with a constant colour is not
zero, neither is the vector of one of the classes of bundles. -/
theorem exists_surfaceVector_ne_zero (b : B)
    (hb : v (colouredCell hp (fun _ => b) fun _ => continuousOn_const) ≠ 0) :
    ∃ P, surfaceVector hΦ Z hp hpq hq s Λ v W hW hS he hsupp P ≠ 0 := by
  refine ⟨classPullback (ContinuousMap.const S b) ⟦W⟧, fun h => hb ?_⟩
  rw [surfaceVector, ← colouredVector_eq_bundleVector (stabilisedObj hΦ Z) Λ v hv W hW hS hp
    (surfacePoints e) (isEmbedding_surfacePoints he) hsupp (fun _ => b)
    (fun _ => continuousOn_const) (ContinuousMap.const S b) fun _ => rfl, colouredVector] at h
  exact Limits.zero_of_comp_mono _ (Limits.zero_of_comp_mono _ h)

end FusionFieldTheory
