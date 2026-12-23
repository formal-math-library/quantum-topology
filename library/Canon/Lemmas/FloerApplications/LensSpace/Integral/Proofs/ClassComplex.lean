/-
Lemmas only: the signed complex of the surgered pair of a winding triple.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.IntegralAcyclic
import Canon.Lemmas.FloerAnalysis.SURG.WindingMaps

/-!
# The signed complex of a winding diagram

A signed entry of a pair counts discs of some class, so it keeps every label that the classes keep.
The surgered pairs of a winding triple with either basepoint have one signed complex, as a class
has one multiplicity at both.

## Main results

* `FarFloer.LensSpace.eq_of_blockedDifferential_ne_zero`: entries keep the labels of classes.
* `FarFloer.LensSpace.blockedDifferential_tripleZ_eq`: one complex of the surgery.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

variable {D : PointedDiagram} {z : Finset D.Surface}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The entries of the signed count keep what every class of Whitney discs keeps. -/
theorem eq_of_blockedDifferential_ne_zero {L : Type*} (lab : D.Generator → L)
    (hlab : ∀ x y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y) → lab y = lab x)
    {x y : D.Generator} (h : blockedDifferential z o J (single x 1) y ≠ 0) : lab y = lab x := by
  rw [blockedDifferential_single_apply] at h
  obtain ⟨φ, -⟩ := FarFloer.SuturedNotTaut.exists_class_of_signedCount_ne_zero o h
  exact hlab x y ⟨φ⟩

section Triple

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ)
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

/-- **One complex of the surgery**: the surgered pairs with either basepoint have one signed
complex. -/
theorem blockedDifferential_tripleZ_eq
    (o : CoherentOrientation 𝒥 (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b)))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    blockedDifferential (D := (F.tripleZ a b).pair 0 1 (by decide)) ∅ o J =
      blockedDifferential (D := (F.tripleW a b).pair 0 1 (by decide)) ∅ o J := by
  refine congrArg (linearCombination ℤ) (funext fun x => finsum_congr fun y => ?_)
  refine congrArg (fun P => single y (o.signedCount J x y P)) (funext fun φ => propext ?_)
  have hiff := F.hasClassMultiplicity_wPoint_iff a b (x := x) (y := y) φ
  refine and_congr Iff.rfl (and_congr ?_ ⟨fun _ _ h => absurd h (Finset.notMem_empty _),
    fun _ _ h => absurd h (Finset.notMem_empty _)⟩)
  exact forall_congr' fun _ => forall_congr' fun n => iff_congr (hiff n).symm Iff.rfl

end Triple

end FarFloer.LensSpace

end
