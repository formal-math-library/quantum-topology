/-
Orientation preserving embeddings of surfaces and the images of marked diagrams.
-/
import Canon.Diagram.MarkedSymmetry
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation

/-!
# Diagrams on a surface embedded in a larger surface

An orientation preserving embedding of a surface into another one carries a marked diagram to a
marked diagram.

## Main definitions

* `Checks.StableReidemeister.IsOrientedEmbedding`: a smooth injective map of oriented surfaces
  whose differentials are isomorphisms which preserve the orientations.
* `Checks.StableReidemeister.imageDiagram`: the image of a marked diagram.
-/

open Set Filter Topology Function Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}
  {F₁ F₂ F₃ : Type*} [TopologicalSpace F₁] [TopologicalSpace F₂] [TopologicalSpace F₃]
  [ChartedSpace H₁ F₁] [ChartedSpace H₂ F₂] [ChartedSpace H₃ F₃]
  [IsManifold I₁ ∞ F₁] [IsManifold I₂ ∞ F₂] [IsManifold I₃ ∞ F₃]
  {o₁ : Manifold.Orientation I₁ F₁} {o₂ : Manifold.Orientation I₂ F₂}
  {o₃ : Manifold.Orientation I₃ F₃} {f : F₁ → F₂} {g : F₂ → F₃} {n : ℕ}

/-- The map `f` is an **orientation preserving embedding** of an oriented surface into another
one: it is smooth and injective, and at every point, boundary points included, its differential
is an isomorphism which preserves the orientations.  On a compact surface such a map is a smooth
embedding. -/
structure IsOrientedEmbedding (o₁ : Manifold.Orientation I₁ F₁)
    (o₂ : Manifold.Orientation I₂ F₂) (f : F₁ → F₂) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff I₁ I₂ ∞ f
  /-- The map is injective. -/
  injective : Injective f
  /-- The map preserves the orientations. -/
  preserves : o₁.Preserves o₂ f

namespace IsOrientedEmbedding

/-- The differential of an embedding is bijective. -/
theorem bijective_mfderiv (hf : IsOrientedEmbedding o₁ o₂ f) (x : F₁) :
    Bijective (mfderiv I₁ I₂ f x) := by
  obtain ⟨A, hA, -⟩ := hf.preserves x
  have h : ⇑(mfderiv I₁ I₂ f x) = A := funext fun v => (hA v).symm
  rw [h]
  exact A.bijective

/-- An embedding is differentiable. -/
theorem mdifferentiableAt (hf : IsOrientedEmbedding o₁ o₂ f) (x : F₁) :
    MDifferentiableAt I₁ I₂ f x :=
  (hf.contMDiff x).mdifferentiableAt (by simp)

/-- Two embeddings one after the other are an embedding. -/
theorem comp (hg : IsOrientedEmbedding o₂ o₃ g) (hf : IsOrientedEmbedding o₁ o₂ f) :
    IsOrientedEmbedding o₁ o₃ (g ∘ f) :=
  ⟨hg.contMDiff.comp hf.contMDiff, hg.injective.comp hf.injective, fun x =>
    (hg.preserves (f x)).comp (hf.preserves x) (hg.mdifferentiableAt _) (hf.mdifferentiableAt _)⟩

/-- At an interior point an embedding is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt [CompleteSpace E₁] [CompleteSpace E₂]
    (hf : IsOrientedEmbedding o₁ o₂ f) {x : F₁} (hx : I₁.IsInteriorPoint x) :
    IsLocalDiffeomorphAt I₁ I₂ ∞ f x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
    (Eventually.of_forall fun y => hf.contMDiff y) (hf.bijective_mfderiv x)

/-- An embedding maps interior points to interior points. -/
theorem isInteriorPoint [CompleteSpace E₁] [CompleteSpace E₂]
    (hf : IsOrientedEmbedding o₁ o₂ f) {x : F₁} (hx : I₁.IsInteriorPoint x) :
    I₂.IsInteriorPoint (f x) :=
  ((hf.isLocalDiffeomorphAt hx).isInteriorPoint_iff (by simp)).1 hx

end IsOrientedEmbedding

/-- The identity is an embedding. -/
theorem isOrientedEmbedding_id (o₁ : Manifold.Orientation I₁ F₁) :
    IsOrientedEmbedding o₁ o₁ (id : F₁ → F₁) :=
  ⟨contMDiff_id, injective_id, o₁.preservesAt_id⟩

/-- The **image of a marked diagram** under an orientation preserving embedding of the surface
into another surface: the images of the curves, with the same marks. -/
def imageDiagram [FiniteDimensional ℝ E₁] [T2Space F₂] (hE : Module.finrank ℝ E₂ = 2)
    (hf : IsOrientedEmbedding o₁ o₂ f) (D : MarkedDiagram I₁ F₁ n) : MarkedDiagram I₂ F₂ n where
  toFun i t := f (D i t)
  finrank_eq_two' := hE
  contMDiff' i := hf.contMDiff.comp (D.contMDiff i)
  periodic' i t := congrArg f (D.periodic i t)
  interior' i t := by
    have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := E₂) (by rw [hE]; norm_num)
    have := FiniteDimensional.complete ℝ E₁
    have := FiniteDimensional.complete ℝ E₂
    exact hf.isInteriorPoint (D.interior' i t)
  mfderiv_ne_zero' i t h := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) I₂ (fun t => f (D i t)) t =
        (mfderiv I₁ I₂ f (D i t)).comp (mfderiv 𝓘(ℝ, ℝ) I₁ (D i) t) :=
      mfderiv_comp t (hf.mdifferentiableAt _) ((D.contMDiff i t).mdifferentiableAt (by simp))
    rw [h1] at h
    refine D.mfderiv_ne_zero' i t (ContinuousLinearMap.ext fun v => ?_)
    exact (hf.bijective_mfderiv (D i t)).1
      ((congrArg (fun A => A v) h).trans (map_zero (mfderiv I₁ I₂ f (D i t))).symm)
  transversal' i j s t h hne := by
    have h0 : D i s = D j t := hf.injective h
    have h1 : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I₂ (fun t => f (D i t)) t =
        (mfderiv I₁ I₂ f (D i t)).comp (mfderiv 𝓘(ℝ, ℝ) I₁ (D i) t) := fun i t =>
      mfderiv_comp t (hf.mdifferentiableAt _) ((D.contMDiff i t).mdifferentiableAt (by simp))
    have h2 : ∀ (x y : F₁) (_ : x = y) (v w : E₁), LinearIndependent ℝ ![v, w] →
        LinearIndependent ℝ (![mfderiv I₁ I₂ f x v, mfderiv I₁ I₂ f y w] : Fin 2 → E₂) := by
      rintro x _ rfl v w hvw
      refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 hvw a b ?_
      refine (hf.bijective_mfderiv x).1 (Eq.trans ?_ (map_zero (mfderiv I₁ I₂ f x)).symm)
      refine Eq.trans ?_ hab
      exact (map_add (mfderiv I₁ I₂ f x) (a • v) (b • w)).trans
        (congrArg₂ (· + ·) (map_smul (mfderiv I₁ I₂ f x) a v) (map_smul (mfderiv I₁ I₂ f x) b w))
    have h3 := h2 _ _ h0 _ _ (D.transversal h0 hne)
    rw [h1, h1]
    exact h3
  no_triple' i j k s t u h h' := D.no_triple (hf.injective h) (hf.injective h')
  IsAhead := D.IsAhead
  isAhead_periodic' := D.isAhead_periodic
  isAhead_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := D.isAhead_crossing h
    exact ⟨j, t, congrArg f h1, h2⟩

end Checks.StableReidemeister
