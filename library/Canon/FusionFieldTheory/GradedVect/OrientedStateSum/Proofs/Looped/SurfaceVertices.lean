/-
Existence of the objects of closed oriented surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceSimplices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Surfaces
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Surfaces as vertices

Every family of framings of an embedded closed oriented surface, between given intervals, makes
the product of the surface with the last interval a vertex that is this surface; framings exist,
and so does an embedding, so every closed oriented surface is an object.

## Main results

* `FusionFieldTheory.exists_isSurface_of_isFraming`: the vertex of given framings.
* `FusionFieldTheory.exists_isSurface`: every closed oriented surface is a vertex with unit faces.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] {o : Manifold.Orientation (𝓡 2) S} {r : ℕ}
  {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}

omit [TopologicalSpace Q] in
/-- Framings of an embedded surface at all heights make it a vertex between given intervals. -/
theorem exists_isSurface_of_isFraming (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hinj : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0)
    (hI : ∀ x, ((I 0).b 0 (ExtSimplex.vertex 0) < (e x).2 0 ∧
        (e x).2 0 < (I 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      (I 1).b 0 (ExtSimplex.vertex 0) < (e x).2 1 ∧
        (e x).2 1 < (I 1).a (Fin.last _) (ExtSimplex.vertex 0))
    {g : S × ℝ → X} (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)) (hg : Continuous g)
    (hA : Continuous fun z : (S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1) (A z.1 z.2))
    (hfr : ∀ c, IsFraming φ o e (fun x => g (x, c)) fun x => A (x, c)) :
    ∃ p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌,
      p.1.1 = I ∧ p.1.2 0 = productGraph (l := 0) (fun _ => e) I (fun q => g q.2) (fun q => A q.2) ∧
        IsBetween p ∧ IsSurface φ p o e := by
  have hv : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero
  obtain ⟨p, hpI, hpG, hpb⟩ := exists_surfaceSimplex (l := 0) (H := fun _ => e)
    (he.comp contMDiff_snd) (fun _ => hinj) (fun _ => hd) I
    ((isCompact_range (continuous_fst.comp he.continuous)).isBounded.subset
      (range_subset_iff.2 fun q => mem_range_self q.2))
    (fun t x => hv (timePoint t) ▸ (hI x).1) (fun t x => hv (timePoint t) ▸ (hI x).2)
    (hg.comp continuous_snd) (fun q => A q.2)
    (hA.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    fun q u c h => (hfr q.2.2).eq_zero q.2.1 u c h
  refine ⟨p, hpI, hpG, hpb, he, hinj, hd, fun x => ?_, g, A, hg, hA, hfr, ?_⟩
  · rw [hpI]
    exact hI x
  · rw [hpI]
    exact hpG

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] [CompactSpace S] in
/-- A vertex that is a surface lies between the intervals. -/
theorem IsSurface.isBetween {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (h : IsSurface φ p o e) : IsBetween p := by
  obtain ⟨-, -, -, hI, g, A, -, -, -, hG⟩ := h
  rintro _ ⟨z, hz, rfl⟩ i hi
  obtain ⟨q, -, u, c, rfl⟩ := hG.le hz
  simp only [productPoint, Total.toInf, withHeight_snd]
  rw [ExtSimplex.eq_vertex_zero (timePoint q.1)]
  fin_cases i
  · exact (hI q.2.1).1
  · exact (hI q.2.1).2
  · exact absurd hi (by simp)

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] [CompactSpace S] in
/-- A vertex that is a surface is a closed cell. -/
theorem IsSurface.hasUnitFaces {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (h : IsSurface φ p o e) : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p :=
  hasUnitFaces_of_between h.isBetween

/-- The intervals of the standard objects: around zero, the last one of radius one. -/
def surfaceIntervals : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0 := fun i =>
  match i with
  | 0 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 2 =>
    { a _ _ := -1
      b _ _ := 1
      smooth_a _ := ExtSimplex.isSmooth_const _
      smooth_b _ := ExtSimplex.isSmooth_const _
      lt _ _ := by norm_num
      a_mono _ _ _ _ := le_rfl
      b_mono _ _ _ _ := le_rfl }

variable [T2Space S]
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)

include hφ in
/-- **Every closed oriented surface is an object**, in the middle of the standard intervals. -/
theorem exists_isSurface (o : Manifold.Orientation (𝓡 2) S) :
    ∃ (p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌) (r : ℕ)
      (e : S → (Fin r → ℝ) × (Fin 2 → ℝ)),
      p.1.1 = surfaceIntervals ∧ (∀ x, (e x).2 = 0) ∧ IsSurface φ p o e := by
  obtain ⟨r, f, hf, hemb, hdf⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  let Λ : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.prod 0
  have hΛ : Function.Injective Λ := fun a b h =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h)
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ (Λ ∘ f) := Λ.contMDiff.comp hf
  have hd : ∀ x,
      Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (Λ ∘ f) x) := by
    intro x
    rw [mfderiv_comp x Λ.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, Λ.fderiv]
    exact hΛ.comp (hdf x)
  obtain ⟨g, A, hA⟩ := exists_isFraming hφ o he hd
  obtain ⟨p, hI, -, -, hp⟩ := exists_isSurface_of_isFraming he (hΛ.comp hemb.injective) hd
    surfaceIntervals (fun x => ⟨⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩,
      show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩)
    (g := fun q => g q.1) (fun q => A q.1) (hA.1.comp continuous_fst)
    (hA.2.1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) fun _ => hA
  exact ⟨p, r, Λ ∘ f, hI, fun _ => rfl, hp⟩

end FusionFieldTheory
