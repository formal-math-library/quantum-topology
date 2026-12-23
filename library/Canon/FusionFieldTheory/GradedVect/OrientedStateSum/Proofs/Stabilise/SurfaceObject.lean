/-
Stabilised oriented surfaces as objects of the looped oriented bordisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Surfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceVertex

/-!
# Stabilised surfaces as objects

When `Φ` carries the frames of a classifying pair of the inclusion of `SO(2)` to frames of one of
the inclusion of `SO(3)`, the stabilisation of a vertex that is an embedded oriented surface,
structured by linear maps sending positive bases to positive frames, is that surface as an object
of the closed cells of the bordisms of dimension three.  Every embedded oriented surface is such
a vertex.

## Main results

* `FusionFieldTheory.Stabilise.isSurface_stabiliseTuple`: the stabilised vertex.
* `FusionFieldTheory.Stabilise.exists_isSurface_stabiliseTuple`: its existence.
-/

open Bundle Module Set Function Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Stabilise

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {r : ℕ}
  {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- **The stabilised surface is an object.** -/
theorem isSurface_stabiliseTuple (hΦ : IsStabilisingIso Φ)
    (hframe : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (u q)))
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hinj : Injective e)
    (hd : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
      (fun i : Fin 2 => surfaceSteps i.castSucc) 0)
    (hbtw : ∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (e x).2 i ∧
      (e x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) =
      range fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)))
    {g : S → X} (hg : Continuous g) (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x))
    (hAc : Continuous fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2))
    (hpos : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)), b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩)
    (hA : ∀ x v, ((Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)),
      (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0) :
    IsSurface φ' (stabiliseTuple (k := surfaceSteps) Φ hΦ p) o e := by
  obtain ⟨g', A', hg', hA'c, hfr, hval⟩ := exists_framing_stabilise hΦ hframe o hg A hAc hpos
  refine ⟨he, hinj, hd, fun x => ⟨hbtw x 0, hbtw x 1⟩, fun q => g' q.1, fun q => A' q.1,
    hg'.comp continuous_fst,
    hA'c.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd),
    fun _ => ⟨hg', hA'c, hfr⟩, stabiliseTuple_graph_eq hΦ p hd hsupp A hA A' hval⟩

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [CompactSpace S] [T2Space S]
  {pr : Q → X}

/-- **Every embedded oriented surface stabilises to an object.** -/
theorem exists_isSurface_stabiliseTuple
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (u q)))
    (o : Manifold.Orientation (𝓡 2) S)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hinj : Injective e)
    (hd : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (I : ∀ i : Fin 2, IntSimplex (surfaceSteps i.castSucc) 0)
    (hbtw : ∀ x i, (I i).b 0 (ExtSimplex.vertex 0) < (e x).2 i ∧
      (e x).2 i < (I i).a (Fin.last _) (ExtSimplex.vertex 0)) :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
        (fun i : Fin 2 => surfaceSteps i.castSucc) 0,
      p.1.1 = I ∧ IsSurface φ' (stabiliseTuple (k := surfaceSteps) Φ hΦ p) o e := by
  obtain ⟨p, g, A, hI, hsupp, hg, hAc, hpos, hA⟩ := exists_surfaceVertex hφ o he hinj hd
    (k := fun i : Fin 2 => surfaceSteps i.castSucc) (funext fun i => by fin_cases i <;> rfl) I hbtw
  exact ⟨p, hI, isSurface_stabiliseTuple hΦ hframe he hinj hd p (hI ▸ hbtw) hsupp hg A hAc hpos hA⟩

end FusionFieldTheory.Stabilise
