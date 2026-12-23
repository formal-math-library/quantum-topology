/-
The line bundle over a manifold of a smooth family of connections.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.Lemmas.Manifold.SmoothLines
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Family

/-!
# The line bundle of a smooth family of connections over a manifold

Let the lines of the connections on a bundle over a surface form a smooth Hermitian line bundle over
the space of connections. Then the lines of a smooth family of connections `η u`, where `u` runs
through a smooth manifold `U`, form a smooth Hermitian line bundle over `U`.

## Main result

* `ChernSimons.SurfaceBundle.IsSmoothHermitianLineBundle.exists_vectorBundle`: the line bundle.
-/

open Set Bundle
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G}
  {L : P.Connection → Type} [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}

/-- **The lines of a smooth family of connections over a manifold form a smooth Hermitian line
bundle** over this manifold. Its vectors of norm one are those of the lines, and its smooth sections
are those that are smooth along all smooth maps of vector spaces to the manifold. -/
theorem IsSmoothHermitianLineBundle.exists_vectorBundle
    (hL : P.IsSmoothHermitianLineBundle L unit smooth)
    {EU HU U : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
    [TopologicalSpace HU] {J : ModelWithCorners ℝ EU HU} [TopologicalSpace U] [ChartedSpace HU U]
    [IsManifold J ∞ U] [BoundarylessManifold J U] {η : U → P.Connection}
    (hη : ContMDiff (J.prod P.IQ.tangent) 𝓘(ℝ, E) ∞ fun z : U × TangentBundle P.IQ P.bundle.E =>
      @id E ((η z.1).1 z.2.1 z.2.2)) :
    ∃ (V : U → Type) (_ : TopologicalSpace (TotalSpace ℂ V)) (_ : ∀ x, NormedAddCommGroup (V x))
      (_ : ∀ x, InnerProductSpace ℂ (V x)) (_ : FiberBundle ℂ V) (_ : VectorBundle ℝ ℂ V)
      (_ : ContMDiffVectorBundle ∞ ℂ V J) (φ : ∀ x, V x ≃ₗ[ℂ] L (η x)),
      (∀ x v, φ x v ∈ unit (η x) ↔ ‖v‖ = 1) ∧
      (∀ σ τ : ∀ x, V x, (ContMDiff J (J.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) →
        (ContMDiff J (J.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (τ x)) →
          ContMDiff J 𝓘(ℝ, ℂ) ∞ fun x => ⟪σ x, τ x⟫_ℂ) ∧
      ∀ σ : ∀ x, V x, (ContMDiff J (J.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) ↔
        ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (r : W → U),
          ContMDiff 𝓘(ℝ, W) J ∞ r → smooth W (fun w => η (r w)) fun w => φ (r w) (σ (r w)) := by
  have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : W → U}
      (hr : ContMDiff 𝓘(ℝ, W) J ∞ r) : P.IsSmoothFamily fun w => η (r w) :=
    hη.comp ((hr.comp contMDiff_fst).prodMk contMDiff_snd)
  refine Manifold.SmoothLines.exists_vectorBundle (I := J) (L := fun x => L (η x))
    (unit := fun x => unit (η x)) (smooth := fun W _ _ _ r σ => smooth W (fun w => η (r w)) σ)
    (fun x => hL.1 (η x)) (fun W _ _ _ r hr => ?_)
    fun W _ _ _ r hr W' _ _ _ q hq σ => (hL.2 W _ (h1 hr)).2 W' q hq σ
  obtain ⟨e, he, hes⟩ := (hL.2 W _ (h1 hr)).1
  exact ⟨e, he, fun f => (hes f).trans FurtherNotions.ChernSimonsLine.contDiff_iff_curves.symm⟩

end ChernSimons.SurfaceBundle
