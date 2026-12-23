/-
Framings and products of surfaces under diffeomorphisms and linear maps of the ambient space.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceFrames
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Surfaces under diffeomorphisms and linear maps

A framing of a surface pulls back along an orientation-preserving diffeomorphism to a framing of
any immersion that a linear map carries to it. The product of a surface with an interval does not
change when the surface is reparametrised, nor when the ambient space is enlarged.

## Main results

* `FusionFieldTheory.IsFraming.comp_clm`: the framing pulled back.
* `FusionFieldTheory.productGraph_comp`: the product does not change.
-/

open Bundle Module Set HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {r R : ℕ}

omit [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S'] in
/-- The differential of a surface moved by a diffeomorphism and a linear map. -/
theorem mfderiv_clm_comp_comp (L : (Fin r → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin R → ℝ) × (Fin 2 → ℝ))
    {e : S' → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) {f : S → S'}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (x : S) (u : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (fun x => L (e (f x))) x u =
      L (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f x) (mfderiv (𝓡 2) (𝓡 2) f x u)) := by
  change mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (L ∘ (e ∘ f)) x u = _
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt ((he.comp hf).mdifferentiableAt
    (by simp)), mfderiv_eq_fderiv, L.fderiv, mfderiv_comp x (he.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))]
  rfl

/-- **A framing pulled back along an orientation-preserving diffeomorphism** frames every
immersion that a linear map carries to the framed one. -/
theorem IsFraming.comp_clm {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}
    {o' : Manifold.Orientation (𝓡 2) S'} {e : S' → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : S' → X}
    {A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)} (h : IsFraming φ o' e g A)
    {f : S → S'} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (ho : o.Preserves o' f)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    {K : S → (Fin R → ℝ) × (Fin 2 → ℝ)}
    (hK : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞ K)
    (P : (Fin R → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ))
    (hP : ∀ x, P (K x) = e (f x)) :
    IsFraming φ o K (fun x => g (f x))
      fun x => (A (f x)).comp (P.toLinearMap.prodMap LinearMap.id) := by
  refine ⟨h.1.comp hf.continuous, h.2.1.comp ((hf.continuous.comp continuous_fst).prodMk
    (((P.continuous.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))), fun x b hb => ?_⟩
  obtain ⟨T, hT, hTo⟩ := (Manifold.Orientation.preserves_iff o o' f).1 ho x
  obtain ⟨y, hy⟩ := h.2.2 (f x) (b.map T) (by rw [Basis.orientation_map, hb, hTo])
  refine ⟨y, fun i => Eq.trans ?_ (hy i)⟩
  have key : ∀ u : EuclideanSpace ℝ (Fin 2),
      P (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) K x u) =
        mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f x) (T u) := by
    intro u
    have h1 := mfderiv_clm_comp_comp (ContinuousLinearMap.id ℝ ((Fin r → ℝ) × (Fin 2 → ℝ)))
      he hf x u
    have h2 := mfderiv_clm_comp_comp P hK contMDiff_id x u
    simp only [id_eq, mfderiv_id] at h2
    refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
      mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f x) v) (hT u).symm)
    refine h2.symm.trans (Eq.trans ?_ h1)
    exact congrArg (fun F => mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) F x u) (funext hP)
  refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (f x))) (congrArg (A (f x)) ?_)
  fin_cases i
  · exact Prod.ext ((key _).trans (congrArg _ (b.map_apply T _).symm)) rfl
  · exact Prod.ext ((key _).trans (congrArg _ (b.map_apply T _).symm)) rfl
  · exact Prod.ext (map_zero P) rfl

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S'] in
/-- **The product of a surface does not change** when the surface is reparametrised and the
ambient space enlarged. -/
theorem productGraph_comp (L : (Fin r → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin R → ℝ) × (Fin 2 → ℝ))
    (hL : ∀ v, extendZeroProd R 2 (L v) = extendZeroProd r 2 v)
    {e : S' → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) {f : S → S'}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hsurj : Function.Surjective f)
    (hdf : ∀ x, Function.Surjective (mfderiv (𝓡 2) (𝓡 2) f x))
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0)
    {g : (Fin 0 → ℝ) × S × ℝ → X}
    {A : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)}
    {g' : (Fin 0 → ℝ) × S' × ℝ → X}
    {A' : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g' q)}
    (hA : ∀ q (v : EuclideanSpace ℝ (Fin 2)) c,
      (⟨g q, A q (L (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f q.2.1) v), c)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g' (q.1, f q.2.1, q.2.2), A' (q.1, f q.2.1, q.2.2)
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f q.2.1) v, c)⟩) :
    productGraph (fun _ x => L (e (f x))) I g A = productGraph (fun _ => e) I g' A' := by
  have key : ∀ (q : (Fin 0 → ℝ) × S × ℝ) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (((productPoint (fun _ x => L (e (f x))) q).toInf, extendZeroProd R 3 (withHeight R
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (fun x => L (e (f x))) q.2.1 u, c))),
        (⟨g q, A q (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (fun x => L (e (f x)))
          q.2.1 u, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) =
      (((productPoint (fun _ => e) (q.1, f q.2.1, q.2.2)).toInf, extendZeroProd r 3 (withHeight r
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f q.2.1)
            (mfderiv (𝓡 2) (𝓡 2) f q.2.1 u), c))),
        (⟨g' (q.1, f q.2.1, q.2.2), A' (q.1, f q.2.1, q.2.2)
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (f q.2.1)
            (mfderiv (𝓡 2) (𝓡 2) f q.2.1 u), c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) := by
    intro q u c
    have hw : ∀ v (c : ℝ), extendZeroProd R 3 (withHeight R (L v, c)) =
        extendZeroProd r 3 (withHeight r (v, c)) := fun v c =>
      Prod.ext (congrArg (fun w : (ℕ → ℝ) × (Fin 2 → ℝ) => w.1) (hL v))
        ((withHeight_snd _ c).trans
          ((congrArg (fun w : (ℕ → ℝ) × (Fin 2 → ℝ) => ![w.2 0, w.2 1, c]) (hL v)).trans
            (withHeight_snd _ c).symm))
    have hp := hw (e (f q.2.1)) q.2.2
    rw [mfderiv_clm_comp_comp L he hf]
    refine Prod.ext (Prod.ext ?_ (hw _ c)) (hA q _ c)
    exact Prod.ext (congrArg (fun w : (ℕ → ℝ) × (Fin 3 → ℝ) => w.1) hp)
      (Prod.ext (congrArg (fun w : (ℕ → ℝ) × (Fin 3 → ℝ) => w.2) hp) rfl)
  ext z
  constructor
  · rintro ⟨q, hq, u, c, rfl⟩
    exact ⟨(q.1, f q.2.1, q.2.2), hq, _, c, (key q u c).symm⟩
  · rintro ⟨⟨t, x', τ⟩, hq, v, c, rfl⟩
    obtain ⟨x, rfl⟩ := hsurj x'
    obtain ⟨u, rfl⟩ := hdf x v
    exact ⟨(t, x, τ), hq, u, c, key (t, x, τ) u c⟩

end FusionFieldTheory
