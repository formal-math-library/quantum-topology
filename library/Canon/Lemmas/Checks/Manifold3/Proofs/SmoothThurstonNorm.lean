/-
The Thurston norm as the least complexity of a smooth surface.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.ThurstonNormValues
import Canon.Lemmas.Links3.Proofs.Manifold.SmoothIrreducible
import Canon.Manifold3.ThurstonNorm.Proofs.RegularLevel
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothDualSurface

/-!
# The Thurston norm and smooth surfaces

In a closed connected oriented smooth 3-manifold smooth surfaces and locally flat ones give the same
Thurston norm: a dual surface is homeomorphic to a regular fibre of a smooth map to the circle,
which is dual to the same class.

## Main results

* `Checks.SurfaceDuality.exists_isLeast_smooth_thurstonNorm`: the norm of a class is the least
  complexity of a smoothly embedded closed surface that represents it.
-/

open AlgebraicTopology Manifold3 Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SurfaceDuality

/-- A smooth surface that is a closed subset is a locally flat one. -/
theorem isProperSubmanifold_of_isSmoothSurface {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Set N} (hS : IsSmoothSurface S)
    (hc : IsClosed S) : TopManifold.IsProperSubmanifold 3 2 S :=
  ⟨by norm_num, hc, fun x hx =>
    let ⟨Φ, hxΦ, hΦ⟩ := hS x hx
    .inl ⟨Φ.toOpenPartialHomeomorph, hxΦ, hΦ⟩⟩

/-- The fibre over `1` of a smooth map to the circle that is regular there is a smooth surface. -/
theorem isSmoothSurface_fibre {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {f : N → Circle}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (f x : ℂ))
    (hreg : ∀ x, f x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y : ℂ).im) x ≠ 0) :
    IsSmoothSurface {x | f x = 1} := by
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (f x : ℂ).im :=
    Complex.imCLM.contDiff.contMDiff.comp hf
  have key (x : N) : f x = 1 ↔ 0 < (f x : ℂ).re ∧ (f x : ℂ).im = 0 := by
    refine ⟨fun h => by simp [h], fun ⟨h0, h1⟩ => Circle.ext (Complex.ext ?_ h1)⟩
    have h2 := Complex.normSq_apply (f x : ℂ)
    rw [Circle.normSq_coe, h1] at h2
    change _ = (1 : ℝ)
    nlinarith
  have hU : IsOpen {x | 0 < (f x : ℂ).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hf.continuous)
  have h := Published3.Links.SmoothIrreducible.isSmoothSurface_regularZeros hU him.contMDiffOn
    fun x hx h0 => hreg x ((key x).2 ⟨hx, h0⟩)
  rwa [show {x | f x = 1} = {x | x ∈ {x | 0 < (f x : ℂ).re} ∧ (f x : ℂ).im = 0} from
    Set.ext key]

/-- A class of degree one has a dual surface of least complexity that is a regular fibre of a smooth
map to the circle. -/
theorem exists_regular_fibre {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) {m : ℕ} (hm : thurstonNormOfHom φ = m) :
    ∃ f : C(N, Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) ∧
      (∀ x, f x = 1 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (f y : ℂ).im) x ≠ 0) ∧
      IsDualSurface φ {x | f x = 1} ∧ Surface.HasChiMinus {x | f x = 1} m := by
  obtain ⟨S, hS, hc⟩ : ∃ S : Set N, IsDualSurface φ S ∧ Surface.HasChiMinus S m := by
    by_contra! h
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ thurstonNormOfHom φ :=
      le_iInf₂ fun S c => le_iInf₂ fun hS hc => by
        have h1 : (m : ℕ∞) ≤ c :=
          hm.symm.le.trans (iInf_le_of_le S (iInf_le_of_le c (iInf₂_le_of_le hS hc le_rfl)))
        exact_mod_cast lt_of_le_of_ne (by exact_mod_cast h1 : m ≤ c) fun e => h S hS (e ▸ hc)
    rw [hm] at hle
    exact absurd (show m + 1 ≤ m by exact_mod_cast hle) (by omega)
  obtain ⟨f, hf, hreg, hw, -, hc'⟩ := hS.exists_smooth hc
  refine ⟨f, hf, fun x hx h0 => ?_, isDualSurface_of_regular hf 1 (fun x hx => ?_) hw, hc'⟩
  · obtain ⟨v, -, hv⟩ := hreg x hx
    exact hv (DFunLike.congr_fun h0 v)
  · obtain ⟨v, hv0, hv⟩ := hreg x hx
    exact ⟨v, hv0, by rwa [angularSpeed_eq_mfderiv_im hx]⟩

variable {M : BordismB.ClosedOrientedManifold (2 + 1)} [PathConnectedSpace M.carrier]

/-- **The Thurston norm is the least complexity of a smooth surface.**  In a closed connected
oriented smooth 3-manifold the norm of a class in second homology is the least complexity of a
smoothly embedded closed oriented surface that represents the class. -/
theorem exists_isLeast_smooth_thurstonNorm (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) :
    ∃ m : ℕ, thurstonNorm α = m ∧ IsLeast {c : ℕ | ∃ S : Set M.carrier, IsClosed S ∧
      IsSmoothSurface S ∧ IsSurfaceClass S α ∧ Surface.HasChiMinus S c} m := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (thurstonNorm_ne_top α)
  refine ⟨m, hm.symm, ?_, fun c ⟨S, hSc, hS, hα, hc⟩ => ?_⟩
  · obtain ⟨x₀⟩ : Nonempty M.carrier := inferInstance
    obtain ⟨γ, hγ⟩ := exists_isPoincareDual_of_class M α
    have : IsManifold (𝓡 3) ∞ M.carrier := inferInstance
    have : T2Space (Manifold.OverHalfSpace 3 M.carrier) := inferInstanceAs (T2Space M.carrier)
    have : CompactSpace (Manifold.OverHalfSpace 3 M.carrier) :=
      inferInstanceAs (CompactSpace M.carrier)
    let y₀ : Manifold.OverHalfSpace 3 M.carrier := x₀
    let φ : FundamentalGroup (Manifold.OverHalfSpace 3 M.carrier) y₀ →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ)
    have hφ : thurstonNormOfHom φ = m :=
      (thurstonNorm_eq_thurstonNormOfHom hγ x₀).symm.trans hm.symm
    obtain ⟨f, hf, hreg, hd, hc⟩ := exists_regular_fibre φ hφ
    let D : M.carrier ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ Manifold.OverHalfSpace 3 M.carrier :=
      Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞
    refine ⟨{x | f x = 1}, isClosed_singleton.preimage f.continuous, ?_,
      (isSurfaceClass_of_isDualSurface hγ (fun _ => rfl) hd hc).2, hc⟩
    have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (f (D y) : ℂ).im :=
      Complex.imCLM.contDiff.contMDiff.comp (hf.comp D.contMDiff)
    refine isSmoothSurface_fibre (f := fun x => f (D x)) (hf.comp D.contMDiff) fun x hx h0 =>
      hreg (D x) hx ?_
    have he : (fun y => (f y : ℂ).im) = (fun y => (f (D y) : ℂ).im) ∘ D.symm :=
      funext fun y => by rw [Function.comp_apply, D.apply_symm_apply]
    rw [he, mfderiv_comp (I' := 𝓡 3) (D x) (him.mdifferentiableAt (by simp))
      (D.symm.contMDiff.mdifferentiableAt (by simp)), D.symm_apply_apply]
    exact (congrArg (ContinuousLinearMap.comp · _) h0).trans (ContinuousLinearMap.zero_comp _)
  · have := iInf₂_le_of_le (f := fun (S : Set M.carrier) (c : ℕ) =>
      ⨅ (_ : TopManifold.IsProperSubmanifold 3 2 S) (_ : IsSurfaceClass S α)
        (_ : Surface.HasChiMinus S c), (c : ℕ∞)) S c
      (iInf₂_le_of_le (isProperSubmanifold_of_isSmoothSurface hS hSc) hα (iInf_le _ hc))
    exact_mod_cast hm.le.trans this

end Checks.SurfaceDuality
