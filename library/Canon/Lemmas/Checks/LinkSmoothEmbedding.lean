/-
Links are the smooth embeddings of a disjoint union of circles.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion

/-!
# Links as smooth embeddings of a disjoint union of circles

`Knot.Link` describes a link with `n` components by `n` smooth periodic curves.  The textbook
notion is a smooth embedding of the manifold `S¹ ⊔ ⋯ ⊔ S¹`.  The two agree: composition with the
exponential `ℝ → S¹` on each circle is a bijection from the smooth embeddings, in Mathlib's sense,
to the links.

## Main results

* `Checks.LinkEmbedding.exists_link_iff_isSmoothEmbedding`: a map of the circles comes from a link
  exactly when it is a smooth embedding.
* `Checks.LinkEmbedding.exists_equiv_isSmoothEmbedding`: the bijection.
-/

open Set Function Manifold Knot
open scoped Manifold ContDiff Topology

namespace Checks.LinkEmbedding

attribute [local instance] FieldTheoryResults.RTDefect.sigmaChartedSpace

variable {n : ℕ}

/-- The disjoint union of `n` circles is a smooth manifold. -/
theorem isManifold_circles :
    IsManifold (𝓡 1) ∞ (Σ _ : Fin n, Circle) :=
  FieldTheoryResults.RTDefect.isManifold_sigmaChartedSpace _ _

/-- The exponential onto one of the circles is a local diffeomorphism to their disjoint union. -/
theorem isLocalDiffeomorph_exp (i : Fin n) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞
      fun t => (⟨i, Circle.exp t⟩ : Σ _ : Fin n, Circle) := fun t =>
  .comp (hf := isLocalDiffeomorph_circleExp t)
    (hg := FieldTheoryResults.RTDefect.isLocalDiffeomorph_sigmaMk (fun _ : Fin n => Circle) (𝓡 1) i _)

/-- Every point of the disjoint union lies on the exponential curve of its circle. -/
theorem exists_eq_exp (p : Σ _ : Fin n, Circle) : ∃ i t, p = ⟨i, Circle.exp t⟩ := by
  obtain ⟨i, z⟩ := p
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨i, t, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- A map of the circles is smooth exactly when its curves are. -/
theorem contMDiff_iff {g : (Σ _ : Fin n, Circle) → M} :
    ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ g ↔
      ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t => g ⟨i, Circle.exp t⟩ := by
  refine ⟨fun h i => h.comp (isLocalDiffeomorph_exp i).contMDiff, fun h p => ?_⟩
  obtain ⟨i, t, rfl⟩ := exists_eq_exp p
  have hp := isLocalDiffeomorph_exp i t
  have h1 := ContMDiffAt.comp _ (h i _) hp.localInverse_contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hp.localInverse_eventuallyEq_right] with y hy
  exact congrArg g hy.symm

/-- For a smooth map of the circles, the differential is injective exactly when the velocities of
its curves vanish nowhere. -/
theorem injective_mfderiv_iff {g : (Σ _ : Fin n, Circle) → M}
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ g) (i : Fin n) (t : ℝ) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, E) g ⟨i, Circle.exp t⟩) ↔
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => g ⟨i, Circle.exp t⟩) t ≠ 0 := by
  have hp := isLocalDiffeomorph_exp i t
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] E := mfderiv (𝓡 1) 𝓘(ℝ, E) g ⟨i, Circle.exp t⟩
  let B : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := hp.mfderivToContinuousLinearEquiv (by simp)
  have hAB : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => g ⟨i, Circle.exp t⟩) t =
      A.comp (B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    mfderiv_comp t (hg.mdifferentiableAt (by simp) (x := ⟨i, Circle.exp t⟩))
      (hp.mdifferentiableAt (by simp))
  rw [hAB]
  change Injective A ↔ A.comp (B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≠ 0
  constructor
  · intro h h0
    have h1 : A (B 1) = 0 := congrArg (fun T : ℝ →L[ℝ] E => T 1) h0
    exact one_ne_zero (B.injective ((h (h1.trans (map_zero A).symm)).trans (map_zero B).symm))
  · intro h
    refine injective_of_ne_zero_of_finrank_eq_one (by simp) fun h0 => h ?_
    rw [h0, ContinuousLinearMap.zero_comp]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Links are smooth embeddings.** A map of the disjoint union of `n` circles into a Hausdorff
manifold is the map of a link exactly when it is a smooth embedding. -/
theorem exists_link_iff_isSmoothEmbedding {g : (Σ _ : Fin n, Circle) → M} :
    (∃ L : Link 𝓘(ℝ, E) M n, ∀ i t, L i t = g ⟨i, Circle.exp t⟩) ↔
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ g := by
  have := isManifold_circles (n := n)
  rw [isSmoothEmbedding_iff_injective_mfderiv (by simp)]
  constructor
  · rintro ⟨L, hL⟩
    have hLi : ∀ i, L i = fun t => g ⟨i, Circle.exp t⟩ := fun i => funext (hL i)
    have hg : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ g := contMDiff_iff.2 fun i => hLi i ▸ L.contMDiff i
    refine ⟨hg, fun p p' h => ?_, fun p => ?_⟩
    · obtain ⟨i, s, rfl⟩ := exists_eq_exp p
      obtain ⟨j, t, rfl⟩ := exists_eq_exp p'
      rw [← hL, ← hL] at h
      obtain ⟨rfl, k, hk⟩ := L.injective h
      rw [(Circle.exp_eq_exp (x := s) (y := t)).2 ⟨k, by linarith⟩]
    · obtain ⟨i, t, rfl⟩ := exists_eq_exp p
      exact (injective_mfderiv_iff hg i t).2 (hLi i ▸ L.mfderiv_ne_zero i t)
  · rintro ⟨hg, hinj, hd⟩
    refine ⟨⟨fun i t => g ⟨i, Circle.exp t⟩, contMDiff_iff.1 hg, fun i t => ?_, fun i t =>
      (injective_mfderiv_iff hg i t).1 (hd _), fun i j s t h => ?_⟩, fun _ _ => rfl⟩
    · simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
    · have h1 := hinj h
      obtain rfl : i = j := congrArg Sigma.fst h1
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (eq_of_heq (Sigma.mk.inj h1).2)
      exact ⟨rfl, k, by linarith⟩

/-- **The links with `n` components are the smooth embeddings of the disjoint union of `n`
circles**: on each circle the link runs through the embedding along the exponential. -/
theorem exists_equiv_isSmoothEmbedding :
    ∃ e : Link 𝓘(ℝ, E) M n ≃
        {g : (Σ _ : Fin n, Circle) → M // IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ g},
      ∀ L i t, (e L).1 ⟨i, Circle.exp t⟩ = L i t := by
  have hex : ∀ L : Link 𝓘(ℝ, E) M n, ∃ g : (Σ _ : Fin n, Circle) → M,
      ∀ i t, L i t = g ⟨i, Circle.exp t⟩ := fun L =>
    ⟨fun p => circleDescent (L p.1) p.2, fun i t => (circleDescent_exp (L.periodic i) t).symm⟩
  choose f hf using hex
  refine ⟨Equiv.ofBijective
    (fun L => ⟨f L, exists_link_iff_isSmoothEmbedding.1 ⟨L, hf L⟩⟩) ⟨fun L L' h => ?_, ?_⟩,
    fun L i t => (hf L i t).symm⟩
  · refine Link.ext fun i t => ?_
    rw [hf, hf]
    exact congrFun (congrArg Subtype.val h) _
  · rintro ⟨g, hg⟩
    obtain ⟨L, hL⟩ := exists_link_iff_isSmoothEmbedding.2 hg
    refine ⟨L, Subtype.ext (funext fun p => ?_)⟩
    obtain ⟨i, t, rfl⟩ := exists_eq_exp p
    exact (hf L i t).symm.trans (hL i t)

end Checks.LinkEmbedding
