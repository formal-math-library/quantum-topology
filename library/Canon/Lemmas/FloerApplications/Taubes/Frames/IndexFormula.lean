/-
The index of the normal operator of an immersed curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameSections
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Surface.IndexSum

/-!
# The index formula

The normal operator of an immersed holomorphic curve is a Fredholm operator, whose index is the sum
of the relative Chern number, the degree of the normal bundle and the indices of the ends, all in
one trivialisation of the contact planes near the orbits.

## Main result

* `FarFloer.Taubes.index_normalOperator`: the index formula.
-/

universe u

open EmbeddedContact Manifold3
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {C : v.Domain → Set M} {m : v.Domain → ℕ} {n c : ℤ}

/-- **The index formula** for the normal operator of an immersed curve. -/
theorem index_normalOperator [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z))
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hC : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (m p) ∧
      ∀ y ∈ C p, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1)
    (hc : HasRelativeChernNumber α ψ v c) (hd : HasLineDegree α J ψ v (normalPart α J v) n)
    {i : v.Domain → ℤ} (hz : ∀ p ∈ v.punctures, HasOrbitIndex α J ψ (C p) (m p) (i p))
    {f : Border (SectionAlong fun _ : Unit => v) (FormAlong fun _ : Unit => v)}
    (hf : f.IsFraming (normalOperator α J (fun _ : Unit => v) 0)
      (normalSections α J fun _ : Unit => v) (normalTargets α J fun _ : Unit => v)
      (normalForms fun _ : Unit => v)) :
    (f.n : ℤ) - f.m = c + n + ∑ p ∈ v.punctures, (σ p : ℤ) * i p := by
  have : CompactSpace v.Domain := hv.1
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have hψC (p) (hp : p ∈ v.punctures) : IsFrameOn α ψ (C p) := (hz p hp).2.1
  have h : IsEndFrame α J v σ ψ := ⟨hψ, hψα, fun p hp => ⟨_, _, hC p hp⟩⟩
  obtain ⟨φ, x, τ, θ, i', hφ, hx, hA⟩ := h.exists_flow hα hn hJ fun p hp =>
    ⟨(hC p hp).1, hψC p hp, (hC p hp).2⟩
  have hP := punctures_nonempty hα hJ hv
  obtain ⟨k, e, he, rfl⟩ := hd.exists_isLineFrame hα hJ hv hP (isLineField_normalPart hα hJ hv hi) σ
  obtain ⟨k', e', he', rfl⟩ := (hasLineDegree_contactPart hα hJ hc).exists_isLineFrame hα hJ hv hP
    (isLineField_contactPart hα hJ) σ
  have hCψ (p) (hp : p ∈ v.punctures) := And.intro (hC p hp).1 (hψC p hp)
  obtain ⟨X, hX⟩ := exists_isSurfaceField hα hn hJ hv hi hCψ hψ hψα he he'
  obtain ⟨T, hT, hTf⟩ := exists_isSurfacePotential_normalOperator hα hn hJ hv hi hC hψ hψα he hX hφ
    hx
  have h1 := hasSurfaceIndex_sum hX hT fun p hp => hasLoopIndex_turnedLoop (hA p hp).2 (k p) (θ p)
  obtain ⟨h2, h3, h4⟩ := bijOn_frameSection hα hn hJ hv hi hCψ hψ hψα he hX
  have h5 := hasSurfaceIndex_of_isFraming hα hJ he.ne_zero hX.ne_zero (T := T) (fun g hg => ?_) h2
    h3 h4 hf
  · obtain ⟨_, -, -, h6⟩ := hasSurfaceIndex_iff.1 h1
    obtain ⟨_, -, -, h7⟩ := hasSurfaceIndex_iff.1 h5
    rw [← h7, h6, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hA p hp).1.eq_of_eqOn hα hJ (hz p hp) fun _ _ => rfl, Pi.sub_apply]
    ring
  · have h0 (L : ℂ →L[ℝ] ℂ) : ((0 : ℝ) / 2) • L = 0 := by
      ext1 w
      simp
    exact (hTf 0 g hg.2.1).trans (congrArg (fun T => frameForm α J v e X (surfaceOperator v X T g))
      (funext fun z => (congrArg (T z - ·) (h0 _)).trans (sub_zero _)))

end FarFloer.Taubes
