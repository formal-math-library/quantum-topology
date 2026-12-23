/-
A tube carried through a diffeomorphism into the complement of a surgered knot.
-/
import Canon.Lemmas.Knot.DiscCircle
import Canon.Lemmas.Knot.SolidTorusWinding
import Canon.Lemmas.Knot.TubeSnoc
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Pushed tubes

A thin solid torus of `M` that an orientation preserving diffeomorphism onto `N` puts into the
complement of a knot is carried by an oriented open embedding of that complement to an oriented
tube.  The radial diffeomorphism of the disc keeps the argument and changes the modulus by a
function of the modulus.

## Main results

* `FarFloer.LensSpace.preservesAt_restrictOpens`: the corestriction to an open set.
* `FarFloer.LensSpace.exists_univBall_exp`: the radial diffeomorphism in polar coordinates.
* `FarFloer.LensSpace.exists_pushed_tube`: the pushed tube.
-/

noncomputable section

open Set Knot
open scoped Manifold ContDiff

namespace FarFloer.LensSpace

open Manifold3 (stdOrientationRealComplex)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [T2Space N] in
/-- A map into an open subset preserves the restricted orientation where its composite with the
inclusion preserves the orientation. -/
theorem preservesAt_restrictOpens {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] {o : Manifold.Orientation I X} {oN : Manifold.Orientation (𝓡 3) N}
    {U : TopologicalSpace.Opens N} {g : X → U} {x : X}
    (h : o.PreservesAt oN (Subtype.val ∘ g) x) (hg : MDifferentiableAt I (𝓡 3) g x) :
    o.PreservesAt (oN.restrictOpens U) g x := by
  obtain ⟨A, hA, hAo⟩ := h
  refine ⟨A, fun v => ?_, hAo⟩
  refine (hA v).trans ?_
  rw [mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hg,
    Manifold.mfderiv_opens_subtype_val]
  rfl

/-- The radial diffeomorphism of the disc keeps the argument. -/
theorem exists_univBall_exp {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    ∃ u' : ℝ, ∀ θ : ℝ,
      OpenPartialHomeomorph.univBall (0 : ℂ) ρ (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        Complex.exp ((u' : ℂ) + (θ : ℂ) * Complex.I) := by
  refine ⟨Real.log (ρ * (√(1 + Real.exp u ^ 2))⁻¹) + u, fun θ => ?_⟩
  have hn : ‖Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp u := by
    rw [Complex.norm_exp]
    simp
  rw [univBall_zero_apply hρ, hn, Complex.real_smul, Complex.ofReal_add, add_assoc,
    Complex.exp_add (Real.log _ : ℂ), ← Complex.ofReal_exp, Real.exp_log (by positivity)]

/-- The radial diffeomorphism stays inside the disc. -/
theorem norm_univBall_le {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) ρ w‖ ≤ ρ := by
  have h := (OpenPartialHomeomorph.univBall (0 : ℂ) ρ).map_source
    (x := w) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  rw [OpenPartialHomeomorph.univBall_target _ hρ, mem_ball_zero_iff] at h
  exact h.le

/-- **A pushed tube.**  A diffeomorphism `Φ` that keeps the solid torus of radius `ρ` off the
knot `D` and an oriented open embedding `g` of the complement of `D` carry that solid torus to an
oriented tube. -/
theorem exists_pushed_tube {oY : Manifold.Orientation (𝓡 3) Y}
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {C : Link (𝓡 3) M 1} {TC : Tube C} (hTC : TC.PreservesOrientation oM)
    {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} (hΦ : oM.Preserves oN Φ) {D : Link (𝓡 3) N 1}
    {g : D.complement → Y} (hg : Topology.IsOpenEmbedding g) (hgs : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hgo : (oN.restrictOpens D.complement).Preserves oY g) {ρ : ℝ} (hρ : 0 < ρ)
    (hmem : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ρ → Φ (TC 0 (t, w)) ∈ D.complement) :
    ∃ (J : Link (𝓡 3) Y 1) (TJ : Tube J), TJ.PreservesOrientation oY ∧
      ∀ x : ℝ × ℂ, ∃ hx,
        TJ 0 x = g ⟨Φ (TC 0 (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) ρ x.2)), hx⟩ := by
  obtain ⟨T₁, hT₁, hT₁'⟩ := TC.exists_univBall hTC (R := fun _ => ρ) fun _ => hρ
  have hin : ∀ i p, T₁.mapDiffeo Φ i p ∈ D.complement := fun i p => by
    rw [Tube.mapDiffeo_apply, hT₁', Subsingleton.elim i 0]
    exact hmem _ _ (norm_univBall_le hρ _)
  have hcore : ∀ i t, C.mapDiffeo Φ i t ∈ D.complement := fun i t => by
    rw [← (T₁.mapDiffeo Φ).core]
    exact hin i (t, 0)
  set T₂ := (T₁.mapDiffeo Φ).restrict D.complement hcore hin
  have hbij : ∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡 3) g y) := fun y =>
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo y)).1
  refine ⟨_, T₂.map g hgs hg.injective hbij, fun i x => ?_, fun x => ⟨?_, ?_⟩⟩
  · refine Manifold.Orientation.PreservesAt.comp (f := T₂ i) (g := g) (hgo _) ?_
      (hgs.mdifferentiable (by simp) _) ((T₂.contMDiff_self i).mdifferentiable (by simp) x)
    exact preservesAt_restrictOpens ((hT₁.mapDiffeo hΦ) i x)
      ((T₂.contMDiff_self i).mdifferentiable (by simp) x)
  · exact hmem _ _ (norm_univBall_le hρ _)
  · rw [Tube.map_apply]
    congr 1
    exact Subtype.ext (congrArg Φ (hT₁' 0 x))

end FarFloer.LensSpace
