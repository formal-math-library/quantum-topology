/-
The class of an embedded closed disc with one side on each family.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ConformalChart

/-!
# Classes of embedded bigons

An embedded closed disc in a pointed diagram with one arc of its circle on a lower circle and the
other on an upper circle, and the rest of two generators outside, carries a holomorphic disc in
one of the two directions, so a class with the indicator of the disc as domain.

## Main results

* `FloerAnalysis.BP.exists_class_of_embedded_bigon`: the class, in one direction or the other.
-/

open Set Metric Complex Filter Topology SymmetricProductSpace HeegaardFloer
open HeegaardFloer.ModelDisk FloerAnalysis.NICE
open scoped Real

noncomputable section

namespace FloerAnalysis.BP

/-- **The class of an embedded bigon.**  Its direction is that of the circle of the disc, read in
a conformal chart, so one of the two. -/
theorem exists_class_of_embedded_bigon (D : PointedDiagram) {e : ℂ → D.Surface}
    (he : ContinuousOn e (closedBall 0 1)) (hinj : InjOn e (closedBall 0 1))
    {x y : D.Generator} {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 2 * π)
    {R : Multiset D.Surface} (hR : ∀ q ∈ R, q ∉ e '' closedBall 0 1)
    (hx : points x.1 = e (circlePoint t₀) ::ₘ R) (hy : points y.1 = e (circlePoint t₁) ::ₘ R)
    {i j : Fin D.d} (hi : ∀ ζ ∈ arc t₀ t₁, e ζ ∈ range (D.lower i))
    (hj : ∀ ζ ∈ arc t₁ (t₀ + 2 * π), e ζ ∈ range (D.upper j))
    (hi' : ∀ ζ ∈ arc t₀ t₁, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ range (D.lower i) → ξ ∈ arc t₀ t₁)
    (hj' : ∀ ζ ∈ arc t₁ (t₀ + 2 * π), ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
      e ξ ∈ range (D.upper j) → ξ ∈ arc t₁ (t₀ + 2 * π))
    {f : D.Surface → ℤ}
    (hf₁ : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), q ∈ e '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      q ∉ e '' closedBall 0 1 → f q = 0) :
    (∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) ∨
      ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 x.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f := by
  have : Nonempty D.Surface := ⟨e 0⟩
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ he hinj
  obtain ⟨C, hK, -, hS⟩ := exists_discChart he hinj ho hne
  have hp : IsParametrisationOf C e := ⟨he, hinj, hK.image_eq, hS.image_eq⟩
  set P := Cells.cellPair D
  have harc : ∀ {u v : ℝ}, arc u v ⊆ closedBall (0 : ℂ) 1 := fun {u v} z hz =>
    mem_closedBall_zero_iff.2 (norm_of_mem_arc hz).le
  have hc := hp.continuousOn_coord.mono sphere_subset_closedBall
  obtain ⟨ψ, hψ, hcase⟩ := exists_circle_angles hc hp.mapsTo_sphere
    (hp.injOn_coord.mono sphere_subset_closedBall) t₀
  have hm0 : t₀ ∈ Icc t₀ (t₀ + 2 * π) := left_mem_Icc.2 (by linarith [Real.pi_pos])
  have hm1 : t₁ ∈ Icc t₀ (t₀ + 2 * π) := ⟨h01.le, h10.le⟩
  have hm2 : t₀ + 2 * π ∈ Icc t₀ (t₀ + 2 * π) := right_mem_Icc.2 (by linarith [Real.pi_pos])
  have hpt : ∀ t ∈ Icc t₀ (t₀ + 2 * π), C.param (circlePoint (ψ t)) = e (circlePoint t) :=
    fun t ht => by
      rw [hψ t ht]
      exact (hp.param_coord (by simp [norm_circlePoint])).2
  have hR' : ∀ q ∈ R, q ∉ C.param '' closedBall 0 1 := by rwa [hp.image_closedBall]
  have hs := hp.side (harc (u := t₀) (v := t₁)) hi
  have ht := hp.side (harc (u := t₁) (v := t₀ + 2 * π)) hj
  have hs' := hp.side_open (harc (u := t₀) (v := t₁)) (isClosed_circles P false i) hi'
  have ht' := hp.side_open (harc (u := t₁) (v := t₀ + 2 * π)) (isClosed_circles P true j) hj'
  have hsub₀ : Icc t₀ t₁ ⊆ Icc t₀ (t₀ + 2 * π) := Icc_subset_Icc le_rfl h10.le
  have hsub₁ : Icc t₁ (t₀ + 2 * π) ⊆ Icc t₀ (t₀ + 2 * π) := Icc_subset_Icc h01.le le_rfl
  have hclass : ∀ {u v : D.Generator}
      (M : BigonModel (range ∘ D.lower) (range ∘ D.upper) u.1 v.1), M.chart = C →
      ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) u.1 v.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f := by
    intro u v M hM
    obtain ⟨w, hW, -, hdom, -⟩ := exists_singleton_bigon M (isClosed_circles P false)
      (isClosed_circles P true) (pairwise_disjoint_circles P false)
      (pairwise_disjoint_circles P true) P.dense_off (f := f)
      (fun q hq h => hf₁ q hq (hp.image_ball ▸ hM ▸ h))
      (fun q hq h => hf₀ q hq (hp.image_closedBall ▸ hM ▸ h))
    exact ⟨_, hdom⟩
  rcases hcase with ⟨hmono, hend⟩ | ⟨hanti, hend⟩
  · have l0 := hmono hm0 hm1 h01
    have l1 := hmono hm1 hm2 h10
    rw [image_arc_of_mono hc (fun u hu => hψ u (hsub₀ hu)) (hmono.monotoneOn.mono hsub₀) h01.le
      (by linarith)] at hs hs'
    rw [image_arc_of_mono hc (fun u hu => hψ u (hsub₁ hu)) (hmono.monotoneOn.mono hsub₁) h10.le
      (by linarith), hend] at ht ht'
    exact Or.inl (hclass (u := x) (v := y) ⟨C, ψ t₀, ψ t₁, l0, by linarith, x.2.1, x.2.2, R, hR',
      by rw [hpt t₀ hm0, hx], by rw [hpt t₁ hm1, hy], i, j, hs, ht, hs', ht'⟩ rfl)
  · have l0 := hanti hm0 hm1 h01
    have l1 := hanti hm1 hm2 h10
    rw [image_arc_of_anti hc (fun u hu => hψ u (hsub₀ hu)) (hanti.antitoneOn.mono hsub₀) h01.le
      (by linarith)] at hs hs'
    rw [image_arc_of_anti hc (fun u hu => hψ u (hsub₁ hu)) (hanti.antitoneOn.mono hsub₁) h10.le
      (by linarith), ← Corners.arc_add_two_pi, ← hend] at ht ht'
    exact Or.inr (hclass (u := y) (v := x) ⟨C, ψ t₁, ψ t₀, l0, by linarith, y.2.1, y.2.2, R, hR',
      by rw [hpt t₁ hm1, hy], by rw [hpt t₀ hm0, hx], i, j, hs, ht, hs', ht'⟩ rfl)

end FloerAnalysis.BP
