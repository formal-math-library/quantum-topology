/-
The transported sign from local constancy of the sign in gauges on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Exists
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Sign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport

/-!
# Transport from node to node

Along a family of representatives for a complex family let the sign in a gauge of a border be
locally constant where the border frames.  Then it is constant along an interval that the border
frames, and from node to node the signs change by the relative signs, so in all by the transported
sign.

## Main results

* `FarFloer.Signs.triangleGaugeSign_eq_of_eventually`: constancy along a framed interval.
* `FarFloer.Signs.triangleGaugeSign_transport_of_eventually`: the transported sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleTargets triangleSections
  triangleForms triangleOperator)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : ℝ → StripRep d X}
  {F : FramedTriple (d := d) Tα Tβ Tγ}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  (hF : F.ExtendsLocally) (hsgn : IsTriangleModelSigns sgn) (hK : IsComplexFamily K)
  (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) K ψ)
  (hev : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∀ {k₀ : ℤ} {G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
    IsTriangleGauge F (r τ₀) x y v k₀ G₀ → ∀ {f : StripBorder d},
    f.IsFraming (triangleOperator (r τ₀) K) (triangleSections d) (triangleTargets d)
      (triangleForms d) →
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∀ k G, IsTriangleGauge F (r τ) x y v k G →
      f.IsFraming (triangleOperator (r τ) K) (triangleSections d) (triangleTargets d)
        (triangleForms d) →
      triangleGaugeSign sgn F (r τ) x y v k G f = triangleGaugeSign sgn F (r τ₀) x y v k₀ G₀ f)

include hF hsgn hK hr hev

/-- **A border that frames along an interval keeps its sign.** -/
theorem triangleGaugeSign_eq_of_eventually {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) {f : StripBorder d}
    (hf : ∀ τ ∈ Icc a b, f.IsFraming (triangleOperator (r τ) K) (triangleSections d)
      (triangleTargets d) (triangleForms d))
    {ka kb : ℤ} {Ga Gb : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hGa : IsTriangleGauge F (r a) x y v ka Ga) (hGb : IsTriangleGauge F (r b) x y v kb Gb) :
    triangleGaugeSign sgn F (r b) x y v kb Gb f = triangleGaugeSign sgn F (r a) x y v ka Ga f := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hex : ∀ τ ∈ Icc a b, ∃ k G, IsTriangleGauge F (r τ) x y v k G := fun τ hτ =>
    (exists_triangle_gauge (Jab := fun _ _ => 0) (Jbc := fun _ _ => 0) (Jac := fun _ _ => 0) hF
      (hr τ (hsub hτ)) hK).imp fun k ⟨G, hG, _⟩ => ⟨G, hG⟩
  choose! k G hG using hex
  set s : ℝ → ℤ := fun τ => triangleGaugeSign sgn F (r τ) x y v (k τ) (G τ) f
  have hcont : ContinuousOn s (Icc a b) := fun τ hτ => by
    refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => s τ) ?_ rfl
    filter_upwards [(hev τ (hsub hτ) (hG τ hτ) (hf τ hτ)).filter_mono (nhdsWithin_mono τ hsub),
      self_mem_nhdsWithin] with t ht htI
    exact ht _ _ (hG t htI) (hf t htI)
  have hl : a ∈ Icc a b := left_mem_Icc.2 hab
  have hrt : b ∈ Icc a b := right_mem_Icc.2 hab
  rw [triangleGaugeSign_eq_triangleGaugeSign (hr b hb) hK hsgn (hG b hrt) hGb (hf b hrt),
    triangleGaugeSign_eq_triangleGaugeSign (hr a ha) hK hsgn (hG a hl) hGa (hf a hl)]
  exact isPreconnected_Icc.constant hcont hrt hl

/-- **The sign in gauges changes by the transported sign.** -/
theorem triangleGaugeSign_transport_of_eventually {k₀ k₁ : ℤ}
    {G₀ G₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f g : StripBorder d} {σ : ℤ}
    (hG₀ : IsTriangleGauge F (r 0) x y v k₀ G₀) (hG₁ : IsTriangleGauge F (r 1) x y v k₁ G₁)
    (hf : f.IsFraming (triangleOperator (r 0) K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hg : g.IsFraming (triangleOperator (r 1) K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hσ : TransportSign (fun τ => triangleOperator (r τ) K) (triangleSections d)
      (triangleTargets d) (triangleForms d) f g σ) :
    triangleGaugeSign sgn F (r 1) x y v k₁ G₁ g =
      σ * triangleGaugeSign sgn F (r 0) x y v k₀ G₀ f := by
  obtain ⟨-, N, t, b, t0, t1, hm, hfr, -, rfl⟩ := hσ
  have ht : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨t0 ▸ hm.monotone (Fin.zero_le i), t1 ▸ hm.monotone (Fin.le_last i)⟩
  have hex : ∀ i, ∃ k G, IsTriangleGauge F (r (t i)) x y v k G := fun i =>
    (exists_triangle_gauge (Jab := fun _ _ => 0) (Jbc := fun _ _ => 0) (Jac := fun _ _ => 0) hF
      (hr _ (ht i)) hK).imp fun k ⟨G, hG, _⟩ => ⟨G, hG⟩
  choose k Γ hΓ using hex
  have hle : ∀ i : Fin (N + 1), t i.castSucc ≤ t i.succ := fun i =>
    hm.monotone Fin.castSucc_lt_succ.le
  have hl : ∀ i : Fin (N + 1), t i.castSucc ∈ Icc (t i.castSucc) (t i.succ) := fun i =>
    left_mem_Icc.2 (hle i)
  have hr' : ∀ i : Fin (N + 1), t i.succ ∈ Icc (t i.castSucc) (t i.succ) := fun i =>
    right_mem_Icc.2 (hle i)
  -- the sign of the border of a segment at its left end
  set P : Fin (N + 1) → ℤ := fun i =>
    triangleGaugeSign sgn F (r (t i.castSucc)) x y v (k i.castSucc) (Γ i.castSucc) (b i)
  have hseg : ∀ i,
      triangleGaugeSign sgn F (r (t i.succ)) x y v (k i.succ) (Γ i.succ) (b i) = P i := fun i =>
    triangleGaugeSign_eq_of_eventually hF hsgn hK hr hev (ht _) (ht _) (hle i) (hfr i) (hΓ _)
      (hΓ _)
  have hstep : ∀ j : Fin N, P j.succ = P j.castSucc *
      relSign (triangleOperator (r (t j.succ.castSucc)) K) (triangleSections d)
        (triangleTargets d) (triangleForms d) (b j.castSucc) (b j.succ) := fun j => by
    rw [← hseg j.castSucc, Fin.succ_castSucc]
    refine triangleGaugeSign_mul_relSign (hr _ (ht _)) hK hsgn (hΓ _) ?_ (hfr _ _ (hl j.succ))
    have := hfr j.castSucc _ (hr' j.castSucc)
    rwa [Fin.succ_castSucc] at this
  have hend : triangleGaugeSign sgn F (r 1) x y v k₁ G₁ (b (Fin.last N)) = P (Fin.last N) := by
    rw [← hseg (Fin.last N), Fin.succ_last]
    have hb : (b (Fin.last N)).IsFraming (triangleOperator (r (t (Fin.last (N + 1)))) K)
        (triangleSections d) (triangleTargets d) (triangleForms d) := by
      have := hfr (Fin.last N) _ (hr' _)
      rwa [Fin.succ_last] at this
    have hG₁' : IsTriangleGauge F (r (t (Fin.last (N + 1)))) x y v k₁ G₁ := t1.symm ▸ hG₁
    rw [← triangleGaugeSign_eq_triangleGaugeSign (hr _ (ht _)) hK hsgn (hΓ _) hG₁' hb, t1]
  have hstart : triangleGaugeSign sgn F (r 0) x y v k₀ G₀ (b 0) = P 0 := by
    have hG₀' : IsTriangleGauge F (r (t (Fin.castSucc 0))) x y v k₀ G₀ := by
      rw [Fin.castSucc_zero, t0]; exact hG₀
    have := triangleGaugeSign_eq_triangleGaugeSign (hr _ (ht _)) hK hsgn (hΓ _) hG₀'
      (hfr 0 _ (hl 0))
    simpa only [P, Fin.castSucc_zero, t0] using this
  have hb0 : (b 0).IsFraming (triangleOperator (r 0) K) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by
    have := hfr 0 _ (hl 0)
    rwa [Fin.castSucc_zero, t0] at this
  have hb1 : (b (Fin.last N)).IsFraming (triangleOperator (r 1) K) (triangleSections d)
      (triangleTargets d) (triangleForms d) := by
    have := hfr (Fin.last N) _ (hr' _)
    rwa [Fin.succ_last, t1] at this
  rw [triangleGaugeSign_mul_relSign (hr 1 (right_mem_Icc.2 zero_le_one)) hK hsgn hG₁ hb1 hg, hend,
    eq_mul_prod_of_step hstep, ← hstart,
    triangleGaugeSign_mul_relSign (hr 0 (left_mem_Icc.2 zero_le_one)) hK hsgn hG₀ hf hb0]
  ring

end FarFloer.Signs

end
