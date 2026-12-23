/-
The intersection number of two surfaces over punctured discs near one closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Index.DiscLog
import Canon.Lemmas.EmbeddedContact.Index.TubeChart
import Canon.Lemmas.EmbeddedContact.Index.TwoEnds

/-!
# The intersection number of two punctured discs near a closed orbit

Two surfaces over punctured discs, with ends at the same side of one closed orbit, of which the
second one keeps away from the orbit, meet as often as it turns round the orbit near the puncture,
times the multiplicity of the first one.

## Main results

* `EmbeddedContact.IsTubeChart.hasIntersectionNumber`: the intersection number.
-/

open BorderedFloer.Strips.Adjunction (HasOrder)
open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {γ : ℝ → M} {Ψ : ℝ × ℂ → M} {T ρ δ : ℝ} {N : Set M} {κ η : M → ℂ}

/-- **The intersection number of two punctured discs** near a closed orbit. -/
theorem IsTubeChart.hasIntersectionNumber [T2Space M] [T2Space D] [T2Space D']
    [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D'] (h : IsTubeChart γ Ψ ρ N κ η)
    (hΨ : IsOrbitTube α γ T Ψ) (hδ : 0 < δ) (hδρ : 5 * δ < ρ) {p : D} {p' : D'} {R R' : ℝ}
    (hR : 0 < R) (hR' : 0 < R') (hφ : IsPuncturedDisc (discCoordinate p R) (puncturedDisc p R))
    (hφ' : IsPuncturedDisc (discCoordinate p' R') (puncturedDisc p' R')) {f : D → ℝ × M}
    {f' : D' → ℝ × M} (hf : ContinuousOn f (puncturedDisc p R))
    (hf' : ContinuousOn f' (puncturedDisc p' R'))
    (hfN : ∀ z ∈ puncturedDisc p R, (f z).2 ∈ N ∧ ‖η (f z).2‖ < δ)
    (hfN' : ∀ w ∈ puncturedDisc p' R', (f' w).2 ∈ N) {n n' k : ℤ} (hn : 0 < n * n')
    (hnf : HasOrder (fun ζ => κ (f ((chartAt ℂ p).symm ζ)).2) (chartAt ℂ p p) n)
    (hnf' : HasOrder (fun ζ => κ (f' ((chartAt ℂ p').symm ζ)).2) (chartAt ℂ p' p') n')
    (hk : HasOrder (fun ζ => η (f' ((chartAt ℂ p').symm ζ)).2) (chartAt ℂ p' p') k)
    (hη1 : ∀ w ∈ puncturedDisc p' R', 1 / 2 ≤ ‖discCoordinate p' R' w‖ → δ ≤ (η (f' w).2).re)
    (hη0 : ∀ᶠ w in 𝓝[≠] p', δ ≤ ‖η (f' w).2‖)
    (hlim : ∀ c : ℝ, ∀ᶠ z in 𝓝[≠] p, n * (f z).1 < c)
    (hH : ∀ z ∈ puncturedDisc p R, ∀ w ∈ puncturedDisc p' R', 1 / 2 ≤ ‖discCoordinate p R z‖ →
      n * (f' w).1 < n * (f z).1) :
    HasIntersectionNumber α (puncturedDisc p R ×ˢ puncturedDisc p' R') f f' (-k * n.natAbs) := by
  obtain ⟨n₁, x, hn₁, hx, hXx⟩ := hφ.exists_exp hR (X := fun z => κ (f z).2)
    (h.continuousOn_angle.comp hf.snd fun z hz => (hfN z hz).1) fun z hz => h.ne_zero (hfN z hz).1
  obtain rfl := hnf.unique hn₁
  obtain ⟨n₂, y, hn₂, hy, hYy⟩ := hφ'.exists_exp hR' (X := fun w => κ (f' w).2)
    (h.continuousOn_angle.comp hf'.snd hfN') fun w hw => h.ne_zero (hfN' w hw)
  obtain rfl := hnf'.unique hn₂
  obtain ⟨g, hg, hgb⟩ := exists_exp_of_hasOrder (X := fun w => η (f' w).2) hk hR'
  obtain ⟨r, hr0, hr⟩ := exists_forall_norm_le hR' (hη0.and hgb)
  -- the points and their heights in coordinates
  have hcoord {q : ℝ × M} (hq : q.2 ∈ N) {ζ w : ℂ} {k : ℤ} (h0 : ζ ≠ 0)
      (he : κ q.2 = ζ ^ k * Complex.exp w) : k * Real.log ‖ζ‖ + (w + q.1).re = q.1 ∧
        q = cylinderPoint Ψ (ζ ^ k * Complex.exp (w + q.1), η q.2) := by
    have h1 := h.cylinderPoint_eq hq q.1
    have h2 : (Real.exp q.1 : ℂ) * κ q.2 = ζ ^ k * Complex.exp (w + q.1) := by
      rw [he, Complex.exp_add, Complex.ofReal_exp]
      ring
    rw [h2] at h1
    refine ⟨?_, h1.symm⟩
    have h3 := (Complex.log_re _).symm.trans (congrArg Prod.fst h1)
    rwa [norm_mul, norm_zpow, Complex.norm_exp, Real.log_mul (zpow_ne_zero _
      (norm_ne_zero_iff.2 h0)) (Real.exp_pos _).ne', Real.log_exp, Real.log_zpow] at h3
  have hfc {z : D} (hz : z ∈ puncturedDisc p R) :=
    hcoord (hfN z hz).1 (hφ.bijOn.mapsTo hz).1 (hXx z hz)
  have hfc' {w : D'} (hw : w ∈ puncturedDisc p' R') :=
    hcoord (hfN' w hw) (hφ'.bijOn.mapsTo hw).1 (hYy w hw)
  refine (hΨ.hasIntersectionNumber_ends h.injOn hδ hδρ hφ hφ' hn
    (x := fun z => x z + (f z).1) (a := fun z => η (f z).2) (y := fun w => y w + (f' w).1)
    (b := fun w => η (f' w).2) (hx.add (Complex.continuous_ofReal.comp_continuousOn hf.fst))
    (h.continuousOn.comp hf.snd fun z hz => (hfN z hz).1)
    (hy.add (Complex.continuous_ofReal.comp_continuousOn hf'.fst))
    (h.continuousOn.comp hf'.snd hfN') hg (fun c => ?_) (fun z hz w hw hz1 => ?_)
    (fun z hz => (hfN z hz).2) (fun w hw => h.norm_lt (hfN' w hw)) hη1 hr0 hr).congr
      (fun r hr => (hfc hr.1).2.symm) fun r hr => (hfc' hr.2).2.symm
  · obtain ⟨s, hs, hsc⟩ := exists_forall_norm_le hR (hlim c)
    exact ⟨s, hs, fun z hz hzs => by
      rw [(hfc hz).1]
      exact hsc z hz hzs.le⟩
  · rw [(hfc hz).1, (hfc' hw).1]
    exact hH z hz w hw hz1

end EmbeddedContact
