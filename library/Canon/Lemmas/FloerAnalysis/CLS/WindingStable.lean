/-
The winding of a disk about a divisor is stable under uniformly small changes of the disk.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic

/-!
# Stability of the winding about a divisor

A disk in a symmetric product with boundary off the divisor of a point winds about it as often as
every disk close to it in the compact-open topology: a section of the lines along the disk, pushed
orthogonally onto the lines along a nearby disk, is a section along that disk.

## Main results

* `FloerAnalysis.HasWindingAt.eventually_nhds`: the winding is locally constant in the disk.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.DivisorLift

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ} {w : S}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}

/-- **The winding is locally constant.**  The disks near one whose boundary misses the divisor of
`w` wind about it as often as that one. -/
theorem HasWindingAt.eventually_nhds (hn : HasWindingAt w u n)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → w ∉ SymmetricProductSpace.points (diskExtension u z)) :
    ∀ᶠ v in 𝓝 u, HasWindingAt w v n := by
  obtain ⟨G, hG, hGl, hGw⟩ := hn
  have hproj := continuous_divisorProj w
    (SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)) mk_fibres
  set Φ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) × closedBall (0 : ℂ) 1 →
      Fin (d + 1) → ℂ := fun a =>
    divisorProj w SymmetricProductSpace.mk (a.1 a.2) (G a.2) with hΦdef
  have hΦ : Continuous Φ := hproj.comp (continuous_eval.prodMk
    (hG.domRestrict.comp continuous_snd))
  have hΦu : ∀ z : closedBall (0 : ℂ) 1, Φ (u, z) = G z := fun z => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u z)
    obtain ⟨a, -, hGa⟩ := hGl z z.2 p (by rw [hp, diskExtension, dif_pos z.2])
    simp only [hΦdef]
    rw [← hp, divisorProj_apply w mk_fibres, hGa, lineProj,
      pairing_smul_div (coordVec_ne_zero w p)]
  have hne : ∀ z : closedBall (0 : ℂ) 1, G z ≠ 0 := fun z => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z)
    obtain ⟨a, ha, hGa⟩ := hGl z z.2 p hp
    rw [hGa]
    exact smul_ne_zero ha (coordVec_ne_zero w p)
  have h0 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → G z 0 ≠ 0 := fun z hz h => by
    obtain ⟨p, hp, i, hi⟩ := (apply_zero_eq_zero_iff w SymmetricProductSpace.mk_surjective
      (hGl z z.2)).1 h
    exact hu z hz (hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩)
  have h1 : ∀ᶠ v in 𝓝 u, ∀ z ∈ (univ : Set (closedBall (0 : ℂ) 1)), Φ (v, z) ≠ 0 ∧
      (‖(z : ℂ)‖ = 1 → 0 < (Φ (v, z) 0 / G z 0).re) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    refine ((hΦ.tendsto (u, z)).eventually_ne (by simpa [hΦu] using hne z)).and ?_
    by_cases hz : ‖(z : ℂ)‖ = 1
    · have hc : ContinuousAt (fun a => Φ a 0 / G a.2 0) (u, z) :=
        ((continuous_apply 0).comp hΦ).continuousAt.div
          (((continuous_apply 0).comp (hG.domRestrict.comp continuous_snd)).continuousAt)
          (h0 z hz)
      exact ((continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hc)
        (by simp [hΦu, div_self (h0 z hz)]))).mono fun a ha _ => ha
    · exact (((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).tendsto
        (u, z)).eventually_ne hz).mono fun a ha h => absurd h ha
  filter_upwards [h1] with v hv
  set G' : ℂ → Fin (d + 1) → ℂ := fun z =>
    divisorProj w SymmetricProductSpace.mk (diskExtension v z) (G z) with hG'def
  have hG' : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), G' z = Φ (v, ⟨z, hz⟩) := fun z hz => by
    simp [hG'def, hΦdef, diskExtension, mem_closedBall_zero_iff.1 hz]
  have hG'c : ContinuousOn G' (closedBall 0 1) :=
    hproj.comp_continuousOn ((MultiplicityUnique.continuousOn_diskExtension v).prodMk hG)
  refine ⟨G', hG'c, fun z hz p hp => ?_, ?_⟩
  · have hne' := (hv ⟨z, hz⟩ trivial).1
    rw [← hG' z hz, hG'def] at hne'
    simp only [← hp, divisorProj_apply w mk_fibres] at hne'
    simp only [hG'def, ← hp, divisorProj_apply w mk_fibres]
    exact ⟨_, fun h => hne' (by rw [lineProj, h, zero_smul]), rfl⟩
  · refine MultiplicityUnique.hasWinding_of_re_div_pos hGw
      (((continuous_apply 0).comp_continuousOn hG).mono sphere_subset_closedBall)
      (((continuous_apply 0).comp_continuousOn hG'c).mono sphere_subset_closedBall) fun z hz => ?_
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [hG' z hzb]
    exact (hv ⟨z, hzb⟩ trivial).2 hz

end FloerAnalysis
