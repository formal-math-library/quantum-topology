/-
Disks with constant boundary that avoid the divisor of a point.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiskFilling
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.SphereFilling
import Canon.Lemmas.FloerAnalysis.CLS.TubePaths

/-!
# Disks away from a divisor

The symmetric product of the punctured surface is the complement of the divisor of the puncture.
So when every sphere in it is null homotopic, a disk with constant boundary that avoids the
divisor is homotopic to the constant relative to the boundary.

## Main results

* `FloerAnalysis.DomainDetermines.homotopicRel_const_of_avoiding`: the disks.
-/

open Set Metric Topology

noncomputable section

namespace FloerAnalysis.DomainDetermines

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

variable [T2Space S]

/-- When every sphere in the symmetric product of the punctured surface is null homotopic, a
disk with constant boundary off the divisor of the puncture is homotopic to the constant
relative to the boundary. -/
theorem homotopicRel_const_of_avoiding (o : S)
    (h : ∀ f : C(sphere (0 : ℂ × ℝ) 1, SymmetricProductSpace (puncture o) d),
      ∃ c, f.Homotopic (ContinuousMap.const _ c))
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (hv : ∀ z, o ∉ SymmetricProductSpace.points (v z)) {x : SymmetricProductSpace S d}
    (hx : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z = x) :
    v.HomotopicRel (ContinuousMap.const _ x) {z | ‖(z : ℂ)‖ = 1} := by
  have hι := DivisorAvoid.isEmbedding_map_val (d := d) (p := o)
  have hmem : ∀ z, v z ∈ range (SymmetricProductSpace.map ((↑) : puncture o → S)) := fun z => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (v z)
    have hne : ∀ k, p k ∈ puncture o := fun k hk => hv z (by
      rw [← hp, SymmetricProductSpace.mem_points_mk]
      exact ⟨k, hk⟩)
    exact ⟨SymmetricProductSpace.mk fun k => ⟨p k, hne k⟩,
      (SymmetricProductSpace.map_mk _ _).trans hp⟩
  choose g hg using hmem
  have hgc : Continuous g := hι.isInducing.continuous_iff.2 (v.continuous.congr fun z => (hg z).symm)
  have hgx : ∀ z z' : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ‖(z' : ℂ)‖ = 1 → g z = g z' :=
    fun z z' hz hz' => hι.injective (by rw [hg, hg, hx z hz, hx z' hz'])
  obtain ⟨z₁, hz₁⟩ : ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 := ⟨⟨1, by simp⟩, by simp⟩
  obtain ⟨H⟩ := homotopicRel_const_of_sphere h ⟨g, hgc⟩ (y := g z₁) fun z hz => hgx z z₁ hz hz₁
  refine ⟨(H.compContinuousMap ⟨_, continuous_map_subtype (d := d) (puncture o)⟩).cast ?_ ?_⟩
  · exact ContinuousMap.ext fun z => hg z
  · exact ContinuousMap.ext fun z => (hg z₁).trans (hx z₁ hz₁)

end FloerAnalysis.DomainDetermines
