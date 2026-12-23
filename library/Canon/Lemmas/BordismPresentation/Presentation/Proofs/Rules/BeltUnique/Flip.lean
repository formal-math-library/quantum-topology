/-
A function changes sign along a curve which crosses its separating level transversally.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Visits
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Corner

/-!
# Crossing a separating level

A continuous function of a surface whose level is a curve, each point of which is a limit of both
sides, changes its sign along every curve at each transverse crossing with this level.

## Main results

* `BordismPresentation.Handle.changesSign_of_isTransverse`: the change of sign.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology Canon

noncomputable section

namespace BordismPresentation.Handle

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- **Crossing a separating level.** -/
theorem changesSign_of_isTransverse (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) {g : F → ℝ} (hg : Continuous g)
    {c : ℝ} (hlevel : ∀ y, g y = c ↔ y ∈ b.range)
    (hlow : b.range ⊆ closure {y | g y < c}) (hhigh : b.range ⊆ closure {y | c < g y}) {s φ : ℝ}
    (hs : a s = b φ) : ChangesSign (fun t => g (a t) - c) s := by
  obtain ⟨κ, ρ, hρ, hinj, hκa, hκb, hκ⟩ := exists_cornerChart o ht hs isOpen_univ (mem_univ _)
  set B := Metric.ball (0 : ℝ × ℝ) ρ
  have h0 : (0 : ℝ × ℝ) ∈ B := Metric.mem_ball_self hρ
  have hκc : ContinuousOn κ B := fun q hq => (hκ q hq).1.continuousAt.continuousWithinAt
  have hnhds : κ '' B ∈ 𝓝 (κ 0) := by
    rw [← (Canon.map_nhds_and_contMDiffAt_invFunOn Metric.isOpen_ball
      (fun q hq => (hκ q hq).1.contMDiffWithinAt) hinj h0 (hκ 0 h0).2.1).1]
    exact image_mem_map (Metric.ball_mem_nhds 0 hρ)
  -- each half of the chart is on one side
  have hhalf : ∀ S : Set (ℝ × ℝ), Convex ℝ S → S ⊆ B → (∀ q ∈ S, q.1 ≠ 0) →
      (∀ q ∈ S, g (κ q) < c) ∨ (∀ q ∈ S, c < g (κ q)) := fun S hS hSB hne => by
    have hsub : (g ∘ κ) '' S ⊆ Iio c ∪ Ioi c := fun z ⟨q, hq, hz⟩ => by
      rcases lt_trichotomy z c with h | h | h
      · exact .inl h
      · obtain ⟨t, ht'⟩ := (hlevel (κ q)).1 (hz.trans h)
        exact absurd ((hκ q (hSB hq)).2.2.2.2 t ht') (hne q hq)
      · exact .inr h
    rcases (hS.isPreconnected.image (g ∘ κ) (hg.comp_continuousOn (hκc.mono hSB))).subset_or_subset
      isOpen_Iio isOpen_Ioi Iio_disjoint_Ioi_same hsub with h | h
    · exact .inl fun q hq => h ⟨q, hq, rfl⟩
    · exact .inr fun q hq => h ⟨q, hq, rfl⟩
  have hp := hhalf (B ∩ {q | 0 < q.1})
    ((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0))
    inter_subset_left fun q hq => hq.2.ne'
  have hn := hhalf (B ∩ {q | q.1 < 0})
    ((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0))
    inter_subset_left fun q hq => hq.2.ne
  -- the two halves are on different sides, as both sides come near the crossing
  have hκ0 : κ 0 = a s := (hκa 0 (by simpa using hρ)).trans (by rw [add_zero])
  have hmix : ∀ P : Set ℝ, c ∉ P → a s ∈ closure (g ⁻¹' P) →
      ∃ q ∈ B, g (κ q) ∈ P ∧ q.1 ≠ 0 := fun P hPc hcl => by
    obtain ⟨_, ⟨q, hq, rfl⟩, hyP⟩ := mem_closure_iff_nhds.1 hcl _ (hκ0 ▸ hnhds)
    refine ⟨q, hq, hyP, fun h1 => hPc ?_⟩
    have hq2 : |q.2| < ρ := (le_max_right _ _).trans_lt (mem_ball_zero_iff.1 hq)
    have hb : κ q = b (φ + q.2) := by
      rw [show q = (0, q.2) from Prod.ext h1 rfl]
      exact hκb q.2 hq2
    exact (hlevel _).2 ⟨_, hb.symm⟩ ▸ hyP
  have hside : ∀ q ∈ B, q.1 ≠ 0 → q ∈ B ∩ {q | 0 < q.1} ∨ q ∈ B ∩ {q | q.1 < 0} :=
    fun q hq h => h.lt_or_gt.symm.imp (⟨hq, ·⟩) (⟨hq, ·⟩)
  have hr : a s ∈ b.range := ⟨φ, hs.symm⟩
  obtain ⟨q₁, hq₁, hg₁, hn₁⟩ := hmix (Iio c) self_notMem_Iio (hlow hr)
  obtain ⟨q₂, hq₂, hg₂, hn₂⟩ := hmix (Ioi c) self_notMem_Ioi (hhigh hr)
  filter_upwards [Ioo_mem_nhdsGT hρ] with u hu
  have hu' : |u| < ρ := by rw [abs_of_pos hu.1]; exact hu.2
  have hpB : ((u, 0) : ℝ × ℝ) ∈ B ∩ {q | 0 < q.1} :=
    ⟨mem_ball_zero_iff.2 (by simpa [Prod.norm_def, hρ] using hu'), hu.1⟩
  have hnB : ((-u, 0) : ℝ × ℝ) ∈ B ∩ {q | q.1 < 0} :=
    ⟨mem_ball_zero_iff.2 (by simpa [Prod.norm_def, hρ] using hu'),
      show -u < 0 by linarith [hu.1]⟩
  have ea : κ (u, 0) = a (s + u) := hκa u hu'
  have eb : κ (-u, 0) = a (s - u) := hκa (-u) (by rwa [abs_neg])
  simp only [sub_neg, sub_pos]
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · rcases hside q₂ hq₂ hn₂ with h | h
    exacts [absurd hg₂ (hp q₂ h).not_gt, absurd hg₂ (hn q₂ h).not_gt]
  · exact .inr ⟨eb ▸ hn _ hnB, ea ▸ hp _ hpB⟩
  · exact .inl ⟨eb ▸ hn _ hnB, ea ▸ hp _ hpB⟩
  · rcases hside q₁ hq₁ hn₁ with h | h
    exacts [absurd hg₁ (hp q₁ h).not_gt, absurd hg₁ (hn q₁ h).not_gt]

end BordismPresentation.Handle
