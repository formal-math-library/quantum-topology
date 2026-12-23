/-
Collars crossed once by a line project onto on fundamental groups.
-/
import Canon.Lemmas.Covering.LineStep
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCoverRange

/-!
# Collars crossed once by a line

Let a compact connected space be collared in `G × ℝ` and crossed algebraically once by the line
over a point. In the covering of `G` given by the image of its group the lifted collar is crossed
once by each line over that point only if there is one sheet. So the projection to `G` is onto on
fundamental groups.

## Main results

* `CrossingLine.surjective_map_of_crossed_once`
-/

noncomputable section

open Set Function Topology Filter
open scoped Real unitInterval

namespace CrossingLine

/-- **A collar crossed once projects onto on fundamental groups.** -/
theorem surjective_map_of_crossed_once {G S W : Type} [TopologicalSpace G] [T2Space G]
    [PathConnectedSpace G] [LocallyPathConnectedSpace G] [TopologicalSpace W] {w : W → G}
    (hw : Canon.IsUniversalCover w) [TopologicalSpace S] [CompactSpace S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S] {c : S × Ioo (-1 : ℝ) 1 → G × ℝ} (hc : IsOpenEmbedding c)
    {p : C(S, G)} (hp : ∀ s, p s = (c (s, ⟨0, by norm_num⟩)).1) {ρ : C(ℝ, ℝ)}
    (h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) (h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1) {x : G} {a : C(ℝ, ℝ)}
    (ha : ∀ t z, c z = (x, t) → Circle.exp (a t) = Circle.exp (2 * π * ρ z.2))
    (ha' : ∀ t, (x, t) ∉ range c → Circle.exp (a t) = 1) (habot : ∀ᶠ t in atBot, a t = 0) {e : ℝ}
    (he : |e| = 2 * π) (hatop : ∀ᶠ t in atTop, a t = e) (s : S) :
    Surjective (FundamentalGroup.map p s) := by
  obtain ⟨X, _, q, hq, ⟨y₀, hy₀⟩, hX, hrange⟩ :=
    hw.exists_isCoveringMap_range_eq (p s) (FundamentalGroup.map p s).range
  have : T2Space X := Canon.t2Space_of_isCoveringMap hq
  obtain ⟨j, ⟨-, hj⟩, -⟩ := hq.existsUnique_continuousMap_lifts_of_range_le (f := p) (a₀ := s)
    (e₀ := y₀) hy₀ hrange.ge
  -- the lift of the collar
  let H : C(I × (S × Ioo (-1 : ℝ) 1), G) :=
    ⟨fun v => (c (v.2.1, ⟨(v.1 : ℝ) * v.2.2, by
      constructor <;> nlinarith [v.1.2.1, v.1.2.2, v.2.2.2.1, v.2.2.2.2]⟩)).1,
      continuous_fst.comp (hc.continuous.comp (by fun_prop))⟩
  let j₀ : C(S × Ioo (-1 : ℝ) 1, X) := j.comp .fst
  have hH0 : ∀ v, H (0, v) = q (j₀ v) := fun v => by
    show _ = q (j v.1)
    rw [show q (j v.1) = p v.1 from congrFun hj v.1, hp]
    simp [H]
  let L := hq.liftHomotopy H j₀ hH0
  let c' : S × Ioo (-1 : ℝ) 1 → X × ℝ := fun v => (L (1, v), (c v).2)
  have hlift : ∀ v, Prod.map q id (c' v) = c v := fun v => Prod.ext
    ((congrFun (hq.liftHomotopy_lifts H j₀ hH0) (1, v)).trans (by simp [H])) rfl
  have hc'c : Continuous c' :=
    (L.continuous.comp (Continuous.prodMk_right _)).prodMk (continuous_snd.comp hc.continuous)
  have hql : IsLocalHomeomorph (Prod.map q (id : ℝ → ℝ)) := fun z => by
    obtain ⟨φ, hz, hφ⟩ := hq.isLocalHomeomorph z.1
    exact ⟨φ.prod (OpenPartialHomeomorph.refl ℝ), ⟨hz, mem_univ _⟩, by rw [hφ]; rfl⟩
  have hc' : IsOpenEmbedding c' :=
    (IsLocalHomeomorph.of_comp (g := Prod.map q (id : ℝ → ℝ))
      (by rw [show Prod.map q id ∘ c' = c from funext hlift]; exact hc.isLocalHomeomorph) hql
      hc'c).isOpenEmbedding_of_injective fun u v huv => hc.injective (by
        rw [← hlift, ← hlift, huv])
  have hsub := CrossingLine.subsingleton_fiber hc h0 h1 ha ha' habot hq hc' hlift he hatop
  -- one sheet over `x`, hence one over the base point
  have hone : Subsingleton (q ⁻¹' {p s}) :=
    (hq.monodromy_bijective (.mk (PathConnectedSpace.somePath (p s) x))).1.subsingleton
  intro γ
  have hγ : hq.monodromy γ ⟨y₀, hy₀⟩ = ⟨y₀, hy₀⟩ := Subsingleton.elim _ _
  rw [← MonoidHom.mem_range, ← hrange]
  exact (hq.mem_range_mapOfEq_iff_o ⟨y₀, hy₀⟩ γ).2 hγ

end CrossingLine

end
