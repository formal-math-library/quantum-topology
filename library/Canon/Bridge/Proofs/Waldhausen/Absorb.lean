import Canon.Bridge.Proofs.Waldhausen.Reaches
import Canon.Bridge.Proofs.Waldhausen.Returns
import Canon.Bridge.Proofs.Waldhausen.PushNull
import Canon.Bridge.Proofs.Waldhausen.Transverse

/-!
# Null bands off the rims become rims

Bands of the surgered surface off the rims of a system and null in the surface with the discs are
moved along the surgered surface off the slabs of the other side and join the system, one by one.

* `WaldhausenSphere.exists_absorb`: one band.
* `WaldhausenSphere.exists_absorbed`: disjoint bands, others staying transverse to the rims.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
  {f₀ h h₂ g₂ k : N → ℝ} {D₂ : DiscSystem h₂}
  (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
  (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
  (hneg : ∀ x, h₂ x = -h x) (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x)
  (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀)
  (hfreg : ∀ x, f₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ x ≠ 0)
  (hpos : ∀ x, 0 ≤ f₀ x → 0 < h x)
include hh hreg hneg hg₂ hk hf hfreg hpos

omit hh hreg hf hfreg hpos [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Near rims off the other slabs the surgered surface is the surface. -/
theorem eventually_zero_iff_of_disjoint {D : DiscSystem h} (hD : Disjoint D.rims D₂.slabs) :
    ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0 := fun x hx =>
  (eventually_signs_of_disjoint hneg hg₂ hk hD x hx).mono fun _ hy => hy.2

omit hh hreg hf hfreg hpos [CompactSpace N] in
/-- Transversality passes to a system whose rims are old ones or miss the core. -/
theorem isTransverse_of_rims {D D' : DiscSystem h} {a : Band k}
    (hD : Disjoint D.rims D₂.slabs) (hD' : Disjoint D'.rims D₂.slabs) (ha : D.IsTransverse a)
    (hrims : ∀ j, Disjoint a.core (D'.rim j) ∨ ∃ i, D'.rim j = D.rim i) : D'.IsTransverse a := by
  refine DiscSystem.isTransverse_of_bands (eventually_zero_iff_of_disjoint hneg hg₂ hk hD')
    fun j => ?_
  obtain ⟨r, -, hrc⟩ := exists_rimBand_surgered hneg hg₂ hk hD' j
  refine ⟨r, hrc, ?_⟩
  rcases hrims j with hd | ⟨i, hi⟩
  · exact fun z w hz hw he => absurd
      (hrc ▸ he ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw))
      (disjoint_left.1 hd (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)))
  · exact ha.band (eventually_zero_iff_of_disjoint hneg hg₂ hk hD) (hrc.trans hi)

/-- A null band off the rims is moved off the other slabs and joins the system. -/
theorem exists_absorb {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) (b : Band k) (hb : Disjoint b.core D.rims)
    (hn : b.IsNullIn ({x | k x = 0} ∪ D.discs)) :
    ∃ D' Φ, ∃ hR : Reaches f₀ D₂ k D D' Φ,
      (∀ j, D'.rim j = Φ '' b.core ∨ ∃ i, D'.rim j = D.rim i) ∧
      (∃ j, D'.rim j = Φ '' b.core) ∧ (∀ i, ∃ j, D'.rim j = D.rim i) ∧
      (∀ x ∈ D.rims, Φ x = x) ∧ ∀ a : Band k, D.IsTransverse a → Disjoint a.core b.core →
        D'.IsTransverse (a.move hR.isLevelMove) := by
  obtain ⟨F, hF, hFA, hFb⟩ := hn
  obtain ⟨Φ, hΦ, hoff, G, hG, hGA, hGb⟩ := exists_levelMove_null hh.continuous hneg hg₂ hk D hDE
    (u := b.toFun)
    (fun z hz => b.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))) hb
    (b.injOn.mono fun z hz => Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
    hF hFA hFb isClosed_empty (empty_subset _) (empty_disjoint _)
    ⟨1, by simp, notMem_empty _⟩
  have hfix : ∀ x ∈ D.rims, Φ x = x := fun x hx => hΦ.eq_self fun hn => hn (by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, D.rim_subset_disc i hi⟩)
  have hc : (b.move hΦ).core = Φ '' b.core := b.core_move hΦ
  have hb' : Disjoint (b.move hΦ).core D.rims := by
    rw [hc]
    refine disjoint_left.2 fun _ ⟨x, hx, he⟩ hr => disjoint_left.1 hb hx ?_
    have h1 := hfix _ hr
    rw [← he] at h1
    rwa [← Φ.injective h1, he]
  have hbE : Disjoint (b.move hΦ).core D₂.slabs := by
    rw [hc]
    exact hoff.mono_left (image_mono (by rw [union_empty]; rfl))
  obtain ⟨D', hR, hrims, -, hj⟩ := exists_cons_null hh hneg hg₂ hk hreg hf hfreg hpos hD hDE
    (b.move hΦ) hb' hbE hG hGA hGb
    ((b.isNullIn_map_iff hΦ subset_union_left).2 ⟨F, hF, hFA, hFb⟩)
  -- every old rim and the new one are rims
  have hne : ((b.move hΦ).core).Nonempty := ⟨_, (b.move hΦ).curve_mem_core 0⟩
  refine ⟨D', Φ, { hR with isLevelMove := hΦ.mono (subset_univ _) },
    fun j => (hj j).imp (fun e => e.trans hc) id, ?_, fun i => ?_, hfix, fun a hat hab => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨j, hxj⟩ := mem_iUnion.1 (hrims ▸ Or.inr hx : x ∈ D'.rims)
    rcases hj j with e | ⟨l, e⟩
    · exact ⟨j, e.trans hc⟩
    · exact absurd (mem_iUnion.2 ⟨l, e ▸ hxj⟩) (disjoint_left.1 hb' hx)
  · have hx : D.chart i ((1 : ℂ), 0) ∈ D.rim i := mem_image_of_mem _ (by simp)
    obtain ⟨j, hxj⟩ := mem_iUnion.1
      (hrims ▸ Or.inl (mem_iUnion.2 ⟨i, hx⟩) : D.chart i ((1 : ℂ), 0) ∈ D'.rims)
    rcases hj j with e | ⟨l, e⟩
    · exact absurd (mem_iUnion.2 ⟨i, hx⟩) (disjoint_left.1 hb' (e ▸ hxj))
    · obtain rfl : l = i := by_contra fun hli => disjoint_left.1 (D.pairwise_disjoint hli)
        (D.disc_subset_slab l (D.rim_subset_disc l (e ▸ hxj)))
        (D.disc_subset_slab i (D.rim_subset_disc i hx))
      exact ⟨j, e⟩
  · refine isTransverse_of_rims hneg hg₂ hk hDE hR.rims_disjoint
      (hat.map (eventually_zero_iff_of_disjoint hneg hg₂ hk hDE) hΦ
        (disjoint_compl_left.mono_right (iUnion_mono D.rim_subset_disc)) _).1
      fun j => (hj j).imp (fun e => ?_) id
    show Disjoint (a.move hΦ).core (D'.rim j)
    rw [e, hc, Band.core_move]
    exact (disjoint_image_iff Φ.injective).2 hab

/-- Disjoint null bands off the rims are moved to rims, the old rims staying. -/
theorem exists_absorbed {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) {m : ℕ} (B : Fin m → Band k)
    (hB : Pairwise (Disjoint on fun i => (B i).core)) (t : Finset (Fin m))
    (hoff : ∀ i ∈ t, Disjoint (B i).core D.rims)
    (hn : ∀ i ∈ t, (B i).IsNullIn ({x | k x = 0} ∪ D.discs)) :
    ∃ D' Φ, ∃ hR : Reaches f₀ D₂ k D D' Φ,
      (∀ i ∈ t, ∃ j, D'.rim j = Φ '' (B i).core) ∧
      (∀ j, (∃ i ∈ t, D'.rim j = Φ '' (B i).core) ∨ ∃ i, D'.rim j = D.rim i) ∧
      (∀ i, ∃ j, D'.rim j = D.rim i) ∧ (∀ x ∈ D.rims, Φ x = x) ∧
      ∀ c : Band k, D.IsTransverse c → (∀ i ∈ t, Disjoint c.core (B i).core) →
        D'.IsTransverse (c.move hR.isLevelMove) := by
  classical
  induction t using Finset.induction with
  | empty =>
    exact ⟨D, _, Reaches.refl hD hDE, by simp, fun j => Or.inr ⟨j, rfl⟩, fun i => ⟨i, rfl⟩,
      fun _ _ => rfl, fun c hc _ => hc⟩
  | insert a t hat ih =>
    obtain ⟨D₁, Φ₁, hR₁, hmem₁, hrim₁, hold₁, hfix₁, htr₁⟩ := ih
      (fun i hi => hoff i (Finset.mem_insert_of_mem hi))
      fun i hi => hn i (Finset.mem_insert_of_mem hi)
    set b := (B a).move hR₁.isLevelMove
    have hoff' : Disjoint b.core D₁.rims := by
      rw [Band.core_move]
      refine disjoint_left.2 fun _ ⟨x, hx, he⟩ hr => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hr
      rcases hrim₁ j with ⟨i, hi, h1⟩ | ⟨l, h1⟩
      · obtain ⟨y, hy, hyx⟩ := h1 ▸ hj
        rw [← he] at hyx
        exact disjoint_left.1 (hB (show a ≠ i from fun h => hat (h ▸ hi))) hx
          (Φ₁.injective hyx ▸ hy)
      · have h2 := mem_iUnion.2 ⟨l, h1 ▸ hj⟩
        refine disjoint_left.1 (hoff a (Finset.mem_insert_self a t)) hx ?_
        have h3 := hfix₁ _ h2
        rw [← he] at h3 h2
        rwa [Φ₁.injective h3] at h2
    obtain ⟨D', Φ₂, hR₂, hrim₂, hnew₂, hold₂, hfix₂, htr₂⟩ := exists_absorb hh hreg hneg hg₂ hk hf
      hfreg
      hpos hR₁.slabs_subset hR₁.rims_disjoint b hoff'
      (((B a).isNullIn_map_iff hR₁.isLevelMove subset_union_left).2
        ((hR₁.isNullIn_iff hh hneg hg₂ hk hDE _).2 (hn a (Finset.mem_insert_self a t))))
    have himg : ∀ i ∈ t, Φ₁.trans Φ₂ '' (B i).core = Φ₁ '' (B i).core := fun i hi => by
      obtain ⟨j, hj⟩ := hmem₁ i hi
      rw [show ⇑(Φ₁.trans Φ₂) = Φ₂ ∘ Φ₁ from rfl, image_comp, ← hj]
      exact (EqOn.image_eq fun x hx => hfix₂ x (mem_iUnion.2 ⟨j, hx⟩)).trans (image_id _)
    have hnew : Φ₂ '' b.core = Φ₁.trans Φ₂ '' (B a).core := by
      rw [Band.core_move, show ⇑(Φ₁.trans Φ₂) = Φ₂ ∘ Φ₁ from rfl, image_comp]
    refine ⟨D', Φ₁.trans Φ₂, hR₁.trans hh hneg hg₂ hk hDE hR₂, fun i hi => ?_, fun j => ?_,
      fun i => ?_, fun x hx => ?_, fun c hct hcd => htr₂ (c.move hR₁.isLevelMove)
        (htr₁ c hct fun i hi => hcd i (Finset.mem_insert_of_mem hi)) ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · obtain ⟨j, hj⟩ := hnew₂
        exact ⟨j, hj.trans hnew⟩
      · obtain ⟨j, hj⟩ := hmem₁ i hi
        obtain ⟨j', hj'⟩ := hold₂ j
        exact ⟨j', by rw [hj', hj, himg i hi]⟩
    · rcases hrim₂ j with h1 | ⟨i, h1⟩
      · exact Or.inl ⟨a, Finset.mem_insert_self a t, h1.trans hnew⟩
      · rcases hrim₁ i with ⟨l, hl, h2⟩ | ⟨l, h2⟩
        · exact Or.inl ⟨l, Finset.mem_insert_of_mem hl, (h1.trans h2).trans (himg l hl).symm⟩
        · exact Or.inr ⟨l, h1.trans h2⟩
    · obtain ⟨j, hj⟩ := hold₁ i
      obtain ⟨j', hj'⟩ := hold₂ j
      exact ⟨j', hj'.trans hj⟩
    · show Φ₂ (Φ₁ x) = x
      rw [hfix₁ x hx]
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := hold₁ i
      exact hfix₂ x (mem_iUnion.2 ⟨j, hj ▸ hi⟩)
    · rw [Band.core_move, Band.core_move]
      exact (disjoint_image_iff Φ₁.injective).2 (hcd a (Finset.mem_insert_self a t))

end WaldhausenSphere
