import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Bridge.Proofs.Waldhausen.SystemSide

/-!
# Discs added to and taken from a system

A band off the slabs that is null in the cut lower part is the rim of one more disc, and the
weight does not rise.  A disc with rim null in the surface and the other discs can be left out.

* `WaldhausenSphere.DiscSystem.exists_cons_band`, `WaldhausenSphere.DiscSystem.exists_erase`.
* `WaldhausenSphere.DiscSystem.exists_essential_rim`.
* `WaldhausenSphere.exists_band_off`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ}

/-- A band off a closed set outside which the zeros are zeros of `h'` gives a band of `h'`. -/
theorem exists_band_off {h' : N → ℝ} {K : Set N} (hK : IsClosed K)
    (h0 : ∀ x ∉ K, h x = 0 → h' x = 0) (a : Band h) (ha : Disjoint a.core K) :
    ∃ b : Band h', EqOn b.toFun a.toFun (sphere 0 1) :=
  let ⟨b, hb, _⟩ := a.exists_of_isOpen hK.isOpen_compl
    (fun _ hx hxK => disjoint_left.1 ha hx hxK) fun x hx => h0 x hx
  ⟨b, hb⟩

namespace DiscSystem

variable (D : DiscSystem h)

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
  (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
  (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
include hh hreg

/-- A circle off the slabs that bounds a singular disc in the surface with the discs bounds an
embedded disc in the surgered surface. -/
theorem boundsDiscIn_of_disc_discs {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) ({x | h x = 0} ∪ D.discs)) (hi : InjOn F (sphere 0 1))
    (hF1 : ∀ z ∈ sphere (0 : ℂ) 1, F z ∉ D.slabs) :
    BoundsDiscIn D.zeros (F '' sphere 0 1) := by
  obtain ⟨F', h1, h2, h3⟩ := D.exists_disc_zeros hF hFA fun z hz =>
    hF1 z (mem_sphere_zero_iff_norm.2 hz)
  have he : EqOn F' F (sphere 0 1) := fun z hz => h3 z (mem_sphere_zero_iff_norm.1 hz)
  rw [← he.image_eq]
  exact D.boundsDiscIn_zeros_of_disc hh hreg h1 h2 (hi.congr he.symm)

/-- A rim null in the surface with the other discs can be left out, keeping the weight. -/
theorem exists_erase {n : ℕ} (f : Fin n → Fin D.card) (hf : Injective f) (i : Fin D.card)
    (hi : ∀ j, f j ≠ i) (hsur : ∀ j, j = i ∨ ∃ k, f k = j) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) ({x | h x = 0} ∪ (D.restrict f hf).discs))
    (hF1 : ∀ z ∈ sphere (0 : ℂ) 1, F z = D.chart i (z, 0)) :
    (D.restrict f hf).weight = D.weight := by
  set D₀ := D.restrict f hf
  have hdisj : Disjoint (D.chart i '' slab (D.height i)) D₀.slabs :=
    disjoint_iUnion_right.2 fun j => D.pairwise_disjoint (hi j).symm
  have hd : BoundsDiscIn D₀.zeros ((fun z : ℂ => D.chart i (z, 0)) '' sphere 0 1) := by
    have hsl : ∀ z ∈ sphere (0 : ℂ) 1, ((z, (0 : ℝ)) : ℂ × ℝ) ∈ slab (D.height i) := fun z hz =>
      ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) (sphere_subset_closedBall hz),
        by simp [(D.height_pos i).le]⟩
    rw [← EqOn.image_eq hF1]
    refine D₀.boundsDiscIn_of_disc_discs hh hreg hF hFA (fun z hz w hw hzw => ?_) fun z hz hs => ?_
    · rw [hF1 z hz, hF1 w hw] at hzw
      exact (Prod.mk.injEq _ _ _ _ ▸ (D.chart i).injOn (D.slab_subset i (hsl z hz))
        (D.slab_subset i (hsl w hw)) hzw).1
    · rw [hF1 z hz] at hs
      exact disjoint_left.1 hdisj (mem_image_of_mem _ (hsl z hz)) hs
  rw [← D₀.weight_cons_eq hh hreg _ (D.isMeridianChart i) (D.height_pos i) (D.slab_subset i)
    hdisj hd]
  refine weight_congr _ ?_
  ext x
  simp only [zeros, slabs, mem_union, Set.mem_sdiff, mem_iUnion, cons, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ, D₀, restrict, comp_apply]
  constructor
  · rintro (⟨h0, hn⟩ | h1 | ⟨k, h1⟩)
    · refine Or.inl ⟨h0, fun ⟨j, hj⟩ => hn ?_⟩
      rcases hsur j with rfl | ⟨k, rfl⟩
      exacts [Or.inl hj, Or.inr ⟨k, hj⟩]
    · exact Or.inr ⟨i, h1⟩
    · exact Or.inr ⟨f k, h1⟩
  · rintro (⟨h0, hn⟩ | ⟨j, hj⟩)
    · refine Or.inl ⟨h0, ?_⟩
      rintro (hs | ⟨k, hk⟩)
      exacts [hn ⟨i, hs⟩, hn ⟨f k, hk⟩]
    · rcases hsur j with rfl | ⟨k, rfl⟩
      exacts [Or.inr (Or.inl hj), Or.inr (Or.inr ⟨k, hj⟩)]

/-- A system that lowers the weight of the surface has a rim bounding no disc in it. -/
theorem exists_essential_rim (hw : D.weight < (empty h).weight) :
    ∃ i, ∀ F : ℂ → N, ContinuousOn F (closedBall 0 1) →
      MapsTo F (closedBall 0 1) {x | h x = 0} →
      ∃ z ∈ sphere (0 : ℂ) 1, F z ≠ D.chart i (z, 0) := by
  by_contra hn
  push Not at hn
  suffices ∀ n, ∀ E : DiscSystem h, E.card = n → (∀ j, ∃ i, E.chart j = D.chart i) →
      E.weight = (empty h).weight from hw.ne (this D.card D rfl fun j => ⟨j, rfl⟩)
  intro n
  induction n with
  | zero =>
    intro E hE _
    refine weight_congr _ ?_
    rw [zeros_empty]
    have : IsEmpty (Fin E.card) := hE ▸ Fin.isEmpty'
    ext x
    simp [zeros, slabs]
  | succ n ih =>
    intro E hE hEc
    let f : Fin n → Fin E.card := fun j => Fin.cast hE.symm j.succ
    have hf : Injective f := fun a b hab => Fin.succ_injective _ (Fin.cast_injective _ hab)
    obtain ⟨i, hi⟩ := hEc (Fin.cast hE.symm 0)
    obtain ⟨F, hF, hFA, hF1⟩ := hn i
    rw [← E.exists_erase hh hreg f hf (Fin.cast hE.symm 0)
      (fun j e => Fin.succ_ne_zero j (Fin.cast_injective _ e)) (fun j => ?_) hF
      (hFA.mono_right subset_union_left) (hi ▸ hF1)]
    · exact ih _ rfl fun j => hEc (f j)
    · rcases Fin.eq_zero_or_eq_succ (Fin.cast hE j) with h | ⟨k, hk⟩
      · exact Or.inl (by simp [← h])
      · exact Or.inr ⟨k, by simp [f, ← hk]⟩

/-- A band off the slabs, null in the cut lower part, is the rim of one more disc; the weight does
not rise, and drops when the band bounds no disc in the surgered surface. -/
theorem exists_cons_band {f₀ g : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀)
    (hfreg : ∀ x, f₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ x ≠ 0)
    (hpos : ∀ x, 0 ≤ f₀ x → 0 < h x) (hD : D.slabs ⊆ {x | f₀ x < 0}) (hg : D.IsCut g)
    (b : Band h) (hb : Disjoint b.core D.slabs) (hn : b.IsNullIn (lower f₀ g)) :
    ∃ D' : DiscSystem h, D'.slabs ⊆ {x | f₀ x < 0} ∧ D'.rims = D.rims ∪ b.core ∧
      D.discs ⊆ D'.discs ∧ D'.weight ≤ D.weight ∧
      (¬ BoundsDiscIn D.zeros b.core → D'.weight < D.weight) ∧
      ∀ j, D'.rim j = b.core ∨ ∃ i, ∀ z, D'.chart j (z, 0) = D.chart i (z, 0) := by
  classical
  have hposg : ∀ x, 0 ≤ f₀ x → 0 < g x := fun x hx =>
    (hg.pos_iff x fun hs => (hD hs : f₀ x < 0).not_ge hx).2 (hpos x hx)
  have hSc : IsClosed D.slabs := isClosed_iUnion_of_finite D.isClosed_slab
  -- Dehn's lemma in the cut lower part
  obtain ⟨b', hb', hb'O⟩ := b.exists_of_isOpen (h' := fun x => -(f₀ x * g x)) hSc.isOpen_compl
    (fun x hx hxs => disjoint_left.1 hb hx hxs) fun x hx h0 => by
      simp [(hg.eq_zero_iff x hx).2 h0]
  obtain ⟨F, hF, hFA, hFb⟩ := hn
  obtain ⟨e, hse, hse', hdisc, hsign, hrim⟩ := exists_meridianChart_of_isCompact_zeros
    ((hf.mul hg.contMDiff).neg) (mfderiv_neg_mul_ne_zero hf hg.contMDiff hfreg hg.regular hposg)
    (isClosed_eq ((hf.mul hg.contMDiff).neg.continuous) continuous_const).isCompact
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (1 : ℝ) < 2) b'.contMDiffOn
    b'.injOn b'.exists_leftInverse b'.map_eq_zero hF
    (fun z hz => (nonneg_neg_mul_iff hposg _).2 (hFA hz))
    fun z hz => (hFb (mem_sphere_zero_iff_norm.2 hz)).trans (hb' (mem_sphere_zero_iff_norm.2
      hz)).symm
  have hrim' : (fun z : ℂ => e (z, 0)) '' sphere 0 1 = b.core :=
    hrim.trans (EqOn.image_eq hb')
  -- where the signs are those of the function
  have hW : IsOpen ({x | f₀ x < 0} ∩ ({x | 0 < g x} ∪ D.slabsᶜ)) :=
    (isOpen_lt hf.continuous continuous_const).inter
      ((isOpen_lt continuous_const hg.contMDiff.continuous).union hSc.isOpen_compl)
  have hsg : ∀ x ∈ {x | f₀ x < 0} ∩ ({x | 0 < g x} ∪ D.slabsᶜ),
      (0 < h x ↔ 0 < -(f₀ x * g x)) ∧ (h x = 0 ↔ -(f₀ x * g x) = 0) := by
    rintro x ⟨hx : f₀ x < 0, hx'⟩
    rw [pos_neg_mul_iff hposg, and_iff_right hx, neg_eq_zero, mul_eq_zero, or_iff_right hx.ne]
    rcases hx' with (h1 : 0 < g x) | h1
    · have := hg.pos_of_pos h1
      exact ⟨iff_of_true this h1, iff_of_false this.ne' h1.ne'⟩
    · exact ⟨(hg.pos_iff x h1).symm, (hg.eq_zero_iff x h1).symm⟩
  have hdiscW : ∀ z ∈ closedBall (0 : ℂ) 1,
      e (z, 0) ∈ {x | f₀ x < 0} ∩ ({x | 0 < g x} ∪ D.slabsᶜ) := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · have := (pos_neg_mul_iff hposg _).1 ((hsign (z, 0) (hdisc ⟨hz, rfl⟩)).1.2 h1)
      exact ⟨this.1, Or.inl this.2⟩
    · have hmem : e (z, 0) ∈ b.core :=
        hrim' ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h1)
      exact ⟨not_le.1 fun h0 => (hpos _ h0).ne' (b.core_subset hmem),
        Or.inr (disjoint_left.1 hb hmem)⟩
  have he : IsMeridianChart h (e.restrOpen (e.source ∩ e ⁻¹'
      ({x | f₀ x < 0} ∩ ({x | 0 < g x} ∪ D.slabsᶜ))) (e.isOpen_inter_preimage hW)) :=
    isMeridianChart_restrOpen (h := fun x => -(f₀ x * g x)) ⟨hse, hse', hdisc,
      fun p hp => (hsign p hp).1, fun p hp => (hsign p hp).2⟩ _
      (fun p hp => ⟨hdisc hp, by
        have h2 : p = (p.1, 0) := Prod.ext rfl hp.2
        rw [mem_preimage, h2]
        exact hdiscW p.1 hp.1⟩)
      fun p _ hp => hsg _ hp.2
  -- thin slabs, clear of the new disc
  have hdc : IsCompact ((fun z : ℂ => e (z, 0)) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn
      (e.continuousOn.comp (by fun_prop) fun z hz => hdisc ⟨hz, rfl⟩)
  obtain ⟨τ, hτ, hle, hτW⟩ := D.exists_withHeights_subset
    (W := ((fun z : ℂ => e (z, 0)) '' closedBall 0 1)ᶜ ∩ {x | f₀ x < 0})
    (hdc.isClosed.isOpen_compl.inter (isOpen_lt hf.continuous continuous_const))
    fun x hx => ⟨fun ⟨z, hz, hzx⟩ => by
      obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
      have hsl : ((w, (0 : ℝ)) : ℂ × ℝ) ∈ slab (D.height i) :=
        ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hw,
          by simp [(D.height_pos i).le]⟩
      replace hzx : e (z, 0) = D.chart i (w, 0) := hzx
      rcases (hdiscW z hz).2 with (h1 : 0 < g (e (z, 0))) | h1
      · rw [hzx, hg.pos_iff_chart i _ hsl] at h1
        exact (handleModel_neg w).not_gt h1
      · exact h1 (hzx ▸ D.mem_slabs hsl), hD (D.discs_subset_slabs hx)⟩
  set D₁ := D.withHeights τ hτ hle
  have hD₁c : IsClosed D₁.slabs := isClosed_iUnion_of_finite D₁.isClosed_slab
  obtain ⟨σ, hσ, hσU⟩ := exists_slab_subset
    (U := (e.restrOpen _ (e.isOpen_inter_preimage hW)).source ∩ e ⁻¹' D₁.slabsᶜ)
    ((e.restrOpen _ (e.isOpen_inter_preimage hW)).isOpen_inter_preimage hD₁c.isOpen_compl)
    fun p hp => ⟨he.disc_subset hp, fun hs => (hτW hs).1 ⟨p.1, hp.1, by rw [← hp.2]⟩⟩
  have hsub : slab σ ⊆ (e.restrOpen _ (e.isOpen_inter_preimage hW)).source := fun p hp =>
    (hσU σ le_rfl hp).1
  have hdisj : Disjoint ((e.restrOpen _ (e.isOpen_inter_preimage hW)) '' slab σ) D₁.slabs :=
    disjoint_left.2 fun _ ⟨p, hp, hpx⟩ => hpx ▸ (hσU σ le_rfl hp).2
  have hrims : (D₁.cons _ he hσ hsub hdisj).rims = D.rims ∪ b.core := by
    ext x
    rw [mem_union, ← hrim']
    simp [rims, rim, cons, Fin.exists_fin_succ, D₁, withHeights]
    exact or_comm
  refine ⟨D₁.cons _ he hσ hsub hdisj, ?_, hrims, ?_, ?_, fun hno => ?_, fun j => ?_⟩
  · refine iUnion_subset fun i => ?_
    induction i using Fin.cases with
    | zero =>
      simp only [cons, Fin.cons_zero]
      exact image_subset_iff.2 fun p hp => ((hσU σ le_rfl hp).1.2.2).1
    | succ j => exact (subset_iUnion _ j).trans (hτW.trans inter_subset_right)
  · exact iUnion_subset fun i => subset_iUnion_of_subset i.succ (by simp [disc, cons, D₁,
    withHeights])
  · exact (D₁.weight_cons_le hh hreg _ he hσ hsub hdisj).trans
      (D.weight_withHeights τ hτ hle).le
  · refine lt_of_lt_of_eq (D₁.weight_cons_lt hh hreg _ he hσ hsub hdisj fun hbd => hno ?_)
      (D.weight_withHeights τ hτ hle)
    obtain ⟨G, hG, hGA, hGb⟩ := exists_disc_of_boundsDiscIn hbd
      (a := b.toFun) (b.contMDiffOn.continuousOn.mono fun z hz =>
        Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
      fun z hz => hrim'.symm ▸ mem_image_of_mem _ hz
    obtain ⟨κ, hκ, hκA, hκid⟩ := D₁.exists_collapseCaps hh.continuous
    have hGκ : EqOn (κ ∘ G) b.toFun (sphere 0 1) := fun z hz => by
      rw [comp_apply, hκid ⟨hGA (sphere_subset_closedBall hz), ?_⟩, id, hGb hz]
      rw [hGb hz]
      exact fun hs => disjoint_left.1 hb (mem_image_of_mem _ hz)
        (iUnion_mono (fun i => image_mono (slab_subset_slab (hle i))) hs)
    rw [Band.core, ← hGκ.image_eq]
    exact D.boundsDiscIn_of_disc_discs hh hreg (hκ.comp hG hGA) (hκA.comp hGA)
      ((b.injOn.mono fun z hz => Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)).congr hGκ.symm)
      fun z hz => hGκ hz ▸ disjoint_left.1 hb (mem_image_of_mem _ hz)
  · induction j using Fin.cases with
    | zero => exact Or.inl hrim'
    | succ i => exact Or.inr ⟨i, fun z => rfl⟩

end DiscSystem

end WaldhausenSphere
