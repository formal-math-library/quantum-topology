/-
Pairs of disc systems in opposite parts of a layer.
-/
import Canon.Bridge.Proofs.Waldhausen.ConsBand
import Canon.Bridge.Proofs.Waldhausen.NullBands

/-!
# Pairs of disc systems

A pair of systems for a layer whose second boundary is empty consists of systems of the two sides
with disjoint rims, each lowering the weight of the surface.  A pair of bands gives one.  Pairs
are compared by the two weights in turn; a minimal pair keeps minimal when its slabs are thinned.

## Main definitions

* `WaldhausenSphere.SystemPair f₀ h`, `WaldhausenSphere.SystemPair.IsMinimal`.

## Main results

* `WaldhausenSphere.SystemPair.exists_isMinimal`, `WaldhausenSphere.SystemPair.exists_thin`.
* `WaldhausenSphere.SystemPair.exists_essential_rimBand`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h f₀ f₂ : N → ℝ}

/-- The opposite of a function regular on its zeros is regular on them. -/
theorem regular_neg (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (x : N)
    (hx : -h x = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x ≠ 0 := fun hd =>
  hreg x (neg_eq_zero.1 hx) (neg_eq_zero.1 ((mfderiv_neg (f := h) (x := x)).symm.trans hd))

namespace DiscSystem

/-- A function is cut by itself along no disc. -/
theorem isCut_empty (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) : (empty h).IsCut h :=
  ⟨hh, hreg, fun i => i.elim0, fun i => i.elim0, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- The opposite function has the same surface and weight. -/
theorem weight_empty_neg : (empty fun x : N => -h x).weight = (empty h).weight :=
  weight_congr _ (by simp [zeros_empty])

/-- The empty system has no slabs. -/
theorem slabs_empty : (empty h).slabs = ∅ := by simp [slabs, empty]

/-- The empty system has no rims. -/
theorem rims_empty : (empty h).rims = ∅ := by simp [rims, empty]

/-- The rims lie in the slabs. -/
theorem rims_subset_slabs (D : DiscSystem h) : D.rims ⊆ D.slabs :=
  (iUnion_mono D.rim_subset_disc).trans D.discs_subset_slabs

/-- The discs are compact. -/
theorem isCompact_discs (D : DiscSystem h) : IsCompact D.discs :=
  isCompact_iUnion fun i => (isCompact_closedBall 0 1).image_of_continuousOn
    ((D.chart i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hz => D.disc_subset_source (mem_closedBall_zero_iff.1 hz))

/-- Thinned slabs lie in the old ones. -/
theorem slabs_withHeights_subset (D : DiscSystem h) {τ : Fin D.card → ℝ} {hτ : ∀ i, 0 < τ i}
    {hle : ∀ i, τ i ≤ D.height i} : (D.withHeights τ hτ hle).slabs ⊆ D.slabs :=
  iUnion_mono fun i => image_mono (slab_subset_slab (hle i))

end DiscSystem

/-- A band with a core bounding a disc in a set is null there. -/
theorem Band.isNullIn_of_boundsDiscIn (a : Band h) {A : Set N} (ha : BoundsDiscIn A a.core) :
    a.IsNullIn A :=
  exists_disc_of_boundsDiscIn ha a.continuousOn_sphere fun _ hz => mem_image_of_mem _ hz

/-- Systems of the two sides, the first in `f₀ < 0`, with disjoint rims, each lowering the weight
of the surface. -/
structure SystemPair (f₀ h : N → ℝ) where
  /-- The system of the nonnegative side. -/
  left : DiscSystem h
  /-- The system of the nonpositive side. -/
  right : DiscSystem fun x => -h x
  left_subset : left.slabs ⊆ {x | f₀ x < 0}
  disjoint_rims : Disjoint left.rims right.rims
  left_lt : left.weight < (DiscSystem.empty h).weight
  right_lt : right.weight < (DiscSystem.empty h).weight

namespace SystemPair

/-- No pair has a smaller first weight, nor the same with a smaller second one. -/
def IsMinimal (P : SystemPair f₀ h) : Prop :=
  ∀ Q : SystemPair f₀ h, P.left.weight ≤ Q.left.weight ∧
    (Q.left.weight ≤ P.left.weight → P.right.weight ≤ Q.right.weight)

/-- If there is a pair there is a minimal one. -/
theorem exists_isMinimal (hne : Nonempty (SystemPair f₀ h)) :
    ∃ P : SystemPair f₀ h, P.IsMinimal := by
  classical
  obtain ⟨P₀⟩ := hne
  have h₁ : ∃ n, ∃ P : SystemPair f₀ h, P.left.weight = n := ⟨_, P₀, rfl⟩
  have h₂ : ∃ n, ∃ P : SystemPair f₀ h, P.left.weight = Nat.find h₁ ∧ P.right.weight = n :=
    let ⟨P, hP⟩ := Nat.find_spec h₁
    ⟨_, P, hP, rfl⟩
  obtain ⟨P, hP₁, hP₂⟩ := Nat.find_spec h₂
  refine ⟨P, fun Q => ?_⟩
  have hQ : Nat.find h₁ ≤ Q.left.weight := Nat.find_min' h₁ ⟨Q, rfl⟩
  exact ⟨hP₁ ▸ hQ, fun hle =>
    hP₂ ▸ Nat.find_min' h₂ ⟨Q, le_antisymm (hP₁ ▸ hle) hQ, rfl⟩⟩

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A pair of bands gives a pair of systems. -/
theorem nonempty_of_hasPair (hl : IsLayer f₀ h fun _ => 1)
    (hp : HasPair f₀ h fun _ => 1) : Nonempty (SystemPair f₀ h) := by
  obtain ⟨a, b, ha, hb, ha', hb', hab⟩ := hp
  obtain ⟨D₁, h1, hr₁, -, -, hlt₁, -⟩ := (DiscSystem.empty h).exists_cons_band hl.contMDiff
    hl.regular
    hl.contMDiff₀ hl.regular₀ hl.pos_of_nonneg₀ (by simp [DiscSystem.slabs_empty])
    (DiscSystem.isCut_empty hl.contMDiff hl.regular) a (by simp [DiscSystem.slabs_empty]) ha'
  obtain ⟨D₂, -, hr₂, -, -, hlt₂, -⟩ := (DiscSystem.empty fun x => -h x).exists_cons_band
    hl.contMDiff.neg (regular_neg hl.regular) (f₀ := fun _ => -1) contMDiff_const
    (fun x hx => by norm_num at hx) (fun x hx => by norm_num at hx)
    (by simp [DiscSystem.slabs_empty])
    (DiscSystem.isCut_empty hl.contMDiff.neg (regular_neg hl.regular)) b.neg
    (by simp [DiscSystem.slabs_empty])
    (SpansIn.mono hb' fun x hx => ⟨by norm_num, neg_nonneg.2 hx.1⟩)
  refine ⟨⟨D₁, D₂, h1, ?_, hlt₁ fun hd => a.isEssential_iff.1 ha ?_,
    DiscSystem.weight_empty_neg (h := h) ▸ hlt₂ fun hd => b.isEssential_iff.1 hb ?_⟩⟩
  · rw [hr₁, hr₂, DiscSystem.rims_empty, DiscSystem.rims_empty, empty_union, empty_union]
    exact hab
  · exact a.isNullIn_of_boundsDiscIn (DiscSystem.zeros_empty h ▸ hd)
  · have := b.neg.isNullIn_of_boundsDiscIn hd
    rw [DiscSystem.zeros_empty] at this
    exact SpansIn.mono this fun x hx => neg_eq_zero.1 hx

omit [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A pair with left slabs thinned. -/
def thinLeft (P : SystemPair f₀ h) (τ : Fin P.left.card → ℝ) (hτ : ∀ i, 0 < τ i)
    (hle : ∀ i, τ i ≤ P.left.height i) : SystemPair f₀ h where
  left := P.left.withHeights τ hτ hle
  right := P.right
  left_subset := P.left.slabs_withHeights_subset.trans P.left_subset
  disjoint_rims := P.disjoint_rims
  left_lt := (P.left.weight_withHeights τ hτ hle).trans_lt P.left_lt
  right_lt := P.right_lt

omit [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Thinning keeps minimality. -/
theorem IsMinimal.thinLeft {P : SystemPair f₀ h} (hP : P.IsMinimal) (τ : Fin P.left.card → ℝ)
    (hτ : ∀ i, 0 < τ i) (hle : ∀ i, τ i ≤ P.left.height i) :
    (P.thinLeft τ hτ hle).IsMinimal := fun Q => by
  show (P.left.withHeights τ hτ hle).weight ≤ _ ∧
    (_ ≤ (P.left.withHeights τ hτ hle).weight → _)
  rw [P.left.weight_withHeights τ hτ hle]
  exact hP Q

omit [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A minimal pair may be taken with disjoint slabs. -/
theorem exists_thin {P : SystemPair f₀ h} (hP : P.IsMinimal) :
    ∃ Q : SystemPair f₀ h, Q.IsMinimal ∧ Disjoint Q.left.slabs Q.right.slabs := by
  have hdisj : Disjoint P.left.discs P.right.discs := disjoint_left.2 fun x h1 h2 => by
    rcases P.left.mem_rims_or_pos h1 with hr1 | hp1 <;>
      rcases P.right.mem_rims_or_pos h2 with hr2 | hp2
    · exact disjoint_left.1 P.disjoint_rims hr1 hr2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hr1
      linarith [show h x = 0 from P.left.rim_subset_zeros i hi]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hr2
      linarith [show -h x = 0 from P.right.rim_subset_zeros i hi]
    · linarith
  obtain ⟨U, V, hU, hV, hDU, hDV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    P.left.isCompact_discs P.right.isCompact_discs hdisj
  obtain ⟨τ, hτ, hle, hτU⟩ := P.left.exists_withHeights_subset hU hDU
  obtain ⟨σ, hσ, hσle, hσV⟩ := P.right.exists_withHeights_subset hV hDV
  refine ⟨⟨P.left.withHeights τ hτ hle, P.right.withHeights σ hσ hσle,
    P.left.slabs_withHeights_subset.trans P.left_subset, P.disjoint_rims,
    (P.left.weight_withHeights τ hτ hle).trans_lt P.left_lt,
    (P.right.weight_withHeights σ hσ hσle).trans_lt P.right_lt⟩, fun Q => ?_,
    hUV.mono hτU hσV⟩
  show (P.left.withHeights τ hτ hle).weight ≤ _ ∧
    (_ ≤ (P.left.withHeights τ hτ hle).weight → (P.right.withHeights σ hσ hσle).weight ≤ _)
  rw [P.left.weight_withHeights τ hτ hle, P.right.weight_withHeights σ hσ hσle]
  exact hP Q

/-- Some rim of the second system is the core of an essential band null in its disc. -/
theorem exists_essential_rimBand (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (P : SystemPair f₀ h) :
    ∃ e : Band h, e.IsEssential ∧ e.IsNullIn P.right.discs ∧ e.core ⊆ P.right.rims := by
  obtain ⟨i, hi⟩ := P.right.exists_essential_rim hh.neg (regular_neg hreg)
    (P.right_lt.trans_eq DiscSystem.weight_empty_neg.symm)
  obtain ⟨a, ha, hcore, hnull⟩ := P.right.exists_rimBand i
  obtain ⟨e, he, -⟩ := a.exists_of_isOpen (h' := h) isOpen_univ (subset_univ _)
    fun x _ hx => neg_eq_zero.1 hx
  refine ⟨e, e.isEssential_iff.2 fun ⟨F, hF, hFA, hFe⟩ => ?_,
    (SpansIn.congr hnull he.symm).mono (subset_iUnion _ i), ?_⟩
  · obtain ⟨z, hz, hne⟩ := hi F hF (hFA.mono_right fun x (hx : h x = 0) => neg_eq_zero.2 hx)
    exact hne (((hFe hz).trans (he hz)).trans (ha z hz))
  · rw [Band.core_congr e a he, hcore]
    exact subset_iUnion P.right.rim i

end SystemPair

end WaldhausenSphere
