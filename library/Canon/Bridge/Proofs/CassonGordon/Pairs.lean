/-
Minimal pairs without inessential rims, and the rims of their first systems.
-/
import Canon.Bridge.Proofs.Waldhausen.PairCut

/-!
# Minimal pairs with essential rims

Among the minimal pairs of systems with disjoint slabs one with fewest discs has no rim that
bounds a singular disc in the surface: such a disc could be left out without changing the weight.
A rim of the first system then either reduces the layer or compresses the surface surgered along
the second system.

## Main definitions

* `CassonGordon.EssentialRims D`

## Main results

* `CassonGordon.exists_minimal_essential`
* `CassonGordon.reducesIn_or_essential_left`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h f₀ : N → ℝ}

/-- No rim of the system bounds a singular disc in the surface. -/
def EssentialRims (D : DiscSystem h) : Prop :=
  ∀ i, ∀ F : ℂ → N, ContinuousOn F (closedBall 0 1) → MapsTo F (closedBall 0 1) {x | h x = 0} →
    ∃ z ∈ sphere (0 : ℂ) 1, F z ≠ D.chart i (z, 0)

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A disc whose rim is null in the surface can be left out. -/
theorem exists_smaller (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {D : DiscSystem h}
    (hD : ¬EssentialRims D) :
    ∃ D' : DiscSystem h, D'.card < D.card ∧ D'.weight = D.weight ∧ D'.slabs ⊆ D.slabs ∧
      D'.rims ⊆ D.rims := by
  classical
  simp only [EssentialRims, not_forall, not_exists, not_and, not_not] at hD
  obtain ⟨i, F, hF, hFA, hF1⟩ := hD
  let e := Fintype.equivFin {j : Fin D.card // j ≠ i}
  let f : Fin (Fintype.card {j : Fin D.card // j ≠ i}) → Fin D.card := fun k => (e.symm k).1
  have hf : Injective f := Subtype.val_injective.comp e.symm.injective
  refine ⟨D.restrict f hf, ?_,
    D.exists_erase hh hreg f hf i (fun k => (e.symm k).2) (fun j => ?_) hF
      (hFA.mono_right subset_union_left) hF1,
    iUnion_subset fun k => subset_iUnion (fun j => D.chart j '' slab (D.height j)) (f k),
    iUnion_subset fun k => subset_iUnion D.rim (f k)⟩
  · show Fintype.card {j : Fin D.card // j ≠ i} < D.card
    simpa using Fintype.card_subtype_lt (p := fun j : Fin D.card => j ≠ i) (x := i) (by simp)
  · exact (em (j = i)).imp_right fun hj => ⟨e ⟨j, hj⟩, by simp [f]⟩

/-- Some minimal pair has disjoint slabs and no inessential rim. -/
theorem exists_minimal_essential (hl : IsLayer f₀ h fun _ => 1)
    (hne : Nonempty (SystemPair f₀ h)) :
    ∃ P : SystemPair f₀ h, P.IsMinimal ∧ Disjoint P.left.slabs P.right.slabs ∧
      EssentialRims P.left ∧ EssentialRims P.right := by
  classical
  have hex : ∃ n, ∃ P : SystemPair f₀ h, P.IsMinimal ∧ Disjoint P.left.slabs P.right.slabs ∧
      P.left.card + P.right.card = n := by
    obtain ⟨P₀, hP₀⟩ := SystemPair.exists_isMinimal hne
    obtain ⟨P, hP, hPd⟩ := SystemPair.exists_thin hP₀
    exact ⟨_, P, hP, hPd, rfl⟩
  obtain ⟨P, hP, hd, hn⟩ := Nat.find_spec hex
  refine ⟨P, hP, hd, ?_, ?_⟩
  · by_contra hc
    obtain ⟨D, hcard, hw, hs, hr⟩ := exists_smaller hl.contMDiff hl.regular hc
    let Q : SystemPair f₀ h :=
      ⟨D, P.right, hs.trans P.left_subset, P.disjoint_rims.mono_left hr, hw ▸ P.left_lt,
        P.right_lt⟩
    refine Nat.find_min hex (show D.card + P.right.card < _ by omega) ⟨Q, fun R => ?_,
      hd.mono_left hs, rfl⟩
    show D.weight ≤ _ ∧ (_ ≤ D.weight → _)
    rw [hw]
    exact hP R
  · by_contra hc
    obtain ⟨D, hcard, hw, hs, hr⟩ := exists_smaller hl.contMDiff.neg (regular_neg hl.regular) hc
    let Q : SystemPair f₀ h :=
      ⟨P.left, D, P.left_subset, P.disjoint_rims.mono_right hr, P.left_lt, hw ▸ P.right_lt⟩
    refine Nat.find_min hex (show P.left.card + D.card < _ by omega) ⟨Q, fun R => ?_,
      hd.mono_right hs, rfl⟩
    show P.left.weight ≤ _ ∧ (_ → D.weight ≤ _)
    rw [hw]
    exact hP R

/-- An essential rim of the first system either reduces the layer or is essential in the surface
surgered along the second. -/
theorem reducesIn_or_essential_left (hl : IsLayer f₀ h fun _ => 1) {P : SystemPair f₀ h}
    (C : PairCut P) :
    ReducesIn f₀ h ∨ ∃ e₂ : Band (fun x => -C.g₂ x), e₂.IsEssential ∧
      e₂.IsNullIn P.left.discs := by
  obtain ⟨i, hi⟩ := P.left.exists_essential_rim hl.contMDiff hl.regular P.left_lt
  obtain ⟨e, he, hcore, hnull⟩ := P.left.exists_rimBand i
  have hess : e.IsEssential := e.isEssential_iff.2 fun ⟨F, hF, hFA, hFe⟩ => by
    obtain ⟨z, hz, hne⟩ := hi F hF hFA
    exact hne ((hFe hz).trans (he z hz))
  have hn : e.IsNullIn P.left.discs := hnull.mono (subset_iUnion _ i)
  have hd : Disjoint e.core P.right.slabs := C.disjoint_slabs.mono_left
    ((hcore.le.trans (subset_iUnion P.left.rim i)).trans P.left.rims_subset_slabs)
  obtain ⟨e₂, he₂⟩ := exists_band_off (h' := fun x => -C.g₂ x)
    (isClosed_iUnion_of_finite P.right.isClosed_slab)
    (fun x hx h0 => by rw [(C.isCut_right.eq_zero_iff x hx).2 (by rw [h0, neg_zero]), neg_zero])
    e hd
  by_cases h₂ : e₂.IsEssential
  · exact Or.inr ⟨e₂, h₂, SpansIn.congr hn he₂.symm⟩
  refine Or.inl ⟨e, hess, hn.mono fun x hx => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact ⟨(P.left_subset (P.left.discs_subset_slabs hx) : f₀ x < 0).le,
      P.left.disc_subset_nonneg j hj⟩
  rw [Band.isEssential_iff, not_not] at h₂
  have hz : {x | -C.g₂ x = 0} = P.right.zeros := by
    rw [← C.isCut_right.zeros_eq]
    exact Set.ext fun x => neg_eq_zero
  rw [hz] at h₂
  obtain ⟨κ, hκ, hκm, hκid⟩ := P.right.exists_collapseCaps hl.contMDiff.neg.continuous
  refine (h₂.of_map (b := e) hκ hκm fun z hz' => ?_).mono ?_
  · have hmem : e₂.toFun z ∈ P.right.zeros \ P.right.slabs :=
      ⟨hz.subset (e₂.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz'))),
        he₂ hz' ▸ disjoint_left.1 hd (mem_image_of_mem _ hz')⟩
    exact (hκid hmem).trans (he₂ hz')
  · rintro x (hx | hx)
    · exact (neg_eq_zero.1 hx).le
    · exact P.right_discs_subset hx

end CassonGordon
