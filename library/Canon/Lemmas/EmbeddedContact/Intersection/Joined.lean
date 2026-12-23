/-
Homotopies that keep the intersection number of two surfaces.
-/
import Canon.Lemmas.Manifold.SmoothOffClosed
import Canon.Lemmas.Published5.Coincidence.Isotopy

/-!
# Maps that are joined off a compact set of intersections

Two maps of a surface to the symplectisation of a closed three-manifold are joined if a homotopy
between them meets a given map in a compact set only.  Then they have the same intersection number
with it.

## Main definitions

* `EmbeddedContact.AreJoined f g g'`: the maps `g` and `g'` are joined, relative to `f`.

## Main results

* `EmbeddedContact.AreJoined.symm`, `EmbeddedContact.AreJoined.trans`: this is a symmetric and
  transitive relation.
* `EmbeddedContact.AreJoined.intersectionNumber_eq`: the intersection numbers agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D D' : Type*} [TopologicalSpace D] [TopologicalSpace D'] [ChartedSpace ℂ D']

/-- The continuous maps `g` and `g'` to the symplectisation are joined by a homotopy `H`, stationary
in the first and the last third of the time, which meets the map `f` in a compact set only and is
smooth off a compact set of points. -/
structure IsJoining (f : D → ℝ × M) (g g' : D' → ℝ × M) (H : ℝ × D' → ℝ × M) : Prop where
  continuous : Continuous H
  eq_start : ∀ t ≤ (1 / 3 : ℝ), ∀ b, H (t, b) = g b
  eq_end : ∀ t, (2 / 3 : ℝ) ≤ t → ∀ b, H (t, b) = g' b
  exists_meeting : ∃ K : Set (D × D'), IsCompact K ∧ ∀ t a b, f a = H (t, b) → (a, b) ∈ K
  exists_contMDiffAt : ∃ L : Set D', IsCompact L ∧ ∀ t, ∀ b ∉ L,
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ H (t, b)

/-- The maps `g` and `g'` are joined off a compact set of intersections with `f`. -/
def AreJoined (f : D → ℝ × M) (g g' : D' → ℝ × M) : Prop := ∃ H, IsJoining f g g' H

variable {f : D → ℝ × M} {g g' g'' : D' → ℝ × M}

/-- The homotopy is read backwards. -/
theorem AreJoined.symm (h : AreJoined f g g') : AreJoined f g' g := by
  obtain ⟨H, hc, h0, h1, ⟨K, hK, hHK⟩, L, hL, hHL⟩ := h
  refine ⟨fun p => H (1 - p.1, p.2), hc.comp ((continuous_const.sub continuous_fst).prodMk
    continuous_snd), fun t ht b => h1 _ (by linarith) b, fun t ht b => h0 _ (by linarith) b,
    ⟨K, hK, fun t a b h => hHK _ a b h⟩, L, hL, fun t b hb => ?_⟩
  exact (hHL (1 - t) b hb).comp (t, b)
    ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

/-- One homotopy runs after the other. -/
theorem AreJoined.trans (h : AreJoined f g g') (h' : AreJoined f g' g'') : AreJoined f g g'' := by
  obtain ⟨H, hc, h0, h1, ⟨K, hK, hHK⟩, L, hL, hHL⟩ := h
  obtain ⟨H', hc', h0', h1', ⟨K', hK', hHK'⟩, L', hL', hHL'⟩ := h'
  let A : ℝ × D' → ℝ × M := fun p => H (3 * p.1 - 2 / 3, p.2)
  let A' : ℝ × D' → ℝ × M := fun p => H' (3 * p.1 - 4 / 3, p.2)
  have hA : Continuous A := hc.comp (((continuous_const.mul continuous_fst).sub
    continuous_const).prodMk continuous_snd)
  have hA' : Continuous A' := hc'.comp (((continuous_const.mul continuous_fst).sub
    continuous_const).prodMk continuous_snd)
  have hl : ∀ t : ℝ, 4 / 9 ≤ t → ∀ b, A (t, b) = g' b := fun t ht b => h1 _ (by dsimp; linarith) b
  have hr : ∀ t : ℝ, t ≤ 5 / 9 → ∀ b, A' (t, b) = g' b :=
    fun t ht b => h0' _ (by dsimp; linarith) b
  refine ⟨fun p => if p.1 ≤ 1 / 2 then A p else A' p, ?_, fun t ht b => ?_, fun t ht b => ?_,
    ⟨K ∪ K', hK.union hK', fun t a b h => ?_⟩, L ∪ L', hL.union hL', fun t b hb => ?_⟩
  · refine hA.if_le hA' continuous_fst continuous_const fun p hp => ?_
    exact (hl _ (by rw [hp]; norm_num) _).trans (hr _ (by rw [hp]; norm_num) _).symm
  · rw [if_pos (by dsimp; linarith)]
    exact h0 _ (by dsimp; linarith) b
  · rw [if_neg (by dsimp; linarith)]
    exact h1' _ (by dsimp; linarith) b
  · dsimp only at h
    split_ifs at h
    · exact Or.inl (hHK _ a b h)
    · exact Or.inr (hHK' _ a b h)
  · obtain ⟨hb, hb'⟩ := not_or.1 hb
    have hs : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
        fun p : ℝ × D' => (3 * p.1 - c, p.2) := fun c =>
      ((contMDiff_const.mul contMDiff_fst).sub contMDiff_const).prodMk contMDiff_snd
    rcases lt_or_ge t (5 / 9) with ht | ht
    · refine ((hHL (3 * t - 2 / 3) b hb).comp (t, b) (hs _).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (x := (t, b)) ht] with p hp
      split_ifs with h
      · rfl
      · exact (hr _ (le_of_lt hp) _).trans (hl _ (by linarith [not_le.1 h]) _).symm
    · refine ((hHL' (3 * t - 4 / 3) b hb').comp (t, b) (hs _).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (x := (t, b))
        (show (1 / 2 : ℝ) < t by linarith)] with p hp
      exact if_neg (not_le.2 hp)

/-- **Invariance of intersection numbers**: maps to the symplectisation of a closed manifold that
are joined off a compact set of intersections with a proper map have the same intersection number
with it. -/
theorem AreJoined.intersectionNumber_eq [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [ChartedSpace ℂ D] [IsManifold 𝓘(ℝ, ℂ) ∞ D] [IsManifold 𝓘(ℝ, ℂ) ∞ D'] [T2Space D] [T2Space D']
    [SigmaCompactSpace D'] {oD : Manifold.Orientation 𝓘(ℝ, ℂ) D}
    {oD' : Manifold.Orientation 𝓘(ℝ, ℂ) D'}
    {oN : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × M)}
    (h : AreJoined f g g') (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f) (hfp : IsProperMap f)
    (hg : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g)
    (hg' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g')
    (h₀ : Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g f)
    (h₁ : Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g' f) :
    Manifold.intersectionNumber oD' oD oN g f = Manifold.intersectionNumber oD' oD oN g' f := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := D') 𝓘(ℝ, ℂ)
  obtain ⟨H, hc, hs, he, ⟨K, hK, hHK⟩, L, hL, hHL⟩ := h
  obtain ⟨L', hL', hLL'⟩ := exists_compact_superset hL
  have hsm : ∀ p ∉ Icc (1 / 3 : ℝ) (2 / 3) ×ˢ L,
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ H p := by
    rintro ⟨t, b⟩ hp
    by_cases hb : b ∈ L
    · rcases not_and_or.1 fun h : (1 / 3 : ℝ) ≤ t ∧ t ≤ 2 / 3 => hp ⟨h, hb⟩ with ht | ht
      · refine (hg.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (x := (t, b)) (not_le.1 ht)]
          with q hq
        exact hs _ (le_of_lt hq) _
      · refine (hg'.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (x := (t, b)) (not_le.1 ht)]
          with q hq
        exact he _ (le_of_lt hq) _
    · exact hHL t b hb
  obtain ⟨F, hF, hFH⟩ := Manifold.exists_contMDiff_eqOn_compl (n := 3) hc
    (isClosed_Icc.prod hL.isClosed) (isOpen_Ioo.prod isOpen_interior)
    (prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩ : _ ⊆ Ioo (0 : ℝ) 1) hLL') hsm
  have h0 : (fun b => F (0, b)) = g := funext fun b =>
    (hFH _ fun h => lt_irrefl _ h.1.1).trans (hs 0 (by norm_num) b)
  have h1 : (fun b => F (1, b)) = g' := funext fun b =>
    (hFH _ fun h => lt_irrefl _ h.1.2).trans (he 1 (by norm_num) b)
  rw [← h0, ← h1]
  refine Published5.intersectionNumber_eq_of_homotopy (by simp) hF hf
    (K := Prod.swap '' K ∪ L' ×ˢ (f ⁻¹' (F '' (Icc 0 1 ×ˢ L')))) ((hK.image continuous_swap).union
      (hL'.prod (hfp.isCompact_preimage ((isCompact_Icc.prod hL').image hF.continuous))))
    (fun t ht b a hab => ?_) (h0 ▸ h₀) (h1 ▸ h₁)
  by_cases hp : (t, b) ∈ Ioo (0 : ℝ) 1 ×ˢ interior L'
  · exact Or.inr ⟨interior_subset hp.2, (t, b), ⟨ht, interior_subset hp.2⟩, hab⟩
  · exact Or.inl ⟨(a, b), hHK t a b (hab.symm.trans (hFH _ hp)), rfl⟩

end EmbeddedContact
