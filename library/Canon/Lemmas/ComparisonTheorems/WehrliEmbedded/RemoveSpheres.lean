/-
Spheres in a window are removed from a surface of a local theory.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.OddSphere
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PlanarCut
import Canon.Lemmas.FurtherNotions.AnnularCobordism.ClosedPart

/-!
# Removing spheres

In a local theory on a connected open set, let a part of a surface in a window consist of spheres.
They are removed one after the other, an innermost one first.  Their dots go in pairs to a sphere
beside the window, which has an odd number of dots.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.cls_mem_of_spheres`: spheres are removed.
-/

open Set Function FurtherNotions FurtherNotions.AnnularCobordism

namespace ComparisonTheorems.WehrliEmbedded

/-- **An innermost sphere** may be removed from finitely many spheres. -/
theorem exists_removable_sphere {T : Set (ℂ × ℝ)} (hT : IsHypersurface T) (hc : IsCompact T)
    (hs : ∀ K ∈ pieces T, IsClosedSphere K) (hne : T.Nonempty) :
    ∃ e, IsWindow univ e ∧ e ⁻¹' T = sphere ∧ IsCompact (T \ range e) ∧
      (∀ K ∈ pieces (T \ range e), IsClosedSphere K) ∧
        (pieces (T \ range e)).ncard < (pieces T).ncard := by
  have hfin : Module.finrank ℝ (ℂ × ℝ) = 3 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  obtain ⟨K, hK, e, he, heT, heK⟩ := exists_innermost_sphere hT hc hs hne
  have := hT.locallyConnectedSpace hfin hc.isClosed
  have hZ : IsClosed (T \ K) := isClosed_sdiff_of_mem_pieces hc.isClosed hK
  have hTK : T \ range e = T \ K := by
    ext q
    refine and_congr_right fun hq => not_congr ⟨?_, fun h => ?_⟩
    · rintro ⟨r, rfl⟩
      exact heK ▸ mem_image_of_mem e (heT.subset hq)
    · exact image_subset_range e _ (heK.superset h)
  have hpieces : pieces T = {K} ∪ pieces (T \ K) := by
    conv_lhs => rw [← union_sdiff_cancel (subset_of_mem_pieces hK),
      pieces_union (hs K hK).isCompact.isClosed hZ disjoint_sdiff_right]
    rw [pieces_of_isConnected]
    obtain ⟨x, hx, rfl⟩ := hK
    exact isConnected_connectedComponentIn_iff.2 hx
  refine ⟨e, he, heT, ?_⟩
  rw [hTK]
  refine ⟨hc.of_isClosed_subset hZ sdiff_subset, fun L hL => hs L (hpieces ▸ Or.inr hL), ?_⟩
  rw [hpieces]
  refine ncard_lt_ncard ⟨subset_union_right, fun h => ?_⟩ (hpieces ▸ hT.finite_pieces hfin hc)
  obtain ⟨x, hx⟩ := nonempty_of_mem_pieces hK
  exact (subset_of_mem_pieces (h (Or.inl rfl)) hx).2 hx

namespace LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] {L : LocalTheory Ω S V}

/-- In a window a surface is smooth everywhere. -/
theorem isHypersurface_preimage (L : LocalTheory Ω S V) {b : ℂ × ℝ → ℂ × ℝ} (hb : IsWindow Ω b)
    (W : S) : IsHypersurface (b ⁻¹' L.carrier W) := fun q hq =>
  (L.isSurfaceAt W (b q) hq (hb.range_subset (mem_range_self q))).preimage isOpen_univ (mem_univ q)
    hb.contDiff.contDiffOn (hb.bijective_fderiv q).2

/-- A surface that is empty in a window is what another one is outside it. -/
theorem eq_sdiff_of_looksLike_empty {W W' : S} {e : ℂ × ℝ → ℂ × ℝ} (h : L.LooksLike e ∅ ∅ W')
    (h' : L.AgreeOff e W W') :
    L.carrier W' = L.carrier W \ range e ∧ L.dots W' = L.dots W \ range e :=
  ⟨by rw [h'.1, (preimage_eq_empty_iff.1 h.1).sdiff_eq_left],
    by rw [h'.2, (preimage_eq_empty_iff.1 h.2).sdiff_eq_left]⟩

/-- **Removing spheres.**  In a window let the components of a surface be spheres, and let there be
a sphere with an odd number of dots beside the window.  The class lies in each subgroup that
contains the classes of the surfaces without the spheres in the window, but with a sphere with an
odd number of dots beside it. -/
theorem cls_mem_of_spheres (hΩ : IsPreconnected Ω) (A : AddSubgroup V) {b s : ℂ × ℝ → ℂ × ℝ}
    (hb : IsWindow Ω b) (hbs : Disjoint (range b) (range s)) {E : S} (hE : L.LooksLike b ∅ ∅ E)
    (hA : ∀ k T, L.AddsSphere E s (1 + 2 * k) T → L.cls T ∈ A) {W U : S} {k : ℕ}
    (hc : IsCompact (b ⁻¹' L.carrier W)) (hs : ∀ K ∈ pieces (b ⁻¹' L.carrier W), IsClosedSphere K)
    (hoff : L.AgreeOff b W E) (hU : L.AddsSphere W s (1 + 2 * k) U) : L.cls U ∈ A := by
  induction hn : (pieces (b ⁻¹' L.carrier W)).ncard + (b ⁻¹' L.dots W).ncard using
    Nat.strong_induction_on generalizing W U k with
  | _ n ih =>
    have hd : ∀ W, b ⁻¹' L.dots W ⊆ b ⁻¹' L.carrier W := fun W =>
      preimage_mono ((L.dots_subset W).trans inter_subset_left)
    have hdf : ∀ W, (b ⁻¹' L.dots W).Finite := fun W =>
      (L.finite_dots W).preimage hb.injective.injOn
    rcases (b ⁻¹' L.carrier W).eq_empty_or_nonempty with h0 | hne
    · have : W = E := eq_of_looksLike ⟨h0, subset_empty_iff.1 (h0 ▸ hd W)⟩ hE hoff
      exact hA k U (this ▸ hU)
    obtain ⟨e, he, heT, hcT, hsT, hlt⟩ :=
      exists_removable_sphere (L.isHypersurface_preimage hb W) hc hs hne
    have hbe : IsWindow Ω (b ∘ e) := hb.precomp he
    have hbes : Disjoint (range (b ∘ e)) (range s) := hbs.mono_left (range_comp_subset_range e b)
    obtain ⟨P, hP, hPn, hUd⟩ := hU.exists_dots
    have hPf : P.Finite := finite_of_ncard_ne_zero (by omega)
    -- the sphere beside the window is not seen in it
    have hsee : ∀ A B : Set (ℂ × ℝ), (b ∘ e) ⁻¹' (A ∪ s '' B) = (b ∘ e) ⁻¹' A := fun A B => by
      rw [preimage_union, preimage_eq_empty (hbes.symm.mono_left (image_subset_range s B)),
        union_empty]
    have hUe : (b ∘ e) ⁻¹' L.carrier U = sphere := by rw [hU.carrier_eq, hsee, preimage_comp, heT]
    have hUde : (b ∘ e) ⁻¹' L.dots U = (b ∘ e) ⁻¹' L.dots W := by rw [hUd, hsee]
    have hDf : ((b ∘ e) ⁻¹' L.dots W).Finite := (L.finite_dots W).preimage hbe.injective.injOn
    rcases lt_trichotomy ((b ∘ e) ⁻¹' L.dots W).ncard 1 with h | h | h
    · -- no dots
      rw [L.cls_eq_zero_of_sphere hbe hUe
        (hUde.trans ((ncard_eq_zero hDf).1 (Nat.lt_one_iff.1 h)))]
      exact A.zero_mem
    · -- one dot
      obtain ⟨p, hp⟩ := ncard_eq_one.1 h
      obtain ⟨W', hW', hWW'⟩ := L.exists_implant W hbe heT isClosed_empty (fun _ h => h.elim)
        isCompact_sphere (fun q hq => iff_of_false (notMem_empty q) hq) finite_empty
        (empty_subset _)
      obtain ⟨hW'c, hW'd⟩ := eq_sdiff_of_looksLike_empty hW' hWW'
      have hW's : Disjoint (L.carrier W') (range s) := hU.disjoint.mono_left (hW'c ▸ sdiff_subset)
      obtain ⟨U', hU'c, hU'd⟩ := exists_addSphere hU.isWindow hW's hP hPf
      have hbW' : b ⁻¹' L.carrier W' = b ⁻¹' L.carrier W \ range e := by
        rw [hW'c, preimage_sdiff, range_comp, hb.injective.preimage_image]
      rw [L.cls_eq_of_dottedSphere hbe hUe (hUde.trans hp) (by rw [hU'c, hsee, hW'.1])
        (by rw [hU'd, hsee, hW'.2]) (by rw [hU.carrier_eq, hU'c, union_sdiff_distrib, hWW'.1,
          union_sdiff_distrib]) (by rw [hUd, hU'd, union_sdiff_distrib, hWW'.2,
            union_sdiff_distrib])]
      refine ih _ ?_ (hbW' ▸ hcT) (hbW' ▸ hsT)
        ((hWW'.mono (range_comp_subset_range e b)).symm.trans hoff)
        ⟨hU.isWindow, hW's, hU'c, P, hP, hPn, hU'd⟩ rfl
      rw [← hn, hbW']
      exact add_lt_add_of_lt_of_le hlt
        (ncard_le_ncard (preimage_mono (hW'd ▸ sdiff_subset)) (hdf W))
    · -- a pair of dots moves to the sphere beside the window
      obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_ncard hDf).1 h
      have hsph : ∀ q, (b ∘ e) q ∈ L.dots W → q ∈ sphere := fun q hq => heT.subset (hd W hq)
      obtain ⟨W', hW', hW'd⟩ := L.exists_dots W (P := L.dots W \ {(b ∘ e) x, (b ∘ e) y})
        (L.finite_dots W).sdiff (sdiff_subset.trans (L.dots_subset W))
      obtain ⟨U', hU'⟩ := exists_addsSphere hU.isWindow (hW' ▸ hU.disjoint) (1 + 2 * k + 2)
      rw [hU.cls_eq_of_pair hΩ hU' hW'.symm (T := (b ∘ e) '' sphere)
        (isConnected_sphere.isPreconnected.image _ hbe.contDiff.continuous.continuousOn)
        (subset_inter (image_subset_iff.2 heT.superset)
          ((image_subset_range _ _).trans hbe.range_subset)) (mem_image_of_mem _ (hsph x hx))
        (mem_image_of_mem _ (hsph y hy)) (hbe.injective.ne hxy) (by simp [hW'd]) (by simp [hW'd])
        (by
          rw [hW'd]
          ext z
          by_cases h1 : z = (b ∘ e) x <;> by_cases h2 : z = (b ∘ e) y <;> simp_all)]
      refine ih _ ?_ (hW' ▸ hc) (hW' ▸ hs) ⟨by rw [hW', hoff.1], ?_⟩ (k := k + 1) hU' rfl
      · rw [← hn, hW']
        refine Nat.add_lt_add_left (ncard_lt_ncard ⟨preimage_mono (hW'd ▸ sdiff_subset),
          fun h1 => ?_⟩ (hdf W)) _
        have h2 : b (e x) ∈ L.dots W' := h1 hx
        rw [hW'd] at h2
        exact h2.2 (Or.inl rfl)
      · rw [← hoff.2, hW'd]
        ext z
        simp only [Set.mem_sdiff]
        refine ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, fun h2 => h1.2 ?_⟩, h1.2⟩⟩
        rcases h2 with rfl | rfl <;> exact mem_range_self _

end LocalTheory

end ComparisonTheorems.WehrliEmbedded
