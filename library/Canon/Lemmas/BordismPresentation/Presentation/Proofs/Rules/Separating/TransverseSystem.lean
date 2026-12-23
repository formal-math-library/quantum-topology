/-
A system of curves crossing once made transverse, keeping a stable property.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transversality

/-!
# Transverse systems with a property kept

A system of curves crossing once in a pattern without triangles is made transverse crossing by
crossing, one curve of the pair being moved by an isotopy which fixes a neighbourhood of all
curves outside the pair.  So a property stable under such steps holds of the transverse system.
`Surface.Transversality.exists_isTransverse_system` does not say which isotopies it uses; this
form does.

## Main results

* `BordismPresentation.Separating.exists_isTransverse_of_stable`: the transverse system.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff
open Surface (CrossOnce)

namespace BordismPresentation.Separating

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type*}

/-- The curves labelled in `s` cross once where `R` says so and are disjoint otherwise. -/
structure HasPattern (s : Finset ι) (R : ι → ι → Prop) (c : ι → SimpleClosedCurve (𝓡 2) F) :
    Prop where
  /-- Related curves cross once. -/
  crossOnce : ∀ i ∈ s, ∀ j ∈ s, R i j → CrossOnce (c i).range (c j).range
  /-- The others are apart. -/
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i j → Disjoint (c i).range (c j).range

variable {s : Finset ι} {R : ι → ι → Prop} {c : ι → SimpleClosedCurve (𝓡 2) F}

/-- **The transverse system**, with every property stable under a step. -/
theorem exists_isTransverse_of_stable (o : ManifoldOrientation (𝓡 2) F)
    (hsymm : ∀ i j, R i j → R j i) (hirr : ∀ i, ¬ R i i)
    (htri : ∀ i j k, R i j → R j k → R k i → False) (hc : HasPattern s R c)
    {P : (ι → SimpleClosedCurve (𝓡 2) F) → Prop} (hP : P c)
    (hstep : ∀ c₁ c₂ : ι → SimpleClosedCurve (𝓡 2) F, P c₁ → ∀ i ∈ s, ∀ j ∈ s, R i j →
      (∀ k, k ≠ i → c₂ k = c₁ k) → ∀ φ : F ≃ₜ F,
      (∀ k ∈ s, k ≠ i → k ≠ j → φ '' (c₁ k).range = (c₁ k).range) →
      φ '' (c₁ i).range = (c₂ i).range → HasPattern s R c₂ → P c₂) :
    ∃ c' : ι → SimpleClosedCurve (𝓡 2) F,
      (∀ i, ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧ (c' i).range = h '' (c i).range) ∧
      HasPattern s R c' ∧ P c' ∧ ∀ i ∈ s, ∀ j ∈ s, R i j → (c' i).IsTransverse (c' j) := by
  classical
  suffices key : ∀ D : Finset (ι × ι), D ⊆ (s ×ˢ s).filter (fun ij => R ij.1 ij.2) →
      ∃ c' : ι → SimpleClosedCurve (𝓡 2) F,
        (∀ i, ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧ (c' i).range = h '' (c i).range) ∧
        HasPattern s R c' ∧ P c' ∧ ∀ ij ∈ D, (c' ij.1).IsTransverse (c' ij.2) by
    obtain ⟨c', h₁, h₂, h₃, h₄⟩ := key _ subset_rfl
    exact ⟨c', h₁, h₂, h₃, fun i hi j hj hR => h₄ (i, j) (by simp [hi, hj, hR])⟩
  intro D
  induction D using Finset.induction with
  | empty => exact fun _ => ⟨c, fun i => ⟨id, IsIsotopicToIdIn.id, (image_id _).symm⟩, hc, hP,
      by simp⟩
  | @insert ij D hij ih =>
    intro hD
    obtain ⟨i, j⟩ := ij
    obtain ⟨hi, hj, hR⟩ : i ∈ s ∧ j ∈ s ∧ R i j := by
      simpa [and_assoc] using hD (Finset.mem_insert_self _ _)
    obtain ⟨c', hiso, hpat, hPc, hT⟩ := ih fun x hx => hD (Finset.mem_insert_of_mem hx)
    have hne : i ≠ j := fun h => hirr i (h.symm ▸ hR)
    -- the other curves miss the crossing
    set O := (s.erase i).erase j with hO
    have hOmem : ∀ {k}, k ∈ O ↔ k ∈ s ∧ k ≠ i ∧ k ≠ j := by
      intro k
      simp only [hO, Finset.mem_erase]
      tauto
    have hapart : ∀ k ∈ O, Disjoint ((c' i).range ∩ (c' j).range) (c' k).range := fun k hk => by
      obtain ⟨hks, hki, hkj⟩ := hOmem.1 hk
      by_cases hik : R i k
      · refine (hpat.disjoint j hj k hks (Ne.symm hkj) fun hjk => ?_).mono_left inter_subset_right
        exact htri i j k hR hjk (hsymm _ _ hik)
      · exact (hpat.disjoint i hi k hks (Ne.symm hki) hik).mono_left inter_subset_left
    obtain ⟨h, a, hh, hfix, ha, hTij, hint⟩ := Surface.Transversality.exists_isTransverse_pair o
      (hpat.crossOnce i hi j hj hR)
      (isClosed_biUnion_finset fun k (_ : k ∈ O) => (c' k).isCompact_range.isClosed)
      (disjoint_iUnion₂_right.2 hapart)
    obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
    have hφ' : ⇑φ.toHomeomorph = h := by rw [Diffeomorph.coe_toHomeomorph, hφ]
    have har : a.range = h '' (c' i).range :=
      (congrArg range (funext ha)).trans (range_comp h (c' i).toFun)
    have hkeep : ∀ k ∈ O, ∀ x ∈ (c' k).range, ∀ᶠ y in 𝓝 x, h y = y := fun k hk x hx =>
      hfix x (mem_biUnion hk hx)
    have himg : ∀ k ∈ O, h '' (c' k).range = (c' k).range := fun k hk =>
      (image_congr fun x hx => (hkeep k hk x hx).self_of_nhds).trans (image_id _)
    -- the new curve against the others
    have hcross : ∀ k ∈ s, R i k → CrossOnce a.range (c' k).range := fun k hk hik => by
      rcases eq_or_ne k j with rfl | hkj
      · refine Surface.Transversality.crossOnce_of_isTransverse o hTij ?_
        have he := (hpat.crossOnce i hi k hk hik).encard_inter
        rw [hint, ← Nat.cast_inj (R := ℕ∞), (finite_of_encard_eq_coe (k := 1) he).cast_ncard_eq, he,
          Nat.cast_one]
      · rw [har, ← himg k (hOmem.2 ⟨hk, fun he => hirr i (he ▸ hik), hkj⟩), ← hφ']
        exact (hpat.crossOnce i hi k hk hik).image φ.toHomeomorph.isOpenEmbedding
    have hdisj : ∀ k ∈ s, k ≠ i → ¬ R i k → Disjoint a.range (c' k).range := fun k hk hki hik => by
      rw [har, ← himg k (hOmem.2 ⟨hk, hki, fun he => hik (he ▸ hR)⟩), ← hφ']
      exact (disjoint_image_iff φ.toHomeomorph.injective).2
        (hpat.disjoint i hi k hk (Ne.symm hki) hik)
    set c'' := update c' i a with hc''
    have hpat' : HasPattern s R c'' := by
      refine ⟨fun k hk l hl hkl => ?_, fun k hk l hl hkl hn => ?_⟩ <;>
        rcases eq_or_ne k i with rfl | hki
      · rw [hc'', update_self, update_of_ne fun he : l = k => hirr k (he ▸ hkl)]
        exact hcross l hl hkl
      · rcases eq_or_ne l i with rfl | hli
        · rw [hc'', update_self, update_of_ne hki]
          exact (hcross k hk (hsymm _ _ hkl)).symm
        · rw [hc'', update_of_ne hki, update_of_ne hli]
          exact hpat.crossOnce k hk l hl hkl
      · rw [hc'', update_self, update_of_ne (Ne.symm hkl)]
        exact hdisj l hl (Ne.symm hkl) hn
      · rcases eq_or_ne l i with rfl | hli
        · rw [hc'', update_self, update_of_ne hki]
          exact (hdisj k hk hki fun h' => hn (hsymm _ _ h')).symm
        · rw [hc'', update_of_ne hki, update_of_ne hli]
          exact hpat.disjoint k hk l hl hkl hn
    have hP' : P c'' := hstep c' c'' hPc i hi j hj hR (fun k hk => update_of_ne hk _ _)
      φ.toHomeomorph (fun k hk hki hkj => by rw [hφ', himg k (hOmem.2 ⟨hk, hki, hkj⟩)])
      (by rw [hφ', hc'', update_self, har]) hpat'
    refine ⟨c'', fun k => ?_, hpat', hP', fun x hx => ?_⟩
    · rcases eq_or_ne k i with rfl | hki
      · obtain ⟨h₀, hh₀, hr₀⟩ := hiso k
        exact ⟨h ∘ h₀, hh.comp hh₀, by rw [hc'', update_self, har, hr₀, image_image]; rfl⟩
      · rw [hc'', update_of_ne hki]
        exact hiso k
    · obtain ⟨k, l⟩ := x
      obtain ⟨hk, hl, hkl⟩ : k ∈ s ∧ l ∈ s ∧ R k l := by simpa [and_assoc] using hD hx
      -- an old crossing stays transverse
      have hnew : ∀ m ∈ s, m ≠ i → (m ≠ j → (c' i).IsTransverse (c' m)) →
          a.IsTransverse (c' m) := fun m hm hmi hold => by
        rcases eq_or_ne m j with rfl | hmj
        · exact hTij
        · exact Surface.Transversality.isTransverse_of_eventually_eq hh.bijective.1 ha
            (hkeep m (hOmem.2 ⟨hm, hmi, hmj⟩)) (hold hmj)
      have hxD : k ≠ i ∨ l ≠ j → (c' k).IsTransverse (c' l) := fun hne' =>
        hT (k, l) ((Finset.mem_insert.1 hx).resolve_left fun he => by simp_all)
      rcases eq_or_ne k i with rfl | hki
      · rw [hc'', update_self, update_of_ne (fun he : l = k => hirr k (he ▸ hkl))]
        exact hnew l hl (fun he => hirr k (he ▸ hkl)) fun h' => hxD (.inr h')
      · rcases eq_or_ne l i with rfl | hli
        · rw [hc'', update_self, update_of_ne hki]
          exact (hnew k hk hki fun _ => (hxD (.inl hki)).symm).symm
        · rw [hc'', update_of_ne hki, update_of_ne hli]
          exact hxD (.inl hki)

end BordismPresentation.Separating
