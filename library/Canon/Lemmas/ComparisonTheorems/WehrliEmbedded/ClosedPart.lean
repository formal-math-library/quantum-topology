/-
Closed parts of a surface of a local theory.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LevelCut

/-!
# Closed parts of a surface

Let a surface of a local theory on a connected open set be compact in a window.  Modulo the
relations it is a sum of surfaces in which this part is a single sphere with an odd number of dots.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.cls_mem_of_isCompact`
-/

open Set Function Metric FurtherNotions FurtherNotions.AnnularCobordism

namespace ComparisonTheorems.WehrliEmbedded.LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] {L : LocalTheory Ω S V}

/-- Closed parts of a surface, with a place for a sphere beside the window. -/
theorem cls_mem_of_beside (hΩ : IsPreconnected Ω) (H : AddSubgroup V) {b s : ℂ × ℝ → ℂ × ℝ}
    (hb : IsWindow Ω b) (hs : IsWindow Ω s) (hbs : Disjoint (range b) (range s)) {E W : S}
    (hE : L.LooksLike b ∅ ∅ E) (hEs : Disjoint (L.carrier E) (range s))
    (hH : ∀ k T, L.AddsSphere E s (1 + 2 * k) T → L.cls T ∈ H)
    (hc : IsCompact (b ⁻¹' L.carrier W)) (hoff : L.AgreeOff b W E) : L.cls W ∈ H := by
  have hWs : Disjoint (L.carrier W) (range s) := disjoint_left.2 fun x hx hxs =>
    disjoint_left.1 hEs ((hoff.mem_iff (disjoint_right.1 hbs hxs)).1.1 hx) hxs
  obtain ⟨U, hU⟩ := exists_addsSphere hs hWs 1
  rw [← hU.cls_eq]
  have hbU : b ⁻¹' L.carrier U = b ⁻¹' L.carrier W := by
    rw [hU.carrier_eq, preimage_union,
      preimage_eq_empty (hbs.symm.mono_left (image_subset_range s _)), union_empty]
  obtain ⟨g, A, η, δ, E', 𝒞, hg, hgs, htame, hsep, hδ, hδη, h𝒞⟩ :=
    exists_position (L.isHypersurface_preimage hb U) (hbU ▸ hc)
      ((L.finite_dots U).preimage hb.injective.injOn)
  have hbg : IsWindow Ω (b ∘ g) := hb.precomp hg
  have hr : range (b ∘ g) = range b := hgs.range_comp b
  refine cls_mem_of_isTame H hbg A hsep.le_sub U (fun X hUX hX hXA => ?_) htame
    (fun a ha => (h𝒞 a ha).1) (fun a ha => (h𝒞 a ha).2.1) (fun a ha => (h𝒞 a ha).2.2.1) hδ hδη
    fun a ha => (h𝒞 a ha).2.2.2
  -- the sphere beside the window is still there
  obtain ⟨P, hP, hn, hU1, hU2⟩ := hU.looksLike
  obtain ⟨_, -, -, hUd⟩ := hU.exists_dots
  have hsX : ∀ q, (s q ∈ L.carrier U ↔ s q ∈ L.carrier X) ∧ (s q ∈ L.dots U ↔ s q ∈ L.dots X) :=
    fun q => hUX.mem_iff (hr ▸ disjoint_right.1 hbs (mem_range_self q))
  have hX1 : s ⁻¹' L.carrier X = sphere := (Set.ext fun q => (hsX q).1.symm).trans hU1
  have hX2 : s ⁻¹' L.dots X = P := (Set.ext fun q => (hsX q).2.symm).trans hU2
  obtain ⟨W₁, h₁, h₂⟩ := L.exists_implant X hs hX1 isClosed_empty (fun _ h => h.elim)
    isCompact_sphere (fun q hq => iff_of_false (notMem_empty q) hq) finite_empty (empty_subset _)
  obtain ⟨hW₁, hW₁d⟩ := eq_sdiff_of_looksLike_empty h₁ h₂
  have hX₁ : L.AddsSphere W₁ s (1 + 2 * 0) X := by
    refine ⟨hs, preimage_eq_empty_iff.1 h₁.1, ?_, P, hP, hn, ?_⟩
    · rw [hW₁, ← hX1, image_preimage_eq_inter_range, sdiff_union_inter]
    · rw [hW₁d, ← hX2, image_preimage_eq_inter_range, sdiff_union_inter]
  have hbs' : (b ∘ g) ⁻¹' range s = ∅ := preimage_eq_empty (by rw [hr]; exact hbs.symm)
  have hbW₁ : (b ∘ g) ⁻¹' L.carrier W₁ = (b ∘ g) ⁻¹' L.carrier X := by
    rw [hW₁, preimage_sdiff, hbs', sdiff_empty]
  refine cls_mem_of_spheres hΩ H hbg (hr ▸ hbs) ⟨?_, ?_⟩ hH (hbW₁ ▸ hX.isCompact)
    (fun K hK => hX.isClosedSphere hsep (L.isHypersurface_preimage hbg X) hXA (hbW₁ ▸ hK)) ?_ hX₁
  · rw [preimage_comp, hE.1, preimage_empty]
  · rw [preimage_comp, hE.2, preimage_empty]
  · have key : ∀ {A B C D F : Set (ℂ × ℝ)}, A = B \ range s →
        C \ range (b ∘ g) = B \ range (b ∘ g) → C \ range s = D → D \ range b = F \ range b →
          A \ range (b ∘ g) = F \ range (b ∘ g) := by
      rintro A B C D F rfl h1 rfl h2
      rw [hr] at h1 ⊢
      rw [← h2, Set.sdiff_sdiff_comm, ← h1, Set.sdiff_sdiff_comm]
    refine ⟨key hW₁ hUX.1 ?_ hoff.1, key hW₁d hUX.2 ?_ hoff.2⟩
    · rw [hU.carrier_eq, union_sdiff_distrib, hWs.sdiff_eq_left,
        sdiff_eq_empty.2 (image_subset_range _ _), union_empty]
    · rw [hUd, union_sdiff_distrib, (disjoint_dots hWs).sdiff_eq_left,
        sdiff_eq_empty.2 (image_subset_range _ _), union_empty]

/-- **Closed parts of a surface.**  Let the surface `W` be compact in a window.  Its class lies in
each subgroup that contains the classes of the surfaces which consist of `W` without this part and
of a sphere with an odd number of dots. -/
theorem cls_mem_of_isCompact (hΩ : IsPreconnected Ω) (H : AddSubgroup V) {b : ℂ × ℝ → ℂ × ℝ}
    (hb : IsWindow Ω b) {E W : S} (hE : L.LooksLike b ∅ ∅ E)
    (hH : ∀ k e T, L.AddsSphere E e (1 + 2 * k) T → L.cls T ∈ H)
    (hc : IsCompact (b ⁻¹' L.carrier W)) (hoff : L.AgreeOff b W E) : L.cls W ∈ H := by
  -- a smaller window leaves a place for a sphere
  obtain ⟨R, hR, hRW⟩ := hc.isBounded.subset_closedBall_lt 0 0
  obtain ⟨β, hβ, hβR, -⟩ := exists_squeeze hR (lt_add_one R)
  have hbβ : IsWindow Ω (b ∘ β) := hb.precomp ⟨hβ.contDiff, hβ.injective, hβ.bijective_fderiv,
    subset_univ _⟩
  have hβW : β ⁻¹' (b ⁻¹' L.carrier W) = b ⁻¹' L.carrier W := by
    ext q
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have h1 : β q = q := hβ.injective (hβR _ (hRW hq))
      rwa [mem_preimage, h1] at hq
    · rwa [mem_preimage, hβR q (hRW hq)]
  obtain ⟨s, hs, -⟩ := exists_smallWindow (U := b '' (closedBall 0 (R + 1))ᶜ) (p := b (0, R + 2))
    (hb.isOpenEmbedding.isOpenMap _ isClosed_closedBall.isOpen_compl) (mem_image_of_mem b (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, Prod.norm_def, Real.norm_eq_abs]
      exact lt_max_of_lt_right (lt_of_lt_of_le (by linarith) (le_abs_self _))))
  have hsb : range s ⊆ range b := hs.range_subset.trans (image_subset_range b _)
  -- outside the smaller window there is nothing of the part
  have hout : ∀ q, b q ∉ range (b ∘ β) → b q ∉ L.carrier W := fun q hq hqW =>
    hq ⟨q, congrArg b (hβR q (hRW hqW))⟩
  have hEb : ∀ q, b q ∉ L.carrier E := fun q hq => notMem_empty q (hE.1.subset hq)
  refine cls_mem_of_beside hΩ H hbβ ⟨hs.contDiff, hs.injective, hs.bijective_fderiv,
    hsb.trans hb.range_subset⟩ (disjoint_left.2 ?_) ⟨?_, ?_⟩ (disjoint_right.2 fun x hx => ?_)
    (fun k T => hH k s T) (by rwa [preimage_comp, hβW]) ⟨?_, ?_⟩
  · rintro _ ⟨q, rfl⟩ hq
    obtain ⟨p, hp, hpq⟩ := hs.range_subset hq
    rw [hb.injective hpq] at hp
    exact hp (ball_subset_closedBall (hβ.range_subset (mem_range_self q)))
  · rw [preimage_comp, hE.1, preimage_empty]
  · rw [preimage_comp, hE.2, preimage_empty]
  · obtain ⟨q, rfl⟩ := hsb hx
    exact hEb q
  · ext x
    refine and_congr_left fun hx => ?_
    by_cases hxb : x ∈ range b
    · obtain ⟨q, rfl⟩ := hxb
      exact iff_of_false (hout q hx) (hEb q)
    · exact (hoff.mem_iff hxb).1
  · ext x
    refine and_congr_left fun hx => ?_
    by_cases hxb : x ∈ range b
    · obtain ⟨q, rfl⟩ := hxb
      exact iff_of_false (fun h => hout q hx (L.dots_subset W h).1)
        fun h => hEb q (L.dots_subset E h).1
    · exact (hoff.mem_iff hxb).2

end ComparisonTheorems.WehrliEmbedded.LocalTheory
