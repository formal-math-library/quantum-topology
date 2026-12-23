import Canon.Lemmas.FiniteTypeFoundations.Regluing.CollarShift
import Canon.Lemmas.FiniteTypeFoundations.Regluing.CutPaste
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Spanned

/-!
# The homology of the complement of a pushed piece

The complement of a piece `B` of the splitting surface, pushed to level `-1/2`, is covered by a
part below that level, which retracts into the first piece, and a part above it, which retracts
onto the second, meeting in the collar over the complement of `B`.  So a pair of
abelian transports on the pieces with the same loops on that complement gives one there.

## Main definitions

* `levelMap`: the surface at a level other than `-1/2`, in the complement.

## Main results

* `exists_transport_compl_cutSet`: transports of the pieces give one of the complement.
-/

open Set Topology Function unitInterval

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M}
  {c : ↥(H₁ ∩ H₂) × ℝ → M} {B : Set ↥(H₁ ∩ H₂)} {G : Type} [CommGroup G]

/-- The surface at a level other than `-1/2`, in the complement of the pushed piece. -/
def levelMap (hc : IsBicollar H₁ H₂ c) (B : Set ↥(H₁ ∩ H₂)) (s : ℝ) (hs : s ≠ -1 / 2) :
    C(↥(H₁ ∩ H₂), ↥(cutSet c B)ᶜ) :=
  ⟨fun z => ⟨c (z, s), notMem_cutSet hc (Or.inl hs)⟩,
    (hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- The part of the complement below the pushed piece. -/
def lowPart (c : ↥(H₁ ∩ H₂) × ℝ → M) (B : Set ↥(H₁ ∩ H₂)) : Set M :=
  (H₂ ∪ c '' (closure B ×ˢ Icc (-1 / 2 : ℝ) 0) ∪ c '' (univ ×ˢ Icc (-1 / 4 : ℝ) 0))ᶜ

/-- The part of the complement above the pushed piece. -/
def highPart (c : ↥(H₁ ∩ H₂) × ℝ → M) (B : Set ↥(H₁ ∩ H₂)) : Set M :=
  (H₁ \ c '' (univ ×ˢ Ioi (-3 / 4 : ℝ)) ∪ c '' (closure B ×ˢ Icc (-1 : ℝ) (-1 / 2)))ᶜ

omit [T2Space M] in
/-- The levels of the lower part. -/
theorem mem_lowPart_iff (hc : IsBicollar H₁ H₂ c) (z : ↥(H₁ ∩ H₂)) (t : ℝ) :
    c (z, t) ∈ lowPart c B ↔ t < -1 / 2 ∨ t < -1 / 4 ∧ z ∉ closure B := by
  simp only [lowPart, mem_compl_iff, mem_union, hc.isOpenEmbedding.injective.mem_set_image,
    hc.mem_snd_iff, mem_prod, mem_Icc, mem_univ, true_and]
  by_cases hz : z ∈ closure B <;> simp only [hz, true_and, false_and, or_false, not_true_eq_false,
    not_false_eq_true, and_true, and_false]
  · constructor
    · intro h
      by_contra h'
      push Not at h h'
      linarith [h.1.1, h.1.2 (by linarith)]
    · intro h h'
      rcases h' with (h' | h') | h' <;> linarith
  · constructor
    · intro h
      push Not at h
      exact Or.inr (by
        by_contra h'
        linarith [h.1, h.2 (not_lt.1 h')])
    · intro h h'
      rcases h with h | h <;> rcases h' with h' | h' <;> linarith

omit [T2Space M] in
/-- The levels of the upper part. -/
theorem mem_highPart_iff (hc : IsBicollar H₁ H₂ c) (z : ↥(H₁ ∩ H₂)) (t : ℝ) :
    c (z, t) ∈ highPart c B ↔ -1 / 2 < t ∨ -3 / 4 < t ∧ z ∉ closure B := by
  simp only [highPart, mem_compl_iff, mem_union, mem_sdiff,
    hc.isOpenEmbedding.injective.mem_set_image, hc.mem_fst_iff, mem_prod, mem_Icc, mem_Ioi,
    mem_univ, true_and]
  by_cases hz : z ∈ closure B <;> simp only [hz, true_and, false_and, or_false, not_true_eq_false,
    not_false_eq_true, and_true, and_false]
  · constructor
    · intro h
      push Not at h
      by_contra h'
      push Not at h'
      have := h.1 (by linarith)
      linarith [h.2 (by linarith)]
    · intro h h'
      rcases h' with h' | h' <;> linarith [h'.1, h'.2]
  · constructor
    · intro h
      push Not at h
      by_contra h'
      push Not at h'
      linarith [h (by linarith [h'.2]), h'.2]
    · intro h h'
      rcases h with h | h <;> linarith [h'.1, h'.2]

omit [T2Space M] in
/-- The lower part is in the first piece. -/
theorem lowPart_subset_fst (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) : lowPart c B ⊆ H₁ :=
  fun x hx => (hs.2.2.1.symm.subset (mem_univ x)).resolve_right fun h => hx (Or.inl (Or.inl h))

/-- The parts are open. -/
theorem isOpen_parts (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (hc : IsBicollar H₁ H₂ c) :
    IsOpen (lowPart c B) ∧ IsOpen (highPart c B) := by
  have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hs.2.2.2.1
  have hbox : ∀ (A : Set ↥(H₁ ∩ H₂)) (a b : ℝ), IsClosed A → IsClosed (c '' (A ×ˢ Icc a b)) :=
    fun A a b hA => ((hA.isCompact.prod isCompact_Icc).image hc.isOpenEmbedding.continuous).isClosed
  exact ⟨((hs.2.1.union (hbox _ _ _ isClosed_closure)).union
      (hbox _ _ _ isClosed_univ)).isOpen_compl,
    ((hs.1.sdiff (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))).union
      (hbox _ _ _ isClosed_closure)).isOpen_compl⟩

omit [T2Space M] in
/-- The parts meet in the middle collar over the complement of the piece. -/
theorem lowPart_inter_highPart (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) :
    lowPart c B ∩ highPart c B = c '' ((closure B)ᶜ ×ˢ Ioo (-3 / 4 : ℝ) (-1 / 4)) := by
  ext x
  constructor
  · rintro ⟨hl, hh⟩
    by_cases hxc : x ∈ c '' (univ ×ˢ Ioi (-3 / 4 : ℝ))
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hxc
      rw [mem_lowPart_iff hc] at hl
      rw [mem_highPart_iff hc] at hh
      have hz : z ∉ closure B := fun hz => by
        rcases hl with hl | hl
        · rcases hh with hh | hh
          · linarith
          · exact hh.2 hz
        · exact hl.2 hz
      refine ⟨(z, t), ⟨hz, ht, ?_⟩, rfl⟩
      show t < -1 / 4
      rcases hl with hl | hl <;> [linarith; exact hl.1]
    · exact absurd (Or.inl ⟨lowPart_subset_fst hs hl, hxc⟩) hh
  · rintro ⟨⟨z, t⟩, ⟨hz, ht1, ht2⟩, rfl⟩
    exact ⟨(mem_lowPart_iff hc z t).2 (Or.inr ⟨ht2, hz⟩),
      (mem_highPart_iff hc z t).2 (Or.inr ⟨ht1, hz⟩)⟩

omit [T2Space M] in
/-- The parts cover the complement. -/
theorem compl_cutSet_subset (hc : IsBicollar H₁ H₂ c) :
    (cutSet c B)ᶜ ⊆ lowPart c B ∪ highPart c B := by
  intro x hx
  by_cases hxc : x ∈ range c
  · obtain ⟨⟨z, t⟩, rfl⟩ := hxc
    rw [mem_union, mem_lowPart_iff hc, mem_highPart_iff hc]
    rcases lt_trichotomy t (-1 / 2) with h | h | h
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ⟨by rw [h]; norm_num, fun hz => hx ⟨(z, t), ⟨hz, h⟩, rfl⟩⟩)
    · exact Or.inr (Or.inl h)
  · have hout : ∀ A, x ∉ c '' A := fun A ⟨p, _, hp⟩ => hxc ⟨p, hp⟩
    by_cases hx2 : x ∈ H₂
    · right
      rintro (⟨hx1, -⟩ | h)
      · exact hxc ⟨(⟨x, hx1, hx2⟩, 0), hc.apply_zero _⟩
      · exact hout _ h
    · exact Or.inl fun h => h.elim (fun h => h.elim hx2 (hout _)) (hout _)

/-- The push of the levels above `-3/4` to the surface. -/
theorem highPush : let φ : ℝ → ℝ := fun t => max t (min 0 (4 * t + 3))
    Continuous φ ∧ (∀ t ∉ Ioo (-1 : ℝ) 0, φ t = t) ∧ (∀ t, t ≤ φ t) ∧
      (∀ t, -3 / 4 < t → t ≤ 0 → φ t = 0) := by
  intro φ
  refine ⟨by fun_prop, fun t ht => ?_, fun t => le_max_left _ _, fun t ht ht' => ?_⟩
  · simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · exact max_eq_left ((min_le_left _ _).trans ht)
  · simp only [φ]
    rw [min_eq_left (by linarith), max_eq_right ht']

/-- The inclusion of the surface in the first piece. -/
abbrev inclFst (H₁ H₂ : Set M) : C(↥(H₁ ∩ H₂), ↥H₁) :=
  ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩

/-- The inclusion of the surface in the second piece. -/
abbrev inclSnd (H₁ H₂ : Set M) : C(↥(H₁ ∩ H₂), ↥H₂) :=
  ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩

/-- The inclusion of the complement of the piece in the surface. -/
abbrev inclCompl (B : Set ↥(H₁ ∩ H₂)) : C(↥(closure B)ᶜ, ↥(H₁ ∩ H₂)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

omit [T2Space M] in
/-- The upper push carries the upper part into the second piece. -/
theorem highPush_mem (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (hc : IsBicollar H₁ H₂ c)
    {ψ : ℝ → ℝ} (hψval : ∀ t, -3 / 4 < t → t ≤ 0 → ψ t = 0) {F : C(I × M, M)}
    (hFc : ∀ s z t, F (s, c (z, t)) = c (z, (1 - (s : ℝ)) * t + s * ψ t))
    (hFo : ∀ s x, x ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 0) → F (s, x) = x) :
    ∀ x ∈ highPart c B, F (1, x) ∈ H₂ := fun x hx => by
  by_cases hx2 : x ∈ H₂
  · rw [hFo]
    · exact hx2
    · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      linarith [(hc.mem_snd_iff z t).1 hx2, ht.2]
  · have hx1 := (hs.2.2.1.symm.subset (mem_univ x)).resolve_right hx2
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ : x ∈ c '' (univ ×ˢ Ioi (-3 / 4 : ℝ)) := by
      by_contra h
      exact hx (Or.inl ⟨hx1, h⟩)
    rw [hFc, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul,
      hψval t ht ((hc.mem_fst_iff z t).1 hx1)]
    exact (hc.mem_snd_iff z 0).2 le_rfl

/-- **Transports of the pieces with the same loops off `B` give one of the complement.** -/
theorem exists_transport_compl_cutSet (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) (σ₁ : PathTransport ↥H₁ G) (σ₂ : PathTransport ↥H₂ G)
    (hσ : SameLoops ((σ₁.comap (inclFst H₁ H₂)).comap (inclCompl B))
      ((σ₂.comap (inclSnd H₁ H₂)).comap (inclCompl B))) :
    ∃ τ : PathTransport ↥(cutSet c B)ᶜ G, ∀ s (hs : s ≠ -1 / 2),
      (s < -1 / 2 → SameLoops (τ.comap (levelMap hc B s hs)) (σ₁.comap (inclFst H₁ H₂))) ∧
      (-1 / 2 < s → s ≤ 0 →
        SameLoops (τ.comap (levelMap hc B s hs)) (σ₂.comap (inclSnd H₁ H₂))) := by
  have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hs.2.2.2.1
  obtain ⟨hψ, hψout, hψle, hψval⟩ := highPush
  simp only at hψval
  obtain ⟨F, hF0, hFc, hFo⟩ := hc.exists_homotopy_level hψ hψout
  obtain ⟨hlo, hho⟩ := isOpen_parts (B := B) hs hc
  let U : Set ↥(cutSet c B)ᶜ := Subtype.val ⁻¹' lowPart c B
  let V : Set ↥(cutSet c B)ᶜ := Subtype.val ⁻¹' highPart c B
  have hV := highPush_mem (B := B) hs hc hψval hFc hFo
  let a : C(U, ↥H₁) := ⟨fun x => ⟨x, lowPart_subset_fst hs x.2⟩, by fun_prop⟩
  let b : C(V, ↥H₂) := ⟨fun x => ⟨F (1, x), hV _ x.2⟩, by fun_prop⟩
  have hcov : U ∪ V = univ :=
    eq_univ_of_forall fun x => compl_cutSet_subset hc x.2
  let uU : C(↥(U ∩ V), U) := ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  let uV : C(↥(U ∩ V), V) := ⟨inclusion inter_subset_right, continuous_inclusion _⟩
  -- the overlap lies over the complement of the piece
  have hpar : ∀ x : ↥(U ∩ V), ∃ p ∈ (closure B)ᶜ ×ˢ Ioo (-3 / 4 : ℝ) (-1 / 4),
      c p = ((x : ↥(cutSet c B)ᶜ) : M) := fun x =>
    (lowPart_inter_highPart hs hc).subset ⟨x.2.1, x.2.2⟩
  choose p hp hpx using hpar
  have hpc : Continuous p := by
    rw [hc.isOpenEmbedding.isInducing.continuous_iff, show c ∘ p =
      fun x : ↥(U ∩ V) => ((x : ↥(cutSet c B)ᶜ) : M) from funext hpx]
    fun_prop
  let π : C(↥(U ∩ V), ↥(closure B)ᶜ) := ⟨fun x => ⟨(p x).1, (hp x).1⟩, hpc.fst.subtype_mk _⟩
  have h1 : ((inclFst H₁ H₂).comp ((inclCompl B).comp π)).Homotopic (a.comp uU) := by
    refine ⟨⟨⟨fun q => ⟨c ((p q.2).1, (q.1 : ℝ) * (p q.2).2), (hc.mem_fst_iff _ _).2 ?_⟩,
      (hc.isOpenEmbedding.continuous.comp (((hpc.comp continuous_snd).fst).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul (hpc.comp continuous_snd).snd))
        ).subtype_mk _⟩, fun x => ?_, fun x => ?_⟩⟩
    · exact mul_nonpos_of_nonneg_of_nonpos q.1.2.1 (by linarith [(hp q.2).2.2])
    · refine Subtype.ext ?_
      show c ((p x).1, ((0 : I) : ℝ) * (p x).2) = _
      rw [Icc.coe_zero, zero_mul, hc.apply_zero]
      rfl
    · refine Subtype.ext ?_
      show c ((p x).1, ((1 : I) : ℝ) * (p x).2) = _
      rw [Icc.coe_one, one_mul]
      exact hpx x
  have h2 : (inclSnd H₁ H₂).comp ((inclCompl B).comp π) = b.comp uV := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    show ((p x).1 : M) = F (1, ((x : ↥(cutSet c B)ᶜ) : M))
    rw [← hpx x, hFc, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul,
      hψval _ (hp x).2.1 (by linarith [(hp x).2.2]), hc.apply_zero]
  have hglue : SameLoops ((σ₁.comap a).comap uU) ((σ₂.comap b).comap uV) := fun y q => by
    have e1 := sameLoops_comap_of_homotopic σ₁ h1 y q
    have e2 := hσ _ (q.map π.continuous)
    have e3 : (σ₂.comap ((inclSnd H₁ H₂).comp ((inclCompl B).comp π))).toFun q =
        (σ₂.comap (b.comp uV)).toFun q := σ₂.toFun_congr _ _ fun t => DFunLike.congr_fun h2 (q t)
    exact e1.symm.trans (e2.trans e3)
  obtain ⟨τ, hτU, hτV⟩ := exists_glue (hlo.preimage continuous_subtype_val)
    (hho.preimage continuous_subtype_val) hcov (σ₁.comap a) (σ₂.comap b) hglue
  refine ⟨τ, fun s hs' => ⟨fun h => ?_, fun h h0 => ?_⟩⟩
  · let l : C(↥(H₁ ∩ H₂), U) := ⟨fun z => ⟨levelMap hc B s hs' z,
      (mem_lowPart_iff hc z s).2 (Or.inl h)⟩, by fun_prop⟩
    have hl : (inclFst H₁ H₂).Homotopic (a.comp l) := by
      refine ⟨⟨⟨fun q => ⟨c (q.2, (q.1 : ℝ) * s), (hc.mem_fst_iff _ _).2 ?_⟩,
        (hc.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
      · exact mul_nonpos_of_nonneg_of_nonpos q.1.2.1 (by linarith)
      · refine Subtype.ext ?_
        show c (z, ((0 : I) : ℝ) * s) = _
        rw [Icc.coe_zero, zero_mul, hc.apply_zero]
        rfl
      · refine Subtype.ext ?_
        show c (z, ((1 : I) : ℝ) * s) = _
        rw [Icc.coe_one, one_mul]
        rfl
    intro y q
    exact ((τ.toFun_congr _ _ fun _ => rfl).trans (hτU _ (q.map l.continuous))).trans
      (sameLoops_comap_of_homotopic σ₁ hl y q).symm
  · let l : C(↥(H₁ ∩ H₂), V) := ⟨fun z => ⟨levelMap hc B s hs' z,
      (mem_highPart_iff hc z s).2 (Or.inl h)⟩, by fun_prop⟩
    intro y q
    refine ((τ.toFun_congr _ _ fun _ => rfl).trans (hτV _ (q.map l.continuous))).trans ?_
    refine σ₂.toFun_congr _ _ fun t => Subtype.ext ?_
    show F (1, c (q t, s)) = (q t : M)
    rw [hFc, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, hψval s (by linarith) h0,
      hc.apply_zero]

end FiniteTypeFoundations.Regluing
