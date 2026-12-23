/-
The records of embedded surfaces respect the local relations.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.NeckPieces
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfacePieces
import Canon.Lemmas.Surface.TypeEuler

/-!
# The records of embedded surfaces respect the local relations

In a ball inside the cylinder an embedded surface with dots is changed: a sphere with one dot is
removed, or a neck is replaced by two discs.  The abstract surfaces made of the components satisfy
the corresponding relation of Wehrli's category of abstract dotted cobordisms.

## Main results

* `ComparisonTheorems.WehrliEmbedded.Pieces.AreComponents.apply_record_eq_zero`: a sphere without dots.
* `ComparisonTheorems.WehrliEmbedded.Pieces.AreComponents.apply_record_eq`: a sphere with one dot.
* `ComparisonTheorems.WehrliEmbedded.Pieces.AreComponents.exists_apply_record_eq_add`: a neck.
-/

open Set Metric Topology AlgebraicTopology BarNatan BarNatan.CylinderCobordism FurtherNotions
  FurtherNotions.AnnularCobordism

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {T T' : Set ℂ} {S S' D : Set (ℂ × ℝ)} {I M : Type*} [AddCommGroup M] {f : DottedCobordism X Y → M}

/-- The boundary circles on two different pieces. -/
theorem Pieces.circleCount_union [Fintype I] (P : Pieces X Y I) {a b : I} (hab : a ≠ b) :
    circleCount X Y (P.ports a ∪ P.ports b) =
      circleCount X Y (P.ports a) + circleCount X Y (P.ports b) := by
  classical
  have hd : ∀ {x}, x ∈ P.ports a → x ∉ P.ports b := fun ha hb =>
    hab ((P.mem_ports.1 ha).symm.trans (P.mem_ports.1 hb))
  unfold circleCount
  simp only [Finset.mem_union, Finset.filter_or]
  rw [Finset.image_union, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · ring
  · exact Finset.disjoint_filter.2 fun l _ h => hd h
  · rw [Finset.disjoint_left]
    rintro _ hi hj
    obtain ⟨i, hia, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨j, hjb, hij⟩ := Finset.mem_image.1 hj
    have h1 : i ∈ Finset.univ.filter (X.SameCircle Y j) := by
      rw [hij]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Smoothing.sameCircle_equivalence X Y).refl i⟩
    have h2 := P.record.toCobordism.rel_of_sameCircle (Finset.mem_filter.1 h1).2
    have h3 : P.piece (Sum.inl j) = P.piece (Sum.inl i) := h2
    exact hd (Finset.mem_filter.1 hia).2 (P.mem_ports.2
      (h3.symm.trans (P.mem_ports.1 (Finset.mem_filter.1 hjb).2)))

/-- The numbers of dots on the pieces of a surface with one more dot. -/
theorem Pieces.dots_addDot (P : Pieces X Y I) (i j : I) [Decidable (j = i)] :
    (P.addDot i).dots j = P.dots j + if j = i then 1 else 0 := by
  classical
  unfold Pieces.addDot
  dsimp only
  rw [Pi.add_apply, Pi.single_apply]
  congr

/-- One more dot on a component. -/
theorem Pieces.AreComponents.addDot {P : Pieces X Y (pieces S)} (h : P.AreComponents p γ γ' D)
    {L : pieces S} {q : ℂ × ℝ} (hq : q ∈ (L : Set (ℂ × ℝ))) (hqD : q ∉ D) :
    (P.addDot L).AreComponents p γ γ' (insert q D) := by
  classical
  refine ⟨h.portSet_subset, fun K => ⟨(h.hasGenusAndDots K).1, ?_⟩⟩
  rw [P.dots_addDot]
  by_cases hK : K = L
  · subst hK
    rw [insert_inter_of_mem hq, encard_insert_of_notMem fun h => hqD h.1, (h.hasGenusAndDots K).2,
      if_pos rfl]
    rfl
  · have hqK : q ∉ (K : Set (ℂ × ℝ)) := fun hqK =>
      (disjoint_of_mem_pieces K.2 L.2 fun h => hK (Subtype.ext h)).le_bot ⟨hqK, hq⟩
    rw [insert_inter_of_notMem hqK, (h.hasGenusAndDots K).2, if_neg hK, add_zero]

/-- **Cutting a neck in a window.** -/
theorem Pieces.AreComponents.exists_apply_record_eq_add [Fintype (pieces S)] [Fintype (pieces S')]
    {P : Pieces X Y (pieces S)} {P' : Pieces X Y (pieces S')} (h : P.AreComponents p γ γ' D)
    (h' : P'.AreComponents p γ γ' D) (hf : IsLocal f) (hp : Function.Injective p)
    (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S)
    (hS' : IsCobordism (range p) T T' S') {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e)
    (hei : range e ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hneck : e ⁻¹' S = neck) (hcaps : e ⁻¹' S' = caps) (hout : S \ range e = S' \ range e)
    (hD : e ⁻¹' D = ∅) : ∃ L₀ L₁ : pieces S', e '' (caps ∩ {q | 0 < q.2}) ⊆ L₀ ∧
      e '' (caps ∩ {q | q.2 < 0}) ⊆ L₁ ∧
        f P.record = f (P'.addDot L₀).record + f (P'.addDot L₁).record := by
  classical
  have := locallyConnectedSpace_of_isNeatSurface hS.2.2.2.2.1 hS.2.2.2.1
  have := locallyConnectedSpace_of_isNeatSurface hS'.2.2.2.2.1 hS'.2.2.2.1
  obtain ⟨K, hK, L₀, hL₀, L₁, hL₁, hnK, hu, hl, hP, hKL, hχ⟩ :=
    exists_pieces_of_neck hS.2.2.1.isClosed hS'.2.2.1.isClosed he hneck hcaps hout
  refine ⟨⟨L₀, hL₀⟩, ⟨L₁, hL₁⟩, hu, hl, ?_⟩
  have hmem : ∀ L : pieces S', ¬ ((L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁) →
      (L : Set (ℂ × ℝ)) ∈ pieces S ∧ (L : Set (ℂ × ℝ)) ≠ K := fun L hL =>
    hP.ge ⟨L.2, hL⟩
  -- the component of the first surface that a component of the second one is or belongs to
  let q : pieces S' → pieces S := fun L =>
    if hL : (L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁ then ⟨K, hK⟩ else ⟨L, (hmem L hL).1⟩
  have hq₁ : ∀ {L : pieces S'}, (L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁ → q L = ⟨K, hK⟩ :=
    fun h => dif_pos h
  have hq₂ : ∀ {L : pieces S'}, ¬ ((L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁) →
      (q L : Set (ℂ × ℝ)) = L := fun h => congrArg Subtype.val (dif_neg h)
  have hD' : ∀ A ⊆ range e, D ∩ A = ∅ := fun A hA => eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨y, rfl⟩ := hA hx.2
    exact hD.le hx.1
  have hDK : D ∩ K = D ∩ (L₀ ∪ L₁) := by
    rw [← sdiff_union_inter K (range e), ← sdiff_union_inter (L₀ ∪ L₁) (range e), hKL,
      inter_union_distrib_left, inter_union_distrib_left, hD' _ inter_subset_right,
      hD' _ inter_subset_right]
  have hpiece : ∀ x, P.piece x = q (P'.piece x) := fun x => by
    rw [h.piece_eq_iff hX hY]
    have h1 := h'.portSet_subset x
    by_cases hL : (P'.piece x : Set (ℂ × ℝ)) = L₀ ∨ (P'.piece x : Set (ℂ × ℝ)) = L₁
    · rw [hq₁ hL]
      intro y hy
      have hye : y ∉ range e := fun h => notMem_of_mem_portSet hS.1 hy (hei h)
      exact (hKL.ge ⟨hL.imp (fun h => h.le (h1 hy)) fun h => h.le (h1 hy), hye⟩).1
    · rw [hq₂ hL]
      exact h1
  have hports : ∀ L : pieces S', ¬ ((L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁) →
      P.genus (q L) = P'.genus L ∧ P.dots (q L) = P'.dots L := fun L hL => by
    have h1 := h.hasGenusAndDots (q L)
    rw [hq₂ hL] at h1
    exact h1.unique (h'.hasGenusAndDots L)
  have hq : Function.Surjective q := fun M => by
    by_cases hM : (M : Set (ℂ × ℝ)) = K
    · exact ⟨⟨L₀, hL₀⟩, (hq₁ (Or.inl rfl)).trans (Subtype.ext hM.symm)⟩
    · obtain ⟨h1, h2⟩ := hP.le ⟨M.2, hM⟩
      exact ⟨⟨M, h1⟩, Subtype.ext (hq₂ h2)⟩
  have hχK := (h.isOfType hp hX hY hS ⟨K, hK⟩).eulerCharacteristic_eq_of_compact
  have hχ₀ := (h'.isOfType hp hX hY hS' ⟨L₀, hL₀⟩).eulerCharacteristic_eq_of_compact
  have hχ₁ := (h'.isOfType hp hX hY hS' ⟨L₁, hL₁⟩).eulerCharacteristic_eq_of_compact
  obtain ⟨N, hN⟩ := hχK.1
  have hχN := (hχ N hN).2
  have hportsK : P.ports ⟨K, hK⟩ = P'.ports ⟨L₀, hL₀⟩ ∪ P'.ports ⟨L₁, hL₁⟩ := by
    ext x
    rw [Finset.mem_union, P.mem_ports, P'.mem_ports, P'.mem_ports, hpiece]
    constructor
    · intro hx
      by_contra hx'
      have hx'' : ¬ ((P'.piece x : Set (ℂ × ℝ)) = L₀ ∨ (P'.piece x : Set (ℂ × ℝ)) = L₁) := fun h =>
        hx' (h.imp (fun h => Subtype.ext h) fun h => Subtype.ext h)
      exact (hmem _ hx'').2 ((hq₂ hx'').symm.trans (congrArg Subtype.val hx))
    · exact fun hx => hq₁ (hx.imp (fun h => congrArg Subtype.val h) fun h => congrArg Subtype.val h)
  refine P'.apply_record_eq_add P hf hq (fun L L' => ?_) hpiece
    (fun L h0 h1 => (hports L fun h => h.elim (fun h => h0 (Subtype.ext h))
      fun h => h1 (Subtype.ext h)).1)
    (fun L h0 h1 => (hports L fun h => h.elim (fun h => h0 (Subtype.ext h))
      fun h => h1 (Subtype.ext h)).2) (fun h01 => ?_) fun h01 => ?_
  · have hiff : ∀ L : pieces S', (L = ⟨L₀, hL₀⟩ ∨ L = ⟨L₁, hL₁⟩) ↔
        ((L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁) := fun L => by
      rw [Subtype.ext_iff, Subtype.ext_iff]
    rw [hiff, hiff]
    by_cases h1 : (L : Set (ℂ × ℝ)) = L₀ ∨ (L : Set (ℂ × ℝ)) = L₁ <;>
      by_cases h2 : (L' : Set (ℂ × ℝ)) = L₀ ∨ (L' : Set (ℂ × ℝ)) = L₁
    · simp [hq₁ h1, hq₁ h2, h1, h2]
    · simp only [h1, h2, and_false, or_false]
      constructor
      · intro h
        exact absurd ((hq₂ h2).symm.trans (congrArg Subtype.val (h.symm.trans (hq₁ h1))))
          (hmem _ h2).2
      · rintro rfl
        exact absurd h1 h2
    · simp only [h1, h2, false_and, or_false]
      constructor
      · intro h
        exact absurd ((hq₂ h1).symm.trans (congrArg Subtype.val (h.trans (hq₁ h2)))) (hmem _ h1).2
      · rintro rfl
        exact absurd h2 h1
    · simp only [h1, h2, false_and, or_false]
      rw [Subtype.ext_iff, hq₂ h1, hq₂ h2, Subtype.ext_iff]
  · obtain rfl : L₀ = L₁ := congrArg Subtype.val h01
    rw [hq₁ (Or.inl rfl)]
    rw [if_pos rfl] at hχN
    rw [Finset.union_idempotent] at hportsK
    rw [union_self] at hDK
    refine ⟨?_, ENat.natCast_inj.1 ?_⟩
    · have h1 := hχK.2
      have h2 := hχ₀.2
      rw [hportsK] at h1
      simp only at h1 h2
      omega
    · rw [← (h.hasGenusAndDots ⟨K, hK⟩).2, ← (h'.hasGenusAndDots ⟨L₀, hL₀⟩).2]
      exact congrArg encard hDK
  · have h01' : L₀ ≠ L₁ := fun h => h01 (Subtype.ext h)
    rw [hq₁ (Or.inl rfl)]
    rw [if_neg h01'] at hχN
    refine ⟨?_, ENat.natCast_inj.1 ?_⟩
    · have h1 := hχK.2
      have h2 := hχ₀.2
      have h3 := hχ₁.2
      rw [hportsK, P'.circleCount_union h01] at h1
      push_cast at h1
      simp only at h1 h2 h3
      omega
    · rw [← (h.hasGenusAndDots ⟨K, hK⟩).2, Nat.cast_add, ← (h'.hasGenusAndDots ⟨L₀, hL₀⟩).2,
        ← (h'.hasGenusAndDots ⟨L₁, hL₁⟩).2]
      rw [hDK, inter_union_distrib_left, encard_union_eq]
      exact (disjoint_of_mem_pieces hL₀ hL₁ h01').mono inter_subset_right inter_subset_right

/-! ### Spheres -/

/-- The genus of a sphere in a window. -/
theorem Pieces.AreComponents.genus_eq_zero_of_sphere {P : Pieces X Y (pieces S)}
    (h : P.AreComponents p γ γ' D) {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e)
    (hK : e '' sphere ∈ pieces S) : P.genus ⟨_, hK⟩ = 0 := by
  obtain ⟨n, hn⟩ := (h.hasGenusAndDots ⟨_, hK⟩).1
  have h1 := hn.eulerCharacteristic_eq_of_compact.2
  rw [← eulerCharacteristic_eq_of_homeomorph (he.isEmbedding.homeomorphImage sphere),
    eulerCharacteristic_sphere] at h1
  omega

/-- **A sphere without dots** in a window. -/
theorem Pieces.AreComponents.apply_record_eq_zero [Fintype (pieces S)] {P : Pieces X Y (pieces S)}
    (h : P.AreComponents p γ γ' D) (hf : IsLocal f) (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsOpenEmbedding e) (hei : range e ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hs : e ⁻¹' S = sphere) (hD : e ⁻¹' D = ∅) : f P.record = 0 := by
  have hK : e '' sphere ∈ pieces S :=
    (pieces_of_sphere hS.2.2.1.isClosed he hs).1.ge (mem_insert _ _)
  have hKi : e '' sphere ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := (image_subset_range e _).trans hei
  refine P.apply_record_eq_zero hf (i := ⟨_, hK⟩) ((h.notMem_range_iff hX hY hS).2 hKi)
    (h.genus_eq_zero_of_sphere he hK) (ENat.natCast_inj.1 ?_)
  rw [← (h.hasGenusAndDots _).2, ← image_preimage_inter, hD, empty_inter, image_empty, encard_empty,
    Nat.cast_zero]

/-- **A sphere with one dot** in a window. -/
theorem Pieces.AreComponents.apply_record_eq [Fintype (pieces S)] [Fintype (pieces S')]
    {P : Pieces X Y (pieces S)} {P' : Pieces X Y (pieces S')} {D' : Set (ℂ × ℝ)}
    (h : P.AreComponents p γ γ' D) (h' : P'.AreComponents p γ γ' D') (hf : IsLocal f)
    (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S)
    {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e) (hs : e ⁻¹' S = sphere) {a : ℂ × ℝ}
    (ha : a ∈ sphere) (hD : e ⁻¹' D = {a}) (hs' : e ⁻¹' S' = ∅) (hout : S \ range e = S' \ range e)
    (hD' : D \ range e = D' \ range e) : f P.record = f P'.record := by
  have hS' : S \ range e = S' := by
    rw [hout]
    refine sdiff_eq_left.2 (disjoint_left.2 ?_)
    rintro _ hx ⟨y, rfl⟩
    exact hs'.le hx
  obtain ⟨h1, h2⟩ := pieces_of_sphere hS.2.2.1.isClosed he hs
  rw [hS'] at h1 h2
  have hK : e '' sphere ∈ pieces S := h1.ge (mem_insert _ _)
  have hmem : ∀ L : pieces S', (L : Set (ℂ × ℝ)) ∈ pieces S := fun L => h1.ge (Or.inr L.2)
  let φ : Option (pieces S') → pieces S := fun o => o.elim ⟨_, hK⟩ fun L => ⟨L, hmem L⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (_ | L) (_ | L') hL
      · rfl
      · have h3 : e '' sphere = L' := congrArg Subtype.val hL
        exact absurd (h3 ▸ L'.2) h2
      · have h3 : (L : Set (ℂ × ℝ)) = e '' sphere := congrArg Subtype.val hL
        exact absurd (h3 ▸ L.2) h2
      · exact congrArg some (Subtype.ext (Subtype.ext_iff.1 hL :))
    · rintro ⟨K, hK'⟩
      rcases h1.le hK' with rfl | hK''
      exacts [⟨none, rfl⟩, ⟨some ⟨K, hK''⟩, rfl⟩]
  have hgd : ∀ L : pieces S', P.genus (φ (some L)) = P'.genus L ∧ P.dots (φ (some L)) = P'.dots L :=
    fun L => by
      have h3 : D ∩ L = D' ∩ L := by
        have hLe : ∀ x ∈ (L : Set (ℂ × ℝ)), x ∉ range e := fun x hx =>
          (hS'.ge (subset_of_mem_pieces L.2 hx)).2
        ext x
        refine and_congr_left fun hx => ?_
        have h4 := Set.ext_iff.1 hD' x
        simpa only [mem_sdiff, hLe x hx, not_false_eq_true, and_true] using h4
      have h4 := h.hasGenusAndDots (φ (some L))
      rw [HasGenusAndDots, show ((φ (some L) : pieces S) : Set (ℂ × ℝ)) = L from rfl, h3] at h4
      exact HasGenusAndDots.unique h4 (h'.hasGenusAndDots L)
  refine P.apply_record_eq P' hf (Equiv.ofBijective φ hφ)
    (fun x => (h.piece_eq_iff hX hY).2 (h'.portSet_subset x)) (fun L => (hgd L).1)
    (fun L => (hgd L).2) (h.genus_eq_zero_of_sphere he hK) (ENat.natCast_inj.1 ?_)
  refine (h.hasGenusAndDots ⟨_, hK⟩).2.symm.trans ?_
  rw [← image_preimage_inter, hD, singleton_inter_of_mem ha, image_singleton, encard_singleton,
    Nat.cast_one]

end ComparisonTheorems.WehrliEmbedded
