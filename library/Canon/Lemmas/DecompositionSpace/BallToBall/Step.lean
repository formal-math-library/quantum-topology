import Canon.Lemmas.DecompositionSpace.BallToBall.Block

/-!
# Improving an admissible relation at one singular point

At a singular point of an admissible relation a block is put in through a model. The relation so
obtained is again admissible, lies in a given neighbourhood of the old one, has lost the large
fibre at that point and has gained only small fibres.
-/

open Set Metric Topology

namespace DecompositionSpace.BallToBall

variable {X : Type*} [MetricSpace X] {f : X → X} {rim C₁ C₂ : Set X}

/-- Every singular value has insertions inside each of its neighbourhoods. -/
def HasInsertions (f : X → X) (rim : Set X) : Prop :=
  ∀ s ∈ singularValues f, ∀ U ∈ 𝓝 s, Nonempty (Insertion f rim s U)

/-- The relation `A` with the piece of the insertion `I` put in through the partial
homeomorphisms `η` and `e`. -/
def replace {s : X} {U : Set X} (A : Set (X × X)) (I : Insertion f rim s U)
    (η e : OpenPartialHomeomorph X X) : Set (X × X) :=
  {p | p ∈ A ∧ p.2 ∉ e '' (I.toFun '' rimᶜ)} ∪ (fun q => (η q.1, e q.2)) '' I.piece

section Replace

variable {s : X} {U : Set X} {A : Set (X × X)} {η e : OpenPartialHomeomorph X X}
  {I : Insertion f rim s U}

variable (hS : Setting f rim) (hA : Admissible f C₁ C₂ A) (hM : IsModel f A η e)
  (hUe : range I.toFun ⊆ e.source)

include hM hUe

/-- Points over the range of the insertion are in the source of the model. -/
theorem preimage_range_subset : f ⁻¹' range I.toFun ⊆ η.source := fun _ ha =>
  hM.source_eq.symm.subset (hUe ha)

/-- The relation matches the two changed regions. -/
theorem mem_region_iff {p : X × X} (hp : p ∈ A) :
    p.1 ∈ η '' (f ⁻¹' range I.toFun) ↔ p.2 ∈ e '' range I.toFun := by
  constructor
  · rintro ⟨a, ha, hap⟩
    obtain ⟨u, hu, hpu⟩ := hM.exists_eq p hp
      (Or.inl (hap ▸ η.map_source (preimage_range_subset hM hUe ha)))
    have : a = u := η.injOn (preimage_range_subset hM hUe ha) hu (by rw [hap, hpu])
    exact ⟨f a, ha, by rw [hpu, this]⟩
  · rintro ⟨b, hb, hbp⟩
    obtain ⟨u, hu, hpu⟩ := hM.exists_eq p hp (Or.inr (hbp ▸ e.map_source (hUe hb)))
    have : b = f u := e.injOn (hUe hb) (hM.source_eq.subset hu) (by rw [hbp, hpu])
    refine ⟨u, ?_, by rw [hpu]⟩
    rw [mem_preimage, ← this]
    exact hb

include hS

/-- The changed relation is the old one off the changed regions and the piece on them. -/
theorem mem_replace_iff {p : X × X} :
    p ∈ replace A I η e ↔ (p ∈ A ∧ p.2 ∉ e '' range I.toFun) ∨
      ∃ q ∈ I.piece, p = (η q.1, e q.2) := by
  constructor
  · rintro (⟨hp, hn⟩ | ⟨q, hq, rfl⟩)
    · by_cases hQ : p.2 ∈ e '' range I.toFun
      · obtain ⟨b, ⟨w, rfl⟩, hbp⟩ := hQ
        obtain ⟨u, hu, hpu⟩ := hM.exists_eq p hp
          (Or.inr (hbp ▸ e.map_source (hUe (mem_range_self w))))
        have hfu : f u = I.toFun w :=
          e.injOn (hM.source_eq.subset hu) (hUe (mem_range_self w)) (by rw [hbp, hpu])
        have hw : w ∈ rim := by_contra fun h => hn ⟨I.toFun w, ⟨w, h, rfl⟩, hbp⟩
        obtain ⟨b, hb⟩ := I.exists_piece_right hS (a := u) ⟨w, hfu.symm⟩
        refine Or.inr ⟨(u, b), hb, ?_⟩
        rw [hpu, I.map_eq_of_rim hS hb ⟨w, hw, hfu.symm⟩]
      · exact Or.inl ⟨hp, hQ⟩
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (⟨hp, hQ⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨hp, fun h => hQ (image_mono (image_subset_range _ _) h)⟩
    · exact Or.inr ⟨q, hq, rfl⟩

/-- Over the changed regions the changed relation is the image of the piece. -/
theorem exists_piece_of_mem {p : X × X} (hp : p ∈ replace A I η e)
    (h : p.1 ∈ η '' (f ⁻¹' range I.toFun) ∨ p.2 ∈ e '' range I.toFun) :
    ∃ q ∈ I.piece, p = (η q.1, e q.2) := by
  rcases (mem_replace_iff hS hM hUe).1 hp with ⟨hpA, hQ⟩ | h'
  · rcases h with h | h
    · exact absurd ((mem_region_iff hM hUe hpA).1 h) hQ
    · exact absurd h hQ
  · exact h'

/-- Off the changed regions the changed relation is the old one. -/
theorem mem_of_not_mem_region {p : X × X} (hp : p ∈ replace A I η e)
    (h : p.1 ∉ η '' (f ⁻¹' range I.toFun) ∨ p.2 ∉ e '' range I.toFun) :
    p ∈ A ∧ p.1 ∉ η '' (f ⁻¹' range I.toFun) ∧ p.2 ∉ e '' range I.toFun := by
  rcases (mem_replace_iff hS hM hUe).1 hp with ⟨hpA, hQ⟩ | ⟨q, hq, rfl⟩
  · exact ⟨hpA, fun h' => hQ ((mem_region_iff hM hUe hpA).1 h'), hQ⟩
  · rcases h with h | h
    · exact absurd ⟨q.1, (I.piece_subset hq).1, rfl⟩ h
    · exact absurd ⟨q.2, (I.piece_subset hq).2, rfl⟩ h

/-- A singular point of the changed relation is an old one off the changed region or comes from
a singular point of the piece, and the fibres agree accordingly. -/
theorem singular_replace {y : X} (hy : y ∈ singular (replace A I η e)) :
    (y ∉ e '' range I.toFun ∧ y ∈ singular A ∧ fibre (replace A I η e) y ⊆ fibre A y) ∨
      ∃ b ∈ singular I.piece, y = e b ∧
        fibre (replace A I η e) y ⊆ η '' fibre I.piece b := by
  by_cases hQ : y ∈ e '' range I.toFun
  · obtain ⟨b, hb, rfl⟩ := hQ
    have key : ∀ x, (x, e b) ∈ replace A I η e → ∃ a, (a, b) ∈ I.piece ∧ η a = x := by
      intro x hx
      obtain ⟨q, hq, he⟩ := exists_piece_of_mem hS hM hUe hx (Or.inr ⟨b, hb, rfl⟩)
      have : b = q.2 := e.injOn (hUe hb) (hUe (I.piece_subset hq).2) (congrArg Prod.snd he)
      exact ⟨q.1, by rw [this]; exact hq, (congrArg Prod.fst he).symm⟩
    obtain ⟨x, x', hx, hx', hne⟩ := hy
    obtain ⟨a, ha, rfl⟩ := key x hx
    obtain ⟨a', ha', rfl⟩ := key x' hx'
    exact Or.inr ⟨b, ⟨a, a', ha, ha', fun h => hne (h ▸ rfl)⟩, rfl, key⟩
  · have key : ∀ x, (x, y) ∈ replace A I η e → (x, y) ∈ A := fun x hx =>
      (mem_of_not_mem_region hS hM hUe hx (Or.inr hQ)).1
    obtain ⟨x, x', hx, hx', hne⟩ := hy
    exact Or.inl ⟨hQ, ⟨x, x', key x hx, key x' hx', hne⟩, key⟩

/-- The same for the first factor. -/
theorem singular_transpose_replace {x : X} (hx : x ∈ singular (transpose (replace A I η e))) :
    (x ∉ η '' (f ⁻¹' range I.toFun) ∧ x ∈ singular (transpose A) ∧
        fibre (transpose (replace A I η e)) x ⊆ fibre (transpose A) x) ∨
      ∃ a ∈ singular (transpose I.piece), x = η a ∧
        fibre (transpose (replace A I η e)) x ⊆ e '' fibre (transpose I.piece) a := by
  by_cases hP : x ∈ η '' (f ⁻¹' range I.toFun)
  · obtain ⟨a, ha, rfl⟩ := hP
    have key : ∀ y, (η a, y) ∈ replace A I η e → ∃ b, (a, b) ∈ I.piece ∧ e b = y := by
      intro y hy
      obtain ⟨q, hq, he⟩ := exists_piece_of_mem hS hM hUe hy (Or.inl ⟨a, ha, rfl⟩)
      have : a = q.1 := η.injOn (preimage_range_subset hM hUe ha)
        (preimage_range_subset hM hUe (I.piece_subset hq).1) (congrArg Prod.fst he)
      exact ⟨q.2, by rw [this]; exact hq, (congrArg Prod.snd he).symm⟩
    obtain ⟨y, y', hy, hy', hne⟩ := hx
    obtain ⟨b, hb, rfl⟩ := key y hy
    obtain ⟨b', hb', rfl⟩ := key y' hy'
    exact Or.inr ⟨a, ⟨b, b', hb, hb', fun h => hne (h ▸ rfl)⟩, rfl, key⟩
  · have key : ∀ y, (x, y) ∈ replace A I η e → (x, y) ∈ A := fun y hy =>
      (mem_of_not_mem_region hS hM hUe hy (Or.inl hP)).1
    obtain ⟨y, y', hy, hy', hne⟩ := hx
    exact Or.inl ⟨hP, ⟨y, y', key y hy, key y' hy', hne⟩, key⟩

variable [CompactSpace X]

include hA

/-- The changed relation is admissible, provided the changed region misses `C₂`. -/
theorem admissible_replace [Nonempty X]
    (hnull : ∀ ε > (0 : ℝ), (bigValues {p : X × X | f p.1 = p.2} ε).Finite)
    (hC : ∀ y ∈ C₂, y ∉ e '' range I.toFun) :
    Admissible f C₁ C₂ (replace A I η e) := by
  set P := η '' (f ⁻¹' range I.toFun) with hPdef
  set Q := e '' range I.toFun with hQdef
  have hRc : IsCompact (range I.toFun) := isCompact_range I.continuous_toFun
  have hRc' : IsCompact (f ⁻¹' range I.toFun) :=
    (hRc.isClosed.preimage hS.continuous).isCompact
  have hηR : ContinuousOn η (f ⁻¹' range I.toFun) :=
    η.continuousOn.mono (preimage_range_subset hM hUe)
  have heR : ContinuousOn e (range I.toFun) := e.continuousOn.mono hUe
  have hPc : IsClosed P := (hRc'.image_of_continuousOn hηR).isClosed
  have hQc : IsClosed Q := (hRc.image_of_continuousOn heR).isClosed
  have hiff : ∀ p ∈ A, p.1 ∈ P ↔ p.2 ∈ Q := fun p hp => mem_region_iff hM hUe hp
  have hC' : ∀ x ∈ C₁, x ∉ P := by
    intro x hx hP
    obtain ⟨y, hy⟩ := hA.exists_right x
    exact hC y ((hA.mem_iff (x, y) hy).1 hx) ((hiff (x, y) hy).1 hP)
  have hpiece : ∀ q ∈ I.piece, q.1 ∈ f ⁻¹' range I.toFun ∧ q.2 ∈ range I.toFun :=
    fun q hq => I.piece_subset hq
  have hmem : ∀ q ∈ I.piece, (η q.1, e q.2) ∈ replace A I η e :=
    fun q hq => Or.inr ⟨q, hq, rfl⟩
  refine ⟨?_, fun x => ?_, fun y => ?_, fun y hy => ?_, fun x hx => ?_, fun ε hε => ?_,
    fun ε hε => ?_, fun p hp => ?_, fun y hy hys => ?_, fun x hx hxs => ?_⟩
  · refine IsClosed.union (hA.isClosed.inter ?_) ?_
    · exact ((e.isOpen_image_of_subset_source I.isOpen_image
        ((image_subset_range _ _).trans hUe)).isClosed_compl).preimage continuous_snd
    · refine ((I.isCompact_piece hS).image_of_continuousOn ?_).isClosed
      exact ((η.continuousOn.comp continuousOn_fst
        fun q hq => preimage_range_subset hM hUe (hpiece q hq).1).prodMk
          (e.continuousOn.comp continuousOn_snd fun q hq => hUe (hpiece q hq).2))
  · by_cases hP : x ∈ P
    · obtain ⟨a, ha, rfl⟩ := hP
      obtain ⟨b, hb⟩ := I.exists_piece_right hS ha
      exact ⟨e b, hmem _ hb⟩
    · obtain ⟨y, hy⟩ := hA.exists_right x
      exact ⟨y, (mem_replace_iff hS hM hUe).2 (Or.inl ⟨hy, fun h => hP ((hiff _ hy).2 h)⟩)⟩
  · by_cases hQ : y ∈ Q
    · obtain ⟨b, hb, rfl⟩ := hQ
      obtain ⟨a, ha⟩ := I.exists_piece_left hS hb
      exact ⟨η a, hmem _ ha⟩
    · obtain ⟨x, hx⟩ := hA.exists_left y
      exact ⟨x, (mem_replace_iff hS hM hUe).2 (Or.inl ⟨hx, hQ⟩)⟩
  · rcases singular_replace hS hM hUe hy with ⟨hQ, hyA, -⟩ | ⟨b, hb, rfl, -⟩
    · refine (hA.model y hyA).congr hS.continuous hQc.isOpen_compl hQ
        (fun p hp hpQ => (mem_replace_iff hS hM hUe).2 (Or.inl ⟨hp, hpQ⟩))
        (fun p hp hpQ => (mem_of_not_mem_region hS hM hUe hp (Or.inr hpQ)).1) fun p hp => ?_
      by_cases hP : p.1 ∈ P
      · exact Or.inr fun z hz h => h ((hiff _ hz).1 hP)
      · exact Or.inl (mem_of_not_mem_region hS hM hUe hp (Or.inl hP)).1
    · obtain ⟨η', e', t, hM', ht, hte, rfl, hηt, het⟩ := I.exists_model_piece hS hb
      exact IsModelled.map (preimage_range_subset hM hUe) hUe hpiece hmem
        (fun p hp h => exists_piece_of_mem hS hM hUe hp h) hM' ht hte
        (hηt.trans (preimage_mono (image_subset_range _ _)))
        (het.trans (image_subset_range _ _))
  · rcases singular_transpose_replace hS hM hUe hx with ⟨hP, hxA, -⟩ | ⟨a, ha, rfl, -⟩
    · refine (hA.modelTranspose x hxA).congr hS.continuous hPc.isOpen_compl hP
        (fun p hp hpP => (mem_replace_iff hS hM hUe).2
          (Or.inl ⟨hp, fun h => hpP ((hiff _ hp).2 h)⟩))
        (fun p hp hpP => (mem_of_not_mem_region hS hM hUe hp (Or.inl hpP)).1) fun p hp => ?_
      by_cases hQ : p.1 ∈ Q
      · exact Or.inr fun z hz h => h ((hiff (z, p.1) hz).2 hQ)
      · exact Or.inl (mem_of_not_mem_region hS hM hUe hp (Or.inr hQ)).1
    · obtain ⟨η', e', t, hM', ht, hte, rfl, hηt, het⟩ :=
        I.exists_model_transpose_piece hS ha
      exact IsModelled.map (g := transpose I.piece) hUe (preimage_range_subset hM hUe)
        (fun q hq => (hpiece _ hq).symm) (fun q hq => hmem q.swap hq)
        (fun p hp h => by
          obtain ⟨q, hq, he⟩ := exists_piece_of_mem hS hM hUe (p := p.swap) hp h.symm
          exact ⟨q.swap, hq, by rw [← Prod.swap_swap p, he]; rfl⟩)
        hM' ht hte (hηt.trans (image_subset_range _ _))
        (het.trans (preimage_mono (image_subset_range _ _)))
  · obtain ⟨δ, hδ, hδ'⟩ := exists_diam_image_lt hRc' hηR hε
    refine ((hA.null ε hε).union ((I.null_piece hS hnull hδ).image e)).subset ?_
    rintro y ⟨hy, hd⟩
    rcases singular_replace hS hM hUe hy with ⟨-, hyA, hsub⟩ | ⟨b, hb, rfl, hsub⟩
    · exact Or.inl ⟨hyA, hd.trans (diam_mono hsub isBounded_of_compactSpace)⟩
    · refine Or.inr ⟨b, ⟨hb, not_lt.1 fun hlt => ?_⟩, rfl⟩
      exact absurd (hd.trans (diam_mono hsub isBounded_of_compactSpace))
        (not_le.2 (hδ' _ (fun a ha => (hpiece (a, b) ha).1) hlt))
  · obtain ⟨δ, hδ, hδ'⟩ := exists_diam_image_lt hRc heR hε
    refine ((hA.nullTranspose ε hε).union
      ((I.null_transpose_piece hnull hδ).image η)).subset ?_
    rintro x ⟨hx, hd⟩
    rcases singular_transpose_replace hS hM hUe hx with ⟨-, hxA, hsub⟩ | ⟨a, ha, rfl, hsub⟩
    · exact Or.inl ⟨hxA, hd.trans (diam_mono hsub isBounded_of_compactSpace)⟩
    · refine Or.inr ⟨a, ⟨ha, not_lt.1 fun hlt => ?_⟩, rfl⟩
      exact absurd (hd.trans (diam_mono hsub isBounded_of_compactSpace))
        (not_le.2 (hδ' _ (fun b hb => (hpiece (a, b) hb).2) hlt))
  · rcases (mem_replace_iff hS hM hUe).1 hp with ⟨hpA, -⟩ | ⟨q, hq, rfl⟩
    · exact hA.mem_iff p hpA
    · exact iff_of_false (fun h => hC' _ h ⟨q.1, (hpiece q hq).1, rfl⟩)
        fun h => hC _ h ⟨q.2, (hpiece q hq).2, rfl⟩
  · rcases singular_replace hS hM hUe hys with ⟨-, hyA, -⟩ | ⟨b, hb, rfl, -⟩
    · exact hA.not_singular y hy hyA
    · obtain ⟨a, -, ha, -⟩ := hb
      exact hC _ hy ⟨b, (hpiece _ ha).2, rfl⟩
  · rcases singular_transpose_replace hS hM hUe hxs with ⟨-, hxA, -⟩ | ⟨a, ha, rfl, -⟩
    · exact hA.not_singularTranspose x hx hxA
    · obtain ⟨b, -, hb, -⟩ := ha
      exact hC' _ hx ⟨a, (hpiece (a, b) hb).1, rfl⟩

end Replace

variable [CompactSpace X]

/-- One step: at a point of large fibre the relation can be changed, inside a given neighbourhood
and away from `C₁`, so that this large fibre is gone and no new one of either kind appears. -/
theorem exists_step (hS : Setting f rim)
    (hnull : ∀ ε > (0 : ℝ), (bigValues {p : X × X | f p.1 = p.2} ε).Finite)
    (hI : HasInsertions f rim) (hC₂ : IsClosed C₂) {A : Set (X × X)}
    (hA : Admissible f C₁ C₂ A) {N : Set (X × X)} (hN : IsOpen N) (hAN : A ⊆ N) {ε : ℝ}
    (hε : 0 < ε) {v : X} (hv : v ∈ bigValues A ε) :
    ∃ A', Admissible f C₁ C₂ A' ∧ A' ⊆ N ∧
      (∀ x ∈ C₁, ∀ y, (x, y) ∈ A' ↔ (x, y) ∈ A) ∧
      bigValues A' ε ⊆ bigValues A ε \ {v} ∧
      bigValues (transpose A') ε ⊆ bigValues (transpose A) ε := by
  obtain ⟨η, e, s, hM, hs, hse, hsv⟩ := hA.model v hv.1
  have : Nonempty X := ⟨s⟩
  have hvs : fibre A v = η '' (f ⁻¹' {s}) := hsv ▸ hM.fibre_eq hse
  have hsub : f ⁻¹' {s} ⊆ η.source := fun a ha =>
    hM.source_eq.symm.subset (by rw [mem_preimage, mem_singleton_iff.1 ha]; exact hse)
  have hFc : IsCompact (fibre A v) := by
    rw [hvs]
    exact ((isClosed_singleton.preimage hS.continuous).isCompact).image_of_continuousOn
      (η.continuousOn.mono hsub)
  obtain ⟨U₁, U₂, hU₁, hU₂, hFU, hvU, hUN⟩ := generalized_tube_lemma hFc
    (isCompact_singleton (x := v)) hN fun p hp => hAN (by
      obtain ⟨h1, h2⟩ := hp
      rw [mem_singleton_iff] at h2
      rw [← Prod.mk.eta (p := p), h2]
      exact h1)
  set Z : Set X := η.source ∩ η ⁻¹' U₁ with hZ
  have hZo : IsOpen Z := η.isOpen_inter_preimage hU₁
  have hZc : IsClosed (f '' Zᶜ) := (hZo.isClosed_compl.isCompact.image hS.continuous).isClosed
  set O : Set X := ball v (ε / 3) ∩ U₂ ∩ (C₂ ∪ (bigValues A ε \ {v}))ᶜ with hO
  have hOo : IsOpen O := (isOpen_ball.inter hU₂).inter
    (hC₂.union ((hA.null ε hε).subset sdiff_subset).isClosed).isOpen_compl
  have hUo : IsOpen (e.source ∩ e ⁻¹' O ∩ (f '' Zᶜ)ᶜ) :=
    (e.isOpen_inter_preimage hOo).inter hZc.isOpen_compl
  have hsU : s ∈ e.source ∩ e ⁻¹' O ∩ (f '' Zᶜ)ᶜ := by
    refine ⟨⟨hse, ?_⟩, ?_⟩
    · rw [mem_preimage, hsv]
      refine ⟨⟨mem_ball_self (by positivity), hvU rfl⟩, ?_⟩
      rintro (h | h)
      · exact hA.not_singular v h hv.1
      · exact h.2 rfl
    · rintro ⟨a, ha, has⟩
      refine ha ⟨hsub has, hFU ?_⟩
      rw [hvs]
      exact ⟨a, has, rfl⟩
  obtain ⟨I⟩ := hI s hs _ (hUo.mem_nhds hsU)
  have hUe : range I.toFun ⊆ e.source := fun z hz => (I.range_subset hz).1.1
  have hO' : ∀ z ∈ range I.toFun, e z ∈ O := fun z hz => (I.range_subset hz).1.2
  have hC : ∀ y ∈ C₂, y ∉ e '' range I.toFun := by
    rintro _ hy ⟨b, hb, rfl⟩
    exact (hO' b hb).2 (Or.inl hy)
  refine ⟨replace A I η e, admissible_replace hS hA hM hUe hnull hC, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases (mem_replace_iff hS hM hUe).1 hp with ⟨hpA, -⟩ | ⟨q, hq, rfl⟩
    · exact hAN hpA
    · obtain ⟨h1, h2⟩ := I.piece_subset hq
      refine hUN ⟨?_, (hO' _ h2).1.2⟩
      by_contra h
      exact (I.range_subset h1).2 ⟨q.1, fun hz => h hz.2, rfl⟩
  · intro x hx y
    constructor
    · intro hp
      refine (mem_of_not_mem_region hS hM hUe hp (Or.inl ?_)).1
      intro hP
      obtain ⟨z, hz⟩ := hA.exists_right x
      exact hC z ((hA.mem_iff (x, z) hz).1 hx) ((mem_region_iff hM hUe hz).1 hP)
    · intro hp
      exact (mem_replace_iff hS hM hUe).2
        (Or.inl ⟨hp, hC y ((hA.mem_iff (x, y) hp).1 hx)⟩)
  · rintro y ⟨hy, hd⟩
    rcases singular_replace hS hM hUe hy with ⟨hQ, hyA, hsub'⟩ | ⟨b, hb, rfl, hsub'⟩
    · refine ⟨⟨hyA, hd.trans (diam_mono hsub' isBounded_of_compactSpace)⟩, fun h => hQ ?_⟩
      rw [mem_singleton_iff.1 h, ← hsv]
      exact mem_image_of_mem e (I.core_subset_range (interior_subset I.mem_interior))
    · exfalso
      obtain ⟨u, -, hu, -, hz, hsub''⟩ := I.singular_piece hS hb
      have hzr : I.toFun (f u) ∈ range I.toFun := mem_range_self _
      have hbig : e (I.toFun (f u)) ∈ bigValues A ε := by
        refine ⟨hM.map_mem_singular (hUe hzr) hz, hd.trans ?_⟩
        rw [hM.fibre_eq (hUe hzr)]
        exact diam_mono (hsub'.trans (image_mono hsub'')) isBounded_of_compactSpace
      by_cases he : e (I.toFun (f u)) = v
      · exact hu (I.mem_core_of_map (by
          rw [e.injOn (hUe hzr) hse (he.trans hsv.symm)]
          exact interior_subset I.mem_interior))
      · exact (hO' _ hzr).2 (Or.inr ⟨hbig, he⟩)
  · rintro x ⟨hx, hd⟩
    rcases singular_transpose_replace hS hM hUe hx with ⟨-, hxA, hsub'⟩ | ⟨a, -, rfl, hsub'⟩
    · exact ⟨hxA, hd.trans (diam_mono hsub' isBounded_of_compactSpace)⟩
    · exfalso
      have hball : fibre (transpose (replace A I η e)) (η a) ⊆ ball v (ε / 3) := by
        intro y hy
        obtain ⟨b, hb, rfl⟩ := hsub' hy
        exact (hO' b (I.piece_subset (p := (a, b)) hb).2).1.1
      have := (diam_mono hball isBounded_ball).trans (diam_ball (x := v) (by positivity))
      linarith

end DecompositionSpace.BallToBall
