/-
The ends of cut segments at middles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Cuts

/-!
# Ends at middles

Let some of the chosen points with two rays each be middles, one on each segment between the
others inside the surface.  Then a cut segment inside has exactly one end at a middle.

## Main results

* `DefectTQFT.Net.IsCuts.middle_iff_not`: the ends of segments inside.
-/

open Set Metric Topology RibbonGraphB
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The isolated union of some connected pieces is the component. -/
theorem connectedComponentIn_subset_of_cover {F A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : F ⊆ A ∪ B) (hd : F ∩ (A ∩ B) = ∅) {x : X} (hxA : x ∈ A) (hx : x ∈ F) :
    connectedComponentIn F x ⊆ A :=
  ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn) A B hA hB
    ((connectedComponentIn_subset _ _).trans hcov)
    (subset_empty_iff.1 ((inter_subset_inter_left _ (connectedComponentIn_subset _ _)).trans
      hd.le))).resolve_right fun h =>
    (hd ▸ (⟨hx, hxA, h (mem_connectedComponentIn hx)⟩ : x ∈ F ∩ (A ∩ B)) : x ∈ (∅ : Set X)).elim

variable [T2Space X] {ι : Type*} [Finite ι] {n : ι → ℕ} {G : Set X}
  {D : ι → Disc X} {θ : ∀ i, Fin (n i) → ℝ → ℝ} {a : ∀ i, Fin (n i) → ℝ} {S : Type*} [Finite S]
  {γ : S → ℝ → X} {slot : S × Bool → Σ i, Fin (n i)}

/-- **One end at a middle.** -/
theorem IsCuts.middle_iff_not (h : IsCuts G (range fun i => (D i).centrePt) D θ a γ slot)
    (hstar : ∀ i, IsStar G (D i) (θ i))
    (hapart : ∀ i i', i ≠ i' → Disjoint (D i).carrier (D i').carrier)
    (ha : ∀ i j, a i j ∈ Ioo 0 (D i).radius) (middle : ι → Prop)
    (htwo : ∀ i, middle i → n i = 2) {V : Set X}
    (hV : V = (fun i => (D i).centrePt) '' {i | ¬ middle i})
    (hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ V).Nonempty) (σ : S)
    (huniq : ∀ x ∈ G \ V, x ∈ γ σ '' Icc 0 1 →
      ∃! i, middle i ∧ (D i).centrePt ∈ connectedComponentIn (G \ V) x) :
    middle (slot (σ, false)).1 ↔ ¬ middle (slot (σ, true)).1 := by
  classical
  set P := range fun i => (D i).centrePt with hP
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  -- the closed pieces
  set tail : S × Bool → Set X := fun z =>
    (D (slot z).1).rayCurve (θ _) (slot z).2 '' Icc 0 (a _ (slot z).2) with htail
  set T : S → Set X := fun s => γ s '' Icc 0 1 ∪ ⋃ e, tail (s, e) with hT
  have haI : ∀ z : S × Bool, Icc 0 (a _ (slot z).2) ⊆ Icc 0 (D (slot z).1).radius := fun z =>
    Icc_subset_Icc_right (ha _ _).2.le
  have hTc : ∀ s, IsClosed (T s) := fun s => IsCompact.isClosed <|
    (isCompact_Icc.image_of_continuousOn (h.smooth s).continuousOn).union <| isCompact_iUnion
      fun e => isCompact_Icc.image_of_continuousOn
        (((hstar _).continuousOn_rayCurve _).mono (haI (s, e)))
  have hcen : ∀ z, (D (slot z).1).centrePt ∈ tail z := fun z =>
    ⟨0, left_mem_Icc.2 (ha _ _).1.le, by simp [Disc.rayCurve, Disc.centrePt, polar]⟩
  have htailT : ∀ s e, tail (s, e) ⊆ T s := fun s e y hy => Or.inr (mem_iUnion.2 ⟨e, hy⟩)
  have hTconn : ∀ s, IsPreconnected (T s) := by
    intro s
    have hu : ∀ e, IsPreconnected (γ s '' Icc 0 1 ∪ tail (s, e)) := fun e =>
      (isPreconnected_Icc.image _ (h.smooth s).continuousOn).union (γ s (level e))
        (mem_image_of_mem _ (hlev e))
        ⟨_, right_mem_Icc.2 (ha _ _).1.le, (h.point s e).symm⟩
        (isPreconnected_Icc.image _ (((hstar _).continuousOn_rayCurve _).mono (haI (s, e))))
    have heq : T s = (γ s '' Icc 0 1 ∪ tail (s, false)) ∪ (γ s '' Icc 0 1 ∪ tail (s, true)) := by
      ext y
      simp only [hT, mem_union, mem_iUnion, Bool.exists_bool]
      tauto
    rw [heq]
    exact (hu false).union (γ s 0) (Or.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)))
      (Or.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))) (hu true)
  have hTG : ∀ s, T s ⊆ G := by
    intro s y hy
    rcases hy with ⟨u, hu, rfl⟩ | hy
    · exact (connectedComponentIn_subset _ _ (h.subset s u hu)).1
    · obtain ⟨e, ρ, hρ, rfl⟩ := mem_iUnion.1 hy
      exact ((hstar _).rayCurve_mem (haI (s, e) hρ)).1
  -- where a piece holds a chosen point it ends
  have hcentre : ∀ i s, (D i).centrePt ∈ T s → ∃ e, (slot (s, e)).1 = i := by
    intro i s hy
    rcases hy with ⟨u, hu, he⟩ | hy
    · exact absurd ⟨i, he.symm⟩ (connectedComponentIn_subset _ _ (h.subset s u hu)).2
    · obtain ⟨e, ρ, hρ, he⟩ := mem_iUnion.1 hy
      refine ⟨e, ?_⟩
      by_contra hne
      exact (hapart _ _ hne).notMem_of_mem_left ((hstar _).rayCurve_mem (haI (s, e) hρ)).2
        (he ▸ (D i).openPart_subset_carrier (D i).centrePt_mem_openPart)
  -- two pieces meet in chosen points only
  have hmeetT : ∀ s s', s ≠ s' → T s ∩ T s' ⊆ P := by
    intro s s' hss y hy
    by_contra hyP
    have key : ∀ (s s' : S) e, s ≠ s' → y ∈ γ s '' Icc 0 1 → y ∈ tail (s', e) → False := by
      rintro s s' e hne ⟨u, hu, rfl⟩ ⟨ρ, hρ, he⟩
      obtain ⟨e', j, hslot, ρ', hρ', he', -⟩ := h.tail (slot (s', e)).1 s u hu
        (he ▸ ((hstar _).rayCurve_mem (haI (s', e) hρ)).2)
      have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h0 => hyP ⟨(slot (s', e)).1, by
        rw [← he, ← h0]
        simp [Disc.rayCurve, Disc.centrePt, polar]⟩
      obtain ⟨hj, -⟩ := (hstar _).rayCurve_injective ⟨hρ0, (haI (s', e) hρ).2⟩
        ⟨(ha _ j).1.le.trans hρ'.1, hρ'.2⟩ (he.trans he')
      rw [← hj] at hslot
      exact hne (Prod.mk.inj (h.bijective.1 (hslot.trans rfl : slot (s, e') = slot (s', e)))).1
    rcases hy with ⟨hy | hy, hy' | hy'⟩
    · obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨v, hv, hv'⟩ := hy'
      exact hss (h.injective s s' u hu v hv hv'.symm).1
    · obtain ⟨e, hy'⟩ := mem_iUnion.1 hy'
      exact key s s' e hss hy hy'
    · obtain ⟨e, hy⟩ := mem_iUnion.1 hy
      exact key s' s e hss.symm hy' hy
    · obtain ⟨e, hy⟩ := mem_iUnion.1 hy
      obtain ⟨e', hy'⟩ := mem_iUnion.1 hy'
      obtain ⟨ρ, hρ, rfl⟩ := hy
      obtain ⟨ρ', hρ', he⟩ := hy'
      have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h0 => hyP ⟨(slot (s, e)).1, by
        rw [← h0]
        simp [Disc.rayCurve, Disc.centrePt, polar]⟩
      have hsite : (slot (s', e')).1 = (slot (s, e)).1 := by
        by_contra hne
        exact (hapart _ _ hne).notMem_of_mem_left ((hstar _).rayCurve_mem (haI (s', e') hρ')).2
          (he ▸ ((hstar _).rayCurve_mem (haI (s, e) hρ)).2)
      have hz : slot (s', e') = slot (s, e) := by
        revert he hρ'
        generalize slot (s', e') = z at hsite ⊢
        obtain ⟨i', j'⟩ := z
        obtain rfl : i' = (slot (s, e)).1 := hsite
        intro hρ' he
        obtain ⟨rfl, -⟩ := (hstar _).rayCurve_injective ⟨hρ0, (haI (s, e) hρ).2⟩
          ⟨hρ'.1, hρ'.2.trans (ha _ _).2.le⟩ he.symm
        rfl
      exact hss (Prod.mk.inj (h.bijective.1 hz)).1.symm
  set B := P ∪ ⋃ s ∈ {s | s ≠ σ}, T s with hB
  have hBc : IsClosed B :=
    (finite_range _).isClosed.union ((toFinite _).isClosed_biUnion fun s _ => hTc s)
  have hcover : G ⊆ T σ ∪ B := by
    intro y hy
    rcases h.cover y hy with ⟨i, rfl⟩ | ⟨i, j, ρ, hρ, rfl⟩ | ⟨s, u, hu, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · obtain ⟨⟨s, e⟩, hse⟩ := h.bijective.2 ⟨i, j⟩
      have hmem : (D i).rayCurve (θ i) j ρ ∈ tail (s, e) := by
        simp only [htail]
        rw [hse]
        exact mem_image_of_mem _ (Ioo_subset_Icc_self hρ)
      by_cases hs : s = σ
      · exact Or.inl (hs ▸ htailT s e hmem)
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨s, hs, htailT s e hmem⟩))
    · by_cases hs : s = σ
      · exact Or.inl (hs ▸ Or.inl (mem_image_of_mem _ hu))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨s, hs, Or.inl (mem_image_of_mem _ hu)⟩))
  have hTB : ∀ y ∈ T σ, y ∈ B → y ∈ P := fun y hy hyB => hyB.elim id fun hyB => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyB
    exact hmeetT s σ hs ⟨hys, hy⟩
  have hVP : V ⊆ P := hV.le.trans (image_subset_range _ _)
  set x := γ σ 0 with hx
  have hxT : x ∈ T σ := Or.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  obtain ⟨hxG, hxP⟩ := connectedComponentIn_subset _ _ (h.subset σ 0 (left_mem_Icc.2 zero_le_one))
  have hxV : x ∈ G \ V := ⟨hxG, fun hv => hxP (hVP hv)⟩
  obtain ⟨i, ⟨hi, hiC⟩, huni⟩ := huniq x hxV (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  constructor
  · -- not both ends at middles
    intro h0 h1
    have hend : ∀ e, middle (slot (σ, e)).1 := fun e => by cases e <;> assumption
    have hTV : T σ ⊆ G \ V := fun y hy => ⟨hTG σ hy, fun hv => by
      rw [hV] at hv
      obtain ⟨i', hi', rfl⟩ := hv
      obtain ⟨e, rfl⟩ := hcentre i' σ hy
      exact hi' (hend e)⟩
    have hsame : ∀ e, (slot (σ, e)).1 = i := fun e => huni _ ⟨hend e,
      (hTconn σ).subset_connectedComponentIn hxT hTV (htailT σ e (hcen (σ, e)))⟩
    have hsub : connectedComponentIn G x ⊆ T σ := by
      refine connectedComponentIn_subset_of_cover (hTc σ)
        (B := (P \ T σ) ∪ ⋃ s ∈ {s | s ≠ σ}, T s)
        (((finite_range _).sdiff).isClosed.union ((toFinite _).isClosed_biUnion fun s _ => hTc s))
        (fun y hy => ?_) (eq_empty_of_forall_notMem fun y hy => ?_) hxT hxG
      · rcases hcover hy with hy' | hy' | hy'
        · exact Or.inl hy'
        · exact (em (y ∈ T σ)).imp id fun hn => Or.inl ⟨hy', hn⟩
        · exact Or.inr (Or.inr hy')
      · obtain ⟨-, hyT, hyB⟩ := hy
        rcases hyB with hyB | hyB
        · exact hyB.2 hyT
        obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyB
        obtain ⟨i', rfl⟩ := hmeetT s σ hs ⟨hys, hyT⟩
        obtain ⟨e, he⟩ := hcentre i' s hys
        obtain ⟨e', he'⟩ := hcentre i' σ hyT
        -- both rays there are those of this piece
        have hcard : ∀ z : Σ i, Fin (n i), z.1 = i → z = slot (σ, false) ∨ z = slot (σ, true) := by
          have hne : slot (σ, false) ≠ slot (σ, true) := fun e => by
            simpa using h.bijective.1 e
          revert hne
          have h₀ := hsame false
          have h₁ := hsame true
          revert h₀ h₁
          generalize slot (σ, false) = p
          generalize slot (σ, true) = p'
          rintro h₀ h₁ hne ⟨i₁, m⟩ hz
          obtain ⟨i₂, m₂⟩ := p
          obtain ⟨i₃, m₃⟩ := p'
          obtain rfl : i₂ = i := h₀
          obtain rfl : i₃ = i₂ := h₁
          obtain rfl : i₁ = i₃ := hz
          have hm : m₂ ≠ m₃ := fun e => hne (by rw [e])
          have hn2 := htwo i₁ hi
          have : m = m₂ ∨ m = m₃ := by omega
          rcases this with rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl]
        rcases hcard (slot (s, e)) (he.trans (he'.symm.trans (hsame e'))) with hz | hz <;>
          exact hs (Prod.mk.inj (h.bijective.1 hz)).1
    obtain ⟨v, hvC, hvV⟩ := hmeet x hxG
    exact (hTV (hsub hvC)).2 hvV
  · intro h1
    by_contra h0
    have hend : ∀ e, ¬ middle (slot (σ, e)).1 := fun e => by cases e <;> assumption
    have hnot : ∀ i', middle i' → (D i').centrePt ∉ T σ := fun i' hi' hy => by
      obtain ⟨e, rfl⟩ := hcentre i' σ hy
      exact hend e hi'
    refine hnot i hi (connectedComponentIn_subset_of_cover (hTc σ) hBc
      (fun y hy => hcover hy.1) (eq_empty_of_forall_notMem fun y hy => ?_) hxT hxV hiC)
    obtain ⟨⟨-, hyV⟩, hyT, hyB⟩ := hy
    obtain ⟨i', rfl⟩ := hTB y hyT hyB
    refine hnot i' (by_contra fun hi' => hyV ?_) hyT
    rw [hV]
    exact mem_image_of_mem _ hi'

end

end DefectTQFT.Net
