/-
The points of spliced ribbons, each on one ribbon of one of the two networks.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Strand

/-!
# The family of spliced ribbons

For two networks that agree near the frontier of `O`, the spliced ribbons of the second and the
ribbons of the first which stay in `O` have distinct points, and they are all points of the second
outside `O` and all points of the first inside.

## Main results

* `DefectTQFT.FRS.Network.splicedFamily_injective`: distinct times give distinct points.
* `DefectTQFT.FRS.Network.exists_splicedFamily_out`,
  `DefectTQFT.FRS.Network.exists_splicedFamily_in`: all points are met.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

variable {h : X.carrier → ℝ} {O U : Set X.carrier} {N N' : Network X}
  {r : Fin N'.graph.ribbons} {f : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  {a b : ℝ} {σ : ℝ → ℝ}

/-- Outside `O` a spliced ribbon has the times of the ribbon it comes from. -/
theorem IsSplicedStrand.mem_outsideTimes (H : IsSplicedStrand N N' O r f ν a b σ) {τ : ℝ}
    (hτ : τ ∈ Icc a b) : σ τ ∈ N'.outsideTimes O r := by
  rw [H.range]
  exact ⟨H.strictMono.monotoneOn (left_mem_Icc.2 H.lt.le) hτ hτ.1,
    H.strictMono.monotoneOn hτ (right_mem_Icc.2 H.lt.le) hτ.2⟩

theorem IsSplicedStrand.mem_Icc (H : IsSplicedStrand N N' O r f ν a b σ) {τ : ℝ}
    (hτ : τ ∈ Icc a b) : τ ∈ Icc (0 : ℝ) 1 :=
  ⟨H.nonneg.trans hτ.1, hτ.2.trans H.le_one⟩

/-- The source of a point inside `O` lies on the side of the entry or of the exit. -/
theorem IsSplicedStrand.exists_inside (H : IsSplicedStrand N N' O r f ν a b σ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hin : (f τ).1 ∈ O) :
    ∃ (ρ : Fin N.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1, (N.strand ρ s).1 ∈ O ∧
      N.colouring.ribbon ρ = N'.colouring.ribbon r ∧ SameAt f ν τ (N.strand ρ) (N.framing ρ) s ∧
      ((τ < a ∧ ∃ u ∈ N.outsideTimes O ρ, s < u ∧ N.strand ρ u = N'.strand r (σ a) ∧
          N.outsideTimes O ρ ⊆ Ici u) ∨
        b < τ ∧ ∃ u ∈ N.outsideTimes O ρ, u < s ∧ N.strand ρ u = N'.strand r (σ b) ∧
          N.outsideTimes O ρ ⊆ Iic u) := by
  have hnot : ¬ τ ∈ Icc a b := fun hm => (H.outside τ hτ).2 hm hin
  rcases lt_or_ge τ a with h | h
  · obtain ⟨ρ, π, hcol, hπm, -, hπ0, hπa, hπle, hπs⟩ := H.entry (hτ.1.trans_lt h)
    have hτ' : τ ∈ Icc 0 a := ⟨hτ.1, h.le⟩
    have ha' : a ∈ Icc 0 a := right_mem_Icc.2 H.nonneg
    refine ⟨ρ, π τ, ⟨hπ0 ▸ hπm.monotoneOn (left_mem_Icc.2 H.nonneg) hτ' hτ.1,
      (hπm.monotoneOn hτ' ha' h.le).trans hπa.1.2⟩, (hπs τ hτ').1 ▸ hin, hcol, hπs τ hτ',
      Or.inl ⟨h, π a, hπa, hπm hτ' ha' h, ?_, hπle⟩⟩
    rw [← (hπs a ha').1, (H.same a (left_mem_Icc.2 H.lt.le)).1]
  · have h' : b < τ := lt_of_not_ge fun hle => hnot ⟨h, hle⟩
    obtain ⟨ρ, π, hcol, hπm, -, hπ1, hπb, hπle, hπs⟩ := H.exit (h'.trans_le hτ.2)
    have hτ' : τ ∈ Icc b 1 := ⟨h'.le, hτ.2⟩
    have hb' : b ∈ Icc b 1 := left_mem_Icc.2 H.le_one
    refine ⟨ρ, π τ, ⟨hπb.1.1.trans (hπm.monotoneOn hb' hτ' h'.le),
      hπ1 ▸ hπm.monotoneOn hτ' (right_mem_Icc.2 H.le_one) hτ.2⟩, (hπs τ hτ').1 ▸ hin, hcol,
      hπs τ hτ', Or.inr ⟨h', π b, hπb, hπm hb' hτ' h', ?_, hπle⟩⟩
    rw [← (hπs b hb').1, (H.same b (right_mem_Icc.2 H.lt.le)).1]

/-- A spliced ribbon starts outside exactly when the ribbon it comes from does. -/
theorem IsSplicedStrand.start_iff (H : IsSplicedStrand N N' O r f ν a b σ)
    (hN' : N'.IsSpliceable O U) (hN : N.IsSpliceable O U) (hO : IsOpen O) :
    a = 0 ↔ σ a = 0 := by
  refine ⟨H.start, fun e => ?_⟩
  by_contra hne
  obtain ⟨ρ, π, -, hπm, -, hπ0, hπa, hπle, hπs⟩ := H.entry (lt_of_le_of_ne H.nonneg (Ne.symm hne))
  have ha : a ∈ Icc 0 a := right_mem_Icc.2 H.nonneg
  have hpos : 0 < π a := hπ0 ▸ hπm (left_mem_Icc.2 H.nonneg) ha
    (lt_of_le_of_ne H.nonneg (Ne.symm hne))
  obtain ⟨u, v, -, huv, -, hT⟩ := hN.exists_outsideTimes_eq hO ⟨_, hπa⟩
  have hu : π a = u := le_antisymm (hπle (hT ▸ left_mem_Icc.2 huv.le))
    (hT ▸ hπa : π a ∈ Icc u v).1
  have hfr := outsideTimes_start_mem_frontier hO hT huv.le (hu ▸ hpos)
  rw [← hu, ← (hπs a ha).1, (H.same a (left_mem_Icc.2 H.lt.le)).1, e] at hfr
  exact (hN'.ends r).1 hfr

/-- A spliced ribbon ends outside exactly when the ribbon it comes from does. -/
theorem IsSplicedStrand.finish_iff (H : IsSplicedStrand N N' O r f ν a b σ)
    (hN' : N'.IsSpliceable O U) (hN : N.IsSpliceable O U) (hO : IsOpen O) :
    b = 1 ↔ σ b = 1 := by
  refine ⟨H.finish, fun e => ?_⟩
  by_contra hne
  obtain ⟨ρ, π, -, hπm, -, hπ1, hπb, hπle, hπs⟩ := H.exit (lt_of_le_of_ne H.le_one hne)
  have hb : b ∈ Icc b 1 := left_mem_Icc.2 H.le_one
  have hlt : π b < 1 := hπ1 ▸ hπm hb (right_mem_Icc.2 H.le_one) (lt_of_le_of_ne H.le_one hne)
  obtain ⟨u, v, -, huv, -, hT⟩ := hN.exists_outsideTimes_eq hO ⟨_, hπb⟩
  have hv : π b = v := le_antisymm (hT ▸ hπb : π b ∈ Icc u v).2
    (hπle (hT ▸ right_mem_Icc.2 huv.le))
  have hfr := outsideTimes_end_mem_frontier hO hT huv.le (hv ▸ hlt)
  rw [← hv, ← (hπs b hb).1, (H.same b (right_mem_Icc.2 H.lt.le)).1, e] at hfr
  exact (hN'.ends r).2 hfr

/-- A spliced ribbon has distinct points. -/
theorem IsSplicedStrand.injOn (H : IsSplicedStrand N N' O r f ν a b σ) :
    InjOn f (Icc (0 : ℝ) 1) := by
  intro τ hτ τ' hτ' e
  by_cases hout : (f τ).1 ∉ O
  · have hm := (H.outside τ hτ).1 hout
    have hm' := (H.outside τ' hτ').1 (e ▸ hout)
    refine H.strictMono.injOn hm hm' (N'.injOn_strand r (H.mem_outsideTimes hm).1
      (H.mem_outsideTimes hm').1 ?_)
    rw [← (H.same τ hm).1, e, (H.same τ' hm').1]
  rw [not_not] at hout
  obtain ⟨ρ, s, hs, -, -, hsame, hside⟩ := H.exists_inside hτ hout
  obtain ⟨ρ', s', hs', -, -, hsame', hside'⟩ := H.exists_inside hτ' (e ▸ hout)
  obtain ⟨rfl, rfl⟩ := N.strand_injective ρ ρ' s hs s' hs' (by rw [← hsame.1, e, hsame'.1])
  rcases hside with ⟨h, u, hu, hsu, -, hle⟩ | ⟨h, u, hu, hsu, -, hle⟩ <;>
    rcases hside' with ⟨h', u', hu', hsu', -, hle'⟩ | ⟨h', u', hu', hsu', -, hle'⟩
  · obtain ⟨π₀, π, -, hπm, -, hπ0, hπa, -, hπs⟩ := H.entry (hτ.1.trans_lt h)
    have hI : ∀ t ∈ Icc 0 a, π t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨hπ0 ▸ hπm.monotoneOn (left_mem_Icc.2 H.nonneg) ht ht.1,
        (hπm.monotoneOn ht (right_mem_Icc.2 H.nonneg) ht.2).trans hπa.1.2⟩
    refine hπm.injOn ⟨hτ.1, h.le⟩ ⟨hτ'.1, h'.le⟩ (N.injOn_strand π₀ (hI τ ⟨hτ.1, h.le⟩)
      (hI τ' ⟨hτ'.1, h'.le⟩) ?_)
    rw [← (hπs τ ⟨hτ.1, h.le⟩).1, e, (hπs τ' ⟨hτ'.1, h'.le⟩).1]
  · exact absurd (hle hu' : u ≤ u') (not_le.2 (hsu'.trans hsu))
  · exact absurd (hle' hu : u' ≤ u) (not_le.2 (hsu.trans hsu'))
  · obtain ⟨π₀, π, -, hπm, -, hπ1, hπb, -, hπs⟩ := H.exit (h.trans_le hτ.2)
    have hI : ∀ t ∈ Icc b 1, π t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨hπb.1.1.trans (hπm.monotoneOn (left_mem_Icc.2 H.le_one) ht ht.1),
        hπ1 ▸ hπm.monotoneOn ht (right_mem_Icc.2 H.le_one) ht.2⟩
    refine hπm.injOn ⟨h.le, hτ.2⟩ ⟨h'.le, hτ'.2⟩ (N.injOn_strand π₀ (hI τ ⟨h.le, hτ.2⟩)
      (hI τ' ⟨h'.le, hτ'.2⟩) ?_)
    rw [← (hπs τ ⟨h.le, hτ.2⟩).1, e, (hπs τ' ⟨h'.le, hτ'.2⟩).1]

section family

/-- The ribbons of the spliced network: those of `N'` that come outside and those of `N` that
stay inside. -/
abbrev SplicedIndex (N N' : Network X) (O : Set X.carrier) : Type :=
  {r : Fin N'.graph.ribbons // (N'.outsideTimes O r).Nonempty} ⊕
    {ρ : Fin N.graph.ribbons // N.outsideTimes O ρ = ∅}

variable {F : SplicedIndex N N' O → ℝ → X.carrier × ℝ}
  {Φ : SplicedIndex N N' O → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  {A₀ B₀ : {r : Fin N'.graph.ribbons // (N'.outsideTimes O r).Nonempty} → ℝ}
  {S₀ : {r : Fin N'.graph.ribbons // (N'.outsideTimes O r).Nonempty} → ℝ → ℝ}

variable (hl : ∀ r, IsSplicedStrand N N' O r.1 (F (.inl r)) (Φ (.inl r)) (A₀ r) (B₀ r) (S₀ r))
  (hr : ∀ ρ, F (.inr ρ) = N.strand ρ.1)

include hl hr

/-- **Distinct times give distinct points.** -/
theorem splicedFamily_injective {i j : SplicedIndex N N' O} {τ τ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hτ' : τ' ∈ Icc (0 : ℝ) 1) (e : F i τ = F j τ') : i = j ∧ τ = τ' := by
  by_cases hout : (F i τ).1 ∉ O
  · have hout' : (F j τ').1 ∉ O := e ▸ hout
    have hinl : ∀ i τ, τ ∈ Icc (0 : ℝ) 1 → (F i τ).1 ∉ O → ∃ r, i = .inl r := fun i τ hτ h => by
      rcases i with r | ρ
      · exact ⟨r, rfl⟩
      · refine absurd (show τ ∈ N.outsideTimes O ρ.1 from ⟨hτ, ?_⟩) (by rw [ρ.2]; exact id)
        rwa [← hr]
    obtain ⟨r, rfl⟩ := hinl i τ hτ hout
    obtain ⟨r', rfl⟩ := hinl j τ' hτ' hout'
    have hm := ((hl r).outside τ hτ).1 hout
    have hm' := ((hl r').outside τ' hτ').1 hout'
    obtain ⟨e1, e2⟩ := N'.strand_injective r.1 r'.1 _ ((hl r).mem_outsideTimes hm).1 _
      ((hl r').mem_outsideTimes hm').1 (by rw [← ((hl r).same τ hm).1, e, ((hl r').same τ' hm').1])
    obtain rfl : r = r' := Subtype.ext e1
    exact ⟨rfl, (hl r).strictMono.injOn hm hm' e2⟩
  rw [not_not] at hout
  have hout' : (F j τ').1 ∈ O := e ▸ hout
  rcases i with r | ρ <;> rcases j with r' | ρ'
  · obtain ⟨ρ, s, hs, -, -, hsame, hside⟩ := (hl r).exists_inside hτ hout
    obtain ⟨ρ', s', hs', -, -, hsame', hside'⟩ := (hl r').exists_inside hτ' hout'
    obtain ⟨rfl, rfl⟩ := N.strand_injective ρ ρ' s hs s' hs' (by rw [← hsame.1, e, hsame'.1])
    suffices hrr : r = r' by
      subst hrr
      exact ⟨rfl, (hl r).injOn hτ hτ' e⟩
    have hA := fun r => ((hl r).mem_outsideTimes (left_mem_Icc.2 (hl r).lt.le)).1
    have hB := fun r => ((hl r).mem_outsideTimes (right_mem_Icc.2 (hl r).lt.le)).1
    rcases hside with ⟨-, u, hu, hsu, hpu, hle⟩ | ⟨-, u, hu, hsu, hpu, hle⟩ <;>
      rcases hside' with ⟨-, u', hu', hsu', hpu', hle'⟩ | ⟨-, u', hu', hsu', hpu', hle'⟩
    · obtain rfl : u = u' := le_antisymm (hle hu') (hle' hu)
      exact Subtype.ext (N'.strand_injective r.1 r'.1 _ (hA r) _ (hA r')
        (hpu.symm.trans hpu')).1
    · exact absurd (hle hu' : u ≤ u') (not_le.2 (hsu'.trans hsu))
    · exact absurd (hle' hu : u' ≤ u) (not_le.2 (hsu.trans hsu'))
    · obtain rfl : u = u' := le_antisymm (hle' hu) (hle hu')
      exact Subtype.ext (N'.strand_injective r.1 r'.1 _ (hB r) _ (hB r')
        (hpu.symm.trans hpu')).1
  · obtain ⟨ρ₁, s, hs, -, -, hsame, hside⟩ := (hl r).exists_inside hτ hout
    obtain ⟨rfl, -⟩ := N.strand_injective ρ₁ ρ'.1 s hs τ' hτ' (by rw [← hsame.1, e, hr])
    rcases hside with ⟨-, u, hu, -⟩ | ⟨-, u, hu, -⟩ <;> exact absurd hu (by rw [ρ'.2]; exact id)
  · obtain ⟨ρ₁, s, hs, -, -, hsame, hside⟩ := (hl r').exists_inside hτ' hout'
    obtain ⟨rfl, -⟩ := N.strand_injective ρ₁ ρ.1 s hs τ hτ (by rw [← hsame.1, ← e, hr])
    rcases hside with ⟨-, u, hu, -⟩ | ⟨-, u, hu, -⟩ <;> exact absurd hu (by rw [ρ.2]; exact id)
  · obtain ⟨e1, e2⟩ := N.strand_injective ρ.1 ρ'.1 τ hτ τ' hτ' (by rw [← hr, e, hr])
    exact ⟨congrArg Sum.inr (Subtype.ext e1), e2⟩

omit hr in
/-- **All points outside are met.** -/
theorem exists_splicedFamily_out (r : Fin N'.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hout : (N'.strand r s).1 ∉ O) :
    ∃ (r' : {r : Fin N'.graph.ribbons // (N'.outsideTimes O r).Nonempty}),
      ∃ τ ∈ Icc (A₀ r') (B₀ r'), r'.1 = r ∧ S₀ r' τ = s := by
  have hm : s ∈ N'.outsideTimes O r := ⟨hs, hout⟩
  have H := hl ⟨r, s, hm⟩
  obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc H.lt.le H.continuous (H.range ▸ hm)
  exact ⟨_, τ, hτ, rfl, he⟩

variable (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U) (hO : IsOpen O) (hU : IsOpen U)
  (hOU : frontier O ⊆ U) (hpos : ∀ x ∈ U, 0 < h x) (hagree : AgreeOn h N N' U)
  (hΦ : ∀ ρ, Φ (.inr ρ) = N.framing ρ.1)

include hN hN' hO hU hOU hpos hagree hΦ

/-- **All points inside are met**, and the first and last ones at the first and last times. -/
theorem exists_splicedFamily_in (ρ : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : (N.strand ρ s).1 ∈ O) :
    ∃ (i : SplicedIndex N N' O), ∃ τ ∈ Icc (0 : ℝ) 1,
      SameAt (F i) (Φ i) τ (N.strand ρ) (N.framing ρ) s ∧
      (s = 0 → τ = 0) ∧ (s = 1 → τ = 1) ∧
      N.colouring.ribbon ρ =
        i.elim (fun r => N'.colouring.ribbon r.1) fun ρ => N.colouring.ribbon ρ.1 := by
  rcases eq_empty_or_nonempty (N.outsideTimes O ρ) with hT | hT
  · exact ⟨.inr ⟨ρ, hT⟩, s, hs, by rw [hr, hΦ]; exact (N.isFramedCurve ρ).sameAt_refl s, id, id,
      rfl⟩
  obtain ⟨u, v, hu0, huv, hv1, hT⟩ := hN.exists_outsideTimes_eq hO hT
  have hns : ¬ s ∈ Icc u v := fun h => (hT.symm ▸ h : s ∈ N.outsideTimes O ρ).2 hin
  rcases lt_or_ge s u with hsu | hsu
  · obtain ⟨r, α, β, η, ψ, hcol, hTr, hα, hη, hαη, hψ, -, -, -, hψs⟩ :=
      exists_entry hN' hN hO hU hOU hpos hagree.symm huv hT (hs.1.trans_lt hsu)
    have hne : (N'.outsideTimes O r).Nonempty := hTr ▸ nonempty_Icc.2 (by linarith)
    have H := hl ⟨r, hne⟩
    obtain ⟨hSa, -⟩ : S₀ ⟨r, hne⟩ (A₀ ⟨r, hne⟩) = α ∧ S₀ ⟨r, hne⟩ (B₀ ⟨r, hne⟩) = β := by
      have e := H.range.symm.trans hTr
      exact (Icc_eq_Icc_iff (H.strictMono.monotoneOn (left_mem_Icc.2 H.lt.le)
        (right_mem_Icc.2 H.lt.le) H.lt.le)).1 e
    have hA0 : 0 < A₀ ⟨r, hne⟩ := lt_of_le_of_ne H.nonneg fun e =>
      hα.ne' (hSa ▸ H.start e.symm)
    obtain ⟨ρ', π, -, hπm, hπc, hπ0, hπa, hπle, hπs⟩ := H.entry hA0
    have ha : A₀ ⟨r, hne⟩ ∈ Icc 0 (A₀ ⟨r, hne⟩) := right_mem_Icc.2 H.nonneg
    obtain ⟨rfl, hπu⟩ := N.strand_injective ρ' ρ (π (A₀ ⟨r, hne⟩)) hπa.1 u
      (hT.symm ▸ left_mem_Icc.2 huv.le : u ∈ N.outsideTimes O ρ).1 (by
        rw [← (hπs _ ha).1, (H.same _ (left_mem_Icc.2 H.lt.le)).1, hSa,
          (hψs α (left_mem_Icc.2 (by linarith))).2.1, hψ])
    obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc H.nonneg hπc
      (show s ∈ Icc (π 0) (π (A₀ ⟨r, hne⟩)) from ⟨hπ0.symm ▸ hs.1, hπu.symm ▸ hsu.le⟩)
    refine ⟨.inl ⟨r, hne⟩, τ, ⟨hτ.1, hτ.2.trans (H.lt.le.trans H.le_one)⟩, he ▸ hπs τ hτ,
      fun e => hπm.injOn hτ (left_mem_Icc.2 H.nonneg) (by rw [he, e, hπ0]),
      fun e => absurd (e ▸ hsu) (not_lt.2 ?_), hcol.symm⟩
    exact (hT.symm ▸ left_mem_Icc.2 huv.le : u ∈ N.outsideTimes O ρ').1.2
  · have hvs : v < s := lt_of_not_ge fun h => hns ⟨hsu, h⟩
    obtain ⟨r, α, β, η, ψ, hcol, hTr, hβ, hη, hαη, hψ, -, -, -, hψs⟩ :=
      exists_exit hN' hN hO hU hOU hpos hagree.symm huv hT (hvs.trans_le hs.2)
    have hne : (N'.outsideTimes O r).Nonempty := hTr ▸ nonempty_Icc.2 (by linarith)
    have H := hl ⟨r, hne⟩
    obtain ⟨-, hSb⟩ : S₀ ⟨r, hne⟩ (A₀ ⟨r, hne⟩) = α ∧ S₀ ⟨r, hne⟩ (B₀ ⟨r, hne⟩) = β := by
      have e := H.range.symm.trans hTr
      exact (Icc_eq_Icc_iff (H.strictMono.monotoneOn (left_mem_Icc.2 H.lt.le)
        (right_mem_Icc.2 H.lt.le) H.lt.le)).1 e
    have hB1 : B₀ ⟨r, hne⟩ < 1 := lt_of_le_of_ne H.le_one fun e =>
      hβ.ne (hSb ▸ H.finish e)
    obtain ⟨ρ', π, -, hπm, hπc, hπ1, hπb, hπle, hπs⟩ := H.exit hB1
    have hb : B₀ ⟨r, hne⟩ ∈ Icc (B₀ ⟨r, hne⟩) 1 := left_mem_Icc.2 H.le_one
    obtain ⟨rfl, hπv⟩ := N.strand_injective ρ' ρ (π (B₀ ⟨r, hne⟩)) hπb.1 v
      (hT.symm ▸ right_mem_Icc.2 huv.le : v ∈ N.outsideTimes O ρ).1 (by
        rw [← (hπs _ hb).1, (H.same _ (right_mem_Icc.2 H.lt.le)).1, hSb,
          (hψs β (right_mem_Icc.2 (by linarith))).2.1, hψ])
    obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc H.le_one hπc
      (show s ∈ Icc (π (B₀ ⟨r, hne⟩)) (π 1) from ⟨hπv.symm ▸ hvs.le, hπ1.symm ▸ hs.2⟩)
    refine ⟨.inl ⟨r, hne⟩, τ, ⟨(H.nonneg.trans H.lt.le).trans hτ.1, hτ.2⟩, he ▸ hπs τ hτ,
      fun e => absurd (e ▸ hvs) (not_lt.2 ?_),
      fun e => hπm.injOn hτ (right_mem_Icc.2 H.le_one) (by rw [he, e, hπ1]), hcol.symm⟩
    exact (hT.symm ▸ right_mem_Icc.2 huv.le : v ∈ N.outsideTimes O ρ').1.1

end family

end DefectTQFT.FRS.Network

end
