/-
Smooth arcs stacked in strips into the closed curves along which flat pictures are made.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.Pictures
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingGerms

/-!
# Webs of smooth arcs

A web of a strip of levels consists of smooth arcs with upright ends which meet only at their ends,
two by two, one from above and one from below, and of free ends on the two edges.  Webs in two
strips on top of each other with the same free ends between them make a web of their union, and a
web without free ends is run through by pieces in succession, as wanted for flat pictures.

## Main definitions

* `GilmerMasbaum.IsWeb`, `GilmerMasbaum.HasWeb`: the arcs and the sets which they fill.

## Main results

* `GilmerMasbaum.HasWeb.stack`, `GilmerMasbaum.HasWeb.beside`, `GilmerMasbaum.HasWeb.image`,
  `GilmerMasbaum.HasWeb.mirror`: the operations.
* `GilmerMasbaum.HasWeb.exists_isPictureTrack`: the pieces of a web without free ends.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace GilmerMasbaum

/-- The slope of the level of a curve at its start. -/
def startSlope (γ : ℝ → ℝ × ℝ) : ℝ := deriv (fun t => (γ t).2) 0

/-- The arcs `γ`, each with its reverse `rev z`, make a web of the strip of the levels `lo` to
`hi`: they have upright ends, two arcs starting at one point are mates and leave it in opposite
directions, the arcs meet in no other way, and the arcs without mate start at the points `A` of the
lower edge and `B` of the upper one.  They cross the levels `24` and `-24` straight in the middle
only. -/
structure IsWeb (A B : Set ℝ) (lo hi : ℝ) {Z : Type} (γ : Z → ℝ → ℝ × ℝ) (rev mate : Z → Z) :
    Prop where
  /-- The arcs are smooth. -/
  contDiff : ∀ z, ContDiff ℝ ∞ (γ z)
  /-- The arcs have no stationary point. -/
  immersed : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ z) t ≠ 0
  /-- No arc is its own reverse. -/
  rev_ne : ∀ z, rev z ≠ z
  /-- Reversing twice is nothing. -/
  rev_rev : ∀ z, rev (rev z) = z
  /-- The reverse runs backwards. -/
  rev_apply : ∀ z t, γ (rev z) t = γ z (1 - t)
  /-- An arc starts upright. -/
  upright : ∀ z, ∀ᶠ t in 𝓝 (0 : ℝ), (γ z t).1 = (γ z 0).1
  /-- The mate of the mate is the arc. -/
  mate_mate : ∀ z, mate (mate z) = z
  /-- Mates start at one point. -/
  mate_apply : ∀ z, γ (mate z) 0 = γ z 0
  /-- Mates leave their start in opposite directions. -/
  turn : ∀ z, mate z ≠ z → startSlope (γ z) * startSlope (γ (mate z)) < 0
  /-- Only mates start at one point. -/
  start_eq : ∀ z z', γ z 0 = γ z' 0 → z' = z ∨ z' = mate z
  /-- The arcs meet only as reverses between their ends. -/
  eq_or_eq : ∀ z z', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ z s = γ z' t →
    (z' = z ∧ t = s) ∨ (z' = rev z ∧ t = 1 - s)
  /-- The arcs are inside the strip between their ends. -/
  inner : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, (γ z t).2 ∈ Ioo lo hi
  /-- Mates start inside the strip. -/
  start_inner : ∀ z, mate z ≠ z → (γ z 0).2 ∈ Ioo lo hi
  /-- An arc without mate starts at the free points of an edge and enters the strip. -/
  free : ∀ z, mate z = z → ((γ z 0).1 ∈ A ∧ (γ z 0).2 = lo ∧ 0 < startSlope (γ z)) ∨
    ((γ z 0).1 ∈ B ∧ (γ z 0).2 = hi ∧ startSlope (γ z) < 0)
  /-- Every free point of the lower edge is the start of an arc without mate. -/
  bottom : ∀ u ∈ A, ∃ z, mate z = z ∧ γ z 0 = (u, lo)
  /-- Every free point of the upper edge is the start of an arc without mate. -/
  top : ∀ u ∈ B, ∃ z, mate z = z ∧ γ z 0 = (u, hi)
  /-- The levels `24` and `-24` are crossed straight in the middle of an arc only. -/
  crossing : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, |(γ z t).2| = 24 → t = 1 / 2 ∧
    ∃ k : ℝ, k ≠ 0 ∧ ∀ s, γ z s = γ z t + (0, k * (s - t))

/-- The set `U` is filled by a web of finitely many arcs. -/
def HasWeb (A B : Set ℝ) (lo hi : ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∃ (Z : Type) (_ : Finite Z) (γ : Z → ℝ → ℝ × ℝ) (rev mate : Z → Z),
    IsWeb A B lo hi γ rev mate ∧ (⋃ z, γ z '' Icc 0 1) = U

/-- A curve without stationary point which starts upright has a slope of the level there. -/
theorem startSlope_ne_zero {γ : ℝ → ℝ × ℝ} (hd : DifferentiableAt ℝ γ 0)
    (hup : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = (γ 0).1) (hne : deriv γ 0 ≠ 0) : startSlope γ ≠ 0 := by
  have h1 : HasDerivAt (fun t => (γ t).1) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (γ 0).1).congr_of_eventuallyEq hup
  intro e
  refine hne (Prod.ext ?_ ?_)
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hd.hasDerivAt).unique h1
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hd.hasDerivAt).deriv.symm.trans e

namespace IsWeb

variable {A B : Set ℝ} {lo hi : ℝ} {Z : Type} {γ : Z → ℝ → ℝ × ℝ} {rev mate : Z → Z}

/-- The reverse starts where the arc ends. -/
theorem rev_zero (h : IsWeb A B lo hi γ rev mate) (z : Z) : γ (rev z) 0 = γ z 1 := by
  rw [h.rev_apply, sub_zero]

/-- The arcs lie in the strip. -/
theorem mem_Icc (h : IsWeb A B lo hi γ rev mate) (hlh : lo ≤ hi) (z : Z) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (γ z t).2 ∈ Icc lo hi := by
  have start : ∀ z, (γ z 0).2 ∈ Icc lo hi := fun z => by
    by_cases hz : mate z = z
    · rcases h.free z hz with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
      exacts [left_mem_Icc.2 hlh, right_mem_Icc.2 hlh]
    · exact Ioo_subset_Icc_self (h.start_inner z hz)
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact start z
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact h.rev_zero z ▸ start (rev z)
  · exact Ioo_subset_Icc_self (h.inner z t ⟨h0, h1⟩)

/-- The slope of the level at a start is not zero. -/
theorem slope_ne_zero (h : IsWeb A B lo hi γ rev mate) (z : Z) : startSlope (γ z) ≠ 0 :=
  startSlope_ne_zero ((h.contDiff z).differentiable (by simp) 0) (h.upright z)
    (h.immersed z 0 (left_mem_Icc.2 zero_le_one))

end IsWeb

variable {A B C A' B' : Set ℝ} {lo mid hi lo' hi' : ℝ} {U V : Set (ℝ × ℝ)}

/-! ### Operations -/

/-- Two webs, the second on top of the first, make a web. -/
theorem HasWeb.stack (h₁ : HasWeb A B lo mid U) (h₂ : HasWeb B C mid hi V) (hlo : lo < mid)
    (hhi : mid < hi) : HasWeb A C lo hi (U ∪ V) := by
  classical
  obtain ⟨Z₁, f₁, γ₁, r₁, m₁, h₁, rfl⟩ := h₁
  obtain ⟨Z₂, f₂, γ₂, r₂, m₂, h₂, rfl⟩ := h₂
  have up : ∀ z, m₁ z = z ∧ (γ₁ z 0).2 = mid →
      ∃ z', (m₂ z' = z' ∧ (γ₂ z' 0).2 = mid) ∧ γ₂ z' 0 = γ₁ z 0 := by
    rintro z ⟨hz, e⟩
    rcases h₁.free z hz with ⟨-, e', -⟩ | ⟨hB, -, -⟩
    · linarith
    · obtain ⟨z', hz', e'⟩ := h₂.bottom _ hB
      exact ⟨z', ⟨hz', by rw [e']⟩, by rw [e']; exact Prod.ext rfl e.symm⟩
  have down : ∀ z, m₂ z = z ∧ (γ₂ z 0).2 = mid →
      ∃ z', (m₁ z' = z' ∧ (γ₁ z' 0).2 = mid) ∧ γ₁ z' 0 = γ₂ z 0 := by
    rintro z ⟨hz, e⟩
    rcases h₂.free z hz with ⟨hB, -, -⟩ | ⟨-, e', -⟩
    · obtain ⟨z', hz', e'⟩ := h₁.top _ hB
      exact ⟨z', ⟨hz', by rw [e']⟩, by rw [e']; exact Prod.ext rfl e.symm⟩
    · linarith
  choose up hup hup' using up
  choose down hdown hdown' using down
  have uniq₁ : ∀ z z', m₁ z = z → γ₁ z 0 = γ₁ z' 0 → z' = z := fun z z' hz e =>
    (h₁.start_eq z z' e).elim id fun e' => e'.trans hz
  have uniq₂ : ∀ z z', m₂ z = z → γ₂ z 0 = γ₂ z' 0 → z' = z := fun z z' hz e =>
    (h₂.start_eq z z' e).elim id fun e' => e'.trans hz
  let γ : Z₁ ⊕ Z₂ → ℝ → ℝ × ℝ := Sum.elim γ₁ γ₂
  let μ : Z₁ ⊕ Z₂ → Z₁ ⊕ Z₂ := Sum.elim
    (fun z => if h : m₁ z = z ∧ (γ₁ z 0).2 = mid then .inr (up z h) else .inl (m₁ z))
    fun z => if h : m₂ z = z ∧ (γ₂ z 0).2 = mid then .inl (down z h) else .inr (m₂ z)
  have in₁ : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, (γ₁ z t).2 ∈ Icc lo mid := fun z _ => h₁.mem_Icc hlo.le z
  have in₂ : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, (γ₂ z t).2 ∈ Icc mid hi := fun z _ => h₂.mem_Icc hhi.le z
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have mid₁ : ∀ z, (γ₁ z 0).2 = mid → m₁ z = z := fun z e => by
    by_contra hz
    exact (h₁.start_inner z hz).2.ne e
  have mid₂ : ∀ z, (γ₂ z 0).2 = mid → m₂ z = z := fun z e => by
    by_contra hz
    exact (h₂.start_inner z hz).1.ne' e
  have fix₁ : ∀ z, μ (.inl z) = .inl z → m₁ z = z ∧ (γ₁ z 0).2 ≠ mid := fun z e => by
    simp only [μ, Sum.elim_inl] at e
    split at e
    · simp at e
    · exact ⟨by simpa using e, fun e' => by simp_all⟩
  have fix₂ : ∀ z, μ (.inr z) = .inr z → m₂ z = z ∧ (γ₂ z 0).2 ≠ mid := fun z e => by
    simp only [μ, Sum.elim_inr] at e
    split at e
    · simp at e
    · exact ⟨by simpa using e, fun e' => by simp_all⟩
  refine ⟨Z₁ ⊕ Z₂, inferInstance, γ, Sum.map r₁ r₂, μ, ?_, ?_⟩
  swap
  · ext p
    simp [γ]
  refine
    { contDiff := Sum.rec h₁.contDiff h₂.contDiff
      immersed := Sum.rec h₁.immersed h₂.immersed
      rev_ne := Sum.rec (fun z => by simpa using h₁.rev_ne z) fun z => by simpa using h₂.rev_ne z
      rev_rev := Sum.rec (fun z => by simp [h₁.rev_rev]) fun z => by simp [h₂.rev_rev]
      rev_apply := Sum.rec h₁.rev_apply h₂.rev_apply
      upright := Sum.rec h₁.upright h₂.upright
      mate_mate := ?_, mate_apply := ?_, turn := ?_, start_eq := ?_, eq_or_eq := ?_
      inner := ?_, start_inner := ?_, free := ?_, bottom := ?_, top := ?_
      crossing := Sum.rec h₁.crossing h₂.crossing }
  · rintro (z | z) <;> simp only [μ, Sum.elim_inl, Sum.elim_inr] <;> split
    · rename_i h
      rw [Sum.elim_inr, dif_pos (hup z h)]
      refine congrArg _ (uniq₁ z _ h.1 ?_)
      rw [hdown', hup']
    · rename_i h
      rw [Sum.elim_inl, dif_neg, h₁.mate_mate]
      rw [h₁.mate_mate, h₁.mate_apply]
      exact fun hh => h ⟨hh.1.symm, hh.2⟩
    · rename_i h
      rw [Sum.elim_inl, dif_pos (hdown z h)]
      refine congrArg _ (uniq₂ z _ h.1 ?_)
      rw [hup', hdown']
    · rename_i h
      rw [Sum.elim_inr, dif_neg, h₂.mate_mate]
      rw [h₂.mate_mate, h₂.mate_apply]
      exact fun hh => h ⟨hh.1.symm, hh.2⟩
  · rintro (z | z) <;> simp only [μ, γ, Sum.elim_inl, Sum.elim_inr] <;> split
    exacts [hup' _ _, h₁.mate_apply _, hdown' _ _, h₂.mate_apply _]
  · rintro (z | z) hz <;> simp only [μ, γ, Sum.elim_inl, Sum.elim_inr] at hz ⊢ <;> split at hz
    · rename_i h
      rw [dif_pos h]
      obtain ⟨-, e, -⟩ | ⟨-, -, hs⟩ := h₁.free z h.1
      · linarith [h.2]
      obtain ⟨-, -, hs'⟩ | ⟨-, e', -⟩ := h₂.free _ (hup z h).1
      · exact mul_neg_of_neg_of_pos hs hs'
      · linarith [(hup z h).2]
    · rename_i h
      rw [dif_neg h]
      exact h₁.turn z fun e => hz (congrArg _ e)
    · rename_i h
      rw [dif_pos h]
      obtain ⟨-, -, hs⟩ | ⟨-, e, -⟩ := h₂.free z h.1
      swap
      · linarith [h.2]
      obtain ⟨-, e', -⟩ | ⟨-, -, hs'⟩ := h₁.free _ (hdown z h).1
      · linarith [(hdown z h).2]
      · exact mul_neg_of_pos_of_neg hs hs'
    · rename_i h
      rw [dif_neg h]
      exact h₂.turn z fun e => hz (congrArg _ e)
  · rintro (z | z) (z' | z') e <;> simp only [γ, Sum.elim_inl, Sum.elim_inr] at e <;>
      simp only [μ, Sum.elim_inl, Sum.elim_inr]
    · rcases h₁.start_eq z z' e with rfl | rfl
      · exact .inl rfl
      · split
        · rename_i h; exact .inl (congrArg _ h.1)
        · exact .inr rfl
    · have e₂ := congrArg Prod.snd e
      have hm : (γ₁ z 0).2 = mid :=
        le_antisymm (in₁ z 0 h0).2 (e₂ ▸ (in₂ z' 0 h0).1)
      have h : m₁ z = z ∧ (γ₁ z 0).2 = mid := ⟨mid₁ z hm, hm⟩
      rw [dif_pos h]
      exact .inr (congrArg _ (uniq₂ _ _ (hup z h).1 ((hup' z h).trans e)))
    · have e₂ := congrArg Prod.snd e
      have hm : (γ₂ z 0).2 = mid :=
        le_antisymm (e₂.symm ▸ (in₁ z' 0 h0).2) (in₂ z 0 h0).1
      have h : m₂ z = z ∧ (γ₂ z 0).2 = mid := ⟨mid₂ z hm, hm⟩
      rw [dif_pos h]
      exact .inr (congrArg _ (uniq₁ _ _ (hdown z h).1 ((hdown' z h).trans e)))
    · rcases h₂.start_eq z z' e with rfl | rfl
      · exact .inl rfl
      · split
        · rename_i h; exact .inl (congrArg _ h.1)
        · exact .inr rfl
  · rintro (z | z) (z' | z') s hs t ht e <;> simp only [γ, Sum.elim_inl, Sum.elim_inr] at e
    · simpa using h₁.eq_or_eq z z' s hs t ht e
    · exfalso
      have := (h₁.inner z s hs).2; have := (in₂ z' t ht).1; have := congrArg Prod.snd e
      linarith
    · exfalso
      have := (h₂.inner z s hs).1; have := (in₁ z' t ht).2; have := congrArg Prod.snd e
      linarith
    · simpa using h₂.eq_or_eq z z' s hs t ht e
  · rintro (z | z) t ht
    · exact ⟨(h₁.inner z t ht).1, (h₁.inner z t ht).2.trans hhi⟩
    · exact ⟨hlo.trans (h₂.inner z t ht).1, (h₂.inner z t ht).2⟩
  · rintro (z | z) hz <;> simp only [μ, γ, Sum.elim_inl, Sum.elim_inr] at hz ⊢ <;> split at hz
    · rename_i h; rw [h.2]; exact ⟨hlo, hhi⟩
    · have := h₁.start_inner z fun e => hz (congrArg _ e)
      exact ⟨this.1, this.2.trans hhi⟩
    · rename_i h; rw [h.2]; exact ⟨hlo, hhi⟩
    · have := h₂.start_inner z fun e => hz (congrArg _ e)
      exact ⟨hlo.trans this.1, this.2⟩
  · rintro (z | z) hz
    · obtain ⟨hz, hm⟩ := fix₁ z hz
      exact (h₁.free z hz).imp id fun ⟨_, e, _⟩ => absurd e hm
    · obtain ⟨hz, hm⟩ := fix₂ z hz
      exact (h₂.free z hz).imp (fun ⟨_, e, _⟩ => absurd e hm) id
  · intro u hu
    obtain ⟨z, hz, e⟩ := h₁.bottom u hu
    refine ⟨.inl z, ?_, e⟩
    simp only [μ, Sum.elim_inl]
    rw [dif_neg, hz]
    rw [e]
    exact fun h => hlo.ne h.2
  · intro u hu
    obtain ⟨z, hz, e⟩ := h₂.top u hu
    refine ⟨.inr z, ?_, e⟩
    simp only [μ, Sum.elim_inr]
    rw [dif_neg, hz]
    rw [e]
    exact fun h => hhi.ne' h.2

/-- Two disjoint webs of one strip make a web. -/
theorem HasWeb.beside (h₁ : HasWeb A B lo hi U) (h₂ : HasWeb A' B' lo hi V) (hd : Disjoint U V) :
    HasWeb (A ∪ A') (B ∪ B') lo hi (U ∪ V) := by
  obtain ⟨Z₁, f₁, γ₁, r₁, m₁, h₁, rfl⟩ := h₁
  obtain ⟨Z₂, f₂, γ₂, r₂, m₂, h₂, rfl⟩ := h₂
  have hne : ∀ z z' s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → γ₁ z s ≠ γ₂ z' t :=
    fun z z' s t hs ht e => Set.disjoint_left.1 hd (mem_iUnion.2 ⟨z, s, hs, rfl⟩)
      (mem_iUnion.2 ⟨z', t, ht, e.symm⟩)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨Z₁ ⊕ Z₂, inferInstance, Sum.elim γ₁ γ₂, Sum.map r₁ r₂, Sum.map m₁ m₂, ?_, ?_⟩
  swap
  · ext p
    simp
  refine
    { contDiff := Sum.rec h₁.contDiff h₂.contDiff
      immersed := Sum.rec h₁.immersed h₂.immersed
      rev_ne := Sum.rec (fun z => by simpa using h₁.rev_ne z) fun z => by simpa using h₂.rev_ne z
      rev_rev := Sum.rec (fun z => by simp [h₁.rev_rev]) fun z => by simp [h₂.rev_rev]
      rev_apply := Sum.rec h₁.rev_apply h₂.rev_apply
      upright := Sum.rec h₁.upright h₂.upright
      mate_mate := Sum.rec (fun z => by simp [h₁.mate_mate]) fun z => by simp [h₂.mate_mate]
      mate_apply := Sum.rec h₁.mate_apply h₂.mate_apply
      turn := Sum.rec (fun z hz => h₁.turn z (by simpa using hz))
        fun z hz => h₂.turn z (by simpa using hz)
      start_eq := ?_, eq_or_eq := ?_
      inner := Sum.rec h₁.inner h₂.inner
      start_inner := Sum.rec (fun z hz => h₁.start_inner z (by simpa using hz))
        fun z hz => h₂.start_inner z (by simpa using hz)
      free := ?_, bottom := ?_, top := ?_
      crossing := Sum.rec h₁.crossing h₂.crossing }
  · rintro (z | z) (z' | z') e
    · simpa using h₁.start_eq z z' e
    · exact absurd e (hne z z' 0 0 h0 h0)
    · exact absurd e.symm (hne z' z 0 0 h0 h0)
    · simpa using h₂.start_eq z z' e
  · rintro (z | z) (z' | z') s hs t ht e
    · simpa using h₁.eq_or_eq z z' s hs t ht e
    · exact absurd e (hne z z' s t (Ioo_subset_Icc_self hs) ht)
    · exact absurd e.symm (hne z' z t s ht (Ioo_subset_Icc_self hs))
    · simpa using h₂.eq_or_eq z z' s hs t ht e
  · rintro (z | z) hz
    · exact (h₁.free z (by simpa using hz)).imp (fun h => ⟨.inl h.1, h.2⟩)
        fun h => ⟨.inl h.1, h.2⟩
    · exact (h₂.free z (by simpa using hz)).imp (fun h => ⟨.inr h.1, h.2⟩)
        fun h => ⟨.inr h.1, h.2⟩
  · rintro u (hu | hu)
    · obtain ⟨z, hz, e⟩ := h₁.bottom u hu; exact ⟨.inl z, congrArg _ hz, e⟩
    · obtain ⟨z, hz, e⟩ := h₂.bottom u hu; exact ⟨.inr z, congrArg _ hz, e⟩
  · rintro u (hu | hu)
    · obtain ⟨z, hz, e⟩ := h₁.top u hu; exact ⟨.inl z, congrArg _ hz, e⟩
    · obtain ⟨z, hz, e⟩ := h₂.top u hu; exact ⟨.inr z, congrArg _ hz, e⟩

/-- A change of the two coordinates carries webs to webs if it carries the edges to edges. -/
theorem HasWeb.map (h : HasWeb A B lo hi U) {α β : ℝ} {ψ : ℝ → ℝ} (hα : α ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ v, deriv ψ v ≠ 0) (hψi : Injective ψ)
    (hin : ∀ v ∈ Ioo lo hi, ψ v ∈ Ioo lo' hi')
    (hA : ∀ u ∈ A, (α * u + β ∈ A' ∧ ψ lo = lo' ∧ 0 < deriv ψ lo) ∨
      (α * u + β ∈ B' ∧ ψ lo = hi' ∧ deriv ψ lo < 0))
    (hB : ∀ u ∈ B, (α * u + β ∈ A' ∧ ψ hi = lo' ∧ deriv ψ hi < 0) ∨
      (α * u + β ∈ B' ∧ ψ hi = hi' ∧ 0 < deriv ψ hi))
    (hA' : ∀ u ∈ A', (∃ u' ∈ A, α * u' + β = u ∧ ψ lo = lo') ∨
      ∃ u' ∈ B, α * u' + β = u ∧ ψ hi = lo')
    (hB' : ∀ u ∈ B', (∃ u' ∈ A, α * u' + β = u ∧ ψ lo = hi') ∨
      ∃ u' ∈ B, α * u' + β = u ∧ ψ hi = hi')
    (hcross : ∀ v ∈ Icc lo hi, |ψ v| = 24 →
      |v| = 24 ∧ ∃ k : ℝ, k ≠ 0 ∧ ∀ w, ψ w = ψ v + k * (w - v)) (hlh : lo ≤ hi) :
    HasWeb A' B' lo' hi' ((fun p : ℝ × ℝ => (α * p.1 + β, ψ p.2)) '' U) := by
  obtain ⟨Z, f, γ, r, m, h, rfl⟩ := h
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (α * p.1 + β, ψ p.2)
  have hFi : Injective F := fun p q e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (mul_left_cancel₀ hα (add_right_cancel e₁)) (hψi e₂)
  have hFs : ContDiff ℝ ∞ F :=
    ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk (hψ.comp contDiff_snd)
  have hder : ∀ z t, HasDerivAt (fun s => F (γ z s))
      (α * (deriv (γ z) t).1, deriv ψ (γ z t).2 * (deriv (γ z) t).2) t := fun z t => by
    have hg := ((h.contDiff z).differentiable (by simp) t).hasDerivAt
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg).const_mul α
      |>.add_const β).prodMk ((((hψ.differentiable (by simp)) _).hasDerivAt).comp t
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg))
  have hslope : ∀ z, startSlope (fun s => F (γ z s)) =
      deriv ψ (γ z 0).2 * startSlope (γ z) := fun z => by
    have hg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((h.contDiff z).differentiable (by simp) 0).hasDerivAt
    exact (((hψ.differentiable (by simp)) _).hasDerivAt.comp (0 : ℝ) hg).deriv.trans
      (congrArg _ hg.deriv.symm)
  refine ⟨Z, f, fun z t => F (γ z t), r, m, ?_, ?_⟩
  swap
  · simp only [image_iUnion, image_image]
  refine
    { contDiff := fun z => hFs.comp (h.contDiff z)
      immersed := fun z t ht e => h.immersed z t ht ?_
      rev_ne := h.rev_ne
      rev_rev := h.rev_rev
      rev_apply := fun z t => congrArg F (h.rev_apply z t)
      upright := fun z => (h.upright z).mono fun t e => by simp [F, e]
      mate_mate := h.mate_mate
      mate_apply := fun z => congrArg F (h.mate_apply z)
      turn := fun z hz => ?_
      start_eq := fun z z' e => h.start_eq z z' (hFi e)
      eq_or_eq := fun z z' s hs t ht e => h.eq_or_eq z z' s hs t ht (hFi e)
      inner := fun z t ht => hin _ (h.inner z t ht)
      start_inner := fun z hz => hin _ (h.start_inner z hz)
      free := fun z hz => ?_, bottom := fun u hu => ?_, top := fun u hu => ?_
      crossing := fun z t ht e => ?_ }
  · rw [(hder z t).deriv, Prod.ext_iff] at e
    simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hα, hd, false_or] at e
    exact Prod.ext e.1 e.2
  · rw [hslope, hslope, h.mate_apply, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.2 (hd _)) (h.turn z hz)
  · simp only [hslope]
    rcases h.free z hz with ⟨hu, e, hs⟩ | ⟨hu, e, hs⟩ <;> simp only [F, e]
    · exact (hA _ hu).imp (fun k => ⟨k.1, k.2.1, mul_pos k.2.2 hs⟩)
        fun k => ⟨k.1, k.2.1, mul_neg_of_neg_of_pos k.2.2 hs⟩
    · exact (hB _ hu).imp (fun k => ⟨k.1, k.2.1, mul_pos_of_neg_of_neg k.2.2 hs⟩)
        fun k => ⟨k.1, k.2.1, mul_neg_of_pos_of_neg k.2.2 hs⟩
  · rcases hA' u hu with ⟨u', hu', rfl, e⟩ | ⟨u', hu', rfl, e⟩
    · obtain ⟨z, hz, e'⟩ := h.bottom u' hu'
      exact ⟨z, hz, by simp [F, e', e]⟩
    · obtain ⟨z, hz, e'⟩ := h.top u' hu'
      exact ⟨z, hz, by simp [F, e', e]⟩
  · rcases hB' u hu with ⟨u', hu', rfl, e⟩ | ⟨u', hu', rfl, e⟩
    · obtain ⟨z, hz, e'⟩ := h.bottom u' hu'
      exact ⟨z, hz, by simp [F, e', e]⟩
    · obtain ⟨z, hz, e'⟩ := h.top u' hu'
      exact ⟨z, hz, by simp [F, e', e]⟩
  · obtain ⟨e', k, hk, hk'⟩ := hcross _ (h.mem_Icc hlh z ht) e
    obtain ⟨rfl, l, hl, hl'⟩ := h.crossing z t ht e'
    refine ⟨rfl, k * l, mul_ne_zero hk hl, fun s => ?_⟩
    have e₁ : (γ z s).1 = (γ z (1 / 2)).1 := by rw [hl' s]; simp
    have e₂ : (γ z s).2 - (γ z (1 / 2)).2 = l * (s - 1 / 2) := by rw [hl' s]; simp
    refine Prod.ext (by simp [F, e₁]) ?_
    simp only [F, Prod.snd_add]
    rw [hk' (γ z s).2, e₂]
    ring

/-- An increasing change of the levels and an affine one of the places carry a web to a web. -/
theorem HasWeb.image (h : HasWeb A B lo hi U) (hlh : lo ≤ hi) {α β : ℝ} {ψ : ℝ → ℝ} (hα : α ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ v, 0 < deriv ψ v) (hlo : ψ lo = lo') (hhi : ψ hi = hi')
    (hfar : ∀ v ∈ Icc lo' hi', |v| ≠ 24) :
    HasWeb ((fun u => α * u + β) '' A) ((fun u => α * u + β) '' B) lo' hi'
      ((fun p : ℝ × ℝ => (α * p.1 + β, ψ p.2)) '' U) := by
  have hm := strictMono_of_deriv_pos hd
  subst hlo hhi
  refine h.map hα hψ (fun v => (hd v).ne') hm.injective (fun v hv => ⟨hm hv.1, hm hv.2⟩)
    (fun u hu => .inl ⟨mem_image_of_mem _ hu, rfl, hd _⟩)
    (fun u hu => .inr ⟨mem_image_of_mem _ hu, rfl, hd _⟩) ?_ ?_
    (fun v hv e => absurd e (hfar _ ⟨hm.monotone hv.1, hm.monotone hv.2⟩)) hlh
  · rintro _ ⟨u, hu, rfl⟩; exact .inl ⟨u, hu, rfl, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩; exact .inr ⟨u, hu, rfl, rfl⟩

/-- A web turned upside down is a web. -/
theorem HasWeb.mirror (h : HasWeb A B lo hi U) (hlh : lo ≤ hi) (Y : ℝ)
    (hcross : ∀ v ∈ Icc lo hi, |Y - v| = 24 → |v| = 24) :
    HasWeb B A (Y - hi) (Y - lo) (Canon.BHMVPlanar.mirror Y '' U) := by
  have hd : ∀ v : ℝ, deriv (fun x => Y - x) v = -1 := fun v => by simp
  have e : Canon.BHMVPlanar.mirror Y = fun p : ℝ × ℝ => (1 * p.1 + 0, Y - p.2) :=
    funext fun p => by simp [Canon.BHMVPlanar.mirror]
  rw [e]
  refine h.map one_ne_zero (contDiff_const.sub contDiff_id) (fun v => by simp)
    (fun a b e => by simpa using e) (fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩)
    (fun u hu => .inr ⟨by simpa using hu, rfl, by simp⟩)
    (fun u hu => .inl ⟨by simpa using hu, rfl, by simp⟩)
    (fun u hu => .inr ⟨u, hu, by simp, rfl⟩) (fun u hu => .inl ⟨u, hu, by simp, rfl⟩)
    (fun v hv e => ⟨hcross v hv e, -1, by norm_num, fun w => by ring⟩) hlh

/-! ### Pieces in succession -/

/-- Arcs in pairs of reverses, whose starts are paired too, can be directed so that each is
followed by one at its end. -/
theorem exists_directions {Z : Type*} [Finite Z] {rev mate : Z → Z} (hr : Involutive rev)
    (hm : Involutive mate) (hr' : ∀ z, rev z ≠ z) (hm' : ∀ z, mate z ≠ z) :
    ∃ O : Set Z, (∀ z, z ∈ O ↔ rev z ∉ O) ∧ ∀ z ∈ O, mate (rev z) ∈ O ∧ mate z ∉ O := by
  classical
  set r : Equiv.Perm Z := hr.toPerm rev with hr₀
  set p : Equiv.Perm Z := hm.toPerm mate * r with hp₀
  have pr : ∀ z, p z = mate (rev z) := fun z => rfl
  have hconj : r * p * r⁻¹ = p⁻¹ := by
    ext z
    simp only [hp₀, hr₀, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def,
      Involutive.toPerm_symm, Involutive.coe_toPerm]
    rw [hr z]
  have hpow : ∀ (j : ℤ) z, rev ((p ^ j) z) = (p ^ (-j)) (rev z) := fun j z => by
    have := congrArg (fun q : Equiv.Perm Z => q (r z)) (conj_zpow (a := r) (b := p) (i := j))
    rw [hconj, inv_zpow'] at this
    simpa [hr₀, hr z] using this.symm
  have hcyc : ∀ z, ¬p.SameCycle z (rev z) := by
    rintro z ⟨i, hi⟩
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Int.even_or_odd i
    · refine hr' ((p ^ j) z) ?_
      rw [hpow, ← hi, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    · refine hm' (rev ((p ^ j) z)) ?_
      rw [← pr, hpow, ← hi, ← Equiv.Perm.mul_apply (p ^ (-j)), ← zpow_add,
        show -j + (2 * j + 1) = 1 + j by ring, zpow_add, zpow_one]
      rfl
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Z
  set O : Set Z := {z | ∃ w, p.SameCycle z w ∧
    ∀ u, p.SameCycle z u ∨ p.SameCycle (rev z) u → e w ≤ e u} with hO
  have hclosed : ∀ z z', p.SameCycle z z' → z ∈ O → z' ∈ O := by
    rintro z z' ⟨i, rfl⟩ ⟨w, hw, hmin⟩
    have hzz : p.SameCycle z ((p ^ i) z) := ⟨i, rfl⟩
    have hrr : p.SameCycle (rev z) (rev ((p ^ i) z)) := ⟨-i, (hpow i z).symm⟩
    exact ⟨w, hzz.symm.trans hw, fun u hu => hmin u (hu.imp hzz.trans hrr.trans)⟩
  have hiff : ∀ z, z ∈ O ↔ rev z ∉ O := fun z => by
    refine ⟨fun ⟨w, hw, hmin⟩ ⟨w', hw', hmin'⟩ => hcyc z ?_, fun h => ?_⟩
    · rw [hr z] at hmin'
      obtain rfl : w = w' := e.injective
        (le_antisymm (hmin w' (.inr hw')) (hmin' w (.inr hw)))
      exact hw.trans hw'.symm
    · obtain ⟨w, hw, hmin⟩ := Set.exists_min_image
        {u | p.SameCycle z u ∨ p.SameCycle (rev z) u} e (toFinite _) ⟨z, .inl (.refl _ _)⟩
      rcases hw with hw | hw
      · exact ⟨w, hw, hmin⟩
      · exact absurd ⟨w, hw, fun u hu => hmin u (by rw [hr z] at hu; exact hu.symm)⟩ h
  refine ⟨O, hiff, fun z hz => ⟨hclosed z _ ⟨1, rfl⟩ hz, fun hc => ?_⟩⟩
  have hw : rev (mate z) ∈ O := hclosed z _ (by
    refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
    show mate (rev (rev (mate z))) = z
    rw [hr (mate z), hm z]) hz
  exact (hiff _).1 hc hw

/-- **Pieces of a web without free ends**: the part of it in the strip of a picture is a track of
pieces. -/
theorem HasWeb.exists_isPictureTrack (h : HasWeb ∅ ∅ lo hi U) {m n : ℕ} {S : Set (ℝ × ℝ)}
    (hS : U ∩ pictureRegion = S) (hover : ∀ z ∈ S, |z.1 - 3| < 3 / 2)
    (hbelow : S ∩ {p | p.2 ≤ -21} = strandLines m (Icc (-24) (-21)))
    (habove : S ∩ {p | 21 ≤ p.2} = strandLines n (Icc 21 24)) :
    ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (δ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack m n S succ δ := by
  classical
  obtain ⟨Z, fZ, γ, r, μ, h, rfl⟩ := h
  have hμ : ∀ z, μ z ≠ z := fun z e => by simpa using h.free z e
  obtain ⟨O, hO, hsucc⟩ := exists_directions h.rev_rev h.mate_mate h.rev_ne hμ
  -- the direction in which an arc leaves its start, and the inverse of its level there
  let σ : Z → ℝ := fun z => if 0 < startSlope (γ z) then 1 else -1
  have hσ : ∀ z, 0 < σ z * startSlope (γ z) ∧ σ z * σ z = 1 := fun z => by
    simp only [σ]
    split_ifs with hz
    · exact ⟨by linarith, by norm_num⟩
    · exact ⟨by linarith [lt_of_le_of_ne (not_lt.1 hz) (h.slope_ne_zero z)], by norm_num⟩
  have hσμ : ∀ z, σ (μ z) = -σ z := fun z => by
    have ht := h.turn z (hμ z)
    rcases lt_or_gt_of_ne (h.slope_ne_zero z) with k | k
    · have k' : 0 < startSlope (γ (μ z)) := pos_of_mul_neg_right ht k.le
      simp [σ, k.not_gt, k']
    · have k' : startSlope (γ (μ z)) < 0 := neg_of_mul_neg_right ht k.le
      simp [σ, k, k'.not_gt]
  have hinv : ∀ z, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ g 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0 : ℝ), γ z (g y) = ((γ z 0).1, (γ z 0).2 + σ z * y) := fun z => by
    set f : ℝ → ℝ := fun t => σ z * ((γ z t).2 - (γ z 0).2)
    have hf : ContDiff ℝ ∞ f := contDiff_const.mul ((h.contDiff z).snd.sub contDiff_const)
    have hd : HasDerivAt f (σ z * startSlope (γ z)) 0 :=
      ((((h.contDiff z).snd.differentiable (by simp)) 0).hasDerivAt.sub_const _).const_mul _
    obtain ⟨F, hF, hF', hFf⟩ := Canon.exists_increasing_of_germ
      (Eventually.of_forall fun _ => hf.contDiffAt) (by rw [hd.deriv]; exact (hσ z).1)
    obtain ⟨g, hg, hg', hg0, -, hgF⟩ := Canon.exists_increasing_inverse hF hF' 0
    have hF0 : F 0 = 0 := by rw [hFf.self_of_nhds]; simp [f]
    rw [hF0] at hg0 hgF
    refine ⟨g, hg, hg', hg0, ?_⟩
    have ht : Tendsto g (𝓝 0) (𝓝 0) := by
      have := hg.continuous.tendsto 0
      rwa [hg0] at this
    filter_upwards [hgF, ht.eventually hFf, ht.eventually (h.upright z)] with y e₁ e₂ e₃
    refine Prod.ext e₃ ?_
    have e : σ z * ((γ z (g y)).2 - (γ z 0).2) = y := e₂.symm.trans e₁
    linear_combination σ z * e - ((γ z (g y)).2 - (γ z 0).2) * (hσ z).2
  choose g hg hg' hg0 hgerm using hinv
  -- one speed for all ends
  obtain ⟨κ, hκ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun z => (hgerm z).and
      (((hg z).continuous.tendsto 0).eventually (gt_mem_nhds
        (show g z 0 < 9 / 20 by rw [hg0]; norm_num))))
  have hκu : ∀ u, |u| ≤ 2 / 5 → dist (κ * u) 0 < κ := fun u hu => by
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
    nlinarith
  have hline : ∀ z u, |u| ≤ 2 / 5 →
      γ z (g z (κ * u)) = ((γ z 0).1, (γ z 0).2 + σ z * (κ * u)) := fun z u hu =>
    (hball (hκu u hu) z).1
  -- the changes of parameter
  have hpar : ∀ z, ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ t, 0 < deriv H t) ∧ H 0 = 0 ∧ H 1 = 1 ∧
      (∀ t, |t| ≤ 2 / 5 → H t = g z (κ * t)) ∧
      (∀ t, |1 - t| ≤ 2 / 5 → H t = 1 - g (r z) (κ * (1 - t))) ∧
      ∀ t ∈ Icc (9 / 20 : ℝ) (11 / 20), H t = t := fun z => by
    have d0 : ∀ t, HasDerivAt (fun t => g z (κ * t)) (deriv (g z) (κ * t) * κ) t := fun t => by
      exact ((hg z).differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul κ |>.congr_deriv (mul_one κ))
    have d1 : ∀ t, HasDerivAt (fun t => 1 - g (r z) (κ * (1 - t)))
        (deriv (g (r z)) (κ * (1 - t)) * κ) t := fun t => by
      have := (((hg (r z)).differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_sub 1).const_mul κ)).const_sub 1
      exact this.congr_deriv (by simp)
    obtain ⟨H₁, hH₁, hH₁', e₀, em⟩ := Real.exists_increasing_join (p := -2) (q := 2) (p' := 0)
      (q' := 1) (a₀ := -(2 / 5)) (a := 2 / 5) (b := 9 / 20) (b₀ := 11 / 20)
      (f := fun t => g z (κ * t)) (g := fun t => t)
      ((hg z).comp (contDiff_const.mul contDiff_id)).contDiffOn
      (fun t _ => by rw [(d0 t).deriv]; exact mul_pos (hg' z _) hκ) contDiffOn_id
      (fun t _ => by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (hball (hκu _ (by norm_num)) z).2
    obtain ⟨H, hH, hH', e₁, e₂⟩ := Real.exists_increasing_join (p := -2) (q := 2) (p' := -2)
      (q' := 2) (a₀ := -(2 / 5)) (a := 11 / 20) (b := 3 / 5) (b₀ := 7 / 5) (f := H₁)
      (g := fun t => 1 - g (r z) (κ * (1 - t))) hH₁.contDiffOn (fun t _ => hH₁' t)
      (contDiff_const.sub ((hg (r z)).comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))).contDiffOn
      (fun t _ => by rw [(d1 t).deriv]; exact mul_pos (hg' (r z) _) hκ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by
        rw [em _ ⟨by norm_num, le_rfl⟩]
        have := (hball (hκu (2 / 5) (by norm_num)) (r z)).2
        norm_num at this ⊢
        linarith)
    have z0 : ∀ t, |t| ≤ 2 / 5 → H t = g z (κ * t) := fun t ht => by
      obtain ⟨t₁, t₂⟩ := abs_le.1 ht
      rw [e₁ t ⟨t₁, by linarith⟩, e₀ t ⟨t₁, t₂⟩]
    have z1 : ∀ t, |1 - t| ≤ 2 / 5 → H t = 1 - g (r z) (κ * (1 - t)) := fun t ht => by
      obtain ⟨t₁, t₂⟩ := abs_le.1 ht
      exact e₂ t ⟨by linarith, by linarith⟩
    refine ⟨H, hH, hH', ?_, ?_, z0, z1, fun t ht => ?_⟩
    · rw [z0 0 (by norm_num), mul_zero, hg0]
    · rw [z1 1 (by norm_num), sub_self, mul_zero, hg0, sub_zero]
    · rw [e₁ t ⟨by linarith [ht.1], ht.2⟩, em t ht]
  choose H hH hH' hH0 hH1 hHstart hHend hHmid using hpar
  have hmono : ∀ z, StrictMono (H z) := fun z => strictMono_of_deriv_pos (hH' z)
  have hIcc : ∀ z, H z '' Icc 0 1 = Icc 0 1 := fun z => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hH0 z ▸ (hmono z).monotone ht.1, hH1 z ▸ (hmono z).monotone ht.2⟩
    · have := intermediate_value_Icc zero_le_one (hH z).continuous.continuousOn
      rwa [hH0, hH1] at this
  have hmem : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, H z t ∈ Icc (0 : ℝ) 1 := fun z t ht =>
    hIcc z ▸ mem_image_of_mem _ ht
  let step : O → O := fun z => ⟨μ (r z.1), (hsucc z.1 z.2).1⟩
  have hstep : Bijective step := Finite.injective_iff_bijective.1 fun z z' e => Subtype.ext (by
    have := congrArg μ (congrArg Subtype.val e)
    simp only [step, h.mate_mate] at this
    simpa [h.rev_rev] using congrArg r this)
  refine ⟨O, inferInstance, Equiv.ofBijective step hstep, fun z t => γ z.1 (H z.1 t), ?_⟩
  have hcross : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, |(γ z (H z t)).2| = 24 → t = 1 / 2 := fun z t ht e =>
    (hmono z).injective ((h.crossing z _ (hmem z t ht) e).1.trans
      (hHmid z _ (by norm_num)).symm)
  refine
    { smooth := fun z => ((h.contDiff z.1).comp (hH z.1)).contDiffOn
      next := fun z τ hτ => ?_, immersed := fun z t ht => ?_, injective := ?_, inter_eq := ?_
      over_interval := hover, below := hbelow, above := habove
      crossing := fun z t ht e => ?_
      once := fun z s hs t ht e e' => (hcross z.1 s hs e).trans (hcross z.1 t ht e').symm }
  · obtain ⟨z, hz⟩ := z
    have hsucc' : (Equiv.ofBijective step hstep ⟨z, hz⟩).1 = μ (r z) := rfl
    rw [hsucc', hHend z _ (by rw [show 1 - (1 + τ) = -τ by ring, abs_neg]; linarith),
      ← h.rev_apply, show 1 - (1 + τ) = -τ by ring, hline (r z) (-τ) (by rw [abs_neg]; linarith),
      hHstart _ τ (by linarith), hline (μ (r z)) τ (by linarith), h.mate_apply, hσμ]
    ring_nf
  · have hd := ((h.contDiff z.1).differentiable (by simp) _).hasDerivAt.scomp t
      ((hH z.1).differentiable (by simp) t).hasDerivAt
    rw [show deriv (fun t => γ z.1 (H z.1 t)) t = _ from hd.deriv]
    exact smul_ne_zero (hH' z.1 t).ne' (h.immersed _ _ (hmem _ _ (Ico_subset_Icc_self ht)))
  · rintro ⟨z, hz⟩ ⟨z', hz'⟩ s hs t ht e
    have hlt : ∀ w, ∀ t ∈ Ico (0 : ℝ) 1, H w t ∈ Ico (0 : ℝ) 1 := fun w t ht =>
      ⟨(hmem w t (Ico_subset_Icc_self ht)).1, hH1 w ▸ hmono w ht.2⟩
    have pos : ∀ {z z' : Z} {s t : ℝ}, z ∈ O → z' ∈ O → s ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        γ z s = γ z' t → z' = z ∧ t = s := fun {z z' s t} hz hz' hs ht e =>
      (h.eq_or_eq z z' s hs t ht e).resolve_right fun k => (hO z).1 hz (k.1 ▸ hz')
    obtain ⟨s0, s1⟩ := hlt z s hs
    obtain ⟨t0, t1⟩ := hlt z' t ht
    have : z' = z ∧ H z' t = H z s := by
      rcases eq_or_lt_of_le s0 with k | k
      swap
      · exact pos hz hz' ⟨k, s1⟩ ⟨t0, t1.le⟩ e
      rcases eq_or_lt_of_le t0 with k' | k'
      swap
      · exact (pos hz' hz ⟨k', t1⟩ ⟨s0, s1.le⟩ e.symm).imp Eq.symm Eq.symm
      simp only [← k, ← k'] at e
      exact ⟨(h.start_eq z z' e).resolve_right fun k'' => (hsucc z hz).2 (k'' ▸ hz'),
        k'.symm.trans k⟩
    obtain ⟨rfl, e'⟩ := this
    exact ⟨rfl, ((hmono z').injective e').symm⟩
  · rw [← hS]
    refine congrArg (· ∩ pictureRegion) (subset_antisymm ?_ ?_)
    · refine iUnion_subset fun z => ?_
      rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨z.1, _, hmem _ t ht, rfl⟩
    · refine iUnion_subset fun z => ?_
      rintro _ ⟨t, ht, rfl⟩
      have cover : ∀ w (hw : w ∈ O), ∀ u ∈ Icc (0 : ℝ) 1,
          γ w u ∈ ⋃ q : O, (fun s => γ q.1 (H q.1 s)) '' Icc 0 1 := fun w hw u hu => by
        rw [← hIcc w] at hu
        obtain ⟨s, hs, rfl⟩ := hu
        exact mem_iUnion.2 ⟨⟨w, hw⟩, s, hs, rfl⟩
      by_cases hz : z ∈ O
      · exact cover z hz t ht
      · have hr : r z ∈ O := by_contra fun k => hz ((hO z).2 k)
        have := cover (r z) hr (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rwa [h.rev_apply, sub_sub_cancel] at this
  · have ht' := hcross z.1 t ht e
    subst ht'
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have e' : H z.1 (1 / 2) = 1 / 2 := hHmid _ _ (by norm_num)
    simp only [e'] at e ⊢
    obtain ⟨-, k, hk, hk'⟩ := h.crossing z.1 _ (by norm_num) e
    refine ⟨k, hk, ?_⟩
    filter_upwards [Icc_mem_nhds (show (9 / 20 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 11 / 20 by norm_num)] with s hs
    rw [hHmid _ _ hs, hk' s]

end GilmerMasbaum

end
