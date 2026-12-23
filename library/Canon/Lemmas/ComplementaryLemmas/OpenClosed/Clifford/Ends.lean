/-
The run of the boundary of an open-closed surface from one open string to the next one.
-/
import Canon.Lemmas.OpenClosedTFT.AnnulusStrip
import Canon.Lemmas.OpenClosedTFT.LabelSum

/-!
# The run of the boundary from string to string

The boundary of an open-closed surface leaves an open string, runs along a boundary-sector curve and
enters the next open string. An incoming string runs along the boundary, an outgoing one against
it. So this gives a permutation of the enumerated open strings.

## Main definitions and results

* `ComplementaryLemmas.Clifford.leaveEnd`, `ComplementaryLemmas.Clifford.enterEnd`: the ends of a string.
* `ComplementaryLemmas.Clifford.Runs`: a boundary-sector curve runs from one string to another.
* `ComplementaryLemmas.Clifford.exists_run`: the permutation.
-/

open Set Function

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

/-- The end at which a segment starts; a circle has none. -/
def firstEnd {W : Type*} : Piece W → Set W
  | (_, .inl _) => ∅
  | (_, .inr (x, _)) => {x}

/-- The end at which a segment stops; a circle has none. -/
def lastEnd {W : Type*} : Piece W → Set W
  | (_, .inl _) => ∅
  | (_, .inr (_, y)) => {y}

theorem firstEnd_map {W W' : Type*} (f : W → W') (p : Piece W) :
    firstEnd (p.map f) = f '' firstEnd p := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩
  · exact (image_empty f).symm
  · exact image_singleton.symm

theorem lastEnd_map {W W' : Type*} (f : W → W') (p : Piece W) :
    lastEnd (p.map f) = f '' lastEnd p := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩
  · exact (image_empty f).symm
  · exact image_singleton.symm

variable {L : Type*} {m n : ℕ}

/-- The places of the open strings in a list of sectors. -/
abbrev Open (a : Fin m → Option (L × L)) : Type := {i : Fin m // (a i).isSome}

variable {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}

/-- The piece of an enumerated open string. -/
def stringOf {N : ℕ} (inc : Fin m → Fin N) (out : Fin n → Fin N) : Open a ⊕ Open b → Fin N :=
  Sum.elim (fun i => inc i.1) fun j => out j.1

variable (S : OpenClosedBorderedSurface.{0} L) (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n)

/-- The end of an open string at which the boundary of the surface leaves it. -/
def leaveEnd : Open a ⊕ Open b → Set S.W :=
  Sum.elim (fun i => lastEnd (S.piece (inc i.1))) fun j => firstEnd (S.piece (out j.1))

/-- The end of an open string at which the boundary of the surface enters it. -/
def enterEnd : Open a ⊕ Open b → Set S.W :=
  Sum.elim (fun i => firstEnd (S.piece (inc i.1))) fun j => lastEnd (S.piece (out j.1))

/-- The boundary runs along a boundary-sector curve from the string `s` to the string `t`. -/
def Runs (s t : Open a ⊕ Open b) : Prop :=
  ∃ k, S.label k ≠ none ∧ (leaveEnd S inc out s ∩ (S.piece k).carrier).Nonempty ∧
    (enterEnd S inc out t ∩ (S.piece k).carrier).Nonempty

variable {S inc out}

/-- Two boundary-sector curves with a common point are equal. -/
theorem eq_of_label {k j : Fin S.n} (hk : S.label k ≠ none) (hj : S.label j ≠ none) {z : S.W}
    (hz : z ∈ (S.piece k).carrier) (hz' : z ∈ (S.piece j).carrier) : k = j := by
  by_contra hne
  exact hk ((S.meet k j hne z ⟨hz, hz'⟩).2.2 hj)

/-- A piece without label is an enumerated string. -/
theorem mem_range_of_label (h : IsEnumeration S a b inc out) {k : Fin S.n}
    (hk : S.label k = none) :
    (∃ i, inc i = k ∧ ((S.piece k).ends.Nonempty → (a i).isSome)) ∨
      ∃ j, out j = k ∧ ((S.piece k).ends.Nonempty → (b j).isSome) := by
  obtain ⟨-, -, ha, hb, hinc, hout⟩ := h
  -- the sector of an enumerated segment is that of an open string
  have hs : ∀ {ε s}, IsString S ε s k → (S.piece k).ends.Nonempty → s.isSome := by
    rintro ε (_ | s) ⟨-, -, h⟩ hne
    · exact absurd h hne.ne_empty
    · rfl
  suffices h : ∃ ε s, IsString S ε s k by
    obtain ⟨_ | _, s, h⟩ := h
    · obtain ⟨j, rfl⟩ := hout k s h
      exact Or.inr ⟨j, rfl, hs (hb j)⟩
    · obtain ⟨i, rfl⟩ := hinc k s h
      exact Or.inl ⟨i, rfl, hs (ha i)⟩
  obtain ⟨lo, hi, h1, -⟩ := exists_ends S
  by_cases hne : (S.piece k).ends.Nonempty
  · have hlab : ∀ z ∈ (S.piece k).ends, ∃ j, z ∈ (S.piece j).carrier ∧ ∃ c, S.label j = some c :=
      fun z hz => by
        obtain ⟨j, hj, hz'⟩ := S.ends_subset k z hz
        exact ⟨j, hz', Option.ne_none_iff_exists'.1
          ((S.meet k j hj.symm z ⟨ends_subset_carrier' S k hz, hz'⟩).2.1 hk)⟩
    have hex : ∀ {I x y}, S.piece k = (I, Sum.inr (x, y)) → ∃ α β, S.IsOpenStringBoundary k α β :=
      fun {I x y} e => by
        obtain ⟨i, hi, α, hα⟩ := hlab x (by rw [e]; exact Or.inl rfl)
        obtain ⟨j, hj, β, hβ⟩ := hlab y (by rw [e]; exact Or.inr rfl)
        exact ⟨α, β, hk, I, x, y, e, ⟨i, hi, hα⟩, j, hj, hβ⟩
    rcases h1 k hne with ⟨hd, I, e⟩ | ⟨hd, I, e⟩
    · obtain ⟨α, β, h⟩ := hex e
      exact ⟨true, some (α, β), hk, hd, h⟩
    · obtain ⟨α, β, h⟩ := hex e
      exact ⟨false, some (α, β), hk, hd, h⟩
  · have he := not_nonempty_iff_eq_empty.1 hne
    have hp : ∃ I δ, S.piece k = (I, Sum.inl δ) := by
      revert he
      rcases S.piece k with ⟨I, δ | ⟨x, y⟩⟩
      · exact fun _ => ⟨I, δ, rfl⟩
      · exact fun he => absurd he (insert_nonempty x {y}).ne_empty
    obtain ⟨I, δ, hp⟩ := hp
    exact ⟨δ, none, hk, by rw [hp]; rfl, he⟩

/-- The ends of the enumerated open strings, in the order of the boundary. -/
theorem exists_lo_hi (h : IsEnumeration S a b inc out) : ∃ lo hi : Fin S.n → S.W,
    (∀ k, (S.piece k).ends.Nonempty → (S.piece k).ends = {lo k, hi k}) ∧
    (∀ k j, (S.piece k).ends.Nonempty → (S.piece j).ends.Nonempty → k ≠ j →
      lo k ≠ lo j ∧ hi k ≠ hi j) ∧
    ∀ s : Open a ⊕ Open b, S.label (stringOf inc out s) = none ∧
      (S.piece (stringOf inc out s)).ends.Nonempty ∧
      leaveEnd S inc out s = {lo (stringOf inc out s)} ∧
      enterEnd S inc out s = {hi (stringOf inc out s)} := by
  obtain ⟨-, -, ha, hb, -, -⟩ := h
  obtain ⟨lo, hi, h1, h2⟩ := exists_ends S
  refine ⟨lo, hi, fun k hk => ?_, h2, fun s => ?_⟩
  · rcases h1 k hk with ⟨-, I, e⟩ | ⟨-, I, e⟩
    · rw [e]
      exact Set.pair_comm _ _
    · rw [e]
      rfl
  · have key : ∀ {ε : Bool} {s k}, IsString S ε s k → s.isSome →
        S.label k = none ∧ (S.piece k).ends.Nonempty ∧
          (if ε then lastEnd (S.piece k) else firstEnd (S.piece k)) = {lo k} ∧
          (if ε then firstEnd (S.piece k) else lastEnd (S.piece k)) = {hi k} := by
      rintro ε (_ | ⟨α, β⟩) k ⟨hl, hd, hs⟩ h
      · cases h
      · obtain ⟨-, I, x, y, hp, -⟩ := hs
        have hne : (S.piece k).ends.Nonempty := by
          rw [hp]
          exact ⟨x, Or.inl rfl⟩
        refine ⟨hl, hne, ?_⟩
        rcases h1 k hne with ⟨hd', I', e⟩ | ⟨hd', I', e⟩
        · have hε : ε = true := by
            cases ε
            · exact (OpenClosedAnnulusStrip.not_both_directions ⟨hd', hd⟩).elim
            · rfl
          rw [hε, e]
          exact ⟨rfl, rfl⟩
        · have hε : ε = false := by
            cases ε
            · rfl
            · exact (OpenClosedAnnulusStrip.not_both_directions ⟨hd, hd'⟩).elim
          rw [hε, e]
          exact ⟨rfl, rfl⟩
    rcases s with i | j
    · exact key (ha i.1) i.2
    · exact key (hb j.1) j.2

/-- An open string has one end at which the boundary leaves it and one at which it enters it. -/
theorem exists_eq_singleton (h : IsEnumeration S a b inc out) (s : Open a ⊕ Open b) :
    (∃ p, leaveEnd S inc out s = {p}) ∧ ∃ p, enterEnd S inc out s = {p} := by
  obtain ⟨lo, hi, -, -, hs⟩ := exists_lo_hi h
  exact ⟨⟨_, (hs s).2.2.1⟩, _, (hs s).2.2.2⟩

theorem firstEnd_subset (S : OpenClosedBorderedSurface.{0} L) (k : Fin S.n) :
    firstEnd (S.piece k) ⊆ (S.piece k).carrier := by
  refine Subset.trans ?_ (ends_subset_carrier' S k)
  rcases S.piece k with ⟨I, δ | ⟨x, y⟩⟩
  · exact Subset.rfl
  · exact singleton_subset_iff.2 (Or.inl rfl)

theorem lastEnd_subset (S : OpenClosedBorderedSurface.{0} L) (k : Fin S.n) :
    lastEnd (S.piece k) ⊆ (S.piece k).carrier := by
  refine Subset.trans ?_ (ends_subset_carrier' S k)
  rcases S.piece k with ⟨I, δ | ⟨x, y⟩⟩
  · exact Subset.rfl
  · exact singleton_subset_iff.2 (Or.inr rfl)

/-- The ends of a string belong to it. -/
theorem leaveEnd_subset (s : Open a ⊕ Open b) :
    leaveEnd S inc out s ⊆ (S.piece (stringOf inc out s)).carrier := by
  rcases s with i | j
  · exact lastEnd_subset S _
  · exact firstEnd_subset S _

/-- The ends of a string belong to it. -/
theorem enterEnd_subset (s : Open a ⊕ Open b) :
    enterEnd S inc out s ⊆ (S.piece (stringOf inc out s)).carrier := by
  rcases s with i | j
  · exact firstEnd_subset S _
  · exact lastEnd_subset S _

/-- The first and the last end of a segment are different. -/
theorem disjoint_firstEnd_lastEnd (S : OpenClosedBorderedSurface.{0} L) (k : Fin S.n) :
    Disjoint (firstEnd (S.piece k)) (lastEnd (S.piece k)) := by
  have h := S.isPieceOf k
  revert h
  rcases S.piece k with ⟨I, δ | ⟨x, y⟩⟩
  · exact fun _ => disjoint_bot_left
  · rintro ⟨-, γ, hγ, -, rfl, rfl⟩
    exact disjoint_singleton.2 fun e => zero_ne_one (hγ.injective e)

/-- Different open strings are different pieces. -/
theorem stringOf_injective (h : IsEnumeration S a b inc out) :
    Injective (stringOf inc out : Open a ⊕ Open b → Fin S.n) := by
  obtain ⟨hinc, hout, ha, hb, -, -⟩ := h
  have hne : ∀ i j, inc i ≠ out j := fun i j e =>
    OpenClosedAnnulusStrip.not_both_directions ⟨(ha i).2.1, e ▸ (hb j).2.1⟩
  rintro (i | i) (j | j) e
  · exact congrArg _ (Subtype.ext (hinc e))
  · exact absurd e (hne _ _)
  · exact absurd e.symm (hne _ _)
  · exact congrArg _ (Subtype.ext (hout e))

/-- A point at which the boundary leaves a string is not one at which it enters a string. -/
theorem disjoint_leaveEnd_enterEnd (h : IsEnumeration S a b inc out) (s t : Open a ⊕ Open b) :
    Disjoint (leaveEnd S inc out s) (enterEnd S inc out t) := by
  obtain ⟨lo, hi, -, -, hs⟩ := exists_lo_hi h
  rw [Set.disjoint_left]
  intro z hz hz'
  have hst : stringOf inc out s = stringOf inc out t := by
    by_contra hne
    have h3 := (S.meet _ _ hne z ⟨leaveEnd_subset s hz, enterEnd_subset t hz'⟩).2
    exact h3.1 (hs s).1 (hs t).1
  obtain rfl := stringOf_injective h hst
  rcases s with i | j
  · exact Set.disjoint_left.1 (disjoint_firstEnd_lastEnd S _) hz' hz
  · exact Set.disjoint_left.1 (disjoint_firstEnd_lastEnd S _) hz hz'

/-- **The run of the boundary from string to string.** The boundary runs from each open string
along a boundary-sector curve to exactly one open string. Every boundary-sector curve that is a
segment starts from an open string. -/
theorem exists_run (h : IsEnumeration S a b inc out) :
    ∃ π : Equiv.Perm (Open a ⊕ Open b), (∀ s t, Runs S inc out s t ↔ π s = t) ∧
      ∀ k, S.label k ≠ none → (S.piece k).ends.Nonempty →
        ∃ s : Open a ⊕ Open b, (leaveEnd S inc out s ∩ (S.piece k).carrier).Nonempty := by
  obtain ⟨lo, hi, he, hne, hs⟩ := exists_lo_hi h
  -- an end of a segment is an end of a segment of the other kind
  have hnext : ∀ k, ∀ z ∈ (S.piece k).ends, ∃ j, j ≠ k ∧ z ∈ (S.piece j).ends ∧
      (S.label j = none ↔ S.label k ≠ none) := fun k z hz => by
    obtain ⟨j, hj, hz'⟩ := S.ends_subset k z hz
    exact ⟨j, hj, S.meet j k hj z ⟨hz', ends_subset_carrier' S k hz⟩⟩
  have hmem : ∀ k, (S.piece k).ends.Nonempty → lo k ∈ (S.piece k).ends ∧ hi k ∈ (S.piece k).ends :=
    fun k hk => by
      rw [he k hk]
      exact ⟨Or.inl rfl, Or.inr rfl⟩
  -- a boundary-sector curve starts where the boundary leaves a string and stops where it enters one
  have hseg : ∀ k, S.label k ≠ none → (S.piece k).ends.Nonempty →
      (∃ s : Open a ⊕ Open b, hi k = lo (stringOf inc out s)) ∧
        ∃ t : Open a ⊕ Open b, lo k = hi (stringOf inc out t) := by
    intro k hk hk'
    have hstr : ∀ j, S.label j = none → (S.piece j).ends.Nonempty →
        ∃ s : Open a ⊕ Open b, stringOf inc out s = j := fun j hj hj' => by
      rcases mem_range_of_label h hj with ⟨i, hi, h3⟩ | ⟨i, hi, h3⟩
      · exact ⟨.inl ⟨i, h3 hj'⟩, hi⟩
      · exact ⟨.inr ⟨i, h3 hj'⟩, hi⟩
    constructor
    · obtain ⟨j, hjk, hz, hl⟩ := hnext k _ (hmem k hk').2
      obtain ⟨s, rfl⟩ := hstr j (hl.2 hk) ⟨_, hz⟩
      refine ⟨s, ?_⟩
      rw [he _ ⟨_, hz⟩] at hz
      exact hz.resolve_right (hne _ _ hk' (hs s).2.1 hjk.symm).2
    · obtain ⟨j, hjk, hz, hl⟩ := hnext k _ (hmem k hk').1
      obtain ⟨s, rfl⟩ := hstr j (hl.2 hk) ⟨_, hz⟩
      refine ⟨s, ?_⟩
      rw [he _ ⟨_, hz⟩] at hz
      exact hz.resolve_left (hne _ _ hk' (hs s).2.1 hjk.symm).1
  -- the ends of a boundary-sector curve at an end of a string
  have hat : ∀ {s : Open a ⊕ Open b} {k z}, S.label k ≠ none → z ∈ (S.piece k).carrier →
      z ∈ (S.piece (stringOf inc out s)).ends → (S.piece k).ends.Nonempty ∧
        k ≠ stringOf inc out s ∧ (z = lo k ∨ z = hi k) := fun {s k z} hk hz hz' => by
    have hsk : k ≠ stringOf inc out s := fun e => hk (e ▸ (hs s).1)
    have h3 := (S.meet k _ hsk z ⟨hz, ends_subset_carrier' S _ hz'⟩).1
    refine ⟨⟨z, h3⟩, hsk, ?_⟩
    rwa [he k ⟨z, h3⟩] at h3
  have hleave : ∀ {s : Open a ⊕ Open b} {k}, S.label k ≠ none →
      (leaveEnd S inc out s ∩ (S.piece k).carrier).Nonempty → hi k = lo (stringOf inc out s) := by
    rintro s k hk ⟨z, hz, hzk⟩
    rw [(hs s).2.2.1, mem_singleton_iff] at hz
    subst hz
    obtain ⟨h3, h4, h5⟩ := hat hk hzk (hmem _ (hs s).2.1).1
    exact (h5.resolve_left (hne _ _ h3 (hs s).2.1 h4).1.symm).symm
  have henter : ∀ {s : Open a ⊕ Open b} {k}, S.label k ≠ none →
      (enterEnd S inc out s ∩ (S.piece k).carrier).Nonempty → lo k = hi (stringOf inc out s) := by
    rintro s k hk ⟨z, hz, hzk⟩
    rw [(hs s).2.2.2, mem_singleton_iff] at hz
    subst hz
    obtain ⟨h3, h4, h5⟩ := hat hk hzk (hmem _ (hs s).2.1).2
    exact (h5.resolve_right (hne _ _ h3 (hs s).2.1 h4).2.symm).symm
  have hlo : ∀ {s t : Open a ⊕ Open b}, lo (stringOf inc out s) = lo (stringOf inc out t) → s = t :=
    fun {s t} e => stringOf_injective h (by_contra fun h3 =>
      (hne _ _ (hs s).2.1 (hs t).2.1 h3).1 e)
  have hhi : ∀ {s t : Open a ⊕ Open b}, hi (stringOf inc out s) = hi (stringOf inc out t) → s = t :=
    fun {s t} e => stringOf_injective h (by_contra fun h3 =>
      (hne _ _ (hs s).2.1 (hs t).2.1 h3).2 e)
  -- the next string
  have hex : ∀ s : Open a ⊕ Open b, ∃ t : Open a ⊕ Open b, Runs S inc out s t := by
    intro s
    obtain ⟨k, hk, hz, hl⟩ := hnext _ _ (hmem _ (hs s).2.1).1
    have hkl : S.label k ≠ none := fun h3 => hl.1 h3 (hs s).1
    obtain ⟨-, t, ht⟩ := hseg k hkl ⟨_, hz⟩
    refine ⟨t, k, hkl, ⟨_, by rw [(hs s).2.2.1]; rfl, ends_subset_carrier' S k hz⟩, lo k, ?_,
      ends_subset_carrier' S k (hmem k ⟨_, hz⟩).1⟩
    rw [(hs t).2.2.2, ht]
    rfl
  have huniq : ∀ {s t t' : Open a ⊕ Open b}, Runs S inc out s t → Runs S inc out s t' → t = t' := by
    rintro s t t' ⟨k, hk, h3, h4⟩ ⟨k', hk', h3', h4'⟩
    obtain rfl : k = k' := by
      by_contra hkk
      obtain ⟨z, hz, hzk⟩ := h3
      obtain ⟨z', hz', hzk'⟩ := h3'
      rw [(hs s).2.2.1, mem_singleton_iff] at hz hz'
      exact hkk (eq_of_label hk hk' hzk (by rwa [hz, ← hz']))
    exact hhi ((henter hk h4).symm.trans (henter hk h4'))
  choose f hf using hex
  have hinj : Injective f := fun s s' e => by
    obtain ⟨k, hk, h3, h4⟩ := hf s
    obtain ⟨k', hk', h3', h4'⟩ := hf s'
    obtain rfl : k = k' := by
      by_contra hkk
      obtain ⟨z, hz, hzk⟩ := h4
      obtain ⟨z', hz', hzk'⟩ := h4'
      rw [(hs _).2.2.2, mem_singleton_iff] at hz hz'
      exact hkk (eq_of_label hk hk' hzk (by rwa [hz, e, ← hz']))
    exact hlo ((hleave hk h3).symm.trans (hleave hk h3'))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun s t =>
    ⟨fun h3 => huniq (hf s) h3, fun h3 => h3 ▸ hf s⟩, fun k hk hk' => ?_⟩
  obtain ⟨⟨s, e⟩, -⟩ := hseg k hk hk'
  refine ⟨s, hi k, ?_, ends_subset_carrier' S k (hmem k hk').2⟩
  rw [(hs s).2.2.1, e]
  rfl

end ComplementaryLemmas.Clifford
