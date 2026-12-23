/-
The ends of the pieces of wall of a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.PieceArcs
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RadialChart

/-!
# The ends of the pieces of wall

Every piece of wall starts at a puncture along one of the walls there.  In a radial chart it does so
along a radius of a small disc, and outside of its two radii it does not come near the punctures.

## Main definition and results

* `DefectTQFT.RTDefect.IsEnd l q m`: the piece `l` starts at the puncture `q` along the wall `m`.
* `DefectTQFT.RTDefect.IsPieceFamily x q m`: the pieces `x i` are all pieces, each in one
  direction, and `q i` and `m i` are their ends.
* `DefectTQFT.RTDefect.IsRadialChart.apply_pieceArc`: a piece starts along a radius.
* `DefectTQFT.RTDefect.IsRadialChart.apply_pieceArc_ne`: it stays away from the punctures.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat
open scoped OnePoint

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E}

/-- The piece of wall `l` starts at the puncture `q` along the wall `m`. -/
def IsEnd (l : List ℕ) (q : Puncture d.marks) (m : ℤ) : Prop :=
  ∃ u, (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u ∧
    [(d.marks q.1)[q.2], u] <+: l

variable {l l' : List ℕ} {q q' : Puncture d.marks} {m m' : ℤ}

theorem IsEnd.length_pos (h : IsEnd l q m) : 0 < (d.around q.1 q.2).length := by
  obtain ⟨u, hu, -⟩ := h
  have := (List.getElem?_eq_some_iff.1 hu).1
  omega

theorem IsEnd.two_le (h : IsEnd l q m) : 2 ≤ l.length := by
  obtain ⟨u, -, h⟩ := h
  exact h.length_le

/-- Two walls are joined by a piece. -/
theorem isJoined_iff : IsJoined d.around d.sphere q q' m m' ↔
    ∃ l, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ IsEnd l q m ∧ IsEnd l.reverse q' m' :=
  ⟨fun ⟨l, u, u', hu, hu', hl, hp, hp'⟩ => ⟨l, hl, ⟨u, hu, hp⟩, u', hu', hp'⟩,
    fun ⟨l, hl, ⟨u, hu, hp⟩, u', hu', hp'⟩ => ⟨l, u, u', hu, hu', hl, hp, hp'⟩⟩

/-- Every piece starts along a wall. -/
theorem exists_isEnd (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length) :
    ∃ (q : Puncture d.marks) (m : ℤ), IsEnd l q m := by
  match l, hl, hn with
  | p :: u :: l, hl, _ =>
    obtain ⟨b, hb⟩ : ∃ b, p ∈ d.marks b := (hl.2.2 0 (by simp)).2 (.inl rfl)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ((mem_ends_iff (d.isPuncture b ⟨i, hi⟩) u).2
      (List.isChain_cons_cons.1 hl.1).1)
    refine ⟨⟨b, i, hi⟩, n, _, ?_, ⟨l, rfl⟩⟩
    rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt hn, List.getElem?_eq_getElem hn]

/-- At every wall a piece starts. -/
theorem exists_isPiece_isEnd (h : 0 < (d.around q.1 q.2).length) (m : ℤ) :
    ∃ l, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ IsEnd l q m := by
  have hn : (m % (d.around q.1 q.2).length).toNat < (d.around q.1 q.2).length := by
    have h₁ := Int.emod_nonneg m (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < (d.around q.1 q.2).length)
    omega
  have hu := List.getElem?_eq_getElem hn
  have hq : ∃ b, (d.marks q.1)[q.2] ∈ d.marks b := ⟨q.1, List.getElem_mem _⟩
  obtain ⟨l, hl, hp⟩ := exists_isPiece d hq (isInward_of_getElem? q hu).1
  exact ⟨l, hl, _, hu, hp⟩

/-- A piece starts along one wall. -/
theorem IsEnd.unique (h : IsEnd l q m) (h' : IsEnd l q' m') :
    q = q' ∧ m % (d.around q.1 q.2).length = m' % (d.around q.1 q.2).length := by
  have hT := h.length_pos
  obtain ⟨u, hu, hp⟩ := h
  obtain ⟨u', hu', hp'⟩ := h'
  have e := (List.prefix_of_prefix_length_le hp hp' le_rfl).eq_of_length rfl
  simp only [List.cons.injEq, and_true] at e
  obtain rfl : q = q' := Supplements.injective_getElem d.nodup_marks e.1
  refine ⟨rfl, ?_⟩
  have hnd : (d.around q.1 q.2).Nodup := by
    obtain ⟨-, star, hs, hn, -⟩ := (d.isPuncture q.1 q.2).isAround
    exact (List.nodup_cons.1 (hn.sublist hs)).2
  have e' := (List.getElem?_inj (List.getElem?_eq_some_iff.1 hu).1 hnd).1
    (hu.trans (e.2 ▸ hu'.symm))
  have h₁ := Int.emod_nonneg m (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
  have h₂ := Int.emod_nonneg m' (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
  omega

/-- Along a wall one piece starts. -/
theorem IsEnd.eq (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
    (hl' : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l') (h : IsEnd l q m) (h' : IsEnd l' q m')
    (hm : m % (d.around q.1 q.2).length = m' % (d.around q.1 q.2).length) : l = l' := by
  obtain ⟨u, hu, hp⟩ := h
  obtain ⟨u', hu', hp'⟩ := h'
  rw [hm, hu', Option.some_inj] at hu
  subst hu
  exact eq_of_isPiece (isModelledAt_sphere d) (M := {v | ∃ b, v ∈ d.marks b})
    (fun v x hx => ⟨_, d.mem_marks v x hx⟩) hl hl' hp.isInfix hp'.isInfix

variable {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} {c : d.sphere.Space ≃ₜ OnePoint ℂ}
  {t : Puncture d.marks → ℤ → ℝ} {ε : ℝ} (hc : IsRadialChart h c t ε)

include hc in
/-- The points of the first edge of a piece. -/
theorem IsRadialChart.apply_edgePoint {u : ℕ}
    (hu : (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u)
    (hf : {(d.marks q.1)[q.2], u} ∈ d.sphere.faces) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ε) :
    c (edgePoint hf ρ) =
      ((place q + ρ * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ) := by
  have hρ' : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1, by linarith [hρ.2, hc.le]⟩
  have hx := edgePoint_right hf (isInward_of_getElem? q hu).1.1 hρ'
  have h := hc.radius q m u (edgePoint hf ρ) hu (fun v hv => ?_) (hx.trans_le hρ.2)
  · rwa [hx] at h
  · rw [← ne_zero_iff_mem_support, edgePoint_apply hf hρ'] at hv
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [if_neg hn.1, if_neg hn.2, add_zero] at hv
    exact hv rfl

variable (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length)

/-- Between its ends a piece consists of points of walls off the punctures. -/
theorem pieceArc_mem_openWalls {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (l.length - 1)) :
    pieceArc hl hn t ∈ openWalls d := by
  obtain ⟨i, ⟨hi, rfl⟩ | ⟨hi, hti⟩⟩ := exists_eq_or_mem_Ioo (Ioo_subset_Icc_self ht)
  · have hs := support_pieceArc_natCast hl hn hi
    have hi₀ : 0 < i := by exact_mod_cast ht.1
    have hi₁ : i + 1 < l.length := by
      have := ht.2
      rw [lt_sub_iff_add_lt] at this
      exact_mod_cast this
    have hM : ¬ ∃ b, l[i] ∈ d.marks b := fun h => by
      have := (hl.2.2 i hi).1 h
      omega
    refine ⟨?_, fun ⟨q, hq⟩ => hM ⟨q.1, ?_⟩⟩
    · rcases label_of_isWallEdge (isModelledAt_sphere d) (isWallEdge_of_isPiece hl hi₁) with
        ⟨w, hw⟩ | ⟨x, hx⟩
      · exact ⟨w, by rw [labelAt, hs]; exact hw⟩
      · exact (hM ⟨_, d.mem_marks _ x hx⟩).elim
    · rw [Finset.singleton_injective (hs.symm.trans hq)]
      exact List.getElem_mem _
  · have hs := support_pieceArc hl hn hi hti
    obtain ⟨hne, w, hw⟩ := isWallEdge_of_isPiece hl hi
    refine ⟨⟨w, by rw [labelAt, hs, hw]⟩, fun ⟨q, hq⟩ => ?_⟩
    exact absurd (congrArg Finset.card (hs.symm.trans hq)) (by simp [Finset.card_pair hne])

namespace IsRadialChart

include hc

/-- A piece of wall starts along a radius. -/
theorem apply_pieceArc (he : IsEnd l q m) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ε) : c (pieceArc hl hn ρ) =
    ((place q + ρ * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ) := by
  obtain ⟨u, hu, r, rfl⟩ := he
  have hf := mem_faces_of_isPiece hl (i := 0) hn
  rw [pieceArc_eq hl hn hn hf (by simpa using ⟨hρ.1, by linarith [hρ.2, hc.le]⟩), Nat.cast_zero,
    sub_zero]
  exact hc.apply_edgePoint hu hf hρ

/-- The points of walls near a puncture are on pieces that start there. -/
theorem exists_pieceArc {x : d.sphere.Space} {z : ℂ}
    (hx : c x = ((place q + z : ℂ) : OnePoint ℂ)) (hz : ‖z‖ ≤ ε) (hxW : x ∈ openWalls d) :
    ∃ (l : List ℕ) (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length) (m : ℤ),
      IsEnd l q m ∧ x = pieceArc hl hn ‖z‖ := by
  obtain ⟨⟨w, hw⟩, hq⟩ := hxW
  rcases hc.near q x _ hx (by rwa [add_sub_cancel_left]) (labelAt_ne hw (by decide)) with
    h | ⟨u, hu, hs, hxu⟩
  · exact (hq ⟨q, h⟩).elim
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hu
  have hu : (d.around q.1 q.2)[((n : ℤ) % (d.around q.1 q.2).length).toNat]? =
      some (d.around q.1 q.2)[n] := by
    rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt hn, List.getElem?_eq_getElem hn]
  obtain ⟨l, hl, he⟩ := exists_isPiece_isEnd (q := q) (by omega) n
  refine ⟨l, hl, he.two_le, n, he, ?_⟩
  obtain ⟨u, hu', r, rfl⟩ := id he
  obtain rfl := Option.some.inj (hu.symm.trans hu')
  have hf := mem_faces_of_isPiece hl (i := 0) he.two_le
  have hx' := hc.radius q n _ x hu hs hxu
  have hz' := add_left_cancel (OnePoint.coe_injective (hx.symm.trans hx'))
  have hz'' : ‖z‖ = x.1 (d.around q.1 q.2)[n] := by
    rw [hz', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (x.2.1 _)]
  obtain ⟨h₁, h₂⟩ := eq_edgePoint hf (isInward_of_getElem? q hu).1.1 hs
  rw [pieceArc_eq hl _ he.two_le hf (by simpa [hz''] using h₁), Nat.cast_zero, sub_zero, hz'']
  exact h₂.symm

/-- A piece of wall does not come near the punctures again. -/
theorem apply_pieceArc_ne {ρ s : ℝ} (hρ : ρ ∈ Icc 0 ε) (hs : s ∈ Ioo ρ (l.length - 1 - ρ)) {z : ℂ}
    (hz : ‖z‖ ≤ ρ) : c (pieceArc hl hn s) ≠ ((place q + z : ℂ) : OnePoint ℂ) := by
  intro hx
  have hs' : s ∈ Ioo (0 : ℝ) (l.length - 1) := ⟨hρ.1.trans_lt hs.1, by linarith [hs.2, hρ.1]⟩
  obtain ⟨l', hl', hn', m, he, h⟩ := hc.exists_pieceArc hx (hz.trans hρ.2)
    (pieceArc_mem_openWalls hl hn hs')
  have hn'' : (1 : ℝ) ≤ l'.length - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hn'
  have hz' : ‖z‖ ∈ Icc (0 : ℝ) (l'.length - 1) :=
    ⟨norm_nonneg z, by linarith [hc.le, hρ.2]⟩
  by_cases h₁ : l = l'
  · subst h₁
    linarith [hs.1, eq_of_pieceArc_eq hl hn hs' hz' h]
  by_cases h₂ : l.reverse = l'
  · subst h₂
    rw [List.length_reverse] at hz'
    rw [pieceArc_reverse hl hn hl' hn' hz'] at h
    have := eq_of_pieceArc_eq hl hn hs' ⟨by linarith [hz'.2], by linarith [hz'.1]⟩ h
    linarith [hs.2]
  exact pieceArc_ne hl hn hl' hn' h₁ h₂ hs' hz' h

end IsRadialChart

/-! ### All pieces -/

variable {κ : Type*} {x : κ → List ℕ} {q : κ → Bool → Puncture d.marks} {m : κ → Bool → ℤ}

/-- The lists `x i` are all pieces of wall, each of them once and not reversed.  The two ends of
`x i` are at the punctures `q i b` along the walls `m i b`. -/
structure IsPieceFamily (x : κ → List ℕ) (q : κ → Bool → Puncture d.marks) (m : κ → Bool → ℤ) :
    Prop where
  isPiece : ∀ i, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} (x i)
  isEnd : ∀ i b, IsEnd (bif b then (x i).reverse else x i) (q i b) (m i b)
  unique : ∀ i b j e, q i b = q j e → m i b % (d.around (q i b).1 (q i b).2).length =
    m j e % (d.around (q i b).1 (q i b).2).length → i = j ∧ b = e
  surjective : ∀ (p : Puncture d.marks) (n : ℤ), 0 < (d.around p.1 p.2).length →
    ∃ i b, q i b = p ∧ m i b % (d.around p.1 p.2).length = n % (d.around p.1 p.2).length

variable (d) in
/-- The pieces of wall form such a family. -/
theorem exists_isPieceFamily : ∃ (κ : Type) (_ : Finite κ) (x : κ → List ℕ)
    (q : κ → Bool → Puncture d.marks) (m : κ → Bool → ℤ), IsPieceFamily x q m := by
  let κ := {l : List ℕ // (IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ 2 ≤ l.length) ∧
    l < l.reverse}
  have hκ : Finite κ := ((finite_setOf_isPiece d).subset fun l hl => hl.1 :
    {l : List ℕ | (IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ 2 ≤ l.length) ∧
      l < l.reverse}.Finite)
  have hend (i : κ) (b : Bool) : ∃ (q : Puncture d.marks) (m : ℤ),
      IsEnd (bif b then i.1.reverse else i.1) q m := by
    cases b
    · exact exists_isEnd i.2.1.1 i.2.1.2
    · exact exists_isEnd (isPiece_reverse i.2.1.1) (by simpa using i.2.1.2)
  choose q m hqm using hend
  refine ⟨κ, hκ, Subtype.val, q, m, fun i => i.2.1.1, hqm, fun i b j e hq hm => ?_,
    fun p n hT => ?_⟩
  · have hp (i : κ) (b : Bool) : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b}
        (bif b then i.1.reverse else i.1) := by
      cases b
      exacts [i.2.1.1, isPiece_reverse i.2.1.1]
    have h := (hqm i b).eq (hp i b) (hp j e) (hq ▸ hqm j e) hm
    have hne (i j : κ) (h : i.1 = j.1.reverse) : False := by
      have h₁ := i.2.2
      rw [h, List.reverse_reverse] at h₁
      exact h₁.asymm j.2.2
    cases b <;> cases e
    · exact ⟨Subtype.ext h, rfl⟩
    · exact (hne i j h).elim
    · exact (hne j i h.symm).elim
    · exact ⟨Subtype.ext (List.reverse_injective h), rfl⟩
  · obtain ⟨l, hl, he⟩ := exists_isPiece_isEnd hT n
    have hn := he.two_le
    have key (i : κ) (b : Bool) (h : (bif b then i.1.reverse else i.1) = l) :
        ∃ i b, q i b = p ∧ m i b % (d.around p.1 p.2).length = n % (d.around p.1 p.2).length := by
      obtain ⟨h₁, h₂⟩ := he.unique (h ▸ hqm i b)
      exact ⟨i, b, h₁.symm, h₂.symm⟩
    rcases lt_or_gt_of_ne (ne_reverse_of_isPiece hl hn) with h | h
    · exact key ⟨l, ⟨hl, hn⟩, h⟩ false rfl
    · exact key ⟨l.reverse, ⟨isPiece_reverse hl, by simpa using hn⟩, by simpa using h⟩ true
        (List.reverse_reverse l)

namespace IsPieceFamily

variable (hx : IsPieceFamily x q m)

include hx

theorem two_le (i : κ) : 2 ≤ (x i).length :=
  (hx.isEnd i false).two_le

/-- No piece is counted twice. -/
theorem ne {i j : κ} (hij : i ≠ j) : x i ≠ x j ∧ (x i).reverse ≠ x j := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (hx.isEnd i false).unique (h ▸ hx.isEnd j false)
    exact hij (hx.unique i false j false h₁ h₂).1
  · obtain ⟨h₁, h₂⟩ := (hx.isEnd i true).unique (h ▸ hx.isEnd j false)
    exact hij (hx.unique i true j false h₁ h₂).1

/-- No piece is left out. -/
theorem exists_eq {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
    (hn : 2 ≤ l.length) : ∃ i, l = x i ∨ l = (x i).reverse := by
  obtain ⟨p, n, he⟩ := exists_isEnd hl hn
  obtain ⟨i, b, rfl, hm⟩ := hx.surjective p n he.length_pos
  refine ⟨i, ?_⟩
  cases b
  · exact .inl (he.eq hl (hx.isPiece i) (hx.isEnd i false) hm.symm)
  · exact .inr (he.eq hl (isPiece_reverse (hx.isPiece i)) (hx.isEnd i true) hm.symm)

variable {back : ∀ b, Fin (d.marks b).length → ℕ} {β : Braid.BraidGroup (size d.marks)}
  {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}

/-- A symmetry leads from pieces to pieces. -/
theorem exists_symmetry (hs : IsSymmetry d.around back d.sphere d.strand β π r) :
    ∃ x', IsPieceFamily x' (fun i b => π (q i b)) fun i b => m i b + r (q i b) := by
  have hlen (q) : (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture (π q).1 (π q).2).label_ends.length_eq, (hs.1 q).2.1,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  have h (i : κ) := isJoined_iff.1 (hs.2 _ _ _ _ (isJoined_iff.2
    ⟨x i, hx.isPiece i, hx.isEnd i false, hx.isEnd i true⟩)).1
  choose x' hx' h₀ h₁ using h
  refine ⟨x', hx', fun i b => ?_, fun i b j e hq hm => ?_, fun p n hT => ?_⟩
  · cases b
    exacts [h₀ i, h₁ i]
  · have hq := π.injective hq
    rw [hlen, ← hq] at hm
    exact hx.unique i b j e hq (Int.ModEq.add_right_cancel' _ hm)
  · obtain ⟨p, rfl⟩ := π.surjective p
    rw [hlen] at hT ⊢
    obtain ⟨i, b, rfl, hm⟩ := hx.surjective p (n - r p) hT
    refine ⟨i, b, rfl, ?_⟩
    have := Int.ModEq.add_right (r (q i b)) hm
    rwa [sub_add_cancel] at this

end IsPieceFamily

/-- A piece of wall does not meet the regions. -/
theorem labelAt_pieceArc_ne {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
    (hn : 2 ≤ l.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (l.length - 1)) (c) :
    d.sphere.labelAt (pieceArc hl hn s) ≠ some ⟨3, c⟩ := by
  obtain ⟨i, ⟨hi, rfl⟩ | ⟨hi, hsi⟩⟩ := exists_eq_or_mem_Ioo hs
  · obtain ⟨u, hu⟩ : ∃ u, IsWallEdge d.sphere l[i] u := by
      rcases i with _ | i
      · exact ⟨_, isWallEdge_of_isPiece hl (i := 0) hn⟩
      · exact ⟨_, isWallEdge_symm (isWallEdge_of_isPiece hl hi)⟩
    have h := support_pieceArc_natCast hl hn hi
    rcases label_of_isWallEdge (isModelledAt_sphere d) hu with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact labelAt_ne (by rw [labelAt, h]; exact hw) (by decide) c
    · exact labelAt_ne (by rw [labelAt, h]; exact hw) (by decide) c
  · obtain ⟨-, w, hw⟩ := isWallEdge_of_isPiece hl hi
    exact labelAt_ne (by rw [labelAt, support_pieceArc hl hn hi hsi]; exact hw) (by decide) c

/-- The points off the regions are the punctures, the points of pieces away from them and the points
of radii. -/
theorem IsPieceFamily.forall_ne_iff (hx : IsPieceFamily x q m) {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} {t : Puncture d.marks → ℤ → ℝ} {ε : ℝ}
    (hc : IsRadialChart h c t ε) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ε) (y : d.sphere.Space) :
    (∀ l, d.sphere.labelAt y ≠ some ⟨3, l⟩) ↔
      (∃ p : Puncture d.marks, c y = ((place p : ℂ) : OnePoint ℂ)) ∨
      (∃ i, ∃ s ∈ Icc ρ ((x i).length - 1 - ρ), pieceArc (hx.isPiece i) (hx.two_le i) s = y) ∨
      ∃ i b, ∃ s ∈ Icc 0 ρ, c y = ((place (q i b) +
        s * Complex.exp (sideAngle (q i b).1 (t (q i b) (m i b)) * Complex.I) : ℂ) :
          OnePoint ℂ) := by
  have hlen (i : κ) : (1 : ℝ) ≤ (x i).length - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hx.two_le i
  have hε := hc.le
  constructor
  · intro hy
    obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 y.2.2.2.1
    match i, z, hz with
    | 0, z, _ => exact z.elim
    | 1, z, hz =>
      obtain ⟨p, hp⟩ := exists_puncture d hz
      exact .inl ⟨p, hc.isEquatorChart.2.2.1 y p hp⟩
    | 3, z, hz => exact (hy z hz).elim
    | 2, z, hz =>
      refine .inr ?_
      obtain ⟨a, b, hab, hy'⟩ := exists_isWallEdge_support ⟨z, hz⟩
      obtain ⟨l, hl, hn, s, hs, rfl⟩ := exists_pieceArc_eq hab hy'
      obtain ⟨i, s', hs', he⟩ : ∃ i, ∃ s' ∈ Icc (0 : ℝ) ((x i).length - 1),
          pieceArc (hx.isPiece i) (hx.two_le i) s' = pieceArc hl hn s := by
        obtain ⟨i, rfl | rfl⟩ := hx.exists_eq hl hn
        · exact ⟨i, s, hs, rfl⟩
        · rw [List.length_reverse] at hs
          exact ⟨i, _, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
            (pieceArc_reverse (hx.isPiece i) (hx.two_le i) hl hn hs).symm⟩
      rw [← he]
      rcases le_total s' ρ with h₁ | h₁
      · exact .inr ⟨i, false, s', ⟨hs'.1, h₁⟩, hc.apply_pieceArc (hx.isPiece i) (hx.two_le i)
          (hx.isEnd i false) ⟨hs'.1, h₁.trans hρ.2⟩⟩
      rcases le_total s' ((x i).length - 1 - ρ) with h₂ | h₂
      · exact .inl ⟨i, s', ⟨h₁, h₂⟩, rfl⟩
      · have h₃ : (x i).length - 1 - s' ∈ Icc 0 ρ := ⟨by linarith [hs'.2], by linarith⟩
        have h₄ := hc.apply_pieceArc (isPiece_reverse (hx.isPiece i))
          (by simpa using hx.two_le i) (hx.isEnd i true) ⟨h₃.1, h₃.2.trans hρ.2⟩
        rw [pieceArc_reverse (hx.isPiece i) (hx.two_le i) _ _ ⟨h₃.1, by linarith [hs'.1]⟩,
          sub_sub_cancel] at h₄
        exact .inr ⟨i, true, _, h₃, h₄⟩
  · rintro (⟨p, hp⟩ | ⟨i, s, hs, rfl⟩ | ⟨i, b, s, hs, hy⟩)
    · obtain ⟨z, hz⟩ := exists_support_eq_mark d p
      obtain rfl : y = z := c.injective (hp.trans (hc.isEquatorChart.2.2.1 z p hz).symm)
      intro l
      rcases label_mark d p with ⟨w, -, hw, -⟩ | ⟨w, -, hw⟩
      · exact labelAt_ne (by rw [labelAt, hz]; exact hw) (by decide) l
      · exact labelAt_ne (by rw [labelAt, hz]; exact hw) (by decide) l
    · exact labelAt_pieceArc_ne _ _ ⟨hρ.1.trans hs.1, by linarith [hs.2, hρ.1]⟩
    · have he := hx.isEnd i b
      have hp : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} (bif b then (x i).reverse else x i) := by
        cases b
        exacts [hx.isPiece i, isPiece_reverse (hx.isPiece i)]
      rw [← hc.apply_pieceArc hp he.two_le he ⟨hs.1, hs.2.trans hρ.2⟩] at hy
      rw [c.injective hy]
      refine labelAt_pieceArc_ne _ _ ⟨hs.1, ?_⟩
      have h2 : (2 : ℝ) ≤ (bif b then (x i).reverse else x i).length := by exact_mod_cast he.two_le
      linarith [hs.2, hρ.2]

end DefectTQFT.RTDefect
