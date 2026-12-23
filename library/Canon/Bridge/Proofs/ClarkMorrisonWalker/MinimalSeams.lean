/-
Minimal seams of an interaction on the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.OutsideMarks

/-!
# Minimal seams on the codes

The seams of an interaction for a pairing that stays on the strands in the disk are, on the codes,
vertical outside the hole and stay on local strands in it; every pairing of the marks of the codes
with these two properties is that of such a pairing in the hole.

## Main results

* `ClarkMorrisonWalker.minimalSeams_codeMate`: from the disk to the codes;
* `ClarkMorrisonWalker.exists_staysOnStrands`: from the codes to the disk.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  {a : (D.composite (withActive L T) J ν hJ).State}
  {a' : (D.composite (withActive L' T) J' ν' hJ').State}

theorem outsideIndex_notMem (j : Fin d) (c : Fin (T j).numCrossings) :
    outsideIndex D T J ν hJ j c ∉ holeCrossings D T J ν hJ := by
  rintro ⟨k, hk⟩
  exact Fin.succ_ne_zero j (congrArg Sigma.fst (finSigmaFinEquiv.injective hk.symm))

theorem outsideIndex_injective {j j' : Fin d} {c : Fin (T j).numCrossings}
    {c' : Fin (T j').numCrossings}
    (h : outsideIndex D T J ν hJ j c = outsideIndex D T J ν hJ j' c') :
    (⟨j, c⟩ : Σ j, Fin (T j).numCrossings) = ⟨j', c'⟩ := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (finSigmaFinEquiv.injective h)
  obtain rfl := Fin.succ_injective _ h₁
  exact Sigma.ext rfl h₂

theorem isHoleEnd_of_isHoleMark {μ : HoleMark L L'} {n : CodeMark D T J ν hJ J' ν' hJ' a a'}
    (h : IsHoleMark D T J ν hJ J' ν' hJ' a a' μ n) :
    IsHoleEnd D T J ν hJ J' ν' hJ' a a' n := by
  rcases μ with ⟨c, t⟩ | ⟨c, t⟩ <;> rcases n with n | n <;>
    first | exact h.elim | exact ⟨c, h.1.symm⟩

theorem isHoleMark_right_unique {μ : HoleMark L L'}
    {n n' : CodeMark D T J ν hJ J' ν' hJ' a a'}
    (h : IsHoleMark D T J ν hJ J' ν' hJ' a a' μ n)
    (h' : IsHoleMark D T J ν hJ J' ν' hJ' a a' μ n') : n = n' := by
  rcases μ with ⟨c, t⟩ | ⟨c, t⟩ <;> rcases n with n | n <;> rcases n' with n' | n' <;>
    first | exact h.elim | exact h'.elim |
      exact congrArg _ (Prod.ext (Subtype.ext (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm))

/-- Pairings of the marks of the codes that are vertical outside the hole, at both ends, and stay
on local strands in it. -/
structure IsMinimalMate
    (μ : CodeMark D T J ν hJ J' ν' hJ' a a' → CodeMark D T J ν hJ J' ν' hJ' a a') : Prop where
  before : ∀ n j c, n.1.1 = outsideIndex D T J ν hJ j c →
    ∃ n', μ (Sum.inl n) = Sum.inr n' ∧ n'.1.1 = outsideIndex D T J' ν' hJ' j c ∧ n'.2 = n.2
  after : ∀ n j c, n.1.1 = outsideIndex D T J' ν' hJ' j c →
    ∃ n', μ (Sum.inr n) = Sum.inl n' ∧ n'.1.1 = outsideIndex D T J ν hJ j c ∧ n'.2 = n.2
  local_strands : ∀ n, IsHoleEnd D T J ν hJ J' ν' hJ' a a' n →
    Relation.EqvGen (CodeStep D φ T J ν hJ J' ν' hJ' a a')
      (markEnd D T J ν hJ J' ν' hJ' a a' n) (markEnd D T J ν hJ J' ν' hJ' a a' (μ n))

variable {φ}

/-- In the hole a pairing that stays on strands gives present marks. -/
theorem isHoleMark_codeMate_of_staysOnStrands {mate : HoleMark L L' → HoleMark L L'}
    (hs : StaysOnStrands L L' (pieceState (withActive L T) a 0)
      (pieceState (withActive L' T) a' 0) mate)
    {μ : HoleMark L L'} {n : CodeMark D T J ν hJ J' ν' hJ' a a'}
    (hn : IsHoleMark D T J ν hJ J' ν' hJ' a a' μ n) :
    IsHoleMark D T J ν hJ J' ν' hJ' a a' (mate μ)
      (codeMate D T J ν hJ J' ν' hJ' a a' mate n) := by
  obtain ⟨x, hx, -⟩ := exists_liesAtDart D T J ν hJ J' ν' hJ' a a' hn
  obtain ⟨y, hy, -⟩ := hs μ _ hx
  obtain ⟨n', hn'⟩ := exists_codeMark D T J ν hJ J' ν' hJ' a a' hy
  rwa [isHoleMark_codeMate D T J ν hJ J' ν' hJ' mate hn hn']

variable (φ) in
include φ in
/-- **Seams on strands in the disk are minimal on the codes.** -/
theorem minimalSeams_codeMate (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (h : D.AgreeOutside T J ν hJ J' ν' hJ' a a') {mate : HoleMark L L' → HoleMark L L'}
    (hs : StaysOnStrands L L' (pieceState (withActive L T) a 0)
      (pieceState (withActive L' T) a' 0) mate) :
    IsMinimalMate D φ T J ν hJ J' ν' hJ' (codeMate D T J ν hJ J' ν' hJ' a a' mate) where
  before _ _ _ hn := exists_codeMate_outside D T J ν hJ J' ν' hJ' h mate hn
  after _ _ _ hn := exists_codeMate_outside' D T J ν hJ J' ν' hJ' h mate hn
  local_strands := (staysOnStrands_iff D φ T J ν hJ J' ν' hJ' a a' hend fun _ _ =>
    isHoleMark_codeMate_of_staysOnStrands D T J ν hJ J' ν' hJ' hs).1 hs

/-- Slots on one local strand are in the hole together. -/
theorem mem_holeCrossings_iff_of_eqvGen {s t}
    (h : Relation.EqvGen (CodeStep D φ T J ν hJ J' ν' hJ' a a') s t) :
    Sum.elim (fun x => x.1 ∈ holeCrossings D T J ν hJ)
        (fun x => x.1 ∈ holeCrossings D T J' ν' hJ') s ↔
      Sum.elim (fun x => x.1 ∈ holeCrossings D T J ν hJ)
        (fun x => x.1 ∈ holeCrossings D T J' ν' hJ') t := by
  induction h with
  | rel s t e =>
    obtain ⟨x, y, rfl, rfl, -⟩ := diskStep_of_codeStep D φ T J ν hJ J' ν' hJ' a a' e
    rcases x with x | x <;> rcases y with y | y <;>
      exact iff_of_true (holeSlot_fst_mem ..) (holeSlot_fst_mem ..)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open scoped Classical in
/-- The pairing in the hole of seams on the codes, that fixes marks with no partner there. -/
def holeMate (μ : CodeMark D T J ν hJ J' ν' hJ' a a' → CodeMark D T J ν hJ J' ν' hJ' a a')
    (p : HoleMark L L') : HoleMark L L' :=
  if h : ∃ q n, IsHoleMark D T J ν hJ J' ν' hJ' a a' p n ∧
      IsHoleMark D T J ν hJ J' ν' hJ' a a' q (μ n) then h.choose else p

/-- The pairing in the hole of seams that stay in it. -/
theorem isHoleMark_holeMate
    {μ : CodeMark D T J ν hJ J' ν' hJ' a a' → CodeMark D T J ν hJ J' ν' hJ' a a'}
    (hμ : IsMinimalMate D φ T J ν hJ J' ν' hJ' μ) {p : HoleMark L L'}
    {n : CodeMark D T J ν hJ J' ν' hJ' a a'}
    (hn : IsHoleMark D T J ν hJ J' ν' hJ' a a' p n) :
    IsHoleMark D T J ν hJ J' ν' hJ' a a' (holeMate D T J ν hJ J' ν' hJ' μ p) (μ n) := by
  have he := isHoleEnd_of_isHoleMark D T J ν hJ J' ν' hJ' hn
  have he' : IsHoleEnd D T J ν hJ J' ν' hJ' a a' (μ n) := by
    have h := mem_holeCrossings_iff_of_eqvGen D T J ν hJ J' ν' hJ' (hμ.local_strands n he)
    revert h he
    rcases n with n | n <;> generalize μ _ = k <;> rcases k with k | k <;> exact fun he h => h.1 he
  obtain ⟨q, hq⟩ := exists_isHoleMark D T J ν hJ J' ν' hJ' a a' he'
  have hex : ∃ q n, IsHoleMark D T J ν hJ J' ν' hJ' a a' p n ∧
      IsHoleMark D T J ν hJ J' ν' hJ' a a' q (μ n) := ⟨q, n, hn, hq⟩
  rw [holeMate, dif_pos hex]
  obtain ⟨k, hk, hk'⟩ := hex.choose_spec
  rwa [isHoleMark_right_unique D T J ν hJ J' ν' hJ' hn hk]

/-- **Minimal seams on the codes are those of seams on strands in the disk.** -/
theorem exists_staysOnStrands (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (h : D.AgreeOutside T J ν hJ J' ν' hJ' a a')
    {μ : CodeMark D T J ν hJ J' ν' hJ' a a' → CodeMark D T J ν hJ J' ν' hJ' a a'}
    (hμ : IsMinimalMate D φ T J ν hJ J' ν' hJ' μ) :
    ∃ mate, StaysOnStrands L L' (pieceState (withActive L T) a 0)
      (pieceState (withActive L' T) a' 0) mate ∧
        codeMate D T J ν hJ J' ν' hJ' a a' mate = μ := by
  refine ⟨holeMate D T J ν hJ J' ν' hJ' μ,
    (staysOnStrands_iff D φ T J ν hJ J' ν' hJ' a a' hend fun p n hn =>
      isHoleMark_holeMate D T J ν hJ J' ν' hJ' hμ hn).2 hμ.local_strands, funext ?_⟩
  rintro (n | n)
  · by_cases hn : n.1.1 ∈ holeCrossings D T J ν hJ
    · obtain ⟨p, hp⟩ := exists_isHoleMark D T J ν hJ J' ν' hJ' a a' (n := Sum.inl n) hn
      exact isHoleMark_codeMate D T J ν hJ J' ν' hJ' _ hp
        (isHoleMark_holeMate D T J ν hJ J' ν' hJ' hμ hp)
    · obtain ⟨j, c, hc⟩ := exists_outsideIndex D T J ν hJ hn
      obtain ⟨k, e, h₁, h₂⟩ := exists_codeMate_outside D T J ν hJ J' ν' hJ' h
        (holeMate D T J ν hJ J' ν' hJ' μ) hc
      obtain ⟨k', e', h₁', h₂'⟩ := hμ.before n j c hc
      rw [e, e', show k = k' from
        Prod.ext (Subtype.ext (h₁.trans h₁'.symm)) (h₂.trans h₂'.symm)]
  · by_cases hn : n.1.1 ∈ holeCrossings D T J' ν' hJ'
    · obtain ⟨p, hp⟩ := exists_isHoleMark D T J ν hJ J' ν' hJ' a a' (n := Sum.inr n) hn
      exact isHoleMark_codeMate D T J ν hJ J' ν' hJ' _ hp
        (isHoleMark_holeMate D T J ν hJ J' ν' hJ' hμ hp)
    · obtain ⟨j, c, hc⟩ := exists_outsideIndex D T J' ν' hJ' hn
      obtain ⟨k, e, h₁, h₂⟩ := exists_codeMate_outside' D T J ν hJ J' ν' hJ' h
        (holeMate D T J ν hJ J' ν' hJ' μ) hc
      obtain ⟨k', e', h₁', h₂'⟩ := hμ.after n j c hc
      rw [e, e', show k = k' from
        Prod.ext (Subtype.ext (h₁.trans h₁'.symm)) (h₂.trans h₂'.symm)]

end ClarkMorrisonWalker
