import Canon.Lemmas.Braid.Homological.Leray.PieceHomology
import Canon.Lemmas.SingularHomology.DoubleMayerVietorisAnticomm

/-!
# The two covers of the Lawrence–Krammer cover by pieces

A point of the ordered model `OrdCover p` of the Lawrence–Krammer cover lies over a pair of
distinct points of the disc, neither of them a puncture. The first point is therefore off the
real axis or off the vertical lines through the punctures, and so is the second one. This gives
two covers of `OrdCover p` by two open pieces each (`Braid.Leray.isDoubleCover_piece`), and the
four pieces meet in the piece over the pairs of chambers.

The file also records how pieces intersect (`Braid.Leray.piece_inter`), when one piece lies in
another (`Braid.Leray.piece_subset_piece`) and what the two covering transformations do to
them (`Braid.Leray.mapsTo_shiftQ_piece`, `Braid.Leray.mapsTo_shiftT_piece`).
-/

namespace Braid

namespace Leray

open SingularHomology

variable {n : ℕ} (p : Fin n → ℝ)

/-- The intersection of the domains of two kinds is the domain of the joined kind. -/
theorem kindDom_inter (κ₁ κ₂ : Kind) :
    kindDom p κ₁ ∩ kindDom p κ₂ = kindDom p (κ₁.1 || κ₂.1, κ₁.2 || κ₂.2) := by
  ext z
  simp only [kindDom, Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun h => h.elim h1 h3, fun h => h.elim h2 h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun h => h1 (Or.inl h), fun h => h2 (Or.inl h)⟩,
      fun h => h1 (Or.inr h), fun h => h2 (Or.inr h)⟩

/-- The domain of a kind lies in the domain of every weaker kind. -/
theorem kindDom_subset_kindDom {κ₁ κ₂ : Kind} (h1 : κ₂.1 = true → κ₁.1 = true)
    (h2 : κ₂.2 = true → κ₁.2 = true) : kindDom p κ₁ ⊆ kindDom p κ₂ :=
  fun _ hz => ⟨fun h => hz.1 (h1 h), fun h => hz.2 (h2 h)⟩

/-- The intersection of two pieces is the piece of the joined kinds. -/
theorem piece_inter (κ₁ κ₁' κ₂ κ₂' : Kind) :
    piece p κ₁ κ₁' ∩ piece p κ₂ κ₂' =
      piece p (κ₁.1 || κ₂.1, κ₁.2 || κ₂.2) (κ₁'.1 || κ₂'.1, κ₁'.2 || κ₂'.2) := by
  ext z
  simp only [piece, Set.mem_inter_iff, Set.mem_ofPred_eq, ← kindDom_inter]
  tauto

/-- A piece lies in every piece of weaker kinds. -/
theorem piece_subset_piece {κ₁ κ₁' κ₂ κ₂' : Kind} (h1 : κ₂.1 = true → κ₁.1 = true)
    (h2 : κ₂.2 = true → κ₁.2 = true) (h1' : κ₂'.1 = true → κ₁'.1 = true)
    (h2' : κ₂'.2 = true → κ₁'.2 = true) : piece p κ₁ κ₁' ⊆ piece p κ₂ κ₂' :=
  fun _ hz => ⟨kindDom_subset_kindDom p h1 h2 hz.1, kindDom_subset_kindDom p h1' h2' hz.2⟩

/-- The covering transformation `q` preserves every piece. -/
theorem mapsTo_shiftQ_piece (κ κ' : Kind) :
    Set.MapsTo (OrdCover.shiftQ : OrdCover p → OrdCover p) (piece p κ κ') (piece p κ κ') :=
  fun _ hz => hz

/-- The covering transformation `t` exchanges the kinds of a piece. -/
theorem mapsTo_shiftT_piece (κ κ' : Kind) :
    Set.MapsTo (OrdCover.shiftT : OrdCover p → OrdCover p) (piece p κ κ') (piece p κ' κ) :=
  fun _ hz => ⟨hz.2, hz.1⟩

/-- A complex number that is not one of the real numbers `p j` is off the real axis or off the
vertical lines through them. -/
theorem mem_kindDom_or_of_ne {x : ℂ} (hx : ∀ j, x ≠ p j) :
    x ∈ kindDom p (true, false) ∨ x ∈ kindDom p (false, true) := by
  by_cases him : x.im = 0
  · refine Or.inr ⟨fun h => absurd h (by simp), fun _ j hre => hx j ?_⟩
    exact Complex.ext (by simpa using hre) (by simpa using him)
  · exact Or.inl ⟨fun _ => him, fun h => absurd h (by simp)⟩

/-- Every complex number lies in the domain of the kind that asks for nothing. -/
theorem mem_kindDom_false (x : ℂ) : x ∈ kindDom p (false, false) :=
  ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩

/-- **The two covers of the cover.**  The first point of a pair is off the real axis or off the
vertical lines through the punctures, and so is the second point: this gives two covers of the
cover by two open sets each, and the four sets meet in the piece over the pairs of chambers. -/
theorem isDoubleCover_piece :
    IsDoubleCover (piece p (true, true) (true, true))
      (piece p (true, false) (false, false)) (piece p (false, true) (false, false))
      (piece p (false, false) (true, false)) (piece p (false, false) (false, true))
      Set.univ where
  isOpen_left := isOpen_piece p _ _
  isOpen_right := isOpen_piece p _ _
  isOpen_left' := isOpen_piece p _ _
  isOpen_right' := isOpen_piece p _ _
  union_eq := by
    refine Set.eq_univ_of_forall fun z => ?_
    rcases mem_kindDom_or_of_ne p z.fst_ne with h | h
    · exact Or.inl ⟨h, mem_kindDom_false p _⟩
    · exact Or.inr ⟨h, mem_kindDom_false p _⟩
  union_eq' := by
    refine Set.eq_univ_of_forall fun z => ?_
    rcases mem_kindDom_or_of_ne p z.snd_ne with h | h
    · exact Or.inl ⟨mem_kindDom_false p _, h⟩
    · exact Or.inr ⟨mem_kindDom_false p _, h⟩
  inter_eq := by
    rw [piece_inter, piece_inter, piece_inter]
    rfl

end Leray

end Braid
