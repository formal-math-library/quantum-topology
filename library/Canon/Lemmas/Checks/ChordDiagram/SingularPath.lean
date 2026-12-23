/-
The chord diagrams of singular paths in a punctured plane.
-/
import Canon.Lemmas.ChordDiagram.OfSingularBraid

/-!
# Chord diagrams of singular paths

A singular path in the plane with `m` punctures is a braid with double points on `m + 1` strands
of which only the last strand moves. The chord diagrams of singular paths are the horizontal chord
diagrams all of whose chords have one end on the last strand.

## Main definitions

* `Checks.SingularPath.IsPath`: the braids with double points of which only the last strand moves.

## Main results

* `Checks.SingularPath.image_chordDiagram`: the chord diagrams of closed singular paths.
-/

open ChordDiagram Braid Braid.SingularBraidMonoid

namespace Checks.SingularPath

variable {m : ℕ}

/-- The braid with double points `x` on `m + 1` strands can be drawn so that every crossing and
every double point is one of the last strand with another one. At the end the last strand is at the
position `p`; for the last position this is a singular path in the plane with `m` punctures, the
punctures being the other strands, which keep their order and can be made vertical. -/
inductive IsPath : Fin (m + 1) → SingularBraidMonoid (m + 1) → Prop
  | one : IsPath (Fin.last m) 1
  | crossing {p q : Fin (m + 1)} {x : SingularBraidMonoid (m + 1)} {i : Fin m}
      (hi : s(p, q) = s(i.castSucc, i.succ)) {b : BraidGroup (m + 1)}
      (hb : b = BraidGroup.σ (n := m + 1) i ∨ b = (BraidGroup.σ (n := m + 1) i)⁻¹)
      (h : IsPath p x) : IsPath q (x * ofBraid (m + 1) b)
  | double {p q : Fin (m + 1)} {x : SingularBraidMonoid (m + 1)} {i : Fin m}
      (hi : s(p, q) = s(i.castSucc, i.succ)) (h : IsPath p x) :
      IsPath q (x * τ (n := m + 1) i)

/-- The exchange of two neighbouring positions, one of which is that of the last strand, does not
change the order of the other strands. -/
theorem swap_succAbove {p q : Fin (m + 1)} {i : Fin m} (hi : s(p, q) = s(i.castSucc, i.succ)) :
    Equiv.swap i.castSucc i.succ q = p ∧
      ∀ a, Equiv.swap i.castSucc i.succ (q.succAbove a) = p.succAbove a := by
  rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨Equiv.swap_apply_right _ _, fun a => ?_⟩
    rw [Equiv.swap_apply_def]
    simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp_all <;> omega
  · refine ⟨Equiv.swap_apply_left _ _, fun a => ?_⟩
    rw [Equiv.swap_apply_def]
    simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp_all <;> omega

/-- Where the strands end. -/
theorem IsPath.toPerm {p : Fin (m + 1)} {x : SingularBraidMonoid (m + 1)} (h : IsPath p x) :
    toPerm (m + 1) x p = Fin.last m ∧ ∀ a, toPerm (m + 1) x (p.succAbove a) = a.castSucc := by
  induction h with
  | one => simp
  | @crossing p q x i hi b hb _ ih =>
    have hb' : BraidGroup.toPerm (m + 1) b = Equiv.swap i.castSucc i.succ := by
      rcases hb with rfl | rfl
      exacts [BraidGroup.toPerm_σ_eq_swap (n := m + 1) i, BraidGroup.toPerm_σ_inv (n := m + 1) i]
    obtain ⟨h1, h2⟩ := swap_succAbove hi
    rw [map_mul, toPerm_ofBraid, hb']
    exact ⟨by rw [Equiv.Perm.mul_apply, h1, ih.1],
      fun a => by rw [Equiv.Perm.mul_apply, h2, ih.2]⟩
  | @double p q x i hi _ ih =>
    have hb' : SingularBraidMonoid.toPerm (m + 1) (τ (n := m + 1) i) =
        Equiv.swap i.castSucc i.succ :=
      (toPerm_τ (n := m + 1) i).trans (BraidGroup.toPerm_σ_eq_swap (n := m + 1) i)
    obtain ⟨h1, h2⟩ := swap_succAbove hi
    rw [map_mul, hb']
    exact ⟨by rw [Equiv.Perm.mul_apply, h1, ih.1],
      fun a => by rw [Equiv.Perm.mul_apply, h2, ih.2]⟩

/-- A double point adds a chord between the last strand and the strand that it meets. -/
theorem IsPath.chordDiagram_mul_τ (k : Type*) [CommRing k] {p q : Fin (m + 1)}
    {x : SingularBraidMonoid (m + 1)} {i : Fin m} (hi : s(p, q) = s(i.castSucc, i.succ))
    (h : IsPath p x) :
    chordDiagram k (m + 1) (x * τ (n := m + 1) i) =
      chordDiagram k (m + 1) x *
        HorizontalAlgebra.chord k i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne := by
  refine (SingularBraidMonoid.chordDiagram_mul_τ k (n := m + 1) x i).trans (congrArg _ ?_)
  obtain ⟨h1, h2⟩ := h.toPerm
  refine congrArg (HorizontalAlgebra.ι k) (Subtype.ext ?_)
  show s(SingularBraidMonoid.toPerm (m + 1) x i.castSucc,
    SingularBraidMonoid.toPerm (m + 1) x i.succ) = s(i.castSucc, Fin.last m)
  rcases Sym2.eq_iff.1 hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have h3 := h2 i
    rw [Fin.succAbove_castSucc_self] at h3
    rw [h1, h3, Sym2.eq_swap]
  · have h3 := h2 i
    rw [Fin.succAbove_succ_self] at h3
    rw [h1, h3]

/-- The last strand can be moved to any position without further double points. -/
theorem IsPath.exists_isPath (k : Type*) [CommRing k] {p : Fin (m + 1)}
    {x : SingularBraidMonoid (m + 1)} (h : IsPath p x) (q : Fin (m + 1)) :
    ∃ y, IsPath q y ∧ chordDiagram k (m + 1) y = chordDiagram k (m + 1) x := by
  have up : ∀ (p : Fin (m + 1)) (x : SingularBraidMonoid (m + 1)), IsPath p x →
      ∃ y, IsPath (Fin.last m) y ∧ chordDiagram k (m + 1) y = chordDiagram k (m + 1) x := by
    intro p
    induction p using Fin.reverseInduction with
    | last => exact fun x h => ⟨x, h, rfl⟩
    | cast i ih =>
      intro x h
      obtain ⟨y, hy, hxy⟩ := ih _ (.crossing rfl (.inl rfl) h)
      exact ⟨y, hy, hxy.trans (chordDiagram_mul_ofBraid k _ _)⟩
  obtain ⟨x', hx', hxx'⟩ := up p x h
  rw [← hxx']
  induction q using Fin.reverseInduction with
  | last => exact ⟨x', hx', rfl⟩
  | cast i ih =>
    obtain ⟨y, hy, hxy⟩ := ih
    exact ⟨_, .crossing Sym2.eq_swap (.inl rfl) hy, (chordDiagram_mul_ofBraid k _ _).trans hxy⟩

/-- **The chord diagrams of singular paths.** The chord diagrams of the closed singular paths in
the plane with `m` punctures are the horizontal chord diagrams on `m + 1` strands all of whose
chords have one end on the last strand, that is, the products of the `m` diagrams with one such
chord. -/
theorem image_chordDiagram (k : Type*) [CommRing k] (m : ℕ) :
    chordDiagram k (m + 1) '' {x | IsPath (Fin.last m) x} =
      Set.range fun w : List (Fin m) => (w.map fun i => HorizontalAlgebra.chord k i.castSucc
        (Fin.last m) (Fin.castSucc_lt_last i).ne).prod := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have key : ∀ {p : Fin (m + 1)} {x : SingularBraidMonoid (m + 1)}, IsPath p x →
        ∃ w : List (Fin m), (w.map fun i => HorizontalAlgebra.chord k i.castSucc
          (Fin.last m) (Fin.castSucc_lt_last i).ne).prod = chordDiagram k (m + 1) x := by
      intro p x h
      induction h with
      | one => exact ⟨[], (chordDiagram_one k).symm⟩
      | crossing hi hb _ ih =>
        obtain ⟨w, hw⟩ := ih
        exact ⟨w, hw.trans (chordDiagram_mul_ofBraid k _ _).symm⟩
      | @double p q x i hi h ih =>
        obtain ⟨w, hw⟩ := ih
        exact ⟨w ++ [i], by rw [h.chordDiagram_mul_τ k hi, ← hw]; simp⟩
    exact key hx
  · rintro _ ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil => exact ⟨1, .one, chordDiagram_one k⟩
    | append_singleton w i ih =>
      obtain ⟨x, hx, hxw⟩ := ih
      obtain ⟨y, hy, hxy⟩ := IsPath.exists_isPath k hx i.castSucc
      obtain ⟨z, hz, hyz⟩ := IsPath.exists_isPath k (.double rfl hy) (Fin.last m)
      refine ⟨z, hz, ?_⟩
      rw [hyz, hy.chordDiagram_mul_τ k rfl, hxy, hxw]
      simp

end Checks.SingularPath
