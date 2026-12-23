/-
The chord diagram of the marked word of a marked family of polygonal knots.
-/
import Canon.Lemmas.Braid.ConfLoop.StrandOrder
import Canon.Lemmas.Braid.MarkedFamily
import Canon.Lemmas.Braid.MarkedWord.Sheets

/-!
# The chord diagram of the marked word of a marked family of polygonal knots

The corners of a marked family of polygonal knots are the closures of the braid words of one
marked word (`PolyLink.IsMarkedFamily.exists_markedWord_strands`). This file reads the chord
diagram of that word from the knot (`PolyLink.IsMarkedFamily.exists_markedWord_chord`): the
strands of the word form one cycle, and its chord diagram is the diagram of the parameters,
along the path of the knot, of the two points over every marked crossing.

The slots of the word are numbered along the closed strand by the strands of the knot at the
base angle, so that the feet of the chords come in the lexicographic order of the number of the
strand through the point and the angle of the marked crossing
(`Braid.MarkedWord.IsMarked.chordDiagramFrom_eq_of_sheets`); the parameters of the points, read
in the period that starts at the parameter of the base angle, come in the same order
(`Braid.IsAngle.strandParam_le_iff`).
-/

open PolyLink Real Set

namespace PolyLink

open Braid

variable {k : ℕ}

/-- **The marked word of a marked family of polygonal knots, with its chord diagram.** The
corners of a marked family of polygonal knots with `k` marked crossings are closed braids on
the same number of strands, and there is one marked word, with every mark on exactly one letter
and with the strands forming one cycle, such that the braid of every corner `ε` is conjugate to
the braid of the word in which the letter with the mark `l` has the sign `ε l`, and such that
the chord diagram of the word is the diagram of any parameters `u l true`, `u l false` at which
the path of the knot passes through the two points over the `l`-th marked crossing. -/
theorem IsMarkedFamily.exists_markedWord_chord {P : PolyLink 1}
    {S : (Fin k → Bool) → R3 → R3} {X c : Fin k → R3} {up : Fin k → Bool}
    (h : P.IsMarkedFamily S X c up) (u : Fin k → Bool → ℝ)
    (hu : ∀ l b, SameProj (polyPath P 0 (u l b)) (c l))
    (hne : ∀ l, polyPath P 0 (u l true) ≠ polyPath P 0 (u l false)) :
    ∃ (N : ℕ) (w : MarkedWord (N + 1) k) (k₀ : Fin (N + 1)), w.IsMarked ∧
      (∀ s, w.perm.SameCycle k₀ s) ∧ w.chordDiagramFrom k₀ = Vassiliev.paramDiagram u ∧
      ∀ ε, ∃ g : BraidGroup (N + 1), Braids (P.mapVertices (S ε)) ⟨N + 1, g⟩ ∧
        IsConj g (BraidGroup.mk (N + 1) (FreeGroup.mk (w.resolve ε))) := by
  classical
  have hPne : ∀ i, P i ≠ [] := fun i =>
    List.length_pos_iff.1 (by have := h.embedded.three_le i; omega)
  have hwind := isWinding_polyPath h.embedded h.pos
  obtain ⟨d, Θ, hΘ⟩ := hwind.exists_isAngle
  obtain ⟨N, w, κ, φ, θ, aX, ac, hw, hθm, hθinj, hpX, hpc, hord, hperm, hslot, H⟩ :=
    h.exists_markedWord_strands Nat.one_pos hΘ
  have hcard : d 0 = N + 1 := by
    have h1 := Fintype.card_congr κ
    simpa [Fintype.card_sigma] using h1
  -- the strands of the knot are numbered by their sheets
  have hlt : ∀ a : Σ i : Fin 1, Fin (d i), a.2.val < d 0 := by
    rintro ⟨i, j⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact j.isLt
  set sheet : (Σ i : Fin 1, Fin (d i)) → Fin (d 0) := fun a => ⟨a.2.val, hlt a⟩ with hsheet
  have hmk : ∀ a : Σ i : Fin 1, Fin (d i), (⟨0, sheet a⟩ : Σ i : Fin 1, Fin (d i)) = a := by
    rintro ⟨i, j⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have hptX : ∀ l, polyPath P 0 (strandParam d Θ ⟨0, sheet (aX l)⟩ (θ l)) = X l := fun l => by
    have h1 := hpX l
    rw [Subsingleton.elim (aX l).1 0] at h1
    rw [hmk]
    exact h1
  have hptc : ∀ l, polyPath P 0 (strandParam d Θ ⟨0, sheet (ac l)⟩ (θ l)) = c l := fun l => by
    have h1 := hpc l
    rw [Subsingleton.elim (ac l).1 0] at h1
    rw [hmk]
    exact h1
  -- the slots of the word, numbered along the closed strand
  set slot : Fin (N + 1) → Fin (N + 1) := fun j => κ ⟨0, Fin.cast hcard.symm j⟩ with hslotdef
  have hinj : Function.Injective slot := by
    intro j j' hjj
    have h1 := congrArg (fun a : Σ i : Fin 1, Fin (d i) => a.2.val) (κ.injective hjj)
    exact Fin.ext h1
  have hslotperm : ∀ j, w.perm (slot j) = slot (j + 1) := by
    intro j
    show w.perm (κ ⟨0, Fin.cast hcard.symm j⟩) = κ ⟨0, Fin.cast hcard.symm (j + 1)⟩
    rw [hperm]
    congr 1
    show (⟨0, finRotate (d 0) (Fin.cast hcard.symm j)⟩ : Σ i : Fin 1, Fin (d i)) = _
    congr 1
    apply Fin.ext
    rw [AngularStrands.val_finRotate, Fin.val_cast, Fin.val_cast, Fin.val_add, Fin.val_one',
      Nat.add_mod_mod, hcard]
  have hslotsheet : ∀ a : Σ i : Fin 1, Fin (d i), slot (Fin.cast hcard (sheet a)) = κ a := by
    intro a
    show κ ⟨0, Fin.cast hcard.symm (Fin.cast hcard (sheet a))⟩ = κ a
    congr 1
    exact hmk a
  -- the strands through the points of the given parameters
  have hmem : ∀ t, polyPath P 0 t ∈ P.carrier := fun t => by
    rw [← iUnion_range_polyPath hPne]
    exact mem_iUnion.2 ⟨0, t, rfl⟩
  have hXc : ∀ l s, polyPath P 0 (u l s) = X l ∨ polyPath P 0 (u l s) = c l := fun l s =>
    h.eq_or_eq l _ (hmem _) ((hu l s).trans (h.sameProj_X l).symm)
  have hq2 : ∀ l, polyPath P 0 (u l false) = X l ↔ ¬ polyPath P 0 (u l true) = X l := by
    intro l
    constructor
    · intro h1 h2
      exact hne l (h2.trans h1.symm)
    · intro h1
      have h2 := (hXc l true).resolve_left h1
      exact (hXc l false).resolve_right fun h3 => hne l (h2.trans h3.symm)
  set B : Fin k → Bool → Σ i : Fin 1, Fin (d i) :=
    fun l s => if polyPath P 0 (u l s) = X l then aX l else ac l with hB
  have hBpt : ∀ l s, polyPath P 0 (u l s) =
      polyPath P 0 (strandParam d Θ ⟨0, sheet (B l s)⟩ (θ l)) := by
    intro l s
    by_cases hq : polyPath P 0 (u l s) = X l
    · simp only [hB, if_pos hq]
      rw [hptX l, hq]
    · simp only [hB, if_neg hq]
      rw [hptc l]
      exact (hXc l s).resolve_left hq
  have hθIco : ∀ l, θ l ∈ Ico φ (φ + 2 * π) := fun l => ⟨(hθm l).1.le, (hθm l).2⟩
  obtain ⟨hcyc, hdiag⟩ := hw.chordDiagramFrom_eq_of_sheets hinj hslotperm
    (fun l s => Fin.cast hcard (sheet (B l s)))
    (fun l hl => by
      obtain ⟨h1, h2⟩ := hslot l hl
      rw [h1, h2, hslotsheet, hslotsheet]
      by_cases hq : polyPath P 0 (u l true) = X l
      · cases up l <;> simp [hB, hq, hq2]
      · cases up l <;> simp [hB, hq, hq2])
    θ
    (fun l l' => ⟨hord l l', fun h1 => by
      by_contra h2
      rcases (not_lt.1 h2).lt_or_eq with h3 | h3
      · have := hord l' l h3
        omega
      · rw [hθinj h3] at h1
        exact lt_irrefl _ h1⟩)
    u (Function.invFun (Θ 0) φ)
    (fun l s l' s' => by
      rw [hΘ.toIcoMod_eq_strandParam hwind 0 _ (hθIco l) (hBpt l s),
        hΘ.toIcoMod_eq_strandParam hwind 0 _ (hθIco l') (hBpt l' s'),
        hΘ.strandParam_le_iff 0 _ _ (hθIco l) (hθIco l')]
      rw [Fin.cast_lt_cast, Fin.cast_inj])
  exact ⟨N, w, slot 0, hw, hcyc, hdiag, H⟩

end PolyLink
