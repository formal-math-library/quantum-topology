/-
Levels with vertical strands beside them come from smaller levels.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LevelPicture

/-!
# Levels without the vertical strands beside them

A level whose picture has vertical strands on the right or on the left of its piece is a smaller
level with a word beside it.

## Main results

* `Kontsevich.Level.exists_eq_onRight`, `Kontsevich.Level.exists_eq_onLeft`.
-/

open Diagram (Elementary)
open Diagram.Sliced (orientedRow)

namespace Diagram

/-- Directions that fit a row with vertical strands on its right. -/
theorem exists_eq_append_of_orientedRow {n : ℕ} : ∀ (s : List Elementary) (t b : List Bool),
    orientedRow (s ++ List.replicate n .id) t b = true →
      ∃ t' b' c, t = t' ++ c ∧ b = b' ++ c ∧ c.length = n ∧ orientedRow s t' b' = true
  | [], t, b, h => by
    obtain ⟨h1, h2, h3⟩ := orientedRow_replicate h
    refine ⟨[], [], t, rfl, List.ext_getElem (h2.trans h1.symm) fun i hi hi' => ?_, h1, rfl⟩
    rw [← List.getD_eq_getElem b false hi, ← h3 i, List.getD_eq_getElem t false (h1 ▸ h2 ▸ hi)]
    rfl
  | .id :: s, x :: t, y :: b, h => by
    simp only [List.cons_append, orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨t', b', c, rfl, rfl, hc, h'⟩ := exists_eq_append_of_orientedRow s t b h
    exact ⟨x :: t', x :: b', c, rfl, rfl, hc, by simpa [orientedRow] using h'⟩
  | .crossPos :: s, x₀ :: x₁ :: t, y₀ :: y₁ :: b, h => by
    simp only [List.cons_append, orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨t', b', c, rfl, rfl, hc, h'⟩ := exists_eq_append_of_orientedRow s t b h
    exact ⟨x₀ :: x₁ :: t', x₁ :: x₀ :: b', c, rfl, rfl, hc, by simpa [orientedRow] using h'⟩
  | .crossNeg :: s, x₀ :: x₁ :: t, y₀ :: y₁ :: b, h => by
    simp only [List.cons_append, orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨t', b', c, rfl, rfl, hc, h'⟩ := exists_eq_append_of_orientedRow s t b h
    exact ⟨x₀ :: x₁ :: t', x₁ :: x₀ :: b', c, rfl, rfl, hc, by simpa [orientedRow] using h'⟩
  | .max :: s, t, y₀ :: y₁ :: b, h => by
    simp only [List.cons_append, orientedRow, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨hy, h⟩ := h
    obtain ⟨t', b', c, rfl, rfl, hc, h'⟩ := exists_eq_append_of_orientedRow s t b h
    exact ⟨t', y₀ :: y₁ :: b', c, rfl, rfl, hc, by simpa [orientedRow, hy] using h'⟩
  | .min :: s, x₀ :: x₁ :: t, b, h => by
    simp only [List.cons_append, orientedRow, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨hx, h⟩ := h
    obtain ⟨t', b', c, rfl, rfl, hc, h'⟩ := exists_eq_append_of_orientedRow s t b h
    exact ⟨x₀ :: x₁ :: t', b', c, rfl, rfl, hc, by simpa [orientedRow, hx] using h'⟩

/-- Directions that fit a row with vertical strands on its left. -/
theorem exists_eq_append_of_orientedRow_replicate {s : List Elementary} :
    ∀ {n : ℕ} {t b : List Bool}, orientedRow (List.replicate n .id ++ s) t b = true →
      ∃ c t' b', t = c ++ t' ∧ b = c ++ b' ∧ c.length = n ∧ orientedRow s t' b' = true
  | 0, t, b, h => ⟨[], t, b, rfl, rfl, rfl, h⟩
  | n + 1, x :: t, y :: b, h => by
    simp only [List.replicate_succ, List.cons_append, orientedRow, Bool.and_eq_true,
      beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨c, t', b', rfl, rfl, hc, h'⟩ := exists_eq_append_of_orientedRow_replicate h
    exact ⟨x :: c, t', b', rfl, rfl, congrArg (· + 1) hc, h'⟩

end Diagram

namespace Kontsevich.Level

open FiniteTypeFoundations FiniteTypeFoundations.QTangleDecomposition

/-- A word whose brackets are those of a product is a product. -/
theorem exists_eq_mul_of_unsigned {w : NonAssocWord Bool} {u v : NonAssocWord Unit}
    (h : unsigned w = u * v) : ∃ w₁ w₂, w = w₁ * w₂ ∧ unsigned w₁ = u ∧ unsigned w₂ = v := by
  obtain ⟨f, hf, -⟩ := exists_signing
  have hlen : (signList w).length = u.length + v.length := by
    rw [length_signList, h]
    rcases u with _ | u <;> rcases v with _ | v
    exacts [rfl, (Nat.zero_add _).symm, rfl, rfl]
  obtain ⟨h1, h1'⟩ := hf u ((signList w).take u.length) (by simp [hlen])
  obtain ⟨h2, h2'⟩ := hf v ((signList w).drop u.length) (by simp [hlen])
  exact ⟨_, _, word_ext (by rw [unsigned_mul, h1, h2, h])
    (by rw [signList_mul, h1', h2', List.take_append_drop]), h1, h2⟩

/-- A level with vertical strands on its right comes from the level without them. -/
theorem exists_eq_onRight {l : Level} {s : Shape} {u : FreeMagma Unit}
    (h : l.shape = s.padRight u) : ∃ (l' : Level) (w : NonAssocWord Bool),
      l'.shape = s ∧ l = l'.onRight w := by
  obtain ⟨shape, top, bottom, ht, hb, ho⟩ := l
  obtain rfl : shape = _ := h
  obtain ⟨t, w, rfl, ht₁, hw⟩ := exists_eq_mul_of_unsigned (ht.trans (Shape.padRight_words u s).1)
  obtain ⟨b, w', rfl, hb₁, hw'⟩ :=
    exists_eq_mul_of_unsigned (hb.trans (Shape.padRight_words u s).2)
  have hs := ho
  rw [(Shape.isPadding_padRight u s).row, List.replicate_zero, List.nil_append, signList_mul,
    signList_mul] at hs
  obtain ⟨t', b', c, e₁, e₂, hc, hs'⟩ := Diagram.exists_eq_append_of_orientedRow _ _ _ hs
  have hlen {x : NonAssocWord Bool} (h : unsigned x = u) : (signList x).length = c.length := by
    rw [hc, length_signList, h]
    rfl
  obtain ⟨rfl, h₁⟩ := List.append_inj' e₁ (hlen hw)
  obtain ⟨rfl, h₂⟩ := List.append_inj' e₂ (hlen hw')
  obtain rfl : w = w' := word_ext (hw.trans hw'.symm) (h₁.trans h₂.symm)
  refine ⟨⟨s, t, b, ht₁, hb₁, hs'⟩, w, rfl, ?_⟩
  rcases w with _ | v
  · exact absurd hw WithOne.one_ne_coe
  · obtain rfl : FreeMagma.map (fun _ => ()) v = u := WithOne.coe_injective hw
    rfl

/-- A level with vertical strands on its left comes from the level without them. -/
theorem exists_eq_onLeft {l : Level} {s : Shape} {u : FreeMagma Unit}
    (h : l.shape = s.padLeft u) : ∃ (l' : Level) (w : NonAssocWord Bool),
      l'.shape = s ∧ l = l'.onLeft w := by
  obtain ⟨shape, top, bottom, ht, hb, ho⟩ := l
  obtain rfl : shape = _ := h
  obtain ⟨w, t, rfl, hw, ht₁⟩ := exists_eq_mul_of_unsigned (ht.trans (Shape.padLeft_words u s).1)
  obtain ⟨w', b, rfl, hw', hb₁⟩ :=
    exists_eq_mul_of_unsigned (hb.trans (Shape.padLeft_words u s).2)
  have hs := ho
  rw [(Shape.isPadding_padLeft u s).row, List.replicate_zero, List.append_nil, signList_mul,
    signList_mul] at hs
  obtain ⟨c, t', b', e₁, e₂, hc, hs'⟩ := Diagram.exists_eq_append_of_orientedRow_replicate hs
  have hlen {x : NonAssocWord Bool} (h : unsigned x = u) : (signList x).length = c.length := by
    rw [hc, length_signList, h]
    rfl
  obtain ⟨h₁, rfl⟩ := List.append_inj e₁ (hlen hw)
  obtain ⟨h₂, rfl⟩ := List.append_inj e₂ (hlen hw')
  obtain rfl : w = w' := word_ext (hw.trans hw'.symm) (h₁.trans h₂.symm)
  refine ⟨⟨s, t, b, ht₁, hb₁, hs'⟩, w, rfl, ?_⟩
  rcases w with _ | v
  · exact absurd hw WithOne.one_ne_coe
  · obtain rfl : FreeMagma.map (fun _ => ()) v = u := WithOne.coe_injective hw
    rfl

end Kontsevich.Level
