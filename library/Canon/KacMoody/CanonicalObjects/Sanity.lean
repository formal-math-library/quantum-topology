/-
Tests for the 1-morphisms of triples and the indecomposables up to shift.
-/
import Canon.KacMoody.CanonicalObjects
import Canon.Lemmas.KacMoody.CanonicalObjects

/-!
# Tests for `KacMoody.Sl2Completion`

Over the integers: the 1-morphism of a triple is indecomposable; on the line `n = b - a` the two
composites are isomorphic; off it the composite in the other order can decompose (`E F 1_1`);
and every class of indecomposables up to shift is the class of exactly one triple, which is
Corollary 9.12 of Lauda.
-/

namespace KacMoody.Sl2CompletionTests

open CategoryTheory CategoryTheory.Bicategory

open KacMoody.Sl2Completion

attribute [local instance] degree Limits.hasBinaryBiproducts_of_finite_biproducts

/-- `E^(a) F^(b) 1_n` is the candidate `E^(a) F^(b) 1_n {0}`. -/
theorem nonempty_powEF_iso (a b : ℕ) (n : ℤ) :
    Nonempty (powEF ℤ a b n ≅ Sl2.candEF n (n + 2 * a - 2 * b) ⟨(a, b, 0), rfl⟩) :=
  Sl2.nonempty_karComp_dividedPower 1 (-1) a b n _ _ _ _ _

/-- `F^(b) E^(a) 1_n` is the candidate `F^(b) E^(a) 1_n {0}`. -/
theorem nonempty_powFE_iso (a b : ℕ) (n : ℤ) :
    Nonempty (powFE ℤ a b n ≅ Sl2.candFE n (n + 2 * a - 2 * b) ⟨(a, b, 0), rfl⟩) :=
  Sl2.nonempty_karComp_dividedPower (-1) 1 b a n _ _ _ _ _

/-- The shift of a candidate `E^(a) F^(b) 1_n {s}` adds to `s`. -/
theorem nonempty_shiftBy_candEF (n m t : ℤ) (p : Sl2.Idx n m) :
    Nonempty ((shiftBy ℤ n m t).obj (Sl2.candEF n m p) ≅
      Sl2.candEF n m ⟨(p.1.1, p.1.2.1, p.1.2.2 + t), p.2⟩) :=
  Sl2.nonempty_shift_divObj _ n m ((Sl2.wtDiv_EF p.1.1 p.1.2.1 n).trans p.2) p.1.2.2 t

/-- The shift of a candidate `F^(b) E^(a) 1_n {s}` adds to `s`. -/
theorem nonempty_shiftBy_candFE (n m t : ℤ) (p : Sl2.Idx n m) :
    Nonempty ((shiftBy ℤ n m t).obj (Sl2.candFE n m p) ≅
      Sl2.candFE n m ⟨(p.1.1, p.1.2.1, p.1.2.2 + t), p.2⟩) :=
  Sl2.nonempty_shift_divObj _ n m ((Sl2.wtDiv_FE p.1.1 p.1.2.1 n).trans p.2) p.1.2.2 t

/-- Property. The 1-morphism of every triple is indecomposable. -/
theorem indecomposable (a b : ℕ) (n : ℤ) : Indecomposable (canonicalObject ℤ a b n) := by
  rcases le_or_gt n ((b : ℤ) - a) with hnm | hnm
  · obtain ⟨e⟩ := nonempty_powEF_iso a b n
    rw [show canonicalObject ℤ a b n = powEF ℤ a b n from if_pos hnm]
    have hX := Sl2.indecomposable_candEF (by linarith) (⟨(a, b, 0), rfl⟩ : Sl2.Idx n _)
    exact ⟨fun h => hX.1 (h.of_iso e.symm), fun Y Z i => hX.2 Y Z (e.symm ≪≫ i)⟩
  · obtain ⟨e⟩ := nonempty_powFE_iso a b n
    rw [show canonicalObject ℤ a b n = powFE ℤ a b n from if_neg (not_le.mpr hnm)]
    have hX := Sl2.indecomposable_candFE (by linarith) (⟨(a, b, 0), rfl⟩ : Sl2.Idx n _)
    exact ⟨fun h => hX.1 (h.of_iso e.symm), fun Y Z i => hX.2 Y Z (e.symm ≪≫ i)⟩

/-- Value. The triples `(0, 0, n)` and `(1, 0, -1)` give non-zero 1-morphisms, `1_n` and
`E 1_{-1}`. -/
theorem not_isZero_zero_one :
    (∀ n, ¬ Limits.IsZero (canonicalObject ℤ 0 0 n)) ∧
      ¬ Limits.IsZero (canonicalObject ℤ 1 0 (-1)) :=
  ⟨fun n => (indecomposable 0 0 n).1, (indecomposable 1 0 (-1)).1⟩

/-- Non-example. The composite `E F 1_1`, which is not the one chosen for `(1, 1, 1)`, is not
indecomposable: it splits off `1_1`. -/
theorem not_indecomposable_powEF : ¬ Indecomposable (powEF ℤ 1 1 1) := by
  intro hX
  obtain ⟨e⟩ := nonempty_powEF_iso 1 1 1
  exact Sl2.not_indecomposable_candEF_one
    ⟨fun h => hX.1 (h.of_iso e), fun Y Z i => hX.2 Y Z (e ≪≫ i)⟩

/-- Value. On the line `n = b - a` the two composites are isomorphic. -/
theorem nonempty_iso_of_eq (a b : ℕ) :
    Nonempty (powEF ℤ a b ((b : ℤ) - a) ≅ powFE ℤ a b ((b : ℤ) - a)) := by
  obtain ⟨e⟩ := nonempty_powEF_iso a b ((b : ℤ) - a)
  obtain ⟨e'⟩ := nonempty_powFE_iso a b ((b : ℤ) - a)
  obtain ⟨i⟩ := Sl2.nonempty_candEF_iso_candFE (n := (b : ℤ) - a)
    (m := (b : ℤ) - a + 2 * a - 2 * b) (by ring) ⟨(a, b, 0), rfl⟩
  exact ⟨e ≪≫ i ≪≫ e'.symm⟩

/-- Property. An indecomposable 1-morphism is isomorphic to exactly one candidate of the family
selected by the sign of `n + m`. -/
theorem existsUnique_iso_cand (n m : ℤ) (P : Hom ℤ n m) (hP : Indecomposable P) :
    ∃! p : Sl2.Idx n m, Nonempty (P ≅
      if n + m ≤ 0 then Sl2.candEF n m p else Sl2.candFE n m p) := by
  rcases le_or_gt (n + m) 0 with hnm | hnm
  · simp only [if_pos hnm]
    obtain ⟨p, ⟨e⟩⟩ := Sl2.exists_iso_candEF hnm P hP
    exact ⟨p, ⟨e⟩, fun q ⟨e'⟩ => Sl2.eq_of_iso_candEF hnm (e'.symm ≪≫ e)⟩
  · simp only [if_neg (not_le.mpr hnm)]
    obtain ⟨p, ⟨e⟩⟩ := Sl2.exists_iso_candFE hnm.le P hP
    exact ⟨p, ⟨e⟩, fun q ⟨e'⟩ => Sl2.eq_of_iso_candFE hnm.le (e'.symm ≪≫ e)⟩

/-- The exponents of the candidate to which an indecomposable 1-morphism is isomorphic. -/
noncomputable def exponents (n m : ℤ) (P : {P : Hom ℤ n m // Indecomposable P}) : ℕ × ℕ :=
  ((existsUnique_iso_cand n m P.1 P.2).choose.1.1,
    (existsUnique_iso_cand n m P.1 P.2).choose.1.2.1)

/-- Property. The exponents are the same for shift-related 1-morphisms. -/
theorem exponents_eq {n m : ℤ} {P Q : {P : Hom ℤ n m // Indecomposable P}}
    (h : ShiftRelated ℤ P Q) : exponents n m P = exponents n m Q := by
  obtain ⟨t, ⟨e⟩⟩ := h
  obtain ⟨eq⟩ := (existsUnique_iso_cand n m Q.1 Q.2).choose_spec.1
  rcases hq : (existsUnique_iso_cand n m Q.1 Q.2).choose with ⟨⟨a, b, s⟩, hab⟩
  rw [hq] at eq
  have key : Nonempty (P.1 ≅ if n + m ≤ 0 then Sl2.candEF n m ⟨(a, b, s + t), hab⟩
      else Sl2.candFE n m ⟨(a, b, s + t), hab⟩) := by
    split_ifs with hnm
    · simp only [if_pos hnm] at eq
      obtain ⟨e'⟩ := nonempty_shiftBy_candEF n m t ⟨(a, b, s), hab⟩
      exact ⟨e ≪≫ (shiftBy ℤ n m t).mapIso eq ≪≫ e'⟩
    · simp only [if_neg hnm] at eq
      obtain ⟨e'⟩ := nonempty_shiftBy_candFE n m t ⟨(a, b, s), hab⟩
      exact ⟨e ≪≫ (shiftBy ℤ n m t).mapIso eq ≪≫ e'⟩
  have := ((existsUnique_iso_cand n m P.1 P.2).choose_spec.2 _ key).symm
  simp only [exponents, this, hq]

/-- Value. Corollary 9.12: every class of indecomposables up to shift is the class of the
1-morphism of exactly one triple. -/
theorem existsUnique_triple (x : IndecomposableClass ℤ) :
    ∃! p : ℕ × ℕ × ℤ, ∃ h : Indecomposable (canonicalObject ℤ p.1 p.2.1 p.2.2),
      (⟨p.2.2, p.2.2 + 2 * p.1 - 2 * p.2.1,
        Quot.mk _ ⟨canonicalObject ℤ p.1 p.2.1 p.2.2, h⟩⟩ : IndecomposableClass ℤ) = x := by
  let g : IndecomposableClass ℤ → ℕ × ℕ × ℤ := fun x =>
    ((Quot.lift (exponents x.1 x.2.1) (fun _ _ => exponents_eq) x.2.2).1,
      (Quot.lift (exponents x.1 x.2.1) (fun _ _ => exponents_eq) x.2.2).2, x.1)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨n, m, x⟩ := x
    induction x using Quot.ind with
    | mk P =>
      obtain ⟨⟨⟨a, b, s⟩, hab⟩, ⟨e⟩, -⟩ := existsUnique_iso_cand n m P.1 P.2
      obtain rfl : n + 2 * (a : ℤ) - 2 * (b : ℤ) = m := hab
      refine ⟨(a, b, n), indecomposable a b n, ?_⟩
      refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Quot.sound ?_).symm)))
      refine ⟨s, ?_⟩
      by_cases hnm : n ≤ (b : ℤ) - a
      · rw [if_pos (by linarith)] at e
        obtain ⟨i⟩ := nonempty_powEF_iso a b n
        obtain ⟨i'⟩ := nonempty_shiftBy_candEF n _ s ⟨(a, b, 0), rfl⟩
        show Nonempty (P.1 ≅ (shiftBy ℤ n _ s).obj (canonicalObject ℤ a b n))
        rw [show canonicalObject ℤ a b n = powEF ℤ a b n from if_pos hnm]
        exact ⟨e ≪≫ eqToIso (by simp) ≪≫ i'.symm ≪≫ ((shiftBy ℤ n _ s).mapIso i).symm⟩
      · rw [if_neg (by linarith)] at e
        obtain ⟨i⟩ := nonempty_powFE_iso a b n
        obtain ⟨i'⟩ := nonempty_shiftBy_candFE n _ s ⟨(a, b, 0), rfl⟩
        show Nonempty (P.1 ≅ (shiftBy ℤ n _ s).obj (canonicalObject ℤ a b n))
        rw [show canonicalObject ℤ a b n = powFE ℤ a b n from if_neg hnm]
        exact ⟨e ≪≫ eqToIso (by simp) ≪≫ i'.symm ≪≫ ((shiftBy ℤ n _ s).mapIso i).symm⟩
  · have hg : ∀ (p : ℕ × ℕ × ℤ) (h : Indecomposable (canonicalObject ℤ p.1 p.2.1 p.2.2)),
        g ⟨p.2.2, p.2.2 + 2 * p.1 - 2 * p.2.1,
          Quot.mk _ ⟨canonicalObject ℤ p.1 p.2.1 p.2.2, h⟩⟩ = p := by
      rintro ⟨a, b, n⟩ hh
      have key : Nonempty (Iso (C := Hom ℤ n _) (canonicalObject ℤ a b n)
          (if n + (n + 2 * a - 2 * b) ≤ 0 then Sl2.candEF n _ ⟨(a, b, 0), rfl⟩
          else Sl2.candFE n _ ⟨(a, b, 0), rfl⟩)) := by
        by_cases hnm : n ≤ (b : ℤ) - a
        · rw [show canonicalObject ℤ a b n = powEF ℤ a b n from if_pos hnm, if_pos (by linarith)]
          exact nonempty_powEF_iso a b n
        · rw [show canonicalObject ℤ a b n = powFE ℤ a b n from if_neg hnm, if_neg (by linarith)]
          exact nonempty_powFE_iso a b n
      have := ((existsUnique_iso_cand n _ _ hh).choose_spec.2 _ key).symm
      simp only [g, exponents, this]
    rintro p q ⟨hp, rfl⟩ ⟨hq, e⟩
    exact ((hg q hq).symm.trans (congrArg g e) |>.trans (hg p hp)).symm

end KacMoody.Sl2CompletionTests
