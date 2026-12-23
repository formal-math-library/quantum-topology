/-
Caps with straight strands added, with the numbers of end points named freely.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadCrossings
import Canon.Lemmas.BarNatan.JonesWenzl.FarCommutation
import Canon.Lemmas.BarNatan.JonesWenzl.SlideSound
import Canon.Lemmas.TemperleyLieb.CapAt

/-!
# Caps with added strands

Adding strands to a cap gives the cap at the moved place.  The numbers of points on the two edges
are only equal to the expected ones up to arithmetic, so caps and complexes of words carry the
proofs of these equalities.

## Main definitions

* `BarNatan.capTo`: the cap with `M` top points, given `N - 2 = M`.
* `BarNatan.wordTo`: the complex of a word from `P` to `Q` points, given `P = Q`.

## Main results

* `BarNatan.nonempty_padArcs_capTo`, `BarNatan.nonempty_padRight_capTo`,
  `BarNatan.nonempty_padLeft_capTo`: caps with added strands.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R]

/-- The cap at `i`, `i + 1` as a tangle from `N` to `M = N - 2` points. -/
def capTo {N M : ℕ} (h : N - 2 = M) (i : ℕ) (hi : i + 1 < N) : Diagram N M :=
  h ▸ capDiagram N i hi

variable (R) in
/-- The cap at `i`, shifted by `t`, in degree `r`, from `N` to `M = N - 2` points. -/
abbrev capToComplex {N M : ℕ} (h : N - 2 = M) (i : ℕ) (hi : i + 1 < N) (r t : ℤ) :
    CochainComplex (Mat_ (ShiftedDotted R (N + M))) ℤ :=
  oneSummand (ComplexShape.up ℤ) r
    (ShiftedDotted.of R (Smoothing.ofDiagram (capTo h i hi)) t)

variable (R) in
/-- The complex of a word of crossings from `P` to `Q = P` points. -/
def wordTo {P Q : ℕ} (h : P = Q) (w : List ℕ) :
    CochainComplex (Mat_ (ShiftedDotted R (P + Q))) ℤ :=
  h ▸ braidWordComplex R (finWord (P - 1) w)

/-- The complex of a word is bounded above, however the numbers of points are named. -/
theorem boundedAbove_wordTo {P Q : ℕ} (h : P = Q) (w : List ℕ) :
    boundedAbove (wordTo R h w) := by
  subst h
  exact boundedAbove_braidWordComplex R _

section CapTo

variable {N M : ℕ} (h : N - 2 = M) {i : ℕ} (hi : i + 1 < N)

/-- The two joined points of a cap. -/
theorem capTo_apply_left :
    (capTo h i hi).1 (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, hi⟩ := by
  subst h
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  exact TemperleyLiebB.capAtPartner_inl_left (n := k) (j := i) (by omega)

/-- A straight strand of a cap. -/
theorem capTo_apply_straight (u : Fin N) (v : Fin M)
    (huv : ((u : ℕ) < i ∧ (v : ℕ) = u) ∨ (i + 1 < (u : ℕ) ∧ (v : ℕ) + 2 = u)) :
    (capTo h i hi).1 (Sum.inl u) = Sum.inr v := by
  subst h
  exact capDiagram_apply_inl hi u.isLt v huv

end CapTo

section Pad

variable {b c l N M o i j : ℕ} {σ : Fin b ⊕ Fin l ≃ Fin N} {τ : Fin c ⊕ Fin l ≃ Fin M}

/-- The arcs of a cap with added strands. -/
theorem capTo_padPlace (hσ₁ : ∀ u, (σ (Sum.inl u) : ℕ) = o + u)
    (hτ₁ : ∀ v, (τ (Sum.inl v) : ℕ) = o + v) (h₀ : b - 2 = c) (h : N - 2 = M) (hi : i + 1 < b)
    (hj : j + 1 < N) (e : j = o + i) (s : Fin b ⊕ Fin c) :
    (capTo h j hj).1 (padPlace σ τ s) = padPlace σ τ ((capTo h₀ i hi).1 s) := by
  subst e
  have left : (capTo h (o + i) hj).1 (padPlace σ τ (Sum.inl ⟨i, by omega⟩)) =
      padPlace σ τ ((capTo h₀ i hi).1 (Sum.inl ⟨i, by omega⟩)) := by
    rw [capTo_apply_left]
    change (capTo h (o + i) hj).1 (Sum.inl (σ (Sum.inl ⟨i, by omega⟩))) =
      Sum.inl (σ (Sum.inl ⟨i + 1, hi⟩))
    rw [show σ (Sum.inl ⟨i, by omega⟩) = ⟨o + i, by omega⟩ from Fin.ext (hσ₁ _),
      show σ (Sum.inl ⟨i + 1, hi⟩) = ⟨o + i + 1, hj⟩ from Fin.ext (hσ₁ _)]
    exact capTo_apply_left h hj
  have flip : ∀ x, (capTo h (o + i) hj).1 (padPlace σ τ x) = padPlace σ τ ((capTo h₀ i hi).1 x) →
      (capTo h (o + i) hj).1 (padPlace σ τ ((capTo h₀ i hi).1 x)) =
        padPlace σ τ ((capTo h₀ i hi).1 ((capTo h₀ i hi).1 x)) := fun x hx => by
    rw [← hx, (capTo h (o + i) hj).2.1, (capTo h₀ i hi).2.1]
  have straight : ∀ (u : Fin b) (v : Fin c),
      ((u : ℕ) < i ∧ (v : ℕ) = u) ∨ (i + 1 < (u : ℕ) ∧ (v : ℕ) + 2 = u) →
      (capTo h (o + i) hj).1 (padPlace σ τ (Sum.inl u)) =
        padPlace σ τ ((capTo h₀ i hi).1 (Sum.inl u)) := fun u v huv => by
    rw [capTo_apply_straight h₀ hi u v huv]
    exact capTo_apply_straight h hj _ _ (by simp only [Function.comp_apply, hσ₁, hτ₁]; omega)
  rcases s with u | v
  · rcases lt_trichotomy (u : ℕ) i with hu | hu | hu
    · exact straight u ⟨u, by omega⟩ (Or.inl ⟨hu, rfl⟩)
    · rw [show u = ⟨i, by omega⟩ from Fin.ext hu]
      exact left
    · rcases Nat.lt_or_ge (i + 1) u with hu' | hu'
      · exact straight u ⟨u - 2, by omega⟩ (Or.inr ⟨hu', by simp only; omega⟩)
      · have := flip _ left
        rw [capTo_apply_left] at this
        rwa [show u = ⟨i + 1, hi⟩ from Fin.ext (by simp only; omega)]
  · let u : Fin b := ⟨if (v : ℕ) < i then v else v + 2, by split <;> omega⟩
    have huv : ((u : ℕ) < i ∧ (v : ℕ) = u) ∨ (i + 1 < (u : ℕ) ∧ (v : ℕ) + 2 = u) := by
      simp only [u]
      split <;> omega
    have := flip _ (straight u v huv)
    rwa [capTo_apply_straight h₀ hi u v huv] at this

/-- **A cap with added strands**, on either side. -/
theorem nonempty_padArcs_capTo (hd : (padArcs σ τ).IsDrawable)
    (hσ₁ : ∀ u, (σ (Sum.inl u) : ℕ) = o + u) (hτ₁ : ∀ v, (τ (Sum.inl v) : ℕ) = o + v)
    (hnew : ∀ t, ((σ (Sum.inr t) : ℕ) < o ∧ (τ (Sum.inr t) : ℕ) = σ (Sum.inr t)) ∨
      (o + b ≤ σ (Sum.inr t) ∧ (τ (Sum.inr t) : ℕ) + 2 = σ (Sum.inr t)))
    (h₀ : b - 2 = c) (h : N - 2 = M) (hi : i + 1 < b) (hj : j + 1 < N) (e : j = o + i) (r t : ℤ) :
    Nonempty (((oneHoleOp (R := R) (padArcs σ τ) hd).mapMat_.mapHomologicalComplex _).obj
      (capToComplex R h₀ i hi r t) ≅ capToComplex R h j hj r t) := by
  obtain ⟨f⟩ := nonempty_padArcs_ofDiagram (R := R) σ τ hd (capTo h₀ i hi) (capTo h j hj)
    (capTo_padPlace hσ₁ hτ₁ h₀ h hi hj e)
    (fun x => capTo_apply_straight h hj _ _ (by have := hnew x; omega)) t
  exact ⟨mapOneSummandIso _ _ _ ≪≫ oneSummandMapIso r f⟩

/-- **Strands added on the right of a cap.** -/
theorem nonempty_padRight_capTo {b c : ℕ} (l : ℕ) (h₀ : b - 2 = c) (h : b + l - 2 = c + l) {i : ℕ}
    (hi : i + 1 < b) (hj : i + 1 < b + l) (r t : ℤ) :
    Nonempty (((padRight R b c l).mapMat_.mapHomologicalComplex _).obj
      (capToComplex R h₀ i hi r t) ≅ capToComplex R h i hj r t) :=
  nonempty_padArcs_capTo (o := 0) (isDrawable_padArcs_right b c l) (fun u => by simp)
    (fun v => by simp) (fun x => Or.inr ⟨by simp, by simp; omega⟩) h₀ h hi hj (zero_add i).symm r t

/-- **Strands added on the left of a cap.** -/
theorem nonempty_padLeft_capTo (a : ℕ) {b c : ℕ} (h₀ : b - 2 = c) (h : a + b - 2 = a + c) {i : ℕ}
    (hi : i + 1 < b) (hj : a + i + 1 < a + b) (r t : ℤ) :
    Nonempty (((padLeft R a b c).mapMat_.mapHomologicalComplex _).obj
      (capToComplex R h₀ i hi r t) ≅ capToComplex R h (a + i) hj r t) :=
  nonempty_padArcs_capTo (o := a) (isDrawable_padArcs_left a b c) (fun u => by simp [leftSplit_inl])
    (fun v => by simp [leftSplit_inl])
    (fun x => Or.inl ⟨by simp [leftSplit_inr], by simp [leftSplit_inr]⟩) h₀ h hi hj rfl r t

end Pad

end BarNatan

end
