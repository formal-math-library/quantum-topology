/-
Permuting the letters of composite fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingRules
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.FieldTheoryResults.BVBFV.SideForm
import Canon.FieldTheoryResults.BVBFV.StateSpace

/-!
# Permuting the letters of a composite field

A functional of composite fields is symmetric in the letters of their words.  So a permutation of
the letters costs the Koszul sign of the fields inserted there.

## Main results

* `FieldTheoryResults.BVBFV.IsLetterSymmetric.apply_perm`: **the sign of a permutation of the letters.**
* `FieldTheoryResults.BVBFV.valueAtField_perm`: the value of a functional on a form with permuted letters.

This file contains lemmas and an auxiliary definition only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

section Scale

variable {R : Type} [Ring R] {s : Set N}

/-- The multiple of a form with a coefficient. -/
def scaleForm (c : ℝ) (σ : R × SideForm n N s) : R × SideForm n N s :=
  (σ.1, ⟨σ.2.1, c • σ.2.2⟩)

/-- The product with composite fields is homogeneous. -/
theorem foldl_timesField_scaleForm (c : ℝ) (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (σ : R × SideForm n N s) :
    l.foldl timesField (scaleForm c σ) = scaleForm c (l.foldl timesField σ) := by
  induction l generalizing σ with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨x | ⟨a, J, q⟩, β⟩
    · exact ih σ
    · have h : timesField (scaleForm c σ) ⟨Sum.inr (a, J, q), β⟩ =
          scaleForm c (timesField σ ⟨Sum.inr (a, J, q), β⟩) :=
        Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Subtype.ext
          (Manifold.LocalCohomology.wedgeForms_smul_left c σ.2.2.1 _))))
      rw [List.foldl_cons, List.foldl_cons, h, ih]

variable {F : List (compositeSpace n N ι ρ aPart deg).Point → R}

/-- **Permuting the letters** of a composite field costs the Koszul sign of the fields inserted
there. -/
theorem IsLetterSymmetric.apply_perm (hF : IsLetterSymmetric F)
    {pre post : List (compositeSpace n N ι ρ aPart deg).Point} {inA : Bool} {q : ℕ}
    {α : sideForms n N (bif inA then aPart else aPartᶜ) q} {X : Type} (f : X → ι) {L L' : List X}
    (h : L.Perm L') (hn : L'.Nodup) {u v : List ι} {J J' : {I : List ι // I ≠ []}}
    (hJ : J.1 = u ++ (L.map f ++ v)) (hJ' : J'.1 = u ++ (L'.map f ++ v)) :
    F (pre ++ ⟨Sum.inr (inA, J, q), α⟩ :: post) =
      ((reorderingSign (fun _ => if inA then (n : ℤ) - 1 else 1) L L' : ℤ) : R) *
        F (pre ++ ⟨Sum.inr (inA, J', q), α⟩ :: post) := by
  induction h generalizing u J J' with
  | nil =>
    obtain rfl : J = J' := Subtype.ext (hJ.trans hJ'.symm)
    simp [reorderingSign_self]
  | @cons x l l' h ih =>
    have hn' := hn
    rw [← List.singleton_append] at hn'
    have h1 := reorderingSign_append (fun _ => if inA then (n : ℤ) - 1 else 1) hn'
      (List.Perm.refl [x]) h
    rw [reorderingSign_self _ (List.nodup_singleton x), one_mul] at h1
    rw [← List.singleton_append (l := l), ← List.singleton_append (l := l'), h1]
    exact ih (List.nodup_cons.1 hn).2 (u := u ++ [f x]) (by simpa using hJ) (by simpa using hJ')
  | swap x y l =>
    have h1 := hF pre post inA u (l.map f ++ v) (f y) (f x) q α
    rw [reorderingSign_swap _ hn]
    obtain ⟨J, _⟩ := J
    obtain ⟨J', _⟩ := J'
    subst hJ hJ'
    exact h1
  | @trans l₁ l₂ l₃ h h' ih ih' =>
    have h2 : u ++ (l₂.map f ++ v) ≠ [] := fun h0 => J'.2 (by
      simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h0
      have h3 : l₃ = [] := List.nil_perm.1 (h0.2.1 ▸ h')
      rw [hJ', h0.1, h0.2.2, h3]
      rfl)
    rw [reorderingSign_trans _ (h'.nodup_iff.2 hn) h h', ih (h'.nodup_iff.2 hn) hJ
      (J' := ⟨_, h2⟩) rfl, ih' hn (J := ⟨_, h2⟩) rfl hJ', ← mul_assoc, Units.val_mul, Int.cast_mul]

end Scale

variable [T2Space N] [CompactSpace N] {R : Type} [CommRing R] [Algebra ℝ R] [Module ℂ R]
  {F : List (compositeSpace n N ι ρ aPart deg).Point → R}

/-- The value on a form with permuted letters. -/
theorem valueAtField_perm (hF : F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) R)
    (hF' : IsLetterSymmetric F) (oN : Manifold.Orientation (𝓡 n) N) {inA : Bool} {X : Type}
    (f : X → ι) {L L' : List X} (h : L'.Perm L) (hn : L.Nodup)
    (σ : R × SideForm n N (bif inA then aPart else aPartᶜ))
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    valueAtField oN inA (L'.map f) (scaleForm
      ((reorderingSign (fun _ => if inA then (n : ℤ) - 1 else 1) L L' : ℤ) : ℝ) σ) F rest =
    valueAtField oN inA (L.map f) σ F rest := by
  obtain ⟨r, d, α⟩ := σ
  rcases L with - | ⟨x, L⟩
  · obtain rfl := List.perm_nil.1 h
    rw [reorderingSign_self _ hn, Units.val_one, Int.cast_one, scaleForm, one_smul]
  · have h1 : (x :: L).map f ≠ [] := by simp
    have h2 : L'.map f ≠ [] := fun h0 => by
      rw [List.map_eq_nil_iff.1 h0] at h
      exact List.cons_ne_nil x L (List.nil_perm.1 h)
    rw [valueAtField, valueAtField, dif_neg h1, dif_neg h2]
    refine congrArg (r * ·) ?_
    have h3 := hF.2.1 [] rest (Sum.inr (inA, ⟨L'.map f, h2⟩, d))
      ((reorderingSign (fun _ => if inA then (n : ℤ) - 1 else 1) (x :: L) L' : ℤ) : ℝ) α
    refine h3.trans (Eq.trans ?_ (hF'.apply_perm (pre := []) (post := rest) (α := α) f h.symm
      (h.nodup_iff.2 hn) (u := []) (v := []) (J := ⟨_, h1⟩) (J' := ⟨_, h2⟩)
        (List.append_nil _).symm (List.append_nil _).symm).symm)
    exact (Algebra.smul_def _ _).trans (congrArg (· * _) (map_intCast (algebraMap ℝ R) _))

end FieldTheoryResults.BVBFV
