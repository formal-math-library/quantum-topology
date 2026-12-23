import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Basic
import Canon.Lemmas.PlanarAlgebra.BoxTangles

/-!
# The parts of a labelled tangle in the standard box

A labelled tangle is determined up to isotopy by its strings and by its boxes with their marked
points and labels. The boxes may have any names.

## Main definitions

* `Checks.BoxTangle.IsBoxOf`: a box of a labelled tangle.
* `Checks.BoxTangle.ConsistsOf`: the strings and boxes of a labelled tangle.

## Main results

* `Checks.BoxTangle.ConsistsOf.isotopic`, `Checks.BoxTangle.ConsistsOf.exists_of_isotopic`: tangles
  are isotopic exactly when an isotopy carries the parts of one onto those of the other.
-/

open Set PlanarAlgebra
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T T' : LabelledBoxTangle L k} {ι κ : Type} {f : ι → Sigma L}
  {g : κ → Sigma L} {c c' : ι → ℂ ≃ₜ ℂ} {d : κ → ℂ ≃ₜ ℂ} {A A' B : Set ℂ} {Φ : ℝ → ℂ ≃ₜ ℂ}

/-- The box `i` of the tangle `T` has the label `x`, and it is the image of a standard box under the
map `c`. -/
def IsBoxOf (T : LabelledBoxTangle L k) (i : T.Boxes) (x : Sigma L) (c : ℂ ≃ₜ ℂ) : Prop :=
  T.boxLabel i = x ∧ T.box i = c '' standardBox x.1 ∧
    ∀ (j : Fin (2 * x.1)) (j' : Fin (2 * T.size i.1)), (j : ℕ) = j' →
      T.mark i j' = c (standardBoxMark _ j)

/-- The labelled tangle `T` consists of the strings `A` and of boxes with the labels `f i`, which
are the images of standard boxes under the maps `c i`. -/
def ConsistsOf (T : LabelledBoxTangle L k) (f : ι → Sigma L) (c : ι → ℂ ≃ₜ ℂ) (A : Set ℂ) : Prop :=
  T.strings = A ∧ ∃ τ : ι ≃ T.Boxes, ∀ i, IsBoxOf T (τ i) (f i) (c i)

namespace ConsistsOf

/-- Every tangle consists of its parts. -/
theorem self (T : LabelledBoxTangle L k) :
    ConsistsOf T T.boxLabel (fun i => T.chart i.1) T.strings :=
  ⟨rfl, .refl _, fun _ => ⟨rfl, rfl, fun j j' h => by
    obtain rfl := Fin.ext h
    rfl⟩⟩

/-- If an isotopy carries the parts of one tangle onto those of another one, the tangles are
isotopic. -/
theorem isotopic (h : ConsistsOf T f c A) (h' : ConsistsOf T' f c' A') (hΦ : IsBoxIsotopy k Φ)
    (hA : Φ 1 '' A = A')
    (hc : ∀ i, Φ 1 '' (c i '' standardBox (f i).1) = c' i '' standardBox (f i).1)
    (hm : ∀ i j, Φ 1 (c i (standardBoxMark (f i).1 j)) = c' i (standardBoxMark (f i).1 j)) :
    T.Isotopic T' := by
  obtain ⟨rfl, τ, hτ⟩ := h
  obtain ⟨rfl, τ', hτ'⟩ := h'
  refine ⟨Φ, hΦ.diffeo, hΦ.smooth, hΦ.zero, hΦ.boundary, hA, τ.symm.trans τ', fun i => ?_⟩
  obtain ⟨i, rfl⟩ := τ.surjective i
  rw [Equiv.trans_apply, τ.symm_apply_apply]
  obtain ⟨h1, h2, h3⟩ := hτ i
  obtain ⟨h1', h2', h3'⟩ := hτ' i
  refine ⟨h1.trans h1'.symm, by rw [h2, h2', hc], fun j j' hj => ?_⟩
  have hs : T.size (τ i).1 = (f i).1 := congrArg Sigma.fst h1
  rw [h3 (j.cast (by rw [hs])) j rfl, hm, h3' (j.cast (by rw [hs])) j' hj]

/-- An isotopy carries the parts of one tangle onto those of the other one. -/
theorem exists_of_isotopic (h : ConsistsOf T f c A) (hT : T.Isotopic T') :
    ∃ Φ, IsBoxIsotopy k Φ ∧ ConsistsOf T' f (fun i => (c i).trans (Φ 1)) (Φ 1 '' A) := by
  obtain ⟨rfl, τ, hτ⟩ := h
  obtain ⟨Φ, h1, h2, h3, h4, h5, σ, hσ⟩ := hT
  refine ⟨Φ, ⟨h2, h1, h3, h4⟩, h5.symm, τ.trans σ, fun i => ?_⟩
  obtain ⟨h6, h7, h8⟩ := hτ i
  obtain ⟨h9, h10, h11⟩ := hσ (τ i)
  refine ⟨h9.symm.trans h6, ?_, fun j j' hj => ?_⟩
  · rw [Equiv.trans_apply, ← h10, h7, ← image_comp]
    rfl
  · have hs : T.size (τ i).1 = (f i).1 := congrArg Sigma.fst h6
    exact (h11 (j.cast (by rw [hs])) j' hj).symm.trans (congrArg (Φ 1) (h8 j _ rfl))

/-- The parts of a tangle are determined up to the names of the boxes. -/
theorem exists_equiv (h : ConsistsOf T f c A) (h' : ConsistsOf T g d B) :
    A = B ∧ ∃ τ : ι ≃ κ, f = g ∘ τ ∧
      ∀ i, c i '' standardBox (f i).1 = d (τ i) '' standardBox (f i).1 ∧
      ∀ (j : Fin (2 * (f i).1)) (j' : Fin (2 * (g (τ i)).1)), (j : ℕ) = j' →
        c i (standardBoxMark _ j) = d (τ i) (standardBoxMark _ j') := by
  obtain ⟨rfl, τ, hτ⟩ := h
  obtain ⟨rfl, σ, hσ⟩ := h'
  have key : ∀ i a, σ a = τ i → f i = g a ∧
      c i '' standardBox (f i).1 = d a '' standardBox (f i).1 ∧
      ∀ (j : Fin (2 * (f i).1)) (j' : Fin (2 * (g a).1)), (j : ℕ) = j' →
        c i (standardBoxMark _ j) = d a (standardBoxMark _ j') := fun i a ha => by
    obtain ⟨h1, h2, h3⟩ := hτ i
    obtain ⟨h1', h2', h3'⟩ := hσ a
    rw [ha] at h1' h2' h3'
    have hf : f i = g a := h1.symm.trans h1'
    have hs : T.size (τ i).1 = (f i).1 := congrArg Sigma.fst h1
    exact ⟨hf, by rw [← h2, h2', hf], fun j j' hj => by
      rw [← h3 j (j.cast (by rw [hs])) rfl, h3' j' _ hj.symm]⟩
  exact ⟨rfl, τ.trans σ.symm, funext fun i => (key i _ (σ.apply_symm_apply _)).1, fun i =>
    (key i _ (σ.apply_symm_apply _)).2⟩

end ConsistsOf

end Checks.BoxTangle

end
