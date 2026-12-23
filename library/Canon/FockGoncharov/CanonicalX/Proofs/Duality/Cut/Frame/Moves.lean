import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Face
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Parts

/-!
# Moves between frames

The degrees of a homogeneous function are recorded by vectors without shear that have a constant
weight on the support in every chart. A move rotates one class of a frame by a word on whose
non-negative combinations of the other classes and of the new class the chart change is linear.

## Main definitions

* `DegConst`: a vector without shear with a constant, non-negative weight on the support.
* `IsLinearOn`: the chart change is linear on non-negative combinations.
* `CanRotate`, `IsParent`, `HasRotations`: the moves.

## Main results

* `DegConst.chart`: the first property passes to every chart.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [Fintype E] [DecidableEq E]

section Transport

variable {Γ : TrivalentRibbonGraph E}

omit [Fintype E] in
/-- The chart change of the zero point of the `X`-space. -/
theorem tropXChart_zero (w : List E) : ∀ Γ : TrivalentRibbonGraph E,
    tropXChart Γ (0 : E → ℤ) w = 0 := by
  induction w with
  | nil => exact fun _ => rfl
  | cons k w ih =>
    intro Γ
    show tropXChart (Γ.flip k) (tropXFlip Γ k 0) w = 0
    have h : tropXFlip Γ k (0 : E → ℤ) = 0 := by
      by_cases hk : Γ.IsLoop k
      · exact tropXFlip_of_isLoop Γ k hk 0
      funext e
      by_cases he : e = k
      · subst he
        simp [tropXFlip_self Γ e hk]
      · simp [tropXFlip_apply Γ k hk (0 : E → ℤ) e he]
    rw [h, ih]

omit [Fintype E] in
/-- Without shear the chart change commutes with the sign. -/
theorem tropAChart_neg {w : List E} : ∀ {Γ : TrivalentRibbonGraph E} {h : E → ℤ},
    shear Γ h = 0 → tropAChart Γ (-h) w = -tropAChart Γ h w := by
  induction w with
  | nil => exact fun _ => rfl
  | cons k w ih =>
    intro Γ h hh
    show tropAChart (Γ.flip k) (tropAFlip Γ k (-h)) w = -tropAChart (Γ.flip k) (tropAFlip Γ k h) w
    have hflip : tropAFlip Γ k (-h) = -tropAFlip Γ k h := by
      by_cases hk : Γ.IsLoop k
      · simp only [tropAFlip_of_isLoop Γ k hk]
      funext e
      by_cases he : e = k
      · subst he
        rw [Pi.neg_apply, (tropAFlip_self_eq Γ e hk _).1, (tropAFlip_self_eq Γ e hk _).1,
          shear_neg, hh]
        simp only [neg_zero, Pi.neg_apply, Pi.zero_apply, max_self]
        ring
      · simp [tropAFlip_of_ne Γ k _ e he]
    rw [hflip]
    exact ih (by rw [shear_tropAFlip, hh]; exact tropXChart_zero [k] Γ)

variable (Γ) (f : FractionRing (MvPolynomial E ℤ))

/-- A vector without shear that has one non-negative weight on all the exponents of `f` in the
chart of `w`. -/
def DegConst (w : List E) (h : E → ℤ) : Prop :=
  shear (flips Γ w) h = 0 ∧ ∃ t : ℤ, 0 ≤ t ∧
    ∀ Q : LPoly E, evalLP (aAtlas Γ w) Q = f → ∀ m ∈ Q.coeff.support, pairing h m = t

variable {Γ f}

/-- The property passes to every chart. -/
theorem DegConst.chart (hf : f ∈ goodLaurent (aAtlas Γ)) {w u : List E} {h : E → ℤ}
    (hh : DegConst Γ f w h) : DegConst Γ f (w ++ u) (tropAChart (flips Γ w) h u) := by
  obtain ⟨hs, t, ht, hQ⟩ := hh
  refine ⟨?_, t, ht, fun R hR n hn => ?_⟩
  · rw [flips_append, shear_tropAChart, hs]
    exact tropXChart_zero u _
  obtain ⟨Q, hQe⟩ := exists_evalLP_aAtlas Γ hf w
  have h1 := (forall_pairing_le_aAtlas Γ hf hQe hR (v := h) (t := t)).1
    (fun m hm => (hQ Q hQe m hm).le) n hn
  have h2 := (forall_pairing_le_aAtlas Γ hf hQe hR (v := -h) (t := -t)).1
    (fun m hm => by rw [pairing_comm, pairing_neg_right, pairing_comm, hQ Q hQe m hm]) n hn
  rw [tropAChart_neg hs, pairing_comm, pairing_neg_right, pairing_comm] at h2
  omega

end Transport

section Moves

/-- The chart change is linear on the non-negative combinations of lists from `X`. -/
def IsLinearOn (Γ : TrivalentRibbonGraph E) (u : List E) (X : Set (E → ℤ)) : Prop :=
  ∀ P : List (E → ℤ), (∀ x ∈ P, x ∈ X) → ∀ c : Fin P.length → ℤ, (∀ i, 0 ≤ c i) →
    tropAChart Γ (∑ i, c i • P.get i) u = ∑ i, c i • tropAChart Γ (P.get i) u

/-- Some word leads to a frame with the classes other than `d` and a class `r`, linearly. -/
def CanRotate (Γ : TrivalentRibbonGraph E) (L : List (E × E)) (T : List (Tree E))
    (N : (E → ℤ) → Prop) (d r : E → ℤ) : Prop :=
  ∃ (u : List E) (L' : List (E × E)) (T' : List (Tree E)),
    (∀ N' : (E → ℤ) → Prop, (∀ h, N h → N' (tropAChart Γ h u)) →
      IsFrame (flips Γ u) L' T' N') ∧
    IsLinearOn Γ u {x | x = r ∨ (x ∈ classes L T ∧ x ≠ d)} ∧
    ∀ x, (x = r ∨ (x ∈ classes L T ∧ x ≠ d)) → tropAChart Γ x u ∈ classes L' T'

/-- The vector of the part above a branch: the class of the node or the vector of the outer
face. -/
def IsParent (T : List (Tree E)) (t : Branch E) (p : E → ℤ) : Prop :=
  (∃ (q x y : E × Bool) (tx ty : Branch E), (q, Branch.node x y tx ty) ∈ parts T ∧
    (t = tx ∨ t = ty) ∧ p = (Branch.node x y tx ty).vec) ∨
  ∃ c ∈ T, (t = c.left ∨ t = c.right) ∧ p = c.outer

/-- Every node can be rotated both ways in every frame: the two new classes are `r` and `s`. -/
def HasRotations (E : Type*) [DecidableEq E] : Prop :=
  ∀ (Γ : TrivalentRibbonGraph E) (L : List (E × E)) (T : List (Tree E)) (N : (E → ℤ) → Prop),
    IsFrame Γ L T N → ∀ (a b : E × Bool) (A B : Branch E) (p : E → ℤ),
      IsParent T (Branch.node a b A B) p →
        CanRotate Γ L T N (Branch.node a b A B).vec
            ((2 : ℤ) • Pi.single a.1 1 + A.vec + p - (Branch.node a b A B).vec) ∧
          CanRotate Γ L T N (Branch.node a b A B).vec
            ((2 : ℤ) • Pi.single b.1 1 + B.vec + p - (Branch.node a b A B).vec)

end Moves

end ConjectureProofs.FGDuality.Cut
