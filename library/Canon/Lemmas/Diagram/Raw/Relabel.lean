/-
Euler's formula for a pairing of the ends at crossings is kept by relabellings and reflections.
-/
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# Relabelled pairings of the ends at crossings

Euler's formula for the sphere, `faceCount edge _ = n + 2 * pieceCount edge`, is a statement about
the arcs `edge` that pair the ends of strands at `n` crossings.  This file shows that it passes
from given arcs to the arcs obtained from them by giving the crossings and their ends other
names, or by looking at the picture from the other side.  The statements are about the arcs as
functions, so they are available for a diagram code before the code is built.

## Main results

* `Diagram.faceCount_eq_of_conj`, `Diagram.faceCount_eq_of_anticonj`: a bijection of the ends that
  carries arcs to arcs and commutes with the quarter turn, or carries it to its inverse, keeps the
  number of faces.
* `Diagram.pieceCount_eq_of_conj`: a bijection of the ends that carries arcs to arcs and the ends
  at one crossing to the ends at one crossing keeps the number of connected pieces.
* `Diagram.planar_of_conj`, `Diagram.planar_of_anticonj`, `Diagram.planar_of_relabel`: hence Euler's
  formula passes from arcs to their relabellings and reflections.
-/

namespace Diagram

variable {n m : ℕ} {e : Fin n × ZMod 4 → Fin n × ZMod 4} {e' : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- A bijection of the ends at the crossings that carries arcs to arcs and commutes with the
quarter turn keeps the number of faces. -/
theorem faceCount_eq_of_conj (he : ∀ d, e (e d) = d) (he' : ∀ d, e' (e' d) = d)
    (φ : Fin n × ZMod 4 ≃ Fin m × ZMod 4) (hq : ∀ d, φ (d.1, d.2 + 1) = ((φ d).1, (φ d).2 + 1))
    (hφ : ∀ d, e' (φ d) = φ (e d)) : faceCount e he = faceCount e' he' := by
  refine numCycles_eq_of_conj φ _ _ fun d => ?_
  change ((e' (φ d)).1, (e' (φ d)).2 + 1) = φ ((e d).1, (e d).2 + 1)
  rw [hφ, hq]

/-- A bijection of the ends at the crossings that carries arcs to arcs and the quarter turn to
its inverse keeps the number of faces: the faces are walked round in the opposite direction. -/
theorem faceCount_eq_of_anticonj (he : ∀ d, e (e d) = d) (he' : ∀ d, e' (e' d) = d)
    (φ : Fin n × ZMod 4 ≃ Fin m × ZMod 4) (hq : ∀ d, φ (d.1, d.2 + 1) = ((φ d).1, (φ d).2 - 1))
    (hφ : ∀ d, e' (φ d) = φ (e d)) : faceCount e he = faceCount e' he' := by
  unfold faceCount
  have h1 : numCycles (quarterTurn n * Function.Involutive.toPerm e he) =
      numCycles (quarterTurn n * Function.Involutive.toPerm e he)⁻¹ := by
    rw [numCycles_eq_natCard_sameCycle, numCycles_eq_natCard_sameCycle]
    have h : Equiv.Perm.SameCycle.setoid (quarterTurn n * Function.Involutive.toPerm e he)⁻¹ =
        Equiv.Perm.SameCycle.setoid (quarterTurn n * Function.Involutive.toPerm e he) :=
      Setoid.ext fun a b => Equiv.Perm.sameCycle_inv
    rw [h]
  rw [h1]
  -- the inverse of `turn ∘ arc` is `arc ∘ turn⁻¹`; conjugate it by `φ ∘ arc`
  refine numCycles_eq_of_conj ((Function.Involutive.toPerm e he).trans φ) _ _ fun d => ?_
  have h2 : (quarterTurn n * Function.Involutive.toPerm e he)⁻¹ d = e (d.1, d.2 - 1) := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    change d = ((e (e (d.1, d.2 - 1))).1, (e (e (d.1, d.2 - 1))).2 + 1)
    rw [he]
    exact Prod.ext rfl (sub_add_cancel _ _).symm
  rw [h2]
  change ((e' (φ (e d))).1, (e' (φ (e d))).2 + 1) = φ (e (e (d.1, d.2 - 1)))
  rw [he, ← hφ, he']
  have h3 : φ d = ((φ (d.1, d.2 - 1)).1, (φ (d.1, d.2 - 1)).2 - 1) := by
    have h4 := hq (d.1, d.2 - 1)
    simpa using h4
  rw [h3]
  exact Prod.ext rfl (sub_add_cancel _ _)

/-- If a bijection `f` of the crossings carries the neighbours of every crossing to the
neighbours of its image, it carries the crossings reached along at most `k` arcs to those reached
from the image. -/
theorem reach_eq_image (f : Fin n ≃ Fin m)
    (hf : ∀ c, (Finset.univ.image fun i => (e' (f c, i)).1) =
      (Finset.univ.image fun i => (e (c, i)).1).image f) (c : Fin n) (k : ℕ) :
    reach e' (f c) k = (reach e c k).image f := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    simp only [reach, ih, Finset.image_union, Finset.image_biUnion, Finset.biUnion_image, hf]

/-- A bijection of the crossings that carries the neighbours of every crossing to the neighbours
of its image keeps the number of connected pieces. -/
theorem pieceCount_eq_of_neighbours (f : Fin n ≃ Fin m)
    (hf : ∀ c, (Finset.univ.image fun i => (e' (f c, i)).1) =
      (Finset.univ.image fun i => (e (c, i)).1).image f) : pieceCount e = pieceCount e' := by
  have hnm : n = m := by simpa using Fintype.card_congr f
  subst hnm
  unfold pieceCount
  have h1 : (Finset.univ.image fun c' => reach e' c' n) =
      (Finset.univ.image fun c => reach e c n).image (Finset.image f) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨c', rfl⟩
      refine ⟨f.symm c', ?_⟩
      rw [← reach_eq_image f hf, Equiv.apply_symm_apply]
    · rintro ⟨c, rfl⟩
      refine ⟨f c, ?_⟩
      rw [reach_eq_image f hf]
  rw [h1, Finset.card_image_of_injective _ (Finset.image_injective f.injective)]

/-- A bijection of the ends at the crossings that carries arcs to arcs, and the ends at one
crossing to the ends at one crossing, keeps the number of connected pieces. -/
theorem pieceCount_eq_of_conj (φ : Fin n × ZMod 4 ≃ Fin m × ZMod 4) (f : Fin n ≃ Fin m)
    (hf : ∀ d, (φ d).1 = f d.1) (hφ : ∀ d, e' (φ d) = φ (e d)) : pieceCount e = pieceCount e' := by
  refine pieceCount_eq_of_neighbours f fun c => ?_
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨⟨d1, d2⟩, hd⟩ : ∃ d, φ d = (f c, i) := ⟨φ.symm _, φ.apply_symm_apply _⟩
    have hc : d1 = c := f.injective (by rw [← hf (d1, d2), hd])
    subst hc
    exact ⟨d2, by rw [← hd, hφ, hf]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(φ (c, i)).2, ?_⟩
    have h1 : (f c, (φ (c, i)).2) = φ (c, i) := Prod.ext (hf (c, i)).symm rfl
    rw [h1, hφ, hf]

/-- Euler's formula passes from arcs to the arcs that a bijection of the ends makes of them, if
the bijection commutes with the quarter turn and carries the ends at one crossing to the ends at
one crossing. -/
theorem planar_of_conj (he : ∀ d, e (e d) = d) (he' : ∀ d, e' (e' d) = d)
    (φ : Fin n × ZMod 4 ≃ Fin m × ZMod 4) (f : Fin n ≃ Fin m) (hf : ∀ d, (φ d).1 = f d.1)
    (hq : ∀ d, φ (d.1, d.2 + 1) = ((φ d).1, (φ d).2 + 1)) (hφ : ∀ d, e' (φ d) = φ (e d))
    (hp : faceCount e he = n + 2 * pieceCount e) : faceCount e' he' = m + 2 * pieceCount e' := by
  have hnm : n = m := by simpa using Fintype.card_congr f
  subst hnm
  rw [← faceCount_eq_of_conj he he' φ hq hφ, ← pieceCount_eq_of_conj φ f hf hφ, hp]

/-- Euler's formula passes from arcs to the arcs that a bijection of the ends makes of them, if
the bijection carries the quarter turn to its inverse and the ends at one crossing to the ends at
one crossing: the picture is seen from the other side. -/
theorem planar_of_anticonj (he : ∀ d, e (e d) = d) (he' : ∀ d, e' (e' d) = d)
    (φ : Fin n × ZMod 4 ≃ Fin m × ZMod 4) (f : Fin n ≃ Fin m) (hf : ∀ d, (φ d).1 = f d.1)
    (hq : ∀ d, φ (d.1, d.2 + 1) = ((φ d).1, (φ d).2 - 1)) (hφ : ∀ d, e' (φ d) = φ (e d))
    (hp : faceCount e he = n + 2 * pieceCount e) : faceCount e' he' = m + 2 * pieceCount e' := by
  have hnm : n = m := by simpa using Fintype.card_congr f
  subst hnm
  rw [← faceCount_eq_of_anticonj he he' φ hq hφ, ← pieceCount_eq_of_conj φ f hf hφ, hp]

/-- Euler's formula passes from arcs to their relabelling by a bijection `f` of the crossings and
a rotation `r c` of the names of the four ends at each crossing `c`. -/
theorem planar_of_relabel (he : ∀ d, e (e d) = d) (he' : ∀ d, e' (e' d) = d) (f : Fin n ≃ Fin m)
    (r : Fin n → ZMod 4)
    (h : ∀ c i, e' (f c, i + r c) = (f (e (c, i)).1, (e (c, i)).2 + r (e (c, i)).1))
    (hp : faceCount e he = n + 2 * pieceCount e) : faceCount e' he' = m + 2 * pieceCount e' := by
  let φ : Fin n × ZMod 4 ≃ Fin m × ZMod 4 :=
    { toFun := fun d => (f d.1, d.2 + r d.1)
      invFun := fun d => (f.symm d.1, d.2 - r (f.symm d.1))
      left_inv := fun d => by simp
      right_inv := fun d => by simp }
  refine planar_of_conj he he' φ f (fun d => rfl) (fun d => ?_) (fun d => h d.1 d.2) hp
  exact Prod.ext rfl (add_right_comm d.2 1 (r d.1))

end Diagram
