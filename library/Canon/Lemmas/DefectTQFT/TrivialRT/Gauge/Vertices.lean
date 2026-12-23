/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Expansion

/-!
# The contractions at vertices and the rotations at them

At a vertex inside a line only the rotation from one edge to the other enters, and at a point a
change of the identification with the sphere by a symmetry is absorbed by the invariance of the
label.

## Main results

* `DefectTQFT.GraphChoices.lineVertexWeight_eq`: the contraction at a vertex inside a line;
* `DefectTQFT.GraphChoices.pointWeight_eq_sum`: that at a point, over the points of the sphere;
* `DefectTQFT.GraphChoices.pointWeight_eq_of_symmetry`: it does not see a symmetry of the sphere.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT.GraphChoices

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} (c : GraphChoices K)
  (x : ∀ i : Incidence K, Fin i.1.label.rank)

/-- The contraction at a vertex inside a line where `e₁` arrives and `e₂` leaves: the entry of
the rotation from the one to the other. -/
theorem lineVertexWeight_eq (z : LineVertex K M N fi fo) {e₁ e₂ : LineCell K}
    (h₁ : z.1.1 ∈ e₁.cell) (h₂ : z.1.1 ∈ e₂.cell) (hne : e₁ ≠ e₂)
    (hall : ∀ e : LineCell K, z.1.1 ∈ e.cell → e = e₁ ∨ e = e₂)
    (hh : IsHead e₁ z.1.1) (ht : ¬ IsHead e₂ z.1.1)
    (hl₁ : e₁.label = z.1.2) (hl₂ : e₂.label = z.1.2)
    (hs₁ : z.1.2.IsSymmetry (c.turn e₁ z.1.1)) (hs₂ : z.1.2.IsSymmetry (c.turn e₂ z.1.1)) :
    c.lineVertexWeight M N fi fo x z =
      z.1.2.rotationEntry ((z.1.2.size - 1) * c.turn e₂ z.1.1 + c.turn e₁ z.1.1)
        (endIndex x e₂ z.1.1) (endIndex x e₁ z.1.1) := by
  classical
  have := Fintype.ofFinite {e : LineCell K // z.1.1 ∈ e.cell}
  have huniv : (univ : Finset {e : LineCell K // z.1.1 ∈ e.cell}) = {⟨e₁, h₁⟩, ⟨e₂, h₂⟩} :=
    (eq_univ_of_forall fun e => by
      rcases hall e.1 e.2 with h | h <;> simp [Subtype.ext_iff, h]).symm
  rw [← LineMultimodule.sum_rotationEntry_mul (hs₂.mul_left _) hs₁, lineVertexWeight]
  refine sum_congr rfl fun y _ => ?_
  rw [finprod_eq_prod_of_fintype, huniv,
    prod_pair fun h => hne (congrArg Subtype.val h), endEntry, endEntry, if_pos hh, if_neg ht,
    hl₁, hl₂]
  exact mul_comm _ _

/-- The contraction at a point, with the edges at it indexed by the points of the sphere. -/
theorem pointWeight_eq_sum (z : PointVertex K) [Fintype (LineCell z.1.2.sphere)]
    [DecidableEq (LineCell z.1.2.sphere)]
    (E : LineCell z.1.2.sphere ≃ {e : LineCell K // z.1.1 ∈ e.cell})
    (hE : ∀ p, (c.pointIso z).MapsTo ((E p).1.cell.erase z.1.1) p.cell)
    (huniq : ∀ e : LineCell K, z.1.1 ∈ e.cell → ∀ p q : LineCell z.1.2.sphere,
      (c.pointIso z).MapsTo (e.cell.erase z.1.1) p.cell →
        (c.pointIso z).MapsTo (e.cell.erase z.1.1) q.cell → p = q) :
    c.pointWeight x z = ∑ y : PointColouring z.1.2.sphere,
      z.1.2.element (K.orient {z.1.1}) y * ∏ p, c.endEntry x (E p).1 z.1.1 (y p) := by
  classical
  rw [pointWeight, finsum_eq_sum_of_fintype]
  refine sum_congr rfl fun y _ => congrArg _ ?_
  rw [← finprod_eq_prod_of_fintype]
  let f : LineCell z.1.2.sphere → {q : LineCell K × LineCell z.1.2.sphere //
      z.1.1 ∈ q.1.cell ∧ (c.pointIso z).MapsTo (q.1.cell.erase z.1.1) q.2.cell} :=
    fun p => ⟨((E p).1, p), (E p).2, hE p⟩
  refine (finprod_eq_of_bijective f
    ⟨fun p q h => congrArg (fun w => w.1.2) h, fun ⟨⟨e, p⟩, he, hp⟩ => ?_⟩ fun p => rfl).symm
  refine ⟨p, Subtype.ext (Prod.ext ?_ rfl)⟩
  obtain ⟨p', hp'⟩ := E.surjective ⟨e, he⟩
  have hp'' := hE p'
  rw [hp'] at hp''
  obtain rfl := huniq e he p p' hp hp''
  exact congrArg Subtype.val hp'

/-- A change of the identification at a point by a symmetry of the sphere, with the rotations
changed accordingly, keeps the contraction. -/
theorem pointWeight_eq_of_symmetry (c' : GraphChoices K) (z : PointVertex K)
    [Fintype (LineCell z.1.2.sphere)] [DecidableEq (LineCell z.1.2.sphere)]
    (E E' : LineCell z.1.2.sphere ≃ {e : LineCell K // z.1.1 ∈ e.cell})
    (π : LineCell z.1.2.sphere ≃ LineCell z.1.2.sphere) (hEπ : ∀ p, E' (π p) = E p)
    (r : LineCell z.1.2.sphere → ℕ)
    (hinv : ∀ y, z.1.2.element (K.orient {z.1.1}) y = ∑ y₀ : PointColouring z.1.2.sphere,
      z.1.2.element (K.orient {z.1.1}) y₀ * ∏ p, open Classical in
        if IsEmitting (K.orient {z.1.1}) p then
          p.label.rotationEntry (r p) (y (π p)) (y₀ p)
        else p.label.rotationEntry ((p.label.size - 1) * r p) (y₀ p) (y (π p)))
    (hlab : ∀ p, (E p).1.label = p.label) (hlab' : ∀ p, (E' p).1.label = p.label)
    (hemit : ∀ p, IsHead (E p).1 z.1.1 ↔ ¬ IsEmitting (K.orient {z.1.1}) p)
    (hr : ∀ p : LineCell z.1.2.sphere, p.label.IsSymmetry (r p))
    (hs : ∀ p : LineCell z.1.2.sphere, p.label.IsSymmetry (c.turn (E p).1 z.1.1))
    (hs' : ∀ p : LineCell z.1.2.sphere, p.label.IsSymmetry (c'.turn (E p).1 z.1.1))
    (ht : ∀ p, finRotate p.label.size ^ c'.turn (E p).1 z.1.1 =
      finRotate p.label.size ^ (r p + c.turn (E p).1 z.1.1)) :
    ∑ y : PointColouring z.1.2.sphere,
        z.1.2.element (K.orient {z.1.1}) y * ∏ p, c'.endEntry x (E' p).1 z.1.1 (y p) =
      ∑ y : PointColouring z.1.2.sphere,
        z.1.2.element (K.orient {z.1.1}) y * ∏ p, c.endEntry x (E p).1 z.1.1 (y p) := by
  classical
  have hrank : ∀ p, (π p).label.rank = p.label.rank := fun p => by
    rw [← hlab' (π p), ← hlab p, hEπ]
  calc ∑ y : PointColouring z.1.2.sphere,
        z.1.2.element (K.orient {z.1.1}) y * ∏ p, c'.endEntry x (E' p).1 z.1.1 (y p)
      = ∑ y₀ : PointColouring z.1.2.sphere, z.1.2.element (K.orient {z.1.1}) y₀ *
          ∑ y : PointColouring z.1.2.sphere, ∏ p,
            (if IsEmitting (K.orient {z.1.1}) p then
              p.label.rotationEntry (r p) (y (π p)) (y₀ p)
            else p.label.rotationEntry ((p.label.size - 1) * r p) (y₀ p) (y (π p))) *
            c'.endEntry x (E p).1 z.1.1 (y (π p)) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [hinv y, sum_mul, ← π.prod_comp fun p => c'.endEntry x (E' p).1 z.1.1 (y p)]
        refine sum_congr rfl fun y₀ _ => ?_
        rw [mul_assoc, ← prod_mul_distrib]
        refine congrArg _ (prod_congr rfl fun p _ => ?_)
        simp only [hEπ]
    _ = _ := sum_congr rfl fun y₀ _ => congrArg _ ?_
  -- the sum over the index at each point of the sphere
  let reindex : PointColouring z.1.2.sphere ≃ ∀ p : LineCell z.1.2.sphere, Fin p.label.rank :=
    (Equiv.piCongrLeft (fun q : LineCell z.1.2.sphere => Fin q.label.rank) π).symm.trans
      (Equiv.piCongrRight fun p => finCongr (hrank p))
  rw [Fintype.sum_equiv reindex _ (fun w => ∏ p,
    (if IsEmitting (K.orient {z.1.1}) p then p.label.rotationEntry (r p) (w p) (y₀ p)
      else p.label.rotationEntry ((p.label.size - 1) * r p) (y₀ p) (w p)) *
      c'.endEntry x (E p).1 z.1.1 (w p)) fun y => prod_congr rfl fun p _ => ?_]
  · refine (Fintype.prod_sum fun (p : LineCell z.1.2.sphere) (j : Fin p.label.rank) =>
      (if IsEmitting (K.orient {z.1.1}) p then p.label.rotationEntry (r p) j (y₀ p)
        else p.label.rotationEntry ((p.label.size - 1) * r p) (y₀ p) j) *
        c'.endEntry x (E p).1 z.1.1 j).symm.trans (prod_congr rfl fun p _ => ?_)
    have hq : finRotate p.label.size ^ ((p.label.size - 1) * c'.turn (E p).1 z.1.1 + r p) =
        finRotate p.label.size ^ ((p.label.size - 1) * c.turn (E p).1 z.1.1) := by
      simp only [pow_add, finRotate_pow_pred_mul, ht]
      group
    by_cases hp : IsEmitting (K.orient {z.1.1}) p
    · simp only [endEntry, if_pos hp, if_neg fun h => (hemit p).1 h hp, hlab p]
      rw [← LineMultimodule.rotationEntry_eq_of_pow_eq (((hs' p).mul_left _).add (hr p))
        ((hs p).mul_left _) hq, ← LineMultimodule.sum_rotationEntry_mul ((hs' p).mul_left _) (hr p)]
      exact sum_congr rfl fun j _ => mul_comm _ _
    · simp only [endEntry, if_neg hp, if_pos ((hemit p).2 hp), hlab p]
      have hq' : finRotate p.label.size ^ ((p.label.size - 1) * r p + c'.turn (E p).1 z.1.1) =
          finRotate p.label.size ^ c.turn (E p).1 z.1.1 := by
        simp only [pow_add, finRotate_pow_pred_mul, ht]
        group
      rw [← LineMultimodule.rotationEntry_eq_of_pow_eq (((hr p).mul_left _).add (hs' p))
        (hs p) hq', ← LineMultimodule.sum_rotationEntry_mul ((hr p).mul_left _) (hs' p)]
  · simp [reindex, Equiv.piCongrLeft_symm_apply]

end DefectTQFT.GraphChoices
