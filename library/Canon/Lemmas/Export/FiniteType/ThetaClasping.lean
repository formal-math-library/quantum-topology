/-
The surgery links of two Y-graphs clasped along the theta graph.
-/
import Canon.Lemmas.Export.FiniteType.PureClosureSurgery
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Two Y-graphs clasped along the theta graph

Twelve strands, in three groups ring, leaf, leaf, ring, linked in a row in each group: the rings
and leaves of two Y-graphs whose `k`-th leaves clasp. All sets of Borromean insertions at the rings
present integral homology spheres.

## Main results

* `Export.exists_thetaClasping`
-/

noncomputable section

open scoped Manifold commutatorElement
open Metric (sphere)

namespace Export

open Braid Braid.BraidGroup

/-- The positions of the leaves and the rings. -/
def thetaStrand : (Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3) ≃ Fin 12 where
  toFun
    | .inl (i, k) => ⟨4 * k.val + 1 + i.val, by omega⟩
    | .inr (i, k) => ⟨4 * k.val + 3 * i.val, by omega⟩
  invFun p :=
    if p.val % 4 = 0 then .inr (0, ⟨p.val / 4, by omega⟩)
    else if p.val % 4 = 3 then .inr (1, ⟨p.val / 4, by omega⟩)
    else if p.val % 4 = 1 then .inl (0, ⟨p.val / 4, by omega⟩)
    else .inl (1, ⟨p.val / 4, by omega⟩)
  left_inv := by decide
  right_inv := by decide

/-- The involution that pairs the `k`-th legs of the two Y-graphs. -/
def thetaPairing : Equiv.Perm (Fin 2 × Fin 3) :=
  (Equiv.swap 0 1).prodCongr (Equiv.refl _)

/-- The word of full twists: negative between a ring and its leaf, positive between the leaves. -/
def thetaWord : List (Fin (12 - 1) × Bool) :=
  [(0, false), (0, false), (1, true), (1, true), (2, false), (2, false),
    (4, false), (4, false), (5, true), (5, true), (6, false), (6, false),
    (8, false), (8, false), (9, true), (9, true), (10, false), (10, false)]

/-- Half the crossing counts of the word. -/
def thetaMatrix : Matrix (Fin 12) (Fin 12) ℤ := fun p q =>
  if p.val / 4 = q.val / 4 ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val) then
    if min p.val q.val % 4 = 1 then 1 else -1
  else 0

/-- The inverse of `thetaMatrix`. -/
def thetaInverse : Matrix (Fin 12) (Fin 12) ℤ := fun p q =>
  if p.val / 4 = q.val / 4 ∧
      s(p.val % 4, q.val % 4) ∈ [s(0, 1), s(0, 3), s(2, 3)] then -1
  else 0

/-- The word is pure. -/
theorem toPerm_thetaWord : toPerm 12 (mk 12 (FreeGroup.mk thetaWord)) = 1 := by
  rw [← inv_eq_one, ← strandPerm_eq_toPerm_inv]
  decide

/-- The crossing counts of the word. -/
theorem crossingCount_thetaWord (p q : Fin 12) :
    crossingCount (mk 12 (FreeGroup.mk thetaWord)) id s(p, q) = 2 * thetaMatrix p q := by
  rw [crossingCount_mk_eq]
  have h : ∀ p q : Fin 12,
      weightedExponent (fun x y => if s(x, y) = s(p, q) then (1 : ℤ) else 0) thetaWord id =
        2 * thetaMatrix p q := by decide +kernel
  convert h p q

/-- **Insertions at the rings keep the linking matrix**, so a pure braid on the twelve strands with
a unimodular matrix of linking numbers has surgeries for all sets of insertions. -/
theorem exists_claspingSurgeries {β : BraidGroup 12} (hβ : toPerm 12 β = 1)
    {A B : Matrix (Fin 12) (Fin 12) ℤ} (hd : ∀ p, A p p = 0)
    (hcount : ∀ p q, p ≠ q → crossingCount β id s(p, q) = 2 * A p q) (hAB : A * B = 1) :
    ∃ (g : Fin 2 → BraidGroup 12) (W : Finset (Fin 2) → BordismB.ClosedOrientedManifold 3),
      (∀ S, Manifold3.IsIntegralHomologySphere (𝓡 3) (W S).carrier) ∧
      (∀ (i : Fin 2) (k : Fin 3),
        toPerm 12 (g i) ⟨k, by omega⟩ = thetaStrand (.inr (i, k))) ∧
      ∀ S : Finset (Fin 2), ∃ (m : ℕ) (a : Fin 12 → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough (β * (List.ofFn fun i => if i ∈ S then
            g i * ⁅σ (⟨0, by omega⟩ : Fin (12 - 1)) ^ 2, σ (⟨1, by omega⟩ : Fin (12 - 1)) ^ 2⁆ *
              (g i)⁻¹ else 1).prod) a L.toLink ∧
        ∀ p, L.framing (a p) = 0) ∧
          Kirby.IsSurgery L (W S).carrier (W S).orientation := by
  obtain ⟨g₀, hg₀⟩ := toPerm_surjective 12
    (Equiv.swap (1 : Fin 12) 4 * Equiv.swap (2 : Fin 12) 8)
  obtain ⟨g₁, hg₁⟩ := toPerm_surjective 12
    (Equiv.swap (0 : Fin 12) 3 * Equiv.swap (1 : Fin 12) 7 * Equiv.swap (2 : Fin 12) 11)
  have key : ∀ S : Finset (Fin 2), ∃ (M : BordismB.ClosedOrientedManifold 3)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 12),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧
        (IsBraidClosureThrough (β * (List.ofFn fun i => if i ∈ S then
            ![g₀, g₁] i * ⁅σ (⟨0, by omega⟩ : Fin (12 - 1)) ^ 2,
              σ (⟨1, by omega⟩ : Fin (12 - 1)) ^ 2⁆ * (![g₀, g₁] i)⁻¹ else 1).prod) id L.toLink ∧
        ∀ p, L.framing p = 0) ∧ Kirby.IsSurgery L M.carrier M.orientation := by
    intro S
    -- an insertion is a commutator of pure braids
    have hb : ∀ x ∈ List.ofFn (fun i => if i ∈ S then
        ![g₀, g₁] i * ⁅σ (⟨0, by omega⟩ : Fin (12 - 1)) ^ 2,
          σ (⟨1, by omega⟩ : Fin (12 - 1)) ^ 2⁆ * (![g₀, g₁] i)⁻¹ else 1),
        toPerm 12 x = 1 ∧ ∀ z, crossingCount x id z = 0 := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      split_ifs
      · rw [conjugate_commutatorElement]
        exact ⟨by simp [commutatorElement_def, toPerm_σ_sq],
          crossingCount_commutator (by simp [toPerm_σ_sq]) (by simp [toPerm_σ_sq])⟩
      · exact ⟨map_one _, fun z => by
          simpa [commutatorElement_def] using
            crossingCount_commutator (a := 1) (b := 1) (n := 12) (map_one _) (map_one _) z⟩
    have hp : ∀ l : List (BraidGroup 12),
        (∀ x ∈ l, toPerm 12 x = 1 ∧ ∀ z, crossingCount x id z = 0) →
          toPerm 12 (β * l.prod) = 1 ∧ ∀ z, crossingCount (β * l.prod) id z =
            crossingCount β id z := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact fun _ => ⟨by simpa using hβ, by simp⟩
      | append_singleton l x ih =>
        intro h
        obtain ⟨h1, h2⟩ := ih fun y hy => h y (List.mem_append_left _ hy)
        obtain ⟨h3, h4⟩ := h x (by simp)
        rw [List.prod_append, List.prod_singleton, ← mul_assoc]
        exact ⟨by rw [map_mul, h1, h3, one_mul],
          fun z => by rw [crossingCount_mul_of_toPerm_eq_one h1, h2, h4, add_zero]⟩
    obtain ⟨h1, h2⟩ := hp _ hb
    exact exists_homologySphere_isSurgery_of_pure h1 (A := A) hd
      (fun p q hpq => by rw [h2, hcount p q hpq])
      (Matrix.isUnit_det_of_right_inverse (B := B) hAB)
  choose W L hW hL hS using key
  refine ⟨![g₀, g₁], W, hW, fun i k => ?_, fun S => ⟨12, id, L S, hL S, hS S⟩⟩
  match i with
  | 0 => simp only [Matrix.cons_val_zero, hg₀]; revert k; decide
  | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hg₁]; revert k; decide

/-- The clasped pair has surgeries for all sets of insertions. -/
theorem exists_thetaClasping :
    ∃ (g : Fin 2 → BraidGroup 12) (W : Finset (Fin 2) → BordismB.ClosedOrientedManifold 3),
      (∀ S, Manifold3.IsIntegralHomologySphere (𝓡 3) (W S).carrier) ∧
      (∀ (i : Fin 2) (k : Fin 3),
        toPerm 12 (g i) ⟨k, by omega⟩ = thetaStrand (.inr (i, k))) ∧
      ∀ S : Finset (Fin 2), ∃ (m : ℕ) (a : Fin 12 → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough (mk 12 (FreeGroup.mk thetaWord) * (List.ofFn fun i => if i ∈ S then
            g i * ⁅σ (⟨0, by omega⟩ : Fin (12 - 1)) ^ 2, σ (⟨1, by omega⟩ : Fin (12 - 1)) ^ 2⁆ *
              (g i)⁻¹ else 1).prod) a L.toLink ∧
        ∀ p, L.framing (a p) = 0) ∧
          Kirby.IsSurgery L (W S).carrier (W S).orientation :=
  exists_claspingSurgeries toPerm_thetaWord (A := thetaMatrix) (B := thetaInverse) (by decide)
    (fun p q _ => crossingCount_thetaWord p q) (by decide +kernel)

/-- A word of generators is the product of its letters. -/
theorem mk_cons (p : Fin (12 - 1)) (b : Bool) (w : List (Fin (12 - 1) × Bool)) :
    mk 12 (FreeGroup.mk ((p, b) :: w)) =
      (if b then σ p else (σ p)⁻¹) * mk 12 (FreeGroup.mk w) := by
  rw [show FreeGroup.mk ((p, b) :: w) = FreeGroup.mk [(p, b)] * FreeGroup.mk w from rfl, map_mul]
  cases b <;> rfl

/-- The word is the product of full twists along the three rows. -/
theorem mk_thetaWord : mk 12 (FreeGroup.mk thetaWord) =
    (List.ofFn fun p : Fin (12 - 1) => σ p ^ (2 * ![-1, 1, -1, 0, -1, 1, -1, 0, -1, 1, -1] p : ℤ)).prod := by
  unfold thetaWord
  repeat rw [mk_cons]
  rw [← FreeGroup.one_eq_mk, map_one]
  simp [List.ofFn_succ, zpow_neg, pow_two, mul_assoc]

end Export

end
