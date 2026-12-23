/-
What passes the cells which join two components and split one.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardInterchange

/-!
# Passing a join and a split

The automorphisms of a joined component which come, through the join and the split, from
automorphisms of its two parts form a subgroup.  With the twists along the two shorter rows in
the groups of the parts it holds the twists along the joined row, except that of the tube over
the seam, and the twist of the neck at the seam.

## Main definitions

* `BordismPresentation.StandardHandle.joinPassing`: the subgroup.

## Main results

* `BordismPresentation.StandardHandle.torusAt_mem_joinPassing`,
  `joinTube_mem_joinPassing`, `neck_mem_joinPassing`: the twists of the joined row.
-/

open CategoryTheory Bicategory
open BordismPresentation.MappingClass

universe w v u₁

noncomputable section

namespace BordismPresentation.StandardHandle

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The automorphisms of the joined component which pass the join and the split, coming out as
pairs of automorphisms of the parts in `P` and `Q`. -/
def joinPassing (a b : ℕ) (P : Subgroup (Aut (surface D a))) (Q : Subgroup (Aut (surface D b))) :
    Subgroup (Aut (surface D (b + a))) where
  carrier := {z | ∃ x ∈ P, ∃ y ∈ Q,
    (afterHom (surface D a) (surface D b) x * beforeHom (surface D a) (surface D b) y).hom ≫
        join D a b = join D a b ≫ z.hom ∧
      z.hom ≫ split D a b = split D a b ≫
        (afterHom (surface D a) (surface D b) x * beforeHom (surface D a) (surface D b) y).hom}
  one_mem' := ⟨1, one_mem P, 1, one_mem Q, by
    rw [map_one, map_one, mul_one]
    exact ⟨(Category.id_comp _).trans (Category.comp_id _).symm,
      (Category.id_comp _).trans (Category.comp_id _).symm⟩⟩
  mul_mem' := by
    rintro z z' ⟨x, hx, y, hy, hj, hs⟩ ⟨x', hx', y', hy', hj', hs'⟩
    refine ⟨x * x', mul_mem hx hx', y * y', mul_mem hy hy', ?_, ?_⟩ <;>
      rw [map_mul, map_mul, ((commute_afterHom_beforeHom (surface D a) (surface D b) x'
        y).mul_mul_mul_comm _ _)] <;>
      simp only [aut_mul_hom _ z', aut_mul_hom _ (afterHom (surface D a) (surface D b) x' * _)]
    · rw [Category.assoc, hj, reassoc_of% hj']
    · rw [Category.assoc, hs, reassoc_of% hs']
  inv_mem' := by
    rintro z ⟨x, hx, y, hy, hj, hs⟩
    refine ⟨x⁻¹, inv_mem hx, y⁻¹, inv_mem hy, ?_⟩
    rw [show afterHom (surface D a) (surface D b) x⁻¹ * beforeHom (surface D a) (surface D b) y⁻¹ =
      (afterHom (surface D a) (surface D b) x * beforeHom (surface D a) (surface D b) y)⁻¹ by
        rw [map_inv, map_inv, (commute_afterHom_beforeHom (surface D a) (surface D b) x y).eq,
          mul_inv_rev], aut_inv_hom, aut_inv_hom]
    refine ⟨(Iso.inv_comp_eq _).2 ?_, (Iso.inv_comp_eq _).2 ?_⟩
    · rw [← Category.assoc, hj, Category.assoc]
      exact (Category.comp_id _).symm.trans
        (congrArg (join D a b ≫ ·) (Iso.hom_inv_id z).symm)
    · rw [← Category.assoc, hs, Category.assoc]
      exact (Category.comp_id _).symm.trans (congrArg (split D a b ≫ ·) (Iso.hom_inv_id _).symm)

variable {D} {a b : ℕ} {P : Subgroup (Aut (surface D a))} {Q : Subgroup (Aut (surface D b))}

/-- An automorphism of the first tori with value in `P` passes. -/
theorem frontHom_mem_joinPassing {z : Aut (tower D a)} (hz : surfaceHom D a z ∈ P) :
    surfaceHom D (b + a) (frontHom D a b z) ∈ joinPassing D a b P Q := by
  refine ⟨_, hz, 1, one_mem Q, ?_⟩
  rw [map_one, mul_one, afterHom_hom]
  exact ⟨join_frontHom D a b z, split_frontHom D a b z⟩

/-- An automorphism of the last tori with value in `Q` passes. -/
theorem backHom_mem_joinPassing {z : Aut (tower D b)} (hz : surfaceHom D b z ∈ Q) :
    surfaceHom D (b + a) (backHom D a b z) ∈ joinPassing D a b P Q := by
  refine ⟨1, one_mem P, _, hz, ?_⟩
  rw [map_one, one_mul, beforeHom_hom]
  exact ⟨join_backHom D a b z, split_backHom D a b z⟩

/-- **An automorphism of any torus of the joined row** passes if those of the tori of the parts
are in the groups. -/
theorem torusAt_mem_joinPassing (x : Aut (torus D))
    (hP : ∀ k, 1 ≤ k → k ≤ a → surfaceHom D a (torusAt D a k x) ∈ P)
    (hQ : ∀ k, 1 ≤ k → k ≤ b → surfaceHom D b (torusAt D b k x) ∈ Q) {k : ℕ} (hk : 1 ≤ k)
    (hk' : k ≤ b + a) :
    surfaceHom D (b + a) (torusAt D (b + a) k x) ∈ joinPassing D a b P Q := by
  rcases le_or_gt k a with h | h
  · rw [← frontHom_torusAt D b x a k h]
    exact frontHom_mem_joinPassing (hP k hk h)
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 + a := ⟨k - a - 1, by omega⟩
    rw [← backHom_torusAt D b x a]
    exact backHom_mem_joinPassing (hQ (i + 1) (Nat.le_add_left 1 i) (by omega))

/-- **The tube joining two tori of one part** passes. -/
theorem joinTube_mem_joinPassing (x : Aut (torus D ≫ torus D))
    (hP : ∀ k, 1 ≤ k → k < a → surfaceHom D a (joinAt D a k x) ∈ P)
    (hQ : ∀ k, 1 ≤ k → k < b → surfaceHom D b (joinAt D b k x) ∈ Q) {k : ℕ} (hk : 1 ≤ k)
    (hk' : k < b + a) (hne : k ≠ a) :
    surfaceHom D (b + a) (joinAt D (b + a) k x) ∈ joinPassing D a b P Q := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← frontHom_joinAt D b x a k h]
    exact frontHom_mem_joinPassing (hP k hk h)
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 + a := ⟨k - a - 1, by omega⟩
    rw [← backHom_joinAt D b x a]
    exact backHom_mem_joinPassing (hQ (i + 1) (Nat.le_add_left 1 i) (by omega))

/-- **The neck at the seam** passes. -/
theorem neck_mem_joinPassing (x : Aut (𝟙 D.obj)) (hP : surfaceHom D a (neckAt D a a x) ∈ P) :
    surfaceHom D (b + a) (neckAt D (b + a) a x) ∈ joinPassing D a b P Q := by
  rw [← frontHom_neckAt D b x a a le_rfl]
  exact frontHom_mem_joinPassing hP

end BordismPresentation.StandardHandle
