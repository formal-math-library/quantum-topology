import Canon.Lemmas.CombinatorialMap.FirstReturn
import Canon.Lemmas.CombinatorialMap.GenusZeroGluing

/-!
# A new edge in a map of genus zero

A dart that is a vertex of its own is put into the vertex of another dart.  The vertices of the new
map are those of the old one with this dart added, and if the new edge joins two vertices of one
piece, genus zero forces its ends into corners of one face.

## Main results

* `Checks.PlaneMap.sameCycle_mul_swap_iff`: the vertices after a dart is put in.
* `Checks.PlaneMap.sameCycle_face`: both ends of a new edge lie in one face.
-/

open Equiv CombinatorialMapB

namespace Checks.PlaneMap

variable {D : Type*} [Finite D] [DecidableEq D] {σ α : Perm D} {x y a b u w : D}

/-- The cycles of a permutation after the fixed point `a` is put into the cycle of `x`. -/
theorem sameCycle_mul_swap_iff (ha : σ a = a) (hxa : x ≠ a) :
    (σ * swap x a).SameCycle u w ↔
      σ.SameCycle (if u = a then x else u) (if w = a then x else w) := by
  have h1 : ∀ z, σ.SameCycle a z ↔ z = a := fun z =>
    ⟨fun h => (h.eq_of_left ha).symm, fun h => h ▸ Perm.SameCycle.rfl⟩
  have h2 : ¬σ.SameCycle x a := fun h => hxa ((h1 x).1 h.symm)
  have h3 : ∀ z, σ.SameCycle z a ↔ z = a := fun z => Perm.sameCycle_comm.trans (h1 z)
  rw [CombinatorialMapB.sameCycle_mul_swap_iff σ h2, h1, h1]
  by_cases hu : u = a
  · by_cases hw : w = a
    · simp [hu, hw, Perm.SameCycle.rfl]
    · simp [hu, hw, h1]
  · by_cases hw : w = a
    · simp [hu, hw, h3, Perm.sameCycle_comm]
    · simp only [hu, hw, or_false, if_false, or_iff_left_iff_imp]
      exact fun h => h.1.symm.trans h.2

/-- The old points keep their cycles after a fixed point is put into a cycle. -/
theorem sameCycle_mul_swap_iff_of_ne (ha : σ a = a) (hu : u ≠ a) (hw : w ≠ a) :
    (σ * swap x a).SameCycle u w ↔ σ.SameCycle u w := by
  rcases eq_or_ne x a with rfl | hxa
  · rw [swap_self, ← Perm.one_def, mul_one]
  · rw [sameCycle_mul_swap_iff ha hxa, if_neg hu, if_neg hw]

/-- If two vertices of one piece of a map of genus zero can be glued at the darts `x` and `y` so
that the genus stays zero, the partners of these darts lie on one face. -/
theorem sameCycle_face_of_isGenusZero (hα : ∀ d, α (α d) = d) (h : IsGenusZero σ α)
    (h' : IsGenusZero (σ * swap x y) α) (hxy : ¬σ.SameCycle x y)
    (hr : (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y) :
    (σ * α).SameCycle (α x) (α y) := by
  by_contra hφ
  rw [isGenusZero_iff] at h h'
  have h1 := Perm.card_cycles_mul_swap_of_not_sameCycle σ hxy
  have h2 := Perm.card_cycles_mul_swap_of_not_sameCycle (σ * α) hφ
  rw [← mul_swap_mul_eq σ α hα] at h2
  have hS : Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α =
      Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α := by
    refine le_antisymm (sup_le (fun u v huv => ?_) le_sup_right)
      (sup_le (fun u v huv => (le_sup_left : Perm.SameCycle.setoid (σ * swap x y) ≤ _)
        (Perm.SameCycle.mul_swap_of_not_sameCycle hxy huv)) le_sup_right)
    rcases sameCycle_mul_swap_merge (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α)
      le_sup_left huv with h3 | ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact h3
    · exact Setoid.trans' _ h4 (Setoid.trans' _ hr (Setoid.symm' _ h5))
    · exact Setoid.trans' _ h4 (Setoid.trans' _ (Setoid.symm' _ hr) (Setoid.symm' _ h5))
  rw [hS] at h'
  omega

/-- The new edge `{a, b}` joins the vertices of `x` and `y`, which lie in one piece.  If the genus
stays zero, both ends of the edge lie in corners of one face. -/
theorem sameCycle_face (hα : ∀ d, α (α d) = d) (hab : α a = b) (hne : a ≠ b) (ha : σ a = a)
    (hb : σ b = b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (h : IsGenusZero (σ * swap x a) α) (h' : IsGenusZero (σ * swap x a * swap y b) α)
    (hr : (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y) :
    (σ * α).SameCycle (σ x) (σ y) := by
  have hba : α b = a := by rw [← hab, hα]
  have hb1 : (σ * swap x a) b = b := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxb.symm hne.symm, hb]
  have hyb' : ¬(σ * swap x a).SameCycle y b := fun h1 => hyb (h1.symm.eq_of_left hb1).symm
  have hle : Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α ≤
      Perm.SameCycle.setoid (σ * swap x a) ⊔ Perm.SameCycle.setoid α :=
    sup_le_sup_right (fun u w h1 => Perm.SameCycle.mul_swap_of_not_sameCycle
      (fun h2 => hxa (h2.symm.eq_of_left ha).symm) h1) _
  have hxa' : (Perm.SameCycle.setoid (σ * swap x a) ⊔ Perm.SameCycle.setoid α) x a :=
    (le_sup_left : Perm.SameCycle.setoid (σ * swap x a) ≤ _) ⟨1, by simp [ha]⟩
  have h1 := sameCycle_face_of_isGenusZero hα h h' hyb' (Setoid.trans' _ (Setoid.symm' _ (hle hr))
    (Setoid.trans' _ hxa' (hab ▸ sup_rel_apply_right _ α a)))
  -- back to the faces of `σ`
  rw [hba, mul_swap_mul_eq σ α hα, hab] at h1
  have h2 : ∀ z, (σ * α).SameCycle b z → z = a ∨ z = b := by
    intro z hz
    have h3 := sameCycle_setoid_le_ker (c := σ * α) (P := fun z => z = a ∨ z = b) (fun d => ?_) hz
    · exact (Setoid.ker_def.1 h3).mp (Or.inr rfl)
    · have h4 : (σ * α) b = a := by rw [Perm.mul_apply, hba, ha]
      have h5 : (σ * α) a = b := by rw [Perm.mul_apply, hab, hb]
      rw [← (σ * α).injective.eq_iff (a := d) (b := a),
        ← (σ * α).injective.eq_iff (a := d) (b := b), h4, h5, or_comm]
  have h3 : ∀ z, z ≠ a → z ≠ b → ¬(σ * α).SameCycle b (α z) := by
    intro z hza hzb h4
    rcases h2 _ h4 with h5 | h5
    · exact hzb (by rw [← hab, ← h5, hα])
    · exact hza (by rw [← hba, ← h5, hα])
  have h4 : (σ * α).SameCycle b a := ⟨1, by simp [hba, ha]⟩
  rcases (CombinatorialMapB.sameCycle_mul_swap_iff _ (fun h5 => h3 x hxa hxb h5.symm) _ _).1 h1 with
    h5 | ⟨h5 | h5, -⟩
  · exact absurd (h4.trans h5.symm) (h3 y hya hyb)
  · have h6 : ∀ z, (σ * α).SameCycle (α z) (σ z) := fun z => ⟨1, by simp [hα]⟩
    exact ((h6 x).symm.trans h5).trans (h6 y)
  · exact absurd h5 (h3 y hya hyb)

end Checks.PlaneMap
