/-
Prisms over moving polygons are standard spheres.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Layering
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Prism.Slabs
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Prism.Vertical
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Prisms

The tube of a simple polygon that moves linearly, each side in a fixed direction, closed by the
cells of its two ends, is a standard sphere with a number of pieces bounded in the number of
vertices alone: it is straightened level by level to a vertical prism.

## Main results

* `LowDimensionalTopology.Tower.isStandardSphere_prism`.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The pieces of the straightenings of a prism are below a tower of height three. -/
theorem prism_pieces_le (m : ℕ) :
    49 * ((6 ^ m + 1) * 4) * slabPieces m ^ ((m + 2) ^ 4 + 1) ≤ iteratedExp 3 (m + 10) := by
  have hQ : slabPieces m ≤ 2 ^ (116 + 8 * m) := by
    have h₁ : 10 ^ 15 * (m + 2) ^ 4 ≤ 2 ^ 50 * 2 ^ (4 * (m + 2)) := by
      refine Nat.mul_le_mul (by norm_num) ?_
      rw [pow_mul' 2 4 (m + 2)]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    calc slabPieces m ≤ 2 ^ 50 * 2 ^ (4 * (m + 2)) * (2 ^ 50 * 2 ^ (4 * (m + 2))) :=
          Nat.mul_le_mul h₁ h₁
      _ = 2 ^ (116 + 8 * m) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hV : 49 * ((6 ^ m + 1) * 4) ≤ 2 ^ (9 + 3 * m) := by
    have h6 : 6 ^ m + 1 ≤ 2 * 2 ^ (3 * m) := by
      rw [pow_mul]
      have := Nat.pow_le_pow_left (show 6 ≤ 2 ^ 3 by norm_num) m
      have := Nat.one_le_pow m (2 ^ 3) (by norm_num)
      omega
    rw [pow_add]
    have : (0 : ℕ) < 2 ^ (3 * m) := by positivity
    omega
  calc 49 * ((6 ^ m + 1) * 4) * slabPieces m ^ ((m + 2) ^ 4 + 1)
      ≤ 2 ^ (9 + 3 * m) * (2 ^ (116 + 8 * m)) ^ ((m + 2) ^ 4 + 1) :=
        Nat.mul_le_mul hV (Nat.pow_le_pow_left hQ _)
    _ = 2 ^ (9 + 3 * m + (116 + 8 * m) * ((m + 2) ^ 4 + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ iteratedExp 3 (m + 10) := by
      rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
      refine Nat.pow_le_pow_right two_pos ?_
      have h2 : (m + 2) ^ 4 + 1 ≤ (m + 10) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      have h1 : 9 + 3 * m + (116 + 8 * m) * (m + 10) ^ 4 ≤ (m + 10) ^ 7 := by
        have hx : 10 ≤ m + 10 := by omega
        have h4 : 1 ≤ (m + 10) ^ 4 := Nat.one_le_pow _ _ (by omega)
        calc 9 + 3 * m + (116 + 8 * m) * (m + 10) ^ 4
            ≤ (9 + 3 * m + (116 + 8 * m)) * (m + 10) ^ 4 := by nlinarith
          _ ≤ (m + 10) ^ 3 * (m + 10) ^ 4 := by
              refine Nat.mul_le_mul_right _ ?_
              nlinarith
          _ = (m + 10) ^ 7 := by ring
      calc 9 + 3 * m + (116 + 8 * m) * ((m + 2) ^ 4 + 1)
          ≤ 9 + 3 * m + (116 + 8 * m) * (m + 10) ^ 4 :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
        _ ≤ (m + 10) ^ 7 := h1
        _ ≤ (2 ^ (m + 10)) ^ 7 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 7
        _ ≤ 2 ^ 2 ^ (m + 10) := by
          rw [← pow_mul]
          refine Nat.pow_le_pow_right two_pos ?_
          have : ∀ n : ℕ, (n + 10) * 7 ≤ 2 ^ (n + 10) := fun n => by
            induction n with
            | zero => norm_num
            | succ n ih => rw [show n + 1 + 10 = n + 10 + 1 from rfl, pow_succ]; omega
          exact this m

/-- **A prism over a moving polygon is a standard sphere.** -/
theorem isStandardSphere_prism {m : ℕ} {p : ℕ → ℝ →ᵃ[ℝ] ℂ} {a c : ℝ} (hac : a < c)
    (hp : ∀ t ∈ Icc a c, Plane.IsSimple m fun j => p j t)
    (hpar : ∀ j, ∃ d : ℂ, ∀ t, ∃ s : ℝ, p (j + 1) t - p j t = s • d) :
    IsStandardSphere (iteratedExp 3 (m + 10))
      (tubeSet m p a c ∪ atLevel a '' Jordan.cell (Plane.chain (fun j => p j a) 0 m) ∪
        atLevel c '' Jordan.cell (Plane.chain (fun j => p j c) 0 m)) := by
  obtain ⟨h, hh, hhb, hk, himg⟩ := exists_levelHomeomorph hac.le hp hpar
  obtain ⟨V, b, hV, hVb, hVimg⟩ :=
    exists_verticalPrism_tetrahedron (hp a (left_mem_Icc.2 hac.le)) hac
  -- the map of a level
  have hks : ∀ q, (h.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← h.apply_symm_apply q, hk]
  let e : ℝ → (ℂ ≃ₜ ℂ) := fun t =>
    { toFun := fun z => (h (t, z)).2
      invFun := fun z => (h.symm (t, z)).2
      left_inv := fun z => by
        simp only
        rw [show ((t, (h (t, z)).2) : ℝ × ℂ) = h (t, z) from Prod.ext (hk (t, z)).symm rfl,
          h.symm_apply_apply]
      right_inv := fun z => by
        simp only
        rw [show ((t, (h.symm (t, z)).2) : ℝ × ℂ) = h.symm (t, z) from
            Prod.ext (hks (t, z)).symm rfl,
          h.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hmove : ∀ t z, h (t, z) = (t, e t z) := fun t z => Prod.ext (hk _) rfl
  have hend : ∀ t ∈ Icc a c, e t '' Jordan.cell (Plane.chain (fun j => p j t) 0 m) =
      Jordan.cell (Plane.chain (fun j => p j a) 0 m) := fun t ht => by
    rw [← Jordan.cell_image, show e t '' Plane.chain (fun j => p j t) 0 m = _ from himg t ht]
  set M : Set (ℝ × ℂ) := {q | q.1 ∈ Icc a c ∧ q.2 ∈ Plane.chain (fun j => p j q.1) 0 m} ∪
    {a} ×ˢ Jordan.cell (Plane.chain (fun j => p j a) 0 m) ∪
    {c} ×ˢ Jordan.cell (Plane.chain (fun j => p j c) 0 m) with hM
  have himgM : h '' M = prismSurface a c (Plane.chain (fun j => p j a) 0 m) := by
    have hlevel : ∀ t (S : Set ℂ), h '' ({t} ×ˢ S) = {t} ×ˢ (e t '' S) := fun t S => by
      simp only [singleton_prod, image_image, hmove]
    rw [hM, image_union, image_union, hlevel, hlevel, hend a (left_mem_Icc.2 hac.le),
      hend c (right_mem_Icc.2 hac.le), prismSurface, insert_eq, union_prod, union_assoc]
    congr 1
    ext ⟨t, w⟩
    constructor
    · rintro ⟨⟨t', z⟩, ⟨ht, hz⟩, he⟩
      rw [hmove, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨ht, (himg t' ht).le ⟨z, hz, rfl⟩⟩
    · rintro ⟨ht, hw⟩
      obtain ⟨z, hz, rfl⟩ := (himg t ht).ge hw
      exact ⟨(t, z), ⟨ht, hz⟩, hmove t z⟩
  have hset : tubeSet m p a c ∪ atLevel a '' Jordan.cell (Plane.chain (fun j => p j a) 0 m) ∪
      atLevel c '' Jordan.cell (Plane.chain (fun j => p j c) 0 m) = levelEquiv '' M := by
    rw [hM, image_union, image_union, singleton_prod, singleton_prod, image_image, image_image]
    congr 2
    ext x
    simp [tubeSet, Prod.exists, and_assoc]
  rw [hset]
  refine (isStandardSphere_levelEquiv (H := h.trans V) (b := b) (hV.comp hh)
    (isBounded_ne_trans hhb hVb) ?_).mono (prism_pieces_le m)
  rw [show ⇑(h.trans V) = V ∘ h from rfl, image_comp, himgM, hVimg]

end LowDimensionalTopology.Tower
