/-
The composite of two cylinders.
-/
import Canon.Lemmas.DefectTQFT.Bord.Staircase

/-!
# The composite of two cylinders is a cylinder

* `DefectTQFT.Prebordism.isoRelEnds_cylinder_comp_cylinder`: the composite of the cylinder on `M`
  with itself is isomorphic to it relative to both ends, both being the product of `M` with an
  interval.
-/

noncomputable section

universe u

namespace DefectTQFT.Prebordism

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- The composite of two cylinders is isomorphic to the cylinder relative to both ends. -/
theorem isoRelEnds_cylinder_comp_cylinder (M : DefectObj D) :
    ((cylinder M).comp (cylinder M)).IsoRelEnds (cylinder M) := by
  let g : ℕ → (ℕ → ℝ) × ℝ := fun p =>
    if p % 3 = 0 then prismPlace 0 (2 / 3) (p / 3)
    else if p % 3 = 1 then prismPlace (2 / 3) (4 / 3) p
    else prismPlace (4 / 3) 2 (p / 3)
  have hg₁ : g ∘ (fun v => 3 * v) = prismPlace 0 (2 / 3) := funext fun p => by
    simp [g]
  have hg₃ : g ∘ (fun v => 3 * v + 2) = prismPlace (4 / 3) 2 := funext fun p => by
    simp [g, show (3 * p + 2) % 3 = 2 by omega, show (3 * p + 2) / 3 = p by omega]
  have hg₂ : g ∘ collarMap (cylinder M) (cylinder M) = prismPlace (2 / 3) (4 / 3) :=
    funext fun p => by
      have hm : collarMap (cylinder M) (cylinder M) p = if p % 3 = 0 then 3 * (3 * (p / 3) + 2)
          else if p % 3 = 2 then 3 * (3 * (p / 3)) + 2 else p := rfl
      rw [Function.comp_apply, hm]
      rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
      · simp [g, h, prismPlace, show (3 * (p / 3) + 2) / 3 = p / 3 by omega,
          show (3 * (p / 3) + 2) % 3 = 2 by omega]
        norm_num
      · simp [g, h]
      · simp [g, h, prismPlace, show (3 * (3 * (p / 3)) + 2) % 3 = 2 by omega,
          show (3 * (3 * (p / 3)) + 2) / 3 = 3 * (p / 3) by omega]
        norm_num
  have hinj : Function.Injective (collarMap (cylinder M) (cylinder M)) := fun p q h => by
    simp only [collarMap, cylinder, inMap_mk, outMap_mk] at h
    split_ifs at h <;> omega
  have h₁ := IsProduct.map (f := fun v => 3 * v)
    (fun a _ b _ h => by simp only at h; omega)
    (hg₁ ▸ isProduct_prism (M := M.complex) (a := 0) (b := 2 / 3) (by norm_num))
  have h₂ := IsProduct.map (f := collarMap (cylinder M) (cylinder M)) hinj.injOn
    (hg₂ ▸ isProduct_prism (M := M.complex) (a := 2 / 3) (b := 4 / 3) (by norm_num))
  have h₃ := IsProduct.map (f := fun v => 3 * v + 2)
    (fun a _ b _ h => by simp only at h; omega)
    (hg₃ ▸ isProduct_prism (M := M.complex) (a := 4 / 3) (b := 2) (by norm_num))
  have e₁ : collarMap (cylinder M) (cylinder M) ∘ (fun v => 3 * v) =
      (fun v => 3 * v) ∘ fun v => 3 * v + 2 := funext fun v => by
    simp [collarMap, cylinder]
  have e₂ : collarMap (cylinder M) (cylinder M) ∘ (fun v => 3 * v + 2) =
      (fun v => 3 * v + 2) ∘ fun v => 3 * v := funext fun v => by
    simp [collarMap, cylinder, show (3 * v + 2) % 3 = 2 by omega,
      show (3 * v + 2) / 3 = v by omega]
  rw [e₁, e₂] at h₂
  exact IsProduct.exists_iso zero_le_two
    ((h₁.union (by norm_num) (by norm_num) h₂).union (by norm_num) (by norm_num) h₃)
    (isProduct_prism (M := M.complex) zero_lt_two)

end DefectTQFT.Prebordism

end
