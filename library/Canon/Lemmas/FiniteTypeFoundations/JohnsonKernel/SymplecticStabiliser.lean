/-
Every symplectic map of the classes is an action, and the stabiliser of the class of `a 0`.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticOrbits

/-!
# The symplectic group and the stabiliser of `a 0`

Every linear map of the classes that keeps the form is the action of an automorphism fixing the
surface word, a product of twists. If it fixes the class of `a 0`, the automorphism can be taken
in the group of the twists behind the first handle, `alpha 0` and the pushes of the handle one.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.exists_homologyHom_eq`: every symplectic map is an action.
* `FiniteTypeFoundations.JohnsonKernel.exists_stabGroup_eq`: the stabiliser of `a 0`.
* `FiniteTypeFoundations.JohnsonKernel.exists_fixing_map_mixed`: the triangles at `a 0` with two
  classes of product `1`.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec omega)
open BasisComplex (IsPrimitive IsBasisPair)

variable {n : ℕ}

/-- The twists behind the first handle, `alpha 0` and the pushes, in every genus. -/
def stabGroup : (n : ℕ) → Subgroup (wordStabilizer (n + 1))
  | 0 => Subgroup.zpowers (alpha 0)
  | n + 1 => fixingGroup n

/-- An element behind the first handle is in the group. -/
theorem tail_mem_stabGroup {φ : wordStabilizer n} (h : φ ∈ twistGroup n) :
    tail n φ ∈ stabGroup n := by
  cases n with
  | zero => rw [Subgroup.mem_bot.1 h, map_one]; exact one_mem _
  | succ n => exact tail_mem_fixingGroup h

/-- The group consists of products of twists. -/
theorem stabGroup_le_twistGroup : ∀ n : ℕ, stabGroup n ≤ twistGroup (n + 1)
  | 0 => (Subgroup.zpowers_le).2 (alpha_beta_mem_twistGroup 0).1
  | n + 1 => fixingGroup_le_twistGroup n

/-- The class of `b 0`. -/
abbrev classB (n : ℕ) : Vec (n + 1) := withHandle 0 1 0

/-- The classes of product `1` with `a 0` are reached in every genus. -/
theorem exists_stabGroup_map_one {w : Vec (n + 1)} (h : omega (classA n) w = 1) :
    ∃ θ ∈ stabGroup n, homologyHom (n + 1) θ (classA n) = classA n ∧
      homologyHom (n + 1) θ (classB n) = w := by
  cases n with
  | zero =>
    obtain ⟨c, q, z, rfl⟩ := exists_withHandle w
    obtain rfl : q = 1 := by simpa [omega_withHandle] using h
    obtain rfl : z = 0 := Subsingleton.elim _ _
    refine ⟨alpha 0 ^ c, Subgroup.zpow_mem_zpowers _ _, ?_, ?_⟩
    · simpa using homologyHom_zpow (θ := alpha 0) (f := fun _ : ℤ => classA 0)
        (fun _ => (homologyHom_alpha_beta _ _ _).1.trans (by simp)) c 0
    · simpa using homologyHom_zpow (θ := alpha 0) (f := fun c : ℤ => withHandle c 1 (0 : Vec 0))
        (fun c => (homologyHom_alpha_beta _ _ _).1) c 0
  | succ n =>
    obtain ⟨θ, hθ, hw⟩ := exists_fixing_map_one h
    exact ⟨θ, hθ, homologyHom_fixingGroup hθ, hw⟩

/-- **The triangles at `a 0` with two classes of product `1`** come from `a 0`, `a 1`, `b 1`. -/
theorem exists_fixing_map_mixed {v w : Vec (n + 2)}
    (h : IsBasisPair (classA (n + 1)) v) (hv : omega (classA (n + 1)) v = 0)
    (hw : omega (classA (n + 1)) w = 0) (hvw : omega v w = 1) :
    ∃ θ ∈ fixingGroup n,
      homologyHom (n + 2) θ (withHandle 0 0 (classA n)) = v ∧
      homologyHom (n + 2) θ (withHandle 0 0 (withHandle 0 1 0)) = w := by
  obtain ⟨θ, hθ, hθv⟩ := exists_fixing_map_zero h hv
  obtain ⟨c, q, z, hz⟩ := exists_withHandle (homologyHom (n + 2) θ⁻¹ w)
  have hinv : homologyHom (n + 2) θ⁻¹ v = withHandle 0 0 (classA n) :=
    homologyHom_inv_eq hθv
  have hfix : homologyHom (n + 2) θ⁻¹ (classA (n + 1)) = classA (n + 1) :=
    homologyHom_fixingGroup (inv_mem hθ)
  have h0 : omega (classA (n + 1)) (withHandle c q z) = 0 := by
    rw [← hfix, ← hz, omega_homologyHom, hw]
  have h1 : omega (withHandle 0 0 (classA n)) (withHandle c q z) = 1 := by
    rw [← hinv, ← hz, omega_homologyHom, hvw]
  obtain rfl : q = 0 := by simpa [omega_withHandle] using h0
  have hz1 : omega (classA n) z = 1 := by simpa [omega_withHandle] using h1
  obtain ⟨φ, hφ, hφa, hφz⟩ := exists_stabGroup_map_one hz1
  have hback : homologyHom (n + 2) θ (withHandle c 0 z) = w := by
    rw [← hz, ← homologyHom_mul_apply, mul_inv_cancel, map_one]; rfl
  have hA : ∀ p : ℤ, homologyHom (n + 2) (handlePushA n)
      (withHandle p 0 (withHandle 0 1 0)) = withHandle (p + 1) 0 (withHandle 0 1 0) := fun p => by
    rw [homologyHom_handlePushA]; simp
  have hA' : homologyHom (n + 2) (handlePushA n) (withHandle 0 0 (classA n)) =
      withHandle 0 0 (classA n) := by
    rw [classA, homologyHom_handlePushA]; simp
  refine ⟨θ * tail (n + 1) φ * handlePushA n ^ c,
    mul_mem (mul_mem hθ (tail_mem_fixingGroup (stabGroup_le_twistGroup n hφ)))
      (zpow_mem mem_fixingGroup.2.1 _), ?_, ?_⟩
  · rw [homologyHom_mul_apply, homologyHom_mul_apply,
      (homologyHom_zpow (f := fun _ : ℤ => withHandle 0 0 (classA n)) (fun _ => hA') c 0),
      homologyHom_tail, hφa, hθv]
  · rw [homologyHom_mul_apply, homologyHom_mul_apply,
      (homologyHom_zpow (f := fun p : ℤ => withHandle p 0 (withHandle 0 1 (0 : Vec n)))
        hA c 0), homologyHom_tail, hφz, zero_add, hback]

/-- A class with two coordinates on the first handle. -/
theorem withHandle_eq_sum (p q : ℤ) (v : Vec n) :
    withHandle p q v = p • classA n + q • classB n + behindVec v := by
  show _ = _ + withHandle 0 0 v
  simp only [smul_withHandle, withHandle_add, smul_zero]
  simp

/-- A symplectic map that fixes the first handle acts behind it. -/
theorem exists_behind {f : Vec (n + 1) →ₗ[ℤ] Vec (n + 1)}
    (hf : ∀ u v, omega (f u) (f v) = omega u v) (ha : f (classA n) = classA n)
    (hb : f (classB n) = classB n) :
    ∃ L : Vec n →ₗ[ℤ] Vec n, (∀ u v, omega (L u) (L v) = omega u v) ∧
      ∀ p q v, f (withHandle p q v) = withHandle p q (L v) := by
  have hv : ∀ v, ∃ w, f (behindVec v) = behindVec w := fun v => by
    obtain ⟨p, q, w, hw⟩ := exists_withHandle (f (behindVec v))
    have h1 := hf (classA n) (behindVec v)
    have h2 := hf (classB n) (behindVec v)
    rw [ha, hw] at h1
    rw [hb, hw] at h2
    obtain rfl : q = 0 := by simpa [omega_withHandle, behindVec] using h1
    obtain rfl : p = 0 := by simpa [omega_withHandle, behindVec] using h2
    exact ⟨w, hw⟩
  choose L hL using hv
  have hinj : ∀ {u u' : Vec n}, behindVec u = behindVec u' → u = u' := fun h =>
    (withHandle_inj h).2.2
  have hadd : ∀ u v, L (u + v) = L u + L v := fun u v =>
    hinj (by rw [← hL, map_add, map_add, map_add, hL, hL])
  have hsmul : ∀ (d : ℤ) u, L (d • u) = d • L u := fun d u =>
    hinj (by rw [← hL, map_smul, map_smul, map_smul, hL])
  refine ⟨⟨⟨L, hadd⟩, hsmul⟩, fun u v => ?_, fun p q v => ?_⟩
  · have h := hf (behindVec u) (behindVec v)
    rw [hL, hL] at h
    simp only [behindVec, LinearMap.coe_mk, AddHom.coe_mk, omega_withHandle] at h
    simpa using h
  · rw [withHandle_eq_sum, map_add, map_add, map_smul, map_smul, ha, hb, hL,
      ← withHandle_eq_sum]
    rfl

/-- A symplectic map that fixes `a 0` is the stabiliser group followed by a map behind. -/
theorem exists_stabGroup_behind {f : Vec (n + 1) →ₗ[ℤ] Vec (n + 1)}
    (hf : ∀ u v, omega (f u) (f v) = omega u v) (ha : f (classA n) = classA n) :
    ∃ θ ∈ stabGroup n, ∃ L : Vec n →ₗ[ℤ] Vec n, (∀ u v, omega (L u) (L v) = omega u v) ∧
      ∀ p q v, f (withHandle p q v) = homologyHom (n + 1) θ (withHandle p q (L v)) := by
  have h1 : omega (classA n) (f (classB n)) = 1 := by
    rw [← ha, hf]; simp [omega_withHandle]
  obtain ⟨θ, hθ, hθa, hθb⟩ := exists_stabGroup_map_one h1
  obtain ⟨L, hL, hLf⟩ := exists_behind (f := (homologyHom (n + 1) θ⁻¹).toLinearMap ∘ₗ f)
    (fun u v => (omega_homologyHom _ _ _).trans (hf u v))
    ((congrArg (homologyHom (n + 1) θ⁻¹) ha).trans (homologyHom_inv_eq hθa))
    (homologyHom_inv_eq hθb)
  refine ⟨θ, hθ, L, hL, fun p q v => ?_⟩
  have h := hLf p q v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [← h, ← homologyHom_mul_apply, mul_inv_cancel, map_one]
  rfl

/-- The class of `a 0` is carried to a primitive class by a symplectic map. -/
theorem isPrimitive_map_classA {f : Vec (n + 1) →ₗ[ℤ] Vec (n + 1)}
    (hf : ∀ u v, omega (f u) (f v) = omega u v) : IsPrimitive (f (classA n)) :=
  ⟨omega.flip (f (classB n)), by simp [hf, omega_withHandle]⟩

/-- **Every symplectic map is an action.** -/
theorem exists_homologyHom_eq (f : Vec n →ₗ[ℤ] Vec n)
    (hf : ∀ u v, omega (f u) (f v) = omega u v) :
    ∃ θ ∈ twistGroup n, ∀ v, homologyHom n θ v = f v := by
  induction n with
  | zero => exact ⟨1, one_mem _, fun v => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨θ₁, hm₁, hθ₁⟩ := exists_map_primitive (isPrimitive_map_classA hf)
    obtain ⟨θ₂, hm₂, L, hL, hLf⟩ := exists_stabGroup_behind
      (f := (homologyHom (n + 1) θ₁⁻¹).toLinearMap ∘ₗ f)
      (fun u v => (omega_homologyHom _ _ _).trans (hf u v)) (homologyHom_inv_eq hθ₁)
    obtain ⟨θ₃, hm₃, hθ₃⟩ := ih L hL
    refine ⟨θ₁ * (θ₂ * tail n θ₃), mul_mem hm₁ (mul_mem (stabGroup_le_twistGroup n hm₂)
      (tail_mem_twistGroup hm₃)), fun w => ?_⟩
    obtain ⟨p, q, v, rfl⟩ := exists_withHandle w
    have h := hLf p q v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [homologyHom_mul_apply, homologyHom_mul_apply, homologyHom_tail, hθ₃, ← h,
      ← homologyHom_mul_apply, mul_inv_cancel, map_one]
    rfl

/-- **The stabiliser of `a 0`.** -/
theorem exists_stabGroup_eq {f : Vec (n + 1) →ₗ[ℤ] Vec (n + 1)}
    (hf : ∀ u v, omega (f u) (f v) = omega u v) (ha : f (classA n) = classA n) :
    ∃ θ ∈ stabGroup n, ∀ v, homologyHom (n + 1) θ v = f v := by
  obtain ⟨θ, hθ, L, hL, hLf⟩ := exists_stabGroup_behind hf ha
  obtain ⟨θ₃, hm₃, hθ₃⟩ := exists_homologyHom_eq L hL
  refine ⟨θ * tail n θ₃, mul_mem hθ (tail_mem_stabGroup hm₃), fun w => ?_⟩
  obtain ⟨p, q, v, rfl⟩ := exists_withHandle w
  rw [homologyHom_mul_apply, homologyHom_tail, hθ₃, hLf]

end FiniteTypeFoundations.JohnsonKernel

end
