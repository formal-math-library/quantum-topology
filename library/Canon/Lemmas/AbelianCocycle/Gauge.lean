/-
Changing an additively written abelian 3-cocycle by coboundaries.
-/
import Canon.GroupCohomology.AbelianCocycle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Abelian 3-cocycles written additively, and their change by a coboundary

To compute with abelian 3-cocycles it is convenient to write both the group and the values
additively. This file gives the equations in that notation, the link with
`groupCohomology.IsAbelianMulCocycle₃`, and their behaviour under the change by the coboundary
of a 2-cochain `κ`, `dκ (a, b, d) = κ (b, d) - κ (a + b, d) + κ (a, b + d) - κ (a, b)` and
`sκ (a, b) = κ (b, a) - κ (a, b)`.
-/

namespace groupCohomology

namespace AddAbelianCocycle

variable {X M : Type*} [AddCommGroup X] [AddCommGroup M]

/-- The associator part of the coboundary of a 2-cochain. -/
def dAssoc (κ : X → X → M) (a b d : X) : M :=
  κ b d - κ (a + b) d + κ a (b + d) - κ a b

/-- The braiding part of the coboundary of a 2-cochain. -/
def dBraid (κ : X → X → M) (a b : X) : M :=
  κ b a - κ a b

/-- The pentagon and the two hexagon equations, written additively. -/
structure Eqns (ω : X → X → X → M) (c : X → X → M) : Prop where
  /-- The pentagon equation. -/
  pentagon (a b d e : X) :
    ω (a + b) d e + ω a b (d + e) = ω a b d + ω a (b + d) e + ω b d e
  /-- The first hexagon equation. -/
  hexagon₁ (a b d : X) : ω b d a + c a (b + d) + ω a b d = c a d + ω b a d + c a b
  /-- The second hexagon equation. -/
  hexagon₂ (a b d : X) : -ω d a b + c (a + b) d + -ω a b d = c a d + -ω a d b + c b d

/-- The associator scalars vanish as soon as one argument is zero. -/
structure Normalized (ω : X → X → X → M) : Prop where
  /-- Zero in the first place. -/
  fst (y z : X) : ω 0 y z = 0
  /-- Zero in the middle place. -/
  mid (x z : X) : ω x 0 z = 0
  /-- Zero in the last place. -/
  lst (x y : X) : ω x y 0 = 0

/-- The braiding scalars of every element with itself are trivial. -/
def DiagZero (c : X → X → M) : Prop :=
  ∀ x, c x x = 0

/-- An abelian 3-cocycle satisfies the equations in additive notation. -/
theorem eqns_ofMul {G A : Type*} [CommGroup G] [CommGroup A] {ω : G → G → G → A}
    {c : G → G → A} (h : IsAbelianMulCocycle₃ ω c) :
    Eqns (fun a b d : Additive G => Additive.ofMul (ω a.toMul b.toMul d.toMul))
      (fun a b : Additive G => Additive.ofMul (c a.toMul b.toMul)) where
  pentagon a b d e := by
    simpa using congrArg Additive.ofMul (h.1 a.toMul b.toMul d.toMul e.toMul)
  hexagon₁ a b d := by
    simpa using congrArg Additive.ofMul (h.2.1 a.toMul b.toMul d.toMul)
  hexagon₂ a b d := by
    simpa using congrArg Additive.ofMul (h.2.2 a.toMul b.toMul d.toMul)

section Coboundary

variable (κ κ' : X → X → M)

/-- The coboundary of a sum of 2-cochains, associator part. -/
theorem dAssoc_add (a b d : X) :
    dAssoc (κ + κ') a b d = dAssoc κ a b d + dAssoc κ' a b d := by
  simp only [dAssoc, Pi.add_apply]; abel

omit [AddCommGroup X] in
/-- The coboundary of a sum of 2-cochains, braiding part. -/
theorem dBraid_add (a b : X) : dBraid (κ + κ') a b = dBraid κ a b + dBraid κ' a b := by
  simp only [dBraid, Pi.add_apply]; abel

/-- The 2-cochain `θ x + θ y - θ (x + y)` of a function `θ` has trivial coboundary. -/
theorem dAssoc_symmetric (θ : X → M) (a b d : X) :
    dAssoc (fun x y => θ x + θ y - θ (x + y)) a b d = 0 := by
  simp only [dAssoc, ← add_assoc]; abel

/-- The 2-cochain `θ x + θ y - θ (x + y)` of a function `θ` is symmetric. -/
theorem dBraid_symmetric (θ : X → M) (a b : X) :
    dBraid (fun x y => θ x + θ y - θ (x + y)) a b = 0 := by
  simp only [dBraid, add_comm b a]; abel

end Coboundary

variable {ω : X → X → X → M} {c : X → X → M}

/-- The change of an abelian 3-cocycle by a coboundary is an abelian 3-cocycle. -/
theorem Eqns.sub (h : Eqns ω c) (κ : X → X → M) :
    Eqns (fun a b d => ω a b d - dAssoc κ a b d) (fun a b => c a b - dBraid κ a b) where
  pentagon a b d e := by
    have h₁ := h.pentagon a b d e
    simp only [dAssoc, ← add_assoc] at h₁ ⊢
    linear_combination (norm := abel) h₁
  hexagon₁ a b d := by
    have h₁ := h.hexagon₁ a b d
    simp only [dAssoc, dBraid, add_comm b a, add_comm d a] at h₁ ⊢
    linear_combination (norm := abel) h₁
  hexagon₂ a b d := by
    have h₁ := h.hexagon₂ a b d
    simp only [dAssoc, dBraid, add_comm d a, add_comm d b] at h₁ ⊢
    linear_combination (norm := abel) h₁

/-- The change by the coboundary of a 2-cochain that vanishes at zero stays normalized. -/
theorem Normalized.sub (h : Normalized ω) {κ : X → X → M} (hl : ∀ y, κ 0 y = 0)
    (hr : ∀ x, κ x 0 = 0) : Normalized (fun a b d => ω a b d - dAssoc κ a b d) where
  fst y z := by simp [dAssoc, h.fst, hl]
  mid x z := by simp [dAssoc, h.mid, hl, hr]
  lst x y := by simp [dAssoc, h.lst, hr]

omit [AddCommGroup X] in
/-- The change by a coboundary does not change the braiding of an element with itself. -/
theorem DiagZero.sub (h : DiagZero c) (κ : X → X → M) :
    DiagZero (fun a b => c a b - dBraid κ a b) := fun x => by
  simp [dBraid, h x]

namespace Eqns

/-- The restriction of the equations along a homomorphism. -/
theorem comp {Y : Type*} [AddCommGroup Y] (h : Eqns ω c) (f : Y →+ X) :
    Eqns (fun a b d => ω (f a) (f b) (f d)) (fun a b => c (f a) (f b)) where
  pentagon a b d e := by simpa using h.pentagon (f a) (f b) (f d) (f e)
  hexagon₁ a b d := by simpa using h.hexagon₁ (f a) (f b) (f d)
  hexagon₂ a b d := by simpa using h.hexagon₂ (f a) (f b) (f d)

/-- The braiding scalar against zero in the second place vanishes. -/
theorem braid_zero_right (h : Eqns ω c) (hn : Normalized ω) (x : X) : c x 0 = 0 := by
  simpa [hn.fst, hn.mid, hn.lst] using h.hexagon₁ x 0 0

/-- The braiding scalar against zero in the first place vanishes. -/
theorem braid_zero_left (h : Eqns ω c) (hn : Normalized ω) (x : X) : c 0 x = 0 := by
  simpa [hn.fst, hn.mid, hn.lst] using h.hexagon₂ 0 0 x

/-- If every self-braiding is trivial, the braiding is skew. -/
theorem add_swap (h : Eqns ω c) (hd : DiagZero c) (a b : X) : c a b + c b a = 0 := by
  have h₁ := h.hexagon₂ a b (a + b)
  have h₂ := h.hexagon₁ a a b
  have h₃ := h.hexagon₁ b a b
  have h₄ := h.pentagon a b a b
  rw [add_comm b a] at h₄
  simp only [hd a, hd b, hd (a + b)] at h₁ h₂ h₃
  linear_combination (norm := abel) -h₁ - h₂ - h₃ - h₄

end Eqns

/-- Every abelian 3-cocycle can be changed by a coboundary into a normalized one. -/
theorem exists_normalized (h : Eqns ω c) :
    ∃ κ : X → X → M, Normalized (fun a b d => ω a b d - dAssoc κ a b d) := by
  classical
  refine ⟨fun x y => if x = 0 then ω 0 0 y else if y = 0 then -ω x 0 0 else 0, ?_⟩
  let κ : X → X → M := fun x y => if x = 0 then ω 0 0 y else if y = 0 then -ω x 0 0 else 0
  change Normalized (fun a b d => ω a b d - dAssoc κ a b d)
  have h000 : ω 0 0 0 = 0 := by simpa using h.pentagon 0 0 0 0
  have hl : ∀ y, κ 0 y = ω 0 0 y := fun y => if_pos rfl
  have hr : ∀ x, κ x 0 = -ω x 0 0 := fun x => by
    by_cases hx : x = 0
    · simp [κ, hx, h000]
    · simp [κ, hx]
  have hmid : ∀ x z, ω x 0 z = ω x 0 0 + ω 0 0 z := fun x z => by
    have h₁ := h.pentagon x 0 0 z
    simp only [add_zero, zero_add] at h₁
    linear_combination (norm := abel) h₁
  have h' := h.sub κ
  have hm : ∀ x z, ω x 0 z - dAssoc κ x 0 z = 0 := fun x z => by
    simp only [dAssoc, add_zero, zero_add, hl, hr, hmid x z]; abel
  refine ⟨fun y z => ?_, hm, fun x y => ?_⟩
  · have h₁ := h'.pentagon 0 0 y z
    simp only [add_zero, zero_add, hm] at h₁
    exact add_eq_left.1 h₁.symm
  · have h₁ := h'.pentagon x y 0 0
    simp only [add_zero, hm] at h₁
    linear_combination (norm := abel) -h₁

end AddAbelianCocycle

end groupCohomology
