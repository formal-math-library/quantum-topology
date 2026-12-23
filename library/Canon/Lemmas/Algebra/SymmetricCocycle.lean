/-
Symmetric two-cocycles with trivial diagonal on groups of exponent two.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Symmetric two-cocycles on a group of exponent two

Let `V` be a commutative group in which every element squares to `1` and let `d` be a function
of two elements of `V` with values in the signs `ℤˣ` which is symmetric, satisfies the cocycle
identity `d a b * d (a * b) c = d b c * d a (b * c)` and is trivial on the diagonal,
`d a a = 1`.  Then `d` is a coboundary: `d a b = η a * η b * η (a * b)` for a function `η` with
`η 1 = 1` (`CommGroup.exists_eq_mul_mul_of_symmetric_cocycle`).

The cocycle defines a commutative group structure on `V × ℤˣ`, an extension of `V` by the signs;
since `d` is trivial on the diagonal every element of the extension has order at most two, so the
extension is a vector space over the field with two elements and the projection onto `V` has a
linear section, whose second component is `η`.  Without the condition on the diagonal the
statement fails: the cyclic group of order four is such an extension of the group of order two.
-/

namespace CommGroup

variable {V : Type*} [CommGroup V]

/-- The extension of `V` by the signs defined by a function `d` of two variables: pairs of an
element of `V` and a sign, to be added by `(a, s) + (b, t) = (a * b, s * t * d a b)`. -/
private structure SignExtension (d : V → V → ℤˣ) where
  /-- The element of `V`. -/
  fst : V
  /-- The sign. -/
  snd : ℤˣ

namespace SignExtension

variable {d : V → V → ℤˣ}

omit [CommGroup V] in
/-- Two elements of the extension with the same element of `V` and the same sign are equal. -/
private theorem ext' {x y : SignExtension d} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) :
    x = y := by
  cases x; cases y; simp_all

private instance : Add (SignExtension d) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.snd * y.snd * d x.fst y.fst⟩⟩

private instance : Zero (SignExtension d) := ⟨⟨1, 1⟩⟩

private instance : Neg (SignExtension d) := ⟨fun x => x⟩

/-- The group structure of the extension defined by a symmetric cocycle with trivial diagonal
on a group of exponent two. -/
private abbrev addCommGroup (hV : ∀ v : V, v * v = 1) (hsymm : ∀ a b, d a b = d b a)
    (hcoc : ∀ a b c, d a b * d (a * b) c = d b c * d a (b * c)) (hdiag : ∀ a, d a a = 1) :
    AddCommGroup (SignExtension d) :=
  { AddGroup.ofLeftAxioms (G := SignExtension d)
      (fun x y z => by
        refine ext' (mul_assoc _ _ _) ?_
        show x.snd * y.snd * d x.fst y.fst * z.snd * d (x.fst * y.fst) z.fst =
          x.snd * (y.snd * z.snd * d y.fst z.fst) * d x.fst (y.fst * z.fst)
        have h := hcoc x.fst y.fst z.fst
        calc x.snd * y.snd * d x.fst y.fst * z.snd * d (x.fst * y.fst) z.fst
            = x.snd * y.snd * z.snd * (d x.fst y.fst * d (x.fst * y.fst) z.fst) := by
              simp only [mul_left_comm, mul_comm]
          _ = x.snd * y.snd * z.snd * (d y.fst z.fst * d x.fst (y.fst * z.fst)) := by rw [h]
          _ = _ := by simp only [mul_left_comm, mul_comm])
      (fun x => by
        refine ext' (one_mul _) ?_
        show 1 * x.snd * d 1 x.fst = x.snd
        have h := hcoc 1 1 x.fst
        rw [one_mul, one_mul, hdiag 1, one_mul, Int.units_mul_self] at h
        rw [h, one_mul, mul_one])
      (fun x => by
        refine ext' (hV _) ?_
        show x.snd * x.snd * d x.fst x.fst = 1
        rw [hdiag, Int.units_mul_self, mul_one]) with
    add_comm := fun x y => by
      refine ext' (mul_comm _ _) ?_
      show x.snd * y.snd * d x.fst y.fst = y.snd * x.snd * d y.fst x.fst
      rw [hsymm, mul_comm x.snd] }

end SignExtension

/-- **A symmetric two-cocycle with trivial diagonal on a group of exponent two is a
coboundary.**  Let `V` be a commutative group in which every element squares to `1`, and `d` a
function of two elements of `V` with values `±1` such that `d a b = d b a`,
`d a b * d (a * b) c = d b c * d a (b * c)` and `d a a = 1`.  Then there is a function `η` on
`V` with values `±1` such that `η 1 = 1` and `d a b = η a * η b * η (a * b)`. -/
theorem exists_eq_mul_mul_of_symmetric_cocycle (hV : ∀ v : V, v * v = 1) (d : V → V → ℤˣ)
    (hsymm : ∀ a b, d a b = d b a)
    (hcoc : ∀ a b c, d a b * d (a * b) c = d b c * d a (b * c)) (hdiag : ∀ a, d a a = 1) :
    ∃ η : V → ℤˣ, η 1 = 1 ∧ ∀ a b, d a b = η a * η b * η (a * b) := by
  let _ : AddCommGroup (SignExtension d) := SignExtension.addCommGroup hV hsymm hcoc hdiag
  have hadd : ∀ x y : SignExtension d,
      x + y = ⟨x.fst * y.fst, x.snd * y.snd * d x.fst y.fst⟩ := fun _ _ => rfl
  have h2 : ∀ x : SignExtension d, 2 • x = 0 := fun x => by
    rw [two_nsmul]
    exact neg_add_cancel x
  have h2' : ∀ a : Additive V, 2 • a = 0 := fun a => by
    rw [two_nsmul]
    exact congrArg Additive.ofMul (hV a.toMul)
  let _ : Module (ZMod 2) (SignExtension d) := AddCommGroup.zmodModule h2
  let _ : Module (ZMod 2) (Additive V) := AddCommGroup.zmodModule h2'
  let p : SignExtension d →+ Additive V :=
    { toFun := fun x => Additive.ofMul x.fst
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hp : Function.Surjective (p.toZModLinearMap 2) := fun a => ⟨⟨a.toMul, 1⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := (p.toZModLinearMap 2).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hp)
  have hσ' : ∀ a : V, (σ (Additive.ofMul a)).fst = a := fun a =>
    congrArg Additive.toMul (LinearMap.congr_fun hσ (Additive.ofMul a))
  refine ⟨fun a => (σ (Additive.ofMul a)).snd, ?_, fun a b => ?_⟩
  · have h : σ (Additive.ofMul (1 : V)) = 0 := map_zero σ
    show (σ (Additive.ofMul (1 : V))).snd = 1
    rw [h]
    rfl
  · have h : σ (Additive.ofMul (a * b)) = σ (Additive.ofMul a) + σ (Additive.ofMul b) :=
      map_add σ (Additive.ofMul a) (Additive.ofMul b)
    have h' := congrArg SignExtension.snd h
    rw [hadd] at h'
    simp only [hσ'] at h'
    show d a b = (σ (Additive.ofMul a)).snd * (σ (Additive.ofMul b)).snd *
      (σ (Additive.ofMul (a * b))).snd
    rw [h', ← mul_assoc, Int.units_mul_self, one_mul]

end CommGroup
