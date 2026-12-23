/-
The groups `Ext^n(X, Y)` as a module over the Yoneda ring of `X`.
-/
import Canon.Algebra.Homology.YonedaRing
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Opposite

/-!
# The module `Ext^•(X, Y)` over the Yoneda ring of `X`

For objects `X`, `Y` of an abelian category the classes of `Ext^•(X, X)` act on those of
`Ext^•(X, Y)` from the right, by the Yoneda composite.  For the trivial module `X = k` over a
bialgebra `H` this is the cohomology `H^•(H, Y)` as a module over the cohomology algebra of `H`.

## Main definitions

* `FurtherTheorems.PointedHopf.ExtModule X Y`: the module `Ext^•(X, Y)`.
* `FurtherTheorems.PointedHopf.ExtModule.of n`: its part of degree `n`.
-/

noncomputable section

universe w v u

open DirectSum CategoryTheory CategoryTheory.Abelian

namespace FurtherTheorems.PointedHopf

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace ExtModule

variable {X Y : C}

/-- A composite does not depend on the name of its degree. -/
theorem of_comp_congr {a b c c' : ℕ} (α : Ext X X a) (β : Ext X Y b) (h : a + b = c)
    (h' : a + b = c') : DirectSum.of (fun n => Ext X Y n) c (α.comp β h) =
      DirectSum.of (fun n => Ext X Y n) c' (α.comp β h') := by
  subst h
  subst h'
  rfl

/-- The map `x ↦ a` followed by `x`, for a class `a` of `Ext^i(X, X)`. -/
def precomp {i : ℕ} (a : Ext X X i) : (⨁ n : ℕ, Ext X Y n) →+ ⨁ n : ℕ, Ext X Y n :=
  DirectSum.toAddMonoid fun j => (DirectSum.of (fun n => Ext X Y n) (i + j)).comp
    (AddMonoidHom.mk' (fun x => a.comp x rfl) fun _ _ => Ext.comp_add _ _ _ _)

/-- The composite of two classes. -/
theorem precomp_of {i j : ℕ} (a : Ext X X i) (x : Ext X Y j) :
    precomp a (DirectSum.of (fun n => Ext X Y n) j x) = DirectSum.of _ (i + j) (a.comp x rfl) :=
  DirectSum.toAddMonoid_of _ j x

/-- The biadditive map `(a, x) ↦ a` followed by `x` on `Ext^•(X, X)` and `Ext^•(X, Y)`. -/
def comp : ExtAlgebra X →+ (⨁ n : ℕ, Ext X Y n) →+ ⨁ n : ℕ, Ext X Y n :=
  DirectSum.toAddMonoid fun i => AddMonoidHom.mk' precomp fun a b =>
    DirectSum.addHom_ext fun j x => by
      rw [AddMonoidHom.add_apply, precomp_of, precomp_of, precomp_of, Ext.add_comp, map_add]

/-- The composite of two classes. -/
theorem comp_of_of {i j : ℕ} (a : Ext X X i) (x : Ext X Y j) :
    comp (ExtAlgebra.of i a) (DirectSum.of (fun n => Ext X Y n) j x) =
      DirectSum.of _ (i + j) (a.comp x rfl) :=
  (DFunLike.congr_fun (DirectSum.toAddMonoid_of _ i a) _).trans (precomp_of a x)

variable (X Y) in
/-- The Yoneda ring of `X` acts on `Ext^•(X, Y)` from the right by composition. -/
@[instance_reducible]
def action : Module (ExtAlgebra X)ᵐᵒᵖ (⨁ n : ℕ, Ext X Y n) where
  smul a x := comp a.unop x
  one_smul x := by
    change comp 1 x = x
    induction x using DirectSum.induction_on with
    | zero => exact map_zero _
    | of n f =>
      rw [ExtAlgebra.one_def, comp_of_of, of_comp_congr _ _ rfl (zero_add n), Ext.mk₀_id_comp]
    | add x y hx hy => rw [map_add, hx, hy]
  mul_smul a b x := by
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    change comp (b * a) x = comp a (comp b x)
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | of n f =>
      induction a using ExtAlgebra.induction_on with
      | zero => simp only [mul_zero, map_zero, AddMonoidHom.zero_apply]
      | add a a' h h' => simp only [mul_add, map_add, AddMonoidHom.add_apply, h, h']
      | of' i a =>
        induction b using ExtAlgebra.induction_on with
        | zero => simp only [zero_mul, map_zero, AddMonoidHom.zero_apply]
        | add b b' h h' => simp only [add_mul, map_add, AddMonoidHom.add_apply, h, h']
        | of' j b =>
          rw [ExtAlgebra.of_mul_of, comp_of_of, comp_of_of, comp_of_of,
            ← of_comp_congr a (b.comp f rfl) (c := j + i + n) (by omega) rfl,
            ← Ext.comp_assoc a b f (add_comm i j) rfl (by omega)]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  add_smul a b x := DFunLike.congr_fun (map_add comp a.unop b.unop) x
  zero_smul x := DFunLike.congr_fun (map_zero comp) x

end ExtModule

/-- The direct sum **`Ext^•(X, Y) = ⨁_{n ≥ 0} Ext^n(X, Y)`** for objects `X`, `Y` of an abelian
category, as a right module over the Yoneda ring `Ext^•(X, X)`: a class `a` of `Ext^i(X, X)` sends
a class `x` of `Ext^j(X, Y)` to the Yoneda composite `a` followed by `x`, of degree `i + j`.

For the trivial module `X = k` of a bialgebra `H` and an `H`-module `Y` this is the cohomology
`H^•(H, Y)` over the cohomology algebra `H^•(H, k)`.

See more: mpsw-cohomology-finite-dimensional p.30
See more: etingof-ostrik-finite-tensor-categories p.10
See more: standard textbooks
Convention: a right module is a module over the opposite ring; `Ext` is Mathlib's, by morphisms in the derived category, and in the Yoneda ring `f * g` is `g` followed by `f`. -/
def ExtModule (X Y : C) : ModuleCat.{w} (ExtAlgebra X)ᵐᵒᵖ :=
  letI := ExtModule.action X Y
  ModuleCat.of (ExtAlgebra X)ᵐᵒᵖ (⨁ n : ℕ, Ext X Y n)

namespace ExtModule

variable {X Y : C}

/-- The element of `Ext^•(X, Y)` given by a class of degree `n`. -/
def of (n : ℕ) : Ext X Y n →+ ExtModule X Y := DirectSum.of (fun m => Ext X Y m) n

/-- A class `a` sends a class `x` to the composite of `a` followed by `x`. -/
theorem op_smul_of {i j : ℕ} (a : Ext X X i) (x : Ext X Y j) :
    MulOpposite.op (ExtAlgebra.of i a) • of j x = of (i + j) (a.comp x rfl) :=
  comp_of_of a x

/-- A predicate holds on `Ext^•(X, Y)` when it holds on the classes of each degree and is stable
under sums. -/
theorem induction_on {P : ExtModule X Y → Prop} (x : ExtModule X Y) (zero : P 0)
    (of' : ∀ (n : ℕ) (f : Ext X Y n), P (of n f)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  DirectSum.induction_on x zero of' add

end ExtModule

end FurtherTheorems.PointedHopf

end
