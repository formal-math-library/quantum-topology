/-
Scalars on strips of an algebra.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerStrip
import Canon.Other.Proofs.Lemmas.Algebra.CornerAlgebra

/-!
# Scalars on strips

A strip of a `k`-algebra is a `k`-module. The scalars commute with the right action of the corner
and agree with those of the corner when the map into the algebra respects them.

## Main results

* `FloerLinks.Webster.Strip.isScalarTower_right`: the compatibility with the right action.
* `FloerLinks.Webster.Strip.smulCommClass_right`: the scalars commute with the right action.
-/

noncomputable section

universe u v

open MulOpposite

namespace FloerLinks.Webster.Strip

attribute [local instance] IsIdempotentElem.Corner.instModule

variable {k : Type v} [CommRing k] {A B R : Type u} [Ring A] [Ring B] [Ring R] [Algebra k R]
  {e : A} {f : B} {i : A →ₙ+* R} {he : IsIdempotentElem e} {j : B →ₙ+* R}
  {hf : IsIdempotentElem f}

instance instModuleScalars : Module k (Strip i he j hf) where
  smul c x := mk (c • x.val) (by rw [mul_smul_comm, x.left_val])
    (by rw [smul_mul_assoc, x.val_right])
  one_smul x := ext (one_smul k x.val)
  mul_smul c d x := ext (mul_smul c d x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul c d x := ext (add_smul c d x.val)
  zero_smul x := ext (zero_smul k x.val)

@[simp] theorem val_scalar_smul (c : k) (x : Strip i he j hf) : (c • x).val = c • x.val := rfl

instance smulCommClass_right : SMulCommClass hf.Cornerᵐᵒᵖ k (Strip i he j hf) :=
  ⟨fun b c x => ext (by simp)⟩

/-- The scalars agree with those of the corner acting on the right. -/
theorem isScalarTower_right [Algebra k B] (hj : ∀ (c : k) b, j (c • b) = c • j b) :
    IsScalarTower k hf.Cornerᵐᵒᵖ (Strip i he j hf) :=
  ⟨fun c b x => ext (by
    obtain ⟨b⟩ := b
    show x.val * j (c • cornerVal b) = c • (x.val * j (cornerVal b))
    rw [hj, mul_smul_comm])⟩

end FloerLinks.Webster.Strip

end
