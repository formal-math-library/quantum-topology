import Canon.Algebra.Module.ConjugateBimodule
import Canon.Morita.ConjugateBimodule
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Data.Complex.Basic

/-!
# Tests for the conjugate bimodule

The two actions of the conjugate, written out; the conjugate is again a bimodule, over the same
ground ring, and conjugating twice gives the bimodule back. Example: `ℂ` as a bimodule over
itself whose right action is twisted by complex conjugation; its conjugate has the left action
twisted instead, complex conjugation is an isomorphism from the bimodule to its conjugate, and
the identity is not. The last test links the notion to `Morita.Bimodule.conj`, the conjugate of a
bimodule given by its two action homomorphisms.
-/

namespace Module.ConjugateBimoduleSanity

open MulOpposite

section General

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖᵐᵒᵖ M]

/-- `a ⋆ m`: the left action of `a` on the conjugate bimodule. -/
def lact (a : A) (m : M) : M :=
  (conjugateBimodule A M).1.toDistribMulAction.toMulAction.toSMul.smul a m

/-- `m ⋆ a^op`, for `b = op a^op`: the right action of `a^op` on the conjugate bimodule. -/
def ract (b : Aᵐᵒᵖᵐᵒᵖ) (m : M) : M :=
  (conjugateBimodule A M).2.toDistribMulAction.toMulAction.toSMul.smul b m

/-- The new left action is the old right action: `a ⋆ m = m · a^op`. -/
theorem lact_eq (a : A) (m : M) : lact a m = op (op a) • m :=
  rfl

/-- The new right action is the old left action: `m ⋆ a^op = a · m`. -/
theorem ract_eq (a : A) (m : M) : ract (op (op a)) m = a • m :=
  rfl

/-- The conjugate of a bimodule is a bimodule: if the old actions commute, so do the new. -/
theorem lact_ract_comm [SMulCommClass A Aᵐᵒᵖᵐᵒᵖ M] (a : A) (b : Aᵐᵒᵖᵐᵒᵖ) (m : M) :
    lact a (ract b m) = ract b (lact a m) :=
  (smul_comm (unop (unop b)) (op (op a)) m).symm

/-- The left action of `a` on the conjugate of the bimodule with left action `l` and right action
`r`, the two structures being given explicitly. -/
def lactOf (l : Module A M) (r : Module Aᵐᵒᵖᵐᵒᵖ M) (a : A) (m : M) : M :=
  (@conjugateBimodule A M _ _ l r).1.toDistribMulAction.toMulAction.toSMul.smul a m

/-- The right action of `b` on the conjugate of the bimodule with left action `l` and right
action `r`, the two structures being given explicitly. -/
def ractOf (l : Module A M) (r : Module Aᵐᵒᵖᵐᵒᵖ M) (b : Aᵐᵒᵖᵐᵒᵖ) (m : M) : M :=
  (@conjugateBimodule A M _ _ l r).2.toDistribMulAction.toMulAction.toSMul.smul b m

/-- Conjugating twice gives the left action back: the left action of the conjugate of the
conjugate is the given left action. -/
theorem lactOf_conjugateBimodule (a : A) (m : M) :
    lactOf (conjugateBimodule A M).1 (conjugateBimodule A M).2 a m = a • m :=
  rfl

/-- Conjugating twice gives the right action back. -/
theorem ractOf_conjugateBimodule (b : Aᵐᵒᵖᵐᵒᵖ) (m : M) :
    ractOf (conjugateBimodule A M).1 (conjugateBimodule A M).2 b m = b • m :=
  rfl

omit [Module A M] [Module Aᵐᵒᵖᵐᵒᵖ M] in
/-- Conjugating once exchanges the two actions: the left action of the conjugate is the given
right action and the right action of the conjugate is the given left action. -/
theorem lactOf_ractOf (l : Module A M) (r : Module Aᵐᵒᵖᵐᵒᵖ M) (a : A) (m : M) :
    lactOf l r a m = r.toDistribMulAction.toMulAction.toSMul.smul (op (op a)) m ∧
      ractOf l r (op (op a)) m = l.toDistribMulAction.toMulAction.toSMul.smul a m :=
  ⟨rfl, rfl⟩

/-- The ground ring acts on the conjugate as on `M`: if `M` is a module over a commutative ring
`k` and the two actions are those of a bimodule over the `k`-algebra `A`, the new left action is
again compatible with `k`. -/
theorem lact_algebraMap {k : Type*} [CommRing k] [Algebra k A] [Module k M]
    [IsScalarTower k Aᵐᵒᵖᵐᵒᵖ M] (c : k) (m : M) :
    lact (algebraMap k A c) m = c • m := by
  rw [lact_eq, ← algebraMap_smul Aᵐᵒᵖᵐᵒᵖ c m]
  rfl

/-- The same for the new right action. -/
theorem ract_algebraMap {k : Type*} [CommRing k] [Algebra k A] [Module k M]
    [IsScalarTower k A M] (c : k) (m : M) :
    ract (op (op (algebraMap k A c))) m = c • m := by
  rw [ract_eq, algebraMap_smul]

end General

section Complex

/-- The right action of `ℂᵐᵒᵖ` on `ℂ` twisted by complex conjugation: `m · a^op = conj(a) m`.
With left multiplication it makes `ℂ` a `ℂ`-`ℂᵐᵒᵖ`-bimodule over the real numbers. -/
abbrev conjRight : Module ℂᵐᵒᵖᵐᵒᵖ ℂ :=
  Module.compHom ℂ ((starRingEnd ℂ).comp (RingEquiv.opOp ℂ).symm.toRingHom)

/-- The twisted right action, written out. -/
theorem conjRight_smul (a m : ℂ) :
    conjRight.toDistribMulAction.toMulAction.toSMul.smul (op (op a)) m = star a * m :=
  rfl

/-- In the conjugate of the twisted bimodule the left action is twisted: `a ⋆ m = conj(a) m`. -/
theorem lact_conjRight (a m : ℂ) : @lact ℂ ℂ _ _ _ conjRight a m = star a * m :=
  rfl

/-- In the conjugate of the twisted bimodule the right action is not twisted:
`m ⋆ a^op = a m`. -/
theorem ract_conjRight (a m : ℂ) : @ract ℂ ℂ _ _ _ conjRight (op (op a)) m = a * m :=
  rfl

/-- Complex conjugation is an isomorphism from the twisted bimodule to its conjugate: it carries
the left action `a m` to the new left action. -/
theorem star_mul_eq_lact (a m : ℂ) : star (a * m) = @lact ℂ ℂ _ _ _ conjRight a (star m) := by
  rw [lact_conjRight, star_mul']

/-- Complex conjugation carries the old right action `m · a^op = conj(a) m` to the new right
action. -/
theorem star_conjRight_eq_ract (a m : ℂ) :
    star (star a * m) = @ract ℂ ℂ _ _ _ conjRight (op (op a)) (star m) := by
  rw [ract_conjRight, star_mul', star_star]

/-- The conjugate differs from the bimodule: `i ⋆ 1 = -i`, while `i · 1 = i`. -/
theorem lact_conjRight_I : @lact ℂ ℂ _ _ _ conjRight Complex.I 1 = -Complex.I := by
  rw [lact_conjRight, mul_one]
  exact Complex.conj_I

/-- On the right the conjugate is not twisted: `1 ⋆ i^op = i`, while `1 · i^op = -i`. -/
theorem ract_conjRight_I : @ract ℂ ℂ _ _ _ conjRight (op (op Complex.I)) 1 = Complex.I := by
  rw [ract_conjRight, mul_one]

/-- The same two values with the two structures written out: in the conjugate of `ℂ` with left
multiplication and the right action twisted by complex conjugation, `i` acts on `1` from the
left as `-i` and from the right as `i`. -/
theorem lactOf_ractOf_conjRight_I :
    lactOf (Semiring.toModule : Module ℂ ℂ) conjRight Complex.I 1 = -Complex.I ∧
      ractOf (Semiring.toModule : Module ℂ ℂ) conjRight (op (op Complex.I)) 1 = Complex.I :=
  ⟨lact_conjRight_I, ract_conjRight_I⟩

/-- The identity of `ℂ` is no isomorphism from the twisted bimodule to its conjugate. -/
theorem not_lact_conjRight_eq_mul : ¬ ∀ a m : ℂ, @lact ℂ ℂ _ _ _ conjRight a m = a * m := by
  intro h
  have h1 := h Complex.I 1
  rw [lact_conjRight_I, mul_one] at h1
  have h2 := congrArg Complex.im h1
  rw [Complex.neg_im, Complex.I_im] at h2
  exact two_ne_zero (α := ℝ) (by
    rw [← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.1 h2)

end Complex

section Link

/-- `Module.conjugateBimodule` agrees with `Morita.Bimodule.conj`: for the module structures over
`A` and `Aᵐᵒᵖᵐᵒᵖ` that an `A`-`Aᵐᵒᵖ`-bimodule structure `s` over `k` induces, its two values act
as the left and the right action of `s.conj`. -/
theorem conjugateBimodule_eq_conj {k A X : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup X] [Module k X] (s : Morita.Bimodule k A Aᵐᵒᵖ X) (a : A) (b : Aᵐᵒᵖᵐᵒᵖ) (x : X) :
    (@conjugateBimodule A X _ _ (Module.compHom X s.lsmul.toRingHom)
        (Module.compHom X s.rsmul.toRingHom)).1.toDistribMulAction.toMulAction.toSMul.smul a x =
        s.conj.lsmul a x ∧
      (@conjugateBimodule A X _ _ (Module.compHom X s.lsmul.toRingHom)
        (Module.compHom X s.rsmul.toRingHom)).2.toDistribMulAction.toMulAction.toSMul.smul b x =
        s.conj.rsmul b x :=
  ⟨rfl, rfl⟩

end Link

end Module.ConjugateBimoduleSanity
