/-
Commutators of derivations of prefactorization algebras with the differential.
-/
import Canon.FieldTheory.TranslationAction

/-!
# Commutators with the differential

For a derivation `η` of degree `-1` of a prefactorization algebra `d η + η d` is a derivation of
degree zero, which commutes with the differential.

## Main definitions

* `PrefactorizationAlgebra.Derivation.commutator`: the commutator.
-/

open CategoryTheory TopologicalSpace

noncomputable section

universe u v w

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X}

/-- The differential of a product. -/
theorem d_mul_eq {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r p' q' r' : ℤ} (hr : p + q = r) (hp : p + 1 = p') (hq : q + 1 = q') (hr' : r + 1 = r')
    (a : (F.obj U).X p) (b : (F.obj V).X q) : (F.obj W).d r r' (F.mul hU hV h hr a b) =
      F.mul hU hV h (by omega) ((F.obj U).d p p' a) b +
        p.negOnePow • F.mul hU hV h (by omega) a ((F.obj V).d q q' b) := by
  subst hp hq hr'
  exact F.d_mul hU hV h hr a b

namespace Derivation

variable (η : F.Derivation (-1))

/-- A derivation of degree `-1` of a product. -/
theorem app_mul_eq {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r p' q' r' : ℤ} (hr : p + q = r) (hp : p + -1 = p') (hq : q + -1 = q') (hr' : r + -1 = r')
    (a : (F.obj U).X p) (b : (F.obj V).X q) : η.app W hr' (F.mul hU hV h hr a b) =
      F.mul hU hV h (by omega) (η.app U hp a) b +
        p.negOnePow • F.mul hU hV h (by omega) a (η.app V hq b) := by
  subst hp hq
  rw [η.app_mul hU hV h hr hr' a b, neg_one_mul, Int.negOnePow_neg]

/-- **The commutator with the differential.** -/
def commutator : F.Derivation 0 where
  app U p q h := IsLinearMap.mk' (fun a => (F.obj U).d (p + -1) q (η.app U rfl a) +
      η.app U (p := p + 1) (by omega) ((F.obj U).d p (p + 1) a))
    ⟨fun a b => by simp only [map_add]; abel, fun c a => by simp only [map_smul, smul_add]⟩
  app_extend {U V} hUV p q h a := by
    have hc (i j : ℤ) (b : (F.obj U).X i) : (F.obj V).d i j ((F.extend hUV).f i b) =
        (F.extend hUV).f j ((F.obj U).d i j b) :=
      congrArg (fun f => f.hom b) ((F.extend hUV).comm i j)
    simp only [IsLinearMap.mk'_apply, η.app_extend, hc, map_add]
  app_mul {U V W} hU hV hd p q r s hr hs a b := by
    obtain rfl : r = s := (add_zero r).symm.trans hs
    simp only [IsLinearMap.mk'_apply]
    rw [η.app_mul_eq hU hV hd hr (p' := p + -1) (q' := q + -1) rfl rfl,
      d_mul_eq hU hV hd hr (p' := p + 1) (q' := q + 1) rfl rfl]
    simp only [map_add, Units.smul_def, map_zsmul]
    rw [d_mul_eq hU hV hd _ (p' := p + 0) (q' := q + 1) (by omega) rfl,
      d_mul_eq hU hV hd _ (p' := p + 1) (q' := q + 0) rfl (by omega),
      η.app_mul_eq hU hV hd _ (p' := p + 0) (q' := q + -1) (by omega) rfl,
      η.app_mul_eq hU hV hd _ (p' := p + -1) (q' := q + 0) rfl (by omega)]
    · simp only [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def,
        Units.val_neg, Units.val_one, mul_neg, mul_one, neg_smul, smul_add, smul_smul,
        Int.units_coe_mul_self, one_smul, zero_mul, Int.negOnePow_zero, LinearMap.add_apply]
      module
    all_goals omega

/-- The commutator on elements. -/
theorem commutator_app (U : Opens X) {p q r s : ℤ} (h : p + 0 = s) (hq : p + -1 = q)
    (hr : p + 1 = r) (a : (F.obj U).X p) : η.commutator.app U h a =
      (F.obj U).d q s (η.app U hq a) + η.app U (by omega) ((F.obj U).d p r a) := by
  subst hq hr
  rfl

/-- The commutator commutes with the differential. -/
theorem commutator_d (U : Opens X) (p : ℤ) (a : (F.obj U).X p) :
    η.commutator.app U (add_zero (p + 1)) ((F.obj U).d p (p + 1) a) =
      (F.obj U).d p (p + 1) (η.commutator.app U (add_zero p) a) := by
  have hd (i j k : ℤ) (b : (F.obj U).X i) : (F.obj U).d j k ((F.obj U).d i j b) = 0 :=
    congrArg (fun f => f.hom b) ((F.obj U).d_comp_d i j k)
  rw [η.commutator_app U _ (q := p) (by omega) rfl, η.commutator_app U _ rfl rfl, hd, map_add, hd,
    map_zero, add_zero, zero_add]

end Derivation

end PrefactorizationAlgebra
