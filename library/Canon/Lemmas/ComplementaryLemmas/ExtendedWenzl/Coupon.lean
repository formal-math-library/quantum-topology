/-
Coupons on upward points in Blanchet's category.
-/
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.Homfly.SUNSkein.WordRetract
import Canon.Lemmas.QuantumSl2.RMatrix

/-!
# Coupons beside a morphism

A morphism from the `N`-th tensor power of an object to the unit object can be put, once or several
times, to the left of any morphism out of a tensor power. In Blanchet's category `H^{N,K}` the
coupon into which `N` upward points go is such a morphism.

## Main definitions

* `ComplementaryLemmas.besideCopies c l f`: the morphism `f` with `l` copies of `c` on its left.
* `ComplementaryLemmas.upwardPoint x s`: one upward point, as an object of `H^{N,K}`.
* `ComplementaryLemmas.coupon x s`: the coupon on `N` upward points.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB Homfly SUNSkeinCategory

noncomputable section

universe w v u

namespace ComplementaryLemmas

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} {N : ℕ}

/-- `l` copies side by side of a morphism from the `N`-th tensor power of `X` to the unit. -/
def couponCopies (c : tensorPow X N ⟶ 𝟙_ C) : (l : ℕ) → (tensorPow X (N * l) ⟶ 𝟙_ C)
  | 0 => 𝟙 (𝟙_ C)
  | l + 1 => (QuantumSl2.tensorPowAdd X N (N * l)).inv ≫ (c ⊗ₘ couponCopies c l) ≫ (λ_ (𝟙_ C)).hom

/-- The morphism `f` with `l` copies of `c` on its left. -/
def besideCopies (c : tensorPow X N ⟶ 𝟙_ C) (l : ℕ) {n : ℕ} {Y : C} (f : tensorPow X n ⟶ Y) :
    tensorPow X (n + N * l) ⟶ Y :=
  (QuantumSl2.tensorPowAdd X (N * l) n).inv ≫ (couponCopies c l ⊗ₘ f) ≫ (λ_ Y).hom

end Monoidal

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- One upward point, as an object of `H^{N,K}`. -/
def upwardPoint : SUNSkeinCategory k N x s :=
  (⟨(wordClass x s).obj (FT.of [false]), isLabelled_wordClass x s _⟩ :
    (isLabelled k N x s).FullSubcategory)

/-- The skein category with coupons in its completion by all idempotents. -/
def skeinCompletion : CouponSkeinCategory k N x s ⥤ completedCouponSkein k N x s :=
  Idempotents.toKaroubi (CouponSkeinCategory k N x s)

instance : (skeinCompletion (k := k) (N := N) x s).Braided :=
  Idempotents.Karoubi.toKaroubiBraided

instance : (skeinCompletion (k := k) (N := N) x s).Additive :=
  inferInstanceAs (Idempotents.toKaroubi (CouponSkeinCategory k N x s)).Additive

instance : (skeinCompletion (k := k) (N := N) x s).Linear k where
  map_smul _ _ := Idempotents.Karoubi.Hom.ext rfl

/-- The skein category with coupons in its purified completion. -/
def skeinClass : CouponSkeinCategory k N x s ⥤ purifiedCouponSkein k N x s :=
  skeinCompletion x s ⋙ (sunNegligibleIdeal k N x s).quotientFunctor

instance : (skeinClass (k := k) (N := N) x s).Braided :=
  inferInstanceAs (skeinCompletion x s ⋙ (sunNegligibleIdeal k N x s).quotientFunctor).Braided

instance : (skeinClass (k := k) (N := N) x s).Additive :=
  inferInstanceAs (skeinCompletion x s ⋙ (sunNegligibleIdeal k N x s).quotientFunctor).Additive

instance : (skeinClass (k := k) (N := N) x s).Linear k :=
  inferInstanceAs ((skeinCompletion x s ⋙ (sunNegligibleIdeal k N x s).quotientFunctor).Linear k)

/-- The combinations of tangles in the purified completion. -/
def tangleClass : FreeLinear k FT ⥤ purifiedCouponSkein k N x s :=
  FreeLinear.lift k (CouponSkeinCategory.inclusion x s) ⋙ skeinClass x s

instance : (tangleClass (k := k) (N := N) x s).Additive :=
  inferInstanceAs
    (FreeLinear.lift k (CouponSkeinCategory.inclusion x s) ⋙ skeinClass x s).Additive

instance : (tangleClass (k := k) (N := N) x s).Linear k :=
  inferInstanceAs
    ((FreeLinear.lift k (CouponSkeinCategory.inclusion x s) ⋙ skeinClass x s).Linear k)

instance : (tangleClass (k := k) (N := N) x s).Braided :=
  letI := FreeLinear.liftMonoidal (k := k) (CouponSkeinCategory.inclusion (k := k) (N := N) x s)
  letI := FreeLinear.liftBraided (k := k) (CouponSkeinCategory.inclusion (k := k) (N := N) x s)
  inferInstanceAs (FreeLinear.lift k (CouponSkeinCategory.inclusion x s) ⋙ skeinClass x s).Braided

/-- The powers of the upward point are the rows of upward points. -/
def upwardRowIso (n : ℕ) : (toPurified k N x s).obj (tensorPow (upwardPoint x s) n) ≅
    (tangleClass x s).obj (tensorPow (wordObj k [false]) n) :=
  powImageIso (toPurified k N x s) (Iso.refl _) n ≪≫
    (powImageIso (tangleClass x s) (Iso.refl _) n).symm

/-- The class of the coupon into which `N` upward points go. -/
def couponClass : (tangleClass (k := k) (N := N) x s).obj (tensorPow (wordObj k [false]) N) ⟶
    𝟙_ (purifiedCouponSkein k N x s) :=
  (skeinClass x s).map (CouponSkeinCategory.couponIn x s) ≫
    Functor.OplaxMonoidal.η (skeinClass x s)

/-- The coupon into which `N` upward points go, as a morphism of `H^{N,K}` to the empty object. -/
def coupon : tensorPow (upwardPoint (N := N) x s) N ⟶ 𝟙_ (SUNSkeinCategory k N x s) :=
  (toPurified k N x s).preimage ((upwardRowIso x s N).hom ≫ couponClass x s ≫
    Functor.LaxMonoidal.ε (toPurified k N x s))

end ComplementaryLemmas

end
