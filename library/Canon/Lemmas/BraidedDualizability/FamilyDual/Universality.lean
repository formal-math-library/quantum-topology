/-
Relative Deligne–Kelly products of families of vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Extension
import Canon.Lemmas.BraidedDualizability.RelativeProductSection

/-!
# Relative products of families

* `FamilyDual.isRelativeDeligneKellyProduct_fam`: the criterion for a balanced functor between
  families, for restrictions along injective maps of index types.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {I J P T : Type u}

attribute [local instance] famPreadditive famLinear

/-- A balanced functor of families is a relative Deligne–Kelly product when at some `n₀` it
restricts along an injective `a`, the action on `n₀` restricts along an injective `q`, and
the families `x ⊙ extend q y` vanish outside the image of `a`. -/
theorem isRelativeDeligneKellyProduct_fam [MonoidalRightAction (Fam k T) (Fam k I)]
    [MonoidalLeftAction (Fam k T) (Fam k J)]
    (B : TensorCat.BalancedFunctor k (Fam k T) (Fam k I) (Fam k J) (Fam k P))
    (hB : IsCocontinuousBilinear k B.functor) {a : P → I} (ha : Function.Injective a)
    {q : J → T} (hq : Function.Injective q) (n₀ : Fam k J)
    (β : B.functor.flip.obj n₀ ≅ pullback a)
    (ρ : (MonoidalLeftAction.curriedAction (Fam k T) (Fam k J)).flip.obj n₀ ≅ pullback q)
    (hzero : ∀ (x : Fam k I) (y : Fam k J) (i : I),
      (∀ p, a p ≠ i) → IsZero ((x ⊙ᵣ (extend q).obj y : Fam k I) i)) :
    IsRelativeDeligneKellyProduct k B := by
  have := isIso_pullbackExtendAdj_counit (k := k) ha
  have := isIso_pullbackExtendAdj_counit (k := k) hq
  let adjS := (pullbackExtendAdj a).ofNatIsoLeft β.symm
  let adjL := (pullbackExtendAdj q).ofNatIsoLeft ρ.symm
  have : IsIso adjS.counit := by
    simp only [adjS, Adjunction.ofNatIsoLeft_counit]
    infer_instance
  have : IsIso adjL.counit := by
    simp only [adjL, Adjunction.ofNatIsoLeft_counit]
    infer_instance
  refine isRelativeDeligneKellyProduct_of_adjoints B isLocallyPresentable_fam hB n₀
    (isCocontinuousLinear_extend ha) adjS adjL fun x y => ?_
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply]
  have : IsIso (β.symm.hom.app (x ⊙ᵣ (extend q).obj y) ≫
      (B.balancing x ((extend q).obj y) n₀).hom ≫
        (B.functor.obj x).map (adjL.counit.app y)) :=
    ((β.symm.app _) ≪≫ B.balancing x ((extend q).obj y) n₀ ≪≫
      (B.functor.obj x).mapIso ((asIso adjL.counit).app y)).isIso_hom
  exact isIso_homEquiv ha (hzero x y) _

end BraidedDualizability.FamilyDual
