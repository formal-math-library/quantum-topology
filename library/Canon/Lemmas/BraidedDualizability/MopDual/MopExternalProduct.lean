/-
External products with the identity bimodule category of the monoidal opposite as products
with that of the multiplication opposite.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.MopRestrict
import Canon.PrTensor.ExternalProduct

/-!
# From the monoidal opposite to the multiplication opposite: external products

* `nonempty_externalProduct_restrictLeft`: a product of a bimodule category with the identity
  of `mop C` on the right, over a product with target `mop C`, gives one for `C.mulOpposite`.
* `nonempty_externalProduct_restrictRight`: the same with the identity on the left.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C : TensCat k}

/-- A product of `M` and the identity of `mop C` is, after restriction, one of `M` and the
identity of `C.mulOpposite`. -/
theorem nonempty_externalProduct_restrictLeft {A B W : TensCat k} {M : BimodCatB A B}
    {U : TensCat.Product A (mop C) (mop C)} {T : TensCat.Product B (mop C) W}
    {I : BimodCatB (mop C) W}
    (e : BimodCatB.ExternalProduct M (BimodCatB.regular (mop C)) U T I) :
    Nonempty (BimodCatB.ExternalProduct M (BimodCatB.regular C.mulOpposite)
      (targetMopProduct (C := C) (rightMopProduct U)) (rightMopProduct T) (restrictLeft I)) := by
  have : (mopIsomorphism C).functor.Additive := (isCocontinuousLinear_toMop C).1
  have : (mopIsomorphism C).functor.Linear k := (isCocontinuousLinear_toMop C).2.1
  have : (CategoryTheory.Equivalence.refl (C := M.carrier)).functor.Additive :=
    inferInstanceAs (𝟭 M.carrier).Additive
  have : (CategoryTheory.Equivalence.refl (C := M.carrier)).functor.Linear k :=
    inferInstanceAs ((𝟭 M.carrier).Linear k)
  exact ⟨{
    functor := 𝟭 M.carrier ⋙ e.functor ⋙
      (Functor.whiskeringLeft _ _ I.carrier).obj (toMop C)
    isDeligneKellyProduct := e.isDeligneKellyProduct.precomp_equivalence
      CategoryTheory.Equivalence.refl (mopIsomorphism C)
    leftIso := fun a c m n => e.leftIso a ((toMop C).obj c) m ((toMop C).obj n)
    rightIso := fun m n b c => e.rightIso m ((toMop C).obj n) b ((toMop C).obj c)
    leftIso_naturality := fun f₁ f₂ g h =>
      e.leftIso_naturality f₁ ((toMop C).map f₂) g ((toMop C).map h)
    rightIso_naturality := fun g h f₁ f₂ =>
      e.rightIso_naturality g ((toMop C).map h) f₁ ((toMop C).map f₂)
    leftIso_associativity := fun a a' c c' m n => e.leftIso_associativity a a'
      ((toMop C).obj c) ((toMop C).obj c') m ((toMop C).obj n)
    leftIso_unitality := fun m n => e.leftIso_unitality m ((toMop C).obj n)
    rightIso_associativity := fun m n b b' c c' => e.rightIso_associativity m
      ((toMop C).obj n) b b' ((toMop C).obj c) ((toMop C).obj c')
    rightIso_unitality := fun m n => e.rightIso_unitality m ((toMop C).obj n)
    middle := fun a c m n b c' => e.middle a ((toMop C).obj c) m ((toMop C).obj n) b
      ((toMop C).obj c') }⟩

/-- A product of the identity of `mop C` and `N` is, after restriction, one of the identity of
`C.mulOpposite` and `N`. -/
theorem nonempty_externalProduct_restrictRight {A B W : TensCat k} {N : BimodCatB A B}
    {T : TensCat.Product (mop C) A W} {U : TensCat.Product (mop C) B (mop C)}
    {J : BimodCatB W (mop C)}
    (e : BimodCatB.ExternalProduct (BimodCatB.regular (mop C)) N T U J) :
    Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular C.mulOpposite) N
      (leftMopProduct T) (targetMopProduct (C := C) (leftMopProduct U)) (restrictRight J)) := by
  have : (mopIsomorphism C).functor.Additive := (isCocontinuousLinear_toMop C).1
  have : (mopIsomorphism C).functor.Linear k := (isCocontinuousLinear_toMop C).2.1
  have : (CategoryTheory.Equivalence.refl (C := N.carrier)).functor.Additive :=
    inferInstanceAs (𝟭 N.carrier).Additive
  have : (CategoryTheory.Equivalence.refl (C := N.carrier)).functor.Linear k :=
    inferInstanceAs ((𝟭 N.carrier).Linear k)
  exact ⟨{
    functor := toMop C ⋙ e.functor ⋙
      (Functor.whiskeringLeft _ _ J.carrier).obj (𝟭 N.carrier)
    isDeligneKellyProduct := e.isDeligneKellyProduct.precomp_equivalence
      (mopIsomorphism C) CategoryTheory.Equivalence.refl
    leftIso := fun c a m n => e.leftIso ((toMop C).obj c) a ((toMop C).obj m) n
    rightIso := fun m n c b => e.rightIso ((toMop C).obj m) n ((toMop C).obj c) b
    leftIso_naturality := fun f₁ f₂ g h =>
      e.leftIso_naturality ((toMop C).map f₁) f₂ ((toMop C).map g) h
    rightIso_naturality := fun g h f₁ f₂ =>
      e.rightIso_naturality ((toMop C).map g) h ((toMop C).map f₁) f₂
    leftIso_associativity := fun c c' a a' m n => e.leftIso_associativity ((toMop C).obj c)
      ((toMop C).obj c') a a' ((toMop C).obj m) n
    leftIso_unitality := fun m n => e.leftIso_unitality ((toMop C).obj m) n
    rightIso_associativity := fun m n c c' b b' => e.rightIso_associativity ((toMop C).obj m)
      n ((toMop C).obj c) ((toMop C).obj c') b b'
    rightIso_unitality := fun m n => e.rightIso_unitality ((toMop C).obj m) n
    middle := fun c a m n c' b => e.middle ((toMop C).obj c) a ((toMop C).obj m) n
      ((toMop C).obj c') b }⟩

end BraidedDualizability.TensDual
