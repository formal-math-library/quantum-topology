import Canon.Lemmas.ComplementaryLemmas.LaxMonoid.Determined

/-!
# Right-lax functors between preordered monoids

A preordered monoid is a 2-category with one object. The right-lax functors from a preordered monoid
`M` to a partially ordered monoid `N` are the monotone functions `h : M → N` with `h 1 = 1` and
`h a * h b ≤ h (a * b)`. For the non-unital ones the condition at the unit is `1 ≤ h 1`.

## Main definitions

* `ComplementaryLemmas.rightLaxFunctorEquiv`: right-lax functors and functions.
* `ComplementaryLemmas.nonUnitalRightLaxFunctorEquiv`: non-unital right-lax functors and functions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat SimplicialObject

namespace ComplementaryLemmas

noncomputable section

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {M N : Type u} [Monoid M] [Preorder M]
  [Monoid N]

section Preorder

variable [Preorder N] (F : DeltaMap W (monoidChainNerve M) (monoidChainNerve N))

/-- The value of a lax functor between preordered monoids at an element. -/
def laxValue (a : M) : N :=
  (chainOf F (n := ⦋1⦌) (monoidChainNerve.vertex (MonoidChain.ofList [a] 1))).1 0 1

/-- The value of a lax functor at the 1-morphism of an element. -/
theorem app_vertex (a : M) :
    (F.app (op ⦋1⦌)).app (op ⦋0⦌) (monoidChainNerve.vertex (MonoidChain.ofList [a] 1)) =
      monoidChainNerve.vertex (MonoidChain.ofList [laxValue F a] 1) :=
  nerveEquiv.injective (MonoidChain.eq_ofList_one (chainOf F (n := ⦋1⦌) _))

end Preorder

/-- Lax functors from a preordered monoid to a partially ordered monoid that preserve the
coCartesian edges over the inert maps are equal if they have the same values. -/
theorem laxMap_ext_value [PartialOrder N]
    {F G : DeltaMap W (monoidChainNerve M) (monoidChainNerve N)}
    (hW : ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n), SimplexCategory.IsInert θ → W θ)
    (h : ∀ a, laxValue F a = laxValue G a) : F = G :=
  laxMap_ext_one (monoidChainNerve_quasicategory M) hW fun x =>
    (chainOf_one (app_vertex F) x).trans ((h _).trans (chainOf_one (app_vertex G) x).symm)

/-- The values of the lax functor of a function. -/
theorem laxValue_laxMap [Preorder N] [MulLeftMono N] [MulRightMono N] (h : M → N) (hm : Monotone h)
    (h₁ : 1 ≤ h 1) (h₂ : ∀ a b, h a * h b ≤ h (a * b))
    (hW : ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n), W θ → ∀ x : ((monoidChainNerve M).obj (op n)) _⦋0⦌,
      (LaxWeight.ofFun h hm h₁ h₂).chain (((monoidChainNerve M).map θ.op).app _ x) ≤
        MonoidChain.reindex θ.toOrderHom ((LaxWeight.ofFun h hm h₁ h₂).chain x)) (a : M) :
    laxValue ((LaxWeight.ofFun h hm h₁ h₂).laxMap (monoidChainNerve_quasicategory M) W hW) a =
      h a := by
  rw [laxValue, chainOf_laxMap, LaxWeight.chain_ofFun]
  exact MonoidChain.ofList_one_entry _

variable [PartialOrder N] [MulLeftMono N] [MulRightMono N]

/-- The right-lax functor of a function with `h 1 = 1`. -/
def rightLaxOfFun (h : M → N) (hm : Monotone h) (h₁ : h 1 = 1) (h₂ : ∀ a b, h a * h b ≤ h (a * b)) :
    RightLaxFunctor (monoidChainNerve M) (monoidChainNerve N) :=
  (LaxWeight.ofFun h hm h₁.ge h₂).laxMap (monoidChainNerve_quasicategory M) _
    fun _ _ θ hθ => LaxWeight.chain_le_of_isIdle _ (fun x => (congrArg h
      ((nerveEquiv (C := MonoidChain M 0) x).2.1 0 0 le_rfl)).trans_le h₁.le) θ hθ

/-- The non-unital right-lax functor of a function. -/
def nonUnitalRightLaxOfFun (h : M → N) (hm : Monotone h) (h₁ : 1 ≤ h 1)
    (h₂ : ∀ a b, h a * h b ≤ h (a * b)) :
    NonUnitalRightLaxFunctor (monoidChainNerve M) (monoidChainNerve N) :=
  (LaxWeight.ofFun h hm h₁ h₂).laxMap (monoidChainNerve_quasicategory M) _
    fun _ _ θ hθ => LaxWeight.chain_le_of_isInert _ θ hθ

/-- The right-lax functors from a preordered monoid `M` to a partially ordered monoid `N` are the
monotone functions `h` with `h 1 = 1` and `h a * h b ≤ h (a * b)`. -/
def rightLaxFunctorEquiv : RightLaxFunctor (monoidChainNerve M) (monoidChainNerve N) ≃
    {h : M → N // Monotone h ∧ h 1 = 1 ∧ ∀ a b, h a * h b ≤ h (a * b)} where
  toFun F := ⟨laxValue F, monotone_of_laxMap (app_vertex F),
    le_antisymm (le_one_of_laxMap (app_vertex F) isIdle_σ_zero) (one_le_of_laxMap (app_vertex F)),
    mul_le_of_laxMap (app_vertex F) (isIdle_of_isInert isInert_δ_two)
      (isIdle_of_isInert isInert_δ_zero)⟩
  invFun h := rightLaxOfFun h.1 h.2.1 h.2.2.1 h.2.2.2
  left_inv _ := laxMap_ext_value (fun _ _ _ => isIdle_of_isInert) (laxValue_laxMap _ _ _ _ _)
  right_inv _ := Subtype.ext (funext fun a => laxValue_laxMap _ _ _ _ _ a)

/-- The non-unital right-lax functors from a preordered monoid `M` to a partially ordered monoid `N`
are the monotone functions `h` with `1 ≤ h 1` and `h a * h b ≤ h (a * b)`. -/
def nonUnitalRightLaxFunctorEquiv :
    NonUnitalRightLaxFunctor (monoidChainNerve M) (monoidChainNerve N) ≃
      {h : M → N // Monotone h ∧ 1 ≤ h 1 ∧ ∀ a b, h a * h b ≤ h (a * b)} where
  toFun F := ⟨laxValue F, monotone_of_laxMap (app_vertex F), one_le_of_laxMap (app_vertex F),
    mul_le_of_laxMap (app_vertex F) isInert_δ_two isInert_δ_zero⟩
  invFun h := nonUnitalRightLaxOfFun h.1 h.2.1 h.2.2.1 h.2.2.2
  left_inv _ := laxMap_ext_value (fun _ _ _ => id) (laxValue_laxMap _ _ _ _ _)
  right_inv _ := Subtype.ext (funext fun a => laxValue_laxMap _ _ _ _ _ a)

end

end ComplementaryLemmas
