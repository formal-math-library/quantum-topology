import Canon.HigherCat.Morita.Witnesses.Delooping
import Canon.HigherCat.MoritaGamma
import Canon.InfinityCat.DeltaOfSymmetric.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.HigherCat.AlgGammaElements
import Canon.Lemmas.HigherCat.DeltaPowerElements
import Canon.Lemmas.HigherCat.ElementsSegal
import Mathlib.Algebra.BigOperators.Pi

/-!
# The Morita `Γ`-object of a commutative monoid with one multiplication

A commutative monoid `M` is a symmetric monoidal infinity-category without morphisms other
than identities.  An algebra in it is an element `a` with `a * a = a` and `1 = a`: the unit is
the only algebra.  A bimodule over the unit is an arbitrary element of `M`, and the relative
tensor product of two bimodules over the unit is their product.  So the Morita category of
`M` with one multiplication is the delooping of `M`: one object, the elements of `M` as
1-morphisms, composed by the multiplication, and no further morphisms other than identities.
The delooping is complete when the unit is the only invertible element of `M`.

Here the `Γ`-object of composite algebras of `M`, for every number `n` of multiplications, is
computed: its levels are the discrete spaces `(⟨k⟩, I, [j]) ↦ M^(k · cells of I)`.  For `n = 1`
and a monoid whose only invertible element is the unit it is a complete 2-fold Segal space at
every `⟨k⟩`, the delooping of `M^k`, hence a Morita `Γ`-object of `M`.

## Main statements

* `HigherCat.MoritaGammaSanity.monoidPowerIso`: the powers of `M`.
* `HigherCat.isAlgGamma_elementsGamma_monoid`: the `Γ`-object of composite algebras of `M`.
* `HigherCat.isMoritaGamma_elementsGamma_monoid_one`: the delooping is a Morita `Γ`-object.
* `HigherCat.nonempty_unique_obj_elementsGamma_monoid`,
  `HigherCat.exists_equiv_slice_elementsGamma_monoid`: its objects, its 1-morphisms and
  their composition.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

/-! ### The powers of a commutative monoid -/

namespace MoritaGammaSanity

open InfinityCat InfinityCat.SymmetricMonoidalSanity

/-- The product of the entries of a family indexed by pairs over the pairs `(x, y)` with
`x = i` and `g y = j'` is the product over the `y` with `g y = j'` of the entries at
`(i, y)`. -/
theorem prod_filter_smash_eq {M : Type u} [CommMonoid M] {a b b' : ℕ}
    (g : Fin b → Option (Fin b')) (x : Fin (a * b) → M) (i : Fin a) (j' : Fin b') :
    ∏ l : Fin (a * b) with ((g (finProdFinEquiv.symm l).2).map fun y =>
        finProdFinEquiv ((finProdFinEquiv.symm l).1, y)) = some (finProdFinEquiv (i, j')), x l =
      ∏ j with g j = some j', x (finProdFinEquiv (i, j)) := by
  rw [Finset.prod_filter, Finset.prod_filter, ← finProdFinEquiv.prod_comp,
    Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  rw [Finset.prod_eq_single i]
  · cases hg : g j with
    | none => simp
    | some y => simp
  · intro i₀ _ hi
    cases hg : g j with
    | none => simp
    | some y => simp [hi]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The functor `{*, 1, …, k} ↦ M^{a k}` of a commutative monoid `M`, restricted along the
smash product with `{*, 1, …, a}`, is the functor `{*, 1, …, k} ↦ (M^a)^k` of the commutative
monoid `M^a`: a family indexed by the pairs `(x, y)` is a family, indexed by `y`, of families
indexed by `x`. -/
def monoidPowerIso (M : Type u) [CommMonoid M] (a : FinPtd.{u}) :
    (Functor.curry.obj FinPtd.smash.{u}).obj a ⋙ monoidFunctor M ≅
      monoidFunctor (Fin a.card → M) :=
  NatIso.ofComponents
    (fun b => Equiv.toIso
      { toFun := fun (x : Fin (a.card * b.card) → M) (j : Fin b.card) (i : Fin a.card) =>
          x (finProdFinEquiv (i, j))
        invFun := fun (y : Fin b.card → Fin a.card → M) (l : Fin (a.card * b.card)) =>
          y (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm l).1
        left_inv := fun x => by
          funext l
          change x (finProdFinEquiv ((finProdFinEquiv.symm l).1, (finProdFinEquiv.symm l).2)) =
            x l
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun y => by
          funext j i
          change y (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
            (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = y j i
          rw [Equiv.symm_apply_apply] })
    (by
      intro b b' g
      ext (x : Fin (a.card * b.card) → M)
      funext (j' : Fin b'.card) (i : Fin a.card)
      exact (prod_filter_smash_eq g x i j').trans
        (Finset.prod_apply i _ fun j (i : Fin a.card) => x (finProdFinEquiv (i, j))).symm)

end MoritaGammaSanity

open InfinityCat InfinityCat.SymmetricMonoidalSanity NUpleSimplicialSpace MoritaGammaSanity

/-! ### The bar construction of a monoid -/

section Bar

open InfinityCat.MonoidBar

variable {N : Type u} [Monoid N]

/-- The degenerate edge of the bar construction of a monoid is the unit. -/
theorem elementsNerve_barFunctor_σ (v : (elementsNerve (barFunctor N)) _⦋0⦌) :
    (elementsNerve (barFunctor N)).σ 0 v = fun _ : Fin 1 => (1 : N) := by
  funext (j : Fin 1)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact segProd_self v 0

/-- The middle face of a pair of elements, in the bar construction of a monoid, is their
product. -/
theorem elementsNerve_barFunctor_δ_one (t : Fin 2 → N) :
    (elementsNerve (barFunctor N)).δ 1 t = fun _ : Fin 1 => t 0 * t 1 := by
  funext (j : Fin 1)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h0 : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.castSucc (0 : Fin 1)) : ℕ) = 0 :=
    rfl
  have h1 : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) = 2 := rfl
  change segProd t ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.castSucc (0 : Fin 1)))
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.succ (0 : Fin 1))) = _
  rw [h0, h1, ← segProd_mul t (Nat.zero_le 1) (Nat.le_succ 1), segProd_succ t 0 (by decide),
    segProd_succ t 1 (by decide)]
  rfl

/-- The last face of a pair of elements, in the bar construction of a monoid, is the first
element. -/
theorem elementsNerve_barFunctor_δ_two (t : Fin 2 → N) :
    (elementsNerve (barFunctor N)).δ 2 t = fun _ : Fin 1 => t 0 := by
  funext (j : Fin 1)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact segProd_succ t 0 (by decide)

/-- The first face of a pair of elements, in the bar construction of a monoid, is the second
element. -/
theorem elementsNerve_barFunctor_δ_zero (t : Fin 2 → N) :
    (elementsNerve (barFunctor N)).δ 0 t = fun _ : Fin 1 => t 1 := by
  funext (j : Fin 1)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact segProd_succ t 1 (by decide)

variable (N) in
/-- The bar construction of a monoid in which a product is the unit only if its first factor
is, with discrete levels, is a complete Segal space: the nerve of the monoid regarded as a
category with one object, in which only the identity is invertible. -/
theorem isCompleteSegalSpace_elementsNerve_barFunctor (hN : ∀ x y : N, x * y = 1 → x = 1) :
    IsCompleteSegalSpace (elementsNerve (barFunctor N) ⋙ discrete) := by
  have := isStrictSegal_elementsNerve (barFunctor N) (barFunctor_segal N)
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ _ fun (t : Fin 2 → N) => ?_
  rintro ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [elementsNerve_barFunctor_σ] at hv ⊢
  have ht : t 0 * t 1 = 1 :=
    (congrFun (hv.trans (elementsNerve_barFunctor_δ_one t)) 0).symm
  exact ((elementsNerve_barFunctor_δ_two t).trans (funext fun _ => hN _ _ ht)).symm

end Bar

/-- Let `X` be a simplicial space equal to a simplicial set `Z` with discrete levels, and let
`Z` be isomorphic to `Z'`.  A description of the edges of `Z'` as the elements of `N` and of
its `2`-simplices as the pairs of elements, in which the last and the first face of a pair are
its two entries and the middle face is their product, gives such a description of the
vertices of the spaces `X_1` and `X_2`. -/
theorem exists_equiv_of_eq_comp_discrete {N : Type u} [Mul N] {X : SimplicialObject SSet.{u}}
    {Z Z' : SSet.{u}} (h : X = Z ⋙ discrete) (ψ : Z ≅ Z') (e₁' : Z' _⦋1⦌ ≃ N)
    (e₂' : Z' _⦋2⦌ ≃ N × N) (h2 : ∀ t, e₁' (Z'.δ 2 t) = (e₂' t).1)
    (h0 : ∀ t, e₁' (Z'.δ 0 t) = (e₂' t).2)
    (h1 : ∀ t, e₁' (Z'.δ 1 t) = (e₂' t).1 * (e₂' t).2) :
    ∃ (e₁ : (X _⦋1⦌) _⦋0⦌ ≃ N) (e₂ : (X _⦋2⦌) _⦋0⦌ ≃ N × N), ∀ t : (X _⦋2⦌) _⦋0⦌,
      e₁ ((X.δ 2).app (op ⦋0⦌) t) = (e₂ t).1 ∧ e₁ ((X.δ 0).app (op ⦋0⦌) t) = (e₂ t).2 ∧
        e₁ ((X.δ 1).app (op ⦋0⦌) t) = (e₂ t).1 * (e₂ t).2 := by
  subst h
  exact ⟨(ψ.app (op ⦋1⦌)).toEquiv.trans e₁', (ψ.app (op ⦋2⦌)).toEquiv.trans e₂', fun t =>
    ⟨(congrArg e₁' (NatTrans.naturality_apply ψ.hom (SimplexCategory.δ 2).op t)).trans (h2 _),
      (congrArg e₁' (NatTrans.naturality_apply ψ.hom (SimplexCategory.δ 0).op t)).trans (h0 _),
      (congrArg e₁' (NatTrans.naturality_apply ψ.hom (SimplexCategory.δ 1).op t)).trans (h1 _)⟩⟩

/-- In the bar construction of a monoid `N` the edges are the elements of `N`, the
`2`-simplices are the pairs of elements, the last and the first face of a pair are its two
entries, and the middle face is their product. -/
theorem exists_equiv_elementsNerve_barFunctor (N : Type u) [Monoid N] :
    ∃ (e₁ : (elementsNerve (MonoidBar.barFunctor N)) _⦋1⦌ ≃ N)
      (e₂ : (elementsNerve (MonoidBar.barFunctor N)) _⦋2⦌ ≃ N × N),
      ∀ t, e₁ ((elementsNerve (MonoidBar.barFunctor N)).δ 2 t) = (e₂ t).1 ∧
        e₁ ((elementsNerve (MonoidBar.barFunctor N)).δ 0 t) = (e₂ t).2 ∧
        e₁ ((elementsNerve (MonoidBar.barFunctor N)).δ 1 t) = (e₂ t).1 * (e₂ t).2 :=
  ⟨Equiv.funUnique (Fin 1) N, finTwoArrowEquiv N, fun t =>
    ⟨congrFun (elementsNerve_barFunctor_δ_two t) (0 : Fin 1),
      congrFun (elementsNerve_barFunctor_δ_zero t) (0 : Fin 1),
      congrFun (elementsNerve_barFunctor_δ_one t) (0 : Fin 1)⟩⟩

variable (M : Type u) [CommMonoid M]

/-- For a commutative monoid `M`, the functor `I ↦ M^(a · cells of I)` on the opposite of `Δⁿ`
is the functor `{*, 1, …, k} ↦ (M^a)^k` of the commutative monoid `M^a`, restricted along the
cut functor. -/
def monoidPowerCutIso (n : ℕ) (a : FinPtd.{u}) :
    powerFunctor (monoidFunctor M) n a ≅ DeltaN.cut.{u} n ⋙ monoidFunctor (Fin a.card → M) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (DeltaN.cut.{u} n) (monoidPowerIso M a)

/-- For a commutative monoid `M`, the functor `[l] ↦ M^(a · l)` on the opposite of `Δ¹` is the
bar construction of the monoid `M^a`. -/
def monoidPowerBarIso (a : FinPtd.{u}) :
    powerFunctor (monoidFunctor M) 1 a ≅ MonoidBar.barFunctor (Fin a.card → M) :=
  monoidPowerCutIso M 1 a ≪≫ (DeltaOfSymmetricSanity.barIsoCut (Fin a.card → M)).symm

/-- For a commutative monoid `M`, the nerve of the category of elements of the functor
`I ↦ M^(a · cells of I)` is an infinity-category with `n` compatible tensor products: it
comes from the symmetric monoidal infinity-category of the commutative monoid `M^a`. -/
theorem isDeltaMonoidal_elementsDeltaProj_monoid (n : ℕ) (a : FinPtd.{u}) :
    IsDeltaMonoidal n (elementsDeltaProj (powerFunctor (monoidFunctor M) n a)) :=
  DeltaOfSymmetricSanity.isDeltaMonoidal (isSymmetricMonoidal_monoid (Fin a.card → M))
    ⟨_, isPullback_nerveMap_elements_of_iso (DeltaN.cut.{u} n) (monoidFunctor (Fin a.card → M))
      (monoidPowerCutIso M n a)⟩

/-- The `Γ`-object of composite algebras of a commutative monoid `M`, for every number `n` of
multiplications: its level at `⟨k⟩` and `(I, [j])` is the discrete space of the families of
elements of `M` indexed by the pairs of a point of `⟨k⟩` other than the base point and a cell
of `I`. -/
theorem isAlgGamma_elementsGamma_monoid (n : ℕ) :
    IsAlgGamma (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) n
      (elementsGamma (monoidFunctor M) n) :=
  isAlgGamma_elementsGamma _ n (fun _ => isDeltaMonoidal_elementsDeltaProj_monoid M n _)
    fun _ k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr

/-- For a commutative monoid `M` whose only invertible element is the unit, the value at
`⟨k⟩` of the `Γ`-object of composite algebras of `M` with one multiplication is a complete
2-fold Segal space: the delooping of `M^k`. -/
theorem isCompleteNFoldSegal_elementsGamma_monoid_one (hM : ∀ x : M, IsUnit x → x = 1)
    (k : SegalGamma) :
    IsCompleteNFoldSegal ((elementsGamma (monoidFunctor M) 1).obj k) :=
  isCompleteNFoldSegal_elementsLevels_comp_discrete
    ((isCompleteSegalSpace_elementsNerve_barFunctor (Fin (FinPtd.ofGamma.{u}.obj k).card → M)
      (fun _ _ h => funext fun i => hM _ (IsUnit.of_mul_eq_one _ (congrFun h i)))).of_iso
        (Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ (monoidPowerBarIso M _).symm)
          discrete))

/-- A real example with one multiplication, in which the relative tensor product is not
trivial.  For a commutative monoid `M` whose only invertible element is the unit, the
`Γ`-object of composite algebras of `M` with one multiplication, whose value at `⟨k⟩` is the
delooping of `M^k`, is a Morita `Γ`-object of `M`: it is complete, so that it is its own
completion. -/
theorem isMoritaGamma_elementsGamma_monoid_one (hM : ∀ x : M, IsUnit x → x = 1) :
    IsMoritaGamma (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) 1
      (elementsGamma (monoidFunctor M) 1) :=
  ⟨isSymmetricMonoidal_monoid M, fun D r hr => by
      obtain ⟨t, sq⟩ := id hr
      exact hasGoodRelativeTensorProducts_of_isPullback_elements (monoidFunctor M) sq
        (DeltaOfSymmetricSanity.isDeltaMonoidal (isSymmetricMonoidal_monoid M) hr),
    elementsGamma (monoidFunctor M) 1,
    Functor.whiskerLeft (elementsGamma (monoidFunctor M) 1) (underlyingSegalCounit 2),
    isAlgGamma_elementsGamma_monoid M 1,
    fun k => isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_elementsGamma_monoid_one M hM k)⟩

/-- The value at `⟨k⟩` of the `Γ`-object of composite algebras of a commutative monoid `M`
with one multiplication has exactly one object: the unit is the only algebra. -/
theorem nonempty_unique_obj_elementsGamma_monoid (k : SegalGamma) :
    Nonempty (Unique ((elementsGamma (monoidFunctor M) 1).obj k).Obj) :=
  ⟨@Equiv.unique _ _ (inferInstance : Unique (Fin 0 → Fin (FinPtd.ofGamma.{u}.obj k).card → M))
    ((monoidPowerBarIso M (FinPtd.ofGamma.{u}.obj k)).app
      (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌))).toEquiv⟩

/-- The 1-morphisms and their composition in the value at `⟨k⟩` of the `Γ`-object of
composite algebras of a commutative monoid `M` with one multiplication.  In its first
direction, at the last index `0`, the edges are the families of `k` elements of `M`, the
`2`-simplices are the pairs of families, the last and the first face of a pair are its two
entries, and the middle face, the composite, is their product: the relative tensor product of
two bimodules over the unit algebra. -/
theorem exists_equiv_slice_elementsGamma_monoid (k : ℕ) :
    ∃ (e₁ : ((((elementsGamma (monoidFunctor M) 1).obj k).slice 0 (zeroIndex 2)) _⦋1⦌) _⦋0⦌ ≃
        (Fin k → M))
      (e₂ : ((((elementsGamma (monoidFunctor M) 1).obj k).slice 0 (zeroIndex 2)) _⦋2⦌) _⦋0⦌ ≃
        (Fin k → M) × (Fin k → M)),
      ∀ t : ((((elementsGamma (monoidFunctor M) 1).obj k).slice 0 (zeroIndex 2)) _⦋2⦌) _⦋0⦌,
        e₁ (((((elementsGamma (monoidFunctor M) 1).obj k).slice 0 (zeroIndex 2)).δ 2).app
          (op ⦋0⦌) t) = (e₂ t).1 ∧
        e₁ (((((elementsGamma (monoidFunctor M) 1).obj k).slice 0 (zeroIndex 2)).δ 0).app
          (op ⦋0⦌) t) = (e₂ t).2 ∧
        e₁ (((((elementsGamma (monoidFunctor M) 1).obj k).slice 0 (zeroIndex 2)).δ 1).app
          (op ⦋0⦌) t) = (e₂ t).1 * (e₂ t).2 := by
  obtain ⟨e₁', e₂', h⟩ := exists_equiv_elementsNerve_barFunctor (Fin k → M)
  exact exists_equiv_of_eq_comp_discrete
    (congrArg (fun X : SSet.{u} => X ⋙ discrete) (slice_zero_elementsLevels
      (powerFunctor (monoidFunctor M) 1 (FinPtd.ofGamma.{u}.obj k)) (zeroIndex 2)))
    (Functor.isoWhiskerLeft _ (monoidPowerBarIso M (FinPtd.ofGamma.{u}.obj k))) e₁' e₂'
    (fun t => (h t).1) (fun t => (h t).2.1) (fun t => (h t).2.2)

end HigherCat
