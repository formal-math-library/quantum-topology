import Canon.HigherCat.GammaComplete
import Canon.HigherCat.Gamma.Sanity
import Canon.HigherCat.Gamma.Witnesses.ValuesComplete
import Canon.HigherCat.Gamma.Witnesses.VectGamma
import Canon.HigherCat.NFold.Sanity
import Canon.Lemmas.HigherCat.GammaStar
import Canon.Lemmas.HigherCat.OrderSpaceAntisymm

/-!
# Tests for symmetric monoidal complete n-fold Segal spaces

* The condition is the one of the source: all values are complete n-fold Segal spaces and the
  Segal maps are weak homotopy equivalences at every multi-index; it is
  `IsSymmetricMonoidal` together with the completeness of the values.
* Examples: a commutative monoid, as discrete spaces constant in all directions; a symmetric
  monoidal category in Segal's form, through classification diagrams, in particular the vector
  spaces over a field under the tensor product, where two objects of the underlying complete
  Segal space are equivalent exactly when the vector spaces are linearly equivalent; a
  partially ordered commutative monoid, such as the natural numbers under addition, whose
  underlying Segal space is not constant.
* Completeness matters: a preordered commutative monoid gives a symmetric monoidal complete
  Segal space exactly when its preorder is antisymmetric; the integers with any two of them
  related give a symmetric monoidal Segal space that is not one.
* In one or more simplicial directions all values are complete as soon as the underlying n-fold
  Segal space is; without directions, where complete means a Kan complex, they need not be.
* The Segal maps matter, also for `m = 0`: the constant functor on a set, as a discrete space,
  has complete values, and it is a symmetric monoidal complete n-fold Segal space only for a
  set with exactly one element; the empty set fails for `m = 0` alone.
* Properties: the value at `⟨0⟩` is weakly contractible at every multi-index, the underlying
  complete n-fold Segal space has an object, and the Segal maps are Dwyer–Kan equivalences.
-/

namespace HigherCat

namespace GammaCompleteSanity

universe v u

open CategoryTheory Simplicial Opposite Limits

/-! ### The condition of the source -/

section Link

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A functor from `Γ` is a symmetric monoidal complete n-fold Segal space exactly when all its
values are complete n-fold Segal spaces and, for every `m`, the map from `A⟨m⟩` to the `m`-fold
product of `A⟨1⟩` given by the Segal morphisms is a weak homotopy equivalence at every
multi-index. -/
theorem isSymmetricMonoidalComplete_iff :
    IsSymmetricMonoidalComplete A ↔
      (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
        ∀ (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ),
          IsWeakEquivalence
            (Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k) :=
  ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨fun m => (h.1 m).1, h.2⟩, h.1⟩⟩

/-- A symmetric monoidal complete n-fold Segal space is a symmetric monoidal n-fold Segal
space. -/
theorem isSymmetricMonoidal_of_isSymmetricMonoidalComplete (h : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidal A :=
  h.1

/-- The n-uple simplicial space underlying a symmetric monoidal complete n-fold Segal space,
its value at `⟨1⟩`, is a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_obj_one (h : IsSymmetricMonoidalComplete A) :
    IsCompleteNFoldSegal (A.obj (SegalGamma.ofNat 1)) :=
  h.2 _

end Link

/-! ### Examples -/

/-- A commutative monoid, as a discrete space constant in all directions, is a symmetric
monoidal complete n-fold Segal space. -/
theorem isSymmetricMonoidalComplete_monoidGamma (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete (monoidGamma n M) :=
  ⟨isSymmetricMonoidal_monoidGamma n M, fun _ => isCompleteNFoldSegal_const_discrete n _⟩

/-- The discrete space of a commutative monoid underlies a symmetric monoidal complete n-fold
Segal space: it is symmetric monoidal in the loose sense of the source. -/
theorem exists_isSymmetricMonoidalComplete_obj_one_iso (n : ℕ) (M : Type u) [AddCommMonoid M] :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n, IsSymmetricMonoidalComplete A ∧
      Nonempty (A.obj (SegalGamma.ofNat 1) ≅
        (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((SimplicialObject.const (Type u)).obj M)) :=
  ⟨monoidGamma n M, isSymmetricMonoidalComplete_monoidGamma n M,
    ⟨(Functor.const _).mapIso ((SimplicialObject.const (Type u)).mapIso
      (Equiv.funUnique (Fin 1) M).toIso)⟩⟩

/-- A symmetric monoidal category in Segal's form, a functor `G` from `Γ` to categories such
that for every `m` the functor from `G⟨m⟩` to the `m`-fold power of `G⟨1⟩` given by the Segal
morphisms is an equivalence, gives a symmetric monoidal complete 1-fold Segal space by taking
classification diagrams. -/
theorem isSymmetricMonoidalComplete_gammaNerve (G : SegalGamma ⥤ Cat.{v, u})
    (h : ∀ m : ℕ, (Functor.pi' fun β : Fin m =>
      (G.map (SegalGamma.segalMorphism m β)).toFunctor).IsEquivalence) :
    IsSymmetricMonoidalComplete (gammaNerve G) :=
  ⟨isSymmetricMonoidal_gammaNerve G h, isCompleteNFoldSegal_gammaNerve_obj G⟩

/-- The vector spaces over a field under the tensor product form a symmetric monoidal complete
1-fold Segal space. -/
theorem isSymmetricMonoidalComplete_vectGamma (K : Type u) [Field K] :
    IsSymmetricMonoidalComplete (vectGamma K) :=
  ⟨isSymmetricMonoidal_vectGamma K, isCompleteNFoldSegal_gammaNerve_obj _⟩

/-- In the complete Segal space underlying the vector spaces under the tensor product, the
objects given by two vector spaces are equivalent exactly when the spaces are linearly
equivalent, and every object is equivalent to the object given by a vector space. -/
theorem isEquivalentObj_vectGamma_object_iff (K : Type u) [Field K] :
    (∀ V W : ModuleCat.{u} K,
      IsEquivalentObj ((vectGamma K).obj (SegalGamma.ofNat 1)) (vectGamma.object K V)
        (vectGamma.object K W) ↔ Nonempty (V ≃ₗ[K] W)) ∧
    ∀ x : ((vectGamma K).obj (SegalGamma.ofNat 1)).Obj, ∃ V : ModuleCat.{u} K,
      IsEquivalentObj ((vectGamma K).obj (SegalGamma.ofNat 1)) (vectGamma.object K V) x :=
  ⟨HigherCat.isEquivalentObj_vectGamma_object_iff K, exists_isEquivalentObj_vectGamma_object K⟩

/-- The finite-dimensional vector spaces over a field under the tensor product form a symmetric
monoidal complete 1-fold Segal space. -/
theorem isSymmetricMonoidalComplete_fdVectGamma (K : Type u) [Field K] :
    IsSymmetricMonoidalComplete (fdVectGamma K) :=
  ⟨isSymmetricMonoidal_fdVectGamma K, isCompleteNFoldSegal_gammaNerve_obj _⟩

/-! ### Completeness of the values -/

/-- A commutative monoid with a preorder for which multiplication is monotone, regarded as a
symmetric monoidal category with a morphism from `x` to `y` exactly when `x ≤ y`, is a
symmetric monoidal complete 1-fold Segal space exactly when its preorder is antisymmetric:
elements related in both directions are isomorphic objects, and completeness asks that they
be equal. -/
theorem isSymmetricMonoidalComplete_orderedGamma_iff (M : Type u) [CommMonoid M] [Preorder M]
    [MulLeftMono M] :
    IsSymmetricMonoidalComplete (orderedGamma M) ↔ ∀ x y : M, x ≤ y → y ≤ x → x = y := by
  refine ⟨fun h x y hxy hyx => ?_, fun h =>
    ⟨isSymmetricMonoidal_orderedGamma M, isCompleteNFoldSegal_orderedGamma_obj M h⟩⟩
  by_contra hne
  exact not_isCompleteNFoldSegal_orderedGamma_obj_one M hxy hyx hne (h.2 _)

/-- The natural numbers under addition with their usual order form a symmetric monoidal
complete 1-fold Segal space whose underlying Segal space is not constant in its simplicial
direction: the inequality `0 ≤ 1` is a morphism that is not an identity. -/
theorem isSymmetricMonoidalComplete_orderedGamma_nat_and_not_isEssentiallyConstant :
    IsSymmetricMonoidalComplete (orderedGamma (Multiplicative ℕ)) ∧
      ¬ IsEssentiallyConstant ((orderedGamma (Multiplicative ℕ)).obj (SegalGamma.ofNat 1)) :=
  ⟨(isSymmetricMonoidalComplete_orderedGamma_iff _).2 fun _ _ hxy hyx => le_antisymm hxy hyx,
    isSymmetricMonoidal_orderedGamma_nat_and_not_isEssentiallyConstant.2⟩

/-- Completeness is not automatic: the integers under addition with any two of them related
form a symmetric monoidal 1-fold Segal space that is not a symmetric monoidal complete 1-fold
Segal space. -/
theorem isSymmetricMonoidal_orderedGamma_chaoticInt_and_not_isSymmetricMonoidalComplete :
    IsSymmetricMonoidal (orderedGamma ChaoticInt) ∧
      ¬ IsSymmetricMonoidalComplete (orderedGamma ChaoticInt) :=
  ⟨isSymmetricMonoidal_orderedGamma _, fun h =>
    isSymmetricMonoidal_orderedGamma_chaoticInt_and_not_isCompleteNFoldSegal.2 (h.2 _)⟩

/-- In one or more simplicial directions a symmetric monoidal n-fold Segal space is a symmetric
monoidal complete one exactly when the n-fold Segal space underlying it is complete: the other
values are equivalent to powers of that one. -/
theorem isSymmetricMonoidalComplete_succ_iff {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} :
    IsSymmetricMonoidalComplete A ↔
      IsSymmetricMonoidal A ∧ IsCompleteNFoldSegal (A.obj (SegalGamma.ofNat 1)) :=
  ⟨fun h => ⟨h.1, h.2 _⟩, fun h => ⟨h.1, fun m => h.1.isCompleteNFoldSegal_obj h.2 m⟩⟩

/-- Without simplicial directions it is not enough that the underlying space is complete: some
functor from `Γ` has contractible values, of which `A⟨1⟩` is a Kan complex and `A⟨2⟩` is not. -/
theorem exists_isSymmetricMonoidal_not_isSymmetricMonoidalComplete :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0, IsSymmetricMonoidal A ∧
      IsCompleteNFoldSegal (A.obj (1 : ℕ)) ∧ ¬ IsSymmetricMonoidalComplete A := by
  obtain ⟨A, h, h₁, h₂⟩ := exists_isSymmetricMonoidal_not_isCompleteNFoldSegal_obj_two
  exact ⟨A, h, h₁, fun h' => h₂ (h'.2 _)⟩

/-! ### The Segal maps -/

/-- The constant functor from `Γ` on a set `S`, as a discrete space constant in all directions,
has complete n-fold Segal spaces as values, and it is a symmetric monoidal complete n-fold
Segal space only when `S` has exactly one element: its Segal maps are the diagonal maps
`S → S^m`, and for `m = 0` the target is a point. -/
theorem isSymmetricMonoidalComplete_const_discrete_iff (n : ℕ) (S : Type u) :
    IsSymmetricMonoidalComplete ((Functor.const SegalGamma).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const (Type u)).obj S))) ↔ Nonempty (Unique S) :=
  ⟨fun h => (isSymmetricMonoidal_const_discrete_iff n S).1 h.1, fun h =>
    ⟨(isSymmetricMonoidal_const_discrete_iff n S).2 h,
      fun _ => isCompleteNFoldSegal_const_discrete n S⟩⟩

/-- The functor `⟨m⟩ ↦ Hom(⟨1⟩, ⟨m⟩)`, whose value at `⟨m⟩` is the set `⟨m⟩` itself, taken as
discrete spaces, is not a symmetric monoidal complete n-fold Segal space, although its values
are complete and its Segal maps for `m = 0` and `m = 1` are bijective: `⟨2⟩` has three elements
and `⟨1⟩ × ⟨1⟩` has four. -/
theorem not_isSymmetricMonoidalComplete_coyoneda_comp_const (n : ℕ) :
    ¬ IsSymmetricMonoidalComplete (coyoneda.obj (op (SegalGamma.ofNat 1)) ⋙
      SimplicialObject.const Type ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ) :=
  fun h => not_isSymmetricMonoidal_coyoneda_comp_const n h.1

/-! ### Properties -/

section Properties

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The value at `⟨0⟩` of a symmetric monoidal complete n-fold Segal space is weakly
contractible at every multi-index: the unit is unique up to a contractible choice. -/
theorem isWeakEquivalence_obj_zero_to_stdSimplex_zero (h : IsSymmetricMonoidalComplete A)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (f : (A.obj (SegalGamma.ofNat 0)).obj k ⟶ Δ[0]) :
    IsWeakEquivalence f :=
  HigherCat.isWeakEquivalence_obj_zero_to_stdSimplex_zero h.1 k f

/-- The complete n-fold Segal space underlying a symmetric monoidal complete n-fold Segal space
has an object, a unit: the image of an object of the weakly contractible value at `⟨0⟩` under
the map induced by the pointed map from `⟨0⟩` to `⟨1⟩`.  In particular the empty n-uple
simplicial space underlies no symmetric monoidal complete n-fold Segal space. -/
theorem nonempty_obj_obj_one (h : IsSymmetricMonoidalComplete A) :
    Nonempty (A.obj (SegalGamma.ofNat 1)).Obj := by
  have hw := isWeakEquivalence_obj_zero_to_stdSimplex_zero h (op (zeroIndex n))
    (SSet.stdSimplex.isTerminalObj₀.from _)
  obtain ⟨c, -⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨((A.map (isZero_segalGamma_zero.to_ (SegalGamma.ofNat 1))).app _).app _ x⟩

/-- The Segal maps of a symmetric monoidal complete n-fold Segal space are Dwyer–Kan
equivalences of n-uple simplicial spaces. -/
theorem isDwyerKanEquivalence_pi_lift (h : IsSymmetricMonoidalComplete A) (m : ℕ) :
    IsDwyerKanEquivalence
      (Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β) :
        A.obj (SegalGamma.ofNat m) ⟶ ∏ᶜ fun _ : Fin m => A.obj (SegalGamma.ofNat 1)) :=
  isDwyerKanEquivalence_pi_lift_of_isSymmetricMonoidal h.1 m

end Properties

end GammaCompleteSanity

end HigherCat
