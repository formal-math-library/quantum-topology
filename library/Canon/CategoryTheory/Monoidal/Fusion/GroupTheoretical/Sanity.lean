/-
Tests for group-theoretical, weakly group-theoretical and solvable fusion categories and for
quotients of fusion categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.GroupTheoretical
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.GroupTheoretical.Sanity
import Canon.TensorCat.Quotient.Sanity
import Canon.TensorCat.Solvable.Sanity
import Canon.TensorCat.IsingBraided.Sanity
import Canon.Lemmas.Bimod.SolvableAlgebra
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.Lemmas.TensorCat.MoritaEquivalence

/-!
# Tests for group-theoretical, weakly group-theoretical and solvable fusion categories

Each definition is unfolded into the terms of its source, a fusion category that is
categorically Morita equivalent to a fusion category of a given kind, and then tried on the
same categories.

* Graded vector spaces. The category `Vec_G^ω` of a finite group `G` is pointed, so it is
  group-theoretical and weakly group-theoretical; it is solvable when `G` is a solvable
  group, and for the alternating group on five letters it is not solvable.
* Representations. The representations of a finite group `G` whose order is not zero in the
  field are Morita equivalent to `Vec_G`, so they are group-theoretical and weakly
  group-theoretical, and solvable when `G` is. For the symmetric group on three letters they
  are solvable, yet neither pointed nor nilpotent.
* The three classes are nested, over an algebraically closed field: group-theoretical and
  solvable categories are weakly group-theoretical.
* Ising. The complex Ising category, constructed from its F-symbols and R-symbols, is
  solvable, so weakly group-theoretical, and is not group-theoretical: the three classes
  differ.
* Failures. The Fibonacci category is a fusion category in none of the three classes, and a
  braided fusion category with the Ising fusion rules is not group-theoretical. A category
  whose objects are all zero is in none of them, and neither are, in characteristic two, the
  representations of the group with two elements, which do not form a fusion category.
* Each class is closed under tensor equivalence, and the fusion category of the definition
  may be taken in any universes.
* Over an algebraically closed field each class is closed under categorical Morita
  equivalence, in both directions.

# Tests for quotients of fusion categories

* In the definition, every object of the quotient is a subquotient of a value of the
  functor, not only every simple one.
* Vector spaces are a quotient of the representations of a finite group, through the
  forgetful functor, and the representations of a subgroup are a quotient of those of the
  group, through restriction; a fusion category is a quotient of itself.
* The representations of the group with two elements are not a quotient of the vector
  spaces, so the relation is not symmetric, and they are not a quotient of the
  representations of the trivial group.
* Being a quotient depends on the two categories only up to tensor equivalence. The
  first category is a fusion category and the second a multifusion category; all vector
  spaces, which receive a surjective tensor functor from the finite-dimensional ones, are
  not a quotient of them.
-/

namespace CategoryTheory

namespace GroupTheoreticalSanity

open MonoidalCategory hiding IsPointed IsGroupTheoretical
open TensorCat FSymbol FSymbol.Fibonacci

universe w v u v₂ u₂

attribute [local instance] fgModuleCat_isFusion fdRep_isFusion

/-! ### Group-theoretical fusion categories -/

section GroupTheoretical

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Link. A group-theoretical fusion category is a category with the property
`TensorCat.IsGroupTheoretical`. -/
theorem isGroupTheoreticalFusionCategory_iff_isGroupTheoretical :
    IsGroupTheoreticalFusionCategory k C ↔ IsGroupTheoretical k C :=
  Iff.rfl

/-- The definition in the terms of its source: a fusion category `C` for which some pointed
fusion category `D` is categorically Morita equivalent to `C`. -/
theorem isGroupTheoreticalFusionCategory_iff_exists_isPointed :
    IsGroupTheoreticalFusionCategory k C ↔ IsFusion k C ∧
      ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D),
        IsFusion k D ∧ IsPointed D ∧ IsMoritaEquivalent k C D :=
  Iff.rfl

/-- Example. A pointed fusion category is group-theoretical: it is Morita equivalent to
itself. -/
theorem isGroupTheoreticalFusionCategory_of_isPointed [IsFusion k C] (h : IsPointed C) :
    IsGroupTheoreticalFusionCategory k C :=
  isGroupTheoretical_of_isPointed k C h

variable {k C} in
/-- Property. A category tensor equivalent to a group-theoretical fusion category is one. -/
theorem IsGroupTheoreticalFusionCategory.of_isTensorEquivalent {C' : Type u}
    [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    (h : IsGroupTheoreticalFusionCategory k C) (h' : IsTensorEquivalent k C' C) :
    IsGroupTheoreticalFusionCategory k C' :=
  IsGroupTheoretical.of_isTensorEquivalent h h'

variable {k C} in
/-- Property. Over an algebraically closed field a group-theoretical fusion category is
categorically Morita equivalent to a category `Vec_G^ω` of vector spaces graded by a finite
group `G`, with associator twisted by a 3-cocycle `ω`. -/
theorem IsGroupTheoreticalFusionCategory.exists_isMoritaEquivalent_vecG [IsAlgClosed k]
    (h : IsGroupTheoreticalFusionCategory k C) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : groupCohomology.mulCocycles₃ G kˣ),
      IsMoritaEquivalent k C (VecG k ω) :=
  IsGroupTheoretical.exists_isMoritaEquivalent_vecG h

variable {k C} in
/-- Property. Over an algebraically closed field a group-theoretical fusion category is
weakly group-theoretical: pointed fusion categories are nilpotent. -/
theorem IsGroupTheoreticalFusionCategory.isWeaklyGroupTheoreticalFusionCategory
    [IsAlgClosed k] (h : IsGroupTheoreticalFusionCategory k C) :
    IsWeaklyGroupTheoreticalFusionCategory k C :=
  isWeaklyGroupTheoretical_of_isGroupTheoretical h

end GroupTheoretical

section GroupTheoreticalBraided

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- Property. A braided group-theoretical fusion category over an algebraically closed field
is integral: the Frobenius–Perron dimension of each of its objects is an integer. -/
theorem IsGroupTheoreticalFusionCategory.isIntegral
    (h : IsGroupTheoreticalFusionCategory k C) : IsIntegral k C :=
  IsGroupTheoretical.isIntegral h

/-- Non-example. A braided fusion category over an algebraically closed field with the
Ising fusion rules is not group-theoretical: it has an object of dimension `√2`. -/
theorem not_isGroupTheoreticalFusionCategory_of_isIsing (hI : IsIsing C) :
    ¬ IsGroupTheoreticalFusionCategory k C :=
  not_isGroupTheoretical_of_isIsing hI

end GroupTheoreticalBraided

section GroupTheoreticalExamples

/-- Example. For a finite group `G`, a field `k` and a 3-cocycle `ω`, the category `Vec_G^ω`
of `G`-graded vector spaces with associator twisted by `ω` is group-theoretical. -/
theorem isGroupTheoreticalFusionCategory_vecG {G : Type v} [Group G] [Finite G] (k : Type u)
    [Field k] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    IsGroupTheoreticalFusionCategory k (VecG k ω) :=
  isGroupTheoretical_vecG k ω

/-- Example. The finite-dimensional representations of a finite group `G` over a field in
which the order of `G` is not zero form a group-theoretical fusion category. -/
theorem isGroupTheoreticalFusionCategory_fdRep (k : Type) [Field k] (G : Type) [Group G]
    [Finite G] [NeZero (Nat.card G : k)] : IsGroupTheoreticalFusionCategory k (FDRep k G) :=
  isGroupTheoretical_fdRep k G

/-- Example. The complex representations of the symmetric group on three letters form a
group-theoretical fusion category that is not pointed. -/
theorem isGroupTheoreticalFusionCategory_fdRep_dihedralThree :
    IsGroupTheoreticalFusionCategory ℂ (FDRep ℂ (DihedralGroup 3)) ∧
      ¬ IsPointed (FDRep ℂ (DihedralGroup 3)) :=
  isGroupTheoretical_fdRep_dihedralThree

/-- Non-example. Over a field of characteristic two the representations of the group with
two elements are not group-theoretical: they do not form a fusion category, although they
are categorically Morita equivalent to a pointed fusion category. -/
theorem not_isGroupTheoreticalFusionCategory_fdRep_cyclicTwo (k : Type) [Field k]
    [CharP k 2] :
    ¬ IsGroupTheoreticalFusionCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ∃ ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ,
        IsFusion k (VecG k ω) ∧ IsPointed (VecG k ω) ∧
          IsMoritaEquivalent k (FDRep k (Multiplicative (ZMod 2))) (VecG k ω) :=
  ⟨not_isGroupTheoretical_fdRep_cyclicTwo k, 1, isMoritaEquivalent_fdRep_cyclicTwo k⟩

/-- Non-example. The modules over the zero ring, a linear monoidal category in which every
object is zero, do not form a group-theoretical fusion category. -/
theorem not_isGroupTheoreticalFusionCategory_moduleCat_punit (k : Type u) [Field k] :
    ¬ IsGroupTheoreticalFusionCategory k (ModuleCat.{u} PUnit.{u + 1}) :=
  not_isGroupTheoretical_moduleCat_punit k

/-- Non-example. The complex Fibonacci category, the fusion category with simple objects `𝟙`
and `τ` and `τ ⊗ τ ≅ 𝟙 ⊕ τ`, is not group-theoretical. -/
theorem not_isGroupTheoreticalFusionCategory_fib :
    IsFusion ℂ (Fib complexDatum) ∧
      ¬ IsGroupTheoreticalFusionCategory ℂ (Fib complexDatum) :=
  ⟨isFusion_and_not_isWeaklyGroupTheoretical_fib.1, not_isGroupTheoretical_fib_complex⟩

end GroupTheoreticalExamples

/-! ### Weakly group-theoretical fusion categories -/

section WeaklyGroupTheoretical

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable (k C) in
/-- Link. A weakly group-theoretical fusion category is a category with the property
`TensorCat.IsWeaklyGroupTheoretical`. -/
theorem isWeaklyGroupTheoreticalFusionCategory_iff_isWeaklyGroupTheoretical :
    IsWeaklyGroupTheoreticalFusionCategory k C ↔ IsWeaklyGroupTheoretical k C :=
  Iff.rfl

variable (k C) in
/-- The definition in the terms of its source: a fusion category `C` for which some
nilpotent fusion category `D` is categorically Morita equivalent to `C`. -/
theorem isWeaklyGroupTheoreticalFusionCategory_iff_exists_isNilpotent :
    IsWeaklyGroupTheoreticalFusionCategory k C ↔ IsFusion k C ∧
      ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D),
        IsFusion k D ∧ IsNilpotent k D ∧ IsMoritaEquivalent k C D :=
  Iff.rfl

/-- Example. A nilpotent fusion category is weakly group-theoretical: it is Morita
equivalent to itself. -/
theorem isWeaklyGroupTheoreticalFusionCategory_of_isNilpotent [IsFusion k C]
    (h : IsNilpotent k C) : IsWeaklyGroupTheoreticalFusionCategory k C :=
  isWeaklyGroupTheoretical_of_isNilpotent h

/-- Property. The nilpotent fusion category of the definition may lie in any universes,
provided that it is tensor equivalent to a category in the universes of `C`. -/
theorem isWeaklyGroupTheoreticalFusionCategory_of_isMoritaEquivalent [IsFusion k C]
    {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
    [IsFusion k D'] (hN : IsNilpotent k D') (hM : IsMoritaEquivalent k C D') {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (e : IsTensorEquivalent k D D') : IsWeaklyGroupTheoreticalFusionCategory k C :=
  isWeaklyGroupTheoretical_of_isMoritaEquivalent hN hM e

/-- Property. A category tensor equivalent to a weakly group-theoretical fusion category is
one. -/
theorem IsWeaklyGroupTheoreticalFusionCategory.of_isTensorEquivalent {C' : Type u}
    [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    (h : IsWeaklyGroupTheoreticalFusionCategory k C) (e : IsTensorEquivalent k C' C) :
    IsWeaklyGroupTheoreticalFusionCategory k C' :=
  IsWeaklyGroupTheoretical.of_isTensorEquivalent h e

end WeaklyGroupTheoretical

section WeaklyGroupTheoreticalBraided

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- Property. A braided weakly group-theoretical fusion category over an algebraically
closed field has no object `X` whose tensor square is the direct sum of the unit object and
`X`: such an object would have the golden ratio for dimension. -/
theorem IsWeaklyGroupTheoreticalFusionCategory.isEmpty_tensor_self_iso
    (h : IsWeaklyGroupTheoreticalFusionCategory k C) (X : C)
    (b : Limits.BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit) : IsEmpty (X ⊗ X ≅ b.pt) :=
  IsWeaklyGroupTheoretical.isEmpty_tensor_self_iso h X b hb

end WeaklyGroupTheoreticalBraided

section WeaklyGroupTheoreticalExamples

open groupCohomology

/-- Example. For a finite group `G`, the fusion category `Vec_G^ω` is weakly
group-theoretical. -/
theorem isWeaklyGroupTheoreticalFusionCategory_vecG {k : Type u} [Field k] {G : Type v}
    [Group G] [Finite G] (ω : mulCocycles₃ G kˣ) :
    IsWeaklyGroupTheoreticalFusionCategory k (VecG k ω) :=
  isWeaklyGroupTheoretical_vecG ω

/-- Example. The representations of a finite group `G`, over a field in which the order of
`G` is not zero, are weakly group-theoretical. -/
theorem isWeaklyGroupTheoreticalFusionCategory_fdRep (k : Type) [Field k] (G : Type)
    [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    IsWeaklyGroupTheoreticalFusionCategory k (FDRep k G) :=
  isWeaklyGroupTheoretical_fdRep k G

/-- Example. The rational representations of the symmetric group on three letters are
weakly group-theoretical and not nilpotent: the Morita equivalence of the definition cannot
be replaced by a tensor equivalence. -/
theorem isWeaklyGroupTheoreticalFusionCategory_and_not_isNilpotent_fdRep_perm_three :
    IsWeaklyGroupTheoreticalFusionCategory ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) ∧
      ¬ IsNilpotent ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) :=
  ⟨isWeaklyGroupTheoretical_fdRep_perm_three,
    isSolvable_and_not_isNilpotent_fdRep_perm_three.2⟩

/-- Non-example. The complex Fibonacci category is a fusion category that is not weakly
group-theoretical. -/
theorem isFusion_and_not_isWeaklyGroupTheoreticalFusionCategory_fib :
    IsFusion ℂ (Fib complexDatum) ∧
      ¬ IsWeaklyGroupTheoreticalFusionCategory ℂ (Fib complexDatum) :=
  isFusion_and_not_isWeaklyGroupTheoretical_fib

/-- Non-example. Over a field of characteristic two the representations of the group with
two elements are not weakly group-theoretical: they do not form a fusion category, although
they are categorically Morita equivalent to a nilpotent fusion category. -/
theorem not_isWeaklyGroupTheoreticalFusionCategory_fdRep_cyclicTwo (k : Type) [Field k]
    [CharP k 2] :
    ¬ IsWeaklyGroupTheoreticalFusionCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ∃ ω : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ,
        IsFusion k (VecG k ω) ∧ IsNilpotent k (VecG k ω) ∧
          IsMoritaEquivalent k (FDRep k (Multiplicative (ZMod 2))) (VecG k ω) :=
  ⟨fun h => BasicSanity.not_isFusion_fdRep_cyclicTwo k h.1, 1, VecG.isFusion,
    VecG.isNilpotent 1, (isMoritaEquivalent_fdRep_cyclicTwo k).2.2⟩

/-- Non-example. The modules over the zero ring do not form a weakly group-theoretical
fusion category. -/
theorem not_isWeaklyGroupTheoreticalFusionCategory_moduleCat_punit (k : Type u) [Field k] :
    ¬ IsWeaklyGroupTheoreticalFusionCategory k (ModuleCat.{u} PUnit.{u + 1}) :=
  not_isWeaklyGroupTheoretical_moduleCat_punit k

end WeaklyGroupTheoreticalExamples

/-! ### Solvable fusion categories -/

section Solvable

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable (k C) in
/-- Link. A solvable fusion category is a category with the property
`TensorCat.IsSolvable`. -/
theorem isSolvableFusionCategory_iff_isSolvable :
    IsSolvableFusionCategory k C ↔ IsSolvable k C :=
  Iff.rfl

variable (k C) in
/-- The definition in the terms of its source: a fusion category `C` for which some
cyclically nilpotent fusion category `D` is categorically Morita equivalent to `C`. -/
theorem isSolvableFusionCategory_iff_exists_isCyclicallyNilpotent :
    IsSolvableFusionCategory k C ↔ IsFusion k C ∧
      ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D),
        IsFusion k D ∧ IsCyclicallyNilpotent k D ∧ IsMoritaEquivalent k C D :=
  Iff.rfl

/-- Example. A cyclically nilpotent fusion category is solvable: it is Morita equivalent to
itself. -/
theorem isSolvableFusionCategory_of_isCyclicallyNilpotent [IsFusion k C]
    (h : IsCyclicallyNilpotent k C) : IsSolvableFusionCategory k C :=
  isSolvable_of_isCyclicallyNilpotent h

/-- Property. A solvable fusion category is weakly group-theoretical: cyclically nilpotent
categories are nilpotent. -/
theorem IsSolvableFusionCategory.isWeaklyGroupTheoreticalFusionCategory
    (h : IsSolvableFusionCategory k C) : IsWeaklyGroupTheoreticalFusionCategory k C :=
  IsSolvable.isWeaklyGroupTheoretical h

/-- Property. The cyclic groups of the definition may be taken of prime order: a category is
a solvable fusion category exactly when it is a fusion category that is Morita equivalent to
a fusion category `D` lying in every class `P` of categories that contains the categories
tensor equivalent to the vector spaces and, with a category `E'`, every category with a
faithful grading by a finite group with a prime number of elements whose component of
degree `1` is tensor equivalent to `E'`. -/
theorem isSolvableFusionCategory_iff_prime_order :
    IsSolvableFusionCategory k C ↔ IsFusion k C ∧
      ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D),
        IsFusion k D ∧ IsMoritaEquivalent k C D ∧
          ∀ P : ∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E]
              [MonoidalCategory E], Prop,
            (∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E],
              IsTensorEquivalent k E (FGModuleCat.{w} k) → P E) →
            (∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
              (E' : Type u) [Category.{v} E'] [Preadditive E'] [Linear k E']
              [MonoidalCategory E'] (G : Type) [Group G] [Finite G] (γ : Grading G E),
              (Nat.card G).Prime → γ.IsFaithful →
              IsTensorEquivalent k E' (γ.component 1).FullSubcategory → P E' → P E) →
            P D :=
  isSolvable_iff_prime_order

/-- Property. The cyclically nilpotent fusion category of the definition may lie in any
universes, provided that it is tensor equivalent to a category in the universes of `C`. -/
theorem isSolvableFusionCategory_of_isMoritaEquivalent [IsFusion k C] {D' : Type u₂}
    [Category.{v₂} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D'] [IsFusion k D']
    (hN : IsCyclicallyNilpotent k D') (hM : IsMoritaEquivalent k C D') {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (e : IsTensorEquivalent k D D') : IsSolvableFusionCategory k C :=
  isSolvable_of_isMoritaEquivalent hN hM e

/-- Property. A category tensor equivalent to a solvable fusion category is one. -/
theorem IsSolvableFusionCategory.of_isTensorEquivalent {C' : Type u} [Category.{v} C']
    [Preadditive C'] [Linear k C'] [MonoidalCategory C'] (h : IsSolvableFusionCategory k C)
    (e : IsTensorEquivalent k C' C) : IsSolvableFusionCategory k C' :=
  IsSolvable.of_isTensorEquivalent h e

end Solvable

section SolvableExamples

open groupCohomology

/-- Example. For a finite solvable group `G`, the fusion category `Vec_G^ω` is solvable. -/
theorem isSolvableFusionCategory_vecG_of_isSolvable {k : Type u} [Field k] {G : Type v}
    [Group G] [Finite G] (ω : mulCocycles₃ G kˣ) (hG : Group.IsSolvable G) :
    IsSolvableFusionCategory k (VecG k ω) :=
  isSolvable_vecG_of_isSolvable ω hG

/-- Example. The representations of a finite solvable group `G`, over a field in which the
order of `G` is not zero, are solvable. -/
theorem isSolvableFusionCategory_fdRep_of_isSolvable (k : Type) [Field k] (G : Type)
    [Group G] [Finite G] [NeZero (Nat.card G : k)] (hG : Group.IsSolvable G) :
    IsSolvableFusionCategory k (FDRep k G) :=
  isSolvable_fdRep_of_isSolvable k G hG

/-- Example. The rational representations of the symmetric group on three letters are
solvable and not nilpotent, so not cyclically nilpotent: the Morita equivalence of the
definition cannot be replaced by a tensor equivalence. -/
theorem isSolvableFusionCategory_and_not_isNilpotent_fdRep_perm_three :
    IsSolvableFusionCategory ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) ∧
      ¬ IsNilpotent ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) :=
  isSolvable_and_not_isNilpotent_fdRep_perm_three

/-- Example. The rational representations of the symmetric group on three letters form a
solvable fusion category. -/
theorem isSolvableFusionCategory_fdRep_perm_three :
    IsSolvableFusionCategory ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) :=
  isSolvable_fdRep_perm_three

/-- Non-example. The graded complex vector spaces of the alternating group on five letters,
with the trivial associator, are not solvable. The cocycle is a variable, so that the group
is read off the statement. -/
theorem not_isSolvableFusionCategory_vecG_alternatingGroup_five
    (ω : mulCocycles₃ (alternatingGroup (Fin 5)) ℂˣ) (hω : ω = 1) :
    ¬ IsSolvableFusionCategory ℂ (VecG ℂ ω) :=
  not_isSolvable_vecG_alternatingGroup_five ω hω

/-- Non-example. Over a field of characteristic two the representations of the group with
two elements are not solvable: they do not form a fusion category, although they are
categorically Morita equivalent to a cyclically nilpotent fusion category. -/
theorem not_isSolvableFusionCategory_fdRep_cyclicTwo (k : Type) [Field k] [CharP k 2] :
    ¬ IsSolvableFusionCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ∃ ω : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ,
        IsFusion k (VecG k ω) ∧ IsCyclicallyNilpotent k (VecG k ω) ∧
          IsMoritaEquivalent k (FDRep k (Multiplicative (ZMod 2))) (VecG k ω) :=
  ⟨fun h => BasicSanity.not_isFusion_fdRep_cyclicTwo k h.1, 1, VecG.isFusion,
    VecG.isCyclicallyNilpotent_of_isSolvable 1 inferInstance,
    (isMoritaEquivalent_fdRep_cyclicTwo k).2.2⟩

/-- Non-example. The graded complex vector spaces of the alternating group on five letters,
with the trivial associator, are weakly group-theoretical and not solvable. The cocycle is a
variable, so that the group is read off the statement. -/
theorem isWeaklyGroupTheoreticalFusionCategory_and_not_isSolvableFusionCategory_vecG_alternatingGroup_five
    (ω : mulCocycles₃ (alternatingGroup (Fin 5)) ℂˣ) (hω : ω = 1) :
    IsWeaklyGroupTheoreticalFusionCategory ℂ (VecG ℂ ω) ∧
      ¬ IsSolvableFusionCategory ℂ (VecG ℂ ω) :=
  isWeaklyGroupTheoretical_and_not_isSolvable_vecG_alternatingGroup_five ω hω

/-- Non-example. The complex Fibonacci category is a fusion category that is not
solvable. -/
theorem isFusion_and_not_isSolvableFusionCategory_fib :
    IsFusion ℂ (Fib complexDatum) ∧
      ¬ IsSolvableFusionCategory ℂ (Fib complexDatum) :=
  isFusion_and_not_isSolvable_fib

/-- Non-example. The modules over the zero ring do not form a solvable fusion category. -/
theorem not_isSolvableFusionCategory_moduleCat_punit (k : Type u) [Field k] :
    ¬ IsSolvableFusionCategory k (ModuleCat.{u} PUnit.{u + 1}) :=
  not_isSolvable_moduleCat_punit k

end SolvableExamples

/-! ### Invariance under categorical Morita equivalence -/

section MoritaInvariance

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {C' : Type u} [Category.{v} C'] [Preadditive C']
  [Linear k C'] [MonoidalCategory C'] [IsFusion k C']

/-- Property. Over an algebraically closed field a fusion category that is categorically
Morita equivalent to a group-theoretical one is group-theoretical. -/
theorem IsGroupTheoreticalFusionCategory.of_isMoritaEquivalent
    (h : IsGroupTheoreticalFusionCategory k C) (h' : IsMoritaEquivalent k C' C) :
    IsGroupTheoreticalFusionCategory k C' := by
  obtain ⟨hC, D, _, _, _, _, hD, hP, hM⟩ := h
  exact ⟨inferInstance, D, _, _, _, _, hD, hP, h'.trans hM⟩

/-- Property. Over an algebraically closed field a fusion category that is categorically
Morita equivalent to a weakly group-theoretical one is weakly group-theoretical. -/
theorem IsWeaklyGroupTheoreticalFusionCategory.of_isMoritaEquivalent
    (h : IsWeaklyGroupTheoreticalFusionCategory k C) (h' : IsMoritaEquivalent k C' C) :
    IsWeaklyGroupTheoreticalFusionCategory k C' := by
  obtain ⟨hC, D, _, _, _, _, hD, hP, hM⟩ := h
  exact ⟨inferInstance, D, _, _, _, _, hD, hP, h'.trans hM⟩

/-- Property. Over an algebraically closed field a fusion category that is categorically
Morita equivalent to a solvable one is solvable. -/
theorem IsSolvableFusionCategory.of_isMoritaEquivalent
    (h : IsSolvableFusionCategory k C) (h' : IsMoritaEquivalent k C' C) :
    IsSolvableFusionCategory k C' := by
  obtain ⟨hC, D, _, _, _, _, hD, hP, hM⟩ := h
  exact ⟨inferInstance, D, _, _, _, _, hD, hP, h'.trans hM⟩

variable [IsFusion k C]

/-- Property. Each of the three classes is a union of classes of categorical Morita
equivalence: Morita equivalent fusion categories belong to the same ones. -/
theorem iff_of_isMoritaEquivalent (h : IsMoritaEquivalent k C' C) :
    (IsGroupTheoreticalFusionCategory k C' ↔ IsGroupTheoreticalFusionCategory k C) ∧
      (IsWeaklyGroupTheoreticalFusionCategory k C' ↔
        IsWeaklyGroupTheoreticalFusionCategory k C) ∧
      (IsSolvableFusionCategory k C' ↔ IsSolvableFusionCategory k C) :=
  ⟨⟨fun h' => IsGroupTheoreticalFusionCategory.of_isMoritaEquivalent h' h.symm,
      fun h' => IsGroupTheoreticalFusionCategory.of_isMoritaEquivalent h' h⟩,
    ⟨fun h' => IsWeaklyGroupTheoreticalFusionCategory.of_isMoritaEquivalent h' h.symm,
      fun h' => IsWeaklyGroupTheoreticalFusionCategory.of_isMoritaEquivalent h' h⟩,
    ⟨fun h' => IsSolvableFusionCategory.of_isMoritaEquivalent h' h.symm,
      fun h' => IsSolvableFusionCategory.of_isMoritaEquivalent h' h⟩⟩

end MoritaInvariance

/-! ### The Ising category -/

section IsingModel

open Sixteen

/-- Example and non-example. The complex Ising category of parameter `ξ`, `ξ ^ 8 = -1`, a
fusion category of dimension `4` with a simple object of dimension `√2`, is solvable and
weakly group-theoretical and is not group-theoretical. -/
theorem ising_model_solvable_weaklyGroupTheoretical_not_groupTheoretical {ξ : ℂ}
    (hξ : ξ ^ 8 = -1) :
    IsSolvableFusionCategory ℂ (Model (isingExtensionData hξ)) ∧
      IsWeaklyGroupTheoreticalFusionCategory ℂ (Model (isingExtensionData hξ)) ∧
      ¬ IsGroupTheoreticalFusionCategory ℂ (Model (isingExtensionData hξ)) := by
  have hI := IsingBraidedSanity.isIsing_model hξ
  obtain ⟨C', _, _, _, _, hC', e⟩ :=
    exists_small_isFusion_isTensorEquivalent.{0, 0, 1} ℂ (Model (isingExtensionData hξ))
  have h4 : FPdimCat ℂ C' = ((2 : ℕ) : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ 0 := by
    rw [FPdimCat_eq_of_isTensorEquivalent ℂ e, hI.FPdimCat_eq_four ℂ]
    norm_num
  have hS : IsSolvableFusionCategory ℂ (Model (isingExtensionData hξ)) :=
    isSolvable_of_hasSolvableAlgebra ℂ _ C' e.symm
      (hasSolvableAlgebra_of_FPdimCat_eq.{0, 0, 1} ℂ (2 + 0) C' 2 2 2 0 Nat.prime_two Nat.prime_two rfl h4)
  exact ⟨hS, IsSolvableFusionCategory.isWeaklyGroupTheoreticalFusionCategory hS,
    not_isGroupTheoreticalFusionCategory_of_isIsing hI⟩

/-- Such a parameter exists, so a weakly group-theoretical fusion category that is not
group-theoretical exists, and it can be taken solvable. -/
theorem exists_solvable_not_groupTheoretical :
    ∃ (ξ : ℂ) (hξ : ξ ^ 8 = -1),
      IsSolvableFusionCategory ℂ (Model (isingExtensionData hξ)) ∧
        IsWeaklyGroupTheoreticalFusionCategory ℂ (Model (isingExtensionData hξ)) ∧
        ¬ IsGroupTheoreticalFusionCategory ℂ (Model (isingExtensionData hξ)) :=
  let ⟨ξ, hξ⟩ := IsingBraidedSanity.exists_pow_eight_eq_neg_one
  ⟨ξ, hξ, ising_model_solvable_weaklyGroupTheoretical_not_groupTheoretical hξ⟩

end IsingModel

/-! ### Quotients of fusion categories -/

section Quotient

open Limits

variable (k : Type w) [Field k]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Link. Between a fusion category `C` and a multifusion category `D`, being a quotient is
the relation `TensorCat.IsQuotient`. -/
theorem isMultifusionQuotient_iff_isQuotient [IsFusion k C] [IsMultifusion k D] :
    IsMultifusionQuotient k C D ↔ IsQuotient k C D :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨inferInstance, inferInstance, h⟩⟩

/-- The definition in the terms of its source: `C` is a fusion category, `D` is a multifusion
category, and some tensor functor `F : C ⥤ D` has every object of `D`, simple or not, as a
subquotient of a value `F X`: some object `B` has a monomorphism to `F X` and an epimorphism
to the given object. -/
theorem isMultifusionQuotient_iff_forall_subquotient :
    IsMultifusionQuotient k C D ↔ IsFusion k C ∧ IsMultifusion k D ∧
      ∃ (F : C ⥤ D) (_ : F.Monoidal), IsTensorFunctor k F ∧
        ∀ Y : D, ∃ (X : C) (B : D) (i : B ⟶ F.obj X) (q : B ⟶ Y), Mono i ∧ Epi q := by
  constructor
  · rintro ⟨hC, hD, F, hM, hA, hF, hS⟩
    refine ⟨hC, hD, F, hM, hF, fun Y => ?_⟩
    have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
    have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
    have h := (thickClosure_obj_eq_top_iff_isSurjective k F).2 hS
    rw [thickClosure_obj_eq] at h
    obtain ⟨X, ⟨r⟩⟩ : (fun Y : D => ∃ X : C, Nonempty (Retract Y (F.obj X))) Y := by
      rw [h]; trivial
    have : IsSplitMono r.i := ⟨⟨⟨r.r, r.retract⟩⟩⟩
    exact ⟨X, Y, r.i, 𝟙 Y, inferInstance, inferInstance⟩
  · rintro ⟨hC, hD, F, hM, hF, hS⟩
    exact ⟨hC, hD, F, hM, hF.additive, hF, fun S _ => hS S⟩

variable {k C D} in
/-- Property. The first category of the relation is a fusion category and the second a
multifusion category. -/
theorem IsMultifusionQuotient.isFusion_and_isMultifusion (h : IsMultifusionQuotient k C D) :
    IsFusion k C ∧ IsMultifusion k D :=
  let ⟨hC, hD, _⟩ := h
  ⟨hC, hD⟩

/-- Example. A fusion category is a quotient of itself, through the identity functor. -/
theorem isMultifusionQuotient_self [IsFusion k C] : IsMultifusionQuotient k C C :=
  ⟨inferInstance, inferInstance, 𝟭 C, inferInstance, inferInstance,
    IsTensorFunctor.of_instances _,
    QuotientSanity.isSurjective_id⟩

end Quotient

section QuotientEquivalence

universe v₃ u₃ v₄ u₄

/-- Property. Being a quotient depends on the two categories only up to tensor equivalence:
if `C'` is tensor equivalent to `C`, `D` is tensor equivalent to `D'` and `D` is a quotient
of `C`, then `D'` is a quotient of `C'`, as soon as `C'` is a fusion category and `D'` a
multifusion category. -/
theorem IsMultifusionQuotient.of_isTensorEquivalent {k : Type} [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {C' : Type u₃} [Category.{v₃} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    {D' : Type u₄} [Category.{v₄} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
    [IsFusion k C'] [IsMultifusion k D']
    (hC : IsTensorEquivalent k C' C) (hD : IsTensorEquivalent k D D')
    (h : IsMultifusionQuotient k C D) : IsMultifusionQuotient k C' D' :=
  let ⟨_, _, h⟩ := h
  ⟨inferInstance, inferInstance, QuotientSanity.IsQuotient.of_isTensorEquivalent hC hD h⟩

end QuotientEquivalence

section QuotientExamples

/-- Example. The vector spaces are a quotient of the representations of a finite group `G`
whose order is not zero in the field: the forgetful functor is a surjective tensor
functor. -/
theorem isMultifusionQuotient_forget (k : Type) [Field k] (G : Type) [Group G] [Finite G]
    [NeZero (Nat.card G : k)] : IsMultifusionQuotient k (FDRep k G) (FGModuleCat k) :=
  let ⟨hC, hD, h⟩ := QuotientSanity.isQuotient_forget k G
  ⟨hC, hD, h⟩

/-- Example. The representations of a subgroup `H` of a finite group `G` are a quotient of
the representations of `G`, when the orders of the two groups are not zero in the field:
restriction to `H` is a surjective tensor functor. -/
theorem isMultifusionQuotient_res (k : Type) [Field k] (G : Type) [Group G] [Finite G]
    [NeZero (Nat.card G : k)] (H : Subgroup G) [NeZero (Nat.card H : k)] :
    IsMultifusionQuotient k (FDRep k G) (FDRep k H) :=
  let ⟨hC, hD, h⟩ := QuotientSanity.isQuotient_res k G H
  ⟨hC, hD, h⟩

/-- Non-example. Over the rational numbers the vector spaces are a quotient of the
representations of the group with two elements, and these representations are not a
quotient of the vector spaces: the relation is not symmetric. -/
theorem isMultifusionQuotient_rep_units_vec_and_not_conversely :
    IsMultifusionQuotient ℚ (FDRep ℚ ℤˣ) (FGModuleCat ℚ) ∧
      ¬ IsMultifusionQuotient ℚ (FGModuleCat ℚ) (FDRep ℚ ℤˣ) := by
  have : NeZero (Nat.card ℤˣ : ℚ) := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int]; norm_num⟩
  exact ⟨isMultifusionQuotient_forget ℚ ℤˣ,
    fun ⟨_, _, h⟩ => QuotientSanity.not_isQuotient_vec_rep_units.elim fun _ ⟨_, n⟩ => n h⟩

/-- Non-example. The rational representations of the group with two elements are not a
quotient of the representations of the trivial group. -/
theorem not_isMultifusionQuotient_rep_punit_rep_units :
    ¬ IsMultifusionQuotient ℚ (FDRep ℚ PUnit.{1}) (FDRep ℚ ℤˣ) :=
  fun ⟨_, _, h⟩ => QuotientSanity.not_isQuotient_rep_punit_rep_units.elim fun _ ⟨_, n⟩ => n h

/-- Non-example. All vector spaces over a field receive a surjective tensor functor from the
finite-dimensional ones, the inclusion, and are not a quotient of them: they do not form a
multifusion category. -/
theorem isQuotient_fgModuleCat_moduleCat_and_not_isMultifusionQuotient (k : Type u)
    [Field k] :
    (∃ (F : FGModuleCat.{u} k ⥤ ModuleCat.{u} k) (_ : F.Monoidal),
      IsTensorFunctor k F ∧ ∀ S : ModuleCat.{u} k, Simple S →
        ∃ (X : FGModuleCat.{u} k) (B : ModuleCat.{u} k) (i : B ⟶ F.obj X) (q : B ⟶ S),
          Mono i ∧ Epi q) ∧
      ¬ IsMultifusionQuotient k (FGModuleCat.{u} k) (ModuleCat.{u} k) := by
  refine ⟨⟨forget₂ (FGModuleCat k) (ModuleCat.{u} k), inferInstance,
    IsTensorFunctor.of_instances _, fun S hS => ?_⟩,
    fun ⟨_, hD, _⟩ => BasicSanity.not_isMultifusion_moduleCat hD⟩
  obtain ⟨x, hx⟩ : ∃ x : S, x ≠ 0 := by
    by_contra hne
    have hne' : ∀ x : S, x = 0 := fun x => by_contra fun hx => hne ⟨x, hx⟩
    have : Subsingleton S := ⟨fun a b => (hne' a).trans (hne' b).symm⟩
    exact Simple.not_isZero S (ModuleCat.isZero_of_subsingleton S)
  let q : ModuleCat.of k k ⟶ S := ModuleCat.ofHom (LinearMap.toSpanSingleton k S x)
  have hq : q ≠ 0 := fun h0 => hx (by
    have := congrArg (fun f : ModuleCat.of k k ⟶ S => f.hom (1 : k)) h0
    simpa [q] using this)
  have : Epi q := epi_of_nonzero_to_simple hq
  exact ⟨FGModuleCat.of k k, ModuleCat.of k k, 𝟙 _, q, inferInstance, inferInstance⟩

/-- Non-example. Over a field of characteristic two the vector spaces receive a surjective
tensor functor from the representations of the group with two elements, the forgetful
functor, and are not a quotient of them: these representations do not form a fusion
category. -/
theorem isQuotient_fdRep_cyclicTwo_and_not_isMultifusionQuotient (k : Type) [Field k]
    [CharP k 2] :
    (∃ (F : FDRep k (Multiplicative (ZMod 2)) ⥤ FGModuleCat k) (_ : F.Monoidal),
      IsTensorFunctor k F ∧ ∀ S : FGModuleCat k, Simple S →
        ∃ (X : FDRep k (Multiplicative (ZMod 2))) (B : FGModuleCat k) (i : B ⟶ F.obj X)
          (q : B ⟶ S), Mono i ∧ Epi q) ∧
      ¬ IsMultifusionQuotient k (FDRep k (Multiplicative (ZMod 2))) (FGModuleCat k) :=
  ⟨⟨Action.forget (FGModuleCat k) _, inferInstance, IsTensorFunctor.of_instances _,
      fun S _ => ⟨Action.trivial _ S, S, 𝟙 S, 𝟙 S, (inferInstance : Mono (𝟙 S)),
        (inferInstance : Epi (𝟙 S))⟩⟩,
    fun ⟨hC, _, _⟩ => BasicSanity.not_isFusion_fdRep_cyclicTwo k hC⟩

end QuotientExamples

end GroupTheoreticalSanity

end CategoryTheory
