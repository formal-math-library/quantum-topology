import Canon.DouglasReutter.State
import Canon.Lemmas.Bicategory.GradedWords.Pauli.Dimension
import Canon.Lemmas.Bicategory.Semistrict.Dimension
import Canon.Lemmas.CraneYetter.TraceDual

/-!
# A simplicial skeleton with several simple objects

The 2-category of words with two Pauli involutions has four classes of simple objects, two in
each of two components.  One object of each class, with one 1-morphism of each class of simple
1-morphisms between the products of two of them and a third, is a simplicial skeleton.  On a
complex without triangles the states with values in a simplicial skeleton are the labellings of
the edges by its objects.

## Main definitions

* `GradedWords.Pauli.rep`: a chosen object of each class of simple objects.
* `GradedWords.Pauli.classSkeleton`: the simplicial skeleton of the four chosen objects.

## Main results

* `DouglasReutter.finsum_isIn_of_isEmpty_ordTriangle`: the sum of a product of weights of the
  edges over the states of a complex without triangles.
* `GradedWords.Pauli.dim_eq`: the dimension of the 2-category is `1 / (2 |G|)`.
-/

open CategoryTheory Bicategory Limits PreAbstractSimplicialComplex

namespace DouglasReutter

universe w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The sum over the states with values in a skeleton of a complex without triangles of the
product over the edges of a weight of their objects is the power, by the number of edges, of the
sum of the weights of the objects of the skeleton. -/
theorem finsum_isIn_of_isEmpty_ordTriangle {R : Type*} [CommSemiring R] [IsEmpty K.OrdTriangle]
    [Finite K.OrdEdge] (ω : Skeleton M) [Fintype ω.obj] (f : {A : B // IsSimple A} → R) :
    ∑ᶠ Γ : {Γ : State M K // Γ.IsIn ω}, ∏ᶠ a : K.OrdEdge, f ⟨Γ.1.obj a, Γ.1.isSimple_obj a⟩ =
      (∑ A : ω.obj, f ⟨A.1, ω.isSimple_of_mem A.2⟩) ^ Nat.card K.OrdEdge := by
  classical
  let e : (K.OrdEdge → ω.obj) ≃ {Γ : State M K // Γ.IsIn ω} :=
    { toFun := fun g => ⟨⟨fun a => (g a).1, fun t => isEmptyElim t,
        fun a => ω.isSimple_of_mem (g a).2, fun t => isEmptyElim t⟩,
        fun a => (g a).2, fun t => isEmptyElim t⟩
      invFun := fun Γ a => ⟨Γ.1.obj a, Γ.2.1 a⟩
      left_inv := fun g => rfl
      right_inv := by
        rintro ⟨⟨obj, hom, h1, h2⟩, hΓ⟩
        obtain rfl : hom = fun t => isEmptyElim t := funext fun t => isEmptyElim t
        rfl }
  rw [← finsum_comp_equiv e]
  have := Fintype.ofFinite K.OrdEdge
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun g _ => finprod_eq_prod_of_fintype _

end DouglasReutter

namespace GradedWords.Pauli

universe u v

variable (G : Type u) [DecidableEq G] [AddCommGroup G] (k : Type v) [Field k]

/-- The chosen object of the class given by the parity and the component. -/
def rep (p : ZMod 2 × ZMod 2) : Pauli G k :=
  ⟨((p.1.val : ZMod 8), p.2)⟩

variable {G k}

/-- Every pair of a class modulo eight and a component has the scalar `1` with exactly one
chosen pair, and two chosen pairs with scalar `1` are equal. -/
theorem signInt_rep :
    (∀ x : ZMod 8 × ZMod 2, signInt ((((x.1.val : ZMod 2).val : ZMod 8), x.2) - x) = 1) ∧
      ∀ p q : ZMod 2 × ZMod 2,
        signInt (((q.1.val : ZMod 8), q.2) - ((p.1.val : ZMod 8), p.2)) = 1 → p = q := by
  decide

variable [CharZero k] [Finite G]

omit [Finite G] in
/-- Chosen objects that are equivalent are equal. -/
theorem rep_injective {p q : ZMod 2 × ZMod 2}
    (h : Nonempty (Bicategory.Equivalence (rep G k p) (rep G k q))) : p = q := by
  obtain ⟨e⟩ := h
  refine signInt_rep.2 p q ?_
  rcases signInt_cases ((rep G k q).as - (rep G k p).as) with h | h | h
  · exact h
  · exact ((isEmpty_equivalence (by simp [sign, h])).false e).elim
  · have h0 : IsZero e.hom := isZero_of_sign_eq_zero e.hom (by simp [sign, h])
    refine absurd ?_ (id_id_ne_zero (rep G k p))
    have hz : 𝟙 e.hom = 0 := (IsZero.iff_id_eq_zero _).1 h0
    have h1 : 𝟙 (e.hom ≫ e.inv) = 0 := by
      rw [← id_whiskerRight, hz, ← zero_smul k (𝟙 e.hom), smul_whiskerRight, zero_smul]
    rw [← cancel_epi e.unit.inv, ← cancel_mono e.unit.hom]
    simpa using h1

omit [CharZero k] [Finite G] in
/-- Every object is equivalent to a chosen one. -/
theorem exists_equivalence_rep (A : Pauli G k) :
    ∃ p, Nonempty (Bicategory.Equivalence A (rep G k p)) :=
  ⟨((A.as.1.val : ZMod 2), A.as.2), nonempty_equivalence (by
    rw [sign, rep, signInt_rep.1 A.as, Int.cast_one])⟩

/-- The simplicial skeleton with the four chosen objects and one 1-morphism of each class of
simple 1-morphisms. -/
noncomputable def classSkeleton (b : Bichar G k) :
    DouglasReutter.Skeleton (semistrict b) where
  obj := Set.range (rep G k)
  hom A X Y := {f | (A ∈ Set.range (rep G k) ∧ X ∈ Set.range (rep G k) ∧
    Y ∈ Set.range (rep G k)) ∧ Simple f ∧
      f = (Quotient.mk (isIsomorphicSetoid _) f).out}
  isSimple_of_mem _ := isSimple _
  simple_of_mem hf := hf.2.1
  mem_obj_of_mem_hom hf := hf.1
  existsUnique_obj A _ := by
    obtain ⟨p, hp⟩ := exists_equivalence_rep A
    refine ⟨_, ⟨Set.mem_range_self p, hp⟩, ?_⟩
    rintro _ ⟨⟨q, rfl⟩, ⟨e⟩⟩
    exact congrArg _ (rep_injective
      ((equivalence_nonempty_equivalence fun X : Pauli G k => X).trans
        ((equivalence_nonempty_equivalence fun X : Pauli G k => X).symm ⟨e⟩) hp))
  existsUnique_hom {A X Y} f hA hX hY hf := by
    obtain ⟨e⟩ : Nonempty ((Quotient.mk (isIsomorphicSetoid _) f).out ≅ f) :=
      Quotient.mk_out (s := isIsomorphicSetoid _) f
    refine ⟨_, ⟨⟨⟨hA, hX, hY⟩, Simple.of_iso e, ?_⟩, ⟨e.symm⟩⟩, ?_⟩
    · rw [Quotient.out_eq]
    · rintro g ⟨⟨-, -, hg⟩, hi⟩
      rw [hg]
      exact congrArg Quotient.out (Quotient.sound (hi.map Iso.symm))

/-- The pairs of a parity and a component index the objects of the skeleton. -/
noncomputable def classSkeletonObjEquiv (b : Bichar G k) :
    ZMod 2 × ZMod 2 ≃ (classSkeleton b).obj :=
  Equiv.ofInjective (rep G k) fun p q h => rep_injective (by
    rw [h]
    exact ⟨Bicategory.Equivalence.id _⟩)

/-- The 2-category of words with two Pauli involutions is a prefusion 2-category. -/
theorem isPrefusion (b : Bichar G k) : (semistrict b).IsPrefusion k where
  locallyLinear := Pauli.locallyLinear
  isPresemisimple := Pauli.isPresemisimple
  isFiniteSemisimpleCategory := Pauli.isFiniteSemisimpleCategory
  finite_simple := Pauli.finite_simple
  tensorLeft_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorLeft_map_smul := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_smul := fun _ _ _ _ _ _ _ => rfl
  exists_isRightDual := fun A =>
    ⟨A, Pauli.ev b A, Pauli.coev b A, ⟨Pauli.cuspC b A⟩, ⟨Pauli.cuspD b A⟩⟩
  exists_isLeftDual := fun A =>
    ⟨A, Pauli.ev b A, Pauli.coev b A, ⟨Pauli.cuspC b A⟩, ⟨Pauli.cuspD b A⟩⟩
  isSimple_tensorUnit := Pauli.isSimple _

variable [IsAlgClosed k] (b : Bichar G k) (χ : AddChar (ZMod 8 × ZMod 2) k)

/-- The dimension of the object of a class is the square of the value of the character at its
double. -/
theorem objDim_eq (X : Pauli G k) :
    (isPrefusion b).objDim (pivotal b χ) X = χ (X.as + X.as) ^ 2 := by
  change (isPrefusion b).endUnitEquiv ((pivotal b χ).backTrace (𝟙 (𝟙 X))) = _
  rw [backTrace_id_id]
  refine (map_smul (isPrefusion b).endUnitEquiv _ (1 : End _)).trans ?_
  rw [map_one, smul_eq_mul, mul_one, sq]

end GradedWords.Pauli

namespace GradedWords.Pauli

universe u v

variable {G : Type u} [DecidableEq G] [AddCommGroup G] [Fintype G] {k : Type v} [Field k]
  [CharZero k] [IsAlgClosed k] (b : Bichar G k) (χ : AddChar (ZMod 8 × ZMod 2) k)

/-- The abbreviated dimension of an object: its dimension times `8 |G|`. -/
theorem simpleDim_eq (X : {X : Pauli G k // IsSimple X}) :
    (isPrefusion b).simpleDim (pivotal b χ) X =
      χ (X.1.as + X.1.as) ^ 2 * (8 * (Fintype.card G : k)) := by
  rw [SemistrictMonoidal.IsPrefusion.simpleDim, objDim_eq, homDim_self,
    numSimpleClassesInComponent_eq]
  push_cast
  ring

include b in
/-- The dimension of the 2-category: one half of `1 / |G|` for its two components, each with
endomorphism categories of dimension `4 |G|`. -/
theorem dim_eq : Bicategory.dim (Pauli G k) k = (2 * (Fintype.card G : k))⁻¹ := by
  rw [← (isPrefusion b).sum_objDim_div_simpleDim (pivotal b (1 : AddChar _ k))
    (fun p => ⟨rep G k p, isSimple _⟩) (fun p q => rep_injective)
    fun X => exists_equivalence_rep X.1]
  simp [objDim_eq, simpleDim_eq]
  field_simp
  norm_num

omit [DecidableEq G] [AddCommGroup G] [Fintype G] [CharZero k] [IsAlgClosed k] in
/-- For a character with `χ (1, 0) ^ 4 = -1` the dimensions of the four chosen objects cancel. -/
theorem sum_inv_sq_char_rep (hχ : χ (1, 0) ^ 4 = -1) :
    ∑ p : ZMod 2 × ZMod 2, (χ ((rep G k p).as + (rep G k p).as) ^ 2)⁻¹ = 0 := by
  have h2 : ∀ p : ZMod 2 × ZMod 2, (rep G k p).as + (rep G k p).as =
      if p.1 = 0 then 0 else (1, 0) + (1, 0) :=
    (show ∀ p : ZMod 2 × ZMod 2, (((p.1.val : ZMod 8), p.2) : ZMod 8 × ZMod 2) +
      ((p.1.val : ZMod 8), p.2) = if p.1 = 0 then 0 else (1, 0) + (1, 0) by decide)
  have h1 : χ ((1, 0) + (1, 0)) ^ 2 = -1 := by
    rw [AddChar.map_add_eq_mul, ← hχ]
    ring
  simp only [h2, Fintype.sum_prod_type]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [↓reduceIte, one_ne_zero, h1, AddChar.map_zero_eq_one, one_pow, inv_one,
    Finset.sum_const, inv_neg]
  ring

end GradedWords.Pauli
