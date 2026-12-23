/-
Tests for the split Grothendieck ring of a graded additive 2-category.
-/
import Canon.CategoryTheory.Bicategory.GradedSplitGrothendieckRing
import Canon.Lemmas.CategoryTheory.GradedMat.Bicategory
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Tests for the split Grothendieck ring

The first part proves, for every bicategory `B` as in the definition, the laws that the source
gives to the ring `K₀(B) = ⊕ K₀(a ⟶ b)`: the product of two classes is the class of the
composite when the 1-morphisms are composable and zero otherwise, the product is bilinear over
`ℤ[q, q⁻¹]`, the classes of the identity 1-morphisms are orthogonal idempotents that cut out the
summands, their sum is a unit when `B` has finitely many objects, there is no unit when
infinitely many of them are non-zero, and the ring is the universal one with these generators
and relations.

The second part computes the ring for the bicategory `GradedMatBicategory I` of graded finite
sets on a set of objects `I` (finite-dimensional graded vector spaces, written on bases, as
1-morphisms between any two objects, composed by the tensor product): the graded dimensions of
the components identify it with the ring of matrices of Laurent polynomials indexed by `I`
with finitely many non-zero entries, `q` acts faithfully, the ring is not commutative on two
objects and has no unit on infinitely many.
-/

namespace CategoryTheory.Bicategory.GradedSplitGrothendieckRingSanity

open Limits LaurentPolynomial GradedSplitGrothendieckRing

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasBinaryBiproducts (a ⟶ b)] [∀ a b : B, HasShift (a ⟶ b) ℤ]

/-- Isomorphic 1-morphisms have the same class. -/
theorem of_eq_of_iso {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    (of f : GradedSplitGrothendieckRing B) = of g := by
  rw [of, GradedSplitGrothendieckGroup.of_eq_of_iso e, of]

/-- The class of a direct sum is the sum of the classes. -/
theorem of_biprod {a b : B} (f₁ f₂ : a ⟶ b) :
    (of (f₁ ⊞ f₂) : GradedSplitGrothendieckRing B) = of f₁ + of f₂ := by
  rw [of, GradedSplitGrothendieckGroup.of_eq_add_of_iso (Iso.refl (f₁ ⊞ f₂)), map_add, of, of]

/-- The class of a shifted 1-morphism: `[f{s}] = qˢ [f]`. -/
theorem of_shift {a b : B} (f : a ⟶ b) (s : ℤ) :
    (of (f⟦s⟧) : GradedSplitGrothendieckRing B) = (T s : ℤ[T;T⁻¹]) • of f := by
  rw [of, GradedSplitGrothendieckGroup.of_shift, map_smul, of]

variable [LocallyPreadditive B] [Fact (CompCommShift B)]

/-- The product of elements of the summands of composable pairs is their composite, in the
summand of the composite pair. -/
theorem ι_mul_ι {a b c : B} (x : GradedSplitGrothendieckGroup (b ⟶ c))
    (y : GradedSplitGrothendieckGroup (a ⟶ b)) : ι b c x * ι a b y = ι a c (comp a b c y x) :=
  (mulHom_ι_ι x y).trans (mulComponent_self x y)

/-- The product of elements of the summands of pairs that are not composable is zero. -/
theorem ι_mul_ι_of_ne {a b c d : B} (h : b ≠ c) (x : GradedSplitGrothendieckGroup (c ⟶ d))
    (y : GradedSplitGrothendieckGroup (a ⟶ b)) : ι c d x * ι a b y = 0 :=
  (mulHom_ι_ι x y).trans (mulComponent_of_ne h x y)

/-- The product of the classes of composable 1-morphisms is the class of the composite:
`[f] [g] = [f ∘ g]`. -/
theorem of_mul_of {a b c : B} (f : b ⟶ c) (g : a ⟶ b) :
    (of f * of g : GradedSplitGrothendieckRing B) = of (g ≫ f) := by
  rw [of, of, ι_mul_ι, comp_of_of, of]

/-- The product of the classes of 1-morphisms that are not composable is zero. -/
theorem of_mul_of_of_ne {a b c d : B} (h : b ≠ c) (f : c ⟶ d) (g : a ⟶ b) :
    (of f * of g : GradedSplitGrothendieckRing B) = 0 :=
  ι_mul_ι_of_ne h _ _

/-- The product is bilinear over `ℤ[q, q⁻¹]`. -/
theorem smul_mul_smul (p r : ℤ[T;T⁻¹]) (x y : GradedSplitGrothendieckRing B) :
    (p • x) * (r • y) = (p * r) • (x * y) :=
  smul_mul_smul_comm p x r y

/-- The product with a direct sum on the left: `[f₁ ⊕ f₂] [g] = [f₁ ∘ g] + [f₂ ∘ g]`. -/
theorem of_biprod_mul_of {a b c : B} (f₁ f₂ : b ⟶ c) (g : a ⟶ b) :
    (of (f₁ ⊞ f₂) * of g : GradedSplitGrothendieckRing B) = of (g ≫ f₁) + of (g ≫ f₂) := by
  rw [of_biprod, add_mul, of_mul_of, of_mul_of]

/-- The product with a direct sum on the right: `[f] [g₁ ⊕ g₂] = [f ∘ g₁] + [f ∘ g₂]`. -/
theorem of_mul_of_biprod {a b c : B} (f : b ⟶ c) (g₁ g₂ : a ⟶ b) :
    (of f * of (g₁ ⊞ g₂) : GradedSplitGrothendieckRing B) = of (g₁ ≫ f) + of (g₂ ≫ f) := by
  rw [of_biprod, mul_add, of_mul_of, of_mul_of]

/-- The product of shifted classes: `[f{s}] [g{t}] = qˢ⁺ᵗ [f ∘ g]`. -/
theorem of_shift_mul_of_shift {a b c : B} (f : b ⟶ c) (g : a ⟶ b) (s t : ℤ) :
    (of (f⟦s⟧) * of (g⟦t⟧) : GradedSplitGrothendieckRing B) =
      (T (s + t) : ℤ[T;T⁻¹]) • of (g ≫ f) := by
  rw [of_shift, of_shift, smul_mul_smul, of_mul_of, T_add]

/-- The class of the identity of the target is a left unit on a summand. -/
theorem of_id_mul_ι (a b : B) (x : GradedSplitGrothendieckGroup (a ⟶ b)) :
    of (𝟙 b) * ι a b x = ι a b x := by
  have h : (LinearMap.mulLeft ℤ[T;T⁻¹] (of (𝟙 b) : GradedSplitGrothendieckRing B)).comp (ι a b) =
      ι a b := GradedSplitGrothendieckGroup.linearMap_ext fun f => by
    change of (𝟙 b) * of f = of f
    rw [of_mul_of]
    exact of_eq_of_iso (ρ_ f)
  exact DFunLike.congr_fun h x

/-- The class of the identity of the source is a right unit on a summand. -/
theorem ι_mul_of_id (a b : B) (x : GradedSplitGrothendieckGroup (a ⟶ b)) :
    ι a b x * of (𝟙 a) = ι a b x := by
  have h : (LinearMap.mulRight ℤ[T;T⁻¹] (of (𝟙 a) : GradedSplitGrothendieckRing B)).comp
      (ι a b) = ι a b := GradedSplitGrothendieckGroup.linearMap_ext fun f => by
    change of f * of (𝟙 a) = of f
    rw [of_mul_of]
    exact of_eq_of_iso (λ_ f)
  exact DFunLike.congr_fun h x

/-- The class of the identity of another object than the target kills a summand on the left. -/
theorem of_id_mul_ι_of_ne {a b c : B} (h : b ≠ c) (x : GradedSplitGrothendieckGroup (a ⟶ b)) :
    of (𝟙 c) * ι a b x = 0 :=
  ι_mul_ι_of_ne h _ x

/-- The class of the identity of another object than the source kills a summand on the
right. -/
theorem ι_mul_of_id_of_ne {a b c : B} (h : c ≠ a) (x : GradedSplitGrothendieckGroup (a ⟶ b)) :
    ι a b x * of (𝟙 c) = 0 :=
  ι_mul_ι_of_ne h x _

/-- The classes of the identity 1-morphisms are idempotents. -/
theorem of_id_mul_of_id (a : B) :
    (of (𝟙 a) * of (𝟙 a) : GradedSplitGrothendieckRing B) = of (𝟙 a) :=
  of_id_mul_ι a a _

/-- The classes of the identity 1-morphisms of different objects are orthogonal. -/
theorem of_id_mul_of_id_of_ne {a b : B} (h : a ≠ b) :
    (of (𝟙 b) * of (𝟙 a) : GradedSplitGrothendieckRing B) = 0 :=
  of_mul_of_of_ne h _ _

/-- The identity classes cut out the summands: `[𝟙 d] x [𝟙 c]` lies in the summand of the
pair `(c, d)`, for every element `x`. -/
theorem exists_of_id_mul_mul_of_id (c d : B) (x : GradedSplitGrothendieckRing B) :
    ∃ y : GradedSplitGrothendieckGroup (c ⟶ d), of (𝟙 d) * x * of (𝟙 c) = ι c d y := by
  induction x using GradedSplitGrothendieckRing.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x x' hx hx' =>
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', hy'⟩ := hx'
    exact ⟨y + y', by rw [mul_add, add_mul, hy, hy', map_add]⟩
  | ι a b x =>
    by_cases hb : b = d
    · subst hb
      by_cases ha : c = a
      · subst ha
        exact ⟨x, by rw [of_id_mul_ι, ι_mul_of_id]⟩
      · exact ⟨0, by rw [of_id_mul_ι, ι_mul_of_id_of_ne ha, map_zero]⟩
    · exact ⟨0, by rw [of_id_mul_ι_of_ne hb, zero_mul, map_zero]⟩

/-- When `B` has finitely many objects, the sum of the classes of the identity 1-morphisms is
a left unit. -/
theorem sum_of_id_mul [Fintype B] (x : GradedSplitGrothendieckRing B) :
    (∑ a : B, of (𝟙 a)) * x = x := by
  classical
  induction x using GradedSplitGrothendieckRing.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [mul_add, hx, hx']
  | ι a b x =>
    rw [Finset.sum_mul, Finset.sum_eq_single b (fun c _ hc => of_id_mul_ι_of_ne (Ne.symm hc) x)
      (fun h => absurd (Finset.mem_univ b) h), of_id_mul_ι]

/-- When `B` has finitely many objects, the sum of the classes of the identity 1-morphisms is
a right unit. -/
theorem mul_sum_of_id [Fintype B] (x : GradedSplitGrothendieckRing B) :
    x * ∑ a : B, of (𝟙 a) = x := by
  classical
  induction x using GradedSplitGrothendieckRing.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, hx, hx']
  | ι a b x =>
    rw [Finset.mul_sum, Finset.sum_eq_single a (fun c _ hc => ι_mul_of_id_of_ne hc x)
      (fun h => absurd (Finset.mem_univ a) h), ι_mul_of_id]

/-- Every element is killed on the right by the identity classes of all but finitely many
objects. -/
theorem exists_finite_forall_mul_of_id_eq_zero (e : GradedSplitGrothendieckRing B) :
    ∃ s : Set B, s.Finite ∧ ∀ a ∉ s, e * of (𝟙 a) = 0 := by
  induction e using GradedSplitGrothendieckRing.induction_on with
  | zero => exact ⟨∅, Set.finite_empty, fun a _ => zero_mul _⟩
  | add x x' hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s ∪ s', hs.union hs', fun a ha => ?_⟩
    rw [add_mul, h a fun h => ha (Or.inl h), h' a fun h => ha (Or.inr h), add_zero]
  | ι c d x =>
    exact ⟨{c}, Set.finite_singleton c, fun a ha => ι_mul_of_id_of_ne ha x⟩

/-- The ring has no left unit when infinitely many objects have a non-zero identity class. -/
theorem not_exists_forall_mul_eq
    (h : {a : B | (of (𝟙 a) : GradedSplitGrothendieckRing B) ≠ 0}.Infinite) :
    ¬ ∃ e : GradedSplitGrothendieckRing B, ∀ x, e * x = x := by
  rintro ⟨e, he⟩
  obtain ⟨s, hs, hes⟩ := exists_finite_forall_mul_of_id_eq_zero e
  obtain ⟨a, ha, has⟩ := (h.sdiff hs).nonempty
  exact ha ((he _).symm.trans (hes a has))

/-- The universal property of the split Grothendieck ring.  Let `A` be a ring, possibly without
unit, that is a module over `ℤ[q, q⁻¹]` with bilinear product, and let `φ` assign to every
1-morphism of `B` an element of `A` such that `φ f = φ f₁ + φ f₂` when `f ≅ f₁ ⊕ f₂`,
`φ (f{s}) = qˢ φ f`, `φ f φ g = φ (f ∘ g)` when `f ∘ g` is defined and `φ f φ g = 0` otherwise.
Then there is exactly one linear map from `K₀(B)` to `A` that preserves products and takes
each class `[f]` to `φ f`. -/
theorem existsUnique_linearMap_map_mul {A : Type*} [NonUnitalRing A] [Module ℤ[T;T⁻¹] A]
    [IsScalarTower ℤ[T;T⁻¹] A A] [SMulCommClass ℤ[T;T⁻¹] A A] (φ : ∀ {a b : B}, (a ⟶ b) → A)
    (hadd : ∀ {a b : B} {f f₁ f₂ : a ⟶ b}, (f ≅ f₁ ⊞ f₂) → φ f = φ f₁ + φ f₂)
    (hshift : ∀ {a b : B} (f : a ⟶ b) (s : ℤ), φ (f⟦s⟧) = (T s : ℤ[T;T⁻¹]) • φ f)
    (hcomp : ∀ {a b c : B} (f : b ⟶ c) (g : a ⟶ b), φ f * φ g = φ (g ≫ f))
    (hne : ∀ {a b c d : B} (f : c ⟶ d) (g : a ⟶ b), b ≠ c → φ f * φ g = 0) :
    ∃! Φ : GradedSplitGrothendieckRing B →ₗ[ℤ[T;T⁻¹]] A,
      (∀ x y, Φ (x * y) = Φ x * Φ y) ∧ ∀ {a b : B} (f : a ⟶ b), Φ (of f) = φ f := by
  classical
  let Φ : GradedSplitGrothendieckRing B →ₗ[ℤ[T;T⁻¹]] A :=
    DirectSum.toModule ℤ[T;T⁻¹] (B × B) A fun p =>
      GradedSplitGrothendieckGroup.lift (fun f : p.1 ⟶ p.2 => φ f) (fun _ _ _ e => hadd e)
        fun f s => hshift f s
  have hΦ : ∀ {a b : B} (f : a ⟶ b), Φ (of f) = φ f := fun {a b} f =>
    (DirectSum.toModule_lof ℤ[T;T⁻¹]
      (M := fun p : B × B => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) (a, b) _).trans
      (GradedSplitGrothendieckGroup.lift_of _ _ _ f)
  refine ⟨Φ, ⟨fun x y => ?_, hΦ⟩, fun Ψ hΨ => ?_⟩
  · induction x using GradedSplitGrothendieckRing.induction_on with
    | zero => simp
    | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
    | ι c d x =>
      induction y using GradedSplitGrothendieckRing.induction_on with
      | zero => simp
      | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
      | ι a b y =>
        induction x using GradedSplitGrothendieckGroup.induction_on with
        | zero => simp
        | add x x' hx hx' => rw [map_add, add_mul, map_add, hx, hx', map_add, add_mul]
        | smul r x hx => rw [map_smul, smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
        | of f =>
          induction y using GradedSplitGrothendieckGroup.induction_on with
          | zero => simp
          | add y y' hy hy' => rw [map_add, mul_add, map_add, hy, hy', map_add, mul_add]
          | smul r y hy => rw [map_smul, mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
          | of g =>
            change Φ (of f * of g) = Φ (of f) * Φ (of g)
            rw [hΦ, hΦ]
            by_cases h : b = c
            · subst h
              rw [of_mul_of, hΦ, hcomp]
            · rw [of_mul_of_of_ne h, map_zero, hne f g h]
  · refine DirectSum.linearMap_ext ℤ[T;T⁻¹] fun p => ?_
    exact GradedSplitGrothendieckGroup.linearMap_ext fun f => (hΨ.2 f).trans (hΦ f).symm

end General

section Example

open GradedMat GradedMatBicategory MonoidalCategory

variable {I : Type u}

instance compCommShift : Fact (CompCommShift (GradedMatBicategory I)) :=
  ⟨fun _ _ _ f g s => ⟨nonempty_shift_comp_iso f g s, nonempty_comp_shift_iso f g s⟩⟩

/-- The graded dimension of the component at the pair `(a, b)` of an element of the split
Grothendieck ring of the bicategory of graded finite sets. -/
noncomputable def gradedDimension (a b : GradedMatBicategory I) :
    GradedSplitGrothendieckRing (GradedMatBicategory I) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  gdimAt a b

/-- The graded dimension at `(a, b)` of the class of a 1-morphism `a ⟶ b`. -/
theorem gradedDimension_of (a b : GradedMatBicategory I) (X : a ⟶ b) :
    gradedDimension a b (of X) = gdim X :=
  gdimAt_lof_of a b X

/-- The graded dimension at `(a, b)` vanishes on the summands of the other pairs. -/
theorem gradedDimension_ι_of_ne {a b c d : GradedMatBicategory I} (h : (c, d) ≠ (a, b))
    (x : GradedSplitGrothendieckGroup (c ⟶ d)) : gradedDimension a b (ι c d x) = 0 :=
  gdimAt_lof_of_ne h x

/-- In the bicategory of graded finite sets, the graded dimension of a product of classes is
the product of the graded dimensions. -/
theorem gradedDimension_of_mul_of {a b c : GradedMatBicategory I} (Y : b ⟶ c) (X : a ⟶ b) :
    gradedDimension a c (of Y * of X) = gdim X * gdim Y := by
  rw [of_mul_of, gradedDimension_of]
  exact gdim_tensor X Y

/-- In the bicategory of graded finite sets, `[𝟙{s}] [𝟙{t}]` has the graded dimension
`qˢ⁺ᵗ`: the products of the shifted identity classes are pairwise different. -/
theorem gradedDimension_of_shift_id_mul_of_shift_id (a : GradedMatBicategory I) (s t : ℤ) :
    gradedDimension a a (of ((𝟙 a)⟦s⟧) * of ((𝟙 a)⟦t⟧)) = T (s + t) := by
  rw [of_shift_mul_of_shift, map_smul, gradedDimension_of, smul_eq_mul]
  change T (s + t) * gdim (𝟙_ GradedMat ⊗ 𝟙_ GradedMat) = T (s + t)
  rw [gdim_tensor, gdim_unit, mul_one, mul_one]

/-- In the bicategory of graded finite sets, the multiples of an identity class form a copy of
the Laurent polynomials: `p ↦ (p • [𝟙]) [𝟙]` is injective. -/
theorem smul_of_id_mul_of_id_injective (a : GradedMatBicategory I) :
    Function.Injective fun p : ℤ[T;T⁻¹] =>
      (p • of (𝟙 a) * of (𝟙 a) : GradedSplitGrothendieckRing (GradedMatBicategory I)) := by
  intro p r h
  have h' := congrArg (gradedDimension a a) h
  simp only [smul_mul_assoc, of_id_mul_of_id, map_smul, gradedDimension_of, smul_eq_mul] at h'
  have h₁ : gdim (𝟙 a) = 1 := gdim_unit
  rwa [h₁, mul_one, mul_one] at h'

/-- In the bicategory of graded finite sets, the identity classes are not zero. -/
theorem of_id_mul_of_id_ne_zero (a : GradedMatBicategory I) :
    (of (𝟙 a) * of (𝟙 a) : GradedSplitGrothendieckRing (GradedMatBicategory I)) ≠ 0 := by
  intro h
  have h' := congrArg (gradedDimension a a) h
  rw [gradedDimension_of_mul_of, map_zero] at h'
  have h₁ : gdim (𝟙 a) = 1 := gdim_unit
  rw [h₁, mul_one] at h'
  exact one_ne_zero h'

/-- In the bicategory of graded finite sets, `[f] [𝟙 b] = 0` for the unit 1-morphism `f` from
`a` to a different object `b`: the composite `f ∘ 𝟙 b` is not defined. -/
theorem of_hom_mul_of_id_eq_zero {a b : GradedMatBicategory I} (h : a ≠ b) :
    (of (hom a b (𝟙_ GradedMat)) * of (𝟙 b) :
      GradedSplitGrothendieckRing (GradedMatBicategory I)) = 0 :=
  of_mul_of_of_ne (Ne.symm h) _ _

/-- The split Grothendieck ring of the bicategory of graded finite sets on two different
objects is not commutative: `[𝟙 b] [f] = [f]` is not zero and `[f] [𝟙 b] = 0`, for the unit
1-morphism `f` from `a` to `b`. -/
theorem of_id_mul_of_ne_of_mul_of_id {a b : GradedMatBicategory I} (h : a ≠ b) :
    (of (𝟙 b) * of (hom a b (𝟙_ GradedMat)) :
      GradedSplitGrothendieckRing (GradedMatBicategory I)) ≠
        of (hom a b (𝟙_ GradedMat)) * of (𝟙 b) := by
  intro h'
  have h'' := congrArg (gradedDimension a b) h'
  rw [gradedDimension_of_mul_of, of_mul_of_of_ne (Ne.symm h), map_zero] at h''
  have h₁ : gdim (𝟙 b) = 1 := gdim_unit
  have h₂ : gdim (hom a b (𝟙_ GradedMat)) = 1 := gdim_unit
  rw [h₁, h₂, mul_one] at h''
  exact one_ne_zero h''

/-- The split Grothendieck ring of the bicategory of graded finite sets on the natural
numbers has no left unit. -/
theorem not_exists_forall_mul_eq_nat :
    ¬ ∃ e : GradedSplitGrothendieckRing (GradedMatBicategory ℕ), ∀ x, e * x = x := by
  refine not_exists_forall_mul_eq ?_
  have h : {a : GradedMatBicategory ℕ |
      (of (𝟙 a) : GradedSplitGrothendieckRing (GradedMatBicategory ℕ)) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun a h => of_id_mul_of_id_ne_zero a (by rw [h, mul_zero])
  rw [h]
  exact Set.infinite_univ_iff.2 (inferInstanceAs (Infinite ℕ))

/-- On the two objects `false` and `true`, `[f] [𝟙] = 0` for the unit 1-morphism `f` from
`false` to `true` and the identity of `true`: the composite `f ∘ 𝟙` is not defined. -/
theorem of_hom_mul_of_id_bool :
    (of (hom (obj false) (obj true) (𝟙_ GradedMat)) * of (𝟙 (obj true)) :
      GradedSplitGrothendieckRing (GradedMatBicategory Bool)) = 0 :=
  of_hom_mul_of_id_eq_zero Bool.false_ne_true

/-- On one object, the square of the class of the identity 1-morphism has the graded
dimension `1`. -/
theorem gradedDimension_of_id_mul_of_id_unit :
    gradedDimension (obj ()) (obj ())
      (of (𝟙 (obj ())) * of (𝟙 (obj ())) :
        GradedSplitGrothendieckRing (GradedMatBicategory Unit)) = 1 := by
  rw [gradedDimension_of_mul_of]
  have h : gdim (𝟙 (obj () : GradedMatBicategory Unit)) = 1 := gdim_unit
  rw [h, mul_one]

/-- The graded dimension at `(a, b)` of an element of the summand of `(a, b)`. -/
theorem gradedDimension_ι (a b : GradedMatBicategory I)
    (x : GradedSplitGrothendieckGroup (a ⟶ b)) : gradedDimension a b (ι a b x) = gdimHom x :=
  gdimAt_lof a b x

/-- The graded dimension of a composite of classes of 1-morphisms of the bicategory of graded
finite sets is the product of the graded dimensions. -/
theorem gdimHom_comp {a b c : GradedMatBicategory I} (x : GradedSplitGrothendieckGroup (a ⟶ b))
    (y : GradedSplitGrothendieckGroup (b ⟶ c)) :
    gdimHom (comp a b c x y) = gdimHom x * gdimHom y := by
  induction x using GradedSplitGrothendieckGroup.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx', add_mul]
  | smul r x hx => simp [hx, mul_assoc]
  | of X =>
    induction y using GradedSplitGrothendieckGroup.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy', mul_add]
    | smul r y hy => simp [hy, mul_left_comm]
    | of Y =>
      rw [comp_of_of]
      exact (gdimHom_of _).trans ((gdim_tensor X Y).trans
        (congrArg₂ (· * ·) (gdimHom_of X).symm (gdimHom_of Y).symm))

/-- The graded dimensions turn the product of the split Grothendieck ring of the bicategory of
graded finite sets on a finite set of objects into the product of matrices of Laurent
polynomials. -/
theorem gradedDimension_mul [Fintype I] (a c : GradedMatBicategory I)
    (x y : GradedSplitGrothendieckRing (GradedMatBicategory I)) :
    gradedDimension a c (x * y) =
      ∑ b : GradedMatBicategory I, gradedDimension b c x * gradedDimension a b y := by
  induction x using GradedSplitGrothendieckRing.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, hx, hx', Finset.sum_add_distrib]
  | ι c' d x =>
    induction y using GradedSplitGrothendieckRing.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, hy, hy', Finset.sum_add_distrib]
    | ι a' b' y =>
      by_cases h₁ : d = c
      · subst h₁
        by_cases h₂ : a' = a
        · subst h₂
          by_cases h₃ : b' = c'
          · subst h₃
            rw [ι_mul_ι, gradedDimension_ι, gdimHom_comp, Finset.sum_eq_single b', mul_comm,
              gradedDimension_ι, gradedDimension_ι]
            · intro b _ hb
              rw [gradedDimension_ι_of_ne (fun h => hb (Prod.mk.inj h).1.symm), zero_mul]
            · exact fun h => absurd (Finset.mem_univ b') h
          · rw [ι_mul_ι_of_ne h₃, map_zero]
            refine (Finset.sum_eq_zero fun b _ => ?_).symm
            by_cases hb : b = c'
            · subst hb
              rw [gradedDimension_ι_of_ne (a := a') (b := b) (c := a') (d := b')
                (fun h => h₃ (Prod.mk.inj h).2), mul_zero]
            · rw [gradedDimension_ι_of_ne (fun h => hb (Prod.mk.inj h).1.symm), zero_mul]
        · have h : gradedDimension a d (ι c' d x * ι a' b' y) = 0 := by
            by_cases h₃ : b' = c'
            · subst h₃
              rw [ι_mul_ι, gradedDimension_ι_of_ne fun h => h₂ (Prod.mk.inj h).1]
            · rw [ι_mul_ι_of_ne h₃, map_zero]
          rw [h]
          refine (Finset.sum_eq_zero fun b _ => ?_).symm
          rw [gradedDimension_ι_of_ne (a := a) (b := b) (c := a') (d := b')
            (fun h => h₂ (Prod.mk.inj h).1), mul_zero]
      · have h : gradedDimension a c (ι c' d x * ι a' b' y) = 0 := by
          by_cases h₃ : b' = c'
          · subst h₃
            rw [ι_mul_ι, gradedDimension_ι_of_ne fun h => h₁ (Prod.mk.inj h).2]
          · rw [ι_mul_ι_of_ne h₃, map_zero]
        rw [h]
        refine (Finset.sum_eq_zero fun b _ => ?_).symm
        rw [gradedDimension_ι_of_ne (a := b) (b := c) (c := c') (d := d)
          (fun h => h₁ (Prod.mk.inj h).2), zero_mul]

/-- An element of the split Grothendieck ring of the bicategory of graded finite sets is
determined by its graded dimensions at all pairs of objects: the ring is the ring of matrices
of Laurent polynomials with finitely many non-zero entries. -/
theorem eq_of_gradedDimension_eq {x y : GradedSplitGrothendieckRing (GradedMatBicategory I)}
    (h : ∀ a b, gradedDimension a b x = gradedDimension a b y) : x = y :=
  DirectSum.ext_component ℤ[T;T⁻¹] fun p => gdimHom_injective (h p.1 p.2)

end Example

end CategoryTheory.Bicategory.GradedSplitGrothendieckRingSanity
