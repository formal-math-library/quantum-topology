import Canon.CategoryTheory.Quotient.KrullSchmidt
import Canon.Lemmas.CategoryTheory.KrullSchmidt.VectorSpaces
import Canon.Lemmas.CategoryTheory.Linear.SingleObj
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span

/-!
# Tests for Krull–Schmidt categories

The finite-dimensional rational vector spaces form a Krull–Schmidt category.  All rational vector
spaces do not: a space of infinite dimension has no decomposition.  The finite-dimensional spaces
of dimension other than `1` do not either: there `2 + 2 + 2 = 3 + 3` are two decompositions of one
object.  First consequences of the two clauses follow.
-/

namespace CategoryTheory.KrullSchmidtSanity

open CategoryTheory CategoryTheory.Limits CategoryTheory.KrullSchmidt

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-! ### An example and two categories that fail -/

/-- The finite-dimensional rational vector spaces form a Krull–Schmidt category: every space is a
finite biproduct of lines, and the lines are the indecomposable objects. -/
theorem hasKrullSchmidtDecomposition_fgModuleCat :
    HasKrullSchmidtDecomposition (FGModuleCat.{0} ℚ) :=
  ⟨exists_iso_biproduct_indecomposable_fgModuleCat,
    fun Y Z hY hZ h => exists_equiv_of_iso_biproduct_fgModuleCat Y Z hY hZ h⟩

/-- The category of all rational vector spaces is not Krull–Schmidt: the space of finitely
supported sequences is not a finite biproduct of indecomposable spaces.  Decompositions, where
they exist, are unique there. -/
theorem not_hasKrullSchmidtDecomposition_moduleCat :
    ¬ HasKrullSchmidtDecomposition (ModuleCat.{0} ℚ) := by
  intro h
  exact not_exists_iso_biproduct_indecomposable_moduleCat (h.exists_iso_biproduct _)

/-- The finite-dimensional rational vector spaces of dimension other than `1` do not form a
Krull–Schmidt category: every object is a finite biproduct of indecomposable ones, of dimension
`2` or `3`, but three planes and two spaces of dimension `3` have isomorphic biproducts. -/
theorem not_hasKrullSchmidtDecomposition_dimNeOne :
    ¬ HasKrullSchmidtDecomposition dimNeOne.FullSubcategory := by
  intro h
  obtain ⟨Y, Z, hY, hZ, hYZ⟩ := exists_iso_biproduct_three_two_dimNeOne
  obtain ⟨e, -⟩ := h.exists_equiv_of_iso Y Z hY hZ hYZ
  exact absurd (Fintype.card_congr e) (by simp)

/-! ### Consequences -/

section Consequences

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasKrullSchmidtDecomposition C]

/-- The number of indecomposable summands of an object is well defined. -/
theorem card_eq_of_iso_biproduct {X : C} {m n : ℕ} (Y : Fin m → C) (Z : Fin n → C)
    (hY : ∀ i, Indecomposable (Y i)) (hZ : ∀ j, Indecomposable (Z j)) (eY : X ≅ ⨁ Y)
    (eZ : X ≅ ⨁ Z) : m = n := by
  obtain ⟨e, -⟩ := HasKrullSchmidtDecomposition.exists_equiv_of_iso Y Z hY hZ ⟨eY.symm ≪≫ eZ⟩
  simpa using Fintype.card_congr e

/-- The two clauses in the form of the source, with arbitrary finite index sets: every object is
a biproduct of indecomposable objects indexed by a finite set, and two such decompositions of one
object are matched by a bijection of the index sets. -/
theorem exists_equiv_of_iso_biproduct_fintype {X : C} {I J : Type} [Fintype I] [Fintype J]
    (M : I → C) (N : J → C) (hM : ∀ i, Indecomposable (M i)) (hN : ∀ j, Indecomposable (N j))
    (eM : X ≅ ⨁ M) (eN : X ≅ ⨁ N) : ∃ z : I ≃ J, ∀ i, Nonempty (M i ≅ N (z i)) := by
  let a := Fintype.equivFin I
  let b := Fintype.equivFin J
  obtain ⟨e, he⟩ := HasKrullSchmidtDecomposition.exists_equiv_of_iso (M ∘ a.symm) (N ∘ b.symm)
    (fun i => hM _) (fun j => hN _)
    ⟨biproduct.reindex a.symm M ≪≫ eM.symm ≪≫ eN ≪≫ (biproduct.reindex b.symm N).symm⟩
  refine ⟨a.trans (e.trans b.symm), fun i => ?_⟩
  obtain ⟨f⟩ := he (a i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at f
  exact ⟨f⟩

/-- A zero object has the empty decomposition only. -/
theorem eq_zero_of_isZero_of_iso_biproduct {X : C} (hX : IsZero X) {n : ℕ} (Y : Fin n → C)
    (hY : ∀ i, Indecomposable (Y i)) (e : X ≅ ⨁ Y) : n = 0 := by
  have h0 : IsZero (⨁ (Fin.elim0 : Fin 0 → C)) := by
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun i => i.elim0
  exact (card_eq_of_iso_biproduct (Fin.elim0 : Fin 0 → C) Y (fun i => i.elim0) hY
    (hX.iso h0) e).symm

end Consequences

end CategoryTheory.KrullSchmidtSanity

/-!
# Tests for linear congruences and the quotient `A/S`

Kernels of linear functors and relations of two-sided ideals are linear congruences; the relation
that forgets signs and the relation of a one-sided ideal are not.  The quotient functor sends `S`
to zero, is `k`-linear and surjective on morphisms, and is universal for this; for the one-object
category of a commutative ring `R` and a set `T ⊆ R` the quotient is `R ⧸ (T)`, as an `R`-algebra
of endomorphisms; for `ℤ` and `6` it has six endomorphisms and the classes of `2` and `3` are
zero divisors.
-/

namespace CategoryTheory.LinearQuotientSanity

open CategoryTheory

attribute [local instance] SingleObj.linearOfAlgebra

universe w v u v' u'

/-! ### Linear congruences -/

section LinearCongruence

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The kernel relation of a `k`-linear functor, `F f = F g`, is a linear congruence. -/
theorem isLinearCongruence_functor_homRel {D : Type u'} [Category.{v'} D] [Preadditive D]
    [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k] : HomRel.IsLinearCongruence k F.homRel where
  add _ _ _ _ _ _ h₁ h₂ := by
    rw [Functor.homRel_iff] at h₁ h₂ ⊢
    rw [F.map_add, F.map_add, h₁, h₂]
  smul a _ _ _ _ h := by
    rw [Functor.homRel_iff] at h ⊢
    rw [F.map_smul, F.map_smul, h]

/-- Equality is a linear congruence. -/
theorem isLinearCongruence_eq :
    HomRel.IsLinearCongruence k (fun _ _ f g => f = g : HomRel C) where
  equivalence := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  comp_left f _ _ h := congrArg (f ≫ ·) h
  comp_right g h := congrArg (· ≫ g) h
  add _ _ _ _ _ _ h₁ h₂ := congrArg₂ (· + ·) h₁ h₂
  smul a _ _ _ _ h := congrArg (a • ·) h

/-- A linear congruence is determined by the class of zero: `f ~ g` if and only if `f - g ~ 0`. -/
theorem rel_iff_sub_rel_zero {r : HomRel C} (hr : HomRel.IsLinearCongruence k r) {X Y : C}
    (f g : X ⟶ Y) : r f g ↔ r (f - g) 0 := by
  constructor
  · intro h
    have := hr.add _ _ _ _ h (hr.equivalence.refl (-g))
    rwa [← sub_eq_add_neg, add_neg_cancel] at this
  · intro h
    have := hr.add _ _ _ _ h (hr.equivalence.refl g)
    rwa [sub_add_cancel, zero_add] at this

/-- The class of zero of a linear congruence is a two-sided ideal of morphisms. -/
theorem comp_rel_zero {r : HomRel C} (hr : HomRel.IsLinearCongruence k r) {W X Y Z : C}
    (h : W ⟶ X) {f : X ⟶ Y} (g : Y ⟶ Z) (hf : r f 0) : r (h ≫ f ≫ g) 0 := by
  have h1 := hr.comp_left h (hr.comp_right g hf)
  rwa [Limits.zero_comp, Limits.comp_zero] at h1

/-- In clause (4) only sums need to be asked for: a congruence that respects sums respects
scalar multiples, because `a • f = (a • 𝟙) ≫ f`. -/
theorem isLinearCongruence_of_add {r : HomRel C} [Congruence r]
    (hadd : ∀ ⦃X Y : C⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y), r f₁ f₂ → r g₁ g₂ → r (f₁ + g₁) (f₂ + g₂)) :
    HomRel.IsLinearCongruence k r where
  add := hadd
  smul a X Y f₁ f₂ h := by
    have := HomRel.comp_left (r := r) (a • 𝟙 X) h
    rwa [Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp] at this

end LinearCongruence

/-! ### Relations that are not linear congruences -/

/-- The relation on the endomorphisms of the one-object category of `ℚ` that forgets signs:
`f ~ g` when `f = g` or `f = -g`. -/
def signRel : HomRel (SingleObj ℚ) := fun _ _ f g => f = g ∨ f = -g

/-- The sign-forgetting relation is a congruence: an equivalence relation compatible with
composition. -/
theorem congruence_signRel : Congruence signRel where
  equivalence :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro f g (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
      trans := by
        rintro f g h (h1 | h1) (h2 | h2)
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.trans h2)
        · exact Or.inr (by rw [h1, h2])
        · exact Or.inl (by rw [h1, h2, neg_neg]) }
  comp_left f _ _ := by
    rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, Preadditive.comp_neg])
  comp_right g := by
    rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, Preadditive.neg_comp])

/-- The sign-forgetting relation is not a linear congruence: `1 ~ 1` and `1 ~ -1`, but the sums
`2` and `0` are not related. -/
theorem not_isLinearCongruence_signRel : ¬ HomRel.IsLinearCongruence ℚ signRel := by
  intro h
  have h1 : signRel (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) (1 : ℚ) (1 : ℚ) := Or.inl rfl
  have h2 : signRel (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) (1 : ℚ) (-1 : ℚ) :=
    Or.inr (neg_neg (1 : ℚ)).symm
  rcases h.add _ _ _ _ h1 h2 with h3 | h3
  · exact absurd (show (1 : ℚ) + 1 = 1 + -1 from h3) (by norm_num)
  · exact absurd (show (1 : ℚ) + 1 = -(1 + -1) from h3) (by norm_num)

/-- The relation on the one-object category of `2 × 2` rational matrices given by the right ideal
of matrices with zero first row: `f ~ g` when `f - g` has zero first row. -/
def rowRel : HomRel (SingleObj (Matrix (Fin 2) (Fin 2) ℚ)) := fun _ _ f g =>
  ∀ j, (show Matrix (Fin 2) (Fin 2) ℚ from f - g) 0 j = 0

/-- The relation of a one-sided ideal is not a linear congruence: `E₂₁ ~ 0`, but composing with
`E₁₂` gives `E₁₁`, which is not related to `0`. -/
theorem not_isLinearCongruence_rowRel : ¬ HomRel.IsLinearCongruence ℚ rowRel := by
  intro h
  have h1 : rowRel (X := SingleObj.star _) (Y := SingleObj.star _)
      (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
    intro j
    show (Matrix.single 1 0 1 - 0 : Matrix (Fin 2) (Fin 2) ℚ) 0 j = 0
    simp [Matrix.single]
  have h2 := h.comp_right (Z := SingleObj.star _)
    (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) h1 0
  have h3 : (Matrix.single 0 1 1 * Matrix.single 1 0 1 - Matrix.single 0 1 1 * 0 :
      Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := h2
  simp [Matrix.single, Matrix.mul_apply] at h3

/-! ### The quotient `A/S` -/

section LinearQuotient

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (S : MorphismProperty C)

/-- The relation `~_S` is itself a linear congruence: clauses (1)–(4) of the source. -/
theorem isLinearCongruence_linearIdealRel : HomRel.IsLinearCongruence k (S.linearIdealRel k) :=
  { S.linearIdealRel_congruence k with
    add := S.linearIdealRel_add k
    smul := S.linearIdealRel_smul k }

/-- Clause (5) of the source, in the quotient: the quotient functor sends every morphism of `S`
to zero. -/
theorem functor_map_eq_zero {P Q : C} (s : P ⟶ Q) (hs : S s) :
    (Quotient.functor (S.linearIdealRel k)).map s = 0 := by
  rw [← (Quotient.functor (S.linearIdealRel k)).map_zero]
  exact Quotient.sound _ fun r _ hS => hS s hs

/-- The quotient functor `A ⥤ A/S` is `k`-linear for the `k`-linear structure of `A/S`. -/
theorem functor_map_smul_add (a : k) {X Y : C} (f g : X ⟶ Y) :
    (Quotient.functor (S.linearIdealRel k)).map (a • f + g) =
      a • (Quotient.functor (S.linearIdealRel k)).map f +
        (Quotient.functor (S.linearIdealRel k)).map g := by
  rw [Functor.map_add, Functor.map_smul]

/-- Every morphism of `A/S` between two objects of `A` is the class of a morphism of `A`: the
`k`-linear map on morphisms given by the quotient functor is surjective. -/
theorem mapLinearMap_surjective (X Y : C) :
    Function.Surjective
      ((Quotient.functor (S.linearIdealRel k)).mapLinearMap k (X := X) (Y := Y)) :=
  (Quotient.functor (S.linearIdealRel k)).map_surjective

/-- The class of a morphism is zero in `A/S` exactly when the morphism is `~_S`-related to
zero. -/
theorem functor_map_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    (Quotient.functor (S.linearIdealRel k)).map f = 0 ↔ S.linearIdealRel k f 0 := by
  rw [← (Quotient.functor (S.linearIdealRel k)).map_zero, Quotient.functor_map_eq_iff]

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]

/-- A `k`-linear functor that sends `S` to zero identifies `~_S`-related morphisms. -/
theorem map_eq_of_linearIdealRel (F : C ⥤ D) [F.Additive] [F.Linear k]
    (hF : ∀ ⦃P Q : C⦄ (s : P ⟶ Q), S s → F.map s = 0) {X Y : C} {f g : X ⟶ Y}
    (h : S.linearIdealRel k f g) : F.map f = F.map g :=
  (Functor.homRel_iff F f g).1 <| h F.homRel (isLinearCongruence_functor_homRel F)
    fun P Q s hs => by rw [Functor.homRel_iff, hF s hs, F.map_zero]

/-- The characterisation of the source: a `k`-linear functor factors through the quotient functor
`A ⥤ A/S` if and only if it sends every morphism of `S` to zero. -/
theorem exists_lift_iff (F : C ⥤ D) [F.Additive] [F.Linear k] :
    (∃ G : S.LinearQuotient k ⥤ D, Quotient.functor (S.linearIdealRel k) ⋙ G = F) ↔
      ∀ ⦃P Q : C⦄ (s : P ⟶ Q), S s → F.map s = 0 := by
  constructor
  · rintro ⟨G, rfl⟩ P Q s hs
    have h0 := (Quotient.functor (S.linearIdealRel k) ⋙ G).map_zero P Q
    rw [Functor.comp_map, Functor.map_zero] at h0
    rw [Functor.comp_map, functor_map_eq_zero S s hs, h0]
  · intro hF
    exact ⟨Quotient.lift _ F fun _ _ _ _ h => map_eq_of_linearIdealRel S F hF h,
      Quotient.lift_spec _ _ _⟩

omit [Preadditive D] [Linear k D] in
/-- The factorisation through `A/S` is unique. -/
theorem lift_unique (G₁ G₂ : S.LinearQuotient k ⥤ D)
    (h : Quotient.functor (S.linearIdealRel k) ⋙ G₁ = Quotient.functor (S.linearIdealRel k) ⋙ G₂) :
    G₁ = G₂ :=
  Quotient.lift_unique' _ G₁ G₂ h

/-- Dividing by no morphism changes nothing: `~_∅` is equality. -/
theorem linearIdealRel_bot_iff {X Y : C} (f g : X ⟶ Y) :
    (⊥ : MorphismProperty C).linearIdealRel k f g ↔ f = g :=
  ⟨fun h => h _ isLinearCongruence_eq fun _ _ _ hs => hs.elim,
    fun h => h ▸ (MorphismProperty.linearIdealRel_congruence k ⊥).equivalence.refl f⟩

/-- Dividing by all morphisms identifies all parallel morphisms. -/
theorem linearIdealRel_top {X Y : C} (f g : X ⟶ Y) :
    (⊤ : MorphismProperty C).linearIdealRel k f g :=
  fun _ hr hS => hr.equivalence.trans (hS f trivial) (hr.equivalence.symm (hS g trivial))

/-- In the quotient by no morphism a morphism becomes zero only if it is zero: the quotient
functor `A ⥤ A/∅` kills nothing. -/
theorem functor_map_eq_zero_bot_iff {X Y : C} (f : X ⟶ Y) :
    (Quotient.functor ((⊥ : MorphismProperty C).linearIdealRel k)).map f = 0 ↔ f = 0 := by
  rw [← (Quotient.functor ((⊥ : MorphismProperty C).linearIdealRel k)).map_zero,
    Quotient.functor_map_eq_iff, linearIdealRel_bot_iff]

/-- In the quotient of the one-object category of `ℚ` by no morphism the image of `1` is not the
zero morphism. -/
theorem functor_map_one_ne_zero_bot :
    (Quotient.functor ((⊥ : MorphismProperty (SingleObj ℚ)).linearIdealRel ℚ)).map
      (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) (1 : ℚ) ≠ 0 := fun h =>
  one_ne_zero ((functor_map_eq_zero_bot_iff (k := ℚ) (C := SingleObj ℚ)
    (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) (1 : ℚ)).1 h)

end LinearQuotient

/-! ### The quotient of a commutative ring by a set of elements -/

section Ring

variable {R : Type} [CommRing R]

/-- The morphisms of the one-object category of `R` that lie in a set `T` of elements of `R`. -/
def ofSet (T : Set R) : MorphismProperty (SingleObj R) := fun _ _ s => (show R from s) ∈ T

/-- The relation on the one-object category of `R` given by an ideal: `f ~ g` when `f - g ∈ I`. -/
def idealRel (I : Ideal R) : HomRel (SingleObj R) := fun _ _ f g => (show R from f - g) ∈ I

/-- The relation of an ideal is a linear congruence. -/
theorem isLinearCongruence_idealRel (I : Ideal R) : HomRel.IsLinearCongruence R (idealRel I) where
  equivalence :=
    { refl := fun f => by
        show (show R from f) - f ∈ I
        rw [sub_self]; exact I.zero_mem
      symm := fun {f g} h => by
        show (show R from g) - f ∈ I
        rw [← neg_sub]; exact I.neg_mem h
      trans := fun {f g h} h1 h2 => by
        show (show R from f) - h ∈ I
        rw [← sub_add_sub_cancel _ (show R from g)]; exact I.add_mem h1 h2 }
  comp_left f g g' h := by
    show (show R from g) * f - g' * f ∈ I
    rw [← sub_mul]; exact I.mul_mem_right _ h
  comp_right {_ _ _ f f'} g h := by
    show (show R from g) * f - g * f' ∈ I
    rw [← mul_sub]; exact I.mul_mem_left _ h
  add _ _ f₁ f₂ g₁ g₂ h₁ h₂ := by
    show (show R from f₁) + g₁ - (f₂ + g₂) ∈ I
    rw [add_sub_add_comm]; exact I.add_mem h₁ h₂
  smul a _ _ f₁ f₂ h := by
    show a • (show R from f₁) - a • f₂ ∈ I
    rw [← smul_sub]; exact I.smul_mem a h

/-- The quotient of the one-object category of a commutative ring `R` by a set `T` of elements
is the one-object category of `R ⧸ (T)`: two elements are related if and only if their difference
lies in the ideal generated by `T`. -/
theorem linearIdealRel_ofSet_iff (T : Set R) (a b : R) :
    (ofSet T).linearIdealRel R (X := SingleObj.star R) (Y := SingleObj.star R) a b ↔
      a - b ∈ Ideal.span T := by
  constructor
  · intro h
    exact h (idealRel (Ideal.span T)) (isLinearCongruence_idealRel _) fun _ _ s hs => by
      show (show R from s) - 0 ∈ Ideal.span T
      rw [sub_zero]; exact Ideal.subset_span hs
  · intro h
    have hr := isLinearCongruence_linearIdealRel (k := R) (ofSet T)
    have key : ∀ x ∈ Ideal.span T,
        (ofSet T).linearIdealRel R (X := SingleObj.star R) (Y := SingleObj.star R) x 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact fun r _ hS => hS x hx
      | zero => exact hr.equivalence.refl _
      | add x y _ _ hx hy => simpa using hr.add _ _ _ _ hx hy
      | smul c x _ hx =>
        have h1 : (ofSet T).linearIdealRel R (X := SingleObj.star R) (Y := SingleObj.star R)
            (c * x : R) (c * 0 : R) := hr.comp_right (Z := SingleObj.star R) c hx
        rwa [mul_zero] at h1
    exact (rel_iff_sub_rel_zero hr _ _).2 (key _ h)

/-- In `ℤ` divided by `6`, the elements `7` and `1` are identified and `7` and `2` are not. -/
theorem linearIdealRel_six :
    (ofSet ({6} : Set ℤ)).linearIdealRel ℤ (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ)
        (7 : ℤ) (1 : ℤ) ∧
      ¬ (ofSet ({6} : Set ℤ)).linearIdealRel ℤ (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ)
        (7 : ℤ) (2 : ℤ) := by
  rw [linearIdealRel_ofSet_iff, linearIdealRel_ofSet_iff, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  decide

/-- In the quotient of the one-object category of `R` by a set `T` of elements the class of an
element is zero exactly when the element lies in the ideal generated by `T`. -/
theorem functor_map_ofSet_eq_zero_iff (T : Set R) (a : R) :
    (Quotient.functor ((ofSet T).linearIdealRel R)).map (X := SingleObj.star R)
      (Y := SingleObj.star R) a = 0 ↔ a ∈ Ideal.span T := by
  rw [functor_map_eq_zero_iff]
  have h := linearIdealRel_ofSet_iff T a 0
  rwa [sub_zero] at h

/-- The homomorphism of `R`-algebras from `R` to the endomorphisms of the object of the quotient
of the one-object category of `R` by `T`, given by the quotient functor. -/
noncomputable def toEnd (T : Set R) :
    R →ₐ[R] End ((Quotient.functor ((ofSet T).linearIdealRel R)).obj (SingleObj.star R)) where
  toFun a := (Quotient.functor ((ofSet T).linearIdealRel R)).map (X := SingleObj.star R)
    (Y := SingleObj.star R) a
  map_one' := (Quotient.functor ((ofSet T).linearIdealRel R)).map_id _
  map_mul' a b := (Quotient.functor ((ofSet T).linearIdealRel R)).map_comp
    (X := SingleObj.star R) (Y := SingleObj.star R) (Z := SingleObj.star R) b a
  map_zero' := (Quotient.functor ((ofSet T).linearIdealRel R)).map_zero _ _
  map_add' _ _ := (Quotient.functor ((ofSet T).linearIdealRel R)).map_add
  commutes' a := by
    have h := (Quotient.functor ((ofSet T).linearIdealRel R)).map_smul (R := R) a
      (𝟙 (SingleObj.star R))
    rw [Functor.map_id] at h
    rw [Algebra.algebraMap_eq_smul_one]
    exact h

/-- The quotient of the one-object category of a commutative ring `R` by a set `T` of elements is
the one-object category of `R ⧸ (T)`, with its `R`-linear structure: the endomorphisms of an object
of the quotient form the `R`-algebra `R ⧸ (T)`. -/
theorem nonempty_end_algEquiv_quotient_span (T : Set R) (X : (ofSet T).LinearQuotient R) :
    Nonempty (End X ≃ₐ[R] R ⧸ Ideal.span T) := by
  obtain ⟨⟨⟩⟩ := X
  have hsurj : Function.Surjective (toEnd T) :=
    (Quotient.functor ((ofSet T).linearIdealRel R)).map_surjective
  have hker : RingHom.ker (toEnd T) = Ideal.span T :=
    Ideal.ext fun a => (RingHom.mem_ker (f := toEnd T)).trans (functor_map_ofSet_eq_zero_iff T a)
  exact ⟨((Ideal.quotientEquivAlgOfEq R hker).symm.trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)).symm⟩

/-- A value: dividing the one-object category of `ℤ` by the morphism `6` leaves exactly six
endomorphisms of the object. -/
theorem card_end_six (X : (ofSet ({6} : Set ℤ)).LinearQuotient ℤ) : Nat.card (End X) = 6 := by
  obtain ⟨e⟩ := nonempty_end_algEquiv_quotient_span ({6} : Set ℤ) X
  rw [Nat.card_congr ((EquivLike.toEquiv e).trans (Int.quotientSpanEquivZMod 6).toEquiv)]
  exact Nat.card_zmod 6

/-- In `ℤ` divided by `6` the classes of `2` and `3` are not zero, but their composite is: the
quotient is `ℤ ⧸ 6`, not a quotient by less or by more. -/
theorem functor_map_two_comp_three :
    (Quotient.functor ((ofSet ({6} : Set ℤ)).linearIdealRel ℤ)).map (X := SingleObj.star ℤ)
        (Y := SingleObj.star ℤ) (2 : ℤ) ≠ 0 ∧
      (Quotient.functor ((ofSet ({6} : Set ℤ)).linearIdealRel ℤ)).map (X := SingleObj.star ℤ)
        (Y := SingleObj.star ℤ) (3 : ℤ) ≠ 0 ∧
      (Quotient.functor ((ofSet ({6} : Set ℤ)).linearIdealRel ℤ)).map (X := SingleObj.star ℤ)
          (Y := SingleObj.star ℤ) (2 : ℤ) ≫
        (Quotient.functor ((ofSet ({6} : Set ℤ)).linearIdealRel ℤ)).map (X := SingleObj.star ℤ)
          (Y := SingleObj.star ℤ) (3 : ℤ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Ne, functor_map_ofSet_eq_zero_iff, Ideal.mem_span_singleton]
    decide
  · rw [Ne, functor_map_ofSet_eq_zero_iff, Ideal.mem_span_singleton]
    decide
  · rw [← Functor.map_comp]
    exact (functor_map_ofSet_eq_zero_iff ({6} : Set ℤ) ((3 : ℤ) * 2)).2
      (Ideal.mem_span_singleton.2 (by decide))

end Ring

end CategoryTheory.LinearQuotientSanity
