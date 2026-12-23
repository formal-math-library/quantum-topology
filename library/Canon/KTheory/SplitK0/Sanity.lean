import Canon.KTheory.SplitK0
import Canon.Lemmas.KTheory.AdditiveCategory

/-!
# Tests for the split Grothendieck group

The defining relation and its first consequences, the universal property, the description
of equality of classes by stable isomorphism, the comparison with the group completion of
the monoid of isomorphism classes, and two computations: the split
Grothendieck group of finite-dimensional rational vector spaces is `ℤ` by the dimension,
and the split Grothendieck group of all rational vector spaces is trivial.
-/

namespace KTheory.SplitK0.Sanity

universe v u u'

open CategoryTheory CategoryTheory.Limits ZeroObject Module

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
  hasFiniteBiproducts_fgModuleCat

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The defining relation: an isomorphism `X ≅ Y ⊞ Z` gives `[X] = [Y] + [Z]`. -/
theorem of_eq_add_of_iso {X Y Z : C} (e : X ≅ Y ⊞ Z) :
    (of X : SplitK0 C) = of Y + of Z :=
  (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure ⟨X, Y, Z, ⟨e⟩, rfl⟩)

/-- The class of a biproduct is the sum of the classes. -/
theorem of_biprod (X Y : C) : (of (X ⊞ Y) : SplitK0 C) = of X + of Y :=
  of_eq_add_of_iso (Iso.refl _)

/-- The class of a zero object is zero. -/
theorem of_isZero {X : C} (h : IsZero X) : (of X : SplitK0 C) = 0 := by
  have := of_eq_add_of_iso (isoBiprodZero (X := X) h)
  simpa using this

/-- Isomorphic objects have the same class. -/
theorem of_iso {X Y : C} (e : X ≅ Y) : (of X : SplitK0 C) = of Y := by
  have h0 : IsZero (0 : C) := isZero_zero C
  have := of_eq_add_of_iso (e ≪≫ isoBiprodZero h0)
  rwa [of_isZero h0, add_zero] at this

/-- Every element of the group is a difference of two classes. -/
theorem exists_of_sub_of (x : SplitK0 C) : ∃ X Y : C, x = of X - of Y := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, 0, (sub_self _).symm⟩
    | of X => exact ⟨X, 0, by
        rw [of_isZero (isZero_zero C), sub_zero]
        rfl⟩
    | neg X _ => exact ⟨0, X, by
        rw [of_isZero (isZero_zero C), zero_sub]
        rfl⟩
    | add x y hx hy =>
      obtain ⟨X, Y, hX⟩ := hx
      obtain ⟨X', Y', hY⟩ := hy
      refine ⟨X ⊞ X', Y ⊞ Y', ?_⟩
      rw [of_biprod, of_biprod, add_sub_add_comm, ← hX, ← hY]
      rfl

/-- The classes are the images of the generators: the map from the free abelian group on the
objects that sends each object to its class is the quotient map. So a formal combination of
objects with integral coefficients has the combination of the classes as its image. -/
theorem lift_of_eq_mk' :
    FreeAbelianGroup.lift (of : C → SplitK0 C) = QuotientAddGroup.mk' (splitRelations C) :=
  FreeAbelianGroup.lift_ext _ _ fun X => FreeAbelianGroup.lift_apply_of _ X

/-- An additive invariant of objects with values in an abelian group factors through the
classes. -/
theorem exists_lift {G : Type u'} [AddCommGroup G] (d : C → G)
    (hd : ∀ X Y Z : C, Nonempty (X ≅ Y ⊞ Z) → d X = d Y + d Z) :
    ∃ f : SplitK0 C →+ G, ∀ X : C, f (of X) = d X :=
  ⟨QuotientAddGroup.lift (splitRelations C) (FreeAbelianGroup.lift d)
    ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨X, Y, Z, h, rfl⟩
      simp [hd X Y Z h])), fun X => FreeAbelianGroup.lift_apply_of d X⟩

/-- The universal property: an additive invariant of objects with values in an abelian group
factors through the classes by exactly one homomorphism. -/
theorem existsUnique_lift {G : Type u'} [AddCommGroup G] (d : C → G)
    (hd : ∀ X Y Z : C, Nonempty (X ≅ Y ⊞ Z) → d X = d Y + d Z) :
    ∃! f : SplitK0 C →+ G, ∀ X : C, f (of X) = d X := by
  obtain ⟨f, hf⟩ := exists_lift d hd
  refine ⟨f, hf, fun g hg => ?_⟩
  ext x
  obtain ⟨X, Y, rfl⟩ := exists_of_sub_of x
  rw [map_sub, map_sub, hg X, hg Y, hf X, hf Y]

/-- Two objects have the same class exactly when they become isomorphic after adding a common
summand. -/
theorem of_eq_of_iff {X Y : C} :
    (of X : SplitK0 C) = of Y ↔ ∃ Z : C, Nonempty (X ⊞ Z ≅ Y ⊞ Z) := by
  constructor
  · intro h
    let _ := isoClassAddCommMonoid (C := C)
    obtain ⟨f, hf⟩ := exists_lift (fun X : C => Algebra.GrothendieckAddGroup.of
      (Quotient.mk (isIsomorphicSetoid C) X)) (fun X Y Z ⟨e⟩ => isoClass_of_eq_add e)
    have h' := congrArg f h
    rw [hf, hf] at h'
    exact isoClass_of_eq_iff.1 h'
  · rintro ⟨Z, ⟨e⟩⟩
    have := of_iso e
    rw [of_biprod, of_biprod] at this
    exact add_right_cancel this

/-- The split Grothendieck group is the group completion, in the sense of Mathlib's
`Algebra.GrothendieckAddGroup`, of the monoid of isomorphism classes of objects under the
biproduct; the class of an object corresponds to its isomorphism class. -/
theorem exists_addEquiv_grothendieckAddGroup :
    letI := isoClassAddCommMonoid (C := C)
    ∃ e : SplitK0 C ≃+ Algebra.GrothendieckAddGroup (Quotient (isIsomorphicSetoid C)),
      ∀ X : C, e (of X) =
        Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) X) := by
  let _ := isoClassAddCommMonoid (C := C)
  obtain ⟨f, hf⟩ := exists_lift (fun X : C => Algebra.GrothendieckAddGroup.of
    (Quotient.mk (isIsomorphicSetoid C) X)) (fun X Y Z ⟨e⟩ => isoClass_of_eq_add e)
  let m : Quotient (isIsomorphicSetoid C) →+ SplitK0 C :=
    { toFun := Quotient.lift (fun X => (of X : SplitK0 C)) (fun X Y ⟨e⟩ => of_iso e)
      map_zero' := of_isZero (isZero_zero C)
      map_add' := by
        rintro ⟨X⟩ ⟨Y⟩
        exact of_biprod X Y }
  let g := Algebra.GrothendieckAddGroup.lift m
  have hgm : g.comp Algebra.GrothendieckAddGroup.of = m :=
    Algebra.GrothendieckAddGroup.lift.symm_apply_apply m
  have hgf : g.comp f = AddMonoidHom.id (SplitK0 C) := by
    ext x
    obtain ⟨X, Y, rfl⟩ := exists_of_sub_of x
    have key : ∀ Z : C, g (f (of Z)) = of Z := fun Z => by
      rw [hf]
      exact DFunLike.congr_fun hgm (Quotient.mk (isIsomorphicSetoid C) Z)
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, map_sub, key]
  have hfg : f.comp g = AddMonoidHom.id _ := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    ext ⟨X⟩
    change f (g (Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) X))) =
      Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) X)
    have h1 : g (Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) X)) =
        of X := DFunLike.congr_fun hgm (Quotient.mk (isIsomorphicSetoid C) X)
    rw [h1, hf]
  exact ⟨f.toAddEquiv g hgf hfg, hf⟩

end General

section VectorSpaces

/-- The split Grothendieck group of the finite-dimensional rational vector spaces is `ℤ`: the
dimension induces an isomorphism. -/
theorem exists_equiv_int_fgModuleCat :
    ∃ e : SplitK0 (FGModuleCat.{0} ℚ) ≃+ ℤ,
      ∀ V : FGModuleCat.{0} ℚ, e (of V) = (finrank ℚ V : ℤ) := by
  obtain ⟨f, hf⟩ := exists_lift (fun V : FGModuleCat.{0} ℚ => (finrank ℚ V : ℤ))
    (fun X Y Z ⟨e⟩ => by rw [finrank_eq_add_of_iso_biprod e, Nat.cast_add])
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨X, Y, rfl⟩ := exists_of_sub_of x
    rw [map_sub, hf, hf, sub_eq_zero, Nat.cast_inj] at hx
    obtain ⟨e⟩ := nonempty_iso_of_finrank_eq hx
    rw [of_iso e, sub_self]
  have hsurj : Function.Surjective f := by
    intro n
    refine ⟨n • of (FGModuleCat.of ℚ ℚ), ?_⟩
    rw [map_zsmul, hf]
    change n • ((finrank ℚ ℚ : ℕ) : ℤ) = n
    rw [finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  exact ⟨AddEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- The class of a line is not zero. -/
theorem of_line_ne_zero : (of (FGModuleCat.of ℚ ℚ) : SplitK0 (FGModuleCat.{0} ℚ)) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_equiv_int_fgModuleCat
  intro h
  have h1 := he (FGModuleCat.of ℚ ℚ)
  rw [h, map_zero] at h1
  have h2 : (finrank ℚ (FGModuleCat.of ℚ ℚ) : ℤ) = 1 := by
    change ((finrank ℚ ℚ : ℕ) : ℤ) = 1
    rw [finrank_self, Nat.cast_one]
  omega

/-- Vector spaces of different dimensions have different classes. -/
theorem of_ne_of_finrank_ne {V W : FGModuleCat.{0} ℚ} (h : finrank ℚ V ≠ finrank ℚ W) :
    (of V : SplitK0 (FGModuleCat.{0} ℚ)) ≠ of W := by
  obtain ⟨e, he⟩ := exists_equiv_int_fgModuleCat
  intro hVW
  have := congrArg e hVW
  rw [he, he, Nat.cast_inj] at this
  exact h this

/-- The split Grothendieck group of all rational vector spaces is trivial: a space of
sequences absorbs a summand. -/
theorem eq_zero_moduleCat (x : SplitK0 (ModuleCat.{0} ℚ)) : x = 0 := by
  have key : ∀ V : ModuleCat.{0} ℚ, (of V : SplitK0 (ModuleCat.{0} ℚ)) = 0 := fun V => by
    have h := of_eq_add_of_iso (isoBiprodOfLinearEquivProd
      (X := ModuleCat.of ℚ (ℕ → V)) (Y := V) (Z := ModuleCat.of ℚ (ℕ → V))
      (sequenceEquivProd V))
    exact add_eq_right.1 h.symm
  obtain ⟨X, Y, rfl⟩ := exists_of_sub_of x
  rw [key X, key Y, sub_zero]

end VectorSpaces

end KTheory.SplitK0.Sanity
