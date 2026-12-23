/-
Classes of objects closed under retracts of finite direct sums.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.HomCategory
import Canon.Lemmas.Bicategory.Presemisimple.EndSimple
import Canon.Lemmas.CategoryTheory.SumRetract
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory

/-!
# Retracts of finite direct sums

`CategoryTheory.IsSumRetractOf P X` says that `X` is a retract of a finite sum, in the sense of
`CategoryTheory.IsSumRetract`, of objects with the property `P`.  The objects of a finite semisimple category with a
property that is closed under this operation form a finite semisimple category, with the same
simple objects.

## Main results

* `CategoryTheory.isFiniteSemisimpleCategory_fullSubcategory_of_sumRetract`
* `CategoryTheory.simple_fullSubcategory_iff_of_sumRetract`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `X` is a retract of a finite sum of objects with the property `P`. -/
abbrev IsSumRetractOf (P : ObjectProperty C) (X : C) : Prop :=
  IsSumRetract (Subtype.val : {A : C // P A} → C) X

namespace IsSumRetractOf

variable {P : ObjectProperty C} {X : C}

/-- A finite family of summands with the property. -/
theorem mk {J : Type} [Fintype J] (A : J → C) (π : ∀ j, X ⟶ A j) (ι : ∀ j, A j ⟶ X)
    (h : ∀ j, P (A j)) (hsum : ∑ j, π j ≫ ι j = 𝟙 X) : IsSumRetractOf P X :=
  ⟨J, inferInstance, fun j => ⟨A j, h j⟩, π, ι, hsum⟩

/-- The summands, indexed by an initial segment of the natural numbers. -/
theorem exists_fin (h : IsSumRetractOf P X) :
    ∃ (n : ℕ) (A : Fin n → C) (π : ∀ i, X ⟶ A i) (ι : ∀ i, A i ⟶ X),
      (∀ i, P (A i)) ∧ ∑ i, π i ≫ ι i = 𝟙 X := by
  obtain ⟨τ, _, σ, u, v, hsum⟩ := h
  let e := (Fintype.equivFin τ).symm
  exact ⟨_, fun i => (σ (e i)).1, fun i => u (e i), fun i => v (e i), fun i => (σ (e i)).2,
    (Equiv.sum_comp e fun t => u t ≫ v t).trans hsum⟩

/-- A finite family of summands, only those with a non-zero contribution needing the property. -/
theorem mk_of_ne_zero {J : Type} [Fintype J] (A : J → C) (π : ∀ j, X ⟶ A j) (ι : ∀ j, A j ⟶ X)
    (h : ∀ j, π j ≫ ι j ≠ 0 → P (A j)) (hsum : ∑ j, π j ≫ ι j = 𝟙 X) : IsSumRetractOf P X := by
  classical
  refine mk (fun j : {j : J // π j ≫ ι j ≠ 0} => A j.1) (fun j => π j.1) (fun j => ι j.1)
    (fun j => h _ j.2) ?_
  rw [← hsum, ← Finset.sum_filter_ne_zero (s := Finset.univ) (f := fun j => π j ≫ ι j)]
  exact (Finset.sum_subtype _ (fun j => by simp) fun j => π j ≫ ι j).symm

/-- A zero object is a retract of the empty sum. -/
theorem of_isZero (h : IsZero X) : IsSumRetractOf P X :=
  mk (J := Fin 0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (h.eq_of_src _ _)

/-- A retract of an object with the property. -/
theorem of_retract {A : C} (hA : P A) (s : X ⟶ A) (t : A ⟶ X) (h : s ≫ t = 𝟙 X) :
    IsSumRetractOf P X :=
  mk (J := Fin 1) (fun _ => A) (fun _ => s) (fun _ => t) (fun _ => hA) (by simpa using h)

/-- A retract of a finite sum of zero objects is zero. -/
theorem isZero (h : IsSumRetractOf (fun A => IsZero A) X) : IsZero X := by
  obtain ⟨n, A, π, ι, hA, hsum⟩ := h.exists_fin
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← hsum]
  exact Finset.sum_eq_zero fun i _ => by rw [(hA i).eq_of_src (ι i) 0, comp_zero]

/-- An additive functor preserves retracts of finite sums. -/
theorem map {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {Q : ObjectProperty D} (hF : ∀ A, P A → Q (F.obj A)) (h : IsSumRetractOf P X) :
    IsSumRetractOf Q (F.obj X) := by
  obtain ⟨n, A, π, ι, hA, hsum⟩ := h.exists_fin
  refine mk (fun i => F.obj (A i)) (fun i => F.map (π i)) (fun i => F.map (ι i))
    (fun i => hF _ (hA i)) ?_
  rw [← F.map_id, ← hsum, F.map_sum]
  simp only [F.map_comp]

end IsSumRetractOf

section Regular

variable (k : Type w) [Field k] [Linear k C]

/-- In a linear category with regular morphisms a non-zero object with scalar endomorphisms is
simple. -/
theorem simple_of_regular_of_scalar
    (hreg : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f) {X : C} (h0 : 𝟙 X ≠ 0)
    (hs : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) : Simple X := by
  refine ⟨fun {Y} f _ => ⟨fun _ hf => h0 ?_, fun hf => ?_⟩⟩
  · rw [← IsIso.inv_hom_id f]
    exact (congrArg (inv f ≫ ·) hf).trans comp_zero
  obtain ⟨g, hg⟩ := hreg f
  have hfg : f ≫ g = 𝟙 Y := (cancel_mono f).1 (by rw [Category.assoc, hg, Category.id_comp])
  obtain ⟨c, hc⟩ := hs (g ≫ f)
  rw [hc, Linear.comp_smul, Category.comp_id] at hg
  obtain rfl : c = 1 := by
    by_contra hc1
    have : (c - 1) • f = 0 := by rw [sub_smul, hg, one_smul, sub_self]
    exact hf ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc1))
  exact ⟨g, hfg, by rw [hc, one_smul]⟩

/-- In a finite semisimple category over an algebraically closed field the simple objects are
the non-zero objects with scalar endomorphisms. -/
theorem simple_iff_scalar [IsAlgClosed k] [IsFiniteSemisimpleCategory C k] (X : C) :
    Simple X ↔ 𝟙 X ≠ 0 ∧ ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := by
  refine ⟨fun h => ⟨id_nonzero X, fun f => ?_⟩, fun h => simple_of_regular_of_scalar k
    (fun f => IsFiniteSemisimpleCategory.exists_regular k f) h.1 h.2⟩
  have := (FinSemisimpleLinCat.linearIsFiniteSemisimple_of_isFiniteSemisimpleCategory
    (k := k) C).1.toIsPresemisimple
  have : Module.Finite k (End X) :=
    IsFiniteSemisimpleCategory.finiteDimensional_hom (k := k) X X
  obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k X).surjective f
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

variable (K : ObjectProperty C) (hK : ∀ X, IsSumRetractOf K X → K X)

include hK in
/-- The objects of a finite semisimple category with a property closed under retracts of finite
sums form a finite semisimple category. -/
theorem isFiniteSemisimpleCategory_fullSubcategory_of_sumRetract [IsAlgClosed k]
    [IsFiniteSemisimpleCategory C k] : IsFiniteSemisimpleCategory K.FullSubcategory k := by
  have : HasFiniteBiproducts K.FullSubcategory := ⟨fun n => ⟨fun F => HasBiproduct.mk
    ⟨{  pt := ⟨⨁ fun j => (F j).obj, hK _ (IsSumRetractOf.mk (fun j => (F j).obj)
          (biproduct.π _) (biproduct.ι _) (fun j => (F j).property) biproduct.total)⟩
        π := fun j => ObjectProperty.homMk (biproduct.π _ j)
        ι := fun j => ObjectProperty.homMk (biproduct.ι (fun j => (F j).obj) j)
        ι_π := fun j j' => by
          by_cases h : j = j'
          · subst h
            rw [dif_pos rfl]
            exact ObjectProperty.hom_ext K (biproduct.ι_π_self _ _)
          · rw [dif_neg h]
            exact ObjectProperty.hom_ext K (biproduct.ι_π_ne _ h) },
      isBilimitOfTotal _ (ObjectProperty.hom_ext K
        ((SemisimpleAbelian.fullSubcategory_sum_hom K _ _).trans biproduct.total))⟩⟩⟩
  have : IsIdempotentComplete K.FullSubcategory := ⟨fun X e he => by
    obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X.obj e.hom
      (congrArg (fun t : X ⟶ X => t.hom) he)
    exact ⟨⟨Z, hK _ (IsSumRetractOf.of_retract X.property i p hip)⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk p, ObjectProperty.hom_ext K hip, ObjectProperty.hom_ext K hpi⟩⟩
  obtain ⟨I, _, Y, -, -, -, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  refine isFiniteSemisimpleCategory_of_regular k (fun {A B} f => ?_) (fun A B => ?_)
    (fun j : {j : I // K (Y j)} => (⟨Y j.1, j.2⟩ : K.FullSubcategory)) fun A hA => ?_
  · obtain ⟨g, hg⟩ := IsFiniteSemisimpleCategory.exists_regular (C := C) k f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext K hg⟩
  · exact SemisimpleAbelian.finite_hom_fullSubcategory k K A B
      (IsFiniteSemisimpleCategory.finiteDimensional_hom _ _)
  · obtain ⟨d⟩ := hd A.obj
    obtain ⟨a, ha⟩ : ∃ a, d.ι a ≠ 0 := by
      by_contra! h
      refine hA (ObjectProperty.hom_ext K ?_)
      exact d.total.symm.trans (Finset.sum_eq_zero fun a _ => by rw [h, comp_zero])
    exact ⟨⟨d.idx a, hK _ (IsSumRetractOf.of_retract A.property _ _ (d.ι_π a))⟩,
      ObjectProperty.homMk (d.ι a), fun h => ha (congrArg InducedCategory.Hom.hom h)⟩

include hK in
/-- A property closed under retracts of finite sums does not change which objects are simple. -/
theorem simple_fullSubcategory_iff_of_sumRetract [IsAlgClosed k]
    [IsFiniteSemisimpleCategory C k] (X : K.FullSubcategory) : Simple X ↔ Simple X.obj := by
  have := isFiniteSemisimpleCategory_fullSubcategory_of_sumRetract k K hK
  rw [simple_iff_scalar k, simple_iff_scalar k]
  refine and_congr (not_congr ⟨fun h => congrArg InducedCategory.Hom.hom h,
    fun h => ObjectProperty.hom_ext K h⟩) ⟨fun h f => ?_, fun h f => ?_⟩
  · obtain ⟨c, hc⟩ := h (ObjectProperty.homMk f)
    exact ⟨c, congrArg InducedCategory.Hom.hom hc⟩
  · obtain ⟨c, hc⟩ := h f.hom
    exact ⟨c, ObjectProperty.hom_ext K hc⟩

end Regular

end CategoryTheory
