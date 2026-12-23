/-
Dimensions and double-braiding traces read on a factor of a multifusion category.
-/
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.ImageMultiplicity
import Canon.Lemmas.TensorCat.UnitFactor.Splitting
import Canon.TensorCat.ModularFactor

/-!
# Scalars on a factor

Let `C` be a braided multifusion category over an algebraically closed field with an automorphism
`θ` of the identity functor, and `s` a factor of its unit object.

* `FactorScalars.arrow_comp`, `scalar_add`, `scalar_smul`, `scalar_comp`: the scalar on `s` is an
  algebra map from the endomorphisms of the unit object.
* `FactorScalars.scalar_ribbonTrace_eq_zero`: traces on objects annihilated by `s` vanish on `s`.
* `FactorScalars.scalar_trace_app_eq_sum`: traces of natural endomorphisms are additive over the
  classes of simple objects.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat

namespace BordismPresentation

namespace FactorScalars

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultifusion k C]

omit [IsAlgClosed k] in
include k in
/-- The unit object of a multifusion category is a direct sum of finitely many simple objects. -/
theorem unit_bicone : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
    (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt) :=
  exists_bicone_simple k _

/-- An endomorphism of the unit object acts on every factor by its scalar. -/
theorem arrow_comp (s : UnitFactor C) (f : End (𝟙_ C)) :
    s.subobject.arrow ≫ f = s.scalar k f • s.subobject.arrow := by
  have := IsLocallyFinite.hasKernels k C
  have := s.simple
  obtain ⟨r, hr⟩ := UnitFactor.exists_arrow_comp_eq_id (unit_bicone k) s
  obtain ⟨a, ha⟩ := exists_smul_id_eq
    (IsLocallyFinite.bijective_algebraMap_end k (s.subobject : C)) (s.subobject.arrow ≫ f ≫ r)
  have h : s.subobject.arrow ≫ f = a • s.subobject.arrow := by
    calc s.subobject.arrow ≫ f
        = (s.subobject.arrow ≫ r) ≫ s.subobject.arrow ≫ f := by rw [hr, Category.id_comp]
      _ = s.subobject.arrow ≫ f ≫ r ≫ s.subobject.arrow := by
          rw [Category.assoc, ← Category.assoc r, MonoidBimodules.unit_end_comm _ f]
      _ = _ := by
          rw [← Category.assoc f, ← Category.assoc, ← ha, Linear.smul_comp, Category.id_comp]
  rw [s.scalar_eq k h, h]

/-- The scalar on a factor is additive. -/
theorem scalar_add (s : UnitFactor C) (f g : End (𝟙_ C)) :
    s.scalar k (f + g) = s.scalar k f + s.scalar k g :=
  s.scalar_eq k (by rw [Preadditive.comp_add, arrow_comp k s f, arrow_comp k s g, add_smul])

/-- The scalar on a factor is homogeneous. -/
theorem scalar_smul (s : UnitFactor C) (a : k) (f : End (𝟙_ C)) :
    s.scalar k (a • f) = a * s.scalar k f :=
  s.scalar_eq k (by rw [Linear.comp_smul, arrow_comp k s f, smul_smul])

/-- The scalar on a factor is multiplicative. -/
theorem scalar_comp (s : UnitFactor C) (f g : 𝟙_ C ⟶ 𝟙_ C) :
    s.scalar k (f ≫ g) = s.scalar k f * s.scalar k g :=
  s.scalar_eq k (by
    rw [← Category.assoc, arrow_comp k s f, Linear.smul_comp, arrow_comp k s g, smul_smul])

omit [IsAlgClosed k] in
include k in
/-- A morphism from a factor to an object that it annihilates is zero. -/
theorem eq_zero_of_isZero_tensor (s : UnitFactor C) {Z : C}
    (hZ : IsZero ((s.subobject : C) ⊗ Z)) (g : (s.subobject : C) ⟶ Z) : g = 0 := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := s.simple
  have := UnitFactor.isIso_arrow_whiskerRight_comp_leftUnitor (unit_bicone k) s (s.subobject : C)
    ((UnitFactor.nonempty_tensor_iso_iff_not_isZero (unit_bicone k) s _).1
      (UnitFactor.nonempty_tensor_self_iso (unit_bicone k) s))
  have key : (s.subobject.arrow ▷ (s.subobject : C) ≫ (λ_ _).hom) ≫ g =
      (s.subobject : C) ◁ g ≫ s.subobject.arrow ▷ Z ≫ (λ_ Z).hom := by
    rw [Category.assoc, ← leftUnitor_naturality, whisker_exchange_assoc]
  rw [hZ.eq_of_tgt ((s.subobject : C) ◁ g) 0, zero_comp] at key
  exact (cancel_epi (s.subobject.arrow ▷ (s.subobject : C) ≫ (λ_ _).hom)).1
    (key.trans comp_zero.symm)

omit [IsAlgClosed k] in
include k in
/-- A factor preserves a class of simple objects unless it annihilates it. -/
theorem isZero_tensor_of_not_mem (s : UnitFactor C) {i : SimpleClass C} (hi : i ∉ s.simples) :
    IsZero ((s.subobject : C) ⊗ i.out) := by
  have := IsLocallyFinite.hasKernels k C
  by_contra h
  exact hi ((UnitFactor.nonempty_tensor_iso_iff_not_isZero (unit_bicone k) s i.out).2 h)

variable [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

omit [IsAlgClosed k] in
/-- The trace of an endomorphism of an object that a factor annihilates vanishes on the factor. -/
theorem scalar_ribbonTrace_eq_zero (s : UnitFactor C) {X : C}
    (hX : IsZero ((s.subobject : C) ⊗ X)) (f : X ⟶ X) : s.scalar k (ribbonTrace θ f) = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  refine s.scalar_eq k ?_
  have h0 : s.subobject.arrow ≫ η_ X (Xᘁ : C) = 0 := eq_zero_of_isZero_tensor k s
    ((isZero_tensorObj_of_isZero_left hX (Xᘁ : C)).of_iso (α_ _ _ _).symm) _
  rw [ribbonTrace_eq_braiding_comp_evaluation, ← Category.assoc, h0, zero_comp, zero_smul]

variable [Fintype (SimpleClass C)]

/-- The scalar on a factor of the trace of a natural endomorphism of an additive endofunctor is
additive over the classes of simple objects. -/
theorem scalar_trace_app_eq_sum (s : UnitFactor C) (F : C ⥤ C) [F.Additive] (m : F ⟶ F) (A : C) :
    s.scalar k (ribbonTrace θ (m.app A)) =
      ∑ w : SimpleClass C,
        (finrank k (w.out ⟶ A) : k) * s.scalar k (ribbonTrace θ (m.app w.out)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have h := cyclic_id_eq_sum_simpleClass k
    (fun (A : C) (f : A ⟶ A) => s.scalar k (ribbonTrace θ (m.app A ≫ F.map f)))
    (fun A => by rw [F.map_zero, comp_zero, ribbonTrace_zero, s.scalar_zero k])
    (fun A f g => by rw [F.map_add, Preadditive.comp_add, ribbonTrace_add, scalar_add k s])
    (fun A B f g => by
      rw [F.map_comp, ← Category.assoc, ribbonTrace_comm, ← Category.assoc, m.naturality g,
        Category.assoc, ← F.map_comp])
    A
  simp only [F.map_id, Category.comp_id, nsmul_eq_mul] at h
  exact h

/-- The dimension on a factor is additive over the classes of simple objects. -/
theorem scalar_ribbonDim_eq_sum (s : UnitFactor C) (A : C) :
    s.scalar k (ribbonDim θ A) =
      ∑ w : SimpleClass C, (finrank k (w.out ⟶ A) : k) * s.scalar k (ribbonDim θ w.out) :=
  scalar_trace_app_eq_sum k θ s (𝟭 C) (𝟙 (𝟭 C)) A

/-- The trace of the double braiding on a factor is additive in the second object. -/
theorem scalar_sPairing_eq_sum (s : UnitFactor C) (V A : C) :
    s.scalar k (sPairing θ V A) =
      ∑ w : SimpleClass C, (finrank k (w.out ⟶ A) : k) * s.scalar k (sPairing θ V w.out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact scalar_trace_app_eq_sum k θ s (tensorLeft V)
    { app := fun A => (β_ V A).hom ≫ (β_ A V).hom
      naturality := fun A B f => by simp } A

/-- The trace of the twist on a factor is additive over the classes of simple objects. -/
theorem scalar_trace_twist_eq_sum (s : UnitFactor C) (A : C) :
    s.scalar k (ribbonTrace θ (θ.hom.app A)) =
      ∑ w : SimpleClass C,
        (finrank k (w.out ⟶ A) : k) *
          (twistScalar k θ w.out * s.scalar k (ribbonDim θ w.out)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [scalar_trace_app_eq_sum k θ s (𝟭 C) θ.hom A]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_lhs => rw [← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k w.out)]
  congr 1
  rw [ribbonTrace_smul, scalar_smul k s]
  rfl

end FactorScalars

end BordismPresentation
