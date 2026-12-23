/-
The classes of simple objects under a fully faithful functor, and a braided fusion category
inside its Drinfeld centre.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.Semisimple.Split

/-!
# A braided fusion category inside its Drinfeld centre, on classes of simple objects

Let `k` be an algebraically closed field.

A fully faithful `k`-linear functor `F : C ⥤ D` to a locally finite semisimple category sends
simple objects to simple objects, since it preserves the dimension of the endomorphism spaces.
It therefore induces a map `TensorCat.SimpleClass.mapOfFull k F` on the isomorphism classes of
simple objects, which is injective.  If `F` is monoidal, this map preserves the unit class and
the dual classes, and the fusion multiplicities of the images are
`N_{F a, F b}^w = ∑_{c : F c = w} N_{a b}^c`.

For a braided fusion category `C` whose Drinfeld centre is a fusion category, this applies to
the embedding `TensorCat.DrinfeldCenter.ofBraided C`, `X ↦ (X, c_{X,–})`.

## Main definitions and results

* `CategoryTheory.Semisimple.Decomposition.functorMap`: the image of a direct sum decomposition
  under an additive functor.
* `TensorCat.simple_map_of_full`: a fully faithful linear functor to a locally finite semisimple
  category preserves simple objects.
* `TensorCat.SimpleClass.mapOfFull`, with `mapOfFull_injective`, `mapOfFull_unit`,
  `mapOfFull_dual`, `fusionCoeff_out_mapOfFull`, `finrank_out_hom_map_obj`.
* `TensorCat.DrinfeldCenter.ofBraidedClass`: the map from the classes of simple objects of a
  braided fusion category to those of its Drinfeld centre, with `ofBraidedClass_injective`,
  `ofBraidedClass_unit`, `ofBraidedClass_dual`, `fusionCoeff_out_ofBraidedClass`,
  `fusionCoeff_out_ofBraidedClass_ofBraidedClass`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v v₁ v₂ u u₁ u₂

namespace CategoryTheory.Semisimple.Decomposition

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] {I : Type*} {X : I → C} {Z : C}

/-- The image of a direct sum decomposition under an additive functor. -/
def functorMap (Dec : Decomposition X Z) (F : C ⥤ D) [F.Additive] :
    Decomposition (fun i => F.obj (X i)) (F.obj Z) where
  n := Dec.n
  idx := Dec.idx
  ι j := F.map (Dec.ι j)
  π j := F.map (Dec.π j)
  ι_π j := by rw [← F.map_comp, Dec.ι_π, F.map_id]
  ι_π_ne j j' h := by rw [← F.map_comp, Dec.ι_π_ne j j' h, F.map_zero]
  total := by
    simp_rw [← F.map_comp]
    rw [← F.map_sum, Dec.total, F.map_id]

end CategoryTheory.Semisimple.Decomposition

namespace TensorCat

section FullyFaithful

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

include k in
/-- A fully faithful linear functor to a locally finite semisimple category over an
algebraically closed field sends simple objects to simple objects. -/
theorem simple_map_of_full (X : C) [Simple X] : Simple (F.obj X) := by
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [finrank_hom_map k F X X]
  exact (bijective_algebraMap_end_iff_finrank X).mp (IsLocallyFinite.bijective_algebraMap_end k X)

/-- The map `[X] ↦ [F X]` induced on the classes of simple objects by a fully faithful linear
functor to a locally finite semisimple category over an algebraically closed field. -/
noncomputable def SimpleClass.mapOfFull (a : SimpleClass C) : SimpleClass D :=
  @SimpleClass.mk D _ _ (F.obj a.out) (simple_map_of_full k F a.out)

/-- The chosen representative of the image of a class is isomorphic to the image of the chosen
representative of the class. -/
theorem SimpleClass.nonempty_out_mapOfFull_iso (a : SimpleClass C) :
    Nonempty ((SimpleClass.mapOfFull k F a).out ≅ F.obj a.out) :=
  @SimpleClass.nonempty_out_mk_iso D _ _ (F.obj a.out) (simple_map_of_full k F a.out)

/-- The map induced on the classes of simple objects by a fully faithful functor is
injective. -/
theorem SimpleClass.mapOfFull_injective : Function.Injective (SimpleClass.mapOfFull k F) := by
  intro a b hab
  obtain ⟨ea⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F a
  obtain ⟨eb⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F b
  have e : F.obj a.out ≅ F.obj b.out :=
    ea.symm ≪≫ eqToIso (congrArg SimpleClass.out hab) ≪≫ eb
  exact SimpleClass.eq_of_nonempty_out_iso ⟨F.preimageIso e⟩

/-- The multiplicity of the chosen representative of a class `w` of simple objects of the target
in the image of an object `Y` is the sum of the multiplicities in `Y` of the classes with
image `w`. -/
theorem SimpleClass.finrank_out_hom_map_obj [IsSemisimple C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass D)] (w : SimpleClass D) (Y : C) :
    finrank k (w.out ⟶ F.obj Y) =
      ∑ c : SimpleClass C, finrank k (c.out ⟶ Y) *
        (if SimpleClass.mapOfFull k F c = w then 1 else 0) := by
  classical
  let := IsLocallyFinite.toAbelian k C
  let := IsLocallyFinite.toAbelian k D
  obtain ⟨Dec⟩ := nonempty_decomposition_out k Y
  have hsC : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out :=
    fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have hsD : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out :=
    fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  let Dec' : Decomposition (fun a : SimpleClass D => a.out) (F.obj Y) :=
    (Dec.functorMap F).mapIso (SimpleClass.mapOfFull k F) fun c =>
      (SimpleClass.nonempty_out_mapOfFull_iso k F c).some.symm
  rw [Dec'.finrank_hom SimpleClass.homOrthogonal_out hsD SimpleClass.id_out_ne_zero w,
    Fintype.card_subtype, Finset.card_filter]
  have h := Dec.sum_idx (k := k) SimpleClass.homOrthogonal_out hsC SimpleClass.id_out_ne_zero
    (fun c => if SimpleClass.mapOfFull k F c = w then 1 else 0)
  simp only [smul_eq_mul] at h
  exact h

end FullyFaithful

section Monoidal

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- A fully faithful linear monoidal functor between fusion categories sends the unit class to
the unit class. -/
theorem SimpleClass.mapOfFull_unit [IsFusion k C] [IsFusion k D] :
    SimpleClass.mapOfFull k F (SimpleClass.unit k C) = SimpleClass.unit k D := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
  obtain ⟨f⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F (SimpleClass.unit k C)
  exact SimpleClass.eq_of_nonempty_out_iso
    ⟨f ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ e'.symm⟩

/-- A fully faithful linear monoidal functor between multifusion categories commutes with the
passage to the dual class. -/
theorem SimpleClass.mapOfFull_dual [IsMultifusion k C] [IsMultifusion k D] (a : SimpleClass C) :
    SimpleClass.mapOfFull k F (SimpleClass.dual k a) =
      SimpleClass.dual k (SimpleClass.mapOfFull k F a) := by
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
  let q : ExactPairing (F.obj a.out) (F.obj (SimpleClass.dual k a).out) :=
    Functor.Monoidal.mapExactPairing F _ _
  obtain ⟨ea⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F a
  obtain ⟨ed⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F (SimpleClass.dual k a)
  exact (SimpleClass.dual_eq_of_exactPairing_out k _ _ ⟨exactPairingCongr ea ed⟩).symm

/-- **Fusion multiplicities under a fully faithful functor.** For a fully faithful linear
monoidal functor `F`, the class `w` of simple objects of the target occurs in the product of the
images of the classes `a` and `b` with multiplicity the sum of the `N_{a b}^c` over the classes
`c` with image `w`. -/
theorem SimpleClass.fusionCoeff_out_mapOfFull [IsLocallyFinite k C] [IsSemisimple C]
    [IsLocallyFinite k D] [IsSemisimple D] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass D)] (a b : SimpleClass C) (w : SimpleClass D) :
    fusionCoeff k (SimpleClass.mapOfFull k F a).out (SimpleClass.mapOfFull k F b).out w.out =
      ∑ c : SimpleClass C, fusionCoeff k a.out b.out c.out *
        (if SimpleClass.mapOfFull k F c = w then 1 else 0) := by
  obtain ⟨ea⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F a
  obtain ⟨eb⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F b
  unfold fusionCoeff
  rw [(Linear.homCongr k (Iso.refl w.out)
    ((ea ⊗ᵢ eb) ≪≫ Functor.Monoidal.μIso F a.out b.out)).finrank_eq]
  exact SimpleClass.finrank_out_hom_map_obj k F w (a.out ⊗ b.out)

end Monoidal

namespace DrinfeldCenter

section Embedding

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [IsFusion k C] [IsFusion k (DrinfeldCenter C)]

/-- The map `[X] ↦ [(X, c_{X,–})]` from the classes of simple objects of a braided fusion
category `C` to those of its Drinfeld centre, a fusion category itself, induced by the embedding
`ofBraided C`. -/
noncomputable def ofBraidedClass (a : SimpleClass C) : SimpleClass (DrinfeldCenter C) :=
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  SimpleClass.mapOfFull k (ofBraided C) a

/-- The map from the classes of simple objects of a braided fusion category to those of its
Drinfeld centre is injective. -/
theorem ofBraidedClass_injective :
    Function.Injective (ofBraidedClass k : SimpleClass C → SimpleClass (DrinfeldCenter C)) := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  exact SimpleClass.mapOfFull_injective k (ofBraided C)

/-- The class of the unit object of a braided fusion category is sent to the class of the unit
object of the Drinfeld centre. -/
theorem ofBraidedClass_unit :
    ofBraidedClass k (SimpleClass.unit k C) = SimpleClass.unit k (DrinfeldCenter C) := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  exact SimpleClass.mapOfFull_unit k (ofBraided C)

/-- The map from the classes of simple objects of a braided fusion category to those of its
Drinfeld centre commutes with the passage to the dual class. -/
theorem ofBraidedClass_dual (a : SimpleClass C) :
    ofBraidedClass k (SimpleClass.dual k a) = SimpleClass.dual k (ofBraidedClass k a) := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  exact SimpleClass.mapOfFull_dual k (ofBraided C) a

/-- **The fusion rules of a braided fusion category inside its Drinfeld centre.** The class `w`
of simple objects of the centre occurs in the product of the images of the classes `a` and `b`
of `C` with multiplicity the sum of the `N_{a b}^c` over the classes `c` of `C` with
image `w`. -/
theorem fusionCoeff_out_ofBraidedClass [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass (DrinfeldCenter C))] (a b : SimpleClass C)
    (w : SimpleClass (DrinfeldCenter C)) :
    fusionCoeff k (ofBraidedClass k a).out (ofBraidedClass k b).out w.out =
      ∑ c : SimpleClass C, fusionCoeff k a.out b.out c.out *
        (if ofBraidedClass k c = w then 1 else 0) := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  exact SimpleClass.fusionCoeff_out_mapOfFull k (ofBraided C) a b w

/-- The fusion multiplicities of the images in the Drinfeld centre of three classes of simple
objects of a braided fusion category are those of the classes. -/
theorem fusionCoeff_out_ofBraidedClass_ofBraidedClass (a b c : SimpleClass C) :
    fusionCoeff k (ofBraidedClass k a).out (ofBraidedClass k b).out (ofBraidedClass k c).out =
      fusionCoeff k a.out b.out c.out := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [fusionCoeff_out_ofBraidedClass, Finset.sum_eq_single c]
  · rw [if_pos rfl, mul_one]
  · intro c' _ hc'
    rw [if_neg fun h => hc' (ofBraidedClass_injective k h), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Embedding

end DrinfeldCenter

end TensorCat
