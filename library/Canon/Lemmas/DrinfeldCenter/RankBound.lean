/-
The rank of the Drinfeld centre of a pre-modular category.
-/
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.CentralizerRank
import Canon.Lemmas.DrinfeldCenter.EmbeddingClass
import Canon.Lemmas.DrinfeldCenter.EmbeddingPair

/-!
# The rank of the Drinfeld centre of a pre-modular category

A braided fusion category `C` sits in its Drinfeld centre in two ways, through the functors
`ofBraided C`, `X ↦ (X, c_{X,–})`, and `ofReverseBraided C`, `X ↦ (X, c_{–,X}⁻¹)`.  Their
essential images `C₊` and `C₋` are fusion subcategories that centralize each other, and an
object lies in both exactly when it comes from a transparent object of `C`.

## Main results

* `TensorCat.simple_of_simple_map_of_full`: a fully faithful linear functor between locally
  finite categories, the source semisimple, reflects simple objects.
* `TensorCat.SimpleClass.essImage_out_iff`, `TensorCat.SimpleClass.card_essImage_out`: the
  classes of simple objects in the essential image of a fully faithful linear functor are the
  images of the classes of simple objects of the source, one for each.
* `TensorCat.DrinfeldCenter.card_essImage_ofBraided`,
  `TensorCat.DrinfeldCenter.card_essImage_ofReverseBraided`: the subcategories `C₊` and `C₋` of
  the centre have as many classes of simple objects as `C`.
* `TensorCat.DrinfeldCenter.finsum_FPdim_sq_essImage`: the sum of the squares of the
  Frobenius–Perron dimensions of the classes of simple objects in `C₊ ∩ C₋` is that of the
  classes of transparent simple objects of `C`, the Frobenius–Perron dimension of the Müger
  centre.
* `TensorCat.rank_drinfeldCenter_le`: the Drinfeld centre of a pre-modular category `C` over
  an algebraically closed field of characteristic zero has at most `(rank C)² FPdim(C')²`
  classes of simple objects, `C'` the Müger centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat


section FullyFaithful

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  [IsSemisimple C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

omit [IsSemisimple D] in
include k in
/-- A fully faithful linear functor from a locally finite semisimple category over an
algebraically closed field to a locally finite category reflects simple objects. -/
theorem simple_of_simple_map_of_full (X : C) (h : Simple (F.obj X)) : Simple X := by
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [← finrank_hom_map k F X X]
  exact (bijective_algebraMap_end_iff_finrank _).mp (IsLocallyFinite.bijective_algebraMap_end k _)

/-- The chosen representative of a class of simple objects of the target of a fully faithful
linear functor lies in the essential image of the functor exactly when the class is the image
of a class of simple objects of the source. -/
theorem SimpleClass.essImage_out_iff (a : SimpleClass D) :
    F.essImage a.out ↔ ∃ c : SimpleClass C, SimpleClass.mapOfFull k F c = a := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    have hFX : Simple (F.obj X) := Simple.of_iso e
    have hX : Simple X := simple_of_simple_map_of_full k F X hFX
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
    obtain ⟨j⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F (SimpleClass.mk X)
    exact ⟨SimpleClass.mk X, SimpleClass.eq_of_nonempty_out_iso ⟨j ≪≫ F.mapIso i ≪≫ e⟩⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨j⟩ := SimpleClass.nonempty_out_mapOfFull_iso k F c
    exact ⟨c.out, ⟨j.symm⟩⟩

include k in
/-- A fully faithful linear functor between locally finite semisimple categories over an
algebraically closed field has as many classes of simple objects in its essential image as its
source has classes of simple objects. -/
theorem SimpleClass.card_essImage_out :
    Nat.card {a : SimpleClass D // F.essImage a.out} = Nat.card (SimpleClass C) := by
  refine (Nat.card_eq_of_bijective
    (fun c : SimpleClass C => (⟨SimpleClass.mapOfFull k F c,
      (SimpleClass.essImage_out_iff k F _).mpr ⟨c, rfl⟩⟩ : {a : SimpleClass D // F.essImage a.out}))
    ⟨fun c c' h => SimpleClass.mapOfFull_injective k F (congrArg Subtype.val h), ?_⟩).symm
  rintro ⟨a, ha⟩
  obtain ⟨c, rfl⟩ := (SimpleClass.essImage_out_iff k F a).mp ha
  exact ⟨c, rfl⟩

end FullyFaithful

namespace DrinfeldCenter

section Embedding

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [IsFusion k C] [IsFusion k (DrinfeldCenter C)]

include k in
/-- The image of a braided fusion category `C` in its Drinfeld centre under `X ↦ (X, c_{X,–})`
has as many classes of simple objects as `C`. -/
theorem card_essImage_ofBraided :
    Nat.card {a : SimpleClass (DrinfeldCenter C) // (ofBraided C).essImage a.out} = rank C := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  exact SimpleClass.card_essImage_out k (ofBraided C)

include k in
/-- The image of a braided fusion category `C` in its Drinfeld centre under
`X ↦ (X, c_{–,X}⁻¹)` has as many classes of simple objects as `C`. -/
theorem card_essImage_ofReverseBraided :
    Nat.card {a : SimpleClass (DrinfeldCenter C) // (ofReverseBraided C).essImage a.out} =
      rank C := by
  have := faithful_ofReverseBraided (C := C)
  have := full_ofReverseBraided (C := C)
  have := additive_ofReverseBraided (C := C)
  have := linear_ofReverseBraided (C := C) k
  exact SimpleClass.card_essImage_out k (ofReverseBraided C)

include k in
/-- The classes of simple objects of the Drinfeld centre of a braided fusion category `C` that
lie in both images of `C` are those of the transparent simple objects of `C`, with the same
Frobenius–Perron dimensions: the sum of the squares of their dimensions is the
Frobenius–Perron dimension of the Müger centre of `C`. -/
theorem finsum_FPdim_sq_essImage :
    ∑ᶠ a : {a : SimpleClass (DrinfeldCenter C) //
        (ofBraided C).essImage a.out ∧ (ofReverseBraided C).essImage a.out}, FPdim a.1.out ^ 2 =
      ∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, FPdim a.1.out ^ 2 := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  have := faithful_ofReverseBraided (C := C)
  have := full_ofReverseBraided (C := C)
  have := additive_ofReverseBraided (C := C)
  have := linear_ofReverseBraided (C := C) k
  symm
  refine finsum_eq_of_bijective
    (fun c : {a : SimpleClass C // mugerCenter C a.out} =>
      (⟨SimpleClass.mapOfFull k (ofBraided C) c.1, ?_, ?_⟩ :
        {a : SimpleClass (DrinfeldCenter C) //
          (ofBraided C).essImage a.out ∧ (ofReverseBraided C).essImage a.out})) ⟨?_, ?_⟩ ?_
  · exact (SimpleClass.essImage_out_iff k _ _).mpr ⟨c.1, rfl⟩
  · obtain ⟨j⟩ := SimpleClass.nonempty_out_mapOfFull_iso k (ofBraided C) c.1
    obtain ⟨e⟩ := nonempty_iso_of_mugerCenter c.2
    exact ⟨c.1.out, ⟨e.symm ≪≫ j.symm⟩⟩
  · intro c c' h
    exact Subtype.ext (SimpleClass.mapOfFull_injective k (ofBraided C) (congrArg Subtype.val h))
  · rintro ⟨a, haP, haQ⟩
    obtain ⟨c, rfl⟩ := (SimpleClass.essImage_out_iff k _ a).mp haP
    obtain ⟨c', hc'⟩ := (SimpleClass.essImage_out_iff k _ _).mp haQ
    obtain ⟨j⟩ := SimpleClass.nonempty_out_mapOfFull_iso k (ofBraided C) c
    obtain ⟨j'⟩ := SimpleClass.nonempty_out_mapOfFull_iso k (ofReverseBraided C) c'
    let e : (ofBraided C).obj c.out ≅ (ofReverseBraided C).obj c'.out :=
      j.symm ≪≫ eqToIso (congrArg SimpleClass.out hc'.symm) ≪≫ j'
    let i : c.out ≅ c'.out := (forget C).mapIso e
    exact ⟨⟨c, mugerCenter_of_iso (e ≪≫ (ofReverseBraided C).mapIso i.symm)⟩, rfl⟩
  · intro c
    obtain ⟨j⟩ := SimpleClass.nonempty_out_mapOfFull_iso k (ofBraided C) c.1
    let _ := IsLocallyFinite.toAbelian k C
    have := preservesFiniteLimits_of_isSemisimple k (forget C)
    have := preservesFiniteColimits_of_isSemisimple k (forget C)
    change FPdim c.1.out ^ 2 = FPdim (SimpleClass.mapOfFull k (ofBraided C) c.1).out ^ 2
    rw [FrobeniusPerron.FPdim_eq_of_iso j,
      ← FrobeniusPerron.FPdim_map_obj k k (forget C) ((ofBraided C).obj c.1.out)]
    rfl

end Embedding

end DrinfeldCenter

section Center

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

include k in
/-- **The rank of the centre of a pre-modular category.** The Drinfeld centre of a pre-modular
category `C` over an algebraically closed field of characteristic zero has at most
`(rank C)² FPdim(C')²` classes of simple objects, where `C'` is the Müger centre of `C`: the two
images of `C` in its centre, a modular category, are fusion subcategories that centralize each
other, and they meet in the image of `C'`. -/
theorem rank_drinfeldCenter_le {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ) :
    (rank (DrinfeldCenter C) : ℝ) ≤ (rank C : ℝ) ^ 2 *
      (∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, FPdim a.1.out ^ 2) ^ 2 := by
  have hC : IsFusion k C := inferInstance
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  let _ : PivotalCategoryB C := twistPivotal θ hR.1
  have hsph : IsSpherical C := hR.isSpherical_twistPivotal
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hC hdim
  have hbi : HasBinaryBiproducts C := by
    have := IsLocallyFinite.hasFiniteBiproducts k C
    exact hasBinaryBiproducts_of_finite_biproducts C
  have hic : IsIdempotentComplete C := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact Idempotents.isIdempotentComplete_of_abelian C
  have := DrinfeldCenter.faithful_ofBraided (C := C)
  have := DrinfeldCenter.full_ofBraided (C := C)
  have := DrinfeldCenter.additive_ofBraided (C := C)
  have := DrinfeldCenter.faithful_ofReverseBraided (C := C)
  have := DrinfeldCenter.full_ofReverseBraided (C := C)
  have := DrinfeldCenter.additive_ofReverseBraided (C := C)
  have hP : IsThickMonoidal (DrinfeldCenter.ofBraided C).essImage := isThickMonoidal_essImage _
  have hQ : IsThickMonoidal (DrinfeldCenter.ofReverseBraided C).essImage :=
    isThickMonoidal_essImage _
  have hgen := hmod.rank_le_of_centralizer_eq (DrinfeldCenter.ofBraided C).essImage
    (DrinfeldCenter.ofReverseBraided C).essImage (fun X hX => essImage_rightDual _ hX)
    (fun X hX => essImage_rightDual _ hX) DrinfeldCenter.centralizer_essImage_ofBraided
  rw [DrinfeldCenter.card_essImage_ofBraided k, DrinfeldCenter.card_essImage_ofReverseBraided k,
    DrinfeldCenter.finsum_FPdim_sq_essImage k] at hgen
  calc (rank (DrinfeldCenter C) : ℝ)
      ≤ (rank C : ℝ) * (rank C : ℝ) *
        (∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, FPdim a.1.out ^ 2) ^ 2 := hgen
    _ = (rank C : ℝ) ^ 2 *
        (∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, FPdim a.1.out ^ 2) ^ 2 := by
      ring

end Center

end TensorCat
