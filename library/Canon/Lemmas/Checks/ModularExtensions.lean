/-
Modular extensions: centralizers as examples, dimensions, and the set of classes.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.EvenUnitary
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Minimal.CentralizingDimension
import Canon.Lemmas.ModularExtension.Unitarise
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.MugerCenterFPdim
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.ModularExtension.MinimalClasses

/-!
# Modular extensions

Lan, Kong and Wen define the modular extensions `M` of a unitary braided fusion category `C` with
Müger centre `E` (Definition 4.4), and compare them by unitary braided equivalences over `C`
(Definition 4.9). They note that a unitary modular category is a modular extension of the
centralizer of each of its symmetric fusion subcategories (Example 4.8), and that
`FPdim M = FPdim C · FPdim E`.

* `Checks.ModularExtensions.isMinimalExtension_centralizer`: Example 4.8.
* `Checks.ModularExtensions.FPdimCat_carrier`: the dimension of a modular extension.
* `Checks.ModularExtensions.mk_eq_mk_iff` and `Checks.ModularExtensions.equivalence_equivalent`: the
  equivalence of Definition 4.9 is an equivalence relation, and its classes, the elements of
  `TensorCat.Mext`, are the same if the equivalences need not be unitary.
* `Checks.ModularExtensions.exists_injective_minimalMext`: the classes are among those of the
  minimal non-degenerate extensions without unitary structure.
-/

universe v u

namespace Checks.ModularExtensions

open CategoryTheory MonoidalCategory TensorCat

section Centralizer

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]

/-- A non-degenerate braided fusion category is a minimal extension of the centralizer of each of
its symmetric fusion subcategories. -/
theorem isMinimalExtension_centralizer (hM : HasTrivialMugerCenter M) (P : ObjectProperty M)
    [IsThickMonoidal P] (hP : P ≤ centralizer P) : IsMinimalExtension (centralizer P).ι where
  isFusion := inferInstance
  hasTrivialMugerCenter := hM
  additive := inferInstance
  linear := inferInstance
  full := inferInstance
  faithful := inferInstance
  centralizer_map_mugerCenter := by
    have h : (mugerCenter (centralizer P).FullSubcategory).map (centralizer P).ι = P := by
      have h' := centralizer_centralizer_of_hasTrivialMugerCenter ℂ hM P
        fun _ _ _ ↦ IsThickMonoidal.prop_rightDual ℂ P
      ext X
      constructor
      · rintro ⟨Y, hY, ⟨e⟩⟩
        exact P.prop_of_iso e (h'.le _ fun Z hZ ↦
          Centralize.map (centralizer P).ι (hY ⟨Z, hZ⟩ trivial))
      · intro hX
        refine ⟨⟨X, hP X hX⟩, fun Y _ ↦ ?_, ⟨Iso.refl _⟩⟩
        exact Centralize.of_map (centralizer P).ι (Y.property X hX).symm
    rw [h]
    ext X
    exact ⟨fun hX ↦ ⟨⟨X, hX⟩, ⟨Iso.refl _⟩⟩,
      fun ⟨Y, ⟨e⟩⟩ ↦ (centralizer P).prop_of_iso e Y.property⟩

end Centralizer

section Dimension

open Classical in
/-- For a fully faithful linear monoidal functor into a C*-fusion category the squared norms of
the simple objects in the image add up to the Frobenius–Perron dimension of the source. -/
theorem sum_squaredNorm_essImage {X M : Type u} [Category.{v} X] [Preadditive X] [Linear ℂ X]
    [MonoidalCategory X] [IsFusion ℂ X] [Category.{v} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [RightRigidCategory M] [IsFusion ℂ M] [DaggerCategory M]
    [IsCStarFusion M] [Fintype (SimpleClass M)] (F : X ⥤ M) [F.Monoidal] [F.Additive]
    [F.Linear ℂ] [F.Full] [F.Faithful] :
    ∑ a ∈ Finset.univ.filter (fun a : SimpleClass M ↦ F.essImage a.out), squaredNorm ℂ a.out =
      (FPdimCat ℂ X : ℂ) := by
  let _ := IsLocallyFinite.toAbelian ℂ X
  have : IsThickMonoidal F.essImage := isThickMonoidal_essImage F
  have := IsThickMonoidal.isFusion_fullSubcategory ℂ F.essImage
  rw [FPdimCat_eq_of_isTensorEquivalent ℂ (SubcategoryLift.isTensorEquivalent F.essImage F
    (fun Y ↦ F.obj_mem_essImage Y) fun _ h ↦ h), FPdimCat_fullSubcategory, Finset.sum_filter,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · rw [FarTopology.Subfactor.squaredNorm_eq_FPdim_sq, Complex.ofReal_pow]
  · rfl

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]

/-- The dimension of a modular extension is that of the category times that of its Müger centre. -/
theorem FPdimCat_carrier (E : ModularExtension B) :
    haveI := isFusion_mugerCenter ℂ (C := B)
    FPdimCat ℂ E.carrier = FPdimCat ℂ B * FPdimCat ℂ (mugerCenter B).FullSubcategory := by
  classical
  have := isFusion_mugerCenter ℂ (C := B)
  have : IsCStarFusion E.carrier := FurtherNotions.isCStarFusion E.carrier
  let _ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  have : Finite (SimpleClass E.carrier) := SimpleClass.finite_of_isFiniteAbelian ℂ E.carrier
  let _ := Fintype.ofFinite (SimpleClass E.carrier)
  let _ := IsLocallyFinite.toAbelian ℂ (mugerCenter B).FullSubcategory
  have : IsThickMonoidal ((mugerCenter B).ι ⋙ E.ι).essImage := isThickMonoidal_essImage _
  have hc : centralizer ((mugerCenter B).ι ⋙ E.ι).essImage = E.ι.essImage := by
    rw [← E.isMinimalExtension.centralizer_map_mugerCenter]
    congr 1
    ext X
    exact ⟨fun ⟨Y, ⟨e⟩⟩ ↦ ⟨Y.obj, Y.property, ⟨e⟩⟩, fun ⟨Y, hY, ⟨e⟩⟩ ↦ ⟨⟨Y, hY⟩, ⟨e⟩⟩⟩
  have h := sum_squaredNorm_mul_sum_centralizer ℂ E.isMinimalExtension.hasTrivialMugerCenter
    ((mugerCenter B).ι ⋙ E.ι).essImage
  have hg : globalDim ℂ E.carrier = (FPdimCat ℂ E.carrier : ℂ) := by
    rw [globalDim_eq_finsum, FPdimCat, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [FarTopology.Subfactor.squaredNorm_eq_FPdim_sq, Complex.ofReal_pow]
  rw [hc, sum_squaredNorm_essImage, sum_squaredNorm_essImage, hg] at h
  rw [mul_comm]
  exact_mod_cast h.symm

end Dimension

section Classes

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Two modular extensions have the same class exactly when some braided equivalence, unitary or
not, respects the embeddings. -/
theorem mk_eq_mk_iff (E₁ E₂ : ModularExtension B) :
    Mext.mk E₁ = Mext.mk E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  ⟨ModularExtension.isEquivalentExtension_of_mk_eq, E₁.mk_eq_mk_of_isEquivalentExtension E₂⟩

/-- Two modular extensions have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff_equivalent {E₁ E₂ : ModularExtension B} :
    Mext.mk E₁ = Mext.mk E₂ ↔ E₁.Equivalent E₂ :=
  ⟨fun h ↦ E₁.equivalent_of_isEquivalentExtension E₂ ((mk_eq_mk_iff E₁ E₂).1 h), Quot.sound⟩

/-- The equivalence of modular extensions is an equivalence relation. -/
theorem equivalence_equivalent :
    Equivalence (ModularExtension.Equivalent : ModularExtension B → ModularExtension B → Prop) := by
  refine ⟨fun E ↦ ?_, fun h ↦ ?_, fun h h' ↦ ?_⟩ <;> rw [← mk_eq_mk_iff_equivalent] at *
  exacts [h.symm, h.trans h']

/-- The classes of the modular extensions are among those of the minimal non-degenerate extensions
without unitary structure. -/
theorem exists_injective_minimalMext :
    ∃ f : Mext B → MinimalMext B, Function.Injective f ∧ ∀ E : ModularExtension B,
      f (Mext.mk E) = MinimalMext.mk ⟨E.carrier, E.ι, E.isMinimalExtension⟩ := by
  refine ⟨Quot.lift (fun E ↦ MinimalMext.mk ⟨E.carrier, E.ι, E.isMinimalExtension⟩)
    fun _ _ h ↦ Quot.sound (ModularExtension.Equivalent.isEquivalentExtension h), ?_, fun _ ↦ rfl⟩
  rintro ⟨E₁⟩ ⟨E₂⟩ h
  have hB : Equivalence fun E₁ E₂ : MinimalExtension B ↦ IsEquivalentExtension E₁.ι E₂.ι :=
    ⟨fun E ↦ .refl E.ι, .symm, .trans⟩
  exact (mk_eq_mk_iff E₁ E₂).2 (hB.eqvGen_iff.1 (Quot.eqvGen_exact h))

end Classes

end Checks.ModularExtensions
