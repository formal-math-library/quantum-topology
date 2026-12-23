import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.FreeGenerator
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.ShiftHomology
import Canon.Lemmas.InfinityCat.DerivedCategory.SingleMaps
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence

/-!
# Functors to complexes of vector spaces

Let `T` and `T'` be two equivalences of an infinity-category with the derived infinity-category of a
field `k` that take one object to `k` in degree zero.  They may differ by an automorphism of `k`.
All the same they find the same degrees without homology, the same degrees with homology of finite
dimension, and the same maps that are surjective on homology in degree zero.

## Main definitions and results

* `ComplementaryLemmas.FreeComplex.TakesToField T c`: `T` is such an equivalence, for the object `c`.
* `ComplementaryLemmas.FreeComplex.TakesToField.isZero_homology`,
  `ComplementaryLemmas.FreeComplex.TakesToField.finite_homology`,
  `ComplementaryLemmas.FreeComplex.TakesToField.surjective`
-/

universe u

open CategoryTheory Limits Simplicial SSet Opposite InfinityCat InfinityCat.DerivedHo
open FurtherTheory.DerivedInfinityCategory (isStableCategory_derivedInfinityCategory)

noncomputable section

namespace ComplementaryLemmas.FreeComplex

attribute [local instance] HasDerivedCategory.standard

/-- The map of homology in degree zero of an edge with a given chain map. -/
theorem homEquiv_map_homologyZero {A : Type u} [Category A] [Abelian A]
    {x y : (derivedInfinityCategory A) _⦋0⦌} (e : Edge x y) {φ : complexOf x ⟶ complexOf y}
    (h : e.edge.1 = DGNerve.chainEdge φ) :
    nerve.homEquiv (e.map (derivedHomologyZero A)) = HomologicalComplex.homologyMap φ 0 := by
  refine nerve.homEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans (Edge.ext ?_))
  change (dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ)).app (op ⦋1⦌) e.edge.1 ⋙
    homotopyHomologyZero A = _
  rw [h]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun f => HomologicalComplex.homologyMap f 0)
    (CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self φ)

/-- The homology of the derived category sees the homology of complexes, naturally. -/
theorem toDerivedHomologyIso_naturality {A : Type u} [Category A] [Abelian A]
    {x y : (derivedInfinityCategory A) _⦋0⦌} (e : Edge x y) {φ : complexOf x ⟶ complexOf y}
    (h : e.edge.1 = DGNerve.chainEdge φ) :
    (DerivedCategory.homologyFunctor A 0).map
        ((toDerived A).map (Truncated.HomotopyCategory.homMk e.toTruncated)) ≫
      (toDerivedHomologyIso y 0).hom =
        (toDerivedHomologyIso x 0).hom ≫ HomologicalComplex.homologyMap φ 0 := by
  have h₁ : (toDerived A).map (Truncated.HomotopyCategory.homMk e.toTruncated) ≫
      (toDerivedObjIso y).hom = (toDerivedObjIso x).hom ≫ DerivedCategory.Q.map φ :=
    (congrArg (DerivedCategory.Qh.map · ≫ _) (toHomotopy_map e h)).trans
      ((DerivedCategory.quotientCompQhIso A).hom.naturality φ)
  let F := DerivedCategory.homologyFunctor A 0
  let w := (DerivedCategory.homologyFunctorFactors A 0).hom
  have h₂ : F.map (DerivedCategory.Q.map φ) ≫ w.app _ =
      w.app _ ≫ HomologicalComplex.homologyMap φ 0 := w.naturality φ
  change F.map _ ≫ F.map _ ≫ w.app _ = (F.map _ ≫ w.app _) ≫ _
  rw [← F.map_comp_assoc, h₁, F.map_comp_assoc, h₂]
  exact (Category.assoc _ _ _).symm

variable {k : Type u} [Field k] {x y : (derivedInfinityCategory (ModuleCat.{u} k)) _⦋0⦌}

/-- Surjectivity on homology in degree zero, in the derived category. -/
theorem surjective_homologyZero_iff (e : Edge x y) :
    Function.Surjective (nerve.homEquiv (e.map (derivedHomologyZero (ModuleCat.{u} k)))) ↔
      Function.Surjective (H.map ((toDerived (ModuleCat.{u} k)).map
        (Truncated.HomotopyCategory.homMk e.toTruncated))) := by
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge e
  rw [homEquiv_map_homologyZero e hφ]
  refine (ModuleCat.epi_iff_surjective _).symm.trans
    (Iff.trans ?_ (ModuleCat.epi_iff_surjective _))
  exact ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (Arrow.isoMk (toDerivedHomologyIso x 0)
    (toDerivedHomologyIso y 0) (toDerivedHomologyIso_naturality e hφ).symm)).symm

/-- An object with homology `k`, in degree zero alone, is `k` in the derived category. -/
theorem nonempty_free_iso
    (hx : x ∈ derivedGE (ModuleCat.{u} k) 0 ∩ derivedLE (ModuleCat.{u} k) 0)
    (hx₀ : Nonempty ((derivedUnderlying _ x).homology 0 ≅ ModuleCat.of k k)) :
    Nonempty ((DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k) ≅
      (toDerived (ModuleCat.{u} k)).obj (hoObj x)) := by
  obtain ⟨i⟩ := MainEquivalence.nonempty_iso_singleFunctor hx
  obtain ⟨j⟩ := hx₀
  exact ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).mapIso j.symm ≪≫
    eqToIso (by rw [neg_zero]) ≪≫ i.symm⟩

variable {C : SSet.{u + 1}} {T T' : C ⟶ derivedInfinityCategory (ModuleCat.{u} k)} {c : C _⦋0⦌}

variable (T) in
/-- The functor to the derived category of a functor to complexes. -/
abbrev complexes : hoFunctor.obj C ⥤ DerivedCategory (ModuleCat.{u} k) :=
  (hoFunctor.map T).toFunctor ⋙ toDerived (ModuleCat.{u} k)

/-- The functor `T` is an equivalence that takes `c` to `k` in degree zero. -/
def TakesToField (T : C ⟶ derivedInfinityCategory (ModuleCat.{u} k)) (c : C _⦋0⦌) : Prop :=
  InfinityCat.IsEquivalence T ∧
    T.app _ c ∈ derivedGE (ModuleCat.{u} k) 0 ∩ derivedLE (ModuleCat.{u} k) 0 ∧
      Nonempty ((derivedUnderlying _ (T.app _ c)).homology 0 ≅ ModuleCat.of k k)

/-- It is an equivalence of ordinary categories with the derived category. -/
theorem TakesToField.isEquivalence_complexes (h : TakesToField T c) :
    (complexes T).IsEquivalence := by
  have := isEquivalence_hoFunctor_map h.1
  let F : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} k)) ⥤
    DerivedCategory (ModuleCat.{u} k) := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  exact Functor.isEquivalence_trans (hoFunctor.map T).toFunctor F

/-- It takes `c` to `k` in the derived category. -/
theorem TakesToField.nonempty_iso (h : TakesToField T c) :
    Nonempty ((DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k) ≅
      (complexes T).obj (hoObj c)) :=
  nonempty_free_iso h.2.1 h.2.2

/-- Surjectivity on homology in degree zero does not depend on the functor to complexes. -/
theorem TakesToField.surjective (h : TakesToField T c) (h' : TakesToField T' c) {M N : C _⦋0⦌}
    (f : Edge M N) (hf : Function.Surjective
      (nerve.homEquiv ((f.map T).map (derivedHomologyZero (ModuleCat.{u} k))))) :
    Function.Surjective
      (nerve.homEquiv ((f.map T').map (derivedHomologyZero (ModuleCat.{u} k)))) := by
  have := h.isEquivalence_complexes
  have := h'.isEquivalence_complexes
  obtain ⟨i⟩ := h.nonempty_iso
  obtain ⟨i'⟩ := h'.nonempty_iso
  exact (surjective_homologyZero_iff _).2 (surjective_of_equivalences i i'
    (f := Truncated.HomotopyCategory.homMk f.toTruncated) ((surjective_homologyZero_iff _).1 hf))

/-- Homology in any degree is homology in degree zero of another object, for both functors. -/
theorem exists_homology_iso (hT : InfinityCat.IsEquivalence T) (hT' : InfinityCat.IsEquivalence T')
    (M : C _⦋0⦌) (i : ℤ) :
    ∃ M' : C _⦋0⦌, Nonempty ((derivedUnderlying _ (T.app _ M')).homology 0 ≅
        (derivedUnderlying _ (T.app _ M)).homology i) ∧
      Nonempty ((derivedUnderlying _ (T'.app _ M')).homology 0 ≅
        (derivedUnderlying _ (T'.app _ M)).homology i) := by
  have hD := isStableCategory_derivedInfinityCategory (ModuleCat.{u} k)
  obtain ⟨y, hy, -⟩ := exists_derived_shift.{u} (T.app _ M) (-i)
  obtain ⟨_, _, R, h₁, h₂⟩ := id hT
  have hR : InfinityCat.IsEquivalence R := ⟨inferInstance, inferInstance, T, h₂.symm, h₁.symm⟩
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  obtain ⟨θ⟩ := h₂.nonempty_iso_hoFunctor
  rw [hoFunctor.map_id, hoFunctor.map_comp] at η θ
  let e₁ : hoObj M ≅ hoObj (R.app _ (T.app _ M)) := η.app (hoObj M)
  let e₂ : hoObj (T.app _ (R.app _ y)) ≅ hoObj y := θ.app (hoObj y)
  have h := (hy.map fun _ _ => hR.isSuspension_app).map fun _ _ => hT'.isSuspension_app
  exact ⟨R.app _ y, nonempty_homology_iso_of_isShift.{u} (hy.of_iso hD (Iso.refl _) e₂.symm),
    nonempty_homology_iso_of_isShift.{u}
      (h.of_iso hD ((hoFunctor.map T').toFunctor.mapIso e₁.symm) (Iso.refl _))⟩

/-- Homology in degree zero, in the derived category. -/
def homologyZeroIso (T : C ⟶ derivedInfinityCategory (ModuleCat.{u} k)) (M : C _⦋0⦌) :
    H.obj ((complexes T).obj (hoObj M)) ≅ (derivedUnderlying _ (T.app _ M)).homology 0 :=
  toDerivedHomologyIso (T.app _ M) 0 ≪≫ homologyReindexIso _ 0 0 neg_zero

/-- The degrees in which homology vanishes do not depend on the functor to complexes. -/
theorem TakesToField.isZero_homology (h : TakesToField T c) (h' : TakesToField T' c) {M : C _⦋0⦌}
    {i : ℤ} (hM : IsZero ((derivedUnderlying _ (T.app _ M)).homology i)) :
    IsZero ((derivedUnderlying _ (T'.app _ M)).homology i) := by
  have := h.isEquivalence_complexes
  have := h'.isEquivalence_complexes
  obtain ⟨a⟩ := h.nonempty_iso
  obtain ⟨a'⟩ := h'.nonempty_iso
  obtain ⟨M', ⟨b⟩, ⟨b'⟩⟩ := exists_homology_iso h.1 h'.1 M i
  have : Subsingleton (H.obj ((complexes T).obj (hoObj M'))) :=
    ModuleCat.subsingleton_of_isZero (hM.of_iso (homologyZeroIso T M' ≪≫ b))
  exact (ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_equivalences a a')).of_iso
    (homologyZeroIso T' M' ≪≫ b').symm

/-- The degrees in which homology has finite dimension do not depend on the functor to complexes. -/
theorem TakesToField.finite_homology (h : TakesToField T c) (h' : TakesToField T' c) {M : C _⦋0⦌}
    {i : ℤ} (hM : FiniteDimensional k ((derivedUnderlying _ (T.app _ M)).homology i)) :
    FiniteDimensional k ((derivedUnderlying _ (T'.app _ M)).homology i) := by
  have := h.isEquivalence_complexes
  have := h'.isEquivalence_complexes
  obtain ⟨a⟩ := h.nonempty_iso
  obtain ⟨a'⟩ := h'.nonempty_iso
  obtain ⟨M', ⟨b⟩, ⟨b'⟩⟩ := exists_homology_iso h.1 h'.1 M i
  have : Module.Finite k (H.obj ((complexes T).obj (hoObj M'))) :=
    Module.Finite.equiv (homologyZeroIso T M' ≪≫ b).toLinearEquiv.symm
  have := finite_of_equivalences a a' (M := hoObj M')
  exact Module.Finite.equiv (homologyZeroIso T' M' ≪≫ b').toLinearEquiv

end ComplementaryLemmas.FreeComplex

end
