import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Dévissage of bounded complexes

A complex forms a triangle with its truncations, and with its top cohomology in its degree. So a
property that is closed under triangles holds for a bounded complex if it holds for its cohomology
objects, each in its degree.

## Main results

* `DerivedCategory.exists_triangle_truncation`
* `DerivedCategory.exists_triangle_top`
* `DerivedCategory.prop_of_single`
* `DerivedCategory.eq_zero_of_comp_single`
-/

open CategoryTheory Limits Pretriangulated Triangulated

universe w v u

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The truncations of a complex have its cohomology. -/
theorem exists_triangle_truncation (F : DerivedCategory A) (n : ℤ) :
    ∃ (X Y : DerivedCategory A) (f : X ⟶ F) (g : F ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory A) ∧ X.IsLE n ∧ Y.IsGE (n + 1) ∧
      (∀ i ≤ n, IsIso ((homologyFunctor A i).map f)) ∧
      ∀ i > n, IsIso ((homologyFunctor A i).map g) := by
  obtain ⟨X, Y, hX, hY, f, g, h, hT⟩ := TStructure.t.exists_triangle F n (n + 1) rfl
  have : X.IsLE n := ⟨hX⟩
  have : Y.IsGE (n + 1) := ⟨hY⟩
  refine ⟨X, Y, f, g, h, hT, ‹_›, ‹_›, fun i hi => ?_, fun i hi => ?_⟩
  · have : Epi ((homologyFunctor A i).map f) :=
      (HomologySequence.epi_homologyMap_mor₁_iff _ hT i).2
        ((isZero_of_isGE Y (n + 1) i (by lia)).eq_of_tgt _ _)
    have : Mono ((homologyFunctor A i).map f) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i (by lia)).2
        ((isZero_of_isGE Y (n + 1) (i - 1) (by lia)).eq_of_src _ _)
    exact isIso_of_mono_of_epi _
  · have : Mono ((homologyFunctor A i).map g) :=
      (HomologySequence.mono_homologyMap_mor₂_iff _ hT i).2
        ((isZero_of_isLE X n i hi).eq_of_src _ _)
    have : Epi ((homologyFunctor A i).map g) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1) rfl).2
        ((isZero_of_isLE X n (i + 1) (by lia)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _

/-- The top cohomology of a complex splits off. -/
theorem exists_triangle_top (F : DerivedCategory A) (n : ℤ) [F.IsLE n] :
    ∃ (X : DerivedCategory A) (f : X ⟶ F)
      (g : F ⟶ (singleFunctor A n).obj ((homologyFunctor A n).obj F)) (h : _ ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory A) ∧ X.IsLE (n - 1) ∧
      (∀ i < n, IsIso ((homologyFunctor A i).map f)) ∧ IsIso ((homologyFunctor A n).map g) := by
  obtain ⟨X, Y, f, g, h, hT, hX, hY, hf, hg⟩ := exists_triangle_truncation F (n - 1)
  have : Y.IsGE n := by simpa using hY
  have : Y.IsLE n := (isLE_iff _ _).2 fun i hi =>
    have := hg i (by lia)
    (isZero_of_isLE F n i hi).of_iso (asIso ((homologyFunctor A i).map g)).symm
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y n
  have := hg n (by lia)
  let a : (singleFunctor A n).obj ((homologyFunctor A n).obj F) ≅ Y :=
    (singleFunctor A n).mapIso (asIso ((homologyFunctor A n).map g) ≪≫
      (homologyFunctor A n).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso A n).app M) ≪≫ e.symm
  refine ⟨X, f, g ≫ a.inv, a.hom ≫ h, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) a ?_ ?_ ?_), hX, fun i hi => hf i (by lia), ?_⟩
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · exact ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) a.inv_hom_id)).trans
      ((Category.comp_id g).trans (Category.id_comp g).symm)
  · exact (congrArg ((a.hom ≫ h) ≫ ·) (CategoryTheory.Functor.map_id _ X)).trans
      (Category.comp_id _)
  · rw [Functor.map_comp]
    infer_instance

/-- **Dévissage** of complexes with cohomology in finitely many degrees. -/
theorem prop_of_single {Q : ObjectProperty (DerivedCategory A)} [Q.IsClosedUnderIsomorphisms]
    [Q.IsTriangulatedClosed₂] [Q.ContainsZero] {F : DerivedCategory A}
    (hF : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → IsZero ((homologyFunctor A i).obj F))
    (h : ∀ i, Q ((singleFunctor A i).obj ((homologyFunctor A i).obj F))) : Q F := by
  obtain ⟨a, b, hF⟩ := hF
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < a + n := ⟨(b + 1 - a).toNat, by lia⟩
  induction n generalizing b F with
  | zero =>
    have : F.IsLE b := (isLE_iff _ _).2 fun i hi => hF i (.inr hi)
    have : F.IsGE a := (isGE_iff _ _).2 fun i hi => hF i (.inl hi)
    exact Q.prop_of_isZero (TStructure.t.isZero _ b a (by lia))
  | succ n ih =>
    have : F.IsLE b := (isLE_iff _ _).2 fun i hi => hF i (.inr hi)
    obtain ⟨X, f, g, d, hT, hX, hf, -⟩ := exists_triangle_top F b
    have hz (i : ℤ) (hi : b ≤ i) : IsZero ((homologyFunctor A i).obj X) :=
      isZero_of_isLE X (b - 1) i (by lia)
    let e (i : ℤ) (hi : i < b) : (homologyFunctor A i).obj X ≅ (homologyFunctor A i).obj F :=
      have := hf i hi
      asIso ((homologyFunctor A i).map f)
    refine Q.ext_of_isTriangulatedClosed₂ _ hT (ih (fun i => ?_) (b - 1) (fun i hi => ?_) (by lia))
      (h b)
    · obtain hi | hi := lt_or_ge i b
      · exact Q.prop_of_iso ((singleFunctor A i).mapIso (e i hi).symm) (h i)
      · exact Q.prop_of_isZero ((singleFunctor A i).map_isZero (hz i hi))
    · obtain hi' | hi' := lt_or_ge i b
      · exact (hF i (by lia)).of_iso (e i hi')
      · exact hz i hi'

/-- Maps between objects in two degrees vanish if those to all shifts do. -/
theorem single_hom_eq_zero_of_forall {X Y : A}
    (h : ∀ (n : ℤ) (f : (singleFunctor A 0).obj X ⟶ ((singleFunctor A 0).obj Y)⟦n⟧), f = 0)
    {a b : ℤ} (f : (singleFunctor A a).obj X ⟶ (singleFunctor A b).obj Y) : f = 0 := by
  let e : ((singleFunctor A a).obj X)⟦a⟧ ≅ (singleFunctor A 0).obj X :=
    ((singleFunctors A).shiftIso a 0 a (add_zero a)).app X
  let e' : ((singleFunctor A b).obj Y)⟦a⟧ ≅ ((singleFunctor A 0).obj Y)⟦-b + a⟧ :=
    (shiftFunctor _ a).mapIso (((singleFunctors A).shiftIso (-b) b 0 (by lia)).symm.app Y) ≪≫
      (shiftFunctorAdd _ (-b) a).symm.app _
  refine (shiftFunctor (DerivedCategory A) a).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi e.inv, ← cancel_mono e'.hom, h _ ((e.inv ≫ _) ≫ _), comp_zero,
    zero_comp]

/-- An object without cohomology is zero. -/
theorem isZero_iff_homology (F : DerivedCategory A) :
    IsZero F ↔ ∀ i, IsZero ((homologyFunctor A i).obj F) := by
  refine ⟨fun h i => (homologyFunctor A i).map_isZero h, fun h => ?_⟩
  have : F.IsLE 0 := (isLE_iff _ _).2 fun i _ => h i
  have : F.IsGE 1 := (isGE_iff _ _).2 fun i _ => h i
  exact TStructure.t.isZero _ 0 1 (by lia)

/-- An object in one degree has no other cohomology. -/
theorem isZero_homology_single (M : A) {i n : ℤ} (hi : i ≠ n) :
    IsZero ((homologyFunctor A i).obj ((singleFunctor A n).obj M)) := by
  obtain hi | hi := lt_or_gt_of_ne hi
  · exact isZero_of_isGE _ n i hi
  · exact isZero_of_isLE _ n i hi

/-- The cohomology of an object in one degree is the object or zero. -/
theorem homology_single {S : ObjectProperty A} [S.IsClosedUnderIsomorphisms] [S.ContainsZero]
    {M : A} (hM : S M) (n i : ℤ) :
    S ((homologyFunctor A i).obj ((singleFunctor A n).obj M)) := by
  obtain rfl | hi := eq_or_ne i n
  · exact S.prop_of_iso ((singleFunctorCompHomologyFunctorIso A i).app M).symm hM
  · exact S.prop_of_isZero (isZero_homology_single M hi)

/-- A map out of the top cohomology vanishes if it vanishes on the complex. -/
theorem eq_zero_of_comp_single {F : DerivedCategory A} {n : ℤ} {M N : A}
    {g : F ⟶ (singleFunctor A n).obj M} (hg : IsIso ((homologyFunctor A n).map g)) {φ : M ⟶ N}
    (h : g ≫ (singleFunctor A n).map φ = 0) : φ = 0 := by
  have h' : (homologyFunctor A n).map ((singleFunctor A n).map φ) = 0 := by
    rw [← cancel_epi ((homologyFunctor A n).map g), ← Functor.map_comp, h, Functor.map_zero,
      comp_zero]
  exact (NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso A n) φ).symm.trans
    ((congrArg (fun ψ => _ ≫ ψ ≫ _) h').trans (by rw [zero_comp, comp_zero]))

end DerivedCategory
