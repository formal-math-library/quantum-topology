import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The support of a complex of families of vector spaces

The families of rational vector spaces indexed by a set `X` are the sheaves on the discrete space
`X`. The support of a complex of them consists of the indices at which it is not acyclic. It does
not grow under truncation, is invariant under shifts, and behaves as expected in triangles.

## Main results

* `ComplementaryLemmas.VectorFamily.support_singleFunctor`: the support of a family in degree zero.
* `ComplementaryLemmas.VectorFamily.support_subset_union`: the supports of the terms of a triangle.
* `ComplementaryLemmas.VectorFamily.exists_coproduct`: every complex is the coproduct of complexes that are
  supported at one index.
-/

universe w u

open CategoryTheory Limits DerivedCategory Pretriangulated Triangulated

noncomputable section

namespace ComplementaryLemmas

/-- The families of rational vector spaces indexed by the elements of `X`. -/
abbrev VectorFamily (X : Type u) : Type (u + 1) := Discrete X ⥤ ModuleCat.{u} ℚ

namespace VectorFamily

variable {X : Type u}

/-- Every monomorphism of families of vector spaces splits. -/
instance : SplitMonoCategory (VectorFamily X) where
  isSplitMono_of_mono {F G} f _ := by
    have h (x : Discrete X) : ∃ g : G.obj x ⟶ F.obj x, f.app x ≫ g = 𝟙 _ := by
      obtain ⟨g, hg⟩ := (f.app x).hom.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 inferInstance))
      exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩
    choose g hg using h
    exact ⟨⟨⟨Discrete.natTrans g, NatTrans.ext (funext hg)⟩⟩⟩

/-- The part of a family of vector spaces on a set of indices: the other spaces are replaced by
zero. -/
def part (M : VectorFamily X) (S : Set X) : VectorFamily X :=
  Discrete.functor fun y => ModuleCat.of ℚ (⨆ _ : y ∈ S, ⊤ : Submodule ℚ (M.obj ⟨y⟩))

/-- The part of a family of vector spaces on a set vanishes outside this set, and where the family
vanishes. -/
theorem isZero_part_iff (M : VectorFamily X) (S : Set X) (y : X) :
    IsZero ((part M S).obj ⟨y⟩) ↔ y ∉ S ∨ IsZero (M.obj ⟨y⟩) := by
  refine ModuleCat.isZero_of_iff_subsingleton.trans (Submodule.subsingleton_iff_eq_bot.trans ?_)
  by_cases h : y ∈ S
  · simpa [h, eq_comm (a := (⊤ : Submodule ℚ (M.obj ⟨y⟩))), subsingleton_iff_bot_eq_top] using
      (ModuleCat.isZero_iff_subsingleton (M := M.obj ⟨y⟩)).symm
  · simp [h]

/-- The parts at the single indices of a graded family of vector spaces. -/
def gradedPart (M : GradedObject ℤ (VectorFamily X)) (x : ULift.{u + 1} X) :
    GradedObject ℤ (VectorFamily X) := fun n => part (M n) {x.down}

/-- The inclusion of a part of a graded family of vector spaces. -/
def gradedPartι (M : GradedObject ℤ (VectorFamily X)) (x : ULift.{u + 1} X) :
    gradedPart M x ⟶ M := fun _ =>
  Discrete.natTrans fun _ => ModuleCat.ofHom (Submodule.subtype _)

/-- A graded family of vector spaces is the coproduct of its parts. -/
def isColimitGradedPart (M : GradedObject ℤ (VectorFamily X)) :
    IsColimit (Cofan.mk M (gradedPartι M)) :=
  Cofan.IsColimit.mk _
    (fun t n => Discrete.natTrans fun y => ModuleCat.ofHom
      (((t.inj ⟨y.as⟩ n).app y).hom ∘ₗ LinearMap.codRestrict _ LinearMap.id (by simp)))
    (fun t x => by
      refine funext fun n => NatTrans.ext (funext fun y => ?_)
      by_cases h : y.as = x.down
      · obtain rfl : x = ⟨y.as⟩ := ULift.ext _ _ h.symm
        rfl
      · exact ((isZero_part_iff (M n) {x.down} y.as).2 (.inl h)).eq_of_src _ _)
    (fun t m hm => by
      refine funext fun n => NatTrans.ext (funext fun y =>
        ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
      have h := congrArg (fun f => ((f n).app y).hom) (hm ⟨y.as⟩)
      exact LinearMap.congr_fun h ⟨v, by simp⟩)

variable [HasDerivedCategory.{w} (VectorFamily X)]

/-- The cohomology at an index of a complex of families of vector spaces. -/
def homologyAt (x : X) (n : ℤ) : DerivedCategory (VectorFamily X) ⥤ ModuleCat.{u} ℚ :=
  homologyFunctor _ n ⋙ (evaluation _ _).obj ⟨x⟩
deriving Functor.Additive

/-- The support of a complex of families of vector spaces: the indices at which it is not
acyclic. -/
def support (F : DerivedCategory (VectorFamily X)) : Set X :=
  {x | ∃ n, ¬ IsZero ((homologyAt x n).obj F)}

/-- An index lies outside the support if the complex is acyclic there. -/
theorem notMem_support {F : DerivedCategory (VectorFamily X)} {x : X} :
    x ∉ support F ↔ ∀ n, IsZero ((homologyAt x n).obj F) := by
  simp [support]

/-- Isomorphic complexes have the same support. -/
theorem support_eq_of_iso {F G : DerivedCategory (VectorFamily X)} (e : F ≅ G) :
    support F = support G := by
  ext x
  exact exists_congr fun n => not_congr ((homologyAt x n).mapIso e).isZero_iff

/-- A complex is zero exactly if its support is empty. -/
theorem support_eq_empty_iff {F : DerivedCategory (VectorFamily X)} :
    support F = ∅ ↔ IsZero F := by
  refine ⟨fun h => ?_, fun h => Set.eq_empty_of_forall_notMem fun x => notMem_support.2 fun n =>
    (homologyAt x n).map_isZero h⟩
  have h0 (n : ℤ) : IsZero ((homologyFunctor _ n).obj F) := Functor.isZero _ fun x =>
    notMem_support.1 (h ▸ Set.notMem_empty x.as) n
  exact ((isIsoZero_iff_source_target_isZero F F).1 ((isIso_iff _ (0 : F ⟶ F)).2 fun n =>
    ⟨0, (h0 n).eq_of_src _ _, (h0 n).eq_of_src _ _⟩)).1

/-- The support is invariant under shifts. -/
theorem support_shift (F : DerivedCategory (VectorFamily X)) (n : ℤ) :
    support (F⟦n⟧) = support F := by
  have h (x : X) (m : ℤ) :
      IsZero ((homologyAt x m).obj (F⟦n⟧)) ↔ IsZero ((homologyAt x (n + m)).obj F) :=
    (((evaluation _ _).obj (⟨x⟩ : Discrete X)).mapIso
      (((homologyFunctor (VectorFamily X) 0).shiftIso n m (n + m) rfl).app F)).isZero_iff
  ext x
  refine ⟨fun ⟨m, hm⟩ => ⟨n + m, (h x m).not.1 hm⟩, fun ⟨m, hm⟩ => ⟨m - n, (h x _).not.2 ?_⟩⟩
  rwa [add_sub_cancel]

/-- The support of the middle term of a triangle is contained in the union of the others. -/
theorem support_subset_union (T : Triangle (DerivedCategory (VectorFamily X)))
    (hT : T ∈ distTriang _) : support T.obj₂ ⊆ support T.obj₁ ∪ support T.obj₃ := by
  intro x hx
  by_contra h
  rw [Set.mem_union, not_or] at h
  refine notMem_support.2 (fun n => ?_) hx
  exact ((HomologySequence.exact₂ T hT n).map ((evaluation _ _).obj ⟨x⟩)).isZero_of_both_zeros
    ((notMem_support.1 h.1 n).eq_of_src _ _) ((notMem_support.1 h.2 n).eq_of_tgt _ _)

/-- Truncation above a degree does not enlarge the support. -/
theorem support_truncLE_subset (F : DerivedCategory (VectorFamily X)) (n : ℤ) :
    support ((TStructure.t.truncLE n).obj F) ⊆ support F := by
  intro x hx
  by_contra h
  refine notMem_support.2 (fun m => ?_) hx
  obtain hn | hn := le_or_gt m n
  · have hz : IsZero ((homologyFunctor _ (m - 1)).obj ((TStructure.t.truncGE (n + 1)).obj F)) :=
      (isGE_iff _ (n + 1)).1 (inferInstanceAs (TStructure.t.IsGE _ (n + 1))) _ (by lia)
    have : Mono ((homologyFunctor _ m).map ((TStructure.t.truncLEι n).app F)) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _
        (TStructure.t.triangleLTGE_distinguished (n + 1) F) (m - 1) m (by lia)).2
          (hz.eq_of_src _ _)
    have : Mono ((homologyAt x m).map ((TStructure.t.truncLEι n).app F)) :=
      (NatTrans.mono_iff_mono_app _).1 this ⟨x⟩
    exact .of_mono ((homologyAt x m).map ((TStructure.t.truncLEι n).app F)) (notMem_support.1 h m)
  · exact ((isLE_iff ((TStructure.t.truncLE n).obj F) n).1
      (inferInstanceAs (TStructure.t.IsLE _ n)) m hn).obj ⟨x⟩

/-- Truncation below a degree does not enlarge the support. -/
theorem support_truncGE_subset (F : DerivedCategory (VectorFamily X)) (n : ℤ) :
    support ((TStructure.t.truncGE n).obj F) ⊆ support F := by
  intro x hx
  by_contra h
  refine notMem_support.2 (fun m => ?_) hx
  obtain hn | hn := le_or_gt n m
  · have hz : IsZero ((homologyFunctor _ (m + 1)).obj ((TStructure.t.truncLT n).obj F)) :=
      (isLE_iff _ (n - 1)).1 (inferInstanceAs (TStructure.t.IsLE _ (n - 1))) _ (by lia)
    have : Epi ((homologyFunctor _ m).map ((TStructure.t.truncGEπ n).app F)) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _
        (TStructure.t.triangleLTGE_distinguished n F) m (m + 1) (by lia)).2
          (hz.eq_of_tgt _ _)
    have : Epi ((homologyAt x m).map ((TStructure.t.truncGEπ n).app F)) :=
      (NatTrans.epi_iff_epi_app _).1 this ⟨x⟩
    exact .of_epi ((homologyAt x m).map ((TStructure.t.truncGEπ n).app F)) (notMem_support.1 h m)
  · exact ((isGE_iff ((TStructure.t.truncGE n).obj F) n).1
      (inferInstanceAs (TStructure.t.IsGE _ n)) m hn).obj ⟨x⟩

/-- The support of a family of vector spaces, placed in degree zero, consists of the indices at
which it does not vanish. -/
theorem support_singleFunctor (M : VectorFamily X) :
    support ((singleFunctor _ 0).obj M) = {x | ¬ IsZero (M.obj ⟨x⟩)} := by
  have e (x : X) : (homologyAt x 0).obj ((singleFunctor _ 0).obj M) ≅ M.obj ⟨x⟩ :=
    ((evaluation _ _).obj (⟨x⟩ : Discrete X)).mapIso
      ((singleFunctorCompHomologyFunctorIso _ 0).app M)
  ext x
  refine ⟨fun ⟨n, hn⟩ h => hn ?_, fun h => ⟨0, (e x).isZero_iff.not.2 h⟩⟩
  obtain h0 | rfl | h0 := lt_trichotomy n 0
  · exact (isZero_of_isGE ((singleFunctor _ 0).obj M) 0 n h0).obj (⟨x⟩ : Discrete X)
  · exact (e x).isZero_iff.2 h
  · exact (isZero_of_isLE ((singleFunctor _ 0).obj M) 0 n h0).obj (⟨x⟩ : Discrete X)

/-- A complex of families of vector spaces is the coproduct of its parts. -/
theorem exists_coproduct (F : DerivedCategory (VectorFamily X)) :
    ∃ (G : ULift.{u + 1} X → DerivedCategory (VectorFamily X)) (_ : HasCoproduct G),
      Nonempty (F ≅ ∐ G) ∧ ∀ x, support (G x) ⊆ {x.down} := by
  have := isEquivalence_gradedHomologyFunctor (VectorFamily X)
  let E := (gradedHomologyFunctor (VectorFamily X)).asEquivalence
  let M := E.functor.obj F
  have hc := isColimitMapCoconeCofanMkEquiv E.inverse _ _
    (isColimitOfPreserves E.inverse (isColimitGradedPart M))
  have : HasCoproduct fun x => E.inverse.obj (gradedPart M x) := ⟨⟨_, hc⟩⟩
  refine ⟨fun x => E.inverse.obj (gradedPart M x), this,
    ⟨E.unitIso.app F ≪≫ hc.coconePointUniqueUpToIso (colimit.isColimit _)⟩, fun x y hy => ?_⟩
  by_contra h
  refine notMem_support.2 (fun n => ?_) hy
  let e : (homologyAt y n).obj (E.inverse.obj (gradedPart M x)) ≅ (part (M n) {x.down}).obj ⟨y⟩ :=
    (GradedObject.eval n ⋙ (evaluation _ _).obj (⟨y⟩ : Discrete X)).mapIso
      (E.counitIso.app (gradedPart M x))
  exact ((isZero_part_iff _ _ _).2 (.inl h)).of_iso e

end VectorFamily

end ComplementaryLemmas
