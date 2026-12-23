import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.ComplementaryLemmas.DerivedCategory.Products
import Canon.Lemmas.ComplementaryLemmas.DerivedCategory.StupidTruncation
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.BoundedBelow
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.GradedObject.Single

/-!
# Right adjoints of derived functors on unbounded complexes

Let `F` be an additive functor from a Grothendieck abelian category to an abelian category in which
every monomorphism splits. If the right derived functor of `F` on bounded below complexes has a
right adjoint, so has the right derived functor on all complexes.

## Main results

* `ComplementaryLemmas.isLeftAdjoint_of_plus`
-/

universe w w₁ w₂ v v' u u'

open CategoryTheory Limits DerivedCategory Pretriangulated ComplexShape

noncomputable section

namespace ComplementaryLemmas

section Homology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w₁} A]

/-- The morphisms to an object bounded below by `b + 1` depend on the cohomology from degree `b`
on. -/
theorem bijective_comp_of_isIso_homologyFunctor {X Y : DerivedCategory A} (f : X ⟶ Y) {b : ℤ}
    (hf : ∀ n, b ≤ n → IsIso ((homologyFunctor A n).map f)) (S : DerivedCategory A)
    [S.IsGE (b + 1)] : Function.Bijective fun g : Y ⟶ S ↦ f ≫ g := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have : Z.IsLE (b - 1) := (isLE_iff _ _).2 fun n hn ↦ by
    have h₁ := hf n (by omega)
    have h₂ := hf (n + 1) (by omega)
    exact (HomologySequence.exact₃ _ hT n (n + 1)).isZero_X₂
      ((HomologySequence.epi_homologyMap_mor₁_iff _ hT n).1 h₁.epi_of_iso)
      ((HomologySequence.mono_homologyMap_mor₁_iff _ hT n (n + 1)).1 h₂.mono_of_iso)
  refine ⟨fun a a' ha ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨c : Z ⟶ S, hc⟩ := Triangle.yoneda_exact₂ _ hT (a - a')
      ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 ha))
    exact sub_eq_zero.1 (hc.trans ((congrArg (g ≫ ·) (TStructure.t.zero c (b - 1) (b + 1))).trans
      comp_zero))
  · have : TStructure.t.IsLE (Z⟦(-1 : ℤ)⟧) b := TStructure.t.isLE_shift Z (b - 1) (-1) b
    obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) a
      (TStructure.t.zero (X := Z⟦(-1 : ℤ)⟧) _ b (b + 1))
    exact ⟨c, hc.symm⟩

end Homology

section Graded

variable {B : Type u} [Category.{v} B] [Abelian B] (M : GradedObject ℤ B)

/-- The projection of a graded object to its part in one degree. -/
def toSinglePart (i : ℤ) : M ⟶ (GradedObject.single i).obj (M i) := fun j ↦
  if h : j = i then eqToHom (congrArg M h) ≫ (GradedObject.singleObjApplyIsoOfEq i (M i) j h).inv
  else 0

/-- A graded object is the product of its parts. -/
def isLimitSinglePart : IsLimit (Fan.mk M (toSinglePart M)) :=
  have h (i : ℤ) : toSinglePart M i i = (GradedObject.singleObjApplyIso i (M i)).inv := by
    simp [toSinglePart]
  Fan.IsLimit.mk _ (fun s j ↦ s.proj j j ≫ (GradedObject.singleObjApplyIso j (M j)).hom)
    (fun s i ↦ funext fun j ↦ by
      by_cases hj : j = i
      · subst hj
        exact (congrArg (_ ≫ ·) (h j)).trans ((Category.assoc _ _ _).trans
          ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _)))
      · exact (GradedObject.isInitialSingleObjApply i (M i) j hj).isZero.eq_of_tgt _ _)
    fun s m hm ↦ funext fun j ↦ (Iso.comp_inv_eq _).1
      ((congrArg (m j ≫ ·) (h j)).symm.trans (congrFun (hm j) j))

end Graded

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{w₁} A] {B : Type u'} [Category.{v'} B] [Abelian B]
  [HasDerivedCategory.{w₂} B] {F : A ⥤ B} [F.Additive]
  {T : DerivedCategory A ⥤ DerivedCategory B}
  (α : F.mapHomologicalComplex (up ℤ) ⋙ Q ⟶ Q ⋙ T)
  (hα : ∀ K : CochainComplex A ℤ, K.IsKInjective → IsIso (α.app K))

include hα

/-- If the right derived functor on bounded below complexes has a right adjoint, the right adjoint
of the right derived functor on all complexes is defined on bounded below complexes. -/
theorem rightAdjointObjIsDefined_of_plus [F.rightDerivedFunctorPlus.IsLeftAdjoint]
    (N : DerivedCategory.Plus B) : T.rightAdjointObjIsDefined (Plus.ι.obj N) := by
  let adj := Adjunction.ofIsLeftAdjoint F.rightDerivedFunctorPlus
  let S := F.rightDerivedFunctorPlus.rightAdjoint.obj N
  let i := rightDerivedPlusιIso α hα
  let ε : T.obj (Plus.ι.obj S) ⟶ Plus.ι.obj N := i.inv.app S ≫ Plus.ι.map (adj.counit.app N)
  have h₀ (K : DerivedCategory.Plus A) : Function.Bijective
      fun g : Plus.ι.obj K ⟶ Plus.ι.obj S ↦ T.map g ≫ ε := by
    refine (Function.Bijective.of_comp_iff _
      (Functor.FullyFaithful.ofFullyFaithful Plus.ι).homEquiv.bijective).1 ?_
    refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mp
      (((adj.homEquiv K N).symm.trans (Functor.FullyFaithful.ofFullyFaithful Plus.ι).homEquiv).trans
        (i.app K).homFromEquiv).bijective
    have e := i.inv.naturality g
    change i.inv.app K ≫ Plus.ι.map ((adj.homEquiv K N).symm g) = T.map (Plus.ι.map g) ≫ ε
    rw [adj.homEquiv_counit, Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _))
  have h (K : DerivedCategory A) : Function.Bijective
      fun g : K ⟶ Plus.ι.obj S ↦ T.map g ≫ ε := by
    obtain ⟨I, _, hI, ⟨e⟩⟩ := exists_fibrant_iso.{w₁, w} K
    obtain ⟨m, hm⟩ := N.property
    obtain ⟨s, hs⟩ := S.property
    let b := min m s - 2
    let I₀ := I.stupidTrunc (embeddingUpIntGE b)
    let ι₀ : I₀ ⟶ I := stupidTruncι I (embeddingUpIntGE b)
    have (n : ℤ) : Injective (I₀.X n) := injective_stupidTrunc I b n hI
    have := CochainComplex.isKInjective_of_injective I₀ b
    let K₀ : DerivedCategory.Plus A := ⟨Q.obj I₀, b, inferInstance⟩
    let t : Plus.ι.obj K₀ ⟶ K := Q.map ι₀ ≫ e.inv
    have ht (n : ℤ) (hn : b + 1 ≤ n) : IsIso ((homologyFunctor A n).map t) := by
      have : IsIso ((homologyFunctor A n).map (Q.map ι₀)) :=
        (NatIso.isIso_map_iff (homologyFunctorFactors A n) _).2
          (isIso_homologyMap_stupidTruncι I (𝟭 A) hn)
      rw [Functor.map_comp]
      infer_instance
    have ht' (n : ℤ) (hn : b + 1 ≤ n) : IsIso ((homologyFunctor B n).map (T.map t)) := by
      have h₁ : IsIso ((homologyFunctor B n).map
          (Q.map ((F.mapHomologicalComplex (up ℤ)).map ι₀))) :=
        (NatIso.isIso_map_iff (homologyFunctorFactors B n) _).2
          (isIso_homologyMap_stupidTruncι I F hn)
      have := hα I₀ inferInstance
      have := hα I inferInstance
      have e := congrArg (homologyFunctor B n).map (α.naturality ι₀)
      rw [Functor.map_comp, Functor.map_comp] at e
      have h₂ : IsIso ((homologyFunctor B n).map (T.map (Q.map ι₀))) :=
        @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ inferInstance
          (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁ inferInstance) e.symm
      rw [Functor.map_comp, Functor.map_comp]
      infer_instance
    have : TStructure.t.IsGE (Plus.ι.obj N) m := hm
    have : TStructure.t.IsGE (Plus.ι.obj S) s := hs
    have : (Plus.ι.obj N).IsGE (b + 1 + 1) := TStructure.t.isGE_of_ge _ _ m (by omega)
    have : (Plus.ι.obj S).IsGE (b + 1 + 1) := TStructure.t.isGE_of_ge _ _ s (by omega)
    refine (Function.Bijective.of_comp_iff'
      (bijective_comp_of_isIso_homologyFunctor _ ht' _) _).1 ?_
    refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mp
      ((h₀ K₀).comp (bijective_comp_of_isIso_homologyFunctor t ht _))
    simp
  exact Functor.RepresentableBy.isRepresentable (Y := Plus.ι.obj S)
    { homEquiv := fun {K} ↦ Equiv.ofBijective _ (h K)
      homEquiv_comp := fun {K K'} f g ↦ by simp }

/-- If the right derived functor on bounded below complexes has a right adjoint, and the target is
split, the right derived functor on all complexes has a right adjoint. -/
theorem isLeftAdjoint_of_plus [SplitMonoCategory B] [F.rightDerivedFunctorPlus.IsLeftAdjoint] :
    T.IsLeftAdjoint := by
  refine Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top (funext fun N ↦ eq_true ?_)
  have := isEquivalence_ofGradedObject_comp_Q B
  let E := HomologicalComplex.ofGradedObject B (up ℤ) ⋙ Q
  let M := E.objPreimage N
  let e : E.obj M ≅ N := E.objObjPreimageIso N
  have := hasProductsOfShape_derivedCategory.{w₁, w} (A := A) (J := ℤ)
  have hi (i : ℤ) : CochainComplex.IsStrictlyGE
      ((HomologicalComplex.ofGradedObject B (up ℤ)).obj ((GradedObject.single i).obj (M i))) i :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun j hj ↦
      (GradedObject.isInitialSingleObjApply i (M i) j hj.ne).isZero
  have h : (T.op ⋙ yoneda.obj (E.obj M)).IsRepresentable :=
    Functor.rightAdjointObjIsDefined_of_isLimit (isLimitOfPreserves E (isLimitSinglePart M))
      fun i ↦ rightAdjointObjIsDefined_of_plus α hα
        ⟨E.obj ((GradedObject.single i.as).obj (M i.as)), i.as,
          have := hi i.as
          inferInstanceAs (TStructure.t.IsGE (Q.obj ((HomologicalComplex.ofGradedObject B
            (up ℤ)).obj ((GradedObject.single i.as).obj (M i.as)))) i.as)⟩
  exact isRepresentable_of_natIso (T.op ⋙ yoneda.obj (E.obj M))
    (Functor.isoWhiskerLeft T.op (yoneda.mapIso e))

end ComplementaryLemmas
