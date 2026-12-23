import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.AdjointFibrant
import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Canon.Lemmas.MicrolocalSheaf.KInjectiveHom
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint

/-!
# Right adjoints of functors of derived categories

Let `l` be a functor of cochain complexes with a right adjoint `r`, and let `l` preserve
monomorphisms and quasi-isomorphisms. Then the functor that `l` induces on derived categories has a
right adjoint: its value at a K-injective complex `I` of injective objects is `r I`.

## Main results

* `CochainComplex.bijective_comp_counit`: the universal property of `r I` in the derived category.
* `CochainComplex.isLeftAdjoint_derived`: the right adjoint exists.
* `CategoryTheory.Adjunction.exists_bijective_map_comp`: right derived functors of bounded below
  complexes, as values of the right adjoint.
-/

universe w v v' u u'

open CategoryTheory Limits DerivedCategory ZeroObject

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {l : CochainComplex A ℤ ⥤ CochainComplex B ℤ} {r : CochainComplex B ℤ ⥤ CochainComplex A ℤ}

/-- The right adjoint preserves K-injective complexes of injective objects. -/
theorem isKInjective_map_rightAdjoint (adj : l ⊣ r) [l.PreservesMonomorphisms]
    (hl : ∀ ⦃K L : CochainComplex A ℤ⦄ (f : K ⟶ L), QuasiIso f → QuasiIso (l.map f))
    {I : CochainComplex B ℤ} [I.IsKInjective] (hI : ∀ n, Injective (I.X n)) :
    (r.obj I).IsKInjective ∧ ∀ n, Injective ((r.obj I).X n) := by
  rw [← rlp_zero_iff_isKInjective]
  intro K L i hi
  have : Mono i := hi.1
  have h := rlp_of_isKInjective I hI (l.map i) ⟨inferInstance, hl i hi.2⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' : CommSq ((adj.homEquiv K I).symm t) (l.map i) (0 : I ⟶ 0) 0 := ⟨by simp⟩
  refine ⟨⟨⟨adj.homEquiv L I sq'.lift, ?_, (isZero_zero _).eq_of_tgt _ _⟩⟩⟩
  rw [← adj.homEquiv_naturality_left, sq'.fac_left, Equiv.apply_symm_apply]

variable [HasDerivedCategory A] [HasDerivedCategory B]
  {F : DerivedCategory A ⥤ DerivedCategory B} (e : Q ⋙ F ≅ l ⋙ Q)

include e in
/-- A functor of complexes that induces a functor of derived categories preserves
quasi-isomorphisms. -/
theorem quasiIso_map_of_iso ⦃K L : CochainComplex A ℤ⦄ (f : K ⟶ L) (_ : QuasiIso f) :
    QuasiIso (l.map f) := by
  rw [← isIso_Q_map_iff_quasiIso]
  exact (NatIso.isIso_map_iff e f).1 (inferInstanceAs (IsIso (F.map (Q.map f))))

variable [IsGrothendieckAbelian.{w} B] (adj : l ⊣ r) [l.PreservesMonomorphisms]

/-- In the derived category, the value of the right adjoint at a K-injective complex of injective
objects has the universal property of a right adjoint. -/
theorem bijective_comp_counit {I : CochainComplex B ℤ} [I.IsKInjective]
    (hI : ∀ n, Injective (I.X n)) (N : DerivedCategory A) :
    Function.Bijective fun f : N ⟶ Q.obj (r.obj I) ↦
      F.map f ≫ e.hom.app (r.obj I) ≫ Q.map (adj.counit.app I) := by
  have := (isKInjective_map_rightAdjoint adj (quasiIso_map_of_iso e) hI).1
  suffices h : ∀ K : CochainComplex A ℤ, Function.Bijective fun f : Q.obj K ⟶ Q.obj (r.obj I) ↦
      F.map f ≫ e.hom.app (r.obj I) ≫ Q.map (adj.counit.app I) by
    let a := Q.objObjPreimageIso N
    have hf (f : N ⟶ Q.obj (r.obj I)) : F.map f = F.map a.inv ≫ F.map (a.hom ≫ f) := by
      rw [← F.map_comp, a.inv_hom_id_assoc]
    simp only [hf, Category.assoc]
    exact (F.mapIso a).homFromEquiv.bijective.comp ((h _).comp a.symm.homFromEquiv.bijective)
  intro K
  have key (g : K ⟶ r.obj I) : F.map (Q.map g) ≫ e.hom.app (r.obj I) ≫ Q.map (adj.counit.app I) =
      e.hom.app K ≫ Q.map ((adj.homEquiv K I).symm g) := by
    rw [Adjunction.homEquiv_counit, Q.map_comp]
    exact e.hom.naturality_assoc g _
  constructor
  · intro f f' h
    obtain ⟨g, rfl⟩ := Q_map_surjective_of_isKInjective _ _ f
    obtain ⟨g', rfl⟩ := Q_map_surjective_of_isKInjective _ _ f'
    dsimp only at h ⊢
    rw [key, key, cancel_epi] at h
    have h' : Nonempty (Homotopy ((adj.homEquiv K I).symm g) ((adj.homEquiv K I).symm g')) := by
      refine ⟨HomotopyCategory.homotopyOfEq _ _ (sub_eq_zero.1 ?_)⟩
      rw [← Functor.map_sub, ← Q_map_eq_zero_iff_of_isKInjective, Functor.map_sub, h, sub_self]
    rw [← (adj.homEquiv K I).apply_symm_apply g, ← (adj.homEquiv K I).apply_symm_apply g',
      Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Q.map_comp, Q.map_comp,
      Q_map_rightAdjoint_eq adj hI h'.some]
  · intro f
    obtain ⟨g, hg⟩ := Q_map_surjective_of_isKInjective _ I (inv (e.hom.app K) ≫ f)
    refine ⟨Q.map (adj.homEquiv K I g), ?_⟩
    dsimp only at hg ⊢
    rw [key, Equiv.symm_apply_apply, hg, IsIso.hom_inv_id_assoc]

include e adj in
/-- A functor of derived categories that is induced by a functor of complexes with a right adjoint,
preserving monomorphisms, has a right adjoint. -/
theorem isLeftAdjoint_derived : F.IsLeftAdjoint := by
  refine Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top (top_unique fun M _ ↦ ?_)
  obtain ⟨R, η, hR⟩ := exists_functorial_kInjective_resolution.{w} B
  let K := Q.objPreimage M
  have := (hR K).2.1
  have := (hR K).2.2.1
  let a : Q.obj (R.obj K) ≅ M := (asIso (Q.map (η.app K))).symm ≪≫ Q.objObjPreimageIso M
  let h : (F.op ⋙ yoneda.obj (Q.obj (R.obj K))).RepresentableBy (Q.obj (r.obj (R.obj K))) :=
    { homEquiv {N} := .ofBijective _ (bijective_comp_counit e adj (hR K).2.2.2 N)
      homEquiv_comp f g := by simp }
  exact (h.ofIso (Functor.isoWhiskerLeft F.op (yoneda.mapIso a))).isRepresentable

end CochainComplex

namespace CategoryTheory.Adjunction

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A] {B : Type u'}
  [Category.{v'} B] [Abelian B] [HasDerivedCategory B] [IsGrothendieckAbelian.{w} B]
  [EnoughInjectives B] {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [F.Additive]

/-- The right derived functor of the right adjoint of an exact functor has the universal property
of a right adjoint for unbounded complexes too. -/
theorem exists_bijective_map_comp (adj : G ⊣ F) (Y : DerivedCategory.Plus B) :
    ∃ c : G.mapDerivedCategory.obj (F.rightDerivedFunctorPlus.obj Y).obj ⟶ Y.obj,
      ∀ N, Function.Bijective fun φ : N ⟶ (F.rightDerivedFunctorPlus.obj Y).obj ↦
        G.mapDerivedCategory.map φ ≫ c := by
  let L := (Plus.modelFunctor B).objPreimage Y
  let e : (Plus.modelFunctor B).obj L ≅ Y := (Plus.modelFunctor B).objObjPreimageIso Y
  let I : CochainComplex B ℤ := ((InjectiveObject.ι B).mapHomotopyCategoryPlus.obj L).obj.as
  have hI (n : ℤ) : Injective (I.X n) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n, I.IsStrictlyGE n := (HomotopyCategory.plus_quotient_obj_iff _).1
    ((InjectiveObject.ι B).mapHomotopyCategoryPlus.obj L).2
  have := I.isKInjective_of_injective n
  let a : (F.rightDerivedFunctorPlus.obj Y).obj ≅
      Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    Plus.ι.mapIso ((F.rightDerivedFunctorPlus.mapIso e).symm ≪≫ F.rightDerivedModelIso.app L)
  let b : Q.obj I ≅ Y.obj := Plus.ι.mapIso e
  refine ⟨G.mapDerivedCategory.map a.hom ≫ (G.mapDerivedCategoryFactors.hom.app _ ≫
    Q.map (adj.mapComplexes.counit.app I)) ≫ b.hom, fun N ↦ ?_⟩
  have h := b.homToEquiv.bijective.comp ((CochainComplex.bijective_comp_counit
    G.mapDerivedCategoryFactors adj.mapComplexes hI N).comp a.homToEquiv.bijective)
  exact (congrArg Function.Bijective (funext fun φ ↦ by simp [Iso.homToEquiv])).mp h

end CategoryTheory.Adjunction
