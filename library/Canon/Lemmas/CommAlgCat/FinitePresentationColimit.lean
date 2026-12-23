/-
Maps out of algebras of finite presentation into filtered colimits of algebras.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.Under.Limits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Finitely presented algebras and filtered colimits of algebras

For a filtered colimit `B` of algebras `B_j` over `k`, a map to `B` from an algebra of finite
presentation over a stage comes from a later stage, and two maps from one of finite type that
agree in `B` agree at a later stage.

## Main results

* `CommAlgCat.exists_stage_of_finitePresentation`
* `CommAlgCat.exists_stage_over_of_finitePresentation`
* `CommAlgCat.exists_stage_eq_of_finiteType`
-/

noncomputable section

universe w u

open CategoryTheory Limits

namespace CommAlgCat

variable {k : Type u} [CommRing k] {J : Type w} [Category.{u} J] [IsFiltered J]
  [EssentiallySmall.{u} J]
  {F : J ⥤ CommAlgCat.{u} k} {c : Cocone F}

/-- The forgetful functor from rings preserves colimits of a filtered shape that is essentially
small. -/
theorem preservesColimitsOfShape_forget_commRingCat :
    PreservesColimitsOfShape J (forget CommRingCat.{u}) :=
  have := IsFiltered.of_equivalence (equivSmallModel.{u} J)
  preservesColimitsOfShape_of_equiv (equivSmallModel.{u} J).symm _

/-- The underlying rings of a filtered colimit of algebras form a colimit. -/
def isColimitRings (hc : IsColimit c) :
    IsColimit ((forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).mapCocone c) :=
  have := IsFiltered.isConnected J
  isColimitOfPreserves ((commAlgCatEquivUnder (.of k)).functor ⋙ Under.forget _) hc

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] {i : J}

/-- The rings after a stage as a diagram under an algebra with a map to it. -/
def underStageRings (F : J ⥤ CommAlgCat.{u} k) (a : R →ₐ[k] F.obj i) :
    (Functor.const (Under i)).obj (CommRingCat.of R) ⟶
      Under.forget i ⋙ (F ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u}) where
  app j := CommRingCat.ofHom (((F.map j.hom).hom.comp a) : R →ₐ[k] _).toRingHom
  naturality j j' m := by
    ext x
    exact (congr(CommAlgCat.Hom.hom (F.map $(Under.w m)) (a x))).symm.trans
      (congr(CommAlgCat.Hom.hom $(F.map_comp j.hom m.right) (a x)))

/-- **A map from an algebra of finite presentation over a stage comes from a later stage.** -/
theorem exists_stage_over_of_finitePresentation (hc : IsColimit c) [Algebra.FinitePresentation R S]
    {a : R →ₐ[k] F.obj i} (g : S →ₐ[k] c.pt)
    (hg : ∀ r, g (algebraMap R S r) = (c.ι.app i).hom (a r)) :
    ∃ (j : J) (f : i ⟶ j) (g' : S →ₐ[k] F.obj j),
      (∀ r, g' (algebraMap R S r) = (F.map f).hom (a r)) ∧
        ∀ s, (c.ι.app j).hom (g' s) = g s := by
  have := preservesColimitsOfShape_forget_commRingCat (J := J)
  obtain ⟨j, g', h₁, h₂⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    (CommRingCat.of R) _ (underStageRings F a) (CommRingCat.ofHom (algebraMap R S)) _
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) _).symm (isColimitRings hc))
    (RingHom.finitePresentation_algebraMap.mpr inferInstance) (CommRingCat.ofHom g.toRingHom)
    fun j => by
      ext x
      exact (hg x).trans (congr(CommAlgCat.Hom.hom $(c.w j.hom) (a x))).symm
  have hr : ∀ r, g' (algebraMap R S r) = (F.map j.hom).hom (a r) := fun r => congr($(h₁).hom r)
  refine ⟨j.right, j.hom, { g'.hom with commutes' := fun x => ?_ }, hr,
    fun s => congr($(h₂).hom s).symm⟩
  show g' (algebraMap k S x) = _
  rw [IsScalarTower.algebraMap_apply k R S]
  exact (hr _).trans ((congrArg _ (a.commutes x)).trans ((F.map j.hom).hom.commutes x))

/-- **A map from an algebra of finite presentation comes from a stage.** -/
theorem exists_stage_of_finitePresentation (hc : IsColimit c) [Algebra.FinitePresentation k S]
    (g : S →ₐ[k] c.pt) : ∃ (j : J) (g' : S →ₐ[k] F.obj j), ∀ s, (c.ι.app j).hom (g' s) = g s := by
  obtain ⟨i⟩ := IsFiltered.nonempty (C := J)
  obtain ⟨j, -, g', -, h⟩ := exists_stage_over_of_finitePresentation hc
    (a := Algebra.ofId k (F.obj i)) g fun r => (g.commutes r).trans ((c.ι.app i).hom.commutes r).symm
  exact ⟨j, g', h⟩

omit [IsScalarTower k R S] in
/-- **Two maps from an algebra of finite type that agree in the colimit agree at a later
stage.** -/
theorem exists_stage_eq_of_finiteType (hc : IsColimit c) [Algebra.FiniteType R S]
    {a : R →ₐ[k] F.obj i} (g g' : S →ₐ[k] F.obj i)
    (hg : ∀ r, g (algebraMap R S r) = a r) (hg' : ∀ r, g' (algebraMap R S r) = a r)
    (h : ∀ s, (c.ι.app i).hom (g s) = (c.ι.app i).hom (g' s)) :
    ∃ (j : J) (f : i ⟶ j), ∀ s, (F.map f).hom (g s) = (F.map f).hom (g' s) := by
  have := preservesColimitsOfShape_forget_commRingCat (J := J)
  obtain ⟨j, f, f', e⟩ := RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit
    (CommRingCat.of R) _ (underStageRings F a) (CommRingCat.ofHom (algebraMap R S)) _
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) _).symm (isColimitRings hc))
    (RingHom.finiteType_algebraMap.mpr inferInstance).essFiniteType
    (i := Under.mk (𝟙 i)) (CommRingCat.ofHom g.toRingHom) (by
      ext x
      exact (hg x).trans (congr(CommAlgCat.Hom.hom $(F.map_id i) (a x))).symm)
    (j := Under.mk (𝟙 i)) (CommRingCat.ofHom g'.toRingHom) (by
      ext x
      exact (hg' x).trans (congr(CommAlgCat.Hom.hom $(F.map_id i) (a x))).symm)
    (by ext s; exact h s)
  have hf : f.right = f'.right := by
    have h₁ := Under.w f
    have h₂ := Under.w f'
    simp only [Under.mk_hom, Category.id_comp] at h₁ h₂
    rw [h₁, h₂]
  exact ⟨j.right, f.right, fun s => congr($(e).hom s).trans (by rw [hf]; rfl)⟩

end CommAlgCat

end
