import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Maps to modules

Maps between a complex with one cohomology module and a module are maps of this module, and their
kernels are images of projective modules.
-/

universe u

open CategoryTheory Limits

namespace DerivedCategory

variable {D : Type u} [Ring D] [HasDerivedCategory.{u} (ModuleCat.{u} D)]

/-- The kernel of a map `f` from a complex with one cohomology module to a module is the image of a
map `κ` from a projective module with `κ ≫ f = 0`. -/
theorem exists_presentation {L : DerivedCategory (ModuleCat.{u} D)} [L.IsGE 0] [L.IsLE 0]
    {C : ModuleCat.{u} D} (f : L ⟶ (singleFunctor _ 0).obj C) :
    ∃ (P : ModuleCat.{u} D) (_ : Projective P) (κ : (singleFunctor _ 0).obj P ⟶ L), κ ≫ f = 0 ∧
      ∀ x, ((homologyFunctor _ 0).map f).hom x = 0 →
        ∃ y, ((homologyFunctor _ 0).map κ).hom y = x := by
  obtain ⟨M, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE L 0
  obtain ⟨g, hg⟩ := (singleFunctor _ 0).map_surjective (i.inv ≫ f)
  let H := homologyFunctor (ModuleCat.{u} D) 0
  let j := singleFunctorCompHomologyFunctorIso (ModuleCat.{u} D) 0
  let K := LinearMap.ker g.hom
  let s : Projective.over (ModuleCat.of D K) ⟶ M :=
    Projective.π (ModuleCat.of D K) ≫ ModuleCat.ofHom K.subtype
  refine ⟨Projective.over (ModuleCat.of D K), inferInstance, (singleFunctor _ 0).map s ≫ i.inv,
    ?_, fun x hx => ?_⟩
  · have h : s ≫ g = 0 := by
      rw [Category.assoc, show ModuleCat.ofHom K.subtype ≫ g = 0 from
        ModuleCat.hom_ext (LinearMap.ext fun x => x.2), comp_zero]
    rw [Category.assoc, ← hg, ← Functor.map_comp, h, Functor.map_zero]
  · have h₁ : (H.map i.hom ≫ j.hom.app M) ≫ g = H.map f ≫ j.hom.app C := by
      rw [Category.assoc, ← show _ = j.hom.app M ≫ g from j.hom.naturality g]
      rw [← Category.assoc]
      refine congrArg (· ≫ j.hom.app C) ((H.map_comp _ _).symm.trans (congrArg H.map ?_))
      rw [hg, Iso.hom_inv_id_assoc]
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (Projective.π (ModuleCat.of D K))).1
      inferInstance ⟨(H.map i.hom ≫ j.hom.app M).hom x, (ConcreteCategory.congr_hom h₁ x).trans
        ((congrArg (j.hom.app C).hom hx).trans (map_zero _))⟩
    have h₂ : j.inv.app _ ≫ H.map ((singleFunctor _ 0).map s ≫ i.inv) =
        s ≫ j.inv.app M ≫ H.map i.inv := by
      rw [H.map_comp, ← Category.assoc]
      exact (congrArg (· ≫ H.map i.inv) (j.inv.naturality s).symm).trans (Category.assoc _ _ _)
    refine ⟨(j.inv.app _).hom z, (ConcreteCategory.congr_hom h₂ z).trans ?_⟩
    have h₃ : (H.map i.hom ≫ j.hom.app M) ≫ j.inv.app M ≫ H.map i.inv = 𝟙 (H.obj L) := by
      simp [← H.map_comp]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom h₃ x)
    exact congrArg (j.inv.app M ≫ H.map i.inv).hom (congrArg Subtype.val hz)

/-- A map `r` out of the cohomology module of a complex with one cohomology module comes from a map
of complexes. -/
theorem exists_map_of_homology {L : DerivedCategory (ModuleCat.{u} D)} [L.IsGE 0] [L.IsLE 0]
    {C : ModuleCat.{u} D} (r : (homologyFunctor (ModuleCat.{u} D) 0).obj L ⟶ C) :
    ∃ f : L ⟶ (singleFunctor _ 0).obj C, ∀ x,
      ((homologyFunctor _ 0).map f).hom x = 0 ↔ r.hom x = 0 := by
  obtain ⟨M, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE L 0
  let H := homologyFunctor (ModuleCat.{u} D) 0
  let j := singleFunctorCompHomologyFunctorIso (ModuleCat.{u} D) 0
  let e : H.obj L ≅ M := H.mapIso i ≪≫ j.app M
  have h : H.map (i.hom ≫ (singleFunctor _ 0).map (e.inv ≫ r)) ≫ j.hom.app _ = r := by
    rw [H.map_comp, Category.assoc]
    refine (congrArg (H.map i.hom ≫ ·) (j.hom.naturality (e.inv ≫ r))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (e.hom_inv_id_assoc r)
  refine ⟨i.hom ≫ (singleFunctor _ 0).map (e.inv ≫ r), fun x => ?_⟩
  refine Iff.trans ?_ (iff_of_eq (congrArg (· = 0) (ConcreteCategory.congr_hom h x)))
  exact (map_eq_zero_iff _ (j.app C).toLinearEquiv.injective).symm

/-- A map `u` to the cohomology module of a complex with one cohomology module comes from a map of
complexes, and this is zero after a map to a module if `u` is. -/
theorem exists_map_to_homology {L : DerivedCategory (ModuleCat.{u} D)} [L.IsGE 0] [L.IsLE 0]
    {K : ModuleCat.{u} D} (u : K ⟶ (homologyFunctor (ModuleCat.{u} D) 0).obj L) :
    ∃ κ : (singleFunctor _ 0).obj K ⟶ L,
      (∀ x, (∃ y, u.hom y = x) → ∃ y, ((homologyFunctor _ 0).map κ).hom y = x) ∧
        ∀ (C : ModuleCat.{u} D) (f : L ⟶ (singleFunctor _ 0).obj C),
          u ≫ (homologyFunctor _ 0).map f = 0 → κ ≫ f = 0 := by
  obtain ⟨M, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE L 0
  let H := homologyFunctor (ModuleCat.{u} D) 0
  let j := singleFunctorCompHomologyFunctorIso (ModuleCat.{u} D) 0
  let e : H.obj L ≅ M := H.mapIso i ≪≫ j.app M
  let κ : (singleFunctor _ 0).obj K ⟶ L := (singleFunctor _ 0).map (u ≫ e.hom) ≫ i.inv
  have h : j.inv.app K ≫ H.map κ = u := by
    have h₁ : j.inv.app K ≫ H.map ((singleFunctor _ 0).map (u ≫ e.hom)) =
      (u ≫ e.hom) ≫ j.inv.app M := (j.inv.naturality (u ≫ e.hom)).symm
    rw [H.map_comp, ← Category.assoc, h₁, Category.assoc, Category.assoc]
    exact (congrArg (u ≫ ·) e.hom_inv_id).trans (Category.comp_id u)
  refine ⟨κ, ?_, fun C f hf => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(j.inv.app K).hom x, ConcreteCategory.congr_hom h x⟩
  obtain ⟨g, hg⟩ := (singleFunctor _ 0).map_surjective (κ ≫ f)
  have h₂ : j.inv.app K ≫ H.map (κ ≫ f) = 0 := by
    rw [H.map_comp, ← Category.assoc, h, hf]
  rw [← hg] at h₂ ⊢
  have h₃ : g ≫ j.inv.app C = 0 := (j.inv.naturality g).trans h₂
  have h₄ : g = 0 := (cancel_mono (j.symm.app C).hom).1 (h₃.trans zero_comp.symm)
  rw [h₄, Functor.map_zero]

end DerivedCategory
