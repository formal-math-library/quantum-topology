/-
The associated bundle functor of a torsor is exact.
-/
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.ShortExact
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorSections
import Canon.Lemmas.Comodule.Exact

/-!
# Exactness of the associated bundle functor

A short exact sequence of representations gives, on the equivariant sections over any open, a
left exact sequence, since tensoring over a field is exact. Over an affine open set of the base
of a torsor it is exact on the right as well, by faithfully flat descent, so the sequence of
associated bundles is short exact.

## Main results

* `ClassicalLanglands.IsTorsorAction.shortExact_associatedBundle`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct AlgebraicGeometry Opposite

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y P : Scheme.{u}} {f : Y ⟶ Spec (.of k)} {π : P ⟶ Y}
  {α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P}
  {hα : α ≫ π = pullback.fst _ _ ≫ π}

/-- Left exactness on sections: an equivariant section killed by the second map comes from an
equivariant section. -/
theorem exists_equivariantMap_eq {U V W : FDComod.{u, u} k H} (i : U ⟶ V) (p : V ⟶ W)
    (hi : Function.Injective (FDComod.Hom.toLinearMap i))
    (hex : Function.Exact (FDComod.Hom.toLinearMap i) (FDComod.Hom.toLinearMap p)) (O : Y.Opens)
    (s : equivariantSections f π α hα V O)
    (hs : equivariantMap f π α hα p O s = 0) :
    ∃ r : equivariantSections f π α hα U O, equivariantMap f π α hα i O r = s := by
  obtain ⟨r, hr⟩ := (Module.Flat.lTensor_exact (M := totalSections f π O) hex s.1).1
    (congrArg Subtype.val hs)
  have hinj : Function.Injective
      ((FDComod.Hom.toLinearMap i).lTensor (productSections (H := H) f π O)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hi
  refine ⟨⟨r, hinj ?_⟩, Subtype.ext hr⟩
  rw [← (twist_natural f π α hα i O r).1, ← (twist_natural f π α hα i O r).2, hr]
  exact s.2

/-- The associated bundle functor takes zero maps to zero maps. -/
instance : (associatedBundleFunctor f π α hα).PreservesZeroMorphisms where
  map_zero V W := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun O => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext ?_)
    exact LinearMap.congr_fun
      (LinearMap.lTensor_zero (M := totalSections f π O.unop) (N := V) (P := W)) s.1

attribute [local instance] totalAlgebra

/-- The equivariant elements form a group. -/
local instance (priority := high) {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra k B] {V : Type*} [AddCommGroup V] [Module k V] [SMulCommClass k A B]
    (N : Submodule A (B ⊗[k] V)) : AddCommGroup N :=
  Submodule.addCommGroup N

namespace IsTorsorAction

variable (hT : IsTorsorAction f π α hα)

include hT

/-- Over an affine open set, a surjective map of representations is surjective on equivariant
sections. -/
theorem surjective_equivariantMap {V W : FDComod.{u, u} k H} (p : V ⟶ W)
    (hp : Function.Surjective (FDComod.Hom.toLinearMap p)) {O : Y.Opens} (hO : IsAffineOpen O) :
    Function.Surjective (equivariantMap f π α hα p O) := by
  have := hT.isAffineHom
  have := hT.faithfullyFlat_totalSections hO
  let ρ := coactionMap f π α hα hO
  let g := FDComod.Hom.toLinearMap p
  have hg : g.rTensor H ∘ₗ (comodOfFDComod V).coact = (comodOfFDComod W).coact ∘ₗ g :=
    (FDComod.Hom.comm p).symm
  let A := overSections f O
  let B := totalSections f π O
  let l := (AlgebraTensorModule.lTensor A B g).restrict
    fun _ => (comodOfFDComod V).map_mem_equivariantElements ρ (δ' := comodOfFDComod W) hg
  have hbij (Z : FDComod.{u, u} k H) :=
    (comodOfFDComod Z).bijective_liftBaseChange_equivariantElements ρ
      (hT.assoc_rTensor_coactionMap hO) (hT.rid_counit_coactionMap hO) (hT.bijective_shearMap hO)
  have hl : Function.Surjective l := by
    refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective A B l).1 ?_
    have hsq : ∀ z, ((comodOfFDComod W).equivariantElements ρ).subtype.liftBaseChange B
        (l.lTensor B z) = AlgebraTensorModule.lTensor B B g
          (((comodOfFDComod V).equivariantElements ρ).subtype.liftBaseChange B z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul b m =>
        simp only [LinearMap.lTensor_tmul]
        exact ((AlgebraTensorModule.lTensor B B g).map_smul b (m : B ⊗[k] V)).symm
    intro z
    obtain ⟨w, hw⟩ := (LinearMap.lTensor_surjective B hp)
      (((comodOfFDComod W).equivariantElements ρ).subtype.liftBaseChange B z)
    obtain ⟨y, rfl⟩ := (hbij V).2 w
    exact ⟨y, (hbij W).1 ((hsq y).trans hw)⟩
  intro s
  obtain ⟨r, hr⟩ := hl ⟨s.1, (mem_equivariantSections_iff f π α hα hO W _).1 s.2⟩
  exact ⟨⟨r.1, (mem_equivariantSections_iff f π α hα hO V _).2 r.2⟩,
    Subtype.ext (congrArg Subtype.val hr :)⟩

/-- **The associated bundle functor of a torsor is exact.** -/
theorem shortExact_associatedBundle (S : ShortComplex (FDComod.{u, u} k H)) (hS : S.ShortExact) :
    (S.map (associatedBundleFunctor f π α hα)).ShortExact := by
  have hi : Function.Injective (FDComod.Hom.toLinearMap S.f) :=
    (FDComod.mono_iff_injective S.f).1 hS.mono_f
  have hp : Function.Surjective (FDComod.Hom.toLinearMap S.g) :=
    (FDComod.epi_iff_surjective S.g).1 hS.epi_g
  have hex : Function.Exact (FDComod.Hom.toLinearMap S.f) (FDComod.Hom.toLinearMap S.g) :=
    LinearMap.exact_iff.2 (FDComod.range_eq_ker_of_shortExact hS).symm
  refine SheafOfModules.shortExact_of_sections _ (fun O => ?_) (fun O s hs => ?_)
    (fun O s x hx => ?_)
  · intro a b h
    exact Subtype.ext (Module.Flat.lTensor_preserves_injective_linearMap
      (M := totalSections f π O.unop) _ hi (congrArg Subtype.val h))
  · exact exists_equivariantMap_eq S.f S.g hi hex O.unop s hs
  · obtain ⟨W, hW, hxW, hWO⟩ := exists_isAffineOpen_mem_and_subset (X := Y) hx
    exact ⟨W, hWO, hxW, hT.surjective_equivariantMap S.g hp hW _⟩

end IsTorsorAction

end ClassicalLanglands
