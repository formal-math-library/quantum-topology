import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric
import Canon.Lemmas.CategoryTheory.Monoidal.Fusion.FluxSVec
import Canon.Models.SVecRepZ2

/-!
# Checks for braided fusion categories over a symmetric fusion category

The toric code times super vector spaces, with super vector spaces as its pure parities, is a
non-degenerate braided fusion category over super vector spaces which is not symmetric. Super
vector spaces times the representations of `ℤ/2` are a degenerate one.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory PointedFusion FluxSVec
open scoped PointedFusion.HMat PointedFusion.GMat

namespace OverSymmetricSanity

attribute [local instance] FluxSVec.repZ2Symmetric FluxSVec.fermionBraided

/-- Relabelling by pure parities loses no morphism. -/
def fermionFullyFaithful : fermion.FullyFaithful where
  preimage f := ⟨f.1, fun a b h => f.2 a b fun e => h (congrArg (fun g => g.2.2) e)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The toric code times super vector spaces, over super vector spaces. -/
def fluxOverSVec : BraidedFusionCatOver.{0, 0, 1, 0, 1} ℂ SVecFD :=
  have : fermion.Full := fermionFullyFaithful.full
  have : fermion.Faithful := fermionFullyFaithful.faithful
  { carrier := Flux
    η := { toFunctor := fermion, obj_mem_mugerCenter := mugerCenter_fermion_obj } }

/-- An object of `Flux` is transparent only if all its degrees are pure parities. -/
theorem deg_of_mem_mugerCenter {X : Flux} (h : mugerCenter Flux X) (a : X.X.ι) :
    (X.deg a).1 = 0 ∧ (X.deg a).2.1 = 0 := by
  have hd : ∀ g : Deg, (∀ y, sign.b g y * sign.b y g = 1) → g.1 = 0 ∧ g.2.1 = 0 := by decide
  refine hd _ fun y => ?_
  have h' := congrFun (congrFun (congrArg Subtype.val (h (GMat.simpleObj sign y)))
    (a, PUnit.unit)) (a, PUnit.unit)
  rw [GMat.monodromy_val, GMat.id_val, HMat.id_apply] at h'
  simp only [HMat.wperm, id, if_true, GMat.bc] at h'
  exact_mod_cast h'

/-- The Müger centre of the example is exactly the image of super vector spaces, so it is
non-degenerate over them; the odd pure charge is not transparent, so it is not symmetric. -/
theorem exists_nondegenerate_not_symmetric :
    ∃ N : NondegenerateBraidedFusionCatOver.{0, 0, 1, 0, 1} ℂ SVecFD,
      ∃ X : N.carrier, ¬ mugerCenter N.carrier X :=
  ⟨{ toBraidedFusionCatOver := fluxOverSVec
     mugerCenter_le_essImage := fun (X : Flux) h =>
      ⟨⟨X.X, fun a => (X.deg a).2.2⟩, ⟨idMat fun a => Prod.ext
        (deg_of_mem_mugerCenter h a).1.symm
        (Prod.ext (deg_of_mem_mugerCenter h a).2.symm rfl)⟩⟩ },
    charge.obj RepZ2FD.odd, not_mugerCenter_charge_odd⟩

/-- Super vector spaces times the representations of `ℤ/2`, over super vector spaces, are not
non-degenerate: the sign representation is transparent and does not come from super vector
spaces. -/
theorem exists_degenerate :
    ∃ C : BraidedFusionCatOver.{0, 0, 1, 0, 1} ℂ SVecFD,
      ∀ N : NondegenerateBraidedFusionCatOver.{0, 0, 1, 0, 1} ℂ SVecFD,
        N.toBraidedFusionCatOver ≠ C := by
  have : SVecRepZ2.braidedOver.toFunctor.Full :=
    ⟨fun g => SVecRepZ2.incl_map_surjective g⟩
  have : SVecRepZ2.braidedOver.toFunctor.Faithful :=
    ⟨fun e => SVecRepZ2.incl_map_injective e⟩
  refine ⟨{ carrier := SVecRepZ2.Cat, η := SVecRepZ2.braidedOver }, fun N h => ?_⟩
  obtain ⟨N, hN⟩ := N
  subst h
  obtain ⟨Y, ⟨e⟩⟩ := hN (GMat.simpleObj SVecRepZ2.sign (0, 1)) (SVecRepZ2.transparent _)
  refine GMat.one_ne_zero_end (σ := SVecRepZ2.sign) (0, 1) ?_
  have h0 : e.hom = 0 := Subtype.ext (HMat.hom_ext fun a b =>
    e.hom.2 a b fun hd => zero_ne_one (α := ZMod 2) (congrArg Prod.snd hd))
  rw [← e.inv_hom_id, h0, Limits.comp_zero]

/-- The objects of the symmetric category braid twice trivially with every object of a braided
fusion category over it. -/
theorem monodromy_eq_id (C : BraidedFusionCatOver.{0, 0, 1, 0, 1} ℂ RepZ2FD) (X : RepZ2FD)
    (Y : C.carrier) :
    (β_ (C.η.toFunctor.obj X) Y).hom ≫ (β_ Y (C.η.toFunctor.obj X)).hom = 𝟙 _ :=
  C.η.obj_mem_mugerCenter X Y

/-- The sign representation stays different from the trivial one in every braided fusion category
over the representations of `ℤ/2`. -/
theorem isEmpty_odd_iso_unit (C : BraidedFusionCatOver.{0, 0, 1, 0, 1} ℂ RepZ2FD) :
    IsEmpty (C.η.toFunctor.obj RepZ2FD.odd ≅ C.η.toFunctor.obj (𝟙_ RepZ2FD)) :=
  ⟨fun e => absurd (GMat.deg_eq_of_iso (X := GMat.simpleObj trivialSign 1)
    (Y := GMat.simpleObj trivialSign 0) (C.η.toFunctor.preimageIso e) PUnit.unit PUnit.unit)
    (by decide)⟩

/-- A braided fusion category over super vector spaces has a transparent simple object other than
the unit, the fermion; so no modular category, such as the toric code, is one. -/
theorem exists_transparent_fermion (C : BraidedFusionCatOver.{0, 0, 1, 0, 1} ℂ SVecFD) :
    ∃ X : C.carrier, mugerCenter C.carrier X ∧ 𝟙 X ≠ 0 ∧ IsEmpty (X ≅ 𝟙_ C.carrier) :=
  ⟨C.η.toFunctor.obj SVecFD.odd, C.η.obj_mem_mugerCenter _,
    fun h => id_nonzero SVecFD.odd (C.η.toFunctor.map_injective (by
      rw [C.η.toFunctor.map_id, C.η.toFunctor.map_zero]; exact h)),
    ⟨fun e => SVecFD.odd_not_iso_unit.false
      (C.η.toFunctor.preimageIso (e ≪≫ Functor.Monoidal.εIso C.η.toFunctor))⟩⟩

/-- A braided fusion category over the representations of `ℤ/2` has a transparent boson other
than the unit; containing them, as the toric code does, is not enough. -/
theorem exists_transparent_boson (C : BraidedFusionCatOver.{0, 0, 1, 0, 1} ℂ RepZ2FD) :
    ∃ X : C.carrier, mugerCenter C.carrier X ∧ (β_ X X).hom = 𝟙 _ ∧ 𝟙 X ≠ 0 ∧
      IsEmpty (X ≅ 𝟙_ C.carrier) := by
  refine ⟨C.η.toFunctor.obj RepZ2FD.odd, C.η.obj_mem_mugerCenter _, ?_,
    fun h => id_nonzero RepZ2FD.odd (C.η.toFunctor.map_injective (by
      rw [C.η.toFunctor.map_id, C.η.toFunctor.map_zero]; exact h)),
    ⟨fun e => (isEmpty_odd_iso_unit C).false
      (e ≪≫ Functor.Monoidal.εIso C.η.toFunctor)⟩⟩
  rw [← cancel_mono (Functor.LaxMonoidal.μ C.η.toFunctor RepZ2FD.odd RepZ2FD.odd), Category.id_comp,
    ← Functor.LaxBraided.braided, RepZ2FD.braiding_odd, C.η.toFunctor.map_id, Category.comp_id]

end OverSymmetricSanity

end
