/-
The dimensions that normalise the dichromatic invariant of a finite group.
-/
import Canon.Lemmas.Dichromatic.ColourDecomposition
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.ModularityCriterion

/-!
# The dimensions of the Kirby colours of the double of a finite group

For a finite group `G`, `dim Ω_C = |G|` for `C = Rep G`, `dim Ω_D = |G| ^ 2` for
`D = Z(Vec_G)`, whose only transparent simple object is the unit, and so the transparent part
of `FΩ_C` has dimension `1` for every inclusion `F`.

## Main results

* `Dichromatic.kirbyDim_fdRep`, `Dichromatic.premodularDim_doubleTwist`,
  `Dichromatic.IsUnitDegreeInclusion.transparentDim_eq_one`.
* `Dichromatic.doubleTwist_app_eq_id_of_mugerCenter`.
-/

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter groupCohomology

namespace Dichromatic

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]

omit [IsAlgClosed k] in

/-- The representations of a finite group form a spherical fusion category. -/
theorem isSphericalFusion_fdRep (hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    IsSphericalFusion k (FDRep k G) := by
  have : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  exact { fdRep_isFusion (k := k) (G := G), isSpherical_twistPivotal isRibbon_refl_of_symmetric with }

/-- `dim Ω_C = |G|`. -/
theorem kirbyDim_fdRep (hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    kirbyDim k (FDRep k G) = (Nat.card G : k) := by
  have : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  simp only [kirbyDim, fdRep_scalarDim_twistPivotal_refl]
  exact fdRep_finsum_sq_finrank k G

variable (k G) in
/-- `dim Ω_D = |G| ^ 2`. -/
theorem premodularDim_doubleTwist :
    premodularDim k (doubleTwist k G) = (Nat.card G : k) ^ 2 :=
  premodularDim_pivotalTwist_drinfeldCenter k _ (by exact_mod_cast Nat.card_pos.ne')

variable (k G) in
/-- The double is modular. -/
theorem isModular_doubleTwist : IsModular k (doubleTwist k G) :=
  isModular_pivotalTwist_drinfeldCenter k _ (by exact_mod_cast Nat.card_pos.ne')

variable (k G) in
/-- The double has trivial Müger centre. -/
theorem hasTrivialMugerCenter_double :
    HasTrivialMugerCenter (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) := by
  have h := isModular_doubleTwist k G
  have := h.1.1
  exact ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _ h.1 fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X).1 h).2

/-- The twist of the double is the identity on the transparent objects. -/
theorem doubleTwist_app_eq_id_of_mugerCenter
    {Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}
    (hY : TensorCat.mugerCenter (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) Y) :
    (doubleTwist k G).hom.app Y = 𝟙 Y := by
  have h := isModular_doubleTwist k G
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hasTrivialMugerCenter_double k G Y hY
  have hn : ∀ j, (doubleTwist k G).hom.app Y ≫ e.hom ≫ b.π j = e.hom ≫ b.π j := fun j => by
    have := (doubleTwist k G).hom.naturality (e.hom ≫ b.π j)
    simp only [Functor.id_map, h.1.2.1.app_unit] at this
    exact this.symm.trans (Category.comp_id _)
  have htot : ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = 𝟙 Y := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _)]
    rw [← Preadditive.sum_comp, IsBilimit.total hb]
    simp
  refine ((Category.comp_id _).symm.trans
    (congrArg ((doubleTwist k G).hom.app Y ≫ ·) htot.symm)).trans
    (((Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)).trans htot)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hn j))

variable {F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))} [F.Monoidal]

/-- The transparent part of `FΩ_C` is the unit, once. -/
theorem IsUnitDegreeInclusion.transparentDim_eq_one (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))} :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    transparentDim k (doubleTwist k G) F = 1 := by
  classical
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  have := hF.additive
  have := hF.linear
  have := hF.full
  have := hF.faithful
  have : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have := fdRep_isFusion (k := k) (G := G)
  have hD := (isModular_doubleTwist k G).1.1
  have : Simple (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))) := IsFusion.simple_unit k _
  have : Simple (𝟙_ (FDRep k G)) := IsFusion.simple_unit k _
  let u₀ := SimpleClass.mk (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))))
  let v₀ := SimpleClass.mk (𝟙_ (FDRep k G))
  obtain ⟨eu⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))))
  obtain ⟨ev⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ (FDRep k G))
  have htriv := (hasTrivialMugerCenter_iff_forall_simple k).1 (hasTrivialMugerCenter_double k G)
  have huT : TensorCat.mugerCenter _ u₀.out :=
    centralizer_of_retract ⟨eu.hom, eu.inv, eu.hom_inv_id⟩ (centralizer_unit ⊤)
  have hmul : ∀ b : SimpleClass (FDRep k G), Module.finrank k (u₀.out ⟶ F.obj b.out) =
      Module.finrank k (v₀.out ⟶ b.out) := fun b =>
    ((Linear.homCongr k (eu ≪≫ Functor.Monoidal.εIso F ≪≫ F.mapIso ev.symm) (Iso.refl _)).trans
      (LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩).symm
      ).finrank_eq
  rw [transparentDim, finsum_eq_single _ u₀ fun a ha => ?_, transparentPart, if_pos huT,
    imageKirbyColour, finsum_eq_single _ v₀ fun b hb => ?_]
  · have hend : Module.finrank k (v₀.out ⟶ v₀.out) = 1 :=
      (LinearEquiv.ofBijective (Algebra.linearMap k (End v₀.out))
        (IsLocallyFinite.bijective_algebraMap_end k v₀.out)).finrank_eq.symm.trans
        (Module.finrank_self k)
    have hone : (Module.finrank k v₀.out : k) = 1 := by
      rw [← fdRep_scalarDim_twistPivotal_refl, PivotalCategoryB.scalarDim_eq_of_iso k ev,
        fdRep_scalarDim_twistPivotal_refl]
      exact_mod_cast congrArg (Nat.cast : ℕ → k) (Module.finrank_self k)
    rw [hmul, hend, ribbonScalarDim_doubleTwist, fdRep_scalarDim_twistPivotal_refl, hone,
      Nat.cast_one, mul_one, one_mul, ← VecG.scalarDim_eq, ← DrinfeldCenter.scalarDim_eq_forget,
      PivotalCategoryB.scalarDim_eq_of_iso k eu, DrinfeldCenter.scalarDim_eq_forget,
      VecG.scalarDim_eq]
    exact_mod_cast congrArg (Nat.cast : ℕ → k) (Fintype.card_unique (α := PUnit.{1}))
  · have := IsLocallyFinite.hasKernels (k := k) (C := FDRep k G)
    have h0 : Subsingleton (v₀.out ⟶ b.out) :=
      SimpleClass.homOrthogonal_out (C := FDRep k G) (Ne.symm hb)
    rw [hmul, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · rw [transparentPart, if_neg, zero_mul]
    exact fun h => ha ((SimpleClass.mk_out a).symm.trans
      ((SimpleClass.mk_eq_mk_iff _ _).2 (htriv _ inferInstance h)))

end Dichromatic
