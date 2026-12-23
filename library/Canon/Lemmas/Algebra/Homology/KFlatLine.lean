import Canon.Lemmas.Algebra.Homology.KFlatTensor
import Canon.Lemmas.Algebra.Homology.KFlatTotal
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Tensoring with a K-flat complex whose only cohomology is free of rank one

A K-flat complex with cohomology the ring in degree zero, and none in other degrees, receives a
quasi-isomorphism from the unit, so tensoring with it does not change cohomology.  If the ring sits
in degree `m` instead, tensoring moves cohomology up by `m`.

## Main results

* `CochainComplex.IsKFlat.nonempty_homology_tensor_iso`,
  `CochainComplex.IsKFlat.nonempty_homology_tensor_right_iso`;
* `CochainComplex.IsKFlat.nonempty_homology_tensor_shift_iso`,
  `CochainComplex.IsKFlat.nonempty_homology_tensor_right_shift_iso`.
-/

universe u

open CategoryTheory MonoidalCategory Limits HomologicalComplex

noncomputable section

namespace CochainComplex.IsKFlat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type u} [CommRing R]

/-- The unit complex is K-flat. -/
theorem tensorUnit : CochainComplex.IsKFlat (HomologicalComplex.tensorUnit (ModuleCat.{u} R)
    (ComplexShape.up ℤ)) :=
  fun L _ hL n ↦ (hL n).of_iso (HomologicalComplex.leftUnitor L).symm

variable {C : CochainComplex (ModuleCat.{u} R) ℤ}

/-- A complex with cohomology the ring in degree zero only receives a quasi-isomorphism from the
unit. -/
theorem exists_quasiIso_tensorUnit (hC : ∀ m : ℤ, m ≠ 0 → IsZero (C.homology m))
    (e : C.homology 0 ≅ 𝟙_ (ModuleCat.{u} R)) :
    ∃ f : HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ) ⟶ C,
      QuasiIso f := by
  have : Projective (𝟙_ (ModuleCat.{u} R)) :=
    (IsProjective.iff_projective (R := R) R).1 inferInstance
  let c : 𝟙_ (ModuleCat.{u} R) ⟶ C.cycles 0 := Projective.factorThru e.inv (C.homologyπ 0)
  let f : HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ) ⟶ C :=
    mkHomFromSingle (c ≫ C.iCycles 0) fun k _ ↦ by simp
  refine ⟨f, ⟨fun m ↦ ?_⟩⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hm : m = 0
  · subst hm
    have hcyc : (singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).inv ≫
        cyclesMap f 0 = c := by
      rw [← cancel_mono (C.iCycles 0), Category.assoc, cyclesMap_i,
        singleObjCyclesSelfIso_inv_iCycles_assoc, mkHomFromSingle_f]
      simp
    have : homologyMap f 0 =
        (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).hom ≫ e.inv := by
      rw [← Iso.inv_comp_eq, ← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
        homologyπ_naturality, ← Category.assoc, hcyc, Projective.factorThru_comp]
    rw [this]
    infer_instance
  · exact ⟨0, (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} R)) m hm).eq_of_src _ _, (hC m hm).eq_of_src _ _⟩

/-- Tensoring with a K-flat complex of cohomology the ring in degree zero keeps cohomology. -/
theorem nonempty_homology_tensor_iso (hK : C.IsKFlat)
    (hC : ∀ m : ℤ, m ≠ 0 → IsZero (C.homology m)) (e : C.homology 0 ≅ 𝟙_ (ModuleCat.{u} R))
    (D : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    Nonempty ((HomologicalComplex.tensorObj C D).homology n ≅ D.homology n) := by
  obtain ⟨f, hf⟩ := exists_quasiIso_tensorUnit hC e
  have := tensorUnit.quasiIso_tensor_right hK f D
  exact ⟨(isoOfQuasiIsoAt (leftMap (curriedTensor (ModuleCat.{u} R)) D f) n).symm ≪≫
    (homologyFunctor _ _ n).mapIso (HomologicalComplex.leftUnitor D)⟩

/-- The same, tensoring on the right. -/
theorem nonempty_homology_tensor_right_iso (hK : C.IsKFlat)
    (hC : ∀ m : ℤ, m ≠ 0 → IsZero (C.homology m)) (e : C.homology 0 ≅ 𝟙_ (ModuleCat.{u} R))
    (D : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    Nonempty ((HomologicalComplex.tensorObj D C).homology n ≅ D.homology n) :=
  (nonempty_homology_tensor_iso hK hC e D n).map
    ((homologyFunctor _ _ n).mapIso (tensorSwapIso D C) ≪≫ ·)

/-- Tensoring with a K-flat complex of cohomology the ring in degree `m` moves cohomology up by
`m`. -/
theorem nonempty_homology_tensor_shift_iso (hK : C.IsKFlat) {m : ℤ}
    (hC : ∀ p : ℤ, p ≠ m → IsZero (C.homology p)) (e : C.homology m ≅ 𝟙_ (ModuleCat.{u} R))
    (D : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    Nonempty ((HomologicalComplex.tensorObj C D).homology (n + m) ≅ D.homology n) := by
  let s (p p' : ℤ) (h : m + p = p') (L : CochainComplex (ModuleCat.{u} R) ℤ) :
      (L⟦m⟧).homology p ≅ L.homology p' :=
    ((homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).shiftIso m p p' h).app L
  obtain ⟨i⟩ := nonempty_homology_tensor_iso (hK.shift m) (fun p hp ↦
    (hC (m + p) (by omega)).of_iso (s p (m + p) rfl C)) (s 0 m (add_zero m) C ≪≫ e) D n
  exact ⟨(s n (n + m) (add_comm m n) _).symm ≪≫ (homologyFunctor _ _ n).mapIso
    (mapBifunctorShift₁Iso C D (curriedTensor (ModuleCat.{u} R)) m).symm ≪≫ i⟩

/-- The same, tensoring on the right. -/
theorem nonempty_homology_tensor_right_shift_iso (hK : C.IsKFlat) {m : ℤ}
    (hC : ∀ p : ℤ, p ≠ m → IsZero (C.homology p)) (e : C.homology m ≅ 𝟙_ (ModuleCat.{u} R))
    (D : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    Nonempty ((HomologicalComplex.tensorObj D C).homology (n + m) ≅ D.homology n) :=
  (nonempty_homology_tensor_shift_iso hK hC e D n).map
    ((homologyFunctor _ _ (n + m)).mapIso (tensorSwapIso D C) ≪≫ ·)

end CochainComplex.IsKFlat
