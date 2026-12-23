/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SheafCoherence.Presented
import Canon.Lemmas.ClassicalLanglands.DModule.SheafCoherence.Relations

/-!
# Coherent D-modules and coherence over the sheaf of differential operators

On a smooth scheme over a field of characteristic zero a left module over the sheaf of rings `D_X`
is coherent in the sense of sheaves of modules exactly when it is quasi-coherent over `O_X` and its
sections near each point are finitely generated over the differential operators there.

## Main results

* `SheafOfModules.IsCoherentSheaf.isFinitePresentation`: coherent modules over a sheaf of rings are
  of finite presentation.
* `ClassicalLanglands.isCoherentDModule_iff_isCoherentSheaf`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}

/-- A section of a free module of finite rank is a combination of the generators. -/
theorem exists_eq_sum_ιFree {I : Type u} [Fintype I] {X : Cᵒᵖ}
    (z : (free (R := R) I).val.obj X) :
    ∃ a : I → R.obj.obj X, z = ∑ i, (ιFree (R := R) i).val.app X (a i) := by
  classical
  let p (i : I) : free (R := R) I ⟶ unit R :=
    Cofan.IsColimit.desc (isColimitFreeCofan I) fun j => if j = i then 𝟙 (unit R) else 0
  have hp (i j : I) : ιFree j ≫ p i = if j = i then 𝟙 (unit R) else 0 :=
    Cofan.IsColimit.fac (isColimitFreeCofan I) _ j
  have h : ∑ i, p i ≫ ιFree i = 𝟙 (free (R := R) I) := by
    refine Cofan.IsColimit.hom_ext (isColimitFreeCofan I) _ _ fun j => ?_
    change ιFree j ≫ ∑ i, p i ≫ ιFree i = ιFree j ≫ 𝟙 _
    rw [Preadditive.comp_sum, Finset.sum_eq_single j, ← Category.assoc, hp, if_pos rfl,
      Category.id_comp, Category.comp_id]
    · intro i _ hi
      rw [← Category.assoc, hp, if_neg hi.symm, zero_comp]
    · simp
  refine ⟨fun i => (p i).val.app X z, ?_⟩
  exact congr(($h).val.app X z).symm.trans (map_sum
    (AddMonoidHom.mk' (fun g : free (R := R) I ⟶ free I => g.val.app X z) fun _ _ => rfl) _ _)

/-- If a map from a free module of finite rank is surjective on the sections over an object, then
the sections of the target there are finitely generated. -/
theorem finite_of_surjective {I : Type u} [Finite I] {X : Cᵒᵖ} (π : free I ⟶ M)
    (h : Function.Surjective (π.val.app X)) : Module.Finite (R.obj.obj X) (M.val.obj X) := by
  classical
  have := Fintype.ofFinite I
  let t (i : I) : M.val.obj X := π.val.app X ((ιFree (R := R) i).val.app X (1 : R.obj.obj X))
  refine ⟨⟨Finset.univ.image t, eq_top_iff.2 fun m _ => ?_⟩⟩
  obtain ⟨z, rfl⟩ := h m
  obtain ⟨a, rfl⟩ := exists_eq_sum_ιFree z
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  have ha : (ιFree (R := R) i).val.app X (a i) =
      a i • (ιFree (R := R) i).val.app X (1 : R.obj.obj X) :=
    Eq.trans (congrArg ((ιFree (R := R) i).val.app X) (mul_one (a i)).symm)
      (map_smul ((ιFree (R := R) i).val.app X).hom (a i) _)
  have hi : π.val.app X ((ιFree (R := R) i).val.app X (a i)) = a i • t i :=
    Eq.trans (congrArg (π.val.app X) ha) (map_smul (π.val.app X).hom (a i) _)
  rw [hi]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

/-- A module with finitely many generating sections is of finite type. -/
theorem GeneratingSections.isFiniteType [HasBinaryProducts C] (G : M.GeneratingSections)
    (hG : G.IsFiniteType) : M.IsFiniteType := by
  refine SheafOfModules.IsFiniteType.mk.{u, u, u} ⟨G.localGeneratorsData, ?_⟩
  constructor
  intro i
  constructor
  exact hG.finite

/-- Finite presentations of a module over the members of a covering glue. -/
theorem isFinitePresentation_bind {I : Type u} (X : I → C) (hX : J.CoversTop X)
    (D : ∀ i, QuasicoherentData.{u, u, u, u} (M.over (X i)))
    (hD : ∀ i, (D i).IsFinitePresentation) :
    (QuasicoherentData.bind M X hX D).IsFinitePresentation := by
  constructor
  intro i
  constructor
  · constructor
    exact ((hD i.1).isFinite_presentation i.2).isFiniteType_generators.finite
  · constructor
    exact ((hD i.1).isFinite_presentation i.2).isFiniteType_relations.finite

/-- A coherent module over a sheaf of rings is of finite presentation. -/
theorem IsCoherentSheaf.isFinitePresentation [∀ U : C, HasBinaryProducts (Over U)]
    (h : M.IsCoherentSheaf) : M.IsFinitePresentation := by
  obtain ⟨σ, hσ⟩ := h.1.exists_localGeneratorsData
  have hM (i : σ.I) : (M.over (σ.X i)).IsFinitePresentation :=
    h.2 (σ.X i) (M.over (σ.X i)) (𝟙 _) ((σ.generators i).isFiniteType (hσ.isFiniteType i))
  choose D hD using fun i => (hM i).exists_quasicoherentData
  exact SheafOfModules.IsFinitePresentation.mk.{u, u, u}
    ⟨_, isFinitePresentation_bind σ.X σ.coversTop D hD⟩

end SheafOfModules

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Generators of a quasi-coherent `D_X`-module on an open generate its sections over the affine
opens inside it. -/
theorem surjective_app_over (hM : isQuasicoherentDModule X M) {W : X.left.Opens}
    {U : W.toScheme.Opens} (hU : IsAffineOpen U) {I : Type u} [Finite I]
    (π : SheafOfModules.free I ⟶ M.over W) [Epi π] : Function.Surjective
      (π.val.app (op (Over.mk (homOfLE (W.ι_image_le U))))) := by
  have := preservesFiniteColimits_toOpenModules W
  have := isQuasicoherent_toOpenModules_free W I
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  have : ((toOpenModules W).obj (M.over W)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent.{u} W.toScheme.ringCatSheaf).prop_of_iso
      (toOpenModulesIso M W).symm inferInstance
  exact Scheme.Modules.app_surjective_of_epi hU ((toOpenModules W).map π)

/-- A left module over the sheaf of rings `D_X` that is coherent in the sense of sheaves of modules
is a coherent `D_X`-module. -/
theorem isCoherentDModule_of_isCoherentSheaf (h : M.IsCoherentSheaf) : IsCoherentDModule M := by
  have := h.isFinitePresentation
  have hM : isQuasicoherentDModule X M := isQuasicoherentDModule_of_isFinitePresentation
  refine isCoherentDModule_iff_exists_finite.2 ⟨hM, fun x => ?_⟩
  obtain ⟨σ, hσ⟩ := h.1.exists_localGeneratorsData
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (((Opens.coversTop_iff _ _).1 σ.coversTop).ge (Set.mem_univ x))
  let W : X.left.Opens := σ.X i
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := W.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (⟨x, hi⟩ : W)) isOpen_univ
  have := (hσ.isFiniteType i).finite
  exact ⟨W.ι ''ᵁ U, ⟨⟨x, hi⟩, hxU, rfl⟩, hU.image_of_isOpenImmersion W.ι,
    SheafOfModules.finite_of_surjective (σ.generators i).π (surjective_app_over hM hU _)⟩

/-- On a smooth scheme over a field of characteristic zero the coherent `D_X`-modules are the
coherent left modules over the sheaf of rings `D_X`. -/
theorem isCoherentDModule_iff_isCoherentSheaf : IsCoherentDModule M ↔ M.IsCoherentSheaf :=
  ⟨IsCoherentDModule.isCoherentSheaf, isCoherentDModule_of_isCoherentSheaf⟩

end ClassicalLanglands
