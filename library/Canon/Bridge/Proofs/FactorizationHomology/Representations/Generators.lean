/-
A small dense family of finite-dimensional representations.
-/
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepPresentable

/-!
# The finite-dimensional representations are dense

If a group functor over a field has a universal point, its finite-dimensional representations are
equivalent to a small category, which is dense among all representations, and the class of them is
closed under sums and quotients.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace FactorizationHomology.Bridge

open Canon

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

variable (G) in
/-- The finite-dimensional representations. -/
abbrev finiteDimensional : ObjectProperty (AlgebraicRep G) :=
  fun V ↦ Module.Finite k V.module

instance : (finiteDimensional G).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : Module.Finite k ((AlgebraicRep.forgetAction G).obj X) := hX
    exact Module.Finite.equiv ((AlgebraicRep.forgetAction G).mapIso e).toLinearEquiv

/-- A colimit of finitely many finite-dimensional representations is finite-dimensional. -/
theorem finite_of_isColimit {J : Type u} [SmallCategory J] [Finite J] {F : J ⥤ AlgebraicRep G}
    {c : Cocone F} (hc : IsColimit c) (hF : ∀ j, Module.Finite k (F.obj j).module) :
    Module.Finite k c.pt.module := by
  let S : Submodule k c.pt.module := ⨆ j, LinearMap.range (c.ι.app j).hom
  have hS : S = ⊤ := by
    rw [← Submodule.ker_mkQ S, LinearMap.ker_eq_top]
    exact congrArg ModuleCat.Hom.hom
      ((isColimitOfPreserves (AlgebraicRep.forgetAction G) hc).hom_ext
        (f := ModuleCat.ofHom S.mkQ) (f' := 0) fun j ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦
          (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_iSup_of_mem j ⟨v, rfl⟩)))
  refine ⟨hS ▸ Submodule.fg_iSup _ fun j ↦ ?_⟩
  have := hF j
  exact Module.Finite.iff_fg.1 (Module.Finite.range (c.ι.app j).hom)

/-- A quotient of a finite-dimensional representation is finite-dimensional. -/
theorem finite_of_epi {V W : AlgebraicRep G} (f : V ⟶ W) [Epi f] [Module.Finite k V.module] :
    Module.Finite k W.module :=
  Module.Finite.of_surjective f.hom
    ((ModuleCat.epi_iff_surjective ((AlgebraicRep.forgetAction G).map f)).1 inferInstance)

/-- A sum of two finite-dimensional representations is finite-dimensional. -/
theorem finite_biprod (V W : AlgebraicRep G) [HasBinaryBiproduct V W] [Module.Finite k V.module]
    [Module.Finite k W.module] : Module.Finite k (V ⊞ W).module :=
  Module.Finite.of_surjective
    (LinearMap.coprod (biprod.inl : V ⟶ V ⊞ W).hom (biprod.inr : W ⟶ V ⊞ W).hom) fun z ↦
      ⟨((biprod.fst : V ⊞ W ⟶ V).hom z, (biprod.snd : V ⊞ W ⟶ W).hom z),
        LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom (biprod.total (X := V) (Y := W))) z⟩

variable {U : CommAlgCat.{u} k} {w : G.obj U} (hw : AlgebraicRep.IsUniversalPoint U w)

theorem finite_of_finiteReps {P : AlgebraicRep G} (hP : AlgebraicRep.finiteReps w P) :
    Module.Finite k P.module := by
  rcases hP with ⟨a⟩
  exact Module.Finite.equiv a.2.2.choose_spec.choose.symm

include hw in
theorem colimitsCardinalClosure_finiteReps :
    (AlgebraicRep.finiteReps w).colimitsCardinalClosure Cardinal.aleph0.{u} =
      finiteDimensional G := by
  refine le_antisymm ?_ fun V hV ↦ ?_
  · refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ ↦ ⟨?_⟩)
      fun P hP ↦ finite_of_finiteReps hP
    rintro V ⟨p⟩
    have : Finite (Arrow J) := hasCardinalLT_aleph0_iff _ |>.1 hJ
    have : Finite J := Finite.of_injective (fun j ↦ Arrow.mk (𝟙 j)) fun _ _ e ↦
      congrArg Arrow.left e
    exact finite_of_isColimit p.isColimit p.prop_diag_obj
  · have : Module.Finite k V.module := hV
    obtain ⟨P, hP, ⟨e⟩⟩ := AlgebraicRep.exists_iso_finiteReps hw V
    exact ObjectProperty.prop_of_iso _ e (ObjectProperty.le_colimitsCardinalClosure _ _ _ hP)

include hw in
/-- A small dense category of finite-dimensional representations which meets all of them. -/
theorem exists_finite_dense :
    ∃ (𝒜 : Type u) (_ : SmallCategory 𝒜) (i : 𝒜 ⥤ AlgebraicRep G) (_ : i.Full) (_ : i.Faithful)
      (_ : i.IsDense), (∀ a, Module.Finite k (i.obj a).module) ∧
        ∀ V : AlgebraicRep G, Module.Finite k V.module → ∃ a, Nonempty (i.obj a ≅ V) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hfin : AlgebraicRep.finiteReps w ≤ isCardinalPresentable (AlgebraicRep G) Cardinal.aleph0 :=
    fun P hP ↦ by
      have := finite_of_finiteReps hP
      exact AlgebraicRep.isFinitelyPresentable_of_finite hw P
  have hd : (finiteDimensional G).ι.IsDense :=
    colimitsCardinalClosure_finiteReps hw ▸
      (AlgebraicRep.isStrongGenerator_finiteReps hw).isDense_colimitsCardinalClosure_ι hfin
  have : ObjectProperty.EssentiallySmall.{u} (finiteDimensional G) :=
    colimitsCardinalClosure_finiteReps hw ▸ inferInstance
  let e := equivSmallModel.{u} (finiteDimensional G).FullSubcategory
  refine ⟨_, inferInstance, e.inverse ⋙ (finiteDimensional G).ι, inferInstance, inferInstance,
    inferInstance, fun a ↦ (e.inverse.obj a).property, fun V hV ↦
      ⟨e.functor.obj ⟨V, hV⟩, ⟨(finiteDimensional G).ι.mapIso (e.unitIso.app ⟨V, hV⟩).symm⟩⟩⟩

include hw in
/-- Every vector is the image of one of a finite-dimensional representation of such a category. -/
theorem exists_dense_map {𝒜 : Type u} [SmallCategory 𝒜] (i : 𝒜 ⥤ AlgebraicRep G)
    (hi : ∀ V : AlgebraicRep G, Module.Finite k V.module → ∃ a, Nonempty (i.obj a ≅ V))
    (V : AlgebraicRep G) (v : V.module) :
    ∃ (a : 𝒜) (f : i.obj a ⟶ V) (x : (i.obj a).module), f.hom x = v := by
  obtain ⟨P, hP, f, x, hx⟩ := AlgebraicRep.exists_finiteReps_map hw V v
  obtain ⟨a, ⟨e⟩⟩ := hi P (finite_of_finiteReps hP)
  refine ⟨a, e.hom ≫ f, e.inv.hom x, ?_⟩
  refine Eq.trans (congrArg f.hom ?_) hx
  exact LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom e.inv_hom_id) x

end FactorizationHomology.Bridge

end
