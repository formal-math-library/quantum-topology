import Canon.AlgebraicGeometry.Modules.TensorTwist
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Locally free sheaves from frames

A sheaf of modules with finitely many sections which form a basis over every open is free, and a
module on a scheme with such frames of `n` sections around every point is locally free of rank `n`.

## Main results

* `SheafOfModules.nonempty_iso_free_of_bijective`.
* `AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_of_frames`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace SheafOfModules

/-- A module with finitely many global sections that form a basis over every open is free. -/
theorem nonempty_iso_free_of_bijective {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (M : SheafOfModules.{u} R) {ι : Type u}
    [Fintype ι] (e : ι → M.sections) (he : ∀ U : Cᵒᵖ, Function.Bijective
      fun c : ι → R.obj.obj U => ∑ i, c i • (show M.val.obj U from (e i).val U)) :
    Nonempty (SheafOfModules.free ι ≅ M) := by
  classical
  let E (U : Cᵒᵖ) : (ι → R.obj.obj U) ≃ₗ[R.obj.obj U]
      M.val.obj U :=
    LinearEquiv.ofBijective (Fintype.linearCombination (R.obj.obj U)
      fun i => (show M.val.obj U from (e i).val U)) (by
        convert he U using 1
        ext c
        simp [Fintype.linearCombination_apply])
  have hE : ∀ (U : Cᵒᵖ) (c : ι → R.obj.obj U),
      E U c = ∑ i, c i • (show M.val.obj U from (e i).val U) := fun U c =>
    Fintype.linearCombination_apply _ _ c
  let coord (i : ι) : M ⟶ SheafOfModules.unit R :=
    ⟨PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom
          ((LinearMap.proj i ∘ₗ (E U).symm.toLinearMap).toAddMonoidHom)
        naturality := fun U U' f => by
          refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => ?_)
          obtain ⟨c, rfl⟩ := (E U).surjective s
          have h : M.val.map f (E U c) =
              E U' fun j => R.obj.map f (c j) := by
            simp only [hE, map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact (M.val.map_smul f _ _).trans (congrArg _ ((e j).property f))
          change (E U').symm (M.val.map f (E U c)) i =
            R.obj.map f ((E U).symm (E U c) i)
          rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] }
      fun U r s => congrFun ((E U).symm.map_smul r s) i⟩
  let g : SheafOfModules.free ι ⟶ M := M.freeHomEquiv.symm e
  have hι : ∀ i (U : Cᵒᵖ) (r : R.obj.obj U),
      (SheafOfModules.ιFree i ≫ g).val.app U r = r • (show M.val.obj U from (e i).val U) := by
    intro i U r
    rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
    rfl
  have h₁ : g ≫ ∑ i, coord i ≫ SheafOfModules.ιFree i = 𝟙 _ := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan ι) _ _ fun j => ?_
    change SheafOfModules.ιFree j ≫ (_ : SheafOfModules.free ι ⟶ _) =
      SheafOfModules.ιFree j ≫ 𝟙 _
    have hj : ∀ i, (SheafOfModules.ιFree j ≫ g) ≫ coord i = if j = i then 𝟙 _ else 0 := by
      intro i
      refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
      refine ModuleCat.hom_ext (LinearMap.ext fun (r : R.obj.obj U) => ?_)
      change (E U).symm ((SheafOfModules.ιFree j ≫ g).val.app U r) i = _
      rw [hι, show r • (show M.val.obj U from (e j).val U) = E U (Pi.single j r) by
        rw [hE, Finset.sum_eq_single j] <;> simp +contextual,
        LinearEquiv.symm_apply_apply]
      split_ifs with hji
      · subst hji
        exact Pi.single_eq_same (M := fun _ => R.obj.obj U) j r
      · exact Pi.single_eq_of_ne (M := fun _ => R.obj.obj U) (Ne.symm hji) r
    simp only [Preadditive.comp_sum, ← Category.assoc, hj, ite_comp, zero_comp, Category.id_comp,
      Category.comp_id, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h₂ : (∑ i, coord i ≫ SheafOfModules.ιFree i) ≫ g = 𝟙 M := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    obtain ⟨c, rfl⟩ := (E U).surjective s
    let ev : (M ⟶ M) →+ M.val.obj U :=
      AddMonoidHom.mk' (fun t => t.val.app U (E U c)) fun _ _ => rfl
    change ev ((∑ i, coord i ≫ SheafOfModules.ιFree i) ≫ g) = E U c
    rw [Preadditive.sum_comp, map_sum, hE]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc]
    refine (hι i U _).trans ?_
    exact congrArg (· • (show M.val.obj U from (e i).val U)) (congrFun ((E U).symm_apply_apply c) i)
  exact ⟨⟨g, ∑ i, coord i ≫ SheafOfModules.ιFree i, h₁, h₂⟩⟩

end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
/-- A module with a frame of `n` sections around every point is locally free of rank `n`. -/
theorem isLocallyFreeOfRank_of_frames {X : Scheme.{u}} {M : X.Modules} {n : ℕ}
    (h : ∀ x : X, ∃ (U : X.Opens) (e : Fin n → Γ(M, U)), x ∈ U ∧ ∀ (W : X.Opens) (hW : W ≤ U),
      Function.Bijective fun c : Fin n → Γ(X, W) =>
        ∑ i, c i • M.presheaf.map (homOfLE hW).op (e i)) :
    IsLocallyFreeOfRank n M := by
  choose U e hxU he using h
  have key (x : X) : Nonempty (SheafOfModules.free (R := X.ringCatSheaf.over (U x))
      (ULift.{u} (Fin n)) ≅ SheafOfModules.over M (U x)) := by
    refine SheafOfModules.nonempty_iso_free_of_bijective _ (fun i =>
      ⟨fun W => M.presheaf.map W.unop.hom.op (e x i.down), fun {W W'} g => ?_⟩) fun W => ?_
    · exact (ConcreteCategory.congr_hom (M.presheaf.map_comp W.unop.hom.op g.unop.left.op) _).symm
    · obtain ⟨hinj, hsurj⟩ := he x W.unop.left W.unop.hom.le
      refine ⟨fun c c' h => funext fun i => congrFun
        (hinj (a₁ := fun j => c ⟨j⟩) (a₂ := fun j => c' ⟨j⟩) ?_) i.down, fun t => ?_⟩
      · exact (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).symm.trans
          (h.trans (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl))
      · obtain ⟨c, hc⟩ := hsurj t
        exact ⟨fun i => c i.down, (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).trans hc⟩
  let q : SheafOfModules.LocalGeneratorsData.{u} (R := X.ringCatSheaf) M :=
    SheafOfModules.LocalGeneratorsData.mk (M := M) (R := X.ringCatSheaf) X U
      ((Opens.coversTop_iff X U).2 (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩))
      fun x => (SheafOfModules.free.generatingSections (R := X.ringCatSheaf.over (U x))
        (ULift.{u} (Fin n))).ofEpi (key x).some.hom
  refine ⟨q, ?_, fun x => ⟨Equiv.ulift⟩⟩
  constructor
  intro x
  show IsIso ((SheafOfModules.free.generatingSections _).ofEpi (key x).some.hom).π
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso'
    (by rw [SheafOfModules.free.generatingSections_π]; infer_instance) (key x).some.isIso_hom

end AlgebraicGeometry.Scheme.Modules
