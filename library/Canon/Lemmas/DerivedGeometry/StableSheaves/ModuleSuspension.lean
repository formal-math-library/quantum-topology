import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.CellPushoutQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.ConeQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleZeroVertex
import Canon.Lemmas.FurtherTheory.SheafColimits.Modules
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# The shift of a semifree module is its suspension

Two copies of the cone of the identity of a semifree module, glued along the module, are
quasi-isomorphic to the shifted module.  Cones being contractible, this is a suspension square.

## Main result

* `DerivedGeometry.StableSheaves.exists_suspensionSquare`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory Limits SSet InfinityCat
open FurtherTheory.SheafColimits FoundationalLemmas.SigmaInfinity CoherentNerve

noncomputable section

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry.StableSheaves

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Quasi-isomorphic modules are isomorphic objects. -/
theorem nonempty_iso_of_quasiIso {M N : SemifreeModule R.1.obj}
    {r : M.toDGModule ⟶ N.toDGModule} (hr : DGModule.quasiIsomorphisms R.1.obj r) :
    Nonempty (hoObj (moduleObject R M) ≅ hoObj (moduleObject R N)) := by
  have := quasicategory_moduleCategory R
  have h := (invertsEdge_moduleHom (M := (M : (semifreeModules R).Obj))
    (N := (N : (semifreeModules R).Obj)) hr).map (toModuleCategory R)
  have hI := isIso_homMk_of_invStruct h.nonempty_invStruct.some
  have hv : ∀ i : Fin 2, (toModuleCategory R).app _ ((SimplicialNerve (semifreeModules R).Obj).δ i
      ((ofNerve (semifreeModules R).Obj).app _ (ComposableArrows.mk₁
        (moduleHom (M := (M : (semifreeModules R).Obj)) (N := (N : (semifreeModules R).Obj)) r)))) =
      moduleObject R (if i = 0 then N else M) := fun i => by
    refine (congrArg _ (CoherentNerve.eq_vertexOf_obj _)).trans
      ((toModuleCategory_vertexOf _).trans (congrArg _ ?_))
    fin_cases i <;> rfl
  exact ⟨eqToIso (congrArg hoObj (hv 1).symm) ≪≫ @asIso _ _ _ _ _ hI ≪≫
    eqToIso (congrArg hoObj (hv 0))⟩

variable [Algebra ℚ k]

/-- **The shift of a semifree module is its suspension.** -/
theorem exists_suspensionSquare (M : SemifreeModule R.1.obj) :
    ∃ w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (w.app _ (unitSquareVertex 0 1)) ∧
      IsZeroVertex _ (w.app _ (unitSquareVertex 1 0)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) ∧
      w.app _ (unitSquareVertex 0 0) = moduleObject R M ∧
      Nonempty (hoObj (w.app _ (unitSquareVertex 1 1)) ≅ hoObj (moduleObject R (M.shift 1))) := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  let K := SemifreeModule.cone (𝟙 M.toDGModule)
  obtain ⟨q, e, hq⟩ := M.exists_isCellQuotient_cone (𝟙 M.toDGModule)
  let a : M.toDGModule ⟶ K.toDGModule := SemifreeModule.coneIncl (𝟙 M.toDGModule)
  let h : M.basis → K.basis := Sum.inl
  have hinj : Function.Injective h := Sum.inl_injective
  have hdeg : ∀ i, K.degree (h i) = M.degree i := fun _ => rfl
  have hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (M.differential i) := fun _ => rfl
  let D := SemifreeModule.cellPushout h hinj hdeg hδ a
  let A : (semifreeModules R).Obj := K
  let L : (semifreeModules R).Obj := M
  let D' : (semifreeModules R).Obj := D
  have w : moduleHom (M := L) (N := A) a ≫
      moduleHom (M := A) (N := D') (SemifreeModule.cellPushoutInl h hinj hdeg hδ a) =
        moduleHom (M := L) (N := A) (SemifreeModule.mapBasis h hdeg hδ) ≫
          moduleHom (M := A) (N := D') (SemifreeModule.cellPushoutInr h hinj hdeg hδ a) :=
    (moduleHom_comp _ _).symm.trans ((congrArg moduleHom
      (SemifreeModule.cellPushout_w h hinj hdeg hδ a)).trans (moduleHom_comp _ _))
  let S := squareOfMaps _ _ _ _ w
  have hv : ∀ i j, (strictSquare S ≫ (moduleNerveIso R).hom).app _ (unitSquareVertex i j) =
      moduleObject R (S.obj (i, j)) := fun i j =>
    (congrArg ((moduleNerveIso R).hom.app _) (CoherentNerve.eq_vertexOf_obj _)).trans
      (toModuleCategory_vertexOf _)
  have hid : ∀ N : DGModule R.1.obj, DGModule.quasiIsomorphisms R.1.obj (𝟙 N) := fun N n =>
    ⟨fun y hy => ⟨y, hy, by
      rw [show (𝟙 N : N ⟶ N).toLinearMap y = y from rfl, sub_self]
      exact zero_mem _⟩, fun _ _ h => h⟩
  have hac : ∀ n, K.toDGModule.cycles n ≤ K.toDGModule.boundaries n := fun n z hz =>
    SemifreeModule.mem_boundaries_cone _ (hid _) hz
  have hK : IsZeroVertex (moduleCategory R) (moduleObject R K) := by
    let Z : SemifreeModule R.1.obj :=
      SemifreeModule.sigma fun i : PEmpty.{u + 1} => (i.elim : SemifreeModule R.1.obj)
    have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
    obtain ⟨i⟩ := nonempty_iso_of_quasiIso (M := K) (N := Z) (r := 0) fun n =>
      ⟨fun y _ => ⟨0, zero_mem _, by
        rw [show y = 0 from Finsupp.ext fun i => isEmptyElim (α := Z.basis) i, sub_zero]
        exact zero_mem _⟩, fun x hx _ => hac n hx⟩
    exact isZeroVertex_of_iso i.symm (isZeroVertex_moduleObject_of_isEmpty Z)
  refine ⟨strictSquare S ≫ (moduleNerveIso R).hom, (hv 0 1).symm ▸ hK, (hv 1 0).symm ▸ hK,
    (isPushoutSquare_comp_iso_iff _ _).2 ?_, hv 0 0, ?_⟩
  · exact isPushoutSquare_of_levelHom _ (squareOfMaps_left _ _ _ _ w _)
      (squareOfMaps_top _ _ _ _ w _) (squareOfMaps_bottom _ _ _ _ w _)
      (squareOfMaps_right _ _ _ _ w _) (fibration_sPrecomp_mapBasis hinj hdeg hδ)
      (fibration_sPrecomp_mapBasis hinj hdeg hδ)
      fun T d x y e => DGModule.existsUnique_levelHom_cellPushout h hinj hdeg hδ a x y e
  · obtain ⟨φ, hφ₁, hφ₂⟩ := SemifreeModule.exists_cellPushout_desc (f := a) (h := h)
      (hinj := hinj) (hdeg := hdeg) (hδ := hδ) (0 : K.toDGModule ⟶ (M.shift 1).toDGModule) q
      (comp_zero.trans hq.incl_comp_proj.symm)
    obtain ⟨i⟩ := nonempty_iso_of_quasiIso (SemifreeModule.quasiIsomorphisms_cellPushout
      (φ := φ) hac (hid _) (hid _) (f' := a) (g' := q)
      hq.incl_injective hq.incl_comp_proj
      (fun n z hz => ⟨_, hq.section_mem hz, hq.proj_section z⟩)
      (fun n y hy h₀ =>
        let ⟨x, hx, e⟩ := hq.exists_eq_incl h₀ hy
        ⟨x, hx, (hq.incl_apply x).trans e⟩) rfl hφ₂ hφ₁)
    exact ⟨eqToIso (congrArg hoObj (hv 1 1)) ≪≫ i⟩

end DerivedGeometry.StableSheaves

end
