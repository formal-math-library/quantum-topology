import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpanPreservation
import Canon.Lemmas.DerivedGeometry.DGModule.TensorSlotMaps
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CoherentCoproductPreservation

/-!
# Tensoring with fixed modules preserves colimits

Tensoring with fixed semifree modules carries direct sums to direct sums and pushouts along
inclusions of cells to such pushouts, so on the infinity-category of modules it preserves
coproducts and pushouts, hence all small colimits.

## Main results

* `DerivedGeometry.preservesColimitsOfShape_tensorSlot`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory Limits SSet InfinityCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CoherentNerve (underlying mapOfEnriched)

namespace DerivedGeometry

/-- A family of morphisms gives a product of mapping objects if it does after reindexing. -/
theorem bijective_sComp_of_reindex {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {J : Type (u + 1)} {J' : Type u} (e : J ≃ J') {m : J → C} {S y : C} (inc : ∀ j, m j ⟶ S)
    {d : SimplexCategoryᵒᵖ}
    (H : Function.Bijective fun (x : (sHom S y).obj d) s =>
      CoherentNerve.sComp (CoherentNerve.constSimplex (inc (e.symm s)) d) x) :
    Function.Bijective fun (x : (sHom S y).obj d) j =>
      CoherentNerve.sComp (CoherentNerve.constSimplex (inc j) d) x :=
  (Function.Bijective.of_comp_iff'
    (Equiv.piCongrLeft' (fun j => (sHom (m j) y).obj d) e).bijective _).1 H

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {n : ℕ}
  (i : Fin n) (M : {j : Fin n // j ≠ i} → (semifreeModules R).Obj)

/-- Tensoring preserves the pushout of every span of modules. -/
theorem hasPreservedColimit_tensorSlot_span
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶
      SimplicialNerve (semifreeModules R).Obj) :
    HasPreservedColimit (mapOfEnriched (tensorSlot i M)) σ := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨L, N, g, hg⟩ := exists_eq_edgeMap (pushout.inl _ _ ≫ σ)
  obtain ⟨L', N', f, hf⟩ := exists_eq_edgeMap (pushout.inr _ _ ≫ σ)
  obtain rfl : L = L' := by
    have e := congrArg (intervalZero.{u + 1} ≫ ·) hg
    rw [← Category.assoc, pushout.condition, Category.assoc, hf] at e
    simp only [CoherentNerve.intervalZero_edgeMap] at e
    have e' := congrArg SSet.yonedaEquiv e
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e'
    exact (congrArg
      (fun v : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌ => v.obj ⟨⟨0⟩⟩) e').symm
  obtain ⟨g, rfl⟩ := (moduleHom_bijective _ _).2 g
  obtain ⟨f, rfl⟩ := (moduleHom_bijective _ _).2 f
  obtain ⟨K, h, hinj, hdeg, hδ, r, hgr, hr⟩ := SemifreeModule.exists_cylinder g
  let K' : (semifreeModules R).Obj := K
  let D : (semifreeModules R).Obj := cellPushoutObj (K := K') h hinj hdeg hδ f
  have w : moduleHom (M := L) (N := K') (SemifreeModule.mapBasis h hdeg hδ) ≫
      moduleHom (M := K') (N := D) (SemifreeModule.cellPushoutInr h hinj hdeg hδ f) =
        moduleHom f ≫
          moduleHom (M := N') (N := D) (SemifreeModule.cellPushoutInl h hinj hdeg hδ f) :=
    (moduleHom_comp _ _).symm.trans ((congrArg moduleHom
      (SemifreeModule.cellPushout_w h hinj hdeg hδ f).symm).trans (moduleHom_comp _ _))
  obtain ⟨hinj', hdeg', hδ', hl⟩ := exists_tensorSlot_map_mapBasis (i := i) (M := M)
    (L := L) (K := K') h hinj hdeg hδ
  obtain ⟨f', hf'⟩ :=
    (moduleHom_bijective _ _).2 ((underlying (tensorSlot i M)).map (moduleHom f))
  obtain ⟨m', hm'⟩ := (moduleHom_bijective _ _).2 ((underlying (tensorSlot i M)).map
    (moduleHom (M := N') (N := D) (SemifreeModule.cellPushoutInl h hinj hdeg hδ f)))
  obtain ⟨c', hc'⟩ := (moduleHom_bijective _ _).2 ((underlying (tensorSlot i M)).map
    (moduleHom (M := K') (N := D) (SemifreeModule.cellPushoutInr h hinj hdeg hδ f)))
  refine CoherentNerve.hasPreservedColimit_span (tensorSlot i M) (b := K') (d := D) w
    (isPullback_eHomWhiskerRight_cellPushout h hinj hdeg hδ f)
    (fibration_eHomWhiskerRight_mapBasis h hinj hdeg hδ) (fun T => ?_) (fun T => ?_)
    (r := moduleHom (M := K') (N := N) r)
    (invertsEdge_of_moduleQuasiIsos ((moduleQuasiIsos_moduleHom_iff r).2 hr)) σ
    (hg.trans (congrArg CoherentNerve.edgeMap
      ((congrArg moduleHom hgr.symm).trans (moduleHom_comp _ _)))) hf
  · rw [← hm', ← hc', ← hf', hl]
    have w' := congrArg (underlying (tensorSlot i M)).map w
    simp only [Functor.map_comp, ← hm', ← hc', ← hf', hl] at w'
    have w'' := (moduleHom_bijective _ _).1
      (((moduleHom_comp _ _).trans w').trans (moduleHom_comp _ _).symm)
    exact isPullback_eHomWhiskerRight w''.symm T fun d x y e =>
      existsUnique_levelHom_tensorSlot_cellPushout h hinj hdeg hδ f hl hm'.symm hc'.symm
        w''.symm x y e
  · rw [hl]
    exact fibration_eHomWhiskerRight_mapBasis _ hinj' hdeg' hδ' T

omit [CharZero k] in
/-- Tensoring preserves small coproducts of modules. -/
theorem hasPreservedColimit_tensorSlot_discrete (J : Type (u + 1)) [Small.{u} J]
    (p : (∐ fun _ : J => (Δ[0] : SSet.{u + 1})) ⟶ SimplicialNerve (semifreeModules R).Obj) :
    HasPreservedColimit (mapOfEnriched (tensorSlot i M)) p := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  let m : J → (semifreeModules R).Obj := fun j =>
    (SSet.yonedaEquiv (Sigma.ι (fun _ : J => (Δ[0] : SSet.{u + 1})) j ≫ p)).obj ⟨⟨0⟩⟩
  have hm : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{u + 1})) j ≫ p =
      SSet.const (CoherentNerve.vertexOf (m j)) := fun j => by
    rw [← eq_vertexOf_semifreeModules, ← Equiv.apply_eq_iff_eq SSet.yonedaEquiv,
      yonedaEquiv_const]
  let X : Shrink.{u} J → (semifreeModules R).Obj := fun s => m ((equivShrink J).symm s)
  let S : (semifreeModules R).Obj := SemifreeModule.sigma (J := Shrink.{u} J) X
  let inc₀ : ∀ s, X s ⟶ S := fun s => moduleHom (SemifreeModule.sigmaIncl X s)
  let inc : ∀ j, m j ⟶ S := fun j =>
    eqToHom (congrArg m ((equivShrink J).symm_apply_apply j)).symm ≫ inc₀ (equivShrink J j)
  have hinc : ∀ s, inc ((equivShrink J).symm s) = inc₀ s := fun s => by
    have key : ∀ s' (_ : s' = s) (h : m ((equivShrink J).symm s) = X s'),
        eqToHom h ≫ inc₀ s' = inc₀ s := by
      rintro _ rfl h
      rw [eqToHom_refl, Category.id_comp]
    exact key _ ((equivShrink J).apply_symm_apply s) _
  refine CoherentNerve.hasPreservedColimit_coproduct (tensorSlot i M) inc (fun y d => ?_)
    (fun y d => ?_) p hm
  · refine bijective_sComp_of_reindex (equivShrink J) inc ?_
    simpa only [hinc] using sComp_sigmaIncl_bijective (R := R) X y d
  · refine bijective_sComp_of_reindex (equivShrink J)
      (fun j => (underlying (tensorSlot i M)).map (inc j)) ?_
    simp only [hinc]
    exact sComp_tensorSlot_sigmaIncl_bijective (i := i) (M := M) X y d

/-- **Tensoring with fixed modules preserves small colimits.** -/
theorem preservesColimitsOfShape_tensorSlot (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) :
    PreservesColimitsOfShape K ((moduleNerveIso R).inv ≫ mapOfEnriched (tensorSlot i M) ≫
      (moduleNerveIso R).hom) :=
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  PreservesColimitsOfShape.iso_comp_iso (moduleNerveIso R).symm (moduleNerveIso R)
    (preservesColimitsOfShape_of_small (hasPreservedColimit_tensorSlot_discrete i M)
      (hasPreservedColimit_tensorSlot_span i M) K hK)

end DerivedGeometry
