import Canon.Bridge.Proofs.DerivedGeometry.ModuleQuotientSquares
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.FibreModel
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# The modules over a semifree algebra are stable

Every map of semifree modules is equivalent, as an arrow, to an inclusion of cells and to a
projection by cells, and the squares of these with a zero object are both pushouts and pullbacks.
So the modules form a stable infinity-category.

## Main results

* `DerivedGeometry.isStableCategory_moduleCategory`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Limits SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A quotient by cells gives a null square that is both a pushout and a pullback, with the
inclusion as upper and the projection as right edge. -/
theorem exists_biCartesian_quotient {L K P : (semifreeModules R).Obj}
    {i : SemifreeModule.toDGModule (L : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (K : SemifreeModule R.1.obj)}
    {q : SemifreeModule.toDGModule (K : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)}
    {h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
      SemifreeModule.basis (K : SemifreeModule R.1.obj)}
    {e : SemifreeModule.basis (P : SemifreeModule R.1.obj) →
      SemifreeModule.basis (K : SemifreeModule R.1.obj)}
    (hq : SemifreeModule.IsCellQuotient i q h e) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ SimplicialNerve (semifreeModules R).Obj,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      SSet.yonedaEquiv.symm (z.app _ (unitSquareEdge 0 0 1 0).edge) =
        CoherentNerve.edgeMap (moduleHom i) ∧
      SSet.yonedaEquiv.symm (z.app _ (unitSquareEdge 1 0 1 1).edge) =
        CoherentNerve.edgeMap (moduleHom q) := by
  let Z : (semifreeModules R).Obj :=
    SemifreeModule.sigma (fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj))
  have : IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj)) :=
    ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  refine ⟨CoherentNerve.strictSquare (quotientSquare (Z := Z) hq),
    isZeroVertex_of_isEmpty (Z := Z) _ rfl, isPushoutSquare_quotientSquare hq,
    isPullbackSquare_quotientSquare hq, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans
      ((CoherentNerve.comp_strictSquare_eq_edgeMap _
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0))
        (by rw [Equiv.apply_symm_apply]; rfl) (by rw [Equiv.apply_symm_apply]; rfl)).trans
        (congrArg CoherentNerve.edgeMap (CoherentNerve.squareOf_first _ _)))
  · exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans
      ((CoherentNerve.comp_strictSquare_eq_edgeMap _
        (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1))
        (by rw [Equiv.apply_symm_apply]; rfl) (by rw [Equiv.apply_symm_apply]; rfl)).trans
        (congrArg CoherentNerve.edgeMap (CoherentNerve.squareOf_third _ _)))

omit [CharZero k] in
/-- Quasi-isomorphisms are invertible edges. -/
theorem invertsEdge_moduleHom {M N : (semifreeModules R).Obj}
    {f : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)}
    (hf : DGModule.quasiIsomorphisms R.1.obj f) :
    InvertsEdge (CoherentNerve.ofNerve (semifreeModules R).Obj)
      (ComposableArrows.mk₁ (moduleHom f)) :=
  invertsEdge_of_moduleQuasiIsos ((moduleQuasiIsos_moduleHom_iff f).2 hf)

variable (R) in
/-- **The modules over a semifree algebra form a stable infinity-category.** -/
theorem isStableCategory_moduleCategory : IsStableCategory (moduleCategory R) := by
  have := quasicategory_moduleCategory R
  refine isStableCategory_of_iso (moduleNerveIso R)
    (isStableCategory_of_biCartesian ?_ (fun g => ?_) fun f => ?_)
  · let Z : (semifreeModules R).Obj :=
      SemifreeModule.sigma (fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj))
    have : IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj)) :=
      ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
    exact ⟨_, isZeroVertex_of_isEmpty (Z := Z) (CoherentNerve.vertexOf Z) rfl⟩
  · -- cofibres: the mapping cylinder
    obtain ⟨L, N, g', hg⟩ := exists_eq_edgeMap (SSet.yonedaEquiv.symm g.edge)
    obtain ⟨g', rfl⟩ := (moduleHom_bijective _ _).2 g'
    obtain ⟨K, P, i, q, h, e, r, hq, hr, hr'⟩ := SemifreeModule.exists_cylinder_quotient g'
    obtain ⟨z, hz, hpo, hpb, htop, -⟩ := exists_biCartesian_quotient (L := L)
      (K := (show (semifreeModules R).Obj from K))
      (P := (show (semifreeModules R).Obj from P)) hq
    refine ⟨z, hz, hpo, hpb, ?_⟩
    rw [htop, hg]
    refine CoherentNerve.exists_invertibleEdge_edgeMap (s := 𝟙 L)
      (t := moduleHom (M := (show (semifreeModules R).Obj from K)) r) ?_
      (CoherentNerve.invertsEdge_id L) (invertsEdge_moduleHom hr')
    rw [← moduleHom_comp, hr, Category.id_comp]
  · -- fibres: the fibre model
    obtain ⟨N, P, f', hf⟩ := exists_eq_edgeMap (SSet.yonedaEquiv.symm f.edge)
    obtain ⟨f', rfl⟩ := (moduleHom_bijective _ _).2 f'
    obtain ⟨L, K, h, e, hdeg, hδ, q, s, hinj, he, hrange, hqh, hqe, hdege, hs, hsq⟩ :=
      SemifreeModule.exists_fibreModel f'
    have hq : SemifreeModule.IsCellQuotient (SemifreeModule.mapBasis h hdeg hδ) q h e :=
      ⟨hinj, he, hrange, hdeg, hdege, SemifreeModule.mapBasis_gen h hdeg hδ, hqh, hqe⟩
    obtain ⟨z, hz, hpo, hpb, -, hright⟩ := exists_biCartesian_quotient
      (L := (show (semifreeModules R).Obj from L)) (K := (show (semifreeModules R).Obj from K))
      (P := P) hq
    refine ⟨z, hz, hpo, hpb, ?_⟩
    rw [hright, hf]
    obtain ⟨b, hb⟩ := CoherentNerve.exists_invertibleEdge_edgeMap (g := moduleHom f')
      (g' := moduleHom (M := (show (semifreeModules R).Obj from K)) (N := P) q)
      (s := moduleHom (N := (show (semifreeModules R).Obj from K)) s) (t := 𝟙 P)
      (by rw [Category.comp_id, ← moduleHom_comp, hsq]) (invertsEdge_moduleHom hs)
      (CoherentNerve.invertsEdge_id P)
    obtain ⟨I⟩ := hb
    let J : (b.ofEq rfl rfl).InvStruct := I.ofEq rfl
    exact ⟨J.inv, ⟨({ inv := b.ofEq rfl rfl, homInvId := J.invHomId, invHomId := J.homInvId } :
      J.inv.InvStruct).ofEq rfl⟩⟩

end DerivedGeometry
