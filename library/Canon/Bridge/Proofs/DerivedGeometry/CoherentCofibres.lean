import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderQuotient
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellQuotientSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.VertexInvariance

/-!
# Cofibres and fibres of coherent modules with prescribed singular support

In the modules over a semifree algebra over a field of characteristic zero every null pushout
square is isomorphic, corner by corner, to a quotient by cells: replace its upper edge by the
inclusion into a cylinder and compare the last corners.  So coherence with singular support in
`N` passes to the last corner of such a square from the other two, and to the first from the
last two.

## Main results

* `InfinityCat.exists_square_edge_eq_of_iso`: replacing an edge by an equivalent one, keeping the
  corners up to isomorphism.
* `DerivedGeometry.exists_cellQuotient_of_isPushoutSquare`
* `DerivedGeometry.IsCoherentWithSupport.of_isPushoutSquare`: cofibres.
* `DerivedGeometry.IsCoherentWithSupport.of_isPullbackSquare`: fibres.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Limits SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- An edge of a pushout square can be replaced by an equivalent one without changing the
corners up to isomorphism. -/
theorem exists_square_edge_eq_of_iso (j : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) [Mono j]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (φ : (Δ[1] : SSet.{u}) ⟶ C)
    (b : Edge (homVertexEquiv _ C φ) (homVertexEquiv _ C (j ≫ z)))
    (hb : ((ihom (Δ[1] : SSet.{u})).obj C).IsInvertibleEdge b.edge) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, j ≫ w = φ ∧
      (∀ v, Nonempty (hoObj (z.app _ v) ≅ hoObj (w.app _ v))) ∧
      (IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w)) := by
  obtain ⟨I⟩ := hb
  let c : Edge (homVertexEquiv _ C (j ≫ z)) (homVertexEquiv _ C φ) :=
    I.inv.ofEq b.tgt_eq b.src_eq
  obtain ⟨v, E, ⟨J⟩, hE⟩ := (isIsofibration_pre (Y := C) j).2.2.2 (homVertexEquiv _ C z) _
    (c.ofEq (pre_app_homVertexEquiv _ _).symm rfl)
    ⟨({ inv := Edge.mk' b.edge, homInvId := I.invHomId, invHomId := I.homInvId } :
      I.inv.InvStruct).ofEq rfl⟩
  obtain ⟨w, rfl⟩ := (homVertexEquiv _ C).surjective v
  have hw : j ≫ w = φ := (homVertexEquiv _ C).injective ((pre_app_homVertexEquiv _ _).symm.trans
    ((E.map ((pre j).app C)).tgt_eq.symm.trans
      ((congrArg (((ihom (Δ[1] : SSet.{u})).obj C).δ 0) hE).trans c.tgt_eq)))
  refine ⟨w, hw, fun p => ?_, fun h => ?_⟩
  · let E' : Edge (z.app _ p) (w.app _ p) :=
      (E.map (SSet.evalAt C p)).ofEq (evalAt_app_diagramVertex z _) (evalAt_app_diagramVertex w _)
    have : IsIso (Truncated.HomotopyCategory.homMk E'.toTruncated) :=
      isIso_homMk_of_invStruct ((J.map _).ofEq rfl)
    exact ⟨@asIso _ _ _ _ _ this⟩
  · exact isPushoutSquare_of_invertible J.inv
      ⟨({ inv := E, homInvId := J.invHomId, invHomId := J.homInvId } :
        J.inv.InvStruct).ofEq rfl⟩ h

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Every null pushout square of modules is isomorphic, corner by corner, to a quotient by
cells.** -/
theorem exists_cellQuotient_of_isPushoutSquare
    {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R}
    (hz : IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ (L K P : SemifreeModule R.1.obj) (i : L.toDGModule ⟶ K.toDGModule)
      (q : K.toDGModule ⟶ P.toDGModule) (h : L.basis → K.basis) (e : P.basis → K.basis),
      SemifreeModule.IsCellQuotient i q h e ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 0 0)) ≅ hoObj (moduleObject R L)) ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 1 0)) ≅ hoObj (moduleObject R K)) ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 1 1)) ≅ hoObj (moduleObject R P)) := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    quasicategory_of_iso (moduleNerveIso R).symm
  obtain ⟨z', rfl⟩ : ∃ z', z' ≫ (moduleNerveIso R).hom = z :=
    ⟨z ≫ (moduleNerveIso R).inv, by simp⟩
  have hz' : IsZeroVertex _ (z'.app _ (unitSquareVertex 0 1)) := by
    have := isZeroVertex_app_iso (moduleNerveIso R).symm hz
    rwa [NatTrans.comp_app_apply, Iso.symm_hom, Iso.hom_inv_id_app_apply] at this
  have hpo' := (isPushoutSquare_comp_iso_iff z' (moduleNerveIso R).hom).1 hpo
  obtain ⟨L, N, g', hg⟩ :=
    exists_eq_edgeMap (SSet.yonedaEquiv.symm ((unitSquareEdge 0 0 1 0).map z').edge)
  obtain ⟨g', rfl⟩ := (moduleHom_bijective _ _).2 g'
  obtain ⟨K, P, i, q, h, e, r, hq, hr, hr'⟩ := SemifreeModule.exists_cylinder_quotient g'
  obtain ⟨z₀, hz₀, hpo₀, -, htop, hright⟩ := exists_biCartesian_quotient (L := L)
    (K := (show (semifreeModules R).Obj from K)) (P := (show (semifreeModules R).Obj from P)) hq
  obtain ⟨b, hb⟩ := CoherentNerve.exists_invertibleEdge_edgeMap
    (g := moduleHom (N := (show (semifreeModules R).Obj from K)) i)
    (g' := moduleHom g') (s := 𝟙 L)
    (t := moduleHom (M := (show (semifreeModules R).Obj from K)) r)
    (by rw [← moduleHom_comp, hr, Category.id_comp])
    (CoherentNerve.invertsEdge_id L) (invertsEdge_moduleHom hr')
  obtain ⟨I⟩ := hb
  have hsrc := congrArg (homVertexEquiv (Δ[1] : SSet.{u + 1})
    (SimplicialNerve (semifreeModules R).Obj)) htop.symm
  have htgt := congrArg (homVertexEquiv (Δ[1] : SSet.{u + 1})
    (SimplicialNerve (semifreeModules R).Obj))
    (((SSet.yonedaEquiv_symm_comp (unitSquareEdge.{u + 1} 0 0 1 0).edge z').trans hg).symm)
  let j : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    SSet.yonedaEquiv.symm (unitSquareEdge.{u + 1} 0 0 1 0).edge
  have hj : Mono j := mono_unitSquareEdge_upper.{u + 1}
  obtain ⟨w, hw, hiso, hwpo⟩ := exists_square_edge_eq_of_iso
    (C := SimplicialNerve (semifreeModules R).Obj) j z' _ (b.ofEq hsrc htgt) ⟨I.ofEq rfl⟩
  rw [SSet.yonedaEquiv_symm_comp] at hw
  obtain ⟨i₁⟩ := nonempty_iso_corner_of_isPushoutSquare
    (z := w) (z₀ := z₀) (isZeroVertex_of_iso (hiso _).some hz') hz₀
    (SSet.yonedaEquiv.symm.injective hw).symm
    (hwpo hpo') hpo₀
  have hδ₁ : ∀ {x y : (semifreeModules R).Obj} (f : x ⟶ y),
      (SimplicialNerve (semifreeModules R).Obj).δ 1 (SSet.yonedaEquiv (CoherentNerve.edgeMap f)) =
          CoherentNerve.vertexOf x ∧
        (SimplicialNerve (semifreeModules R).Obj).δ 0
            (SSet.yonedaEquiv (CoherentNerve.edgeMap f)) = CoherentNerve.vertexOf y := fun f => by
    constructor <;> rw [Equiv.apply_symm_apply] <;> exact CoherentNerve.eq_vertexOf_obj _
  have htop' := congrArg SSet.yonedaEquiv htop
  have hright' := congrArg SSet.yonedaEquiv hright
  rw [Equiv.apply_symm_apply] at htop' hright'
  have hΦ : ∀ {x y : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌}, (hoObj x ≅ hoObj y) →
      Nonempty (hoObj ((moduleNerveIso R).hom.app (op ⦋0⦌) x) ≅
        hoObj ((moduleNerveIso R).hom.app (op ⦋0⦌) y)) :=
    fun e => ⟨(hoFunctor.map (moduleNerveIso R).hom).toFunctor.mapIso e⟩
  have hM : ∀ {x : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌}
      {M : (semifreeModules R).Obj}, x = CoherentNerve.vertexOf M →
      (moduleNerveIso R).hom.app (op ⦋0⦌) x = moduleObject R (M : SemifreeModule R.1.obj) :=
    fun hx => hx ▸ toModuleCategory_vertexOf _
  refine ⟨_, _, _, _, _, _, _, hq, ?_, ?_, ?_⟩
  · refine (hΦ ((hiso _).some ≪≫ eqToIso (congrArg hoObj ?_))).map fun e =>
      e ≪≫ eqToIso (congrArg hoObj (hM rfl))
    exact ((unitSquareEdge 0 0 1 0).map w).src_eq.symm.trans
      ((congrArg _ ((SSet.yonedaEquiv.symm.injective hw).trans htop')).trans (hδ₁ _).1)
  · refine (hΦ ((hiso _).some ≪≫ eqToIso (congrArg hoObj ?_))).map fun e =>
      e ≪≫ eqToIso (congrArg hoObj (hM rfl))
    exact ((unitSquareEdge 0 0 1 0).map w).tgt_eq.symm.trans
      ((congrArg _ ((SSet.yonedaEquiv.symm.injective hw).trans htop')).trans (hδ₁ _).2)
  · refine (hΦ ((hiso _).some ≪≫ i₁ ≪≫ eqToIso (congrArg hoObj ?_))).map fun e =>
      e ≪≫ eqToIso (congrArg hoObj (hM rfl))
    exact ((unitSquareEdge 1 0 1 1).map z₀).tgt_eq.symm.trans
      ((congrArg _ hright').trans (hδ₁ _).2)

variable {N : Set (PrimeSpectrum (DG.SingularityRing R.1))}
  [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]

/-- **Cofibres of coherent modules with support in `N` are coherent with support in `N`.** -/
theorem IsCoherentWithSupport.of_isPushoutSquare
    {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R}
    (hz : IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₀ : IsCoherentWithSupport R N
      ((moduleCategoryIncl R).app _ (z.app _ (unitSquareVertex 0 0))))
    (h₁ : IsCoherentWithSupport R N
      ((moduleCategoryIncl R).app _ (z.app _ (unitSquareVertex 1 0)))) :
    IsCoherentWithSupport R N
      ((moduleCategoryIncl R).app _ (z.app _ (unitSquareVertex 1 1))) := by
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare hz hpo
  have hL := (isCoherentWithSupport_moduleObject_iff (R := R) (N := N) L).1
    (h₀.of_iso (R := R) (N := N) eL.symm)
  have hK := (isCoherentWithSupport_moduleObject_iff (R := R) (N := N) K).1
    (h₁.of_iso (R := R) (N := N) eK.symm)
  have : Fact (IsSemifree R.1) := ⟨R.2⟩
  exact ((isCoherentWithSupport_moduleObject_iff (R := R) (N := N) P).2
    ⟨hq.isCoherent hL.1 hK.1, fun _ hx => (hq.singularSupport_subset hL.1 hK.1 hx).elim
      (fun h => hK.2 h) (fun h => hL.2 h)⟩).of_iso (R := R) (N := N) eP

/-- **Fibres of coherent modules with support in `N` are coherent with support in `N`.** -/
theorem IsCoherentWithSupport.of_isPullbackSquare
    {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R}
    (hz : IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)))
    (hpb : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₀ : IsCoherentWithSupport R N
      ((moduleCategoryIncl R).app _ (z.app _ (unitSquareVertex 1 0))))
    (h₁ : IsCoherentWithSupport R N
      ((moduleCategoryIncl R).app _ (z.app _ (unitSquareVertex 1 1)))) :
    IsCoherentWithSupport R N
      ((moduleCategoryIncl R).app _ (z.app _ (unitSquareVertex 0 0))) := by
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare hz
      ((isPullbackSquare_iff_isPushoutSquare (isStableCategory_moduleCategory R) z hz).1 hpb)
  have hK := (isCoherentWithSupport_moduleObject_iff (R := R) (N := N) K).1
    (h₀.of_iso (R := R) (N := N) eK.symm)
  have hP := (isCoherentWithSupport_moduleObject_iff (R := R) (N := N) P).1
    (h₁.of_iso (R := R) (N := N) eP.symm)
  have : Fact (IsSemifree R.1) := ⟨R.2⟩
  exact ((isCoherentWithSupport_moduleObject_iff (R := R) (N := N) L).2
    ⟨hq.isCoherent_source hK.1 hP.1, fun _ hx =>
      (hq.singularSupport_source_subset hK.1 hP.1 hx).elim
        (fun h => hP.2 h) (fun h => hK.2 h)⟩).of_iso (R := R) (N := N) eL

end DerivedGeometry
