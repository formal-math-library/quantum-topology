import Canon.AlgebraicTopology.Quasicategory.Limit.ConeSpaceMap
import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality

universe u

open CategoryTheory Simplicial

namespace SSet

/-- Two cocones under equal diagrams with the same apex and legs are colimit cocones together.

Catalogue: qt-def-left-exact-functor. -/
theorem isColimitCocone_of_eq (K : SSet.{u}) {X : SSet.{u}} {q q' : K ⟶ X} (h : q = q')
    {d : (coconeSpace q) _⦋0⦌} {d' : (coconeSpace q') _⦋0⦌}
    (ha : coconeApex d = coconeApex d') (hl : coconeLegs d = coconeLegs d')
    (hd : IsColimitCocone d') : IsColimitCocone d := by
  subst h
  rwa [coconeSpace_ext_of_legs_apex K hl ha]

/-- A left exact map `F : X ⟶ Y` sends every limit cone (`SSet.IsLimitCone`) over a diagram
`p : K ⟶ X` indexed by a finite simplicial set to a limit cone over `p ≫ F`, the image cone read
by `SSet.coneSpaceMap F p`. This is one direction of the agreement of the opposite model of finite
limits with the cone-space model.
Not claimed: the converse, that a map sending limit cones over finite diagrams to limit cones is
left exact.
See more: Lurie, Higher Algebra, Proposition 1.1.4.1.
Catalogue: qt-def-left-exact-functor. -/
theorem IsLeftExact.isLimitCone_coneSpaceMap {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsLeftExact F)
    (K : SSet.{u}) [K.Finite] (p : K ⟶ X) (c : (coneSpace p) _⦋0⦌) (hc : IsLimitCone c) :
    IsLimitCone ((coneSpaceMap F p).app _ c) := by
  have := finite_op K
  have hc' := (isLimitCone_iff_isColimitCocone_coneOpIso K p c).1 hc
  obtain ⟨c'', ha, hl, hc''⟩ := hF K.op (opFunctor.map p) _ hc'
  rw [isLimitCone_iff_isColimitCocone_coneOpIso K (p ≫ F)]
  have happ : coconeApex ((coneOpIso K (p ≫ F)).hom.app _
      (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) = coconeApex c'' := by
    rw [ha]
    have e1 : coconeApex ((coneOpIso K (p ≫ F)).hom.app _
        (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) =
        opObjEquiv.symm (coneApex ((coneSpaceMap F p).app _ c)) :=
      congrArg (fun t => t.app (Opposite.op ⦋0⦌)
        (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) (coneOpIso_hom_snd K (p ≫ F))
    have e2 : coconeApex ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) =
        opObjEquiv.symm (coneApex c) :=
      congrArg (fun t => t.app (Opposite.op ⦋0⦌) (opObjEquiv.symm c)) (coneOpIso_hom_snd K p)
    exact e1.trans ((congrArg opObjEquiv.symm (coneApex_coneSpaceMap F p c)).trans
      (congrArg (fun v => (opFunctor.map F).app _ v) e2.symm))
  have hleg : coconeLegs ((coneOpIso K (p ≫ F)).hom.app _
      (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) = coconeLegs c'' := by
    rw [hl]
    have e1 : coconeLegs ((coneOpIso K (p ≫ F)).hom.app _
        (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) =
        (legsOpIso K Y).hom.app _ (opObjEquiv.symm (coneLegs ((coneSpaceMap F p).app _ c))) :=
      congrArg (fun t => t.app (Opposite.op ⦋0⦌)
        (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) (coneOpIso_hom_fst K (p ≫ F))
    have e2 : coconeLegs ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) =
        (legsOpIso K X).hom.app _ (opObjEquiv.symm (coneLegs c)) :=
      congrArg (fun t => t.app (Opposite.op ⦋0⦌) (opObjEquiv.symm c)) (coneOpIso_hom_fst K p)
    have e3 : (legsOpIso K Y).hom.app _
        (opObjEquiv.symm (((ihom K).map ((ihom Δ[1]).map F)).app _ (coneLegs c))) =
        ((ihom K.op).map ((ihom Δ[1]).map (opFunctor.map F))).app _
          ((legsOpIso K X).hom.app _ (opObjEquiv.symm (coneLegs c))) :=
      congrArg (fun t => t.app (Opposite.op ⦋0⦌) (opObjEquiv.symm (coneLegs c)))
        (legsOpIso_naturality K F)
    exact e1.trans ((congrArg (fun v => (legsOpIso K Y).hom.app _ (opObjEquiv.symm v))
      (coneLegs_coneSpaceMap F p c)).trans (e3.trans (congrArg (fun v =>
        ((ihom K.op).map ((ihom Δ[1]).map (opFunctor.map F))).app _ v) e2.symm)))
  exact isColimitCocone_of_eq K.op (opFunctor.map_comp p F) happ hleg hc''

end SSet
