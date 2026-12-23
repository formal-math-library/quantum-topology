import Canon.Lemmas.Algebra.Homology.ClassOfCocycle
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamHomStalk

/-!
# Cocycles on an open for the top cohomology of the killed germs

Let commuting sections `a` over `U` be regular on the right, `J` an injective resolution of `M`
and `m` a section of `M` over `U`. Solving `a_l u = z` and differentiating `u`, one section after
the other, gives a cocycle of degree `d` over the whole of `U` killed by all the `a`, whose germ
at every point represents the class of the germ of `m`; a multiple by sections commuting with the
`a` represents the class of the multiple of `m`.

## Main results

* `SheafRightQuotient.exists_topCocycle`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient CochainComplex SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} {a : Fin d → R.obj.obj (op U)}

/-- A multiple by sections commuting with the `a` of a killed section is killed. -/
theorem smul_commute_smul (N : SheafOfModules.{u} R) {W : Opens X} (hW : W ≤ U)
    {b : R.obj.obj (op W)} (l : Fin d) (hb : Commute b (resElts R a hW l))
    (z : N.val.obj (op U)) :
    resElts R a hW l • b • sectRes N hW z =
      b • sectRes N hW (resElts R a le_rfl l • z) := by
  rw [smul_smul, ← hb.eq, mul_smul, sectRes_smul]
  exact congrArg (fun r ↦ b • r • sectRes N hW z) (resRing_resRing R le_rfl hW (a l)).symm

/-- A map of sheaves takes a multiple of a restricted section to the multiple. -/
theorem app_smul_sectRes {N N' : SheafOfModules.{u} R} (g : N ⟶ N') {W : Opens X} (hW : W ≤ U)
    (b : R.obj.obj (op W)) (z : N.val.obj (op U)) :
    g.val.app (op W) (b • sectRes N hW z) = b • sectRes N' hW (g.val.app (op U) z) :=
  ((g.val.app (op W)).hom.map_smul b _).trans
    (congrArg (b • ·) (PresheafOfModules.naturality_apply g.val (homOfLE hW).op z))

variable (hc : ∀ i i', Commute (a i) (a i')) (hreg : IsLocallyRightRegular R a)
  {J : CochainComplex (SheafOfModules.{u} R) ℤ} (hJ : ∀ q, Injective (J.X q))
  {M : SheafOfModules.{u} R}
  (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M ⟶ J)
  [QuasiIso ε]

/-- The representing germs of a killed section. -/
def killedGerm {N : SheafOfModules.{u} R} {W : Opens X} (hW : W ≤ U) (j : ℕ)
    {s : N.val.obj (op W)} (hs : ∀ l : Fin d, l.1 < j → resElts R a hW l • s = 0) (y : X)
    (hy : y ∈ W) : killedStalk R a (hW hy) N j :=
  ⟨stalkGerm N W y hy s,
    (mem_killedStalk_iff_exists_section R a (hW hy) N _).2 ⟨W, hW, hy, s, hs, rfl⟩⟩

include hc hreg hJ in
/-- **Cocycles for the iterated connecting maps.** -/
theorem exists_topCocycle (m : M.val.obj (op U)) : ∀ (j : ℕ) (hj : j ≤ d),
    ∃ z : (J.X j).val.obj (op U), (∀ l : Fin d, l.1 < j → resElts R a le_rfl l • z = 0) ∧
      (∀ q, (J.d j q).val.app (op U) z = 0) ∧
      ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (b : R.obj.obj (op W))
        (_ : ∀ l, Commute b (resElts R a hW l))
        (hs : ∀ l : Fin d, l.1 < j → resElts R a hW l • b • sectRes (J.X j) hW z = 0)
        (y : X) (hy : y ∈ W),
        IsClassOf (killedComplex R a (hW hy) J j) j (killedGerm R hW j hs y hy)
          ((stalkTower R a hc hreg (hW hy) J hJ).topMap j hj
            ((stalkHomologyIso R a (hW hy) J ε).hom (stalkGerm M W y hy (b • sectRes M hW m))))
  | 0, hj => by
    let g : M ⟶ J.X 0 :=
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫ ε.f 0
    have hg : ∀ q, g ≫ J.d 0 q = 0 := fun q ↦ by
      rw [Category.assoc, ε.comm, HomologicalComplex.single_obj_d, zero_comp, comp_zero]
    refine ⟨g.val.app (op U) m, fun l hl ↦ absurd hl (Nat.not_lt_zero _), fun q ↦ ?_,
      fun W hW b _ hs y hy ↦ ?_⟩
    · exact congrArg (fun φ : M ⟶ J.X q ↦ φ.val.app (op U) m) (hg q)
    · let t := stalkGerm M W y hy (b • sectRes M hW m)
      rw [stalkHomologyIso_hom]
      have h := (isClassOf_single ((stalkAb R y).obj M) t).map
        (((HomologicalComplex.singleMapHomologicalComplex (stalkAb R y) _ 0).inv.app M ≫
          ((stalkAb R y).mapHomologicalComplex _).map ε) ≫
            (killedComplexZeroIso R a (hW hy) J).hom)
      refine (congrArg (fun z ↦ IsClassOf (killedComplex R a (hW hy) J 0) 0 z _) ?_).mp h
      refine Subtype.ext ?_
      change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((stalkAb R y).obj M)).inv ≫
        ((HomologicalComplex.singleMapHomologicalComplex (stalkAb R y) _ 0).inv.app M).f 0 ≫
          (stalkAb R y).map (ε.f 0)) t = _
      erw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self, Category.assoc,
        Iso.inv_hom_id_assoc, ← Functor.map_comp]
      exact (stalkAb_map_stalkGerm g W y hy _).trans
        (congrArg _ (app_smul_sectRes R g hW b m))
  | j + 1, hj => by
    obtain ⟨z, hz, hdz, hcls⟩ := exists_topCocycle m j (Nat.le_of_succ_le hj)
    obtain ⟨u, hu, huk⟩ := exists_smul_eq_of_injective R hc hreg (J.X j) ⟨j, hj⟩
      le_rfl z hz
    have hlin : ∀ (q : ℤ) (r : R.obj.obj (op U)),
        (J.d j q).val.app (op U) (r • u) = r • (J.d j q).val.app (op U) u :=
      fun q r ↦ ((J.d j q).val.app (op U)).hom.map_smul r u
    refine ⟨(J.d j (j + 1 : ℕ)).val.app (op U) u, fun l hl ↦ ?_, fun q ↦ ?_,
      fun W hW b hb hs y hy ↦ ?_⟩
    · rw [← hlin]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
      · rw [huk l hl]
        exact map_zero _
      · rw [show l = ⟨j, hj⟩ from Fin.ext hl, hu]
        exact hdz _
    · exact congrArg (fun φ : J.X j ⟶ J.X q ↦ φ.val.app (op U) u) (J.d_comp_d _ _ _)
    · have hbu : ∀ l : Fin d, l.1 < j → resElts R a hW l • b • sectRes (J.X j) hW u = 0 :=
        fun l hl ↦ by rw [smul_commute_smul R _ hW l (hb l), huk l hl, map_zero, smul_zero]
      have hbz : ∀ l : Fin d, l.1 < j → resElts R a hW l • b • sectRes (J.X j) hW z = 0 :=
        fun l hl ↦ by rw [smul_commute_smul R _ hW l (hb l), hz l hl, map_zero, smul_zero]
      let i : Fin d := ⟨j, hj⟩
      refine IsClassOf.connecting ((stalkTower R a hc hreg (hW hy) J hJ).shortExact i)
        (i := (j : ℤ)) (j := ((j + 1 : ℕ) : ℤ)) (by simp) (hcls hW b hb hbz y hy)
        (killedGerm R hW j hbu y hy) (Subtype.ext ?_) _ (Subtype.ext ?_)
      · refine (stalkSMul_germ R a (hW hy) _ i hW hy _).trans (congrArg _ ?_)
        rw [smul_commute_smul R _ hW i (hb i), hu]
      · exact ((stalkAb_map_stalkGerm (J.d j (j + 1 : ℕ)) W y hy _).trans
          (congrArg _ (app_smul_sectRes R (J.d j (j + 1 : ℕ)) hW b u))).symm

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
