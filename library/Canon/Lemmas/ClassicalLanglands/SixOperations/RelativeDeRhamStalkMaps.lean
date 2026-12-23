import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalk

/-!
# Killed germs as germs of killed sections, and naturality

A germ killed by finitely many of the sections `a` is the germ of a section killed by them, so the
killed germs are the stalks of the sheaf of homomorphisms out of `R_U / ∑ R_U a_l`. The description
of their cohomology in degree `d` is natural in the resolved module.

## Main results

* `SheafRightQuotient.mem_killedStalk_iff_exists_section`.
* `SheafRightQuotient.stalkTopMap_natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} (a : Fin d → R.obj.obj (op U)) {x : X} (hx : x ∈ U)

/-- A germ is killed by the first `j` sections exactly when it is the germ of a killed section. -/
theorem mem_killedStalk_iff_exists_section (M : SheafOfModules.{u} R) {j : ℕ}
    (t : (SheafOfModules.stalkAb R x).obj M) :
    t ∈ killedStalk R a hx M j ↔ ∃ (W : Opens X) (hW : W ≤ U) (hxW : x ∈ W) (s : M.val.obj (op W)),
      (∀ l : Fin d, l.1 < j → resElts R a hW l • s = 0) ∧
        SheafOfModules.stalkGerm M W x hxW s = t := by
  classical
  constructor
  · intro ht
    obtain ⟨W, hW, hxW, s, rfl⟩ := exists_germ_le R hx M t
    have hloc : ∀ l : {l : Fin d // l.1 < j}, ∃ V : Opens X, x ∈ V ∧ ∃ h : V ≤ W,
        (M.val.presheaf.map (homOfLE h).op).hom (resElts R a hW l • s) = 0 := fun l => by
      have h0 := (mem_killedStalk R a hx M).1 ht l l.2
      rw [stalkSMul_germ R a hx M l hW hxW] at h0
      obtain ⟨V, hxV, j₁, j₂, h⟩ := TopCat.Presheaf.germ_eq M.val.presheaf x hxW hxW
        (resElts R a hW l • s) 0 (h0.trans (map_zero _).symm)
      exact ⟨V, hxV, j₁.le, h.trans (map_zero _)⟩
    choose V hxV hVW hV using hloc
    let W' : Opens X := ⟨(W : Set X) ∩ ⋂ l, (V l : Set X),
      W.2.inter (isOpen_iInter_of_finite fun l => (V l).2)⟩
    have hW'W : W' ≤ W := fun y hy => hy.1
    refine ⟨W', hW'W.trans hW, ⟨hxW, Set.mem_iInter.2 hxV⟩,
      (M.val.presheaf.map (homOfLE hW'W).op).hom s, fun l hl => ?_,
      TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hW'W) x _ s⟩
    have hle : W' ≤ V ⟨l, hl⟩ := fun y hy => Set.mem_iInter.1 hy.2 ⟨l, hl⟩
    have h := congrArg (M.val.presheaf.map (homOfLE hle).op).hom (hV ⟨l, hl⟩)
    rw [map_zero] at h
    refine Eq.trans ?_ h
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (M.val.presheaf.map_comp
      (homOfLE (hVW ⟨l, hl⟩)).op (homOfLE hle).op) (resElts R a hW l • s)))
    refine Eq.trans ?_ (M.val.map_smul (homOfLE hW'W).op (resElts R a hW l) s).symm
    exact congrArg (· • _) (resRing_resRing R hW hW'W (a l)).symm
  · rintro ⟨W, hW, hxW, s, hs, rfl⟩
    refine (mem_killedStalk R a hx M).2 fun l hl => ?_
    rw [stalkSMul_germ R a hx M l hW hxW, hs l hl, map_zero]

variable {a} (hc : ∀ i i', Commute (a i) (a i')) (hreg : IsLocallyRightRegular R a)
  {I I' : CochainComplex (SheafOfModules.{u} R) ℤ} (g : I ⟶ I')

/-- A map of complexes on the killed germs. -/
def killedMap (j : ℕ) : killedComplex R a hx I j ⟶ killedComplex R a hx I' j where
  f q := AddCommGrpCat.ofHom
    ((((SheafOfModules.stalkAb R x).map (g.f q)).hom.comp (AddSubgroup.subtype _)).codRestrict _
      fun t => stalkMap_mem_killedStalk R a hx j (g.f q) t.2)
  comm' q q' _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t => Subtype.ext <|
    ((ConcreteCategory.congr_hom ((SheafOfModules.stalkAb R x).map_comp (g.f q) (I'.d q q'))
        t.1).symm.trans
      (ConcreteCategory.congr_hom (congrArg (SheafOfModules.stalkAb R x).map (g.comm q q'))
        t.1)).trans
      (ConcreteCategory.congr_hom ((SheafOfModules.stalkAb R x).map_comp (I.d q q') (g.f q')) t.1)

variable {M M' : SheafOfModules.{u} R}
  (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M ⟶ I)
  [QuasiIso ε]
  (ε' : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M' ⟶ I')
  [QuasiIso ε'] (g₀ : M ⟶ M')
  (hg : ε ≫ g = (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).map g₀ ≫
    ε')

include hg in
theorem stalkHomologyIso_map :
    (SheafOfModules.stalkAb R x).map g₀ ≫ (stalkHomologyIso R a hx I' ε').hom =
      (stalkHomologyIso R a hx I ε).hom ≫
        HomologicalComplex.homologyMap (killedMap R hx g 0) 0 := by
  rw [stalkHomologyIso_hom, stalkHomologyIso_hom]
  conv_rhs => rw [Category.assoc, ← HomologicalComplex.homologyMap_comp]
  have h : (((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.stalkAb R x) _
        0).inv.app M ≫
        ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map ε) ≫
          (killedComplexZeroIso R a hx I).hom) ≫ killedMap R hx g 0 =
      (HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.up ℤ) 0).map
        ((SheafOfModules.stalkAb R x).map g₀) ≫
      (((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.stalkAb R x) _
          0).inv.app M' ≫
        ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map ε') ≫
          (killedComplexZeroIso R a hx I').hom) := by
    have h0 : (killedComplexZeroIso R a hx I).hom ≫ killedMap R hx g 0 =
        ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map g ≫
          (killedComplexZeroIso R a hx I').hom := rfl
    simp only [Category.assoc]
    rw [h0, ← Functor.map_comp_assoc, hg, Functor.map_comp_assoc]
    exact ((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.stalkAb R x)
      (ComplexShape.up ℤ) 0).inv.naturality_assoc g₀ _).symm
  have hs : (SheafOfModules.stalkAb R x).map g₀ ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).inv =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).inv ≫
        HomologicalComplex.homologyMap ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.up ℤ) 0).map ((SheafOfModules.stalkAb R x).map g₀)) 0 := by
    rw [← cancel_mono (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).hom,
      Category.assoc, Category.assoc, HomologicalComplex.singleObjHomologySelfIso_hom_naturality,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (HomologicalComplex.homologyMap_comp _ _ 0).symm))

variable (hI : ∀ q, Injective (I.X q)) (hI' : ∀ q, Injective (I'.X q))

include hc hreg hI hI' hg in
/-- The map onto the cohomology in degree `d` is natural in the resolved module. -/
theorem stalkTopMap_natural :
    (SheafOfModules.stalkAb R x).map g₀ ≫ stalkTopMap R a hc hreg hx I' ε' hI' =
      stalkTopMap R a hc hreg hx I ε hI ≫
        HomologicalComplex.homologyMap (killedMap R hx g d) d := by
  have h := (stalkTower R a hc hreg hx I hI).topMap_natural
    (stalkTower R a hc hreg hx I' hI') (killedMap R hx g)
    (fun _ => HomologicalComplex.hom_ext _ _ fun _ => AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun _ => rfl)
    (fun i j => HomologicalComplex.hom_ext _ _ fun q => AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun s => Subtype.ext (stalkMap_stalkSMul R a hx (I.X q) (g.f q) i s.1))
    d le_rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (stalkHomologyIso_map R hx g ε ε' g₀ hg)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
