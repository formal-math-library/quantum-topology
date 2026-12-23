import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.ModuleArrowsPoint
import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalTuple
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.TowerUnit

/-!
# Two arrows to the free crystal at a thickening

At a thickening of a point the exponential series in the generators, followed by the map sending
each generator to its transport from the point, and the rank one section, followed by its map to
the free crystal, give one class of arrows: both send the generator to a cycle over the first
generator.

## Main results

* `DerivedGeometry.DeRhamLine.resolution_crystalLift_expValue`: the image of the series;
* `DerivedGeometry.DeRhamLine.compClass_expHom_crystal`: the two classes agree.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k] (y : (finitePoints k).FullSubcategory) (n : ℕ)

omit [CharZero k] in
/-- A map of points to a thickening moves the element back by `e`. -/
theorem displacement_toThickening :
    displacement (LinePoint.toThickening y.obj n) = -Thickening.eps k y.obj.alg n :=
  (congrArg₂ (fun a b => (LinePoint.toThickening y.obj n).toAlgHom a - b)
    (LinePoint.coord_alg y.obj).symm (LinePoint.coord_alg _).symm).trans
    Thickening.inclAlgHom_coord_sub

/-- The first generator over a thickening is not moved. -/
theorem rankOneCycle_towerToUnder :
    rankOneCycle k ((towerToUnder y).obj (AsSmall.up.obj (op n))) =
      weylGen (k := k) (LinePoint.thickening y.obj n).alg 0 := by
  let f := LinePoint.tautToThickening y.obj n
  have h0 : displacement f = 0 :=
    sub_eq_zero.2 ((LinePoint.tautToThickening_X y.obj n).trans (LinePoint.coord_alg _))
  refine (pushLin_evalLin _ (isNilpotent_displacement f) (apply_pt f) _).trans ?_
  rw [h0, transportGen_zero, evalLin_weylGen]

/-- The inverse factorials are the coefficients of divided powers. -/
theorem algebraMap_invFactorial_mul (j : ℕ) :
    algebraMap y.obj.alg (Thickening k y.obj.alg n) (invFactorial k y.obj.alg j) *
        Thickening.eps k y.obj.alg n ^ j =
      (dividedPow (A := (LinePoint.thickening y.obj n).alg) (Thickening.eps k y.obj.alg n) j :
        Thickening k y.obj.alg n) := by
  refine congrArg (· * Thickening.eps k y.obj.alg n ^ j) ?_
  exact DFunLike.congr_fun (Subsingleton.elim
    (((algebraMap y.obj.alg (Thickening k y.obj.alg n)).comp (algebraMap k y.obj.alg)).comp
      (algebraMap ℚ k))
    (algebraMap ℚ (LinePoint.thickening y.obj n).alg)) _

variable (v : ULift.{u} ℕ →
    (weylGenerator k).toSemifree.basis →₀ (LinePoint.thickening y.obj n).alg)
  (hv : ∀ l, v l ∈
    (fibreAt (weylGenerator k) (LinePoint.thickening y.obj n).pt).toDGModule.deg 0)
  (hd : ∀ l, (fibreAt (weylGenerator k) (LinePoint.thickening y.obj n).pt).toDGModule.d (v l) = 0)

/-- The transported generators at a thickening. -/
theorem pushLin_toThickening_weylGen (l : ULift.{u} ℕ) :
    pushLin (weylGenerator k) (LinePoint.toThickening y.obj n).toAlgHom
        (LinePoint.thickening y.obj n).pt (displacement (LinePoint.toThickening y.obj n))
        (evalLin (weylGenerator k) y.obj.pt (weylGen (MvPolynomial (Fin 1) k) l.down)) =
      transportGen (weylGenerator k) (LinePoint.thickening y.obj n).pt
        (-Thickening.eps k y.obj.alg n) (weylGen (MvPolynomial (Fin 1) k) l.down) :=
  (pushLin_evalLin _ (isNilpotent_displacement _)
    (apply_pt (LinePoint.toThickening y.obj n)) _).trans
    (congrArg (fun e => transportGen (weylGenerator k) (LinePoint.thickening y.obj n).pt e
      (weylGen (MvPolynomial (Fin 1) k) l.down)) (displacement_toThickening y n))

/-- **The series goes to a cycle over the first generator.** -/
theorem resolution_crystalLift_expValue
    (hveq : ∀ l, v l = transportGen (weylGenerator k) (LinePoint.thickening y.obj n).pt
      (-Thickening.eps k y.obj.alg n) (weylGen (MvPolynomial (Fin 1) k) l.down)) :
    (crystalResolution (weylGenerator k) (LinePoint.thickening y.obj n) 0).map.toLinearMap
        ((crystalLift (weylGenerator k) (LinePoint.thickening y.obj n)
          ((towerStructureMap y).app (towerStage n)) v hv hd 0).toLinearMap (expValue y n)) =
      weylGen (k := k) (LinePoint.thickening y.obj n).alg 0 := by
  let z := LinePoint.thickening y.obj n
  let ψ := (towerStructureMap y).app (towerStage n)
  let h := crystalLift (weylGenerator k) z ψ v hv hd 0
  let p := (resolutionProj (CommDGAlgCat.ofAlgebra k z.alg)).hom.toAlgHom
  let e : z.alg := Thickening.eps k y.obj.alg n
  have term : ∀ j : Fin n,
      (crystalResolution (weylGenerator k) z 0).map.toLinearMap
          (h.toLinearMap (Finsupp.single (ULift.up (j : ℕ)) (towerCycle y n j))) =
        (show z.alg from dividedPow e j) • v (ULift.up (j : ℕ)) := fun j => by
    have hs : (Finsupp.single (ULift.up (j : ℕ)) (towerCycle y n j) :
        (generatorsAt y n).toDGModule.carrier) =
        towerCycle y n j • ((generatorsAt y n).gen (ULift.up (j : ℕ))).val :=
      ((Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) (mul_one _))).symm
    refine (congrArg (fun x => (crystalResolution (weylGenerator k) z 0).map.toLinearMap
      (h.toLinearMap x)) hs).trans ?_
    have lin : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M ⟶ N) (a : A.carrier)
        (x : M.carrier), f.toLinearMap (a • x) = a • f.toLinearMap x :=
      fun f a x => f.toLinearMap.map_smul a x
    let c : (semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg)).obj.carrier := towerCycle y n j
    have h₁ : h.toLinearMap (towerCycle y n j • ((generatorsAt y n).gen (ULift.up (j : ℕ))).val) =
        (c • crystalSec (weylGenerator k) z 0 (v (ULift.up (j : ℕ))) :
          (crystalModule (weylGenerator k) z 0).toDGModule.carrier) :=
      (lin h _ _).trans
        (congrArg (fun x : (crystalModule (weylGenerator k) z 0).toDGModule.carrier => c • x)
          (crystalLift_gen ψ v hv hd 0 _))
    refine (congrArg (crystalResolution (weylGenerator k) z 0).map.toLinearMap h₁).trans ?_
    refine (lin (crystalResolution (weylGenerator k) z 0).map c _).trans ?_
    exact congrArg₂ (fun (a : z.alg) (x : (weylGenerator k).toSemifree.basis →₀ z.alg) => a • x)
      ((resolutionProj_towerCycle y n j).trans (algebraMap_invFactorial_mul y n j))
      ((crystalResolution (weylGenerator k) z 0).map_sec _)
  refine (congrArg (crystalResolution (weylGenerator k) z 0).map.toLinearMap
    (map_sum h.toLinearMap _ _)).trans ((map_sum _ _ _).trans ?_)
  refine ((Finset.sum_congr rfl fun j _ => (term j).trans
    (congrArg _ (hveq _))).trans ?_)
  refine (Fin.sum_univ_eq_sum_range (fun j => (show z.alg from dividedPow e j) •
    transportGen (weylGenerator k) z.pt (-e) (weylGen (MvPolynomial (Fin 1) k) j)) n).trans ?_
  have hn : (-e) ^ n = 0 := by
    rw [neg_pow, show e ^ n = 0 from Thickening.eps_pow, mul_zero]
  have := sum_dividedPow_transportGen_weylGenerator (k := k) (b := z.pt) hn
  rwa [neg_neg] at this

variable (hv' : ∀ i : PUnit.{u + 1}, (fun _ => rankOneCycle k
      ((towerToUnder y).obj (AsSmall.up.obj (op n)))) i ∈
    (fibreAt (weylGenerator k) (LinePoint.thickening y.obj n).pt).toDGModule.deg 0)
  (hd' : ∀ i : PUnit.{u + 1}, (fibreAt (weylGenerator k)
    (LinePoint.thickening y.obj n).pt).toDGModule.d ((fun _ => rankOneCycle k
      ((towerToUnder y).obj (AsSmall.up.obj (op n)))) i) = 0)

/-- On the generator the two maps differ by a boundary. -/
theorem exists_boundary_expHom
    (hveq : ∀ l, v l = transportGen (weylGenerator k) (LinePoint.thickening y.obj n).pt
      (-Thickening.eps k y.obj.alg n) (weylGen (MvPolynomial (Fin 1) k) l.down))
    (i : (unitAt y n).basis) :
    ∃ c ∈ (crystalModule (weylGenerator k) (LinePoint.thickening y.obj n) 0).toDGModule.deg
        ((unitAt y n).degree i + 1),
      (crystalModule (weylGenerator k) (LinePoint.thickening y.obj n) 0).toDGModule.d c =
        (crystalLift (weylGenerator k) (LinePoint.thickening y.obj n)
            ((towerStructureMap y).app (towerStage n)) v hv hd 0).toLinearMap
          ((expHom y n).toLinearMap ((unitAt y n).gen i).val) -
        (unitCompare y n ≫ crystalLift (weylGenerator k) (LinePoint.thickening y.obj n)
            ((underStructureMap k).app ((towerToUnder y).obj (AsSmall.up.obj (op n))))
            (fun _ : PUnit.{u + 1} => rankOneCycle k
              ((towerToUnder y).obj (AsSmall.up.obj (op n)))) hv' hd' 0).toLinearMap
          ((unitAt y n).gen i).val := by
  let z := LinePoint.thickening y.obj n
  let ψ' := (underStructureMap k).app ((towerToUnder y).obj (AsSmall.up.obj (op n)))
  let h := crystalLift (weylGenerator k) z ((towerStructureMap y).app (towerStage n)) v hv hd 0
  let h' := crystalLift (weylGenerator k) z ψ'
    (fun _ : PUnit.{u + 1} => rankOneCycle k ((towerToUnder y).obj (AsSmall.up.obj (op n))))
    hv' hd' 0
  have e' : (unitCompare y n ≫ h').toLinearMap ((unitAt y n).gen i).val =
      crystalSec (weylGenerator k) z 0
        (rankOneCycle k ((towerToUnder y).obj (AsSmall.up.obj (op n)))) :=
    (congrArg h'.toLinearMap
      (freeCompare_apply PUnit.{u + 1} ((towerStructureMap y).app (towerStage n)) ψ' _)).trans
      (crystalLift_gen ψ' _ hv' hd' 0 i)
  rw [e', expHom_gen]
  refine exists_boundary_crystal (h.map_mem (expValue_mem y n))
    ((crystalResolution (weylGenerator k) z 0).sec_mem (hv' PUnit.unit))
    ((h.map_d _).symm.trans ((congrArg h.toLinearMap (d_expValue y n)).trans (map_zero _)))
    (d_crystalSec (weylGenerator k) (hd' PUnit.unit)) ?_
  exact (resolution_crystalLift_expValue y n v hv hd hveq).trans
    ((rankOneCycle_towerToUnder y n).symm.trans
      ((crystalResolution (weylGenerator k) z 0).map_sec _).symm)

open ModuleArrows (point₀) in
/-- **The two arrows to the free crystal have one class.** -/
theorem compClass_expHom_crystal [SSet.InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1})]
    (hveq : ∀ l, v l = transportGen (weylGenerator k) (LinePoint.thickening y.obj n).pt
      (-Thickening.eps k y.obj.alg n) (weylGen (MvPolynomial (Fin 1) k) l.down))
    {A B B' C : (Δ[0] : SSet.{u + 1}) ⟶ moduleFamily k}
    (hA : A.app _ point₀ = (moduleNerveMap ((pointsModel k).obj (LinePoint.thickening y.obj n))).app
      _ (CoherentNerve.vertexOf (C := (semifreeModules _).Obj) (unitAt y n)))
    (hB : B.app _ point₀ = (moduleNerveMap ((pointsModel k).obj (LinePoint.thickening y.obj n))).app
      _ (CoherentNerve.vertexOf (C := (semifreeModules _).Obj) (generatorsAt y n)))
    (hB' : B'.app _ point₀ =
      (moduleNerveMap ((pointsModel k).obj (LinePoint.thickening y.obj n))).app _
        (CoherentNerve.vertexOf (C := (semifreeModules _).Obj) (StrictModels.moduleAt
          (underStructureMap k) (rankOneModule k)
          ((towerToUnder y).obj (AsSmall.up.obj (op n))))))
    (hC : C.app _ point₀ = (moduleNerveMap ((pointsModel k).obj (LinePoint.thickening y.obj n))).app
      _ (CoherentNerve.vertexOf (C := (semifreeModules _).Obj)
        (crystalModule (weylGenerator k) (LinePoint.thickening y.obj n) 0)))
    (hab : A ≫ moduleFamilyProj k = B ≫ moduleFamilyProj k)
    (hbc : B ≫ moduleFamilyProj k = C ≫ moduleFamilyProj k)
    (hab' : A ≫ moduleFamilyProj k = B' ≫ moduleFamilyProj k)
    (hbc' : B' ≫ moduleFamilyProj k = C ≫ moduleFamilyProj k)
    {a : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) A B}
    (ha : sectionArrows.cylinder a = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (expHom y n))))
    {b : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) B C}
    (hb : sectionArrows.cylinder b = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (crystalHom (weylGenerator k) (LinePoint.thickening y.obj n)
        ((towerStructureMap y).app (towerStage n)) v hv hd)))
    {a' : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) A B'}
    (ha' : sectionArrows.cylinder a' = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (unitCompare y n))))
    {b' : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) B' C}
    (hb' : sectionArrows.cylinder b' = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (crystalHom (weylGenerator k) (LinePoint.thickening y.obj n)
        ((underStructureMap k).app ((towerToUnder y).obj (AsSmall.up.obj (op n))))
        (fun _ : PUnit.{u + 1} => rankOneCycle k
          ((towerToUnder y).obj (AsSmall.up.obj (op n)))) hv' hd'))) :
    sectionArrows.compClass hab (HigherCat.HomotopyClass.mk a) (HigherCat.HomotopyClass.mk b) =
      sectionArrows.compClass hab' (HigherCat.HomotopyClass.mk a')
        (HigherCat.HomotopyClass.mk b') := by
  let z := LinePoint.thickening y.obj n
  let h' := crystalLift (weylGenerator k) z
    ((underStructureMap k).app ((towerToUnder y).obj (AsSmall.up.obj (op n))))
    (fun _ : PUnit.{u + 1} => rankOneCycle k ((towerToUnder y).obj (AsSmall.up.obj (op n))))
    hv' hd' 0
  have hX : ∀ i, (unitAt y n).differential i = 0 := fun i =>
    Finsupp.ext fun _ => map_zero ((towerStructureMap y).app (towerStage n)).hom.toAlgHom
  choose w hw hwd using exists_boundary_expHom y n v hv hd hv' hd' hveq
  have hbe := hb.trans (congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e)
    (edge_crystalHom (W := weylGenerator k) z ((towerStructureMap y).app (towerStage n)) v hv hd))
  have hbe' := hb'.trans (congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e)
    (edge_crystalHom (W := weylGenerator k) z
      ((underStructureMap k).app ((towerToUnder y).obj (AsSmall.up.obj (op n)))) _ hv' hd'))
  refine (ModuleArrows.compClass_of_edges (k := k) (S := (pointsModel k).obj z) (X := unitAt y n)
    (Y := generatorsAt y n) (W := crystalModule (weylGenerator k) z 0) hA hB hC hX (g := expHom y n)
    (h := crystalLift (weylGenerator k) z ((towerStructureMap y).app (towerStage n)) v hv hd 0)
    (g' := unitCompare y n ≫ h') w hw (fun i => (hwd i).symm) hab hbc ha hbe).trans ?_
  exact (ModuleArrows.compClass_of_edges (k := k) (S := (pointsModel k).obj z) (X := unitAt y n)
    (Y := StrictModels.moduleAt (underStructureMap k) (rankOneModule k)
      ((towerToUnder y).obj (AsSmall.up.obj (op n))))
    (W := crystalModule (weylGenerator k) z 0) hA hB' hC hX (g := unitCompare y n) (h := h')
    (g' := unitCompare y n ≫ h') (fun _ => 0) (fun _ => zero_mem _)
    (fun i => (sub_self _).trans (map_zero _).symm) hab' hbc' ha' hbe').symm

end DerivedGeometry.DeRhamLine
