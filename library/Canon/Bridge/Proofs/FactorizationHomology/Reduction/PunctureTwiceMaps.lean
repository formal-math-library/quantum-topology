/-
Two planes beside a punctured surface, seen without marks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripMultiplication
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarMorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSitePaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PairSelections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PlanesPair
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarTwice

/-!
# Two planes beside a punctured surface

Two planes without marks go to the two discs beside a punctured surface. Multiplying them beside
the surface and attaching, and attaching them in turn, are joined by the isotopy of associativity
of tame planes, read backwards.

* `twicePlanesHom`: the morphism to the two discs, and its composites.
* `mulBackPath`, `halvesBackPath`: the halves moved to two round discs, alone and beside.
* `assocBackPath`, `assocBackPath_apply`: the isotopy of associativity of tame planes.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op
open Canon (DiscConfiguration)

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mfld2Op

variable (S : Surface.{w + 1} false)

/-- The components of a morphism of families seen without marks. -/
theorem unmarkedFamilies_map_component
    {X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)}
    (F : X ⟶ Y) (i : Fin X.1) :
    (unmarkedFamilies.map F).1.1 i =
      mapComponent (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        (U' := MarkedPointSurface.forget.{w + 1}) (hC := Surface.continuous_comp.{w + 1} false)
        unmarkedFunctor (F.1 i) :=
  rfl

/-- The components of two planes to the two discs beside the surface. -/
def twicePlanesComponent : ∀ i : Fin 2, (unmarkedFamilies.obj (planes.{w + 1} 2)).fam.2 i ⟶
    (markedTriple (unmarked S) plane plane).fam.2 (![1, 2] i)
  | 0 => 𝟙 plane
  | 1 => 𝟙 plane

theorem twicePlanes_injective : Function.Injective (![1, 2] : Fin 2 → Fin 3) := by
  decide

/-- Two planes without marks to the two discs beside a surface. -/
def twicePlanesHom :
    unmarkedFamilies.obj (planes.{w + 1} 2) ⟶ markedTriple (unmarked S) plane plane :=
  ⟨Fam.Hom.ofIndexed (X := (unmarkedFamilies.obj (planes.{w + 1} 2)).fam)
      (Y := (markedTriple (unmarked S) plane plane).fam) ![1, 2] (twicePlanesComponent S)
      (fun _ => injective_markedForget_map _)
      fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst (twicePlanes_injective.ne h.ne) _ _,
    coversMarks_of_marks_eq_empty _ fun j => by fin_cases j <;> rfl⟩

/-- The two planes are the two discs. -/
theorem twicePlanesHom_discs :
    twicePlanesHom S ≫ inertTo (markedTriple (unmarked S) plane plane) (1 : Fin 3) =
        unmarkedFamilies.map (planeProj (0 : Fin 2)) ∧
      twicePlanesHom S ≫ inertTo (markedTriple (unmarked S) plane plane) (2 : Fin 3) =
        unmarkedFamilies.map (planeProj (1 : Fin 2)) := by
  refine ⟨markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_,
    markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_⟩
  all_goals refine Eq.trans ?_ (unmarkedFamilies_map_apply _ i).symm
  all_goals fin_cases i
  · refine (comp_member_self (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedTriple (unmarked S) plane plane) (i := (0 : Fin 2)) (j := (1 : Fin 3))
      (𝟙 plane)).trans ?_
    refine Eq.trans ?_ (congrArg (mapComponent _) (pickComponent_apply
      (Function.injective_of_subsingleton fun _ : Fin 1 => (0 : Fin 2)) 0).symm)
    exact congrArg Sum.inr (congrArg (Sigma.mk _) (unmarkedFunctor.map_id _).symm)
  · refine (comp_member_ne (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedTriple (unmarked S) plane plane) (i := (1 : Fin 2)) (j := (1 : Fin 3))
      (j' := (2 : Fin 3)) (show (2 : Fin 3) ≠ 1 by decide) (𝟙 plane)).trans ?_
    exact (congrArg (mapComponent _) (pickComponent_eq_inl (σ := fun _ : Fin 1 => (0 : Fin 2))
      (i := (1 : Fin 2)) fun _ => by decide)).symm
  · refine (comp_member_ne (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedTriple (unmarked S) plane plane) (i := (0 : Fin 2)) (j := (2 : Fin 3))
      (j' := (1 : Fin 3)) (show (1 : Fin 3) ≠ 2 by decide) (𝟙 plane)).trans ?_
    exact (congrArg (mapComponent _) (pickComponent_eq_inl (σ := fun _ : Fin 1 => (1 : Fin 2))
      (i := (0 : Fin 2)) fun _ => by decide)).symm
  · refine (comp_member_self (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedTriple (unmarked S) plane plane) (i := (1 : Fin 2)) (j := (2 : Fin 3))
      (𝟙 plane)).trans ?_
    refine Eq.trans ?_ (congrArg (mapComponent _) (pickComponent_apply
      (Function.injective_of_subsingleton fun _ : Fin 1 => (1 : Fin 2)) 0).symm)
    exact congrArg Sum.inr (congrArg (Sigma.mk _) (unmarkedFunctor.map_id _).symm)

/-- Forgetting the discs keeps nothing. -/
theorem twicePlanesHom_surface (x : planes.{w + 1} 2 ⟶ planes 0)
    (f : planes.{w + 1} 0 ⟶ single S) :
    twicePlanesHom S ≫ inertTo (markedTriple (unmarked S) plane plane) (0 : Fin 3) =
      unmarkedFamilies.map (x ≫ f) := by
  obtain rfl : x = pick Fin.elim0 := hom_ext_planeProj fun i => i.elim0
  refine markedHom_ext fun i => (comp_inertTo_apply _ _ i).trans ?_
  refine Eq.trans ?_ ((unmarkedFamilies_map_component (pick Fin.elim0 ≫ f) i).trans
    (congrArg (mapComponent _) ((Fam.comp_apply (pick Fin.elim0) f i).trans
      (congrArg (Fam.compComponent · f.1)
      (pickComponent_eq_inl (σ := (Fin.elim0 : Fin 0 → Fin 2)) fun j => j.elim0))))).symm
  fin_cases i
  · exact comp_member_ne (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedTriple (unmarked S) plane plane) (i := (0 : Fin 2)) (j := (0 : Fin 3))
      (j' := (1 : Fin 3)) (show (1 : Fin 3) ≠ 0 by decide) (𝟙 plane)
  · exact comp_member_ne (X := unmarkedFamilies.obj (planes.{w + 1} 2))
      (Y := markedTriple (unmarked S) plane plane) (i := (1 : Fin 2)) (j := (0 : Fin 3))
      (j' := (2 : Fin 3)) (show (2 : Fin 3) ≠ 0 by decide) (𝟙 plane)

/-- The two discs alone are the two planes. -/
theorem twicePlanesHom_keepLastTwo :
    twicePlanesHom S ≫ keepLastTwo (unmarked S) plane plane = planesPairHom :=
  inertTo_jointly_mono fun j => by
    fin_cases j
    · exact (Category.assoc _ _ _).trans ((congrArg (twicePlanesHom S ≫ ·)
        (keepLastTwo_inertTo_zero _ _ _)).trans
          ((twicePlanesHom_discs S).1.trans planesPairHom_fst.symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (twicePlanesHom S ≫ ·)
        (keepLastTwo_inertTo_one _ _ _)).trans
          ((twicePlanesHom_discs S).2.trans planesPairHom_snd.symm))

variable {S} (y : TamePlanes S 0)

/-- Planes beside no other planes, seen in the pair: the surface. -/
theorem map_besideDisc_fst {n : ℕ} (x : planes.{w + 1} n ⟶ planes 1) :
    (unmarkedFamilies.map (x ≫ besideDisc S 0 y) ≫ withDiskPairHom S) ≫
        inertTo (markedPair (unmarked S) plane) (0 : Fin 2) =
      unmarkedFamilies.map ((x ≫ pick Fin.succ) ≫ y.planes.toHom) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (withDiskPairHom_fst S)).trans
    ((unmarkedFamilies.map_comp _ _).symm.trans (congrArg (fun g => unmarkedFamilies.map g)
      ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (besideDisc_fst y)).trans
        (Category.assoc _ _ _).symm)))))

/-- Planes beside no other planes, seen in the pair: the plane. -/
theorem map_besideDisc_snd {n : ℕ} (x : planes.{w + 1} n ⟶ planes 1) :
    (unmarkedFamilies.map (x ≫ besideDisc S 0 y) ≫ withDiskPairHom S) ≫
        inertTo (markedPair (unmarked S) plane) (1 : Fin 2) =
      unmarkedFamilies.map x :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (withDiskPairHom_snd S)).trans
    ((unmarkedFamilies.map_comp _ _).symm.trans (congrArg (fun g => unmarkedFamilies.map g)
      ((Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) ((besideDisc_snd y).trans planeProj_zero)).trans
        (Category.comp_id _))))))

/-- The surface beside the first plane. -/
theorem twicePlanesHom_keepFirstTwo :
    twicePlanesHom S ≫ keepFirstTwo (unmarked S) plane plane =
      unmarkedFamilies.map (pick (fun _ : Fin 1 => (0 : Fin 2)) ≫ besideDisc S 0 y) ≫
        withDiskPairHom S :=
  inertTo_jointly_mono fun j => by
    fin_cases j
    · exact ((Category.assoc _ _ _).trans ((congrArg (twicePlanesHom S ≫ ·)
        (keepFirstTwo_inertTo_zero _ _ _)).trans (twicePlanesHom_surface S _ _))).trans
          (map_besideDisc_fst y _).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (twicePlanesHom S ≫ ·)
        (keepFirstTwo_inertTo_one _ _ _)).trans (twicePlanesHom_discs S).1)).trans
          (map_besideDisc_snd y _).symm

/-- Multiplying the two discs beside the surface. -/
theorem twicePlanesHom_besideMulHom :
    twicePlanesHom S ≫ besideMulHom (unmarked S) =
      unmarkedFamilies.map (mulMap.toHom ≫ besideDisc S 0 y) ≫ withDiskPairHom S :=
  inertTo_jointly_mono fun j => by
    fin_cases j
    · exact ((Category.assoc _ _ _).trans ((congrArg (twicePlanesHom S ≫ ·)
        (joinLast_inertTo_zero leftHalf rightHalf disjoint_halves (hits_id _) _)).trans
          (twicePlanesHom_surface S _ _))).trans (map_besideDisc_fst y _).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg (twicePlanesHom S ≫ ·)
        (joinLast_inertTo_one leftHalf rightHalf disjoint_halves (hits_id _) _ disjoint_halves
          fun _ hq => absurd hq (Finset.notMem_empty _))).trans ?_)).trans
            (map_besideDisc_snd y _).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ planesMulHom)
        (twicePlanesHom_keepLastTwo S)).trans planesPairHom_mul)

/-- The halves of a plane moved to two round discs, seen without marks. -/
def mulBackPath : Path (X := unmarkedFamilies.obj (planes.{w + 1} 2) ⟶ markedOne plane)
    (planesPairHom.{w} ≫ planesMulHom)
    (unmarkedFamilies.map (configHom (DiscConfiguration.pair 0)) ≫ 𝟙 (markedOne plane)) :=
  (pairBack.map (continuous_unmarkedFamilies_map _ _)).cast planesPairHom_mul (Category.comp_id _)

theorem continuous_map_comp_withDiskPairHom :
    Continuous fun x : planes.{w + 1} 2 ⟶ planes 1 =>
      unmarkedFamilies.map (x ≫ besideDisc S 0 y) ≫ withDiskPairHom S :=
  (coveringClass.continuous_comp _ _ _).comp
    (((continuous_unmarkedFamilies_map _ _).comp
      (((fullPart IsFamily.{w}).continuous_comp _ _ _).comp
      (continuous_id.prodMk continuous_const))).prodMk continuous_const)

/-- The halves moved to two round discs, beside the surface. -/
def halvesBackPath : Path (twicePlanesHom S ≫ besideMulHom (unmarked S))
    (unmarkedFamilies.map (configHom (DiscConfiguration.pair 0) ≫ besideDisc S 0 y) ≫
      withDiskPairHom S) :=
  (pairBack.map (continuous_map_comp_withDiskPairHom y)).cast (twicePlanesHom_besideMulHom y) rfl

/-- Beside the halves the surface stays. -/
theorem halvesBackPath_fst (t : unitInterval) :
    halvesBackPath y t ≫ inertTo (markedPair (unmarked S) plane) (0 : Fin 2) =
      twicePlanesHom S ≫ besideMulHom (unmarked S) ≫
        inertTo (markedPair (unmarked S) plane) (0 : Fin 2) :=
  ((map_besideDisc_fst y _).trans (congrArg (fun x => unmarkedFamilies.map (x ≫ y.planes.toHom))
    (hom_ext_planeProj fun i => i.elim0))).trans
      ((map_besideDisc_fst y _).symm.trans ((congrArg (· ≫ _)
        (twicePlanesHom_besideMulHom y)).symm.trans (Category.assoc _ _ _)))

/-- Beside the surface the halves move as alone. -/
theorem halvesBackPath_snd (t : unitInterval) :
    halvesBackPath y t ≫ inertTo (markedPair (unmarked S) plane) (1 : Fin 2) = mulBackPath.{w} t :=
  map_besideDisc_snd y _

/-! ### Attaching -/

variable {T : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ T} {j : S ⟶ T}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {c : Surface.plane.{w + 1} false ⟶ S} (hc : c ≫ j = Surface.punctureMap ≫ e)
  (hp : Surface.IsProperAtEnd c)

include hc in
/-- Along the isotopy of the site the two planes are those of the isotopy of tame planes. -/
theorem twicePlanesHom_insAssocPath (t : unitInterval) :
    twicePlanesHom S ≫ insAssocPath hr t =
      unmarkedFamilies.map (tameAssocPlanes y c hp (unitInterval.symm t)).planes.toHom := by
  obtain rfl : chartCollar hr = c :=
    Surface.hom_eq_of_comp_eq j ((chartCollar_comp hr).trans hc.symm)
  refine Eq.trans ?_ (congrArg (fun g => unmarkedFamilies.map g)
    (congrArg PlanesInto.toHom (precomp_assocStrips _ (unitInterval.symm t)))).symm
  have hmix : ∀ a b : IncreasingMap,
      IncreasingMap.mix (unitInterval.symm t) a b = IncreasingMap.mix t b a := fun a b =>
    IncreasingMap.ext fun x => by
      simp only [IncreasingMap.mix_apply, unitInterval.coe_symm_eq]
      ring
  refine markedHom_ext fun (i : Fin 2) => ?_
  fin_cases i
  all_goals
    refine singleInr_congr ((Category.id_comp _).trans ?_)
    exact congrArg (fun a => Surface.planeProd a IncreasingMap.id ≫ chartCollar hr)
      (hmix _ _).symm

include hc in
/-- The halves beside the surface, attached. -/
theorem halvesBackPath_insHom (t : unitInterval) :
    halvesBackPath y t ≫ insHom hr =
      unmarkedFamilies.map (tamePairPath y c hp (unitInterval.symm t)).planes.toHom :=
  ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (withDiskPairHom_insHom hr hp hc)).trans
    (Functor.map_comp _ _ _).symm)).trans (congrArg (fun g => unmarkedFamilies.map g)
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (besideDisc_attach c hp y))).trans
        ((TamePlanes.attach c hp 0 y).planes.toHom_precomp _).symm))

/-- Two planes attached in turn move to the round discs of the attached plane. -/
def assocBackPath : Path (twicePlanesHom S ≫ insBesideHom hr ≫ insHom hr)
    ((unmarkedFamilies.map (configHom (DiscConfiguration.pair 0) ≫ besideDisc S 0 y) ≫
      withDiskPairHom S) ≫ insHom hr) :=
  (pathPrecomp coveringClass.continuous_comp (twicePlanesHom S) (insAssocPath hr)
      (h := twicePlanesHom S ≫ insBesideHom hr ≫ insHom hr)
      (h' := twicePlanesHom S ≫ besideMulHom (unmarked S) ≫ insHom hr) rfl rfl).trans
    (pathPostcomp coveringClass.continuous_comp (halvesBackPath y) (insHom hr)
      (h := twicePlanesHom S ≫ besideMulHom (unmarked S) ≫ insHom hr)
      (Category.assoc _ _ _) rfl)

include hc in
/-- It is the isotopy of associativity of tame planes, read backwards. -/
theorem assocBackPath_apply (t : unitInterval) :
    assocBackPath y hr t =
      unmarkedFamilies.map (tameAssocPath y c hp (unitInterval.symm t)).planes.toHom := by
  refine (Path.trans_apply _ _ _).trans (Eq.trans ?_ (congrArg
    (fun g : TamePlanes S 2 => unmarkedFamilies.map g.planes.toHom)
    (((DFunLike.congr_fun (Path.trans_symm (tamePairPath y c hp) (tameAssocPlanes y c hp))
      t :) : _).trans (Path.trans_apply _ _ _)).symm))
  split_ifs with h
  · exact twicePlanesHom_insAssocPath y hr hc hp _
  · exact halvesBackPath_insHom y hr hc hp _

end FactorizationHomology.Bridge

end
