import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalCycles
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsPush
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModels
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary

/-!
# Maps from free modules to the crystal of a connection

Cycles of degree zero in the base changes at a point give a map from the free module on them,
base changed to the algebra of the point, to the crystal.  If the cycles at two points correspond
under transport, the maps commute strictly with the transitions.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.freeModule R ι`: the free module in degree zero;
* `DerivedGeometry.DeRhamLine.crystalLift`, `crystalHom`: the maps of modules and of tuples;
* `DerivedGeometry.DeRhamLine.changeTupleHom_crystalHom`: naturality.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.Koszul InfinityCat

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k] {W : ConnectionModule (lineDerivation k)}
  {R : CommDGAlgCat.{u} k} {ι : Type u}

variable (R ι) in
/-- The free module on generators of degree zero. -/
abbrev freeModule : SemifreeModule R.obj :=
  SemifreeModule.free R.obj fun _ : ι => (0 : ℤ)

variable (W) in
/-- The map of modules given by cycles at a point. -/
def crystalLift (z : LinePoint k) (ψ : R ⟶ ((pointsModel k).obj z).1)
    (v : ι → W.toSemifree.basis →₀ z.alg)
    (hv : ∀ i, v i ∈ (fibreAt W z.pt).toDGModule.deg 0)
    (hd : ∀ i, (fibreAt W z.pt).toDGModule.d (v i) = 0) (a : Fin 1) :
    ((freeModule R ι).baseChange ψ.hom).toDGModule ⟶ (crystalModule W z a).toDGModule :=
  ((freeModule R ι).baseChange ψ.hom).lift (N := (crystalModule W z a).toDGModule)
    (fun i => crystalSec W z a (v i)) (fun i => (crystalResolution W z a).sec_mem (hv i))
    fun i => (d_crystalSec W (hd i)).trans (by
      refine ((congrArg _ (show ((freeModule R ι).baseChange ψ.hom).differential i = 0 from
        Finsupp.ext fun _ => map_zero ψ.hom.toAlgHom)).trans (map_zero _)).symm)

/-- The map of modules sends a generator to the section of its cycle. -/
theorem crystalLift_gen {z : LinePoint k} (ψ : R ⟶ ((pointsModel k).obj z).1)
    (v : ι → W.toSemifree.basis →₀ z.alg)
    (hv : ∀ i, v i ∈ (fibreAt W z.pt).toDGModule.deg 0)
    (hd : ∀ i, (fibreAt W z.pt).toDGModule.d (v i) = 0) (a : Fin 1) (i : ι) :
    (crystalLift W z ψ v hv hd a).toLinearMap
        (((freeModule R ι).baseChange ψ.hom).gen i).val = crystalSec W z a (v i) :=
  ((freeModule R ι).baseChange ψ.hom).lift_gen (N := (crystalModule W z a).toDGModule) _ _ _ i

variable (W) in
/-- The map of tuples given by cycles at a point. -/
def crystalHom (z : LinePoint k) (ψ : R ⟶ ((pointsModel k).obj z).1)
    (v : ι → W.toSemifree.basis →₀ z.alg)
    (hv : ∀ i, v i ∈ (fibreAt W z.pt).toDGModule.deg 0)
    (hd : ∀ i, (fibreAt W z.pt).toDGModule.d (v i) = 0) :
    @Quiver.Hom (SemifreeTuples k) _
      (oneTuple ((pointsModel k).obj z) ((freeModule R ι).baseChange ψ.hom))
      ((crystalFunctor W).obj z) :=
  InducedCategory.homMk (ModuleTuple.unaryHom
    (X := (oneTuple ((pointsModel k).obj z) ((freeModule R ι).baseChange ψ.hom)).toModuleTuple)
    (Y := ((crystalFunctor W).obj z).toModuleTuple) (𝟙 _) (𝟙 (FinPtd.of.{u} 1)) id
    (fun j => ModuleTuple.fibre_id j)
    fun a => ModuleTuple.toRestrictId (crystalLift W z ψ v hv hd a))

variable {z w : LinePoint k} (f : z ⟶ w) {ψ : R ⟶ ((pointsModel k).obj z).1}
  {ψ' : R ⟶ ((pointsModel k).obj w).1} (hψ : ψ ≫ ((pointsModel k).map f).hom = ψ')
  {v : ι → W.toSemifree.basis →₀ z.alg} {hv : ∀ i, v i ∈ (fibreAt W z.pt).toDGModule.deg 0}
  {hd : ∀ i, (fibreAt W z.pt).toDGModule.d (v i) = 0}
  {v' : ι → W.toSemifree.basis →₀ w.alg} {hv' : ∀ i, v' i ∈ (fibreAt W w.pt).toDGModule.deg 0}
  {hd' : ∀ i, (fibreAt W w.pt).toDGModule.d (v' i) = 0}

/-- **Transported cycles give commuting maps.** -/
theorem changeTupleHom_crystalHom
    (h : ∀ i, pushLin W f.toAlgHom w.pt (displacement f) (v i) = v' i) :
    StrictModels.changeTupleHom ((pointsModel k).map f).hom hψ (freeModule R ι) ≫
        crystalHom W w ψ' v' hv' hd' =
      crystalHom W z ψ v hv hd ≫ (crystalFunctor W).map f := by
  refine InducedCategory.hom_ext ?_
  let F := (StrictModels.changeTupleHom ((pointsModel k).map f).hom hψ (freeModule R ι) ≫
    crystalHom W w ψ' v' hv' hd').hom
  let G := (crystalHom W z ψ v hv hd ≫ (crystalFunctor W).map f).hom
  show F = G
  have hA : F.algHom = G.algHom := by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ ((crystalFunctor W).map f).hom.algHom
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [crystalFunctor_map_hom]
    rfl
  have hI : F.indexHom = G.indexHom := by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ ((crystalFunctor W).map f).hom.indexHom
    rw [crystalFunctor_map_hom]
    rfl
  refine ModuleTuple.Hom.ext hA hI fun j x => sub_eq_zero.1 ?_
  let M : Fin 1 → SemifreeModule ((pointsModel k).obj z).1.obj :=
    fun _ => (freeModule R ι).baseChange ψ.hom
  have hG : IsGradedMultilinear F.algHom.hom (fun b => (M b).toDGModule) (fibre F.indexHom j)
      (crystalModule W w j).toDGModule 0 0 (G.maps j).toFun := by
    rw [hA, hI]
    exact (G.maps j).isGradedMultilinear
  refine ((F.maps j).isGradedMultilinear.sub hG).eq_zero (M := M)
    (fun i => sub_eq_zero.2 ?_) x
  have hj : j ∈ fibre F.indexHom j := mem_fibre.2 rfl
  let i₀ : ι := i ⟨j, hj⟩
  have hgen : genTuple (M := M) i j = (M j).gen i₀ := genTuple_of_mem i hj
  refine (ModuleTuple.comp_unaryHom_maps _ _ _ _ _ _ j _).trans ?_
  change _ = ((crossing _ _ _).negOnePow : ℤ) • (((crystalFunctor W).map f).hom.maps j).toFun _
  rw [show crossing (crystalHom W z ψ v hv hd).hom.indexHom _ _ = 0 from
    crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  let N' := (freeModule R ι).baseChange ψ'.hom
  have hpush : (freeModule R ι).baseChangeMap ψ.hom ψ'.hom ((pointsModel k).map f).hom.hom
      (genTuple (M := M) i j).val = (N'.gen i₀).val := by
    rw [hgen]
    exact (Finsupp.mapRange_single (hf := map_zero ((pointsModel k).map f).hom.hom.toAlgHom)).trans
      (congrArg (Finsupp.single i₀) (map_one ((pointsModel k).map f).hom.hom.toAlgHom))
  refine ((congrArg (crystalLift W w ψ' v' hv' hd' j).toLinearMap hpush).trans
    (crystalLift_gen ψ' v' hv' hd' j i₀)).trans ?_
  let y : ∀ _ : Fin 1, (fibreAt W z.pt).toDGModule.Homog := fun _ => ⟨0, v i₀, hv i₀⟩
  refine ((congrArg (crystalSec W w j) (h i₀)).symm.trans
    (crystalFunctor_map_sec f j y (hd i₀)).symm).trans ?_
  refine (((crystalFunctor W).map f).hom.maps j).congr' fun b _ => DGModule.Homog.ext ?_ ?_
  · change (0 : ℤ) = ∑ c ∈ fibre (𝟙 (FinPtd.of.{u} 1) : _ ⟶ _) (show Fin 1 from b),
      (genTuple (M := M) i c).degree
    refine ((Finset.sum_congr (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) (show Fin 1 from b))
      fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans ?_)).symm
    obtain rfl : b = j := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg DGModule.Homog.degree hgen
  · obtain rfl : b = j := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ (congrArg (crystalLift W z ψ v hv hd b).toLinearMap
      (congrArg DGModule.Homog.val hgen)).symm
    exact (crystalLift_gen ψ v hv hd b i₀).symm

end DerivedGeometry.DeRhamLine
