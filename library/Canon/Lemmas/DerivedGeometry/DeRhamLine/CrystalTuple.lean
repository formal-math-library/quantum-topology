import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModuleMaps
import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalMaps

/-!
# The crystal of one connection at a point, as the tuple of one module

At a point the crystal of one module with connection is the tuple of one semifree module, and
maps to it from free modules are maps of modules.

## Main results

* `DerivedGeometry.DeRhamLine.crystalFunctor_obj`;
* `DerivedGeometry.DeRhamLine.edge_crystalHom`.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.Koszul InfinityCat

namespace DerivedGeometry

variable {k : Type u}

/-- An identification of the target does not change the edge of a map of tuples. -/
theorem SemifreeTuples.edge_comp_eqToHom [CommRing k] {X Y Y' : SemifreeTuples k} (f : X ⟶ Y)
    (h : Y = Y') : SemifreeTuples.edge (f ≫ eqToHom h) = SemifreeTuples.edge f := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

namespace DeRhamLine

variable [Field k] [CharZero k] {R : CommDGAlgCat.{u} k} {ι : Type u}
  {W : ConnectionModule (lineDerivation k)}

/-- **The crystal at a point is the tuple of one module.** -/
theorem crystalFunctor_obj (z : LinePoint k) :
    (crystalFunctor W).obj z = oneTuple ((pointsModel k).obj z) (crystalModule W z 0) :=
  congrArg (fun N : Fin 1 → SemifreeModule ((pointsModel k).obj z).1.obj =>
      (⟨(pointsModel k).obj z, FinPtd.of 1, N⟩ : SemifreeTuple k))
    (funext fun a : Fin 1 => congrArg (crystalModule W z) (Fin.fin_one_eq_zero a))

/-- A map to a tuple in one position is the map of modules at the position. -/
theorem unaryHom_comp_eqToHom {S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    {X N' : SemifreeModule S.1.obj} (N : Fin 1 → SemifreeModule S.1.obj) (hN : N = fun _ => N')
    (g : ∀ a, X.toDGModule ⟶ (N a).toDGModule) (g' : X.toDGModule ⟶ N'.toDGModule)
    (hg : ∀ x, HEq ((g 0).toLinearMap x) (g'.toLinearMap x)) :
    (InducedCategory.homMk (ModuleTuple.unaryHom (X := (oneTuple S X).toModuleTuple)
        (Y := (⟨S, FinPtd.of 1, N⟩ : SemifreeTuple k).toModuleTuple) (𝟙 S.1)
        (𝟙 (FinPtd.of.{u} 1)) id (fun j => ModuleTuple.fibre_id j)
        fun a => ModuleTuple.toRestrictId (g a)) :
      @Quiver.Hom (SemifreeTuples k) _ (oneTuple S X) ⟨S, FinPtd.of 1, N⟩) ≫
      eqToHom (congrArg (fun N : Fin 1 → SemifreeModule S.1.obj =>
        (⟨S, FinPtd.of 1, N⟩ : SemifreeTuple k)) hN) =
      SemifreeTuples.oneHom g' := by
  subst hN
  rw [eqToHom_refl, Category.comp_id]
  refine InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun a x => ?_)
  obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
  exact eq_of_heq (hg _)

/-- **The edge of a map from a free module to the crystal is that of the map of modules.** -/
theorem edge_crystalHom (z : LinePoint k) (ψ : R ⟶ ((pointsModel k).obj z).1)
    (v : ι → W.toSemifree.basis →₀ z.alg)
    (hv : ∀ i, v i ∈ (fibreAt W z.pt).toDGModule.deg 0)
    (hd : ∀ i, (fibreAt W z.pt).toDGModule.d (v i) = 0) :
    SemifreeTuples.edge (crystalHom W z ψ v hv hd) =
      SemifreeTuples.edge (SemifreeTuples.oneHom (crystalLift W z ψ v hv hd 0)) := by
  refine Eq.trans (SemifreeTuples.edge_comp_eqToHom _ (crystalFunctor_obj z)).symm
    (congrArg SemifreeTuples.edge ?_)
  have h := unaryHom_comp_eqToHom (S := (pointsModel k).obj z)
    (X := (freeModule R ι).baseChange ψ.hom) (N' := crystalModule W z 0)
    (fun a => crystalModule W z a)
    (funext fun a : Fin 1 => congrArg (crystalModule W z) (Fin.fin_one_eq_zero a))
    (fun a => crystalLift W z ψ v hv hd a) (crystalLift W z ψ v hv hd 0) fun _ => HEq.rfl
  exact h

end DeRhamLine

end DerivedGeometry
