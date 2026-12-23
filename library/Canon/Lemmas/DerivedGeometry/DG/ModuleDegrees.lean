import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeConnective
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# Degrees of modules along coCartesian edges

A coCartesian edge of single modules is, up to a quasi-isomorphism, the edge to a base change.
So it keeps modules without homology in negative degrees, and over a flat map of algebras also
those without homology in positive degrees.

## Main results

* `DerivedGeometry.connective_of_isCoCartesianEdge`;
* `DerivedGeometry.coconnective_of_isCoCartesianEdge`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The single modules without homology in negative degrees. -/
abbrev connectiveSingleModules :
    Set ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌) :=
  {x | ∀ a, ∀ n : ℤ, n < 0 → ((tupleOf x.1).obj a).toDGModule.HomologyVanishes n}

variable (k) in
/-- The single modules without homology in positive degrees. -/
abbrev coconnectiveSingleModules :
    Set ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌) :=
  {x | ∀ a, ∀ n : ℤ, 0 < n → ((tupleOf x.1).obj a).toDGModule.HomologyVanishes n}

/-- Vanishing of homology passes along a quasi-isomorphism. -/
theorem homologyVanishes_of_quasiIsomorphism {A : CommDGAlgCat.{u} k} {M N : DGModule A.obj}
    {g : M ⟶ N} (hg : DGModule.quasiIsomorphisms A.obj g) {n : ℤ} (hM : M.HomologyVanishes n) :
    N.HomologyVanishes n := fun y hy => by
  obtain ⟨x, hx, hxy⟩ := (hg n).1 y hy
  have := sub_mem (DGModule.map_mem_boundaries g (hM hx)) hxy
  rwa [sub_sub_cancel] at this

namespace SemifreePair

variable {X Y : SemifreePair k}

/-- The tuple at the start of the edge of a map of pairs. -/
theorem tupleOf_δ_one_edge (f : X ⟶ Y) : tupleOf ((moduleFamily k).δ 1 (edge f)) = X.tuple :=
  congrArg tupleOf (SSet.δ_naturality_apply (toFamily k) 1 (ComposableArrows.mk₁ f)).symm

/-- The tuple at the end of the edge of a map of pairs. -/
theorem tupleOf_δ_zero_edge (f : X ⟶ Y) : tupleOf ((moduleFamily k).δ 0 (edge f)) = Y.tuple :=
  congrArg tupleOf (SSet.δ_naturality_apply (toFamily k) 0 (ComposableArrows.mk₁ f)).symm

/-- The edge of a map of pairs lies over the edge of its map of algebras. -/
theorem moduleFamilyToAlgebra_edge (f : X ⟶ Y) :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) (edge f) = (algebraEdge (algMap f)).edge := by
  have he : edge f = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((toTuples k ⋙ tupleConstantForms k).map f)) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [he]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched (moduleTuplesToAlgebras k)) (op ⦋1⦌))
    (ComposableArrows.mk₁ ((toTuples k ⋙ tupleConstantForms k).map f))).trans ?_
  refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Subtype.ext (NatTrans.ext (funext fun n => tupleExtension_algHom (tupleHom f) n))

end SemifreePair

variable [Algebra ℚ k] (hM : IsCoCartesianFibration (moduleFamilyProj k))
include hM

/-- A coCartesian edge of single modules is that of a semilinear map whose extension to the base
change is a quasi-isomorphism. -/
theorem exists_pair_of_isCoCartesianEdge
    {e : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (moduleOneProj k) e) :
    ∃ (X Y : SemifreePair k) (f : X ⟶ Y), SemifreePair.edge f = e.1 ∧
      DGModule.quasiIsomorphisms Y.alg.1.obj
        (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)) := by
  obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edge_eq e
  refine ⟨X, Y, f, hf, (SemifreePair.isCoCartesianEdge_edge_proj_iff f).1 ?_⟩
  exact hf ▸ (Straightening.isCoCartesianEdge_app_iff_of_isPullback hM isPullback_moduleOneProj e).2 he

/-- **Base change keeps connective modules connective.** -/
theorem connective_of_isCoCartesianEdge
    (e : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge (moduleOneProj k) e)
    (h : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 1 e ∈ connectiveSingleModules k) :
    (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 e ∈ connectiveSingleModules k := by
  obtain ⟨X, Y, f, hf, hq⟩ := exists_pair_of_isCoCartesianEdge hM he
  have h₁ : tupleOf ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 1 e).1 = X.tuple :=
    (congrArg (fun z => tupleOf ((moduleFamily k).δ 1 z)) hf).symm.trans
      (SemifreePair.tupleOf_δ_one_edge f)
  have h₀ : tupleOf ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 e).1 = Y.tuple :=
    (congrArg (fun z => tupleOf ((moduleFamily k).δ 0 z)) hf).symm.trans
      (SemifreePair.tupleOf_δ_zero_edge f)
  have hX : ∀ a, ∀ n : ℤ, n < 0 → (X.tuple.obj a).toDGModule.HomologyVanishes n :=
    Eq.mp (congrArg (fun T : SemifreeTuple k =>
      ∀ a, ∀ n : ℤ, n < 0 → (T.obj a).toDGModule.HomologyVanishes n) h₁) h
  refine Eq.mpr (congrArg (fun T : SemifreeTuple k =>
    ∀ a, ∀ n : ℤ, n < 0 → (T.obj a).toDGModule.HomologyVanishes n) h₀) fun a n hn => ?_
  exact homologyVanishes_of_quasiIsomorphism hq
    (SemifreeModule.homologyVanishes_baseChange_of_connective (SemifreePair.algMap f)
    (IsSemifree.deg_eq_bot X.alg.2) (IsSemifree.deg_eq_bot Y.alg.2)
    (fun m hm => hX (⟨0, Nat.one_pos⟩ : Fin 1) m hm) hn)

/-- **Flat base change keeps coconnective modules coconnective.** -/
theorem coconnective_of_isCoCartesianEdge
    (e : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge (moduleOneProj k) e)
    (hflat : animatedAlgebras.IsFlat ((toAnimated k).app _ ((moduleOneProj k).app _ e)))
    (h : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 1 e ∈ coconnectiveSingleModules k) :
    (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 e ∈ coconnectiveSingleModules k := by
  obtain ⟨X, Y, f, hf, hq⟩ := exists_pair_of_isCoCartesianEdge hM he
  have hfl : CommDGAlgCat.IsFlatMap (SemifreePair.algMap f) := by
    refine isFlatMap_of_isFlat _ ?_
    rw [← SemifreePair.moduleFamilyToAlgebra_edge, hf]
    exact hflat
  have h₁ : tupleOf ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 1 e).1 = X.tuple :=
    (congrArg (fun z => tupleOf ((moduleFamily k).δ 1 z)) hf).symm.trans
      (SemifreePair.tupleOf_δ_one_edge f)
  have h₀ : tupleOf ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 e).1 = Y.tuple :=
    (congrArg (fun z => tupleOf ((moduleFamily k).δ 0 z)) hf).symm.trans
      (SemifreePair.tupleOf_δ_zero_edge f)
  have hX : ∀ a, ∀ n : ℤ, 0 < n → (X.tuple.obj a).toDGModule.HomologyVanishes n :=
    Eq.mp (congrArg (fun T : SemifreeTuple k =>
      ∀ a, ∀ n : ℤ, 0 < n → (T.obj a).toDGModule.HomologyVanishes n) h₁) h
  refine Eq.mpr (congrArg (fun T : SemifreeTuple k =>
    ∀ a, ∀ n : ℤ, 0 < n → (T.obj a).toDGModule.HomologyVanishes n) h₀) fun a n hn => ?_
  exact homologyVanishes_of_quasiIsomorphism hq
    (SemifreeModule.homologyVanishes_baseChange_of_flat hfl (hX (⟨0, Nat.one_pos⟩ : Fin 1) n hn))

end DerivedGeometry
