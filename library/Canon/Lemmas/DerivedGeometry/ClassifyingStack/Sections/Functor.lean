import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ReplacementTwist
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TorsorFamily
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Components
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# Complexes of representations as sections over the trivial torsors

Along every map of trivial torsors the replaced extensions of scalars of a tuple of complexes of
representations extend to quasi-isomorphisms of base changes.  So the complexes give coCartesian
sections of the family of modules over the trivial torsors, over the positions.

## Main definitions and results

* `DerivedGeometry.TrivialTorsors.sections`: the coCartesian sections, with `sectionsProj`;
* `DerivedGeometry.ComoduleTuple.isCoCartesianEdge_torsorFamily`;
* `DerivedGeometry.ComoduleTuple.toSections`, with `toSections_proj`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry.Koszul DerivedGeometry.ComoduleComplex

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]

namespace TrivialTorsors

/-- The coCartesian sections of the family of modules over the trivial torsors. -/
abbrev sections :
    ((ihom (nerve (TrivialTorsors k H))).obj (moduleFamily k) ⊗ NFin.{u + 1}).Subcomplex :=
  coCartesianSections (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1})

/-- The sections lie over pointed finite sets. -/
abbrev sectionsProj : (sections k H : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  coCartesianSectionsProj (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1})

end TrivialTorsors

namespace ComoduleTuple

open TrivialTorsors

variable {k H}

omit [CharZero k] in
/-- The map of extensions of scalars at one position, over a map of torsors. -/
theorem exists_twist_component {a b : TrivialTorsors k H} (h : a ⟶ b) (X : ComoduleTuple k H)
    (j : Fin X.index.card) :
    ∃ T : (X.obj j).extension a.base ⟶
        ((X.obj j).extension b.base).restrictScalars (CommDGAlgCat.ofAlgebraMap h.base.hom).hom,
      (∀ y, ((extensionMap h (𝟙 X)).maps j).toFun y = T.toLinearMap (y j).val) ∧
        ∀ x, T.toLinearMap ((X.obj j).toExtension a.base x) = (X.obj j).twist (pointHom h) x := by
  classical
  obtain ⟨T, hT⟩ := MultilinearMap.exists_semilinear ((extensionMap h (𝟙 X)).maps j)
    (ModuleTuple.fibre_id j)
  refine ⟨T, hT, fun x => ?_⟩
  induction x using DGModule.induction_on (M := (X.obj j).toDGModule) with
  | h₀ =>
    rw [map_zero, map_zero]
    exact map_zero T.toLinearMap
  | hadd u v hu hv =>
    rw [map_add, map_add, ← hu, ← hv]
    exact map_add T.toLinearMap _ _
  | hmem n u hu =>
    let z : ∀ i, (X.obj i).toDGModule.Homog :=
      Function.update (fun i => (X.obj i).toDGModule.zeroHomog) j ⟨n, u, hu⟩
    have hz : (z j).val = u := by simp [z]
    have e := twistMap_apply h.base (pointHom h) ((𝟙 X : X ⟶ X).1.maps j) z
    have e' := (hT (extensionTuple a.base z)).symm.trans e
    refine Eq.trans ?_ (e'.trans (congrArg ((X.obj j).twist (pointHom h)) hz))
    exact congrArg (fun w => T.toLinearMap ((X.obj j).toExtension a.base w)) hz.symm

/-- At one position the replaced map extends to a quasi-isomorphism of base changes. -/
theorem quasiIsomorphisms_replacementLift {a b : TrivialTorsors k H} (h : a ⟶ b)
    (X : ComoduleTuple k H) (j : Fin X.index.card)
    (G : (ModuleTuple.replacementModule (ModuleTuple.restrictObj (resolutionProjNat k)
        (extensionObj a X)) j).toDGModule ⟶
      DGModule.restrictScalars (resolutionMap (CommDGAlgCat.ofAlgebraMap h.base.hom)).hom
        (ModuleTuple.replacementModule (ModuleTuple.restrictObj (resolutionProjNat k)
          (extensionObj b X)) j).toDGModule)
    (hG : ∀ z, (((ModuleTuple.replacementAlong (resolutionProjNat k)).map
        (extensionMap h (𝟙 X))).maps j).toFun z = G.toLinearMap (z j).val) :
    DGModule.quasiIsomorphisms (semifreeResolution (CommDGAlgCat.ofAlgebra k b.base)).obj
      (DGModule.baseChangeLift (resolutionMap (CommDGAlgCat.ofAlgebraMap h.base.hom)).hom G) := by
  classical
  obtain ⟨T, hT, hT'⟩ := exists_twist_component h X j
  refine quasiIsomorphisms_baseChangeLift_replacement h.base (M := X.obj j) (N := X.obj j)
    (u := 𝟙 (X.obj j).toDGModule) (DGModule.quasiIsomorphisms_of_bijective
      Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩) (g := pointHom h)
    (g' := (Units.val ((h.elem : HopfAlgebra.Points k H b.base)⁻¹)).ofConv)
    (Units.inv_mul (h.elem : HopfAlgebra.Points k H b.base))
    (Units.mul_inv (h.elem : HopfAlgebra.Points k H b.base))
    (ModuleTuple.quasiIsomorphisms_replacementComponent (resolutionProjNat k) (extensionObj a X) j)
    (ModuleTuple.quasiIsomorphisms_replacementComponent (resolutionProjNat k) (extensionObj b X) j)
    (G := G) (T := T) hT' fun i => ?_
  let Q := fun l => ModuleTuple.replacementModule (ModuleTuple.restrictObj
    (resolutionProjNat k) (extensionObj a X)) l
  let z : ∀ l, (Q l).toDGModule.Homog :=
    Function.update (fun l => (Q l).toDGModule.zeroHomog) j ((Q j).gen i)
  have hz : z j = (Q j).gen i := Function.update_self _ _ _
  refine (congrArg (fun w => (ModuleTuple.replacementComponent (resolutionProjNat k)
    (extensionObj b X) j).toLinearMap (G.toLinearMap (DGModule.Homog.val w))) hz).symm.trans ?_
  refine (congrArg (ModuleTuple.replacementComponent (resolutionProjNat k) (extensionObj b X)
    j).toLinearMap (hG z)).symm.trans ((ModuleTuple.replacementComponent_map (resolutionProjNat k)
      (extensionMap h (𝟙 X)) j z).trans ((hT _).trans ?_))
  exact congrArg (fun w => T.toLinearMap ((ModuleTuple.replacementComponent (resolutionProjNat k)
    (extensionObj a X) j).toLinearMap (DGModule.Homog.val w))) hz

/-- A map of tuples that keeps the positions gives a coCartesian edge once its replaced maps
extend to quasi-isomorphisms of base changes. -/
theorem isCoCartesianEdge_toSemifreeTuples {A B : CommDGAlgCat.{u} k} {n : ℕ}
    {M : Fin n → DGModule A.obj} {N : Fin n → DGModule B.obj}
    (m : (⟨A, FinPtd.of n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨B, FinPtd.of n, N⟩)
    (hm : m.indexHom = 𝟙 _)
    (hG : ∀ j (G : (ModuleTuple.replacementModule (ModuleTuple.restrictObj (resolutionProjNat k)
        (⟨A, FinPtd.of n, M⟩ : ModuleTuple.{u} k)) j).toDGModule ⟶
      DGModule.restrictScalars (resolutionMap m.algHom).hom
        (ModuleTuple.replacementModule (ModuleTuple.restrictObj (resolutionProjNat k)
          (⟨B, FinPtd.of n, N⟩ : ModuleTuple.{u} k)) j).toDGModule),
      (∀ z, (((ModuleTuple.replacementAlong (resolutionProjNat k)).map m).maps j).toFun z =
        G.toLinearMap (z j).val) →
      DGModule.quasiIsomorphisms (semifreeResolution B).obj
        (DGModule.baseChangeLift (resolutionMap m.algHom).hom G)) :
    IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map m)) := by
  choose G hG' using fun j : Fin n => MultilinearMap.exists_semilinear
    (((ModuleTuple.replacementAlong (resolutionProjNat k)).map m).maps j)
    (show fibre m.indexHom j = {j} from hm ▸ ModuleTuple.fibre_id.{u} j)
  exact SemifreeTuples.isCoCartesianEdge_edge (n := n)
    (R := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩)
    (S := ⟨semifreeResolution B, isSemifree_semifreeResolution B⟩) _ _
    ((ModuleTuple.toSemifreeTuples k).map m) hm
    (fun j => DGModule.baseChangeLift (resolutionMap m.algHom).hom (G j))
    (fun j => hG j (G j) (hG' j)) fun j x => (hG' j x).trans
      (congrArg (fun e => e.toLinearMap (x j).val)
        (DGModule.toBaseChangeHom_baseChangeLift (resolutionMap m.algHom).hom (G j))).symm

/-- Along a map of trivial torsors a tuple of complexes gives a coCartesian edge. -/
theorem isCoCartesianEdge_torsorFamily {a b : TrivialTorsors k H} (h : a ⟶ b)
    (X : ComoduleTuple k H) :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
      ((resolvedBaseChange k H).map (Prod.mkHom h (𝟙 X)))) :=
  match X with
  | ⟨⟨n⟩, M⟩ => isCoCartesianEdge_toSemifreeTuples (n := n)
      (A := CommDGAlgCat.ofAlgebra k a.base) (B := CommDGAlgCat.ofAlgebra k b.base)
      (M := fun i => (M i).extension a.base) (N := fun i => (M i).extension b.base)
      (extensionMap h (𝟙 (⟨FinPtd.of n, M⟩ : ComoduleTuple k H))) rfl fun j G hG =>
        quasiIsomorphisms_replacementLift h ⟨FinPtd.of n, M⟩ j G hG

/-- The family at a map of torsors and a tuple is the edge of the resolved map. -/
theorem torsorFamily_app_edge (e : (nerve (TrivialTorsors k H)) _⦋1⦌)
    (y : (nerve (ComoduleTuple k H)) _⦋0⦌) :
    (torsorFamily k H).app (op ⦋1⦌) (e, (nerve (ComoduleTuple k H)).σ 0 y) =
      SemifreeTuples.edge ((resolvedBaseChange k H).map
        (Prod.mkHom (ComposableArrows.hom e) (𝟙 (nerveEquiv y)))) := by
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine congrArg (fun f => (tupleConstantForms k).map ((resolvedBaseChange k H).map f))
    (Prod.ext rfl ?_)
  exact CategoryTheory.Functor.map_id (show ComposableArrows (ComoduleTuple k H) 0 from y) _

variable (k H)

/-- The family lies over the resolutions and the positions. -/
theorem torsorFamily_proj_whisker :
    torsorFamily k H ≫ moduleFamilyProj k =
      nerve (TrivialTorsors k H) ◁ ComoduleTuple.proj k H ≫
        resolutionsMap k H ▷ NFin.{u + 1} :=
  (torsorFamily_proj k H).trans (MonoidalCategory.tensorHom_def' _ _)

/-- Complexes of representations, as coCartesian sections over the trivial torsors. -/
def toSections : nerve (ComoduleTuple k H) ⟶ (sections k H : SSet.{u + 1}) :=
  (exists_hom_coCartesianSections (torsorFamily k H) (ComoduleTuple.proj k H)
    (torsorFamily_proj_whisker k H) fun e y =>
      torsorFamily_app_edge e y ▸ isCoCartesianEdge_torsorFamily _ _).choose

/-- The family of the sections is the family of the torsors. -/
theorem uncurry_toSections :
    MonoidalClosed.uncurry (toSections k H ≫ (sections k H).ι ≫ fst _ _) = torsorFamily k H :=
  (exists_hom_coCartesianSections (torsorFamily k H) (ComoduleTuple.proj k H)
    (torsorFamily_proj_whisker k H) fun e y =>
      torsorFamily_app_edge e y ▸ isCoCartesianEdge_torsorFamily _ _).choose_spec.1

/-- The sections lie over the positions of the tuples. -/
theorem toSections_proj : toSections k H ≫ sectionsProj k H = ComoduleTuple.proj k H :=
  (exists_hom_coCartesianSections (torsorFamily k H) (ComoduleTuple.proj k H)
    (torsorFamily_proj_whisker k H) fun e y =>
      torsorFamily_app_edge e y ▸ isCoCartesianEdge_torsorFamily _ _).choose_spec.2

end ComoduleTuple

end DerivedGeometry
