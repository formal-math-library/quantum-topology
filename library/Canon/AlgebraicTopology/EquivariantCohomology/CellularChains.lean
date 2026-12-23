import Canon.AlgebraicTopology.EquivariantCohomology.CWComplex
import Canon.AlgebraicTopology.EquivariantCohomology.OrbitHomotopyCategory
import Canon.AlgebraicTopology.EquivariantCohomology.Bredon

open CategoryTheory Limits

universe u

namespace CategoryTheory.TopOrbitCategory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def toOrbitCategory : TopOrbitCategory G ⥤ OrbitCategory G where
  obj H := OrbitCategory.of (ClosedSubgroup.toSubgroup H)
  map {X Y} f := InducedCategory.homMk
    { hom := TypeCat.ofHom fun x : G ⧸ ClosedSubgroup.toSubgroup X =>
        (f.hom.hom.hom x : G ⧸ ClosedSubgroup.toSubgroup Y)
      comm := fun g => by
        ext x
        exact DFunLike.congr_fun (congrArg TopCat.Hom.hom (f.hom.comm g)) x }
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryTheory.TopOrbitCategory

namespace Action

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

instance instMulActionVTopCat (X : Action TopCat.{u} G) : MulAction G X.V :=
  Action.instMulAction X

namespace OrdinaryCWComplex

variable {X : Action TopCat.{u} G} (c : OrdinaryCWComplex X)

def skel : ℕ →o SubMulAction G X.V where
  toFun n :=
    { carrier := c.skeletonSet n
      smul_mem' g := by
        rintro _ ⟨y, rfl⟩
        exact ⟨TopCat.Hom.hom ((c.cells.F.obj (n + 1)).ρ g) y,
          DFunLike.congr_fun (congrArg TopCat.Hom.hom ((c.cells.incl.app (n + 1)).comm g)) y⟩ }
  monotone' m n h := by
    rintro _ ⟨y, rfl⟩
    have e := c.cells.incl.naturality (homOfLE (Nat.succ_le_succ h))
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at e
    exact ⟨TopCat.Hom.hom (c.cells.F.map (homOfLE (Nat.succ_le_succ h))).hom y,
      congrArg (fun φ => TopCat.Hom.hom φ.hom y) e⟩

noncomputable def cellularChainsOnO :
    ChainComplex ((TopOrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
  (((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
      (TopOrbitCategory.toOrbitCategory G).op).mapHomologicalComplex _).obj
    ((⊥ : SubMulAction G X.V).bredonCellularChains c.skel)

end OrdinaryCWComplex

end Action
