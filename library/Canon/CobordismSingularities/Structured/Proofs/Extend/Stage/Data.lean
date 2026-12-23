import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Comap
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Defs

/-!
# The data of a stage

Over the flat bordisms with straight walls below a codimension the approximations of the inverses
of the walls there form a simplicial set: a map of simplices pulls the bordism back and composes
the approximation with the map of extended simplices.

## Main definitions

* `CobordismSingularities.Extend.stageData X m K i c R`: the simplicial set.
* `CobordismSingularities.Extend.stageProj X m K i c R`: its map to the flat bordisms.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Extend

variable {n k : ℕ} (X : SingularityShape n k) (m : SegalGamma)
  (K : (Fin n → SimplexCategory)ᵒᵖ) (i : Fin k)
  (c : ∀ i : Fin k, (X.toStructured.bundle i.succ).Base → ℝ)
  (R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x)

/-- The width is the same over every map of extended simplices. -/
theorem stageWidth_spatial {m l l' : ℕ} {K : Fin n → ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (p : X.toStructured.Tuple m K l) : stageWidth X c (p.spatial f) = stageWidth X c p :=
  haveI : ∀ i : Fin k, DiscreteTopology (X.toStructured.bundle i.succ).Base := fun i =>
    inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label i.succ)))
  congrArg (· / 2 ^ k) (tupleWidth_spatial (c := c) f p)

/-- A flat bordism with an approximation of the inverses of its walls. -/
def StageDatum (L : SimplexCategoryᵒᵖ) : Type :=
  {d : (flatSub X m K i c : SSet.{0}).obj L ×
      (Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n L.unop.len → ℕ → ℝ) //
    IsWallApprox X i R (stageWidth X c d.1.1.1) d.1.1.1 d.2}

variable {X m K i c R} in
/-- The datum pulled back along a map of simplices. -/
def StageDatum.pull {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (d : StageDatum X m K i c R L) :
    StageDatum X m K i c R L' :=
  ⟨((flatSub X m K i c : SSet.{0}).map f d.1.1,
    fun j β a b => d.1.2 j β a (TotalInf.map f.unop.toOrderHom b)), by
    have h := d.2.comap f.unop.toOrderHom
    exact (congrArg (fun w => IsWallApprox X i R w (d.1.1.1.1.spatial f.unop.toOrderHom)
      fun j β a b => d.1.2 j β a (TotalInf.map f.unop.toOrderHom b))
      (stageWidth_spatial X c f.unop.toOrderHom d.1.1.1.1)).mpr h⟩

/-- **The data of a stage.** -/
def stageData : SSet.{0} where
  obj L := StageDatum X m K i c R L
  map f := TypeCat.ofHom (StageDatum.pull f)
  map_id L := by
    ext d : 3
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun g => g d.1.1) ((flatSub X m K i c : SSet.{0}).map_id L)
    · funext j β a b
      exact congrArg (d.1.2 j β a) (Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id _)))
  map_comp f g := by
    ext d : 3
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun h => h d.1.1) ((flatSub X m K i c : SSet.{0}).map_comp f g)
    · funext j β a b
      exact congrArg (d.1.2 j β a) (Prod.ext rfl (Prod.ext rfl
        (ExtSimplex.map_comp g.unop.toOrderHom f.unop.toOrderHom b.2.2)))

/-- The map to the flat bordisms. -/
def stageProj : stageData X m K i c R ⟶ (flatSub X m K i c : SSet.{0}) where
  app _ := TypeCat.ofHom fun d => d.1.1
  naturality _ _ _ := rfl

end CobordismSingularities.Extend
