/-
The algebra over families of planes of coherent comparisons of values on half planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesMor
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ValHom

/-!
# The algebra of planes

Morphisms of families of planes are read on half planes, where the values of a cocone with
coherent comparisons are morphisms of powers; this is coherent data on families of planes.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.ValComparison.planesPseudo`: these data.
-/

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

open PrTensor PrTensor.PrOp.Fam

universe w

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- The data on families of planes given by the values and their comparisons. -/
def planesPseudo : PlanesPseudo A where
  val m n := FundamentalGroupoid.map planesMor.{w + 1} ⋙ valFunctor σ m n
  index_val _ := rfl
  comp f g h e := V.cell (planesMor f) (planesMor g) (planesMor h)
    ((planesMor_comp f g).symm.trans (congrArg planesMor e))
  unit n := unitCell σ ψ (planesMor (𝟙 (Disk2Op.planes.{w + 1} n))) (planesMor_id n)
  comp_left α g _ _ e e' x :=
    V.cell_left (α.map planesMor.continuous) (planesMor g) _ _
      ((pathPostcomp continuousComp_surfaceFam α g e e').map planesMor.continuous)
      (fun t => planesMor_comp (α t) g) x
  comp_right f _ _ β _ _ e e' x :=
    V.cell_right (planesMor f) (β.map planesMor.continuous) _ _
      ((pathPrecomp continuousComp_surfaceFam f β e e').map planesMor.continuous)
      (fun t => planesMor_comp f (β t)) x
  assoc _ _ _ _ _ _ _ _ _ _ x := V.cell_assoc _ _ _ _ _ _ _ _ _ _ x
  unit_comp _ x := V.unit_cell _ _ _ _ x
  comp_unit _ x := V.cell_unit _ _ _ _ x

end ValComparison

end FactorizationHomology.Bridge.HalfPlane

end
