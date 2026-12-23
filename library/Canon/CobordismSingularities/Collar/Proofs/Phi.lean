import Canon.CobordismSingularities.Collar.Proofs.Coords
import Canon.CobordismSingularities.Datum
import Canon.CobordismSingularities.Collar.Proofs.EmptyWall
import Canon.CobordismSingularities.Collar.Proofs.WallPart

/-!
# The bordisms near a stratum as products with its link

For a label `x` of the greatest codimension `k + 1` of a datum, a framed bordism with free
boundary and exact collar gives a bordism of the datum: its boundary is the stratum labelled by
`x` and the products of the bordism with the strata of the link are the strata of smaller
codimension.  A framed bordism without boundary gives in the same way a bordism of the shorter
datum, and the two maps commute strictly with the inclusions.

The first coordinate of the bordism is the radial one of codimension `k + 1`; its other
coordinates go to the body coordinates of the stratum, and the link has the complementary
coordinates.

## Main definitions

* `CobordismSingularities.Collar.phiGraphs X x GW`, `phiBelowGraphs X x GW`: the strata.
* `CobordismSingularities.Collar.phi`, `phiBelow`: the maps of diagrams, for labels whose products
  are bordisms of the datum (`IsProductLabel`).

## Main results

* `CobordismSingularities.Collar.phiBelow_inclusion`: the two maps commute with the inclusions.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismProgram.Fold (FrGraph frameCoord)
open CobordismSingularities.Test (bdryDiagram collaredSub IsCollared)

noncomputable section

namespace CobordismSingularities.Collar

/-! ### The maps -/

variable {n k l l' : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The strata of the product of a bordism with free boundary and the link at `x`: the boundary
with the label `x`, and the products with the strata of the link. -/
def phiGraphs (GW : Set (FrGraph (n - (k + 1)) n l)) :
    ∀ j : Fin (k + 2), Set (X.toShape.Graph j l) :=
  Fin.lastCases (wallPart (wallCoord k) (WithTopology.toTopology ⊥ x) GW) fun j =>
    linkProduct (wallCoord k) (linkCoord (k + 1) k) k GW (X.link (Fin.last k) x j)

/-- The strata of the product of a framed bordism and the link at `x`, in the shorter datum. -/
def phiBelowGraphs (GW : Set (FrGraph (n - (k + 1)) n l)) (j : Fin (k + 1)) :
    Set (X.below.toShape.Graph j l) :=
  linkProduct (bodyCoord k) (linkCoord k k) k GW (X.link (Fin.last k) x j)

/-- The deepest stratum of the product is the boundary with the label `x`. -/
theorem phiGraphs_last (GW : Set (FrGraph (n - (k + 1)) n l)) :
    phiGraphs X x GW (Fin.last (k + 1)) =
      wallPart (wallCoord k) (WithTopology.toTopology ⊥ x) GW :=
  Fin.lastCases_last

/-- The other strata of the product are the products with the strata of the link. -/
theorem phiGraphs_castSucc (GW : Set (FrGraph (n - (k + 1)) n l)) (j : Fin (k + 1)) :
    phiGraphs X x GW j.castSucc =
      linkProduct (wallCoord k) (linkCoord (k + 1) k) k GW (X.link (Fin.last k) x j) :=
  Fin.lastCases_castSucc _

/-- The product commutes with restriction along maps of extended simplices. -/
theorem phiGraphs_preimage_map (f : Fin (l' + 1) → Fin (l + 1))
    (GW : Set (FrGraph (n - (k + 1)) n l)) (j : Fin (k + 2)) :
    phiGraphs X x (GraphInf.map f ⁻¹' GW) j = GraphInf.map f ⁻¹' phiGraphs X x GW j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [phiGraphs_last, phiGraphs_last]
    exact wallPart_preimage _ _ f GW
  · rw [phiGraphs_castSucc, phiGraphs_castSucc]
    exact linkProduct_preimage f GW _

/-- The product commutes with cutting down in the times and the parameter. -/
theorem phiGraphs_inter (B : Set ((Fin n → ℝ) × ExtSimplex l))
    (GW : Set (FrGraph (n - (k + 1)) n l)) (j : Fin (k + 2)) :
    phiGraphs X x (GW ∩ {z | z.1.1.2 ∈ B}) j = phiGraphs X x GW j ∩ {z | z.1.1.2 ∈ B} := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [phiGraphs_last, phiGraphs_last]
    exact wallPart_inter _ _ GW B
  · rw [phiGraphs_castSucc, phiGraphs_castSucc]
    exact linkProduct_inter _ _ _ _ _ B

/-- The product commutes with unions. -/
theorem phiGraphs_iUnion {κ : Sort*} (GW : κ → Set (FrGraph (n - (k + 1)) n l))
    (j : Fin (k + 2)) :
    phiGraphs X x (⋃ β, GW β) j = ⋃ β, phiGraphs X x (GW β) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [phiGraphs_last]
    exact wallPart_iUnion _ _ GW
  · simp only [phiGraphs_castSucc]
    exact linkProduct_iUnion _ _ _ _ GW

/-- The strata of a bordism moved off the hyperplane are those of the shorter datum moved off the
hyperplane, with empty last stratum. -/
theorem phiGraphs_shift {m : ℕ} (G : Fin m → Set (FrGraph (n - (k + 1)) n l)) :
    (fun j β => phiGraphs X x (GraphInf.shift 1 '' G β) j) =
      X.toShape.shiftGraphs fun j β => phiBelowGraphs X x (G β) j := by
  funext j β
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [phiGraphs_last, wallPart_shift]
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_last]
  · rw [phiGraphs_castSucc, linkProduct_shift (wallCoord_injective k) (bodyCoord_injective k)
      (linkCoord_injective le_rfl) rfl (fun _ => rfl) (linkCoord_succ le_rfl)]
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    rfl

/-- The products with the link at `x` are bordisms: for bordisms with free boundary and exact
collars those of the datum, for framed bordisms those of the shorter datum. -/
structure IsProductLabel : Prop where
  isTuple {m l : ℕ} {K : Fin n → ℕ} (p : StableFrBdryTuple (n - (k + 1)) n m K l) :
    (∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) →
      X.toShape.IsTuple p.1.1.1 fun j β => phiGraphs X x (p.1.1.2 β) j
  isTuple_below {m l : ℕ} {K : Fin n → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1) + 1))))
      (n - (k + 1) + 1) n m K l) :
    X.below.toShape.IsTuple p.1.1 fun j β => phiBelowGraphs X x (p.1.2 β) j

variable {X x}

/-- The product with the link at `x`, from the bordisms with free boundary and exact collars to
the bordisms of the datum. -/
def phi (h : IsProductLabel X x) :
    (collaredSub (n - (k + 1)) n).toDiagram ⟶ Functor.uncurry.obj X.bord where
  app U :=
    { app := fun L => ↾fun p =>
        ⟨(p.1.1.1.1, fun j β => phiGraphs X x (p.1.1.1.2 β) j), h.isTuple p.1 p.2⟩
      naturality := fun L L' f => by
        ext p : 3
        refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
        exact phiGraphs_preimage_map X x _ _ j }
  naturality U U' a := by
    ext L p : 4
    refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
    refine (phiGraphs_inter X x _ _ j).trans (congrArg (· ∩ _) ?_)
    exact (phiGraphs_iUnion X x _ j).trans
      (Set.iUnion_congr fun β' => phiGraphs_iUnion X x _ j)

/-- The product with the link at `x`, from the framed bordisms to the bordisms of the shorter
datum. -/
def phiBelow (h : IsProductLabel X x) :
    Functor.uncurry.obj (PBordFrGamma (n - (k + 1) + 1) n) ⟶
      Functor.uncurry.obj X.below.bord where
  app U :=
    { app := fun L => ↾fun p =>
        ⟨(p.1.1, fun j β => phiBelowGraphs X x (p.1.2 β) j), h.isTuple_below p⟩
      naturality := fun L L' f => by
        ext p : 3
        refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
        exact linkProduct_preimage _ _ _ }
  naturality U U' a := by
    ext L p : 4
    refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
    refine (linkProduct_inter _ _ _ _ _ _).trans (congrArg (· ∩ _) ?_)
    exact (linkProduct_iUnion _ _ _ _ _).trans
      (Set.iUnion_congr fun β' => linkProduct_iUnion _ _ _ _ _)

/-- **The square**: the inclusion of the framed bordisms followed by the product is the product
followed by the inclusion of the shorter datum. -/
theorem phiBelow_inclusion (h : IsProductLabel X x) :
    phiBelow h ≫ Functor.uncurry.map X.inclusion =
      Sub.lift (Functor.uncurry.map (PBordFrBdryGamma.inclusion (n - (k + 1)) n))
        (collaredSub (n - (k + 1)) n)
        (fun _ _ => isCollared_shift _ _) ≫ phi h := by
  ext U L p
  exact Subtype.ext (Prod.ext rfl (phiGraphs_shift X x p.1.2).symm)

end CobordismSingularities.Collar
