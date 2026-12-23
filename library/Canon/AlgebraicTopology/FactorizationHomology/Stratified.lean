/-
Basics over a basic that avoid its cone-locus.
-/
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.Topology.Conical.LiftBsc
import Canon.Topology.Stratified.Entrance

/-!
# Basics away from the cone-locus

For a basic `U = ℝ^d × C(L)` the right fibration `D_U → Bsc` is the entrance ∞-category of `U`.
Its part on the basics over `U` that avoid the cone-locus `ℝ^d`, the stratum of lowest dimension,
is the entrance ∞-category of the complement of the cone-locus.

## Main definitions

* `Topology.coneLocus`: the points of least stratum.
* `Entrance.offConeLocus U`, `Entrance.offConeLocus.toBsc U`: the basics over `U` away from the
  cone-locus and their map to basics.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology

noncomputable section

namespace Topology

/-- The points of least stratum: for a basic `ℝ^d × C(L)` its cone-locus `ℝ^d`. -/
def coneLocus (X : ConicallySmoothStratifiedSpace) : Set X.carrier :=
  {x | ∀ y, X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat y}

/-- The edge to `Z` that an object over it is. -/
def snglrNerve.overEdge {Z : SnglrInfty}
    (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌) :
    snglrNerve _⦋1⦌ :=
  let z : (Δ[0] : SSet.{1}) _⦋1⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  s.1.1.app _ ((z, z), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- The embedding of singular manifolds that an edge is. -/
def snglrNerve.edgeHom (e : snglrNerve _⦋1⦌) : e.obj ⟨⟨0⟩⟩ ⟶ e.obj ⟨⟨1⟩⟩ :=
  (CoherentNerve.underlying e).map
    (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))

end Topology

/-- `D_{>U}`: the full simplicial subset of the entrance ∞-category of the basic `U` on the basics
over it whose images avoid the cone-locus.  These are the objects at points off the cone-locus,
the centre of a basic lying in its least stratum.

See more: ayala-francis-primer p.44
See more: ayala-francis-primer p.45
See more: ayala-francis-primer p.44
Convention: the entrance ∞-category is the model of `Exit(U)^op`, a basic over `U` standing for the image of its centre; the source's observation that the composite to `Bsc` is again a right fibration is no part of the definition. -/
def Entrance.offConeLocus (U : BscInfty) :
    (InfinityCat.altSliceOver (Y := Δ[0])
      (SSet.const (snglrNerve.vertex U.toSnglr))).Subcomplex :=
  Entrance U.toSnglr ⊓ InfinityCat.fullSubcomplex _
    {s | ∀ z, (snglrNerve.edgeHom (snglrNerve.overEdge s)).1 z ∉
      coneLocus ((snglrNerve.overEdge s).obj ⟨⟨1⟩⟩).space}

/-- The composite `D_{>U} → D_U → Bsc`.

See more: ayala-francis-primer p.44
See more: ayala-francis-primer p.45
See more: ayala-francis-primer p.44
Convention: as for `Entrance.offConeLocus`. -/
def Entrance.offConeLocus.toBsc (U : BscInfty) :
    (Entrance.offConeLocus U : SSet.{1}) ⟶ bscNerve :=
  liftBsc ((Entrance.offConeLocus U).ι ≫ InfinityCat.altSliceOver.forget _)
    fun s => by simpa using s.2.1 (𝟙 _)
