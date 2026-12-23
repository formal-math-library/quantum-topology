import Canon.CobordismProgram.Retract.Proofs.Formal.Sides
import Canon.Lemmas.CobordismSingularities.Test.Collared

/-!
# Exact collars and supports of bordisms with free boundary

The bordisms with free boundary with an exact collar, and those whose boundary is supported on
the even positions, as subdiagrams.

## Main definitions

* `CobordismSingularities.Test.collaredSub n d`, `supportedSub n d`: the two subdiagrams.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n d : ℕ}

variable (n d)

/-- The framed bordisms of dimension `n + 1` with free boundary, cut in `d` directions, as a
diagram. -/
abbrev bdryDiagram : Diagram d := Functor.uncurry.obj (PBordFrBdryGamma n d)

/-- The bordisms with free boundary with an exact collar. -/
def collaredSub : Sub (bdryDiagram n d) :=
  Sub.ofMem (fun {_ _} p => ∀ β, IsCollared p.1.1.1 (p.1.1.2 β))
    (fun f _ h β => (h β).preimage_map f.unop.toOrderHom)
    fun a _ p h β => IsCollared.iUnion_inter_box h
      (boxFamily_reindex_subset p.1.1.1 fun i => (a.2.unop i).toOrderHom)
      {β' | a.1.hom.toFun β'.succ = β.succ}

/-- The bordisms with free boundary whose boundary is supported on the even positions. -/
def supportedSub : Sub (bdryDiagram n d) :=
  Sub.ofMem (fun {_ _} p => ∀ β, IsWallSupported (p.1.1.2 β))
    (fun f _ h β z hz h0 i hi => h β (GraphInf.map f.unop.toOrderHom z) hz h0 i hi)
    fun a _ p h β z hz h0 i hi => by
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz.1
      exact h β' z (Set.mem_iUnion.1 hβ').2 h0 i hi

end CobordismSingularities.Test
