import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Existence
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Isotopy
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Tame
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Profile
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Twists
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Rotation
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Seams
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Relations
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Homology
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.PushOff
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Sums
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Disjoint
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.CapPlane
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.CapClause
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Capping
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Separation
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Rows

/-!
# A system of standard surfaces

For every `n` we choose a sphere with `n + 1` holes, charted onto the plane model
`ModularFunctor.modelSurface (n + 1)` and realised by the triangulation `Kn (n + 1)`, together with
the data that a modular functor on standard surfaces refers to:

* `family`, `Q`: the chosen surfaces; `Q 0` is a disc and `Q 1` an annulus;
* `annData`: the Dehn twist and the exchange of the two ends of the annulus `Q 1`;
* `capData`: the gluing of `Q 0` into the last hole of `Q (n + 1)`, with result `Q n`, and
  `capping_sep`, which counts its boundary circles and locates the glued circle in the interior.

The geometric work is done in the files below `Construction`; here their conclusions are chained.

## See more

* Kevin Walker, *On Witten's 3-manifold invariants*, 1991, §2 and §6.
-/

noncomputable section

open Set ExtendedSurface ModularFunctor ModularFunctor.LabelSet
open scoped ComplexConjugate Classical

namespace StandardSurfaceConstruction

/-! ### Charts of triangulated surfaces -/

/-- Positive charts are positive subcharts; a positive subchart is isotopic, inside its range, to one
in the interior of the surface, and isotopic to a positive chart. -/
theorem Shrink_h : Shrink :=
  shrink

/-- A surface realised by a good triangulation has dense charts, and its interior is connected if
the triangulation is. -/
theorem TameEx_h : TameEx :=
  tameEx RealFacts_h IsoLaws_h Shrink_h (affIso IsoLaws_h Shrink_h)

/-! ### The surfaces -/

/-- There is a standard surface with `n + 1` holes whose chart is polar on the collars of the
triangulation `Kn (n + 1)` and linear on its arcs along the real axis. -/
theorem nonempty_stdS (n : ℕ) : Nonempty (StdS (n + 1)) := by
  obtain ⟨S, real, chart, formZero, lagTop, onCircles, onCollars, onAxis⟩ :=
    Raw.ChartEx_h (n + 1) n.succ_pos
  obtain ⟨toUnit, toUnit_eq⟩ := CircLaws_h.1
  obtain ⟨-, -, vertexValue, reflectValue⟩ := CircLaws_h
  let P : StandardSurface (n + 1) :=
    { toExtendedSurface := S
      chart := chart
      numbering := real.idx
      form_eq_zero := formZero
      circle := toUnit
      circle_vertex := fun x k hx => (toUnit_eq x).trans (by rw [circ, vertexValue x k hx])
      circle_reflect := fun t => by
        simp only [toUnit_eq, reflectValue, Circle.coe_inv_eq_conj]
      chart_param := fun j t => (toUnit_eq t).symm ▸ onCircles j t }
  exact ⟨⟨P, real, lagTop, toUnit_eq, fun _ => rfl, onCollars, onAxis⟩⟩

/-- The chosen sphere with `n + 1` holes, with its triangulation and its chart. -/
def family (n : ℕ) : StdS (n + 1) :=
  Classical.choice (nonempty_stdS n)

/-- The chosen standard surface with `n + 1` holes. -/
abbrev Q (n : ℕ) : StandardSurface (n + 1) :=
  (family n).Q

/-- All the chosen surfaces identify the standard PL circle with the unit circle by `circ`. -/
theorem Q_circle (n : ℕ) (t : stdPLCircle) : (Q n).circle t = circ t :=
  (family n).circle_eq t

/-- The sphere with one hole is a disc. -/
theorem D_isDisk : (Q 0).toExtendedSurface.IsDisk :=
  diskRow CircLaws_h (family 0)

/-- The sphere with two holes is an annulus. -/
theorem A_isAnnulus : (Q 1).toExtendedSurface.IsAnnulus :=
  annulusRow CircLaws_h (family 1)

/-! ### The annulus -/

/-- The annulus has seams along arcs of its triangulation. -/
theorem exists_annulusSeams :
    ∃ A : (Q 1).Seams, ∀ j, range (A.seam j) = seamSet (family 1) j :=
  (seamsEx RealFacts_h KnGood_h CircLaws_h Raw.ModelCover_h 2 (family 1) (Nat.succ_pos 1)).imp
    fun _ h => h.2

/-- The seams of the chosen annulus. -/
def annulusSeams : (Q 1).Seams :=
  exists_annulusSeams.choose

/-- The Dehn twist of the annulus and the rotation that exchanges its seams. -/
def annData : AnnData annulusSeams :=
  have collars : ModelCover := Raw.ModelCover_h
  have rotations : RotEx := rotEx (simpPos RealFacts_h) RealFacts_h KnGood_h collars
  (annRel2 isotopyLaws (profEx (idIso IsoLaws_h)) profFacts rotations (rotTwist collars profFacts)
    (family 1) annulusSeams exists_annulusSeams.choose_spec).choose

/-! ### Capping the last hole -/

/-- The last hole of `Q (n + 1)` can be capped by the disc `Q 0` with result `Q n`. -/
theorem nonempty_capData (L : Type) [ModularFunctor.LabelSet L] (n : ℕ) :
    Nonempty (CapData L Q n) :=
  have spans : LoopSpan := Homology.loopSpan
  have collars : ModelCover := Raw.ModelCover_h
  have clauses : CapClause2 :=
    capClause2 IsoLaws_h Shrink_h (mapCrit IsoLaws_h Shrink_h) TameEx_h RealFacts_h KnGood_h collars
  have sums : DisjEx :=
    disjEx RealEx_h RealFacts_h sumGood (sumEx RealFacts_h sumGood Shrink_h) KnGood_h (h1Sum spans)
  capEx' capPlane2 clauses sums (glueOfMap IsoLaws_h) IsoLaws_h CircLaws_h collars
    (capSurj spans h1Htpy pushOff IsoLaws_h) family L n

/-- The chosen capping of the last hole of `Q (n + 1)`. -/
def capData (L : Type) [ModularFunctor.LabelSet L] (n : ℕ) : CapData L Q n :=
  Classical.choice (nonempty_capData L n)

/-- A capping glues two distinct circles of a surface with `n + 3` of them, and the seam it leaves
meets none of the `n + 1` circles of the result. -/
theorem capping_sep (L : Type) [ModularFunctor.LabelSet L] (n : ℕ) :
    (capData L n).last ≠ (capData L n).cap ∧
      Nat.card (Q n).boundaryIndex = n + 1 ∧
      Nat.card (Q (n + 1)).boundaryIndex = n + 2 ∧
      Nat.card (capData L n).surface.boundaryIndex = n + 3 ∧
      (∀ t,
        let C := capData L n
        let glue := C.surface.gluingMap (Equiv.swap C.last C.cap)
        let t' := stdPLCircle.reflect t
        C.surface.param C.last t ≠ C.surface.param C.cap t' ∧
          glue (C.surface.param C.last t) = glue (C.surface.param C.cap t')) ∧
      ∀ i t s,
        let C := capData L n
        C.gluing ((Q n).param i t) ≠
          C.surface.gluingMap (Equiv.swap C.last C.cap) (C.surface.param C.last s) :=
  capSep L Q n (capData L n)

end StandardSurfaceConstruction

end
