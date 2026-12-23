/-
The genus-one operator, the open pairing and the open copairing of two-dimensional open-closed
cobordisms.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Bordism.Glue
import Canon.Bordism.TwoDim

/-!
# Operators of open-closed cobordisms

A two-dimensional open-closed cobordism is taken here as an open-closed surface
(`OpenClosedBorderedSurface`) with enumerated incoming and outgoing string boundaries: a closed
string boundary is a circle and an open one is an interval, and the other pieces of the boundary
form the free boundary.  There is one boundary condition, so labels are in `Unit`.

The category of these cobordisms has a circle and an interval with their products and
coproducts.  Three composites of generators have names of their own: the comultiplication of
the circle followed by its multiplication is a *genus-one operator*, a cylinder with a handle;
the multiplication of the interval followed by its counit is the *open pairing*; its unit
followed by its comultiplication is the *open copairing*.  The last two are bent strips.

## Main definitions

* `OpenClosedBorderedSurface.IsGenusOneOperator S inc out`
* `OpenClosedBorderedSurface.IsOpenPairing S inc`
* `OpenClosedBorderedSurface.IsOpenCopairing S out`
-/

open Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory (IsEnumeration)

/-- The open-closed cobordism `S` is a genus-one operator: it runs from the circle `inc 0` to
the circle `out 0`, its boundary consists of these two circles, so that it has no interval and
no free boundary, and it has the shape of the composite of the closed comultiplication with the
closed multiplication: an orientation-preserving diffeomorphism takes it to the reversed pair of
pants followed by the pair of pants, the incoming circle to the incoming end and the outgoing
circle to the outgoing end.

See more: lauda-pfeiffer-open-closed-strings p.25
See more: lauda-pfeiffer-open-closed-strings p.25
Convention: a cobordism is a smooth oriented bordered surface with its boundary cut into string and free pieces, up to diffeomorphism; strings carry orientations, no parametrisations, which gives the same classes; incoming strings have the boundary orientation; there is one boundary condition. -/
def IsGenusOneOperator (S : OpenClosedBorderedSurface.{u} Unit) (inc out : Fin 1 → Fin S.n) :
    Prop :=
  IsEnumeration S (fun _ => none) (fun _ => none) inc out ∧ S.n = 2 ∧
    ∃ f : S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ (BordismB.glue BordismB.copants BordismB.pants).carrier,
      S.orientation.Preserves (BordismB.glue BordismB.copants BordismB.pants).orientation f ∧
      f '' (S.piece (inc 0)).carrier =
        (BordismB.glue BordismB.copants BordismB.pants).inCollar '' {p | p.1.1 0 = 0} ∧
      f '' (S.piece (out 0)).carrier =
        (BordismB.glue BordismB.copants BordismB.pants).outCollar '' {p | p.1.1 0 = 0}

/-- The open-closed cobordism `S` is the open pairing `ε ∘ μ : I ⊔ I → ∅`, the multiplication
strip of the interval with a half-disc capping its outgoing interval: a disc whose boundary
circle has four pieces, two incoming intervals, enumerated by `inc`, and the two arcs of free
boundary between them, and which has no outgoing boundary.

See more: lauda-pfeiffer-open-closed-strings p.22
See more: lauda-pfeiffer-open-closed-strings p.22
Convention: the composite ε∘μ is given by the bent strip that it is, a disc with two incoming intervals; a cobordism is an oriented bordered surface with its boundary cut into oriented, unparametrised pieces, up to diffeomorphism; incoming intervals have the boundary orientation; one boundary condition. -/
def IsOpenPairing (S : OpenClosedBorderedSurface.{u} Unit) (inc : Fin 2 → Fin S.n) : Prop :=
  IsEnumeration S (fun _ => some ((), ())) (Fin.elim0 : Fin 0 → Option (Unit × Unit)) inc
      (Fin.elim0 : Fin 0 → Fin S.n) ∧
    S.n = 4 ∧ Nonempty (S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ BordismB.disc.carrier)

/-- The open-closed cobordism `S` is the open copairing `Δ ∘ η : ∅ → I ⊔ I`, the unit half-disc
followed by the comultiplication strip of the interval: a disc whose boundary circle has four
pieces, two outgoing intervals, enumerated by `out`, and the two arcs of free boundary between
them, and which has no incoming boundary.

See more: lauda-pfeiffer-open-closed-strings p.22
See more: lauda-pfeiffer-open-closed-strings p.22
Convention: the composite Δ∘η is given by the bent strip that it is, a disc with two outgoing intervals; a cobordism is an oriented bordered surface with its boundary cut into oriented, unparametrised pieces, up to diffeomorphism; outgoing intervals oppose the boundary orientation; one boundary condition. -/
def IsOpenCopairing (S : OpenClosedBorderedSurface.{u} Unit) (out : Fin 2 → Fin S.n) : Prop :=
  IsEnumeration S (Fin.elim0 : Fin 0 → Option (Unit × Unit)) (fun _ => some ((), ()))
      (Fin.elim0 : Fin 0 → Fin S.n) out ∧
    S.n = 4 ∧ Nonempty (S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ BordismB.disc.carrier)

end OpenClosedBorderedSurface
