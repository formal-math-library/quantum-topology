import Canon.Geometry.Manifold.RiemannSurface.Bordered.OpenClosed
import Canon.Geometry.Manifold.RiemannSurface.OpenClosed.Unital
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Surfaces with D-branes

Between two objects of the category of open-closed surfaces with D-branes a morphism consists of
thin components and of a compact Riemann surface with open-closed boundary on the boundaries that
are left, its free boundary labelled by branes. A thin annulus is an element of `CircleDiffeoPlus`
joining an incoming closed boundary to an outgoing one; a thin disc joins an incoming open
boundary to an outgoing one with the same branes.

## Main definitions

* `DBraneSurface`: the representatives of morphisms.
* `DBraneSurface.Moduli`: their classes, with the class map `DBraneSurface.Moduli.mk`.
* `DBraneSurface.identity`: the identity, all of whose components are thin.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

/-- The empty Riemann surface with open-closed boundary, for empty index types. -/
def OpenClosedRiemannSurface.empty (CIn COut OIn OOut : Type) [IsEmpty CIn] [IsEmpty COut]
    [IsEmpty OIn] [IsEmpty OOut] : OpenClosedRiemannSurface CIn COut OIn OOut :=
  letI : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
  haveI : BorderedRiemannSurface Empty :=
    { toIsManifold := isManifold_of_contDiffOn _ _ _ fun _ _ he => he.elim
      toT2Space := inferInstance
      isHolomorphicInside := fun _ he => he.elim }
  { carrier := Empty
    closedParam := isEmptyElim
    arcParam := isEmptyElim
    contMDiff_closedParam := isEmptyElim
    injective_closedParam := fun p => isEmptyElim p.1
    range_closedParam := isEmptyElim
    closedParam_sense := isEmptyElim
    contMDiff_arcParam := isEmptyElim
    injective_arcParam := fun p => isEmptyElim p.1
    arcParam_mem_boundary := isEmptyElim
    arcParam_notMem_closed := isEmptyElim
    locallyFinite_arcParam := locallyFinite_of_finite _
    arcParam_sense := isEmptyElim
    standing := fun x => x.elim }

namespace DBraneSurface

variable {Λ : Type*}

/-- The thin components of a morphism: thin annuli, each an orientation-preserving diffeomorphism
of the circle from an incoming to an outgoing closed boundary, and thin discs, each from an
incoming to an outgoing open boundary with the same pair of branes.

See more: costello-tcft-calabi-yau p.18 -/
structure Thin (α β : OpenClosedBoundary Λ) where
  /-- The thin annulus at an incoming closed boundary, if there is one. -/
  annulus : Fin α.numClosed → Option (Fin β.numClosed × CircleDiffeoPlus)
  annulus_injective : ∀ c c' d f f', annulus c = some (d, f) → annulus c' = some (d, f') → c = c'
  /-- The thin disc at an incoming open boundary, if there is one. -/
  disc : Fin α.numOpen → Option (Fin β.numOpen)
  disc_injective : ∀ o o' p, disc o = some p → disc o' = some p → o = o'
  disc_src : ∀ o p, disc o = some p → β.src p = α.src o
  disc_tgt : ∀ o p, disc o = some p → β.tgt p = α.tgt o

namespace Thin

variable {α β : OpenClosedBoundary Λ} (P : Thin α β)

/-- The incoming closed boundaries without thin annulus. -/
abbrev ClosedIn : Type := {c : Fin α.numClosed // P.annulus c = none}

/-- The outgoing closed boundaries without thin annulus. -/
abbrev ClosedOut : Type := {d : Fin β.numClosed // ∀ c f, P.annulus c ≠ some (d, f)}

/-- The incoming open boundaries without thin disc. -/
abbrev OpenIn : Type := {o : Fin α.numOpen // P.disc o = none}

/-- The outgoing open boundaries without thin disc. -/
abbrev OpenOut : Type := {p : Fin β.numOpen // ∀ o, P.disc o ≠ some p}

end Thin

/-- The ordinary components next to given thin ones: a compact Riemann surface with open-closed
boundary on the remaining boundaries, with a brane on each free boundary component, the free
boundary at the start of an open boundary carrying its first brane and that at the end its
second. This is the data of one surface; two of them giving the same morphism are identified in
`DBraneSurface.Moduli`.

See more: costello-tcft-calabi-yau p.5
Convention: the surface is compact, and the empty one is allowed, for morphisms all of whose components are thin; start and end of an open boundary are taken in its parametrisation, and its brane there is that of the free points near by. -/
structure Ordinary {α β : OpenClosedBoundary Λ} (P : Thin α β) where
  /-- The surface. -/
  surface : OpenClosedRiemannSurface P.ClosedIn P.ClosedOut P.OpenIn P.OpenOut
  [compactSpace : CompactSpace surface.carrier]
  /-- The brane at a free boundary point. -/
  label : surface.freeBoundary → Λ
  isLocallyConstant_label : IsLocallyConstant label
  label_start : ∀ o, ∀ᶠ x : surface.freeBoundary in comap Subtype.val (𝓝 (surface.arcParam o 0)),
    label x = Sum.elim (fun i => α.src i.1) (fun i => β.src i.1) o
  label_end : ∀ o, ∀ᶠ x : surface.freeBoundary in comap Subtype.val (𝓝 (surface.arcParam o 1)),
    label x = Sum.elim (fun i => α.tgt i.1) (fun i => β.tgt i.1) o

end DBraneSurface

/-- A representative of a morphism `α → β` in the category of open-closed Riemann surfaces with
D-branes in `Λ`: thin annuli and thin discs, and on the boundaries that these leave a compact
Riemann surface with open-closed boundary, incoming ones indexed by `α` and outgoing ones by `β`,
whose free boundary is labelled so that every open boundary starts and ends at the branes that the
object assigns to it. Ordinary annuli and discs of the thin shapes are allowed as well.

See more: costello-tcft-calabi-yau p.5
See more: costello-tcft-calabi-yau p.6
See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.18
Convention: a label on the components of the free boundary is a locally constant function on it; start and end of an open boundary are taken in its parametrisation, and its brane there is that of the free points near by. -/
structure DBraneSurface {Λ : Type*} (α β : OpenClosedBoundary Λ) where
  /-- The thin components. -/
  thin : DBraneSurface.Thin α β
  /-- The ordinary components. -/
  ordinary : DBraneSurface.Ordinary thin

namespace DBraneSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- The surface formed by the ordinary components. -/
abbrev surface (S : DBraneSurface α β) :=
  S.ordinary.surface

/-- A map of the surfaces carries the brane of each free point to the brane of its image, where
that is free.

See more: costello-tcft-calabi-yau p.5
See more: costello-tcft-calabi-yau p.6
See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.5 -/
def PreservesLabels {P Q : Thin α β} (S : Ordinary P) (T : Ordinary Q)
    (Φ : S.surface.carrier → T.surface.carrier) : Prop :=
  ∀ (x : S.surface.freeBoundary) (hy : Φ x ∈ T.surface.freeBoundary),
    T.label ⟨Φ x, hy⟩ = S.label x

/-- The morphisms `α → β`: thin components together with the class of the ordinary components
under isomorphisms, the biholomorphisms which respect parametrisations, indices and branes.

See more: costello-tcft-calabi-yau p.5
See more: costello-tcft-calabi-yau p.6
See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.18
Convention: the classes form a set; no topology is put on them. -/
def Moduli (α β : OpenClosedBoundary Λ) : Type _ :=
  Σ P : Thin α β, Quot fun S T : Ordinary P =>
    ∃ Φ, S.surface.IsoVia T.surface Φ ∧ PreservesLabels S T Φ

/-- The morphism given by a representative.

See more: costello-tcft-calabi-yau p.5
See more: costello-tcft-calabi-yau p.6
See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.18 -/
def Moduli.mk (S : DBraneSurface α β) : Moduli α β :=
  ⟨S.thin, Quot.mk _ S.ordinary⟩

/-- The morphism with the given thin components alone, when they use up every boundary. -/
def ofThin (P : Thin α β) [IsEmpty P.ClosedIn] [IsEmpty P.ClosedOut] [IsEmpty P.OpenIn]
    [IsEmpty P.OpenOut] : DBraneSurface α β :=
  haveI hE : IsEmpty
      (OpenClosedRiemannSurface.empty P.ClosedIn P.ClosedOut P.OpenIn P.OpenOut).carrier :=
    inferInstanceAs (IsEmpty Empty)
  { thin := P
    ordinary :=
      { surface := OpenClosedRiemannSurface.empty _ _ _ _
        compactSpace := inferInstanceAs (CompactSpace Empty)
        label := fun x => hE.elim x.1
        isLocallyConstant_label := fun _ => by
          convert isOpen_empty using 1
          exact Set.eq_empty_of_forall_notMem fun x => hE.elim x.1
        label_start := isEmptyElim
        label_end := isEmptyElim } }

/-- The identity: a thin annulus of the identity at each closed boundary, a thin disc at each open
one, and no ordinary component. -/
def identity (α : OpenClosedBoundary Λ) : DBraneSurface α α :=
  let P : Thin α α :=
    { annulus := fun c => some (c, 1)
      annulus_injective := fun _ _ _ _ _ h h' => by
        simp only [Option.some.injEq, Prod.mk.injEq] at h h'
        exact h.1.trans h'.1.symm
      disc := some
      disc_injective := fun _ _ _ h h' => (Option.some.inj h).trans (Option.some.inj h').symm
      disc_src := fun _ _ h => congrArg α.src (Option.some.inj h).symm
      disc_tgt := fun _ _ h => congrArg α.tgt (Option.some.inj h).symm }
  haveI : IsEmpty P.ClosedIn := ⟨fun c => Option.some_ne_none _ c.2⟩
  haveI : IsEmpty P.ClosedOut := ⟨fun d => d.2 d.1 1 rfl⟩
  haveI : IsEmpty P.OpenIn := ⟨fun o => Option.some_ne_none _ o.2⟩
  haveI : IsEmpty P.OpenOut := ⟨fun p => p.2 p.1 rfl⟩
  ofThin P

end DBraneSurface
