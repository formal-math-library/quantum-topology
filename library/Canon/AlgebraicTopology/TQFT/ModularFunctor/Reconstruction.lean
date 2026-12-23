import Canon.AlgebraicTopology.TQFT.ModularFunctor.BasicData
import Mathlib.Combinatorics.Quiver.Prefunctor

open Set Topology ExtendedSurface ModularFunctor.LabelSet

noncomputable section

/-- `e : Z ≅ ⊔_c Y_c` exhibits `Z` as the disjoint union of the `Y_c`, circle `⟨c, b⟩` of `⊔ Y_c`
being circle `circle ⟨c, b⟩` of `Z`: lagrangian `⊕ L_c`, form `⊕ ω_c`, each inclusion oriented.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-standard-surface-q-ijk. -/
def ExtendedSurface.IsSigmaUnionVia {ι : Type} (Y : ι → ExtendedSurface) (Z : ExtendedSurface)
    (e : Z.carrier ≃ₜ Σ c, (Y c).carrier) (circle : (Σ c, (Y c).boundaryIndex) ≃ Z.boundaryIndex) :
    Prop :=
  let mk (c : ι) : C((Y c).carrier, Σ c, (Y c).carrier) :=
    ContinuousMap.sigmaMk (X := fun c => (Y c).carrier) c
  let incl (c : ι) : C((Y c).carrier, Z.carrier) :=
    (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp (mk c)
  (∀ c b t, e (Z.param (circle ⟨c, b⟩) t) = ⟨c, (Y c).param b t⟩) ∧
    Z.lagrangian.map (realH1MapHomeomorph e) =
      ⨆ c, (Y c).lagrangian.map (realH1Map (mk c)) ∧
    (∀ c, IsOrientationPreserving (Y c) Z (incl c)) ∧
    (∀ c x y, Z.form (realH1Map (incl c) x) (realH1Map (incl c) y) = (Y c).form x y) ∧
    ∀ c c', c ≠ c' → ∀ x y, Z.form (realH1Map (incl c) x) (realH1Map (incl c') y) = 0

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] {S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)}

/-- The components of `Q_n`: `n t` copies of the piece `t` (`0 = D`, `1 = A`, `2 = P`).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-standard-surface-q-ijk. -/
abbrev QIndex (n : Fin 3 → ℕ) : Type := Σ t : Fin 3, Fin (n t)

/-- `Q_ijk = (⊔ⁱ D) ⊔ (⊔ʲ A) ⊔ (⊔ᵏ P)` for the standard pieces `S t = Q_{t+1}`: an extended surface
with an identification `split` with `⊔_c S c.1` (fixed once and for all as a term, like `D, A, P`).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-standard-surface-q-ijk. -/
structure QSurface (S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)) (n : Fin 3 → ℕ) extends
    ExtendedSurface where
  split : carrier ≃ₜ Σ c : QIndex n, (S c.1).carrier
  circle : (Σ c : QIndex n, (S c.1).boundaryIndex) ≃ boundaryIndex
  isSigmaUnionVia :
    toExtendedSurface.IsSigmaUnionVia (fun c : QIndex n => (S c.1).toExtendedSurface) split circle

/-- `Q_ijk` as an le-surface, every circle labeled `1`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-standard-surface-q-ijk. -/
def QSurface.labeled {n : Fin 3 → ℕ} (Q : QSurface S n) (L : Type) [ModularFunctor.LabelSet L] :
    LabeledExtendedSurface L := ⟨Q.toExtendedSurface, fun _ => one⟩

/-- Circle `j` (numbering of `S c.1`) of the component `c` of `Q_n`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 38).
Catalogue: qt-def-type-f-edges-of-1. -/
def QSurface.pieceCircle {n : Fin 3 → ℕ} (Q : QSurface S n) (c : QIndex n) (j : Fin (c.1 + 1)) :
    Q.boundaryIndex := Q.circle ⟨c, (S c.1).numbering j⟩

/-- The gluing patterns of `Q_n`: the involutions `τ` of `∂Q_n`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
abbrev QSurface.Involution {n : Fin 3 → ℕ} (Q : QSurface S n) : Type :=
  {τ : Equiv.Perm Q.boundaryIndex // Function.Involutive τ}

/-- The glued surface `(Q_n)_τ`: an extended surface with `e : (Q_n)_τ ≅ Q_n / τ` as in (2.2).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
structure QSurface.Glued {n : Fin 3 → ℕ} (Q : QSurface S n) (τ : Equiv.Perm Q.boundaryIndex)
    extends ExtendedSurface where
  equiv : carrier ≃ₜ Q.GluedSpace τ
  isGluingVia : Q.IsGluingVia τ toExtendedSurface equiv

/-- `Q_n` for every `n`, with a glued surface `(Q_n)_τ` for every involution `τ` of `∂Q_n`, all
fixed once and for all (as `D`, `A`, `P` are).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
structure QFamily (S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)) where
  surface : ∀ n, QSurface S n
  glued : ∀ n (τ : (surface n).Involution), (surface n).Glued τ.1

/-- `Q n` is the surface `Q_n` of the family.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
instance QFamily.instCoeFun : CoeFun (QFamily S) fun _ => ∀ n, QSurface S n := ⟨QFamily.surface⟩

/-- `W` is a gluing of `Q_n`: an involution `τ` of `∂Q_n` and `e : W ≅ (Q_n)_τ` (labels are free).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
structure QGluing {n : Fin 3 → ℕ} (Q : QSurface S n) (W : ExtendedSurface) where
  perm : Equiv.Perm Q.boundaryIndex
  equiv : W.carrier ≃ₜ Q.GluedSpace perm
  isGluingVia : Q.IsGluingVia perm W equiv

/-- The presentation `(τ, e)` of `(Q_n)_τ` as a gluing of `Q_n`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
def QSurface.Glued.presentation {n : Fin 3 → ℕ} {Q : QSurface S n} {τ : Equiv.Perm Q.boundaryIndex}
    (G : Q.Glued τ) : QGluing Q G.toExtendedSurface :=
  ⟨τ, G.equiv, G.isGluingVia⟩

/-- A partial reordering of the components of `Q_n` into those of `Q_{n'}`, type by type: defined
on the components off `T`, `c ↦ ⟨c.1, ρ c⟩`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 38).
Catalogue: qt-def-type-a-edges-of-1. -/
abbrev QReordering {n : Fin 3 → ℕ} (n' : Fin 3 → ℕ) (T : Set (QIndex n)) : Type :=
  ∀ c : {c // c ∉ T}, Fin (n' c.1.1)

namespace QGluing

variable {n : Fin 3 → ℕ} {Q : QSurface S n} {W : ExtendedSurface} (p : QGluing Q W)

/-- The point `t` of the circle `b` of `Q_n`, in `W`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 38).
Catalogue: qt-def-type-f-edges-of-1. -/
def onCircle (b : Q.boundaryIndex) (t : stdPLCircle) : W.carrier :=
  p.equiv.symm (Q.gluingMap p.perm (Q.param b t))

/-- The images in `W` of the circles `B` of `Q_n`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 38).
Catalogue: qt-def-type-s-edges-of-1. -/
def curves (B : Set Q.boundaryIndex) : Set W.carrier := ⋃ b ∈ B, range (p.onCircle b)

/-- The component `c` of `Q_n`, mapped to `W`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 38).
Catalogue: qt-def-type-f-edges-of-1. -/
def piece (c : QIndex n) (x : (S c.1).carrier) : W.carrier :=
  p.equiv.symm (Q.gluingMap p.perm (Q.split.symm ⟨c, x⟩))

variable {n' : Fin 3 → ℕ} {Q' : QSurface S n'} {W' : ExtendedSurface} (p' : QGluing Q' W')

/-- `h` is the identity off the components `T` of `Q_n`: each `c ∉ T` goes to the component
`⟨c.1, ρ c⟩` of `Q_{n'}` of the same type, `ρ` injective (a partial reordering, undefined on `T`).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 38).
Catalogue: qt-def-type-a-edges-of-1. -/
def IsIdOff (T : Set (QIndex n)) (ρ : QReordering n' T) (h : W.carrier ≃ₜ W'.carrier) : Prop :=
  Function.Injective (fun c : {c // c ∉ T} => (⟨c.1.1, ρ c⟩ : QIndex n')) ∧
    ∀ (c : {c // c ∉ T}) x, h (p.piece c.1 x) = p'.piece ⟨c.1.1, ρ c⟩ x

variable (L) in
/-- `h` is the move `F` from the two `P`s `a`, `b` of `Q_n`, glued along their circles `1`, to the
`P`s `a'`, `b'` of `Q_{n'}`, glued in the same way: on these pieces it is a representative of an
`F`-move (`FMove`; the labels `1` play no part).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type F, p. 38).
Catalogue: qt-def-type-f-edges-of-1. -/
def IsFMoveOn (a b : Fin (n 2)) (a' b' : Fin (n' 2)) (h : W.carrier ≃ₜ W'.carrier) : Prop :=
  a ≠ b ∧ p.perm (Q.pieceCircle ⟨2, a⟩ 0) = Q.pieceCircle ⟨2, b⟩ 0 ∧
    p'.perm (Q'.pieceCircle ⟨2, a'⟩ 0) = Q'.pieceCircle ⟨2, b'⟩ 0 ∧
    ∃ (F : FMove (S 2) (one : L) one one one)
      (k : Homeo F.source.glued.toExtendedSurface F.target.glued.toExtendedSurface),
      (Quot.mk _ k : MappingClass _ _) = F.move.toExtendedMorphism.mappingClass ∧
      ∀ y z, k.toHomeomorph (F.source.incl y) = F.target.incl z →
        h (Sum.elim (p.piece ⟨2, a⟩) (p.piece ⟨2, b⟩) y) =
          Sum.elim (p'.piece ⟨2, a'⟩) (p'.piece ⟨2, b'⟩) z

variable (L) in
/-- `h` is the move `S` from the component `c` of `Q_n`, glued to itself along the circles `i` and
`j`, to the component `c'` of `Q_{n'}` of the same type, glued in the same way: on this piece it is
a representative of an `S`-move (`SelfGluingMove`).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type S, p. 38).
Catalogue: qt-def-type-s-edges-of-1. -/
def IsSMoveOn (c : QIndex n) (c' : Fin (n' c.1)) (i j : Fin (c.1 + 1))
    (h : W.carrier ≃ₜ W'.carrier) : Prop :=
  p.perm (Q.pieceCircle c i) = Q.pieceCircle c j ∧
    p'.perm (Q'.pieceCircle ⟨c.1, c'⟩ i) = Q'.pieceCircle ⟨c.1, c'⟩ j ∧
    ∃ (M : SelfGluingMove (S c.1) i j (one : L))
      (k : Homeo M.glued.toExtendedSurface M.glued.toExtendedSurface),
      (Quot.mk _ k : MappingClass _ _) = M.move.toExtendedMorphism.mappingClass ∧
      ∀ x y, k.toHomeomorph (M.equiv.symm ((S c.1).gluingMap _ x)) =
          M.equiv.symm ((S c.1).gluingMap _ y) →
        h (p.piece c x) = p'.piece ⟨c.1, c'⟩ y

variable (L) in
/-- `h` puts the `A` `a` of `Q_{n'}` into the component `c` of `Q_n` at its circle `j`: the rest of
`c` becomes the component `c'` of `Q_{n'}`, whose circle `j` is glued to the circle `2` of `a`, and
on `c` the map `h` is a representative of the collar (3.4) (`AnnulusCollar`).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type A, p. 38).
Catalogue: qt-def-type-a-edges-of-1. -/
def IsCollarOn (c : QIndex n) (j : Fin (c.1 + 1)) (c' : Fin (n' c.1)) (a : Fin (n' 1))
    (h : W.carrier ≃ₜ W'.carrier) : Prop :=
  p'.perm (Q'.pieceCircle ⟨1, a⟩ 1) = Q'.pieceCircle ⟨c.1, c'⟩ j ∧
    ∃ (σ : (S 1).Seams)
      (C : AnnulusCollar ((S c.1).labeled fun _ => (one : L)) ((S c.1).numbering j) (S 1) σ)
      (k : Homeo ((S c.1).labeled fun _ => (one : L)).toExtendedSurface
        C.gluing.glued.toExtendedSurface),
      (Quot.mk _ k : MappingClass _ _) = C.inclusion.toExtendedMorphism.mappingClass ∧
      ∀ x z, k.toHomeomorph x = C.gluing.incl z →
        h (p.piece c x) = Sum.elim (p'.piece ⟨c.1, c'⟩) (p'.piece ⟨1, a⟩) z

variable (L) in
/-- `h` replaces the `A` `a` of `Q_n` by the `P` `b` of `Q_{n'}`, whose circle `3` is capped by the
`D` `d`: on `a` its inverse is a representative of the map `P ∪ D → A` of Figure 12 (`CapData`).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type D, p. 38).
Catalogue: qt-def-type-d-edges-of-1. -/
def IsCapOn (a : Fin (n 1)) (b : Fin (n' 2)) (d : Fin (n' 0)) (h : W.carrier ≃ₜ W'.carrier) :
    Prop :=
  p'.perm (Q'.pieceCircle ⟨2, b⟩ 2) = Q'.pieceCircle ⟨0, d⟩ 0 ∧
    ∃ (C : CapData (S 2) (S 0) (S 1) (one : L))
      (k : Homeo C.gluing.glued.toExtendedSurface
        ((S 1).labeled ![one, dual (one : L)]).toExtendedSurface),
      (Quot.mk _ k : MappingClass _ _) = C.move.toExtendedMorphism.mappingClass ∧
      ∀ z, h (p.piece ⟨1, a⟩ (k.toHomeomorph (C.gluing.incl z))) =
        Sum.elim (p'.piece ⟨2, b⟩) (p'.piece ⟨0, d⟩) z

end QGluing

namespace Reconstruction

variable (Q : QFamily S) (Y : LabeledExtendedSurface L)

variable (L) in
/-- Gluing data `(τ, l)` on `Q_n`: an involution `τ` of `∂Q_n` and a labeling `l` of the glued
surface `(Q_n)_τ` of the family (`l` is free: the labels `1` of `Q_n` are placeholders).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
structure GluingDatum (n : Fin 3 → ℕ) where
  perm : (Q n).Involution
  label : (Q.glued n perm).boundaryIndex → L

namespace GluingDatum

variable {Q} {n : Fin 3 → ℕ} (d : GluingDatum L Q n)

/-- The le-surface `((Q_n)_τ, l)` of gluing data.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
def surface : LabeledExtendedSurface L := ⟨(Q.glued n d.perm).toExtendedSurface, d.label⟩

/-- The presentation of `((Q_n)_τ, l)` as a gluing of `Q_n`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
def presentation : QGluing (Q n) d.surface.toExtendedSurface := (Q.glued n d.perm).presentation

end GluingDatum

/-- `W_ijk` (`n = ![i, j, k]`): the gluing data `(τ, l)` on `Q_n` whose le-surface `((Q_n)_τ, l)`
is le-morphic to `Y`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
def gluingSet (n : Fin 3 → ℕ) : Set (GluingDatum L Q n) :=
  {d | Nonempty (d.surface.Hom Y)}

/-- `𝒲 = ⋃_{i,j,k ≥ 0} W_ijk`, a set of gluing data `(n, τ, l)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-set-of-all-q-ijk-type-gluings-le-morphic-to-y. -/
def gluingUnion : Set (Σ n, GluingDatum L Q n) := ⋃ n, Sigma.mk n '' gluingSet Q Y n

/-- A point of `Γ⁰(Y)`: gluing data `(n, τ, l) ∈ 𝒲` and an le-morphism `f : ((Q_n)_τ, l) → Y`
(through the presentation of `(Q_n)_τ`, `f` carries the decomposition of `Q_n` into `Y`).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-0-skeleton-0-of-1-y. -/
structure Vertex where
  datum : Σ n, GluingDatum L Q n
  mem : datum ∈ gluingUnion Q Y
  hom : datum.2.surface.Hom Y

/-- The domain `((Q_n)_τ, l)` of a vertex.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-0-skeleton-0-of-1-y. -/
abbrev Vertex.dom {Q : QFamily S} {Y : LabeledExtendedSurface L} (f : Vertex Q Y) :
    LabeledExtendedSurface L :=
  f.datum.2.surface

/-- The presentation of the domain of a vertex as a gluing of `Q_n`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 36).
Catalogue: qt-def-the-0-skeleton-0-of-1-y. -/
abbrev Vertex.presentation {Q : QFamily S} {Y : LabeledExtendedSurface L} (f : Vertex Q Y) :
    QGluing (Q f.datum.1) f.dom.toExtendedSurface :=
  f.datum.2.presentation

variable {W W' : LabeledExtendedSurface L}

/-- `g` has framing `0` and a representative `h` with `P h` (a framing-`0` move glued to identity).
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 38).
Catalogue: qt-def-type-f-edges-of-1. -/
def HasRepresentative (g : W.Hom W')
    (P : (W.toExtendedSurface.carrier ≃ₜ W'.toExtendedSurface.carrier) → Prop) : Prop :=
  g.toExtendedMorphism.framing = 0 ∧ ∃ h : Homeo W.toExtendedSurface W'.toExtendedSurface,
    (Quot.mk _ h : MappingClass _ _) = g.toExtendedMorphism.mappingClass ∧ P h.toHomeomorph

/-- Type M through the presentations `p`, `p'` of `W`, `W'` as gluings of `Q_n`: `g` is induced by
some `(k, m) ∈ M(Q_n)` (any framing `m`), `h ∘ e⁻¹ ∘ q = e'⁻¹ ∘ q' ∘ k` for a representative `h`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type M, p. 38).
Catalogue: qt-def-type-m-edges-of-1. -/
def IsTypeM {n : Fin 3 → ℕ} {Qn : QSurface S n} (p : QGluing Qn W.toExtendedSurface)
    (p' : QGluing Qn W'.toExtendedSurface) (g : W.Hom W') : Prop :=
  ∃ (k : Homeo Qn.toExtendedSurface Qn.toExtendedSurface)
    (h : Homeo W.toExtendedSurface W'.toExtendedSurface),
    (Quot.mk _ h : MappingClass _ _) = g.toExtendedMorphism.mappingClass ∧ ∀ y,
      h.toHomeomorph (p.equiv.symm (Qn.gluingMap p.perm y)) =
        p'.equiv.symm (Qn.gluingMap p'.perm (k.toHomeomorph y))

/-- Type F through `p`, `p'` (both on `Q_n`): `F` on two `P`s `a ≠ b` glued along their circles
`1`, the identity elsewhere.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type F, p. 38).
Catalogue: qt-def-type-f-edges-of-1. -/
def IsTypeF {n : Fin 3 → ℕ} {Qn : QSurface S n} (p : QGluing Qn W.toExtendedSurface)
    (p' : QGluing Qn W'.toExtendedSurface) (g : W.Hom W') : Prop :=
  HasRepresentative g fun h => ∃ a b : Fin (n 2),
    p.IsIdOff p' {⟨2, a⟩, ⟨2, b⟩} (fun c => c.1.2) h ∧ p.IsFMoveOn L p' a b a b h

/-- Type S through `p`, `p'` (both on `Q_n`): `S` on a `P` glued to itself along its circles `2`,
`3`, or on an `A` glued to itself, the identity elsewhere.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type S, p. 38).
Catalogue: qt-def-type-s-edges-of-1. -/
def IsTypeS {n : Fin 3 → ℕ} {Qn : QSurface S n} (p : QGluing Qn W.toExtendedSurface)
    (p' : QGluing Qn W'.toExtendedSurface) (g : W.Hom W') : Prop :=
  HasRepresentative g fun h => ∃ (c : QIndex n) (i j : Fin (c.1 + 1)),
    ((c.1 = 2 ∧ i = 1 ∧ j = 2) ∨ (c.1 = 1 ∧ i = 0 ∧ j = 1)) ∧
    p.IsIdOff p' {c} (fun c => c.1.2) h ∧ p.IsSMoveOn L p' c c.2 i j h

/-- Type A through `p` (on `Q_n`), `p'` (on `Q_{n'}`): the collar (3.4) inserts an `A` at a circle
of a component `c` and reorders the other components by `ρ`, `Q_ijk → Q_{i,j+1,k}`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type A, p. 38).
Catalogue: qt-def-type-a-edges-of-1. -/
def IsTypeA {n n' : Fin 3 → ℕ} {Qn : QSurface S n} {Qn' : QSurface S n'}
    (p : QGluing Qn W.toExtendedSurface) (p' : QGluing Qn' W'.toExtendedSurface)
    (g : W.Hom W') : Prop :=
  n' = Function.update n 1 (n 1 + 1) ∧ HasRepresentative g fun h =>
    ∃ (c : QIndex n) (j : Fin (c.1 + 1)) (c' : Fin (n' c.1)) (ρ : QReordering n' {c})
      (a : Fin (n' 1)), p.IsIdOff p' {c} ρ h ∧ p.IsCollarOn L p' c j c' a h

/-- Type D through `p` (on `Q_n`), `p'` (on `Q_{n'}`): Figure 12 replaces an `A` by `P ∪ D` and the
other components are reordered by `ρ`, `Q_ijk → Q_{i+1,j-1,k+1}`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (Type D, p. 38).
Catalogue: qt-def-type-d-edges-of-1. -/
def IsTypeD {n n' : Fin 3 → ℕ} {Qn : QSurface S n} {Qn' : QSurface S n'}
    (p : QGluing Qn W.toExtendedSurface) (p' : QGluing Qn' W'.toExtendedSurface)
    (g : W.Hom W') : Prop :=
  (n' 0 = n 0 + 1 ∧ n' 1 + 1 = n 1 ∧ n' 2 = n 2 + 1) ∧ HasRepresentative g fun h =>
    ∃ (a : Fin (n 1)) (ρ : QReordering n' {⟨1, a⟩}) (b : Fin (n' 2)) (d : Fin (n' 0)),
      p.IsIdOff p' {⟨1, a⟩} ρ h ∧ p.IsCapOn L p' a b d h

/-- The set `E ⊆ M(𝒲)` of elementary moves through the presentations `p` (on `Q_n`), `p'` (on
`Q_{n'}`) of source and target: types M, F, S (there `n' = n`), A and D.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 37).
Catalogue: qt-def-the-1-complex-1-y. -/
def IsElementary {n n' : Fin 3 → ℕ} (p : QGluing (Q n) W.toExtendedSurface)
    (p' : QGluing (Q n') W'.toExtendedSurface) (g : W.Hom W') : Prop :=
  (∃ hn : n' = n, IsTypeM p (hn ▸ p') g) ∨ (∃ hn : n' = n, IsTypeF p (hn ▸ p') g) ∨
    (∃ hn : n' = n, IsTypeS p (hn ▸ p') g) ∨ IsTypeA p p' g ∨ IsTypeD p p' g

/-- A 1-cell of `Γ¹(Y)` from `f` to `g⁻¹f` (read `f ∘ g⁻¹`, the composite that is defined) for
`g ∈ E` with domain `dom f`: a move `g` with `f' ∘ g = f`, elementary through the presentations
carried by `f` and `f'`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 37).
Catalogue: qt-def-the-1-complex-1-y. -/
structure Edge (f f' : Vertex Q Y) where
  move : f.dom.Hom f'.dom
  isElementary : IsElementary Q f.presentation f'.presentation move
  comp_eq : f'.hom.toExtendedMorphism.comp move.toExtendedMorphism = f.hom.toExtendedMorphism

/-- le-surfaces and le-morphisms, as a quiver.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 39).
Catalogue: qt-con-the-diagram-of-le-surfaces-and-morphisms-associated-to-1. -/
scoped instance leQuiver : Quiver (LabeledExtendedSurface L) := ⟨fun W W' => W.Hom W'⟩

/-- The 1-complex `Γ¹(Y)`: vertices `Γ⁰(Y)`, directed 1-cells `Edge`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 37).
Catalogue: qt-def-the-1-complex-1-y. -/
instance Vertex.instQuiver : Quiver (Vertex Q Y) := ⟨Edge Q Y⟩

/-- `m(e) = f₂⁻¹ f₁ ∈ M(W₁, W₂)`: the move `g` of `e`, since `f₂ ∘ g = f₁` (`Edge.comp_eq`) gives
`f₂⁻¹ f₁ = g`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 39).
Catalogue: qt-def-the-le-morphism-m-e-associated-to-a-1-cell-of-1. -/
def edgeMorphism {f f' : Vertex Q Y} (e : Edge Q Y f f') : f.dom.Hom f'.dom :=
  e.move

/-- The diagram of `Γ¹(Y)`: each vertex to its domain, each 1-cell `e` to `m(e)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §5, unnumbered (p. 39).
Catalogue: qt-con-the-diagram-of-le-surfaces-and-morphisms-associated-to-1. -/
def diagram : Prefunctor (Vertex Q Y) (LabeledExtendedSurface L) where
  obj f := f.dom
  map e := edgeMorphism Q Y e

end Reconstruction

end ModularFunctor
