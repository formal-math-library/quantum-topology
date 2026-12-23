/-
Movies of tangle diagrams placed into larger diagrams, and movies that present isotopic cobordisms.
-/
import Canon.BarNatan.TangleMovieEntry
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# Movies of tangle diagrams inside larger diagrams

Cobordisms between tangle diagrams are placed side by side like tangle diagrams, and so is a movie
that presents one: a planar arc diagram with tangle diagrams in all holes but one turns a movie in
that hole into a movie of the composite diagrams.  A cobordism between tangles becomes in this way a
part of link cobordisms, and isotopic cobordisms between tangles become isotopic link cobordisms,
whatever surrounds them.

## Main definitions

* `BarNatan.TangleContext`: a planar arc diagram with tangle diagrams in all holes but one.
* `BarNatan.TangleContext.fill`: the composite diagram with a tangle diagram in the free hole.
* `BarNatan.TangleContext.fillEntry`: the morphism that a morphism in the free hole induces.
* `BarNatan.TangleStep.Keeps`: the curves that a step of a movie leaves where they are.
* `BarNatan.TangleContext.IsInside`: a step is another one, performed inside a larger diagram.
* `BarNatan.TangleContext.IsPlaced`: a movie is another one, placed into the free hole.
* `BarNatan.TangleMovie.AreIsotopic`: two movies of tangle diagrams present isotopic cobordisms.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

/-- The marks of a wiring diagram, which name its curves: a marked point names the arc that ends
there, and a number names a closed arc. -/
abbrev ArcDiagram.Mark {ι : Type} {ks : ι → ℕ} {k : ℕ} (D : ArcDiagram ι ks k) : Type :=
  ArcEnd ι ks k ⊕ Fin D.loops

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
  {T T' : ∀ i, OrientedTangleDiagram (ss i)} (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
  (ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T')

variable (T) in
/-- The marks of the diagram obtained by placing the tangle diagrams `T i` into the holes of `D`.
They name its curves, which are cut at the crossings. -/
abbrev CompositeMark : Type :=
  ((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).Mark

/-- The arc of `D` or of one of the tangle diagrams `T i` that ends at the marked point `z` is a
part of the curve `u` of the composite diagram. -/
def Through (z : SubstEnd (Fin d) (fun i => (ss i).length) s.length
    (fun i => Fin (T i).numCrossings) fun _ _ => 4) : D.CompositeMark T → Prop
  | Sum.inl x => (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
      fun i => (T i).arcs) substSeam_involutive).r z (substIncl (reindexEndSymm finSigmaFinEquiv x))
  | Sum.inr n => ∃ γ, D.loopKind T ν n = Sum.inr γ ∧ Quotient.mk _ z = γ.1

/-- The curve `c` of `D` or of one of the tangle diagrams `T i` is a part of the curve `u` of the
composite diagram. -/
def IsPart : D.toPlanarArcCode.toArcDiagram.Mark ⊕ (Σ i, (T i).arcs.Mark) → D.CompositeMark T → Prop
  | Sum.inl (Sum.inl z), u => D.Through ν (Sum.inl z) u
  | Sum.inr ⟨i, Sum.inl z⟩, u => D.Through ν (Sum.inr ⟨i, z⟩) u
  | Sum.inl (Sum.inr l), u => u = Sum.inr ((D.loopKind T ν).symm (Sum.inl (Sum.inl l)))
  | Sum.inr ⟨i, Sum.inr l⟩, u => u = Sum.inr ((D.loopKind T ν).symm (Sum.inl (Sum.inr ⟨i, l⟩)))

/-- The tangle diagrams `T i` in the holes of `D` are replaced by tangle diagrams `T' i`, and `R i`
tells which curves of `T i` and of `T' i` have a part in common.  Then the curve `u` of the
composite diagram before and the curve `u'` of the composite diagram after have a part in common. -/
def Share (R : ∀ i, (T i).arcs.Mark → (T' i).arcs.Mark → Prop) (u : D.CompositeMark T)
    (u' : D.CompositeMark T') : Prop :=
  (∃ c, D.IsPart ν (Sum.inl c) u ∧ D.IsPart ν' (Sum.inl c) u') ∨
    ∃ i c c', R i c c' ∧ D.IsPart ν (Sum.inr ⟨i, c⟩) u ∧ D.IsPart ν' (Sum.inr ⟨i, c'⟩) u'

end OrientedPlanarArcCode

namespace TangleStep

variable {s : List Bool}

/-- The elementary string interaction that a step of a movie of tangle diagrams performs in a small
disk, if it is not a relabelling. -/
def interaction {X Y : OrientedTangleDiagram s} :
    TangleStep X Y → Option (Σ (s₀ : List Bool) (L L' : OrientedTangleDiagram s₀), LocalStep L L')
  | .act _ σ _ _ _ _ _ _ _ => some ⟨_, _, _, σ⟩
  | .relabel _ _ _ _ => none

/-- The curve `u` before a step of a movie and the curve `u'` after it have a part in common, which
lies outside the small disk where the step takes place.  The curves are cut at the crossings. -/
def Keeps : ∀ {X Y : OrientedTangleDiagram s}, TangleStep X Y → X.arcs.Mark → Y.arcs.Mark → Prop
  | _, _, .act D _ _ _ ν _ _ ν' _, u, u' =>
    D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) u u'
  | _, Y, .relabel e r π _, u, u' =>
    u.map (TangleDiagram.relabel e r) π = u' ∨
      u.map (TangleDiagram.relabel e r) π = u'.map Y.arcs.pair id

end TangleStep

/-- The **surroundings** of a tangle diagram with the ends `s` inside tangle diagrams with the ends
`s'`: an oriented planar arc diagram whose hole `0` is free and whose other holes contain oriented
tangle diagrams. Every movie of tangle diagrams with the ends `s` can be placed into them:
`BarNatan.TangleContext.exists_isPlaced`.

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.31 -/
structure TangleContext (s s' : List Bool) where
  /-- The number of the other holes. -/
  holes : ℕ
  /-- The strings of in and out symbols along the other holes. -/
  string : Fin holes → List Bool
  /-- The planar arc diagram. -/
  arcs : OrientedPlanarArcCode (Fin (holes + 1)) (withActiveString s string) s'
  /-- The tangle diagrams in the other holes. -/
  piece : ∀ j, OrientedTangleDiagram (string j)

/-- The surroundings of the small disk where an elementary string interaction takes place. -/
def TangleStep.surroundings {s : List Bool} {X Y : OrientedTangleDiagram s} :
    TangleStep X Y → Option (Σ s₀, TangleContext s₀ s)
  | .act D _ T _ _ _ _ _ _ => some ⟨_, _, _, D, T⟩
  | .relabel _ _ _ _ => none

namespace TangleContext

variable {s s' : List Bool} (E : TangleContext s s') (X : OrientedTangleDiagram s)

/-- The number of regions of the composite diagram with the tangle diagram `X` in the free hole. -/
noncomputable def regions : ℕ :=
  Classical.choose (E.arcs.exists_isRegionGluing (withActive X E.piece))

/-- The numbers of the regions of the composite diagram. -/
noncomputable def region : E.arcs.PieceRegion (withActive X E.piece) → Fin (E.regions X) :=
  Classical.choose (Classical.choose_spec (E.arcs.exists_isRegionGluing (withActive X E.piece)))

/-- The regions of the composite diagram are glued along the boundaries of the holes. -/
theorem isRegionGluing : E.arcs.IsRegionGluing (withActive X E.piece) (E.region X) :=
  Classical.choose_spec
    (Classical.choose_spec (E.arcs.exists_isRegionGluing (withActive X E.piece)))

/-- The closed curves of the composite diagram through the boundaries of the holes, in some
order. -/
noncomputable def seam : Fin (Fintype.card (E.arcs.SeamLoop (withActive X E.piece))) ≃
    E.arcs.SeamLoop (withActive X E.piece) :=
  (Fintype.equivFin _).symm

/-- The **composite diagram** with the tangle diagram `X` in the free hole of `E`.  Its regions and
its closed curves are numbered in some way.  Every tangle diagram that is put together from `X` and
the tangle diagrams in the other holes along the planar arc diagram of `E` is isomorphic to it
(`BarNatan.TangleContext.iso_fill`).

See more: bar-natan-tangles-cobordisms p.22 -/
noncomputable def fill : OrientedTangleDiagram s' :=
  E.arcs.composite (withActive X E.piece) (E.region X) (E.seam X) (E.isRegionGluing X)

variable {X} {Y : OrientedTangleDiagram s}

/-- The entries of the **morphism `D(Ψ, I, …, I)`** between the brackets of composite diagrams.  The
planar arc diagram `D` of `E` makes it of a morphism `Ψ` between the brackets of two tangle diagrams
in the free hole, given by its entries `f`, and of the identities of the tangle diagrams in the
other holes.  On the entries of a movie it gives those of every movie placed into `E`
(`BarNatan.TangleContext.IsPlaced.entry_eq`), and it is the operation of `D` on formal complexes
(`BarNatan.OrientedPlanarArcCode.bracketMap_tangleActEntry_eq_complexOperationMap`).

See more: bar-natan-tangles-cobordisms p.24 -/
noncomputable def fillEntry
    (f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) :
    ∀ (a : (E.fill X).State) (a' : (E.fill Y).State),
      Cob3l.of ((E.fill X).smoothing a) ⟶ Cob3l.of ((E.fill Y).smoothing a') :=
  E.arcs.tangleActEntry f E.piece (E.region X) (E.seam X) (E.isRegionGluing X) (E.region Y)
    (E.seam Y) (E.isRegionGluing Y)

/-- The step `τ` of a movie of composite diagrams is the step `t`, **performed inside `E`**: the
same elementary string interaction takes place, and its small disk has the surroundings `C'` that
`E` makes of the surroundings `C` of the small disk of `t`.  So `C'` makes of every tangle diagram
`L` in the small disk what `E` makes of the diagram that `C` makes of `L`. -/
def IsInside (t : TangleStep X Y) {A B : OrientedTangleDiagram s'} (τ : TangleStep A B) : Prop :=
  τ.interaction = t.interaction ∧
    ∀ {s₀} {C : TangleContext s₀ s} {C' : TangleContext s₀ s'}, t.surroundings = some ⟨s₀, C⟩ →
      τ.surroundings = some ⟨s₀, C'⟩ → ∀ L, (C'.fill L).Iso (E.fill (C.fill L))

/-- The movie `M` of composite diagrams is the movie **`D(m, I, …, I)`**: the planar arc diagram `D`
of `E` places the movie `m` into its free hole, next to the tangle diagrams in the other holes,
which stay as they are.  Every such `M` has the chain map that `D` induces from that of `m`
(`BarNatan.TangleContext.IsPlaced.map_eq`), and every `m` can be placed into every `E`
(`BarNatan.TangleContext.exists_isPlaced`).

Every frame `X` of `m` becomes the composite diagram `E.fill X`, and every step `t` becomes the same
step `τ`, performed inside `E`, apart from relabellings `ρ` and `ρ'` of the records.  These exchange
no curves: two curves before and after the step have a part in common exactly if a part of the
surroundings, or a part of the diagram in the free hole that `t` keeps, belongs to both.

See more: bar-natan-tangles-cobordisms p.31 -/
inductive IsPlaced (E : TangleContext s s') : ∀ {X Y : OrientedTangleDiagram s},
    TangleMovie X Y → TangleMovie (E.fill X) (E.fill Y) → Prop
  | nil (X : OrientedTangleDiagram s) : IsPlaced E (TangleMovie.nil X) (TangleMovie.nil (E.fill X))
  | snoc {X Y Z : OrientedTangleDiagram s} {m : TangleMovie X Y}
      {M : TangleMovie (E.fill X) (E.fill Y)} (h : IsPlaced E m M) (t : TangleStep Y Z)
      {A B : OrientedTangleDiagram s'} (ρ : TangleStep (E.fill Y) A) (τ : TangleStep A B)
      (ρ' : TangleStep B (E.fill Z)) (hρ : ρ.interaction = none) (hτ : E.IsInside t τ)
      (hρ' : ρ'.interaction = none)
      (hK : ∀ u u', (∃ v v', ρ.Keeps u v ∧ τ.Keeps v v' ∧ ρ'.Keeps v' u') ↔
        E.arcs.Share (E.seam Y) (E.seam Z) (Fin.cases t.Keeps fun _ => Eq) u u') :
      IsPlaced E (m.snoc t) (((M.snoc ρ).snoc τ).snoc ρ')

end TangleContext

/-- Two movies of link diagrams **present isotopic link cobordisms**: for some links `F₀` and `F₁`
with the first and the last diagram, they present link cobordisms that are isotopic relative to the
boundary.  The frames `F₀` and `F₁` and those between them show the plane diagrams of the movies,
with their regions, as a code does not know which circle lies inside which.

See more: bar-natan-tangles-cobordisms p.30
Convention: link diagrams are the tangle diagrams without ends; movies of diagrams with ends are outside the passage and never related. -/
inductive TangleMovie.AreIsotopic : ∀ {s : List Bool} {X Y : OrientedTangleDiagram s},
    TangleMovie X Y → TangleMovie X Y → Prop
  | mk {X Y : OrientedTangleDiagram []} {M M' : Movie X Y} {F₀ : Knot.Frame X.toCode}
      {F₁ : Knot.Frame Y.toCode} {S S' : Knot.LinkCobordism F₀.link F₁.link}
      {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
      (h : M.toKnot.Represents F₀ J F₁ S) (h' : M'.toKnot.Represents F₀ J' F₁ S')
      (hS : S.IsotopicB S') (hX : X.IsPlaneRecord F₀) (hY : Y.IsPlaneRecord F₁)
      (hJ : M.HasPlaneFrames J) (hJ' : M'.HasPlaneFrames J') :
      AreIsotopic M.toTangle M'.toTangle

end BarNatan
