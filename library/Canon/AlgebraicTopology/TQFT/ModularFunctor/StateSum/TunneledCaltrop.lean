import Canon.AlgebraicTopology.TQFT.ModularFunctor.StateSum
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.SurfaceSum

/-!
# The value of the tunneled caltrop

A modular functor gives every 3-manifold with boundary a vector in the space of the boundary
surface.  For the tunneled caltrop `T`, a caltrop from which six tunnels are removed, this vector is
computed here.  Six discs cut `T` into a ball, and this fixes the vector.  It is then taken apart
along sixteen curves that cut the boundary surface into the four caps, the walls of the six tunnels
and what remains of the boundary of the tetrahedron.

## Main definitions

* `ComplementaryLemmas.TunneledCaltrop.Marking`: the boundary surface of `T`, cut in these two ways.
* `ModularFunctor.tunneledCaltropValue`: the value of `T`.
-/

open Set Topology ModularFunctor.LabelSet TensorProduct
open scoped DirectSum

noncomputable section

namespace ComplementaryLemmas.TunneledCaltrop

open ModularFunctor StateSum

/-- The wall of the tunnel `t`. -/
def wall (t : Fin 6) : Set (Fin 4 → ℝ) :=
  {y ∈ tunneledCaltrop | ∀ k, k ≠ (tunnelEnds t).1 → k ≠ (tunnelEnds t).2 → |y k - 1 / 18| ≤ 1 / 36}

/-- The boundary surface of the tunneled caltrop: its points on the faces of the caltrop and on the
walls of the tunnels. -/
def boundary : Set (Fin 4 → ℝ) :=
  {y ∈ tunneledCaltrop | (∃ i, y i = 0 ∨ y i = 2 / 3) ∨ ∃ t, y ∈ wall t}

/-- A disc in the tunneled caltrop, between the tunnel `t` and the edge of the tetrahedron along
which the tunnel runs.  On the disc the two coordinates that vanish on this edge are equal. -/
def disc (t : Fin 6) : Set (Fin 4 → ℝ) :=
  {y ∈ tunneledCaltrop | ∃ s ≤ 1 / 36, ∀ k, k ≠ (tunnelEnds t).1 → k ≠ (tunnelEnds t).2 → y k = s}

/-- The pieces of the boundary surface of the tunneled caltrop, as copies of a standard sphere with
four holes and of a standard annulus, and their disjoint union. -/
structure Pieces (Q : StandardSurface 4) (A : StandardSurface 2) where
  /-- The four caps together. -/
  capSurface : ExtendedSurface
  /-- The caps; besides its rim each has three holes, at which tunnels end. -/
  caps : SurfaceSum (fun _ : Fin 4 => Q.toExtendedSurface) capSurface
  /-- The outer sphere, which has a hole for each cap, together with the caps. -/
  spheres : SurfaceUnion Q.toExtendedSurface capSurface
  /-- The walls of the six tunnels together. -/
  wallSurface : ExtendedSurface
  /-- The walls of the tunnels. -/
  walls : SurfaceSum (fun _ : Fin 6 => A.toExtendedSurface) wallSurface
  /-- All pieces together. -/
  all : SurfaceUnion spheres.surface wallSurface

namespace Pieces

variable {Q : StandardSurface 4} {A : StandardSurface 2} (P : Pieces Q A)

/-- The circle of the outer sphere at the cap `c`. -/
def outerCircle (c : Fin 4) : P.all.surface.boundaryIndex :=
  P.all.circle (.inl (P.spheres.circle (.inl (Q.numbering c))))

/-- The circle `j` of the cap `c`. -/
def capCircle (c j : Fin 4) : P.all.surface.boundaryIndex :=
  P.all.circle (.inl (P.spheres.circle (.inr (P.caps.circle c (Q.numbering j)))))

/-- The circle `j` of the wall of the tunnel `t`. -/
def wallCircle (t : Fin 6) (j : Fin 2) : P.all.surface.boundaryIndex :=
  P.all.circle (.inr (P.walls.circle t (A.numbering j)))

/-- Every circle of the pieces lies on the outer sphere, on a cap or on the wall of a tunnel. -/
theorem exists_circle (i : P.all.surface.boundaryIndex) :
    (∃ c, P.outerCircle c = i) ∨ (∃ c j, P.capCircle c j = i) ∨ ∃ t j, P.wallCircle t j = i := by
  obtain ⟨i | i, rfl⟩ := P.all.circle.surjective i
  · obtain ⟨i | i, rfl⟩ := P.spheres.circle.surjective i
    · exact .inl ⟨Q.numbering.symm i, by simp [outerCircle]⟩
    · obtain ⟨c, j, rfl⟩ := P.caps.exists_circle i
      exact .inr (.inl ⟨c, Q.numbering.symm j, by simp [capCircle]⟩)
  · obtain ⟨t, j, rfl⟩ := P.walls.exists_circle i
    exact .inr (.inr ⟨t, A.numbering.symm j, by simp [wallCircle]⟩)

variable {L : Type} [LabelSet L] (m : Fin 6 → L) (n : Fin 4 → L)

/-- The labelling of the pieces by labels `m` of the tunnels and `n` of the rims of the caps. -/
def label : P.all.surface.boundaryIndex → L :=
  Sum.elim
    (Sum.elim (n ∘ Q.numbering.symm) (P.caps.label fun c => capLabel m n c ∘ Q.numbering.symm) ∘
      P.spheres.circle.symm)
    (P.walls.label fun t => ![m t, dual (m t)] ∘ A.numbering.symm) ∘ P.all.circle.symm

theorem label_outerCircle (c : Fin 4) : P.label m n (P.outerCircle c) = n c := by
  simp [label, outerCircle]

theorem label_capCircle (c j : Fin 4) : P.label m n (P.capCircle c j) = capLabel m n c j := by
  simp [label, capCircle, SurfaceSum.label_circle]

theorem label_wallCircle (t : Fin 6) (j : Fin 2) :
    P.label m n (P.wallCircle t j) = ![m t, dual (m t)] j := by
  simp [label, wallCircle, SurfaceSum.label_circle]

/-- The space of the labelled pieces as the tensor product of the spaces of the single pieces. -/
def iso [Finite L] (V : ModularFunctor L) : V.space ⟨P.all.surface, P.label m n⟩ ≃ₗ[ℂ]
    V.tunneledCaltropCoeff Q m n ⊗[ℂ] V.annulusStackSpace A m :=
  P.all.iso V _ _ ≪≫ₗ TensorProduct.congr
    (P.spheres.iso V _ _ ≪≫ₗ TensorProduct.congr (.refl ℂ _) (P.caps.iso V _)) (P.walls.iso V _)

end Pieces

/-- The points that a boundary circle of `Y` becomes in a space glued from `Y`. -/
def gluedCurve {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : Type}
    [TopologicalSpace Z] (e : Z ≃ₜ Y.GluedSpace τ) (i : Y.boundaryIndex) : Set Z :=
  Set.range fun t => e.symm (Y.gluingMap τ (Y.param i t))

/-- Two ways to cut the boundary surface `∂T` of the tunneled caltrop `T` into standard surfaces.

* Six discs, one for each tunnel, cut `T` into a ball.  Their boundary curves cut `∂T` into a sphere
  with twelve holes.
* The rims of the four caps and the twelve curves in which the tunnels meet the caps cut `∂T` into
  five spheres with four holes, namely the outer sphere and the caps, and six annuli, the walls of
  the tunnels.

In each case `∂T` is taken with the Lagrangian subspace that the curves span.  Its orientation may
be either one, since in an oriented 3-manifold both `T` and its mirror image occur. -/
structure Marking (Q : ∀ n, StandardSurface (n + 1)) where
  /-- The surface `∂T` with the Lagrangian subspace of the discs. -/
  surface : ExtendedSurface
  /-- The points of `∂T`. -/
  points : surface.carrier ≃ₜ boundary
  /-- The pairs of holes that belong to the two sides of a disc. -/
  discPairing : Equiv.Perm (Q 11).boundaryIndex
  /-- The surface `∂T` as a sphere with twelve holes, glued in pairs. -/
  discGluing : surface.carrier ≃ₜ (Q 11).GluedSpace discPairing
  isGluingVia_disc : (Q 11).IsGluingVia discPairing surface discGluing
  /-- Every hole is glued to another one, along the boundary curve of a disc. -/
  image_disc (i) : discPairing i ≠ i ∧
    ∃ t, (fun x => (points x : Fin 4 → ℝ)) '' gluedCurve discGluing i = disc t ∩ boundary
  /-- The five spheres and the six annuli. -/
  pieces : Pieces (Q 3) (Q 1)
  /-- The surface `∂T` with the Lagrangian subspace of the sixteen curves. -/
  split : ExtendedSurface
  /-- Both surfaces have the same points. -/
  toSplit : ExtendedSurface.Homeo surface split
  /-- The pairs of circles of the pieces that are glued. -/
  pairing : Equiv.Perm pieces.all.surface.boundaryIndex
  /-- The surface `∂T` as the pieces, glued along pairs of circles. -/
  gluing : split.carrier ≃ₜ pieces.all.surface.GluedSpace pairing
  isGluingVia : pieces.all.surface.IsGluingVia pairing split gluing
  /-- The outer sphere is glued to each cap. -/
  pairing_outer (c) : pairing (pieces.outerCircle c) = pieces.capCircle c 0
  /-- The wall of a tunnel is glued to the caps at the two ends of the tunnel. -/
  pairing_cap (c k) : pairing (pieces.capCircle c k.succ) = pieces.wallCircle (capTunnels c k)
    (if c = (tunnelEnds (capTunnels c k)).2 then 0 else 1)
  /-- The outer sphere is glued to a cap along the rim of the cap. -/
  image_outer (c) : (fun x => (points (toSplit.toHomeomorph.symm x) : Fin 4 → ℝ)) ''
    gluedCurve gluing (pieces.outerCircle c) = capRim c
  /-- The wall of a tunnel is glued to a cap along the curve in which they meet. -/
  image_cap (c k) : (fun x => (points (toSplit.toHomeomorph.symm x) : Fin 4 → ℝ)) ''
    gluedCurve gluing (pieces.capCircle c k.succ) = caltropCap c ∩ wall (capTunnels c k)

namespace Marking

variable {Q : ∀ n, StandardSurface (n + 1)} (T : Marking Q) {L : Type} [LabelSet L]
  (m : Fin 6 → L) (n : Fin 4 → L)

/-- Every circle of the pieces is glued to another one, and the two have dual labels. -/
theorem label_pairing (i : T.pieces.all.surface.boundaryIndex) : T.pairing i ≠ i ∧
    T.pieces.label m n (T.pairing i) = dual (T.pieces.label m n i) := by
  have hinv : ∀ {i j}, T.pairing i = j → i ≠ j →
      T.pieces.label m n j = dual (T.pieces.label m n i) →
      (T.pairing i ≠ i ∧ T.pieces.label m n (T.pairing i) = dual (T.pieces.label m n i)) ∧
        T.pairing j ≠ j ∧ T.pieces.label m n (T.pairing j) = dual (T.pieces.label m n j) := by
    rintro i _ rfl h h'
    rw [T.isGluingVia.1, h']
    exact ⟨⟨h.symm, rfl⟩, h, (dual_dual _).symm⟩
  have ho (c) := hinv (T.pairing_outer c)
    (by simp [Pieces.outerCircle, Pieces.capCircle])
    (by rw [Pieces.label_capCircle, Pieces.label_outerCircle]; rfl)
  have hc (c k) := hinv (T.pairing_cap c k)
    (by simp [Pieces.wallCircle, Pieces.capCircle])
    (by
      rw [Pieces.label_capCircle, Pieces.label_wallCircle, capLabel, Fin.cons_succ]
      split_ifs <;> simp [dual_dual])
  obtain ⟨c, rfl⟩ | ⟨c, j, rfl⟩ | ⟨t, j, rfl⟩ := T.pieces.exists_circle i
  · exact (ho c).1
  · cases j using Fin.cases with
    | zero => exact (ho c).2
    | succ k => exact (hc c k).1
  · have : ∀ t j, ∃ c k, capTunnels c k = t ∧
        (if c = (tunnelEnds (capTunnels c k)).2 then (0 : Fin 2) else 1) = j := by decide
    obtain ⟨c, k, rfl, rfl⟩ := this t j
    exact (hc c k).2

/-- The labelling of the glued pieces by labels `m` of the tunnels and `n` of the rims. -/
def labeling : T.pieces.all.surface.GluingLabelings T.pairing
    (⟨T.split, fun _ => one⟩ : LabeledExtendedSurface L) T.gluing :=
  ⟨T.pieces.label m n, fun i _ => (T.label_pairing m n i).2,
    fun _ i hi _ => absurd hi (T.label_pairing m n i).1⟩

/-- The identity of `∂T` with framing zero, from the Lagrangian subspace of the discs to that of the
sixteen curves. -/
def change : LabeledExtendedSurface.Hom (⟨T.surface, fun _ => one⟩ : LabeledExtendedSurface L)
    ⟨T.split, fun _ => one⟩ where
  toExtendedMorphism := ⟨Quot.mk _ T.toSplit, 0⟩
  exists_preservesLabels := ⟨T.toSplit, rfl, fun i =>
    (T.toSplit.map_param i).imp fun _ h => ⟨h, rfl⟩⟩

variable [Finite L] (V : ModularFunctor L)

/-- The component of a vector of `∂T` at the labels `m` of the tunnels and `n` of the rims. -/
def component : V.space (⟨T.surface, fun _ => one⟩ : LabeledExtendedSurface L) →ₗ[ℂ]
    V.tunneledCaltropCoeff (Q 3) m n ⊗[ℂ] V.annulusStackSpace (Q 1) m :=
  (T.pieces.iso m n V).toLinearMap ∘ₗ
    DirectSum.component ℂ _ (fun l : T.pieces.all.surface.GluingLabelings T.pairing
      (⟨T.split, fun _ => one⟩ : LabeledExtendedSurface L) T.gluing =>
        V.space ⟨T.pieces.all.surface, l.1⟩) (T.labeling m n) ∘ₗ
    (V.gluing.iso (Z := ⟨T.split, fun _ => one⟩) T.gluing T.isGluingVia).toLinearMap ∘ₗ
      (V.map T.change).toLinearMap

open scoped Classical in
/-- The vector of `∂T` that is, cut along the six discs, the vector `b` of the sphere with twelve
holes labelled by the trivial label. -/
def ofDiscs (b : V.space ((Q 11).labeled fun _ => one)) :
    V.space (⟨T.surface, fun _ => one⟩ : LabeledExtendedSurface L) :=
  (V.gluing.iso (Z := ⟨T.surface, fun _ => one⟩) T.discGluing T.isGluingVia_disc).symm
    (DirectSum.lof ℂ _ (fun l : (Q 11).GluingLabelings T.discPairing
      (⟨T.surface, fun _ => one⟩ : LabeledExtendedSurface L) T.discGluing =>
        V.space ⟨(Q 11).toExtendedSurface, l.1⟩)
      ⟨fun _ => one, fun _ _ => dual_one.symm, fun _ _ _ _ => rfl⟩ b)

end Marking

end ComplementaryLemmas.TunneledCaltrop

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

open ComplementaryLemmas

open scoped Classical in
/-- The value of the tunneled caltrop `T` in the space of its boundary surface `∂T`, relative to the
splitting of `∂T` into five spheres with four holes and six annuli.

Cut along six discs, `T` is a ball.  So its value is the vector of `∂T` that is, cut along these
discs, the preferred element of the sphere with twelve holes labelled by the trivial label.  The
component of this vector at the labels `m` of the annuli and `n` of the rims is `φ_{mn} ⊗ β_m` for a
unique `φ_{mn}`, if `β_m` is the tensor product of nonzero elements of the spaces of the annuli. -/
def tunneledCaltropValue (V : ModularFunctor.WithDuality L) {Q : ∀ n, StandardSurface (n + 1)}
    (T : TunneledCaltrop.Marking Q)
    {ψ : ((Q 0).labeled fun _ => (one : L)).Hom ((Q 0).labeled fun _ => (one : L)).reverse}
    {C : ∀ n, StandardSurface.Capping L Q n}
    (β : {β : ∀ n, V.space ((Q n).labeled fun _ => one) // IsPreferredFamily V Q ψ C β}) :
    ⨁ mn : (Fin 6 → L) × (Fin 4 → L),
      V.tunneledCaltropCoeff (Q 3) mn.1 mn.2 ⊗[ℂ] V.annulusStackSpace (Q 1) mn.1 :=
  have := Fintype.ofFinite L
  (DirectSum.linearEquivFunOnFintype ℂ _ _).symm fun mn =>
    T.component mn.1 mn.2 V.toModularFunctor (T.ofDiscs V.toModularFunctor (β.1 11))

end ModularFunctor
