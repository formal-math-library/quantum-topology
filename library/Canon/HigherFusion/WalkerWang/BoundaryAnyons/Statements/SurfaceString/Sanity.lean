/-
Tests for strings on the surface of a cellulated three-manifold.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SurfaceString
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.ClosedString
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.FluxMeasurement
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.OpenStringValues
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.PieceGenus
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.ThetaStrings
import Canon.Models.FurtherNotions.WalkerWangBoundary.EndCharge
import Canon.Models.FurtherNotions.WalkerWangBoundary.LongString
import Canon.Models.FurtherNotions.WalkerWangBoundary.SolidTorusString

/-!
# Tests for strings on the surface

* On a solid torus strings run along the surface, and some closed ones do not separate it.
* On a closed manifold every closed string separates the surface on which it lies.
* The operators of closed strings are those of the plaquette operators and multiply by the fusion
  rules. An open string of the toric code flips the labels along its path, and one of the semions
  has a phase as well, which tells over from under.
* A ring round the end of a semion string reads the charge that the string leaves there.
* On a boundary torus closed strings toggle between the ground states and measure their flux.
-/

namespace FurtherNotions.WalkerWang.SurfaceStringTest

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 2000

open CombinatorialMapB CombinatorialMapB.ThetaSphere FusionTheory LatticeConjectures
  LatticeConjectures.SignModel SolidTorus

universe u

section SolidTorus

/-- On the solid torus with six hexagons on its boundary and a meridian disc a string runs along the
surface between two vertices that no two-cell passes both. -/
theorem exists_openString : ∃ C : SurfaceString (ofSystem discs),
    C.source ≠ C.target ∧ Disjoint C.sourceCells C.targetCells :=
  ⟨openString, by decide, disjoint_openString⟩

/-- On the same solid torus a curve once round the torus does not separate its surface, and a circle
round a hexagon does. -/
theorem exists_isNonseparating : ∃ C C' : SurfaceString (ofSystem discs),
    C.IsNonseparating ∧ C'.stop = C'.curves.start none ∧ ¬ C'.IsNonseparating :=
  ⟨closedString false, closedString true, (isNonseparating_closedString false).2 rfl, rfl,
    fun h => Bool.noConfusion ((isNonseparating_closedString true).1 h)⟩

/-- The ends can be as far apart as one likes: for each `l ≠ 0` there is a solid torus with a string
whose ends are more than `l` edges apart and on no common two-cell. -/
theorem exists_long_openString {l : ℕ} (hl : l ≠ 0) :
    ∃ C : SurfaceString (ofSystem (LongTorus.discs (2 * l))),
      Disjoint C.sourceCells C.targetCells ∧
        ∀ γ, (LongTorus.hexagons (2 * l)).IsPath γ C.source C.target → l < γ.length :=
  ⟨LongTorus.openString l, LongTorus.disjoint_openString hl, fun _ =>
    LongTorus.lt_length_of_isPath⟩

end SolidTorus

section Path

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P}

/-- The curve of a string passes each vertex at most once. -/
theorem eq_of_vert_eq (C : SurfaceString L) {x y : Γ.SidePoint C.curves.mid C.curves.corner}
    (hx : x ∈ C.curves.loop none) (hy : y ∈ C.curves.loop none) (hx0 : x.2.1 = false)
    (hy0 : y.2.1 = false) (h : Γ.vert x.1 = Γ.vert y.1) : x = y :=
  C.system.eq_of_vert_eq C.curves.trivalent hx hy hx0 hy0 h

/-- An open string passes neither its source nor its target. -/
theorem notMem_vertices (C : SurfaceString L) (hC : C.stop ≠ C.curves.start none) :
    C.source ∉ C.vertices ∧ C.target ∉ C.vertices := by
  obtain ⟨m, hm0, hm, h⟩ := C.exists_entryPoint_eq_stop hC
  rw [SurfaceString.vertices_eq hC hm h, C.source_eq, C.target_eq, ← h]
  exact ⟨vert_flip_start_notMem hm, vert_entryPoint_notMem hm⟩

/-- The other curves of a string pass the vertices of the two-cells. -/
theorem plaquetteVertices_some (C : SurfaceString L) (p : P) :
    C.curves.plaquetteVertices (some p) = L.plaquetteVertices p := by
  obtain ⟨f, hchord, hjoin, hstart⟩ := C.isSubsystem
  exact plaquetteVertices_subsystem hchord hjoin hstart p

/-- On a closed manifold every closed string separates the surface on which it lies. -/
theorem not_isNonseparating [Finite V] [Fintype E] [Finite P] (hL : L.IsCellulation)
    (C : SurfaceString L) : ¬ C.IsNonseparating := by
  rintro ⟨-, h⟩
  have := Fintype.ofFinite (Quot C.curves.AreAdjacent)
  have h1 := card_add_sum_pieceGenus C.curves
  have h2 := hL.2
  rw [h, Finite.card_option] at h1
  omega

end Path

section Op

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P} (C : SurfaceString L)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- A closed string is laid as the plaquette operators lay theirs. -/
theorem op_eq_loopOp (hC : C.stop = C.curves.start none) (s : M) :
    C.op T B b s = C.curves.loopOp T B b none s :=
  C.op_eq_loopOp T B b hC s

/-- Closed strings multiply by the fusion rules. -/
theorem op_mul_op (hC : C.stop = C.curves.start none) (s t : M) :
    C.op T B b s * C.op T B b t = ∑ u, (Fintype.card (T.V s t u) : ℂ) • C.op T B b u :=
  C.op_mul_op T B b hC s t

open scoped Classical in
/-- The string with the unit label, open or closed, is the projection onto the configurations that
are admissible at the vertices it passes. -/
theorem op_one : C.op T B b T.one = Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c : (x : E ⊕ V) → T.SiteBasis Γ x =>
      if ∀ v ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c v then (1 : ℂ) else 0) :=
  C.op_one T B b

/-- A string commutes with the terms of the two-cells that pass neither of its ends, as it threads
none of them. -/
theorem commute_op_plaquetteOp (s : M) {p : P} (hs : p ∉ C.sourceCells) (ht : p ∉ C.targetCells) :
    Commute (C.op T B b s) (L.plaquetteOp T B b p) :=
  C.commute_op_plaquetteOp T B b s hs ht

section Torus

variable [Fintype P]

/-- On a boundary torus the strings along a closed curve that does not separate it toggle between
ground states `e t`, as anyons fuse. -/
theorem exists_toggled_basis (hB : B.IsNondegenerate) (hL : IsBoundedCellulation L 1)
    (hC : C.IsNonseparating) : ∃ e : OrthonormalBasis M ℂ (L.groundSpace T B b), ∀ s t,
      C.op T B b s (e t) = ∑ u, (Fintype.card (T.V s t u) : ℂ) • (e u).1 :=
  C.exists_orthonormalBasis_fusion B b hB hL hC

/-- The same strings measure the flux of other ground states `f x`, by the S-matrix. -/
theorem exists_measured_basis (hB : B.IsNondegenerate) (hL : IsBoundedCellulation L 1)
    (hC : C.IsNonseparating) : ∃ f : OrthonormalBasis M ℂ (L.groundSpace T B b), ∀ t x,
      C.op T B b t (f x) = (HigherFusion.WalkerWang.normalizedSMatrix B x t /
        HigherFusion.WalkerWang.normalizedSMatrix B x T.one) • (f x).1 :=
  C.exists_orthonormalBasis_flux B b hB hL hC

end Torus

/-- **The toric code.** An open string with the label `s` multiplies the labels of the edges along
its path by `s`, those at its two ends included, and changes nothing else. -/
theorem exists_op_toric {D V E F P : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
    (C : SurfaceString L) (hC : C.stop ≠ C.curves.start none)
    (b : {dir : E → D // Γ.IsBranching dir}) (s : ℤˣ)
    {c : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x}
    (hc : ∀ v ∈ C.vertices, (signTheory false).IsAdmissibleAt Γ b.1 c v) :
    ∃ c' : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x,
      (∀ d, (signTheory false).dartLabel Γ c' d =
        if ∃ x ∈ C.stop :: C.points, x.2.1 = false ∧ Γ.edge x.1 = Γ.edge d then
          s * (signTheory false).dartLabel Γ c d else (signTheory false).dartLabel Γ c d) ∧
      C.op (signTheory false) (signBraiding false) b s (EuclideanSpace.single c 1) =
        EuclideanSpace.single c' 1 := by
  obtain ⟨c', z, -, hz, h, h'⟩ := C.exists_op_single false hC b s hc
  exact ⟨c', h, by rw [h', hz rfl, one_smul]⟩

end Op

section Theta

/-- A string over the edges `1` and `0` of the theta graph, which here has no two-cell: either the
part of it at the vertex `0`, over the leg `2` or under it, or all of the closed curve. -/
def thetaString (top closed : Bool) : SurfaceString bareTheta where
  curves := thetaCurve top
  stop := bif closed then (thetaCurve top).start none else
    (thetaCurve top).next ((thetaCurve top).start none)
  source := 1
  target := bif closed then 0 else 1
  sourceCells := ∅
  targetCells := ∅
  isSubsystem := ⟨fun _ _ _ => OrderEmbedding.ofIsEmpty, isEmptyElim, isEmptyElim, isEmptyElim⟩
  once q x hx y hy _ _ h := by
    rcases q with _ | q
    · exact once_thetaCurve top hx hy h
    · exact q.elim
  stop_mem := by
    rw [loop_thetaCurve]
    cases closed
    exacts [List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), List.mem_cons_self]
  stop_mid := by revert top closed; decide
  source_eq := by revert top; decide
  target_eq := by revert top closed; decide
  mem_sourceCells := isEmptyElim
  mem_targetCells := isEmptyElim

/-- The points of a string on the theta graph. -/
theorem points_thetaString (top closed : Bool) : (thetaString top closed).points =
    bif closed then (thetaCurve top).loop none else [(thetaCurve top).start none] :=
  takeWhile_thetaCurve top closed

/-- The part passes the vertex `0`, and the closed curve passes both vertices. -/
theorem vertices_thetaString (top closed : Bool) :
    (thetaString top closed).vertices = bif closed then Finset.univ else {0} := by
  rw [SurfaceString.vertices, points_thetaString, loop_thetaCurve]
  revert top closed
  decide

/-- The closed curve does not separate the surface of genus two. Its part is no closed curve. -/
theorem isNonseparating_thetaString (top closed : Bool) :
    (thetaString top closed).IsNonseparating ↔ closed = true := by
  refine (and_iff_left ?_).trans ?_
  · exact (natCard_pieces_thetaCurve top).trans natCard_pieces_bareTheta.symm
  · revert top closed
    decide

/-- **The phases of the semions.** The string flips the labels of the edges `0` and `1`. If the leg
`2` has the label `-1`, then a string over it has the phase `i` and one under it the phase `-i`. -/
theorem op_thetaString (top : Bool) (k₀ k₁ : ℤˣ) :
    (thetaString top false).op (signTheory true) (signBraiding true) thetaAlong (-1)
        (EuclideanSpace.single (signConfig true ![k₀, k₁, k₀ * k₁]) 1) =
      (if k₀ * k₁ = 1 then 1 else bif top then Complex.I else -Complex.I) •
        EuclideanSpace.single (signConfig true ![-k₀, -k₁, k₀ * k₁]) 1 := by
  have hstop : (thetaString top false).stop ≠ (thetaString top false).curves.start none := by
    revert top
    decide
  have hedge : ∀ e : Fin 3, (∃ x ∈ (thetaString top false).stop :: (thetaString top false).points,
      x.2.1 = false ∧ thetaSphere.edge x.1 = thetaSphere.edge (thetaAlong.1 e)) ↔ e ≠ 2 := by
    rw [points_thetaString]
    revert top
    decide
  -- the labels of the image
  obtain ⟨c', z, -, -, hlab, h⟩ := SurfaceString.exists_op_single true (thetaString top false) hstop
    thetaAlong (-1) (c := signConfig true ![k₀, k₁, k₀ * k₁]) (by
      rw [vertices_thetaString]
      revert k₀ k₁
      decide)
  obtain ⟨l, rfl⟩ := exists_eq_signConfig true c'
  have hl : ∀ (k : Fin 3 → ℤˣ) e, (signTheory true).dartLabel thetaSphere (signConfig true k)
      (thetaAlong.1 e) = k e := fun k e => congrArg k (thetaAlong.2.1 e)
  obtain rfl : l = ![-k₀, -k₁, k₀ * k₁] := funext fun e => by
    have he := (hlab (thetaAlong.1 e)).trans (if_congr (hedge e) rfl rfl)
    rw [hl, hl] at he
    rw [he]
    clear hlab he h hedge hl
    revert e k₀ k₁
    decide
  -- its phase
  have hz := congrArg (fun v => v.ofLp (signConfig true ![-k₀, -k₁, k₀ * k₁])) h
  rw [SurfaceString.op, FusionTheory.WalkerWangTest.toEuclideanCLM_single] at hz
  simp only [Matrix.of_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    mul_one] at hz
  have hs : ((thetaString top false).points.flatMap fun x =>
        (thetaString top false).curves.chordSteps thetaAlong x
          ((thetaString top false).curves.chord x)).map
      ((thetaString top false).stepMatrix (signTheory true) (signBraiding true) thetaAlong (-1)) =
      [Sum.inl 1, Sum.inr (2, top, true), Sum.inl 2].map
        (stringStep thetaAlong true (-1) (thetaString top false).vertices) := by
    rw [points_thetaString]
    exact congrArg (List.map _) ((List.flatMap_singleton ..).trans (chordSteps_thetaCurve top))
  rw [h, ← hz]
  refine congrArg (· • _) ((if_pos ⟨fun e he => ?_, fun _ _ => rfl⟩).trans
    ((congrArg (fun l : List (Matrix _ _ ℂ) => stateSum thetaAlong true _ _ _ _ l.reverse.prod)
      hs).trans (stateSum_thetaCurve top k₀ k₁ (vertices_thetaString top false) hstop)))
  by_cases h2 : e = 2
  · subst h2
    rfl
  · obtain ⟨x, hx, hx0, hxe⟩ := (hedge e).2 h2
    exact absurd (hxe.trans (thetaAlong.2.1 e)) (he x hx hx0)

end Theta

section Charge

open CubeBall

/-- **The charge at the end of a semion string.** A ring on the surface of a ball has the value `1`
in a ground state, and `-1` after an open string out of the ring has left a semion inside it. -/
theorem ring_op_arc {Ω : EuclideanSpace ℂ ((x : Fin 12 ⊕ Fin 8) →
    (signTheory true).SiteBasis cube x)}
    (hΩ : Ω ∈ (ofSystem squares).groundSpace (signTheory true) (signBraiding true) along)
    (h0 : Ω ≠ 0) :
    let R := ring.op (signTheory true) (signBraiding true) along (-1)
    let Φ := arc.op (signTheory true) (signBraiding true) along (-1) Ω
    Φ ≠ 0 ∧ R Ω = Ω ∧ R Φ = -Φ :=
  ring_semion hΩ h0

end Charge

end FurtherNotions.WalkerWang.SurfaceStringTest
