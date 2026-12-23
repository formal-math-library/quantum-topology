import Canon.BarNatan.Bracket
import Canon.BarNatan.PlanarComposition.Sanity
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.ReidemeisterTwo
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Tests for the Khovanov bracket

The signs of the crossings of the oriented kinks; the heights, edges, layers and edge signs of the
three-dimensional cube (the four edges `01⋆`, `10⋆`, `1⋆0`, `1⋆1` carry a minus sign and no other
edge does); the differentials of the formal complex of the constant cube on two coordinates
compose to zero; the chain objects of the bracket of the kink for both crossing signs, with the
loops of its smoothings, and general properties of the bracket: its relation to the formal complex
of the cube of cobordisms, the increasing order in which it lists the states of one degree, its
range of degrees and its independence of the auxiliary orders up to isomorphism; the cube of
cobordisms of a tangle diagram commutes, so that the bracket is the formal complex of the cube.

Regarded within `Kob`, the bracket is the formal complex of the cube of the classes of the edge
cobordisms, and it is invariant under the first two Reidemeister moves in their local form: the
bracket of a curl is homotopy equivalent to the bracket of a strand, and the bracket of two
strands of which one passes over the other and back is homotopy equivalent to the bracket of
two strands apart; and it does not depend on the code of the diagram.  Before the local relations
are imposed the bracket is not an invariant: the formal complex of a curl is not homotopy
equivalent, as a complex of formal combinations of cobordisms, to that of a strand, because the
cylinder over the loop of the curl cannot pass through a smoothing without loops.

The bracket of the left-handed trefoil, the knot whose cube of smoothings and cobordisms the
source draws, has one, three, three and one smoothings in the degrees `-3` to `0`, and its edges
carry the signs of the source's figure.  The bracket of a diagram without crossings is the
diagram itself in degree `0`; the bracket of the twist of two strands with two positive
crossings, the tangle of the source's Section 2.8, has one, two and one smoothings in the
degrees `0`, `1` and `2`.  The edge cobordisms of the cubes of the kink, the bigon and the
trefoil are computed in the tests of `Canon.BarNatan.PlanarComposition`.
-/

namespace BarNatan.BracketSanity

open CategoryTheory TangleDiagram

/-! ### The kink -/

/-- The directions of the strand of the kink: it enters at the end `0`, passes the crossing
from the dart `0` to the dart `2`, turns around, passes the crossing again from the dart `1` to
the dart `3`, and leaves at the end `1`. -/
def kinkStart : ArcEnd (Fin 1) (fun _ => 4) 2 → Bool
  | Sum.inl q => decide (q = 0)
  | Sum.inr ⟨_, p⟩ => decide (p = 2 ∨ p = 3)

/-- The kink, oriented from the end `0` to the end `1`. -/
def orientedKink (b : Bool) : OrientedTangleDiagram [true, false] :=
  { kink b with
    start := kinkStart
    start_pair := by revert b; decide +kernel
    start_opp := by revert b; decide
    start_outer := by revert b; decide
    left := Fin.elim0
    left_mem := fun l => l.elim0 }

/-- The crossing of the kink is positive when the first passage of the strand is over, and
negative otherwise. -/
theorem sign_orientedKink : ∀ b c, (orientedKink b).sign c = if b then -1 else 1 := by
  decide

/-- The number of negative crossings of the two kinks. -/
theorem numNegative_orientedKink : ∀ b, (orientedKink b).numNegative = if b then 1 else 0 := by
  decide

/-! ### The cube of states and its signs -/

/-- The vertex `101` of the three-dimensional cube has height two, the lowest vertex has height
zero and the highest vertex has height three. -/
theorem cubeHeight_values : cubeHeight ![true, false, true] = 2 ∧
    cubeHeight ![false, false, false] = 0 ∧ cubeHeight ![true, true, true] = 3 := by
  decide

/-- There is an edge from `010` to `011`. -/
theorem isCubeEdge_010_011 : IsCubeEdge ![false, true, false] ![false, true, true] := by decide

/-- Edges only go up: there is no edge from `011` to `010`. -/
theorem not_isCubeEdge_011_010 : ¬ IsCubeEdge ![false, true, true] ![false, true, false] := by
  decide

/-- There is no edge from `100` to `010`: a one is lost. -/
theorem not_isCubeEdge_100_010 : ¬ IsCubeEdge ![true, false, false] ![false, true, false] := by
  decide

/-- There is no edge from `000` to `011`: two coordinates change. -/
theorem not_isCubeEdge_000_011 : ¬ IsCubeEdge ![false, false, false] ![false, true, true] := by
  decide

/-- There is no edge from a vertex to itself. -/
theorem not_isCubeEdge_self (s : Fin 3 → Bool) : ¬ IsCubeEdge s s := by
  revert s
  decide

/-- The three-dimensional cube has twelve edges. -/
theorem card_edges_three :
    (Finset.univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) => IsCubeEdge p.1 p.2).card
      = 12 := by
  decide

/-- The edge `01⋆` of the three-dimensional cube, from `010` to `011`, carries a minus sign:
one coordinate equal to `1` precedes the changing one. -/
theorem cubeSign_01x :
    cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, true, false] ![false, true, true]
      = -1 := by decide

/-- The edge `11⋆`, from `110` to `111`, carries a plus sign: two ones precede the changing
coordinate. -/
theorem cubeSign_11x :
    cubeSign (inferInstance : LinearOrder (Fin 3)) ![true, true, false] ![true, true, true]
      = 1 := by decide

/-- The edge `⋆11`, from `011` to `111`, carries a plus sign: the ones after the changing
coordinate do not count. -/
theorem cubeSign_x11 :
    cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, true, true] ![true, true, true]
      = 1 := by decide

/-- On the three-dimensional cube with its coordinates in their usual order, the edges carrying
a minus sign are exactly `01⋆`, `10⋆`, `1⋆0` and `1⋆1`, as in the cube of the trefoil drawn in
the source. -/
theorem cubeSign_eq_neg_one_iff (s t : Fin 3 → Bool) (h : IsCubeEdge s t) :
    cubeSign (inferInstance : LinearOrder (Fin 3)) s t = -1 ↔
      (s, t) ∈ ({(![false, true, false], ![false, true, true]),
        (![true, false, false], ![true, false, true]),
        (![true, false, false], ![true, true, false]),
        (![true, false, true], ![true, true, true])} :
          Finset ((Fin 3 → Bool) × (Fin 3 → Bool))) := by
  revert s t
  decide

/-- Every square face of the three-dimensional cube carries an odd number of minus signs: the
products of the signs along the two paths around the face are opposite. -/
theorem cubeSign_face (s s₁ s₂ t : Fin 3 → Bool) (h₁ : IsCubeEdge s s₁) (h₁' : IsCubeEdge s₁ t)
    (h₂ : IsCubeEdge s s₂) (h₂' : IsCubeEdge s₂ t) (hne : s₁ ≠ s₂) :
    cubeSign (inferInstance : LinearOrder (Fin 3)) s s₁ *
        cubeSign (inferInstance : LinearOrder (Fin 3)) s₁ t =
      -(cubeSign (inferInstance : LinearOrder (Fin 3)) s s₂ *
        cubeSign (inferInstance : LinearOrder (Fin 3)) s₂ t) := by
  revert s s₁ s₂ t
  decide

/-- For the opposite order of the coordinates the sign of the edge `01⋆` becomes `+1` and that
of the edge `⋆10` becomes `-1`: the signs depend on the order. -/
theorem cubeSign_orderDual :
    cubeSign (inferInstance : LinearOrder (Fin 3)ᵒᵈ) ![false, true, false] ![false, true, true]
      = 1 ∧
    cubeSign (inferInstance : LinearOrder (Fin 3)ᵒᵈ) ![false, true, false] ![true, true, false]
      = -1 := by decide

/-- The layers of the three-dimensional cube, in degrees `0` to `3` without shift, have `1`,
`3`, `3` and `1` vertices. -/
theorem card_cubeLayer_three :
    (cubeLayer (Fin 3) 0 0).card = 1 ∧ (cubeLayer (Fin 3) 0 1).card = 3 ∧
      (cubeLayer (Fin 3) 0 2).card = 3 ∧ (cubeLayer (Fin 3) 0 3).card = 1 := by decide

/-- With the heights lowered by `2`, the lowest vertex of the three-dimensional cube sits in
degree `-2` and the highest in degree `1`, and there is no vertex in degree `2` or `-3`. -/
theorem cubeLayer_shift :
    cubeLayer (Fin 3) 2 (-2) = {![false, false, false]} ∧
      cubeLayer (Fin 3) 2 1 = {![true, true, true]} ∧
      cubeLayer (Fin 3) 2 2 = ∅ ∧ cubeLayer (Fin 3) 2 (-3) = ∅ := by decide

/-- The vertices listed in degree `j` are the vertices of height `j + shift`, each listed
once. -/
theorem cubeVertex_layer {ι : Type} [Fintype ι] [DecidableEq ι] (so : LinearOrder (ι → Bool))
    (shift j : ℤ) :
    (∀ a, (cubeHeight (cubeVertex so shift j a) : ℤ) = j + shift) ∧
      Function.Injective (cubeVertex (ι := ι) so shift j) ∧
      ∀ s : ι → Bool, (cubeHeight s : ℤ) = j + shift → ∃ a, cubeVertex so shift j a = s := by
  refine ⟨fun a => ?_, cubeVertex_injective so shift j, fun s hs => ?_⟩
  · have := cubeVertex_mem so shift j a
    simpa [cubeLayer] using this
  · let _ := so
    have hmem : s ∈ cubeLayer ι shift j := by simpa [cubeLayer] using hs
    have := (Finset.range_orderEmbOfFin (cubeLayer ι shift j) rfl).symm ▸ Finset.mem_coe.2 hmem
    exact this

/-- The formal complex of the constant cube on two coordinates, with the abelian group `ℤ` at
every vertex and its identity between any two vertices, is a complex: the two paths from the
vertex `00` to the vertex `11`, through `10` and through `01`, carry opposite signs, so that
the two differentials compose to zero.  (Without the signs the composite would be twice the
identity.) -/
theorem cubeD_comp_cubeD_const (lo : LinearOrder (Fin 2)) (so : LinearOrder (Fin 2 → Bool)) :
    cubeD (X := fun _ => ModuleCat.of ℤ ℤ) (fun _ _ => 𝟙 _) lo so 0 0 ≫
      cubeD (X := fun _ => ModuleCat.of ℤ ℤ) (fun _ _ => 𝟙 _) lo so 0 (0 + 1) = 0 :=
  cubeD_comp_cubeD _ (fun _ _ _ _ _ _ _ _ => rfl) lo so 0 0

/-! ### The bracket -/

/-- The bracket is the formal complex of the cube of cobordisms of the diagram, with the heights
lowered by the number of negative crossings. -/
theorem khovanovBracket_obj {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (khovanovBracket T lo so).obj =
      cubeComplex T.cubeFreeMap T.isCommCube_cubeFreeMap_of_isDrawable lo so T.numNegative :=
  khovanovBracket_obj_of_isCommCube T _ lo so

/-- The differential of the bracket from the degree `j` to the degree `j + 1` is the matrix of
the signed edge cobordisms from the states with `j + n₋` crossings smoothed by their
`1`-smoothing to the states with one more. -/
theorem khovanovBracket_d_eq {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ) :
    (khovanovBracket T lo so).obj.d j (j + 1) = cubeD T.cubeFreeMap lo so T.numNegative j :=
  CochainComplex.of_d _ _ _

/-- **The smoothings of one degree are listed in increasing order.** In every cube the vertices of
a layer are listed in increasing order for the chosen order of the vertices, and the chain object
of the bracket in degree `j` is the column of the smoothings in the states so listed. -/
theorem khovanovBracket_X_increasing :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (so : LinearOrder (ι → Bool)) (shift j : ℤ)
        {a b : Fin (cubeLayer ι shift j).card}, a < b →
          so.lt (cubeVertex so shift j a) (cubeVertex so shift j b)) ∧
      ∀ {s : List Bool} (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
        (so : LinearOrder T.State) (j : ℤ),
        (khovanovBracket T lo so).obj.X j =
          cubeObj (fun t => Cob3.freeOf (T.smoothing t)) so T.numNegative j := by
  refine ⟨fun {ι} _ _ so shift j a b h => ?_, fun _ _ _ _ => rfl⟩
  let f := @Finset.orderEmbOfFin _ so (cubeLayer ι shift j) _ rfl
  exact (so.lt_iff_le_not_ge _ _).2
    ⟨f.map_rel_iff.2 h.le, fun h' => h.not_ge (f.map_rel_iff.1 h')⟩

/-- **The edge `01⋆` of the source's cube.** In a cube of three crossings in their usual order
there is an edge from the state `010` to the state `011`, and it carries a minus sign: one
crossing with its `1`-smoothing comes before the crossing that changes.  The bracket is the
flattening of the cube of the diagram along such signed edges: its differentials are the
matrices of the signed edge cobordisms. -/
theorem khovanovBracket_edge_01x :
    IsCubeEdge ![false, true, false] ![false, true, true] ∧
      cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, true, false] ![false, true, true]
        = -1 ∧
      ∀ {s : List Bool} (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
        (so : LinearOrder T.State) (j : ℤ),
        (khovanovBracket T lo so).obj.d j (j + 1) = cubeD T.cubeFreeMap lo so T.numNegative j :=
  ⟨isCubeEdge_010_011, cubeSign_01x, fun T lo so j => khovanovBracket_d_eq T lo so j⟩

/-- **The signs make the flattening a complex.** The two differentials of the flattening of the
constant square, with the abelian group `ℤ` at every vertex and its identity along every edge,
compose to zero, because the two paths from `00` to `11` carry opposite signs; and the matrices
of the signed edge cobordisms of the cube of a tangle diagram compose to zero, because the
square faces of that cube commute. -/
theorem khovanovBracket_square_comp :
    (∀ (lo : LinearOrder (Fin 2)) (so : LinearOrder (Fin 2 → Bool)),
        cubeD (X := fun _ => ModuleCat.of ℤ ℤ) (fun _ _ => 𝟙 _) lo so 0 0 ≫
          cubeD (X := fun _ => ModuleCat.of ℤ ℤ) (fun _ _ => 𝟙 _) lo so 0 (0 + 1) = 0) ∧
      ∀ {s : List Bool} (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
        (so : LinearOrder T.State) (j : ℤ),
        cubeD T.cubeFreeMap lo so T.numNegative j ≫
          cubeD T.cubeFreeMap lo so T.numNegative (j + 1) = 0 :=
  ⟨cubeD_comp_cubeD_const,
    fun T lo so j => cubeD_comp_cubeD T.cubeFreeMap T.cubeFreeMap_comm lo so T.numNegative j⟩

/-- The number of summands of the chain object in degree `j` of the bracket of a diagram: the
number of states with `j + n₋` crossings smoothed by their `1`-smoothing. -/
theorem card_khovanovBracket_X {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ) :
    Fintype.card ((khovanovBracket T lo so).obj.X j).ι =
      (cubeLayer T.Crossing T.numNegative j).card :=
  Fintype.card_fin _

/-- The bracket of the negative kink has one summand in each of the degrees `-1` and `0`. -/
theorem card_khovanovBracket_negative_kink (lo : LinearOrder (orientedKink true).Crossing)
    (so : LinearOrder (orientedKink true).State) :
    Fintype.card ((khovanovBracket (orientedKink true) lo so).obj.X (-1)).ι = 1 ∧
      Fintype.card ((khovanovBracket (orientedKink true) lo so).obj.X 0).ι = 1 ∧
      Fintype.card ((khovanovBracket (orientedKink true) lo so).obj.X 1).ι = 0 := by
  rw [card_khovanovBracket_X, card_khovanovBracket_X, card_khovanovBracket_X]
  decide

/-- The bracket of the positive kink has one summand in each of the degrees `0` and `1`. -/
theorem card_khovanovBracket_positive_kink (lo : LinearOrder (orientedKink false).Crossing)
    (so : LinearOrder (orientedKink false).State) :
    Fintype.card ((khovanovBracket (orientedKink false) lo so).obj.X (-1)).ι = 0 ∧
      Fintype.card ((khovanovBracket (orientedKink false) lo so).obj.X 0).ι = 1 ∧
      Fintype.card ((khovanovBracket (orientedKink false) lo so).obj.X 1).ι = 1 := by
  rw [card_khovanovBracket_X, card_khovanovBracket_X, card_khovanovBracket_X]
  decide

/-- The differential of the bracket of a diagram is the matrix of the signed edge cobordisms:
its entry from a state to a state is the edge cobordism between them, with the sign of the edge,
as a formal combination of cobordisms, and zero if there is no edge. -/
theorem khovanovBracket_d {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ) :
    HEq ((khovanovBracket T lo so).obj.d j (j + 1))
      (fun (a : Fin (cubeLayer T.Crossing T.numNegative j).card)
          (b : Fin (cubeLayer T.Crossing T.numNegative (j + 1)).card) =>
        if IsCubeEdge (cubeVertex so T.numNegative j a) (cubeVertex so T.numNegative (j + 1) b)
        then cubeSign lo (cubeVertex so T.numNegative j a) (cubeVertex so T.numNegative (j + 1) b) •
          Cob3.freeMk (T.cubeCob (cubeVertex so T.numNegative j a)
            (cubeVertex so T.numNegative (j + 1) b))
        else 0) :=
  (congr_arg_heq (fun K : CochainComplex (Mat_ (Free ℤ (Cob3 s.length))) ℤ => K.d j (j + 1))
    (khovanovBracket_obj T lo so)).trans
    (heq_of_eq (cubeComplex_d T.cubeFreeMap _ lo so T.numNegative j))

/-- The chain objects of the bracket vanish below the degree `-n₋` and above the degree
`n - n₋ = n₊`, where `n` is the number of crossings. -/
theorem isZero_khovanovBracket_X {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ)
    (hj : j < -(T.numNegative : ℤ) ∨ (T.numCrossings : ℤ) - T.numNegative < j) :
    Limits.IsZero ((khovanovBracket T lo so).obj.X j) := by
  rw [khovanovBracket_obj T lo so]
  refine isZero_cubeComplex_X T.cubeFreeMap _ lo so T.numNegative j ?_
  rw [Fintype.card_fin]
  exact hj

/-- The bracket of a diagram does not depend, up to isomorphism of complexes, on the order of
the crossings and on the order in which the states are listed. -/
theorem nonempty_khovanovBracket_iso {s : List Bool} (T : OrientedTangleDiagram s)
    (lo lo' : LinearOrder T.Crossing) (so so' : LinearOrder T.State) :
    Nonempty ((khovanovBracket T lo so).obj ≅ (khovanovBracket T lo' so').obj) := by
  rw [khovanovBracket_obj T lo so, khovanovBracket_obj T lo' so']
  exact nonempty_cubeComplex_iso T.cubeFreeMap _ lo lo' so so' T.numNegative

/-- For every oriented tangle diagram the square faces of the cube of cobordisms commute, and
the bracket is the formal complex of that cube, whichever proof of this is used to form the
complex. -/
theorem khovanovBracket_obj_eq_cubeComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    IsCommCube T.cubeFreeMap ∧ ∀ h : IsCommCube T.cubeFreeMap,
      (khovanovBracket T lo so).obj = cubeComplex T.cubeFreeMap h lo so T.numNegative :=
  ⟨T.isCommCube_cubeFreeMap_of_isDrawable, fun h => khovanovBracket_obj_of_isCommCube T h lo so⟩

/-! ### The bracket within `Kob` -/

/-- Regarded within `Kob`, the bracket of the negative kink still has one summand in each of the
degrees `-1` and `0`, and none in the degree `1`. -/
theorem card_toKob_negative_kink (lo : LinearOrder (orientedKink true).Crossing)
    (so : LinearOrder (orientedKink true).State) :
    Fintype.card (((toKob 2).obj (khovanovBracket (orientedKink true) lo so)).obj.X (-1)).ι = 1 ∧
      Fintype.card (((toKob 2).obj (khovanovBracket (orientedKink true) lo so)).obj.X 0).ι = 1 ∧
      Fintype.card (((toKob 2).obj (khovanovBracket (orientedKink true) lo so)).obj.X 1).ι = 0 :=
  card_khovanovBracket_negative_kink lo so

/-- The bracket of a diagram whose cube commutes, regarded within `Kob`, is the formal complex
of the cube of the classes of the edge cobordisms modulo the local relations. -/
theorem toKob_obj_khovanovBracket_obj {s : List Bool} (T : OrientedTangleDiagram s)
    (h : IsCommCube T.cubeFreeMap)
    (h' : IsCommCube (X := fun u => Cob3l.of (T.smoothing u))
      fun u u' => Cob3l.homMk (T.cubeCob u u'))
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    ((toKob s.length).obj (khovanovBracket T lo so)).obj =
      cubeComplex (X := fun u => Cob3l.of (T.smoothing u))
        (fun u u' => Cob3l.homMk (T.cubeCob u u')) h' lo so T.numNegative :=
  (congrArg (fun K : Kom (Mat_ (Cob3l s.length)) => K.obj)
    (toKob_obj_khovanovBracket_of_isCommCube T h lo so)).trans
    (bracket_obj_of_isCommCube T h' lo so)

/-- The first Reidemeister move in its local form: the bracket of a curl, of either kind, is
homotopy equivalent within `Kob` to the bracket of any oriented diagram of a single strand with
the same ends. -/
theorem nonempty_homotopyEquiv_toKob_orientedKink (b : Bool)
    (L : OrientedTangleDiagram [true, false]) (hL : L.toTangleDiagram = strand)
    (lo : LinearOrder (orientedKink b).Crossing) (so : LinearOrder (orientedKink b).State)
    (lo' : LinearOrder L.Crossing) (so' : LinearOrder L.State) :
    Nonempty (HomotopyEquiv ((toKob 2).obj (khovanovBracket L lo' so')).obj
      ((toKob 2).obj (khovanovBracket (orientedKink b) lo so)).obj) := by
  have e1 : (toKob 2).obj (khovanovBracket L lo' so') = bracket L lo' so' :=
    toKob_obj_khovanovBracket_of_isCommCube L
      L.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable lo' so'
  have e2 : (toKob 2).obj (khovanovBracket (orientedKink b) lo so) =
      bracket (orientedKink b) lo so :=
    toKob_obj_khovanovBracket_of_isCommCube (orientedKink b)
      (orientedKink b).toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable lo so
  rw [e1, e2]
  exact nonempty_homotopyEquiv_bracket_kink b (orientedKink b) L rfl hL lo so lo' so'

/-! ### The kink before the local relations -/

/-- A cobordism from a smoothing with a loop to itself that passes through a smoothing without
loops is not the product cobordism: in the composite the cylinder over the loop would have to
pass through the middle smoothing, which has no loop. -/
theorem comp_ne_id_of_isEmpty_loop {k : ℕ} {O M : Smoothing k} [IsEmpty M.Loop] (l : O.Loop)
    (P : Cobordism O M) (Q : Cobordism M O) : P.comp Q ≠ Cobordism.id O := by
  intro h
  have hrel : ∀ x y, (P.comp Q).rel.r x y ↔ (Cobordism.id O).rel.r x y := by
    rw [h]
    exact fun _ _ => Iff.rfl
  have h1 : (P.glue Q).r (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr (Sum.inr l))) :=
    (hrel (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr l))).2 rfl
  have h2 : ∀ i, ¬ (P.glue Q).r (Sum.inr (Sum.inl l)) (Sum.inl i) := fun i hi =>
    nomatch ((hrel (Sum.inr (Sum.inl l)) (Sum.inl i)).1 hi : Cobordism.idLabel O _ = _)
  have step : ∀ x y : Cobordism.Mid O M O, P.glueAdj Q x y →
      ((P.glue Q).r (Sum.inr (Sum.inl l)) x ∧ ∃ l', x = Sum.inr (Sum.inl l')) →
      ((P.glue Q).r (Sum.inr (Sum.inl l)) y ∧ ∃ l', y = Sum.inr (Sum.inl l')) := by
    rintro x y hxy ⟨hx, l', rfl⟩
    have hy := (P.glue Q).trans hx (Relation.EqvGen.rel _ _ hxy)
    refine ⟨hy, ?_⟩
    rcases y with i | l'' | m | t
    · exact absurd hy (h2 i)
    · exact ⟨l'', rfl⟩
    · exact isEmptyElim m
    · rcases hxy with ⟨p, _, q, hq, _⟩ | ⟨p, hp, _⟩
      · exact absurd hq (by simp [Cobordism.asLow])
      · exact absurd hp (by simp [Cobordism.asUp])
  have symm : ∀ x y : Cobordism.Mid O M O, P.glueAdj Q x y → P.glueAdj Q y x := by
    rintro x y (⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩)
    · exact Or.inl ⟨q, hq, p, hp, P.rel.symm h⟩
    · exact Or.inr ⟨q, hq, p, hp, Q.rel.symm h⟩
  have key : ∀ x y, Relation.EqvGen (P.glueAdj Q) x y →
      (((P.glue Q).r (Sum.inr (Sum.inl l)) x ∧ ∃ l', x = Sum.inr (Sum.inl l')) ↔
      ((P.glue Q).r (Sum.inr (Sum.inl l)) y ∧ ∃ l', y = Sum.inr (Sum.inl l'))) := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact ⟨step x y h, step y x (symm x y h)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨-, l', hl'⟩ := (key _ _ h1).1 ⟨(P.glue Q).refl _, l, rfl⟩
  cases hl'

/-- The coefficient of the product cobordism in a formal combination of cobordisms from a
smoothing to itself. -/
noncomputable def idCoeff {k : ℕ} (O : Smoothing k) : (Cob3.freeOf O ⟶ Cob3.freeOf O) →+ ℤ :=
  Finsupp.applyAddHom (Cobordism.id O : Cobordism O O)

/-- The product cobordism has the coefficient one in the identity of a smoothing. -/
theorem idCoeff_id {k : ℕ} (O : Smoothing k) : idCoeff O (𝟙 (Cob3.freeOf O)) = 1 :=
  Finsupp.single_eq_same

/-- In a composite of formal combinations of cobordisms through a smoothing without loops, from
a smoothing with a loop to itself, the product cobordism has the coefficient zero. -/
theorem sum_single_comp_apply_id {k : ℕ} {O M : Smoothing k} [IsEmpty M.Loop] (l : O.Loop)
    (f : Cobordism O M →₀ ℤ) (g : Cobordism M O →₀ ℤ) :
    (f.sum fun P s => g.sum fun Q t => Finsupp.single (P.comp Q) (s * t)) (Cobordism.id O) =
      0 := by
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun P _ => ?_
  change (g.sum fun Q t => Finsupp.single (P.comp Q) (f P * t)) (Cobordism.id O) = 0
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun Q _ => ?_
  exact Finsupp.single_eq_of_ne (comp_ne_id_of_isEmpty_loop l P Q).symm

/-- In a composite of formal combinations of cobordisms through a smoothing without loops, from
a smoothing with a loop to itself, the product cobordism has the coefficient zero. -/
theorem idCoeff_comp_eq_zero {k : ℕ} {O M : Smoothing k} [IsEmpty M.Loop] (l : O.Loop)
    (f : Cob3.freeOf O ⟶ Cob3.freeOf M) (g : Cob3.freeOf M ⟶ Cob3.freeOf O) :
    idCoeff O (f ≫ g) = 0 :=
  sum_single_comp_apply_id (O := O) (M := M) l f g

/-- An entry on the diagonal of a composite of matrices of formal combinations of cobordisms
through a formal direct sum of smoothings without loops, at a smoothing with a loop: the product
cobordism has the coefficient zero. -/
theorem idCoeff_comp_apply_eq_zero {k : ℕ} {X Y : Mat_ (Free ℤ (Cob3 k))} (a : X.ι)
    (l : (Cob3.smoothing (X.X a)).Loop) (hY : ∀ b, IsEmpty (Cob3.smoothing (Y.X b)).Loop)
    (φ : X ⟶ Y) (ψ : Y ⟶ X) : idCoeff (Cob3.smoothing (X.X a)) ((φ ≫ ψ) a a) = 0 := by
  refine (map_sum (idCoeff (Cob3.smoothing (X.X a))) (fun b => φ a b ≫ ψ b a) Finset.univ).trans
    (Finset.sum_eq_zero fun b _ => ?_)
  have := hY b
  exact idCoeff_comp_eq_zero (M := Cob3.smoothing (Y.X b)) l (φ a b) (ψ b a)

/-- A complex of formal direct sums of smoothings that has in degree `0` a smoothing with a loop,
and in the degrees `-1` and `1` only smoothings without loops, is not homotopy equivalent to a
complex that has in degree `0` only smoothings without loops. -/
theorem false_of_homotopyEquiv_of_loop {k : ℕ} {S K : CochainComplex (Mat_ (Free ℤ (Cob3 k))) ℤ}
    (e : HomotopyEquiv S K) (a : (K.X 0).ι) (l : (Cob3.smoothing ((K.X 0).X a)).Loop)
    (hS : ∀ b, IsEmpty (Cob3.smoothing ((S.X 0).X b)).Loop)
    (h1 : ∀ b, IsEmpty (Cob3.smoothing ((K.X 1).X b)).Loop)
    (h2 : ∀ b, IsEmpty (Cob3.smoothing ((K.X (-1)).X b)).Loop) : False := by
  have h := e.homotopyInvHomId.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)] at h
  have h' : (e.inv.f 0 ≫ e.hom.f 0) a a = (K.d 0 1 ≫ e.homotopyInvHomId.hom 1 0) a a +
      (e.homotopyInvHomId.hom 0 (-1) ≫ K.d (-1) 0) a a + 𝟙 ((K.X 0).X a) := by
    have := congrFun (congrFun h a) a
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Mat_.add_apply,
      Mat_.id_apply_self] using this
  have h3 := congrArg (idCoeff (Cob3.smoothing ((K.X 0).X a))) h'
  have h4 := idCoeff_comp_apply_eq_zero a l hS (e.inv.f 0) (e.hom.f 0)
  have h5 := idCoeff_comp_apply_eq_zero a l h1 (K.d 0 1) (e.homotopyInvHomId.hom 1 0)
  have h6 := idCoeff_comp_apply_eq_zero a l h2 (e.homotopyInvHomId.hom 0 (-1)) (K.d (-1) 0)
  have h7 := idCoeff_id (Cob3.smoothing ((K.X 0).X a))
  have h8 := (h4.symm.trans h3).trans
    (((idCoeff (Cob3.smoothing ((K.X 0).X a))).map_add _ _).trans
      (congrArg₂ (· + ·) (((idCoeff (Cob3.smoothing ((K.X 0).X a))).map_add _ _).trans
        (congrArg₂ (· + ·) h5 h6)) h7))
  exact absurd h8 (by decide)

/-- A smoothing of a kink has a loop exactly in the state that the bracket places in degree
`0`: the state whose height is the number of negative crossings. -/
theorem card_loop_smoothing_orientedKink : ∀ (b : Bool) (s : (orientedKink b).State),
    Fintype.card ((orientedKink b).smoothing s).Loop =
      if cubeHeight s = (orientedKink b).numNegative then 1 else 0 := by
  decide +kernel

/-- The two smoothings of the crossing of a curl stand in the order `0`, `1` in its bracket: for
either kind of curl the smoothing in degree `0` has one loop, and the smoothing in the other
degree, which is `-1` for the negative curl and `1` for the positive one, has none. -/
theorem card_loop_khovanovBracket_orientedKink (b : Bool)
    (lo : LinearOrder (orientedKink b).Crossing) (so : LinearOrder (orientedKink b).State)
    (j : ℤ) (a : ((khovanovBracket (orientedKink b) lo so).obj.X j).ι) :
    Fintype.card
        (Cob3.smoothing (((khovanovBracket (orientedKink b) lo so).obj.X j).X a)).Loop =
      if j = 0 then 1 else 0 := by
  have hm := cubeVertex_mem so ((orientedKink b).numNegative : ℤ) j a
  refine (card_loop_smoothing_orientedKink b
    (cubeVertex so (orientedKink b).numNegative j a)).trans ?_
  simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  split_ifs <;> omega

/-- The smoothing of a diagram of a single strand has no loop. -/
theorem isEmpty_loop_smoothing_of_strand (L : OrientedTangleDiagram [true, false])
    (hL : L.toTangleDiagram = strand) (t : L.State) : IsEmpty (L.smoothing t).Loop := by
  obtain ⟨T, st, h1, h2, h3⟩ := L
  subst hL
  exact Fintype.card_eq_zero_iff.1
    ((by decide +kernel : ∀ t : strand.State, Fintype.card (strand.smoothing t).Loop = 0) t)

/-- Before the local relations are imposed the bracket is not an invariant of the tangle: the
formal complex of a curl, of either kind, is not homotopy equivalent, as a complex of formal
combinations of cobordisms, to the formal complex of any oriented diagram of a single strand
with the same ends.  Within `Kob` the two are homotopy equivalent, by
`nonempty_homotopyEquiv_toKob_orientedKink`. -/
theorem not_nonempty_homotopyEquiv_khovanovBracket_orientedKink (b : Bool)
    (L : OrientedTangleDiagram [true, false]) (hL : L.toTangleDiagram = strand)
    (lo : LinearOrder (orientedKink b).Crossing) (so : LinearOrder (orientedKink b).State)
    (lo' : LinearOrder L.Crossing) (so' : LinearOrder L.State) :
    ¬ Nonempty (HomotopyEquiv (khovanovBracket L lo' so').obj
      (khovanovBracket (orientedKink b) lo so).obj) := by
  rintro ⟨e⟩
  rw [khovanovBracket_obj L lo' so', khovanovBracket_obj (orientedKink b) lo so] at e
  have hK : ∀ (j : ℤ)
      (a : Fin (cubeLayer (orientedKink b).Crossing (orientedKink b).numNegative j).card),
      Fintype.card ((orientedKink b).smoothing
        (cubeVertex so (orientedKink b).numNegative j a)).Loop = if j = 0 then 1 else 0 := by
    intro j a
    have hm := cubeVertex_mem so ((orientedKink b).numNegative : ℤ) j a
    refine (card_loop_smoothing_orientedKink b
      (cubeVertex so (orientedKink b).numNegative j a)).trans ?_
    simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    split_ifs <;> omega
  have hcard : 0 < (cubeLayer (orientedKink b).Crossing (orientedKink b).numNegative 0).card := by
    cases b <;> decide
  have hl := hK 0 ⟨0, hcard⟩
  rw [if_pos rfl] at hl
  obtain ⟨l⟩ := Fintype.card_pos_iff.1 (hl ▸ Nat.one_pos)
  exact false_of_homotopyEquiv_of_loop e ⟨0, hcard⟩ l
    (fun a => isEmpty_loop_smoothing_of_strand L hL _)
    (fun a => Fintype.card_eq_zero_iff.1 ((hK 1 a).trans (if_neg (by decide))))
    (fun a => Fintype.card_eq_zero_iff.1 ((hK (-1) a).trans (if_neg (by decide))))

/-! ### The bigon -/

/-- The second Reidemeister move in its local form: the bracket of two strands of which one
passes over the other and back is homotopy equivalent within `Kob` to the bracket of two strands
apart, for all directions of the strands. -/
theorem nonempty_homotopyEquiv_toKob_orientedBigon {a b c d : Bool}
    (L L' : OrientedTangleDiagram [a, b, c, d]) (hL : L.toTangleDiagram = bigon)
    (hL' : L'.toTangleDiagram = parallel) (lo : LinearOrder L.Crossing)
    (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing) (so' : LinearOrder L'.State) :
    Nonempty (HomotopyEquiv ((toKob 4).obj (khovanovBracket L' lo' so')).obj
      ((toKob 4).obj (khovanovBracket L lo so)).obj) := by
  have e1 : (toKob 4).obj (khovanovBracket L lo so) = bracket L lo so :=
    toKob_obj_khovanovBracket L lo so
  have e2 : (toKob 4).obj (khovanovBracket L' lo' so') = bracket L' lo' so' :=
    toKob_obj_khovanovBracket L' lo' so'
  rw [e1, e2]
  exact nonempty_homotopyEquiv_bracket_bigon L L' hL hL' lo so lo' so'

/-! ### Independence of the code -/

/-- The bracket within `Kob` does not depend on the record of the diagram: two records that
differ by a renumbering of the crossings, rotations of the numbering of their darts and a
renumbering of the closed curves and of the regions have isomorphic brackets. -/
theorem nonempty_toKob_obj_iso_of_relabel {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : T.Iso T') (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty (((toKob s.length).obj (khovanovBracket T lo so)).obj ≅
      ((toKob s.length).obj (khovanovBracket T' lo' so')).obj) := by
  rw [toKob_obj_khovanovBracket T, toKob_obj_khovanovBracket T']
  exact nonempty_bracket_obj_iso_of_codeIso h.codeIso lo so lo' so'

/-! ### The left-handed trefoil -/

/-- The standard diagram of the left-handed trefoil, directed along its two strands: the closure
of three half twists of two strands that run downwards.  The strands leave each crossing at its
darts `0` and `1` and arrive at the next crossing at its darts `3` and `2`. -/
def trefoil : OrientedTangleDiagram [] where
  toTangleDiagram := PlanarCompositionSanity.trefoil
  start := Sum.elim (fun q => q.elim0) (fun y => ![true, true, false, false] y.2)
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The trefoil has three crossings, all of them negative. -/
theorem trefoil_values : trefoil.numCrossings = 3 ∧ trefoil.numNegative = 3 := by
  decide

/-- The bracket of the trefoil has one, three, three and one smoothings in the degrees `-3`,
`-2`, `-1` and `0`, and none in the degrees `-4` and `1`. -/
theorem card_khovanovBracket_trefoil (lo : LinearOrder trefoil.Crossing)
    (so : LinearOrder trefoil.State) :
    Fintype.card ((khovanovBracket trefoil lo so).obj.X (-4)).ι = 0 ∧
      Fintype.card ((khovanovBracket trefoil lo so).obj.X (-3)).ι = 1 ∧
      Fintype.card ((khovanovBracket trefoil lo so).obj.X (-2)).ι = 3 ∧
      Fintype.card ((khovanovBracket trefoil lo so).obj.X (-1)).ι = 3 ∧
      Fintype.card ((khovanovBracket trefoil lo so).obj.X 0).ι = 1 ∧
      Fintype.card ((khovanovBracket trefoil lo so).obj.X 1).ι = 0 := by
  simp only [card_khovanovBracket_X]
  decide +kernel

/-- The bracket of the trefoil is the formal complex of its cube of cobordisms, whose edges carry
the signs of the source: with the three crossings in their usual order, the edges with a minus
sign are exactly `01⋆`, `10⋆`, `1⋆0` and `1⋆1`. -/
theorem khovanovBracket_trefoil_signs (so : LinearOrder trefoil.State) :
    (khovanovBracket trefoil (inferInstance : LinearOrder (Fin 3)) so).obj =
        cubeComplex trefoil.cubeFreeMap trefoil.isCommCube_cubeFreeMap_of_isDrawable
          (inferInstance : LinearOrder (Fin 3)) so trefoil.numNegative ∧
      ∀ s t : Fin 3 → Bool, IsCubeEdge s t →
        (cubeSign (inferInstance : LinearOrder (Fin 3)) s t = -1 ↔
          (s, t) ∈ ({(![false, true, false], ![false, true, true]),
            (![true, false, false], ![true, false, true]),
            (![true, false, false], ![true, true, false]),
            (![true, false, true], ![true, true, true])} :
              Finset ((Fin 3 → Bool) × (Fin 3 → Bool)))) :=
  ⟨khovanovBracket_obj trefoil _ so, cubeSign_eq_neg_one_iff⟩

/-! ### A diagram without crossings, and the tangle with two positive crossings -/

/-- The bracket of a diagram without crossings is a one-step complex: one smoothing, the diagram
itself, in degree `0`, and nothing in the other degrees. -/
theorem card_khovanovBracket_of_numCrossings_eq_zero {s : List Bool}
    (T : OrientedTangleDiagram s) (h0 : T.numCrossings = 0) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (j : ℤ) :
    Fintype.card ((khovanovBracket T lo so).obj.X j).ι = if j = 0 then 1 else 0 := by
  rw [card_khovanovBracket_X T lo so]
  have : IsEmpty T.Crossing := by
    unfold TangleDiagram.Crossing
    rw [h0]
    infer_instance
  have hneg : T.numNegative = 0 := by
    unfold OrientedTangleDiagram.numNegative
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c
    exact (IsEmpty.false c).elim
  have hh : ∀ t : T.Crossing → Bool, cubeHeight t = 0 := by
    intro t
    unfold cubeHeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c
    exact (IsEmpty.false c).elim
  unfold cubeLayer
  rw [hneg]
  split_ifs with hj
  · subst hj
    rw [Finset.filter_true_of_mem (fun t _ => by rw [hh t]; rfl), Finset.card_univ]
    exact Fintype.card_unique
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ h
    rw [hh t] at h
    exact hj (by simpa using h.symm)

/-- Two strands across a disk with four ends that twist around each other: the arcs are those
of the diagram of the second move, the first strand joining the ends `0` and `3` and the second
the ends `1` and `2`, but the first strand passes over the second at one crossing and under it
at the other. -/
def twistCode : TangleDiagram 4 :=
  TangleDiagram.ofTable 4 2 ![4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3] ![false, false] 5
    ![0, 1, 2, 3, 3, 0, 1, 4, 3, 4, 1, 2] 3

/-- The twist with both strands directed away from the base point, the first from the end `0`
to the end `3` and the second from the end `1` to the end `2`: the tangle with two positive
crossings whose cube the source draws in its Section 2.8. -/
def twist : OrientedTangleDiagram [true, true, false, false] where
  toTangleDiagram := twistCode
  start := Sum.elim ![true, true, false, false]
    (fun y => ![![false, false, true, true], ![false, false, true, true]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The twist has two crossings, both of them positive. -/
theorem twist_values :
    twist.numCrossings = 2 ∧ twist.numPositive = 2 ∧ twist.numNegative = 0 := by
  decide

/-- The bracket of the twist, for which `(n₊, n₋) = (2, 0)`, has one, two and one smoothings in
the degrees `0`, `1` and `2`, and none in the degrees `-1` and `3`, as in the picture of
Section 2.8 of the source. -/
theorem card_khovanovBracket_twist (lo : LinearOrder twist.Crossing)
    (so : LinearOrder twist.State) :
    Fintype.card ((khovanovBracket twist lo so).obj.X (-1)).ι = 0 ∧
      Fintype.card ((khovanovBracket twist lo so).obj.X 0).ι = 1 ∧
      Fintype.card ((khovanovBracket twist lo so).obj.X 1).ι = 2 ∧
      Fintype.card ((khovanovBracket twist lo so).obj.X 2).ι = 1 ∧
      Fintype.card ((khovanovBracket twist lo so).obj.X 3).ι = 0 := by
  simp only [card_khovanovBracket_X]
  decide +kernel

end BarNatan.BracketSanity
