import Canon.BarNatan.FormalBracket
import Canon.BarNatan.Bracket.Sanity
import Canon.Lemmas.BarNatan.CubeReorder

/-!
# Tests for the formal Khovanov bracket

The chain objects of the formal bracket are the formal direct sums of the smoothings at the
vertices of one height, and its differentials are the matrices of the signed edge cobordisms;
the numbers of smoothings in each degree for the kinks of both signs, for the left-handed
trefoil, whose cube the source draws, for the twist of two strands with two positive crossings,
and for a diagram without crossings; the numbers of circles of the smoothings of the trefoil in
each degree and the signs of the edges of its cube; the range of degrees.

The formal bracket is isomorphic, as a complex, to `BarNatan.khovanovBracket` for every choice
of the auxiliary orders of that complex.  Regarded within `Kob` it is invariant under the first
Reidemeister move in its local form; before the local relations are imposed it is not: the
formal bracket of a curl is not homotopy equivalent to that of a strand.
-/

namespace BarNatan.FormalBracketSanity

open CategoryTheory TangleDiagram BracketSanity

/-! ### The chain objects and the differentials -/

/-- The chain object of the formal bracket in degree `r` is the formal direct sum, over the
vertices of the cube of height `r + n₋`, of the smoothings of the diagram at these vertices. -/
theorem formalBracket_X {s : List Bool} (T : OrientedTangleDiagram s) (r : ℤ) :
    (formalBracket T).obj.X r =
      (⟨{v : T.State // (cubeHeight v : ℤ) = r + T.numNegative},
        fun v => Cob3.freeOf (T.smoothing v.1)⟩ : Mat_ (Free ℤ (Cob3 s.length))) :=
  rfl

/-- The differential of the formal bracket is the matrix of the signed edge cobordisms: its
entry from a vertex `α` to a vertex `β` is the cobordism of the edge from `α` to `β`, as a
formal combination of cobordisms, multiplied by the sign of the edge, and zero if there is no
edge from `α` to `β`. -/
theorem formalBracket_d {s : List Bool} (T : OrientedTangleDiagram s) (r : ℤ)
    (α : {v : T.State // (cubeHeight v : ℤ) = r + T.numNegative})
    (β : {v : T.State // (cubeHeight v : ℤ) = r + 1 + T.numNegative}) :
    (formalBracket T).obj.d r (r + 1) α β =
      if IsCubeEdge α.1 β.1 then
        cubeSign (inferInstance : LinearOrder (Fin T.numCrossings)) α.1 β.1 •
          Cob3.freeMk (T.cubeCob α.1 β.1)
      else 0 :=
  rfl

/-- The sign of an edge of the cube of a diagram: the edge that changes the crossing `c` of the
vertex `α` from `0` to `1` carries the sign `(-1)^m`, where `m` is the number of crossings
before `c` at which `α` has `1`. -/
theorem cubeSign_update_crossing {s : List Bool} (T : OrientedTangleDiagram s) (α : T.State)
    (c : T.Crossing) (hc : α c = false) :
    cubeSign (inferInstance : LinearOrder (Fin T.numCrossings)) α (Function.update α c true) =
      (-1) ^ (Finset.univ.filter fun i => α i = true ∧ i < c).card :=
  cubeSign_update _ hc

/-- The number of summands of the chain object in degree `r` of the formal bracket: the number
of vertices of height `r + n₋`. -/
theorem card_formalBracket_X {s : List Bool} (T : OrientedTangleDiagram s) (r : ℤ) :
    Fintype.card ((formalBracket T).obj.X r).ι =
      (Finset.univ.filter fun v : T.State => (cubeHeight v : ℤ) = r + T.numNegative).card :=
  Fintype.card_subtype _

/-- The chain objects of the formal bracket vanish below the degree `-n₋` and above the degree
`n - n₋ = n₊`, where `n` is the number of crossings. -/
theorem isZero_formalBracket_X {s : List Bool} (T : OrientedTangleDiagram s) (r : ℤ)
    (hr : r < -(T.numNegative : ℤ) ∨ (T.numCrossings : ℤ) - T.numNegative < r) :
    Limits.IsZero ((formalBracket T).obj.X r) := by
  have : IsEmpty ((formalBracket T).obj.X r).ι :=
    ⟨fun v => by
      have h1 := cubeHeight_le v.1
      have h2 : (cubeHeight v.1 : ℤ) = r + T.numNegative := v.2
      rw [Fintype.card_fin] at h1
      omega⟩
  exact isZero_of_isEmpty _

/-- Two consecutive differentials of the formal bracket compose to zero. -/
theorem formalBracket_d_comp_d {s : List Bool} (T : OrientedTangleDiagram s) (r : ℤ) :
    (formalBracket T).obj.d r (r + 1) ≫ (formalBracket T).obj.d (r + 1) (r + 1 + 1) = 0 :=
  (formalBracket T).obj.d_comp_d _ _ _

/-! ### The kinks, the trefoil, the twist, and diagrams without crossings -/

/-- The formal bracket of the negative kink has one smoothing in each of the degrees `-1` and
`0`, and none in the degree `1`. -/
theorem card_formalBracket_negative_kink :
    Fintype.card ((formalBracket (orientedKink true)).obj.X (-1)).ι = 1 ∧
      Fintype.card ((formalBracket (orientedKink true)).obj.X 0).ι = 1 ∧
      Fintype.card ((formalBracket (orientedKink true)).obj.X 1).ι = 0 := by
  rw [card_formalBracket_X, card_formalBracket_X, card_formalBracket_X]
  decide

/-- The formal bracket of the positive kink has one smoothing in each of the degrees `0` and
`1`, and none in the degree `-1`. -/
theorem card_formalBracket_positive_kink :
    Fintype.card ((formalBracket (orientedKink false)).obj.X (-1)).ι = 0 ∧
      Fintype.card ((formalBracket (orientedKink false)).obj.X 0).ι = 1 ∧
      Fintype.card ((formalBracket (orientedKink false)).obj.X 1).ι = 1 := by
  rw [card_formalBracket_X, card_formalBracket_X, card_formalBracket_X]
  decide

/-- The formal bracket of the left-handed trefoil, with three negative crossings, has one,
three, three and one smoothings in the degrees `-3`, `-2`, `-1` and `0`, and none in the
degrees `-4` and `1`. -/
theorem card_formalBracket_trefoil :
    Fintype.card ((formalBracket trefoil).obj.X (-4)).ι = 0 ∧
      Fintype.card ((formalBracket trefoil).obj.X (-3)).ι = 1 ∧
      Fintype.card ((formalBracket trefoil).obj.X (-2)).ι = 3 ∧
      Fintype.card ((formalBracket trefoil).obj.X (-1)).ι = 3 ∧
      Fintype.card ((formalBracket trefoil).obj.X 0).ι = 1 ∧
      Fintype.card ((formalBracket trefoil).obj.X 1).ι = 0 := by
  simp only [card_formalBracket_X]
  decide +kernel

/-- The entries of the differentials of the formal bracket of the trefoil along the edges of its
cube are the edge cobordisms with the signs of the source's figure: each carries a sign `ε`,
which is `1` or `-1`, and the edges with a minus sign are exactly `01⋆`, `10⋆`, `1⋆0` and
`1⋆1`. -/
theorem formalBracket_trefoil_d (r : ℤ)
    (α : {v : trefoil.State // (cubeHeight v : ℤ) = r + trefoil.numNegative})
    (β : {v : trefoil.State // (cubeHeight v : ℤ) = r + 1 + trefoil.numNegative})
    (h : IsCubeEdge α.1 β.1) :
    ∃ ε : ℤ, (formalBracket trefoil).obj.d r (r + 1) α β =
        ε • Cob3.freeMk (trefoil.cubeCob α.1 β.1) ∧ (ε = 1 ∨ ε = -1) ∧
      (ε = -1 ↔ (α.1, β.1) ∈ ({(![false, true, false], ![false, true, true]),
            (![true, false, false], ![true, false, true]),
            (![true, false, false], ![true, true, false]),
            (![true, false, true], ![true, true, true])} :
              Finset ((Fin 3 → Bool) × (Fin 3 → Bool)))) := by
  refine ⟨cubeSign (inferInstance : LinearOrder (Fin 3)) α.1 β.1, ?_, ?_,
    cubeSign_eq_neg_one_iff α.1 β.1 h⟩
  · rw [formalBracket_d, if_pos h]
    rfl
  · unfold cubeSign
    exact neg_one_pow_eq_or ℤ _

/-- The smoothings in the formal bracket of the trefoil are those of the source's figure: the
smoothing in degree `-3` has three circles, the smoothings in degree `-2` two, those in degree
`-1` one, and the smoothing in degree `0` two. -/
theorem card_loop_formalBracket_trefoil (r : ℤ) (α : ((formalBracket trefoil).obj.X r).ι) :
    Fintype.card (Cob3.smoothing (((formalBracket trefoil).obj.X r).X α)).Loop =
      if r = 0 then 2 else (-r).toNat := by
  have h1 : Fintype.card (trefoil.smoothing α.1).Loop =
      if cubeHeight α.1 = 3 then 2 else 3 - cubeHeight α.1 :=
    (PlanarCompositionSanity.card_loop_smoothing_trefoil α.1).trans
      ((by decide : ∀ v : Fin 3 → Bool,
        (if ∀ c, v c = true then 2 else 3 - (Finset.univ.filter fun c => v c = true).card) =
          if cubeHeight v = 3 then 2 else 3 - cubeHeight v) α.1)
  have h2 : (cubeHeight α.1 : ℤ) = r + 3 := α.2
  have h3 : cubeHeight α.1 ≤ 3 := cubeHeight_le α.1
  refine h1.trans ?_
  split_ifs <;> omega

/-- The formal bracket of the twist of two strands, for which `(n₊, n₋) = (2, 0)`, has one, two
and one smoothings in the degrees `0`, `1` and `2`, and none in the degrees `-1` and `3`. -/
theorem card_formalBracket_twist :
    Fintype.card ((formalBracket twist).obj.X (-1)).ι = 0 ∧
      Fintype.card ((formalBracket twist).obj.X 0).ι = 1 ∧
      Fintype.card ((formalBracket twist).obj.X 1).ι = 2 ∧
      Fintype.card ((formalBracket twist).obj.X 2).ι = 1 ∧
      Fintype.card ((formalBracket twist).obj.X 3).ι = 0 := by
  simp only [card_formalBracket_X]
  decide +kernel

/-- An order of the vertices of the cube of a diagram, for the comparisons with the bracket in
which the smoothings are listed in a column. -/
noncomputable abbrev stateOrder {s : List Bool} (T : OrientedTangleDiagram s) :
    LinearOrder T.State :=
  LinearOrder.lift' (Fintype.equivFin T.State) (Equiv.injective _)

/-- The formal bracket of a diagram without crossings is a one-step complex: one smoothing, the
diagram itself, in degree `0`, and nothing in the other degrees. -/
theorem card_formalBracket_of_numCrossings_eq_zero {s : List Bool}
    (T : OrientedTangleDiagram s) (h0 : T.numCrossings = 0) (r : ℤ) :
    Fintype.card ((formalBracket T).obj.X r).ι = if r = 0 then 1 else 0 := by
  have h1 := card_khovanovBracket_of_numCrossings_eq_zero T h0 inferInstance (stateOrder T) r
  rw [card_khovanovBracket_X] at h1
  rw [card_formalBracket_X]
  exact h1

/-! ### The link with the bracket whose summands are listed in a column -/

/-- A vertex of a layer of the cube, as an index of the formal direct sum over that layer,
belongs to the layer. -/
theorem mem_cubeLayer {ι : Type} [Fintype ι] [DecidableEq ι] (shift r : ℤ)
    (α : {v : ι → Bool // (cubeHeight v : ℤ) = r + shift}) :
    α.1 ∈ cubeLayer ι shift r := by
  simp [cubeLayer, α.2]

/-- The isomorphism from the chain object of the formal bracket in degree `r`, a sum over the
vertices of a layer of the cube, to the formal direct sum in which these vertices are listed in
a column in increasing order for `so`: the matrix with an identity from each vertex to its place
in the column and zeros elsewhere. -/
noncomputable def bracketSumIso {s : List Bool} (T : OrientedTangleDiagram s)
    (so : LinearOrder T.State) (r : ℤ) :
    T.bracketSum r ≅ cubeObj (fun v => Cob3.freeOf (T.smoothing v)) so T.numNegative r where
  hom := fun α b => cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) α.1
    (cubeVertex so T.numNegative r b)
  inv := fun a β => cubeDelta (fun v => Cob3.freeOf (T.smoothing v))
    (cubeVertex so T.numNegative r a) β.1
  hom_inv_id := by
    classical
    ext α γ
    change ∑ b : Fin (cubeLayer T.Crossing T.numNegative r).card,
      cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) α.1 (cubeVertex so T.numNegative r b) ≫
        cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) (cubeVertex so T.numNegative r b) γ.1
      = _
    rw [sum_cubeVertex so T.numNegative r (fun s' =>
        cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) α.1 s' ≫
          cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) s' γ.1),
      sum_cubeDelta_comp _ (mem_cubeLayer _ r α)
        (fun s' => cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) s' γ.1),
      Mat_.id_apply]
    by_cases h : α = γ
    · subst h
      rw [cubeDelta_self, dif_pos rfl]
      rfl
    · rw [dif_neg h, cubeDelta_of_ne _ (fun h' => h (Subtype.ext h'))]
      rfl
  inv_hom_id := by
    ext a c
    change ∑ β : {v : T.State // (cubeHeight v : ℤ) = r + T.numNegative},
      cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) (cubeVertex so T.numNegative r a) β.1 ≫
        cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) β.1 (cubeVertex so T.numNegative r c)
      = _
    rw [← Finset.sum_subtype (cubeLayer T.Crossing T.numNegative r) (by simp [cubeLayer])
        (fun v => cubeDelta (fun v => Cob3.freeOf (T.smoothing v))
          (cubeVertex so T.numNegative r a) v ≫
          cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) v (cubeVertex so T.numNegative r c)),
      sum_cubeDelta_comp _ (cubeVertex_mem so T.numNegative r a)
        (fun s' => cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) s'
          (cubeVertex so T.numNegative r c))]
    exact cubeDelta_cubeVertex _ so T.numNegative r a c

/-- The isomorphisms `bracketSumIso` carry the matrix of the signed edge cobordisms between the
sums over the vertices to the matrix of the signed edge cobordisms between the columns. -/
theorem bracketSumIso_hom_comp_cubeD {s : List Bool} (T : OrientedTangleDiagram s)
    (so : LinearOrder T.State) (r : ℤ) :
    (bracketSumIso T so r).hom ≫ cubeD T.cubeFreeMap inferInstance so T.numNegative r =
      T.bracketMatrix r (r + 1) ≫ (bracketSumIso T so (r + 1)).hom := by
  ext α c
  change ∑ b : Fin (cubeLayer T.Crossing T.numNegative r).card,
      cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) α.1 (cubeVertex so T.numNegative r b) ≫
        cubeEdge T.cubeFreeMap inferInstance (cubeVertex so T.numNegative r b)
          (cubeVertex so T.numNegative (r + 1) c) =
    ∑ β : {v : T.State // (cubeHeight v : ℤ) = r + 1 + T.numNegative},
      cubeEdge T.cubeFreeMap inferInstance α.1 β.1 ≫
        cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) β.1
          (cubeVertex so T.numNegative (r + 1) c)
  rw [sum_cubeVertex so T.numNegative r (fun s' =>
      cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) α.1 s' ≫
        cubeEdge T.cubeFreeMap inferInstance s' (cubeVertex so T.numNegative (r + 1) c)),
    sum_cubeDelta_comp _ (mem_cubeLayer _ r α)
      (fun s' => cubeEdge T.cubeFreeMap inferInstance s' (cubeVertex so T.numNegative (r + 1) c)),
    ← Finset.sum_subtype (cubeLayer T.Crossing T.numNegative (r + 1)) (by simp [cubeLayer])
      (fun v => cubeEdge T.cubeFreeMap inferInstance α.1 v ≫
        cubeDelta (fun v => Cob3.freeOf (T.smoothing v)) v
          (cubeVertex so T.numNegative (r + 1) c)),
    sum_comp_cubeDelta _ (cubeVertex_mem so T.numNegative (r + 1) c)
      (fun s' => cubeEdge T.cubeFreeMap inferInstance α.1 s')]

/-- **Link with `BarNatan.khovanovBracket`.** The formal bracket is isomorphic, as a complex, to
the bracket in which the smoothings of each degree are listed in a column, for the usual order
of the crossings and every order `so` of the vertices: in each degree the isomorphism matches
every vertex with its place in the column. -/
theorem nonempty_formalBracket_iso_khovanovBracket_of_le {s : List Bool}
    (T : OrientedTangleDiagram s) (so : LinearOrder T.State) :
    Nonempty ((formalBracket T).obj ≅
      (khovanovBracket T (inferInstance : LinearOrder T.Crossing) so).obj) := by
  rw [khovanovBracket_obj T _ so]
  exact ⟨HomologicalComplex.Hom.isoOfComponents (fun r => bracketSumIso T so r) (by
    rintro i j (rfl : i + 1 = j)
    rw [cubeComplex_d]
    exact bracketSumIso_hom_comp_cubeD T so i)⟩

/-- The formal bracket is isomorphic, as a complex, to `BarNatan.khovanovBracket` for every
choice of the two auxiliary orders of that complex. -/
theorem nonempty_formalBracket_iso_khovanovBracket {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty ((formalBracket T).obj ≅ (khovanovBracket T lo so).obj) := by
  obtain ⟨i⟩ := nonempty_formalBracket_iso_khovanovBracket_of_le T so
  obtain ⟨j⟩ := nonempty_khovanovBracket_iso T
    (Fin.instLinearOrder : LinearOrder (Fin T.numCrossings)) lo so so
  exact ⟨i ≪≫ j⟩

/-! ### Reidemeister one, before and after the local relations -/

/-- Failing example: before the local relations are imposed the formal bracket is not an
invariant of the tangle.  The formal bracket of a curl, of either kind, is not homotopy
equivalent, as a complex of formal combinations of cobordisms, to the formal bracket of any
oriented diagram of a single strand with the same ends. -/
theorem not_nonempty_homotopyEquiv_formalBracket_orientedKink (b : Bool)
    (L : OrientedTangleDiagram [true, false]) (hL : L.toTangleDiagram = strand) :
    ¬ Nonempty (HomotopyEquiv (formalBracket L).obj (formalBracket (orientedKink b)).obj) := by
  rintro ⟨e⟩
  obtain ⟨i⟩ := nonempty_formalBracket_iso_khovanovBracket L inferInstance (stateOrder L)
  obtain ⟨j⟩ := nonempty_formalBracket_iso_khovanovBracket (orientedKink b) inferInstance
    (stateOrder (orientedKink b))
  exact not_nonempty_homotopyEquiv_khovanovBracket_orientedKink b L hL inferInstance
    (stateOrder (orientedKink b)) inferInstance (stateOrder L)
    ⟨(HomotopyEquiv.ofIso i.symm).trans (e.trans (HomotopyEquiv.ofIso j))⟩

/-- The first Reidemeister move in its local form: regarded within `Kob`, the formal bracket of
a curl, of either kind, is homotopy equivalent to the formal bracket of any oriented diagram of
a single strand with the same ends. -/
theorem nonempty_homotopyEquiv_toKob_formalBracket_orientedKink (b : Bool)
    (L : OrientedTangleDiagram [true, false]) (hL : L.toTangleDiagram = strand) :
    Nonempty (HomotopyEquiv ((toKob 2).obj (formalBracket L)).obj
      ((toKob 2).obj (formalBracket (orientedKink b))).obj) := by
  obtain ⟨i⟩ := nonempty_formalBracket_iso_khovanovBracket L inferInstance (stateOrder L)
  obtain ⟨j⟩ := nonempty_formalBracket_iso_khovanovBracket (orientedKink b) inferInstance
    (stateOrder (orientedKink b))
  obtain ⟨e⟩ := nonempty_homotopyEquiv_toKob_orientedKink b L hL inferInstance
    (stateOrder (orientedKink b)) inferInstance (stateOrder L)
  have i' := (finiteLength (Mat_ (Cob3l 2))).ι.mapIso
    ((toKob 2).mapIso ((finiteLength (Mat_ (Free ℤ (Cob3 2)))).isoMk i))
  have j' := (finiteLength (Mat_ (Cob3l 2))).ι.mapIso
    ((toKob 2).mapIso ((finiteLength (Mat_ (Free ℤ (Cob3 2)))).isoMk j))
  exact ⟨(HomotopyEquiv.ofIso i').trans (e.trans (HomotopyEquiv.ofIso j'.symm))⟩

end BarNatan.FormalBracketSanity
