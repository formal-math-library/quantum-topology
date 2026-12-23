import Canon.BarNatan.ResolutionCube
import Canon.BarNatan.EdgeCobordism.Sanity
import Canon.BarNatan.Bracket.Sanity

/-!
# Tests for the cube of resolutions of a tangle diagram

The edges of the cube: the tail and the head of an edge differ exactly at its `⋆`; they are
joined by an edge of the cube over which the Khovanov bracket is built, and an edge is
determined by its tail and its head.  The edges carry the signs of that cube: in dimension
three the minus signs are on `01⋆`, `10⋆`, `1⋆0` and `1⋆1`, and around every square face of a
cube of any dimension the number of minus signs is odd.

The cube of a tangle diagram: the cobordism along an edge is the cobordism of the edge of
`BarNatan.TangleDiagram.edgeCob`; for every diagram and every edge it has no closed components
and degree `-1`, the degree of one saddle.  For an oriented tangle diagram the smoothings and the
cobordisms are those of `BarNatan.OrientedTangleDiagram.resolutionCube`.  The cubes of the two
kinks, of the bigon and of the left-handed trefoil are worked out: the arcs and the numbers of
circles of their smoothings, and the shape of the cobordisms along some of their edges.  The
edges go upwards only, the cobordism along an edge is not a product, and the smoothings at the
two ends of the edge of the cube of a kink are different.
-/

namespace BarNatan

namespace TangleCubeSanity

open TangleDiagram PlanarCompositionSanity EdgeCobordismSanity

/-! ### The edges of the cube -/

/-- The tail and the head of the edge `1⋆0` are the vertices `100` and `110`. -/
theorem initial_terminal_1x0 :
    CubeEdge.initial ⟨![some true, none, some false], by decide⟩ = ![true, false, false] ∧
      CubeEdge.terminal ⟨![some true, none, some false], by decide⟩ = ![true, true, false] := by
  decide

/-- At the coordinate of its `⋆` the tail of an edge has `0` and its head has `1`. -/
theorem initial_terminal_of_eq_none {n : ℕ} (e : CubeEdge n) {j : Fin n}
    (h : e.label j = none) : e.initial j = false ∧ e.terminal j = true := by
  simp [CubeEdge.initial, CubeEdge.terminal, h]

/-- At a coordinate where an edge has `0` or `1`, its tail and its head have the same. -/
theorem initial_terminal_of_eq_some {n : ℕ} (e : CubeEdge n) {i : Fin n} {b : Bool}
    (h : e.label i = some b) : e.initial i = b ∧ e.terminal i = b := by
  simp [CubeEdge.initial, CubeEdge.terminal, h]

/-- The tail and the head of an edge are joined by an edge of the cube in the sense of the cube
of the Khovanov bracket: the head is the tail with one coordinate changed from `0` to `1`. -/
theorem isCubeEdge_initial_terminal {n : ℕ} (e : CubeEdge n) :
    IsCubeEdge e.initial e.terminal := by
  obtain ⟨j, hj, huniq⟩ := e.isEdgeLabel
  have hhead : e.terminal = Function.update e.initial j true := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [CubeEdge.terminal, hj]
    · rw [Function.update_of_ne hi]
      cases h : e.label i with
      | none => exact absurd (huniq i h) hi
      | some b => simp [CubeEdge.initial, CubeEdge.terminal, h]
  rw [hhead]
  exact isCubeEdge_update (initial_terminal_of_eq_none e hj).1

/-- An edge is determined by its tail and its head. -/
theorem eq_of_initial_eq_of_terminal_eq {n : ℕ} {e e' : CubeEdge n}
    (ht : e.initial = e'.initial) (hh : e.terminal = e'.terminal) : e = e' := by
  refine Subtype.ext (funext fun i => ?_)
  have h1 := congrFun ht i
  have h2 := congrFun hh i
  simp only [CubeEdge.initial, CubeEdge.terminal, CubeEdge.label] at h1 h2
  cases h : e.1 i <;> cases h' : e'.1 i <;> simp_all

/-- The edges go upwards only: no edge has the vertex `1` as its tail and the vertex `0` as its
head. -/
theorem not_exists_initial_terminal :
    ¬ ∃ e : CubeEdge 1, e.initial = ![true] ∧ e.terminal = ![false] := by
  rintro ⟨e, h0, h1⟩
  obtain ⟨-, h⟩ := isCubeEdge_initial_terminal e
  rw [h0, h1] at h
  revert h
  decide

/-! ### The signs of the edges -/

/-- The cube of resolutions of the bigon, a tangle diagram with two crossings, is a square with
the edges `⋆0`, `⋆1`, `0⋆` and `1⋆`.  Its only edge with a minus sign is `1⋆`: the edge `⋆1`
carries a plus sign, because its `1` comes after the `⋆`. -/
theorem resolutionCube_bigon_sign : ∀ (ξ : Fin 2 → Option Bool) (h : IsEdgeLabel ξ),
    TangleDiagram.bigon.resolutionCube.2.2 ⟨ξ, h⟩ = -1 ↔ ξ = ![some true, none] := by
  decide

/-- The sign of an edge is the sign that the cube of the Khovanov bracket, with the coordinates
in their usual order, gives to the edge from its tail to its head. -/
theorem sign_eq_cubeSign {n : ℕ} (e : CubeEdge n) :
    e.sign = cubeSign (inferInstance : LinearOrder (Fin n)) e.initial e.terminal := by
  unfold CubeEdge.sign cubeSign
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have key : ∀ o : Option Bool, (o = some true ↔ o.getD false = true) ∧
      (o = none ↔ o.getD false = false ∧ o.getD true = true) := by decide
  exact and_congr (key _).1 (exists_congr fun c => and_congr Iff.rfl (key _).2)

/-- The edge `01⋆` carries a minus sign: one coordinate equal to `1` comes before the `⋆`. -/
theorem sign_01x : CubeEdge.sign ⟨![some false, some true, none], by decide⟩ = -1 := by
  decide

/-- The edge `11⋆` carries a plus sign: two coordinates equal to `1` come before the `⋆`. -/
theorem sign_11x : CubeEdge.sign ⟨![some true, some true, none], by decide⟩ = 1 := by
  decide

/-- The edge `⋆11` carries a plus sign: the coordinates after the `⋆` do not count. -/
theorem sign_x11 : CubeEdge.sign ⟨![none, some true, some true], by decide⟩ = 1 := by
  decide

/-- The edge `⋆10` carries a plus sign, although one of its coordinates is `1`: that coordinate
comes after the `⋆`. -/
theorem sign_x10 : CubeEdge.sign ⟨![none, some true, some false], by decide⟩ = 1 := by
  decide

/-- The edges of the cube of dimension three that carry a minus sign are `01⋆`, `10⋆`, `1⋆0`
and `1⋆1`, as in the cube of the trefoil drawn in the source. -/
theorem sign_eq_neg_one_iff : ∀ (ξ : Fin 3 → Option Bool) (h : IsEdgeLabel ξ),
    CubeEdge.sign ⟨ξ, h⟩ = -1 ↔
      ξ = ![some false, some true, none] ∨ ξ = ![some true, some false, none] ∨
        ξ = ![some true, none, some false] ∨ ξ = ![some true, none, some true] := by
  decide

/-- Every edge carries the sign `1` or the sign `-1`. -/
theorem sign_eq_one_or {n : ℕ} (e : CubeEdge n) : e.sign = 1 ∨ e.sign = -1 :=
  neg_one_pow_eq_or ℤ _

/-- Around every square face of the cube the number of minus signs is odd: the products of the
signs along the two ways from the lowest vertex of the face to its highest are opposite.  This
is what makes the squares of the cube, which commute, anticommute once the signs are put in. -/
theorem sign_square {n : ℕ} (e₁ e₂ e₃ e₄ : CubeEdge n) (h₁₃ : e₁.initial = e₃.initial)
    (h₁₂ : e₁.terminal = e₂.initial) (h₃₄ : e₃.terminal = e₄.initial)
    (h₂₄ : e₂.terminal = e₄.terminal) (hne : e₁ ≠ e₃) :
    e₁.sign * e₂.sign = -(e₃.sign * e₄.sign) := by
  rw [sign_eq_cubeSign, sign_eq_cubeSign, sign_eq_cubeSign, sign_eq_cubeSign]
  obtain ⟨c₁, hc₁, t₁⟩ := (isCubeEdge_initial_terminal e₁).exists_update
  obtain ⟨c₂, hc₂, t₂⟩ := (isCubeEdge_initial_terminal e₂).exists_update
  obtain ⟨c₃, hc₃, t₃⟩ := (isCubeEdge_initial_terminal e₃).exists_update
  obtain ⟨c₄, hc₄, t₄⟩ := (isCubeEdge_initial_terminal e₄).exists_update
  have hne13 : c₁ ≠ c₃ := by
    rintro rfl
    exact hne (eq_of_initial_eq_of_terminal_eq h₁₃ (by rw [t₁, t₃, h₁₃]))
  rw [← h₁₂, t₁] at hc₂ t₂
  rw [← h₃₄, t₃, ← h₁₃] at hc₄ t₄
  rw [← h₁₃] at hc₃ t₃
  have hne12 : c₂ ≠ c₁ := by
    rintro rfl
    simp at hc₂
  have hne34 : c₄ ≠ c₃ := by
    rintro rfl
    simp at hc₄
  have ht := h₂₄
  rw [t₂, t₄] at ht
  have h23 : c₂ = c₃ := by
    by_contra hne23
    have := congrFun ht c₃
    rw [Function.update_of_ne (Ne.symm hne23), Function.update_of_ne (Ne.symm hne13),
      Function.update_of_ne (Ne.symm hne34), Function.update_self, hc₃] at this
    exact Bool.false_ne_true this
  have h41 : c₄ = c₁ := by
    by_contra hne41
    have := congrFun ht c₁
    rw [Function.update_of_ne (Ne.symm hne12), Function.update_self,
      Function.update_of_ne (Ne.symm hne41), Function.update_of_ne hne13, hc₁] at this
    exact Bool.false_ne_true this.symm
  subst h23 h41
  rw [← h₁₂, ← h₃₄, ← h₁₃, t₂, t₄, t₁, t₃]
  rcases lt_or_gt_of_ne hne13 with hlt | hlt
  · have := cubeSign_mul_add_cubeSign_mul (inferInstance : LinearOrder (Fin n)) hlt hc₁ hc₃
    linear_combination this
  · have := cubeSign_mul_add_cubeSign_mul (inferInstance : LinearOrder (Fin n)) hlt hc₃ hc₁
    linear_combination this

/-! ### The cube of every tangle diagram -/

/-- The cobordism along an edge of the cube of resolutions is the cobordism that
`BarNatan.TangleDiagram.edgeCob` attaches to the string of the edge. -/
theorem resolutionCube_cob_eq_edgeCob {k : ℕ} (T : TangleDiagram k)
    (e : CubeEdge T.numCrossings) : T.resolutionCube.2.1 e = T.edgeCob e.label :=
  rfl

/-- For an oriented tangle diagram, the smoothings and the cobordisms of the cube of resolutions
are those of the cube of `BarNatan.OrientedTangleDiagram.resolutionCube`, which carries the
heights and the places of the vertices in place of the signs of the edges. -/
theorem resolutionCube_oriented {s : List Bool} (T : OrientedTangleDiagram s) :
    T.toTangleDiagram.resolutionCube.1 = T.resolutionCube.smoothing ∧
      ∀ e : CubeEdge T.numCrossings,
        T.toTangleDiagram.resolutionCube.2.1 e = T.resolutionCube.cob e :=
  ⟨rfl, fun _ => rfl⟩

/-- The cobordism along an edge of the cube of resolutions has no closed components. -/
theorem resolutionCube_cob_closed {k : ℕ} (T : TangleDiagram k) (e : CubeEdge T.numCrossings) :
    (T.resolutionCube.2.1 e).closed = 0 :=
  edgeCob_closed T e.label

/-- The cobordism along an edge of the cube of resolutions has degree `-1`: it is made of one
saddle and of products. -/
theorem resolutionCube_cob_degree {k : ℕ} (T : TangleDiagram k) (e : CubeEdge T.numCrossings) :
    (T.resolutionCube.2.1 e).degree = -1 :=
  edgeCob_degree_of_existsUnique T e.label e.isEdgeLabel

/-- The signs of the cube of resolutions are those of the cube over which the Khovanov bracket
of the diagram is built, with the crossings in their usual order. -/
theorem resolutionCube_sign {k : ℕ} (T : TangleDiagram k) (e : CubeEdge T.numCrossings) :
    T.resolutionCube.2.2 e =
      cubeSign (inferInstance : LinearOrder (Fin T.numCrossings)) e.initial e.terminal :=
  sign_eq_cubeSign e

/-! ### The kinks and the bigon -/

/-- Both smoothings of a kink, a tangle diagram with two ends and one crossing, have one arc,
which joins the two ends. -/
theorem resolutionCube_kink_pair (b : Bool) (v : Fin 1 → Bool) (q : Fin 2) :
    ((TangleDiagram.kink b).resolutionCube.1 v).pair q = if q = 0 then 1 else 0 :=
  pair_smoothing_kink b v q

/-- The kink with the first passage of the strand under has a circle in its `0`-smoothing and
none in its `1`-smoothing; the other kink has a circle in its `1`-smoothing and none in its
`0`-smoothing. -/
theorem card_loop_resolutionCube_kink (b : Bool) (v : Fin 1 → Bool) :
    Fintype.card (((TangleDiagram.kink b).resolutionCube.1 v).Loop) =
      if (b == v 0) then 1 else 0 :=
  card_loop_smoothing_kink b v

/-- Along the only edge of the cube of the kink whose `0`-smoothing has a circle, the vertical
segment over the end `0` lies on the component of the cobordism through that circle of the tail:
the saddle merges the circle into the strand. -/
theorem resolutionCube_kink_merge :
    ∃ l, Sum.inl 0 ∈ ((TangleDiagram.kink false).resolutionCube.2.1
      (⟨![none], by decide⟩ : CubeEdge 1)).cls (Sum.inr (Sum.inl l)) :=
  edgeCob_kink_merge.imp fun _ h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩

/-- Along the only edge of the cube of the other kink, the vertical segment over the end `0`
lies on the component of the cobordism through a circle of the head: the saddle splits the
circle off the strand. -/
theorem resolutionCube_kink_split :
    ∃ l, Sum.inl 0 ∈ ((TangleDiagram.kink true).resolutionCube.2.1
      (⟨![none], by decide⟩ : CubeEdge 1)).cls (Sum.inr (Sum.inr l)) :=
  edgeCob_kink_split.imp fun _ h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩

/-- The cobordism along the edge of the cube of a kink has degree `-1`. -/
theorem resolutionCube_kink_degree (b : Bool) :
    ((TangleDiagram.kink b).resolutionCube.2.1 (⟨![none], by decide⟩ : CubeEdge 1)).degree =
      -1 :=
  resolutionCube_cob_degree _ _

/-- The cobordism along the edge of the cube of a kink is not the product of the smoothing at
its tail with the interval, whose degree is `0`. -/
theorem resolutionCube_kink_degree_ne_zero (b : Bool) :
    ((TangleDiagram.kink b).resolutionCube.2.1 (⟨![none], by decide⟩ : CubeEdge 1)).degree ≠
      0 := by
  rw [resolutionCube_kink_degree]
  decide

/-- The smoothings at the two vertices of the cube of a kink are different: one has a circle
and the other has none. -/
theorem resolutionCube_kink_smoothing_ne (b : Bool) :
    (TangleDiagram.kink b).resolutionCube.1 ![false] ≠
      (TangleDiagram.kink b).resolutionCube.1 ![true] := by
  intro h
  have h1 := card_loop_resolutionCube_kink b ![false]
  rw [h, card_loop_resolutionCube_kink] at h1
  revert h1
  cases b <;> decide

/-- The smoothings of the bigon, a tangle diagram with four ends and two crossings, at the
vertices `00`, `10` and `11` join the ends `0` and `1`, and the ends `2` and `3`; the smoothing
at `01` joins the ends `0` and `3`, and the ends `1` and `2`. -/
theorem resolutionCube_bigon_pair (v : Fin 2 → Bool) (q : Fin 4) :
    (TangleDiagram.bigon.resolutionCube.1 v).pair q =
      if v = ![false, true] then ![3, 2, 1, 0] q else ![1, 0, 3, 2] q :=
  pair_smoothing_bigon v q

/-- Among the four smoothings of the bigon, only the one at the vertex `10` has a circle. -/
theorem card_loop_resolutionCube_bigon (v : Fin 2 → Bool) :
    Fintype.card ((TangleDiagram.bigon.resolutionCube.1 v).Loop) =
      if v = ![true, false] then 1 else 0 :=
  card_loop_smoothing_bigon v

/-- Along the edge `⋆0` of the cube of the bigon a circle is split off a strand: the vertical
segments over the ends `0` and `2` stay on different components of the cobordism. -/
theorem resolutionCube_bigon_split :
    Sum.inl 2 ∉ (TangleDiagram.bigon.resolutionCube.2.1
      (⟨![none, some false], by decide⟩ : CubeEdge 2)).cls (Sum.inl 0) :=
  fun h => edgeCob_bigon_split (Finset.mem_filter.1 h).2

/-- Along the edge `0⋆` of the cube of the bigon the saddle joins the two strands: the four
vertical segments over the ends lie on one component of the cobordism. -/
theorem resolutionCube_bigon_saddle (x y : Fin 4) :
    Sum.inl y ∈ (TangleDiagram.bigon.resolutionCube.2.1
      (⟨![some false, none], by decide⟩ : CubeEdge 2)).cls (Sum.inl x) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, edgeCob_bigon_saddle x y⟩

/-! ### The left-handed trefoil -/

/-- The numbers of circles at the eight vertices of the cube of the left-handed trefoil, a link
diagram: three at `000`, two at the vertices with one `1`, one at those with two, and two at
`111`. -/
theorem card_loop_resolutionCube_trefoil (v : Fin 3 → Bool) :
    Fintype.card ((trefoil.resolutionCube.1 v).Loop) =
      if ∀ c, v c = true then 2 else 3 - (Finset.univ.filter fun c => v c = true).card :=
  card_loop_smoothing_trefoil v

/-- Along the edge `11⋆` of the cube of the left-handed trefoil, from the smoothing `110` with
one circle to the smoothing `111` with two, every component of the cobordism has genus `0` and
Euler characteristic `-1`: the cobordism is a pair of pants, which splits the circle. -/
theorem resolutionCube_trefoil_split (x) :
    (trefoil.resolutionCube.2.1
        (⟨![some true, some true, none], by decide⟩ : CubeEdge 3)).genus x = 0 ∧
      (trefoil.resolutionCube.2.1
        (⟨![some true, some true, none], by decide⟩ : CubeEdge 3)).weight x = -1 :=
  edgeCob_trefoil_split x

/-- The edges of the cube of the left-handed trefoil that carry a minus sign are `01⋆`, `10⋆`,
`1⋆0` and `1⋆1`, as in the source's figure. -/
theorem resolutionCube_trefoil_sign (ξ : Fin 3 → Option Bool) (h : IsEdgeLabel ξ) :
    trefoil.resolutionCube.2.2 ⟨ξ, h⟩ = -1 ↔
      ξ = ![some false, some true, none] ∨ ξ = ![some true, some false, none] ∨
        ξ = ![some true, none, some false] ∨ ξ = ![some true, none, some true] :=
  sign_eq_neg_one_iff ξ h

end TangleCubeSanity

end BarNatan
