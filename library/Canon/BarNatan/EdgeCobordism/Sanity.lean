import Canon.BarNatan.EdgeCobordism
import Canon.BarNatan.PlanarComposition.Sanity
import Canon.Lemmas.BarNatan.Degree
import Canon.Lemmas.BarNatan.PlanarDegree

/-!
# Tests for the cobordisms along the edges of the cube of smoothings

The cobordism of an edge is the cobordism `BarNatan.TangleDiagram.cubeCob` between its tail and
its head.  For every diagram and every edge it has no closed components and its degree is `-1`,
the degree of one saddle; a string with two `⋆` gives degree `-2`, and a string without `⋆` the
product cobordism.  On the kink the saddle joins the circle of the tail to the strand; on the
bigon one edge splits a circle off a strand; on the edge `⋆00` of the cube of the left-handed
trefoil two of the three circles of the tail are merged.
-/

namespace BarNatan

namespace EdgeCobordismSanity

open TangleDiagram PlanarCompositionSanity

/-! ### Every diagram -/

/-- The cobordism of an edge is the cobordism between the state that reads the `⋆` as `0` and
the state that reads it as `1`. -/
theorem edgeCob_eq_cubeCob {k : ℕ} (T : TangleDiagram k) (ξ : T.Crossing → Option Bool) :
    T.edgeCob ξ = T.cubeCob (fun c => (ξ c).getD false) fun c => (ξ c).getD true :=
  rfl

/-- The cobordism of a string has no closed components. -/
theorem edgeCob_closed {k : ℕ} (T : TangleDiagram k) (ξ : T.Crossing → Option Bool) :
    (T.edgeCob ξ).closed = 0 :=
  cubeCob_closed T _ _

/-- The degree of the cobordism of a string is minus the number of its `⋆`: each of them
contributes a saddle, of degree `-1`, and nothing else does. -/
theorem edgeCob_degree {k : ℕ} (T : TangleDiagram k) (ξ : T.Crossing → Option Bool) :
    (T.edgeCob ξ).degree = -((Finset.univ.filter fun c => ξ c = none).card : ℤ) := by
  have h := ArcDiagram.degree_map T.arcs T.planar
    fun c => crossingCob (T.oddOver c) ((ξ c).getD false) ((ξ c).getD true)
  have key : ∀ (o : Bool) (b : Option Bool),
      (crossingCob o (b.getD false) (b.getD true)).degree = if b = none then -1 else 0 := by
    decide
  refine h.trans ((Finset.sum_congr rfl fun c _ => key _ _).trans ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_neg,
    mul_one]

/-- The cobordism of an edge, a string with exactly one `⋆`, has degree `-1`: it is one
saddle. -/
theorem edgeCob_degree_of_existsUnique {k : ℕ} (T : TangleDiagram k)
    (ξ : T.Crossing → Option Bool) (h : ∃! j, ξ j = none) : (T.edgeCob ξ).degree = -1 := by
  obtain ⟨j, hj, huniq⟩ := h
  have hs : (Finset.univ.filter fun c => ξ c = none) = {j} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hc => huniq c hc, fun hc => hc ▸ hj⟩
  rw [edgeCob_degree, hs, Finset.card_singleton, Nat.cast_one]

/-- A string without `⋆` is a vertex of the cube, and its cobordism is the product cobordism of
the smoothing at that vertex. -/
theorem edgeCob_some {k : ℕ} (T : TangleDiagram k) (s : T.State) :
    T.edgeCob (fun c => some (s c)) = Cobordism.id (T.smoothing s) :=
  cubeCob_self T s

/-! ### The kink and the bigon -/

/-- On the kink whose `0`-smoothing has a circle, the cobordism of the only edge joins that
circle of the tail to the strand: the saddle merges them. -/
theorem edgeCob_kink_merge :
    ∃ l, ((TangleDiagram.kink false).edgeCob ![none]).rel.r (Sum.inr (Sum.inl l)) (Sum.inl 0) := by
  have key : ∀ s s' : (TangleDiagram.kink false).State, s = (fun _ => false) →
      s' = (fun _ => true) → ∃ l, ((TangleDiagram.kink false).cubeCob s s').rel.r
        (Sum.inr (Sum.inl l)) (Sum.inl 0) := by
    rintro _ _ rfl rfl
    have hc := card_loop_smoothing_kink false fun _ => false
    obtain ⟨l⟩ : Nonempty (((TangleDiagram.kink false).smoothing fun _ => false).Loop) :=
      Fintype.card_pos_iff.1 (lt_of_lt_of_eq Nat.one_pos hc.symm)
    exact ⟨l, cubeCob_kink_edge_rel false _ _⟩
  exact key _ _ (funext fun c => by fin_cases c; rfl) (funext fun c => by fin_cases c; rfl)

/-- On the other kink the circle is in the `1`-smoothing: the cobordism of the edge joins a
circle of the head to the strand, the saddle splits it off. -/
theorem edgeCob_kink_split :
    ∃ l, ((TangleDiagram.kink true).edgeCob ![none]).rel.r (Sum.inr (Sum.inr l)) (Sum.inl 0) := by
  have key : ∀ s s' : (TangleDiagram.kink true).State, s = (fun _ => false) →
      s' = (fun _ => true) → ∃ l, ((TangleDiagram.kink true).cubeCob s s').rel.r
        (Sum.inr (Sum.inr l)) (Sum.inl 0) := by
    rintro _ _ rfl rfl
    have hc := card_loop_smoothing_kink true fun _ => true
    obtain ⟨l⟩ : Nonempty (((TangleDiagram.kink true).smoothing fun _ => true).Loop) :=
      Fintype.card_pos_iff.1 (lt_of_lt_of_eq Nat.one_pos hc.symm)
    exact ⟨l, cubeCob_kink_edge_rel true _ _⟩
  exact key _ _ (funext fun c => by fin_cases c; rfl) (funext fun c => by fin_cases c; rfl)

/-- The cobordism of the edge of a kink has degree `-1`. -/
theorem edgeCob_kink_degree (b : Bool) : ((TangleDiagram.kink b).edgeCob ![none]).degree = -1 :=
  edgeCob_degree_of_existsUnique _ _
    ⟨(0 : Fin 1), rfl, fun j _ => Subsingleton.elim (α := Fin 1) j 0⟩

/-- On the bigon, along the edge `⋆0` a circle is split off a strand: the vertical lines over
the ends `0` and `2` stay on different components. -/
theorem edgeCob_bigon_split :
    ¬ (TangleDiagram.bigon.edgeCob ![none, some false]).rel.r (Sum.inl 0) (Sum.inl 2) := by
  have key : ∀ s s' : TangleDiagram.bigon.State, s = ![false, false] → s' = ![true, false] →
      ¬ (TangleDiagram.bigon.cubeCob s s').rel.r (Sum.inl 0) (Sum.inl 2) := by
    rintro _ _ rfl rfl
    exact cubeCob_bigon_split_not_rel.1
  exact key _ _ (funext fun c => by fin_cases c <;> rfl) (funext fun c => by fin_cases c <;> rfl)

/-- On the bigon, along the edge `0⋆` the saddle joins the two strands: all four vertical lines
lie on one component. -/
theorem edgeCob_bigon_saddle (x y : Fin 4) :
    (TangleDiagram.bigon.edgeCob ![some false, none]).rel.r (Sum.inl x) (Sum.inl y) := by
  have key : ∀ s s' : TangleDiagram.bigon.State, s = ![false, false] → s' = ![false, true] →
      (TangleDiagram.bigon.cubeCob s s').rel.r (Sum.inl x) (Sum.inl y) := by
    rintro _ _ rfl rfl
    exact cubeCob_bigon_saddle_rel.1 _ _
  exact key _ _ (funext fun c => by fin_cases c <;> rfl) (funext fun c => by fin_cases c <;> rfl)

/-- The string `⋆⋆` on the bigon is a face of the cube, not an edge: its cobordism has two
saddles and degree `-2`. -/
theorem edgeCob_bigon_face_degree :
    (TangleDiagram.bigon.edgeCob ![none, none]).degree = -2 :=
  (edgeCob_degree _ _).trans (by decide)

/-! ### The cube of the left-handed trefoil -/

/-- Along each of the twelve edges of the cube of the left-handed trefoil, the cobordism has no
closed components and degree `-1`. -/
theorem edgeCob_trefoil (ξ : trefoil.Crossing → Option Bool) (h : ∃! j, ξ j = none) :
    (trefoil.edgeCob ξ).closed = 0 ∧ (trefoil.edgeCob ξ).degree = -1 :=
  ⟨edgeCob_closed trefoil ξ, edgeCob_degree_of_existsUnique trefoil ξ h⟩

/-- Along the edge `⋆00` of the cube of the left-handed trefoil, from the smoothing `000` with
three circles to the smoothing `100` with two, the cobordism has no closed components and
degree `-1`: one saddle, which merges two of the circles. -/
theorem edgeCob_trefoil_merge :
    (trefoil.edgeCob ![none, some false, some false]).closed = 0 ∧
      (trefoil.edgeCob ![none, some false, some false]).degree = -1 :=
  edgeCob_trefoil _ ⟨(0 : Fin 3), rfl, fun j hj => by
    fin_cases j
    · rfl
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)⟩

/-- Along the edge `11⋆` of the cube of the left-handed trefoil, from the smoothing `110` with
one circle to the smoothing `111` with two, the circle is split into two: every component of the
cobordism has genus `0` and Euler characteristic `-1`, so that the cobordism is a pair of
pants. -/
theorem edgeCob_trefoil_split (x) :
    (trefoil.edgeCob ![some true, some true, none]).genus x = 0 ∧
      (trefoil.edgeCob ![some true, some true, none]).weight x = -1 := by
  have key : ∀ s s' : trefoil.State, s = ![true, true, false] → s' = ![true, true, true] →
      ∀ x, (trefoil.cubeCob s s').genus x = 0 ∧ (trefoil.cubeCob s s').weight x = -1 := by
    rintro _ _ rfl rfl
    exact cubeCob_trefoil_split
  exact key _ _ (funext fun c => by fin_cases c <;> rfl) (funext fun c => by fin_cases c <;> rfl) x

/-! ### Genus and degree along the edges of the kink and of the bigon -/

/-- The cobordism of the edge of a kink has genus `0`: the saddle joins the cylinder at the
circle to the curtain at the strand, and the surface obtained is an annulus. -/
theorem edgeCob_kink_genus (b : Bool) (x) :
    ((TangleDiagram.kink b).edgeCob ![none]).genus x = 0 := by
  have key : ∀ s s' : (TangleDiagram.kink b).State, s = (fun _ => false) →
      s' = (fun _ => true) → ∀ x, ((TangleDiagram.kink b).cubeCob s s').genus x = 0 := by
    rintro _ _ rfl rfl
    exact cubeCob_kink_edge_genus b
  exact key _ _ (funext fun c => by fin_cases c; rfl) (funext fun c => by fin_cases c; rfl) x

/-- On the bigon, along the edge `⋆0`, both components of the cobordism have genus `0`: the
curtain with the circle split off it, and the other curtain. -/
theorem edgeCob_bigon_split_genus (x) :
    (TangleDiagram.bigon.edgeCob ![none, some false]).genus x = 0 := by
  have key : ∀ s s' : TangleDiagram.bigon.State, s = ![false, false] → s' = ![true, false] →
      ∀ x, (TangleDiagram.bigon.cubeCob s s').genus x = 0 := by
    rintro _ _ rfl rfl
    rw [bigonA10_cubeCob]
    exact fun _ => rfl
  exact key _ _ (funext fun c => by fin_cases c <;> rfl) (funext fun c => by fin_cases c <;> rfl) x

/-- Along each of the four edges of the cube of the bigon the cobordism has degree `-1`: one
saddle, and the product cobordism at the crossing that does not change. -/
theorem edgeCob_bigon_edge_degree (b : Bool) :
    (TangleDiagram.bigon.edgeCob ![none, some b]).degree = -1 ∧
      (TangleDiagram.bigon.edgeCob ![some b, none]).degree = -1 :=
  ⟨edgeCob_degree_of_existsUnique _ _ ⟨(0 : Fin 2), rfl, fun j hj => by
      fin_cases j
      · rfl
      · exact absurd hj (Option.some_ne_none b)⟩,
    edgeCob_degree_of_existsUnique _ _ ⟨(1 : Fin 2), rfl, fun j hj => by
      fin_cases j
      · exact absurd hj (Option.some_ne_none b)
      · rfl⟩⟩

end EdgeCobordismSanity

end BarNatan
