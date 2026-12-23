/-
The edge-path groupoid of a two-complex is its fundamental groupoid on the vertices.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Canon.Lemmas.Combinatorics.WalkHomotopy.Realization
import Canon.Lemmas.Covering.AttachedBalls
import Canon.Lemmas.Covering.FaithfulTransport
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FundamentalGroup.CocycleCircle
import Canon.Published2.EdgePathGroupoid

/-!
# The fundamental group of a two-complex

In the space of a graph with discs attached along closed walks, every path between vertices is
homotopic to the path of a walk, and the paths of two walks are homotopic exactly when the walks are
so.  So the fundamental group at a vertex is the edge-path group.

## Main results

* `SimpleGraph.walkHomotopic_iff_homotopic`: homotopy of walks is homotopy of their paths.
* `SimpleGraph.exists_walk_homotopic`: every path between vertices comes from a walk.
* `SimpleGraph.simplyConnectedSpace_iff_isSimplyConnectedWith`: the complex is simply connected
  exactly when its space is so.
* `Published2.exists_mulEquiv_edgePathGroup`: the edge-path group is the fundamental group.
-/

open Metric Set Topology unitInterval

universe u v

namespace SimpleGraph

open AttachedBalls

variable {V : Type u} {G : SimpleGraph V} {H : Type v} [Group H] {a b c : V}

section walks

variable (τ : PathTransport G.Realization H)

/-- The transport along a composite of walks. -/
theorem toFun_walkPath_append (p : G.Walk a b) (q : G.Walk b c) :
    τ.toFun (walkPath (p.append q)) = τ.toFun (walkPath p) * τ.toFun (walkPath q) := by
  induction p with
  | nil => exact (congrArg (· * τ.toFun (walkPath q)) (τ.map_refl _) |>.trans (one_mul _)).symm
  | cons h p ih =>
    change τ.toFun ((edgePath h).trans (walkPath (p.append q))) =
      τ.toFun ((edgePath h).trans (walkPath p)) * _
    rw [τ.map_trans, τ.map_trans, ih, mul_assoc]

/-- The transport along a walk with one edge. -/
theorem toFun_walkPath_edge (h : G.Adj a b) :
    τ.toFun (walkPath (.cons h .nil)) = τ.toFun (edgePath h) :=
  (τ.map_trans _ _).trans ((congrArg (_ * ·) (τ.map_refl _)).trans (mul_one _))

/-- A path transport on the space of a graph with given values on the edges. -/
theorem exists_toFun_edgePath (L : V → V → H) (hL : ∀ a b, G.Adj a b → L b a = (L a b)⁻¹) :
    ∃ τ : PathTransport G.Realization H,
      ∀ {a b : V} (h : G.Adj a b), τ.toFun (edgePath h) = L a b := by
  obtain ⟨τ, -, hτ⟩ := exists_pathTransport (f := G.edgeEnds)
    (PathTransport.trivial (VertexSpace V) H)
    (fun e z => if (z : ℝ) < 0 then 1 else L e.1.out.1 e.1.out.2) fun e z w q => by
      have h : z = w := by
        have := finite_sphere
        have h := (isPreconnected_range q.continuous).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩
        rwa [q.source, q.target] at h
      rw [PathTransport.trivial_toFun, h, inv_mul_cancel]
  refine ⟨τ, fun {a b} h => ?_⟩
  have h1 := hτ ⟨s(a, b), h⟩ (diameter (edgeStart h))
  refine (τ.map_cast _ _ _).trans (h1.trans ?_)
  change (if (edgeStart h : ℝ) < 0 then 1 else L s(a, b).out.1 s(a, b).out.2)⁻¹ *
    (if ((-edgeStart h : sphere (0 : ℝ) 1) : ℝ) < 0 then 1 else L s(a, b).out.1 s(a, b).out.2) =
      L a b
  have hab : (b, a) ≠ (a, b) := fun e => h.ne (congrArg Prod.snd e)
  unfold edgeStart
  rcases out_eq a b with h2 | h2
  · rw [if_pos h2, h2]
    norm_num
  · rw [if_neg (h2.trans_ne hab), h2, hL a b h]
    norm_num

end walks

variable {F : ∀ u, Set (G.Walk u u)}

/-- The transport along the boundary of a two-cell is trivial. -/
theorem toFun_walkPath_of_mem (τ : PathTransport (RealizationWith F) H) {p : G.Walk a a}
    (hp : p ∈ F a) : τ.toFun ((walkPath p).map (toRealizationWith F).continuous) = 1 := by
  have := contractibleSpace_closedBall ℂ
  let i : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨sphereToBall, continuous_inclusion sphere_subset_closedBall⟩
  let j : Σ u, F u := ⟨a, p, hp⟩
  have h := τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic (FundamentalGroup.circleLoop i)
    (Path.refl _)).map (cell (fun c : Σ u, F u => loopMap (walkPath c.2.1)) j))
  refine (τ.toFun_congr _ _ fun t => ?_).trans (h.trans (τ.map_refl _))
  refine (congrArg (toRealizationWith F) ?_).trans (cell_sphereToBall j _).symm
  exact (loopMap_exp (walkPath p) t).symm

/-- Homotopic walks have the same transport. -/
theorem WalkHomotopic.toFun_eq (τ : PathTransport (RealizationWith F) H) {p q : G.Walk a b}
    (h : WalkHomotopic F p q) : τ.toFun ((walkPath p).map (toRealizationWith F).continuous) =
      τ.toFun ((walkPath q).map (toRealizationWith F).continuous) := by
  change (τ.comap (toRealizationWith F)).toFun (walkPath p) =
    (τ.comap (toRealizationWith F)).toFun (walkPath q)
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q =>
    rw [toFun_walkPath_append, toFun_walkPath_append]
    change _ * (τ.comap (toRealizationWith F)).toFun
      ((edgePath h).trans ((edgePath h.symm).trans (walkPath q))) = _
    rw [PathTransport.map_trans, PathTransport.map_trans, edgePath_symm h, PathTransport.toFun_symm,
      mul_inv_cancel_left]
  | cell p hc q =>
    rw [toFun_walkPath_append, toFun_walkPath_append, toFun_walkPath_append]
    exact congrArg (_ * ·) ((congrArg (· * _) (toFun_walkPath_of_mem τ hc)).trans (one_mul _))

/-- Homotopic walks give homotopic paths. -/
theorem WalkHomotopic.homotopic {p q : G.Walk a b} (h : WalkHomotopic F p q) :
    ((walkPath p).map (toRealizationWith F).continuous).Homotopic
      ((walkPath q).map (toRealizationWith F).continuous) := by
  obtain ⟨H, _, τ, hτ⟩ := PathTransport.exists_faithful (toRealizationWith F (G.vertexPoint a))
  exact hτ (h.toFun_eq τ)

/-- A path transport on the space of the graph that is trivial along the closed walks in `F` extends
to the space of the two-complex. -/
theorem exists_comap_toRealizationWith_eq (τ : PathTransport G.Realization H)
    (hτ : ∀ {a : V} {p : G.Walk a a}, p ∈ F a → τ.toFun (walkPath p) = 1) :
    ∃ τ' : PathTransport (RealizationWith F) H, τ'.comap (toRealizationWith F) = τ := by
  have hc : VanKampen.IsCocycleOn univ fun _ _ p => τ.toFun p :=
    ⟨fun p q _ _ => τ.map_trans p q, fun p q hp hq h =>
      τ.map_homotopic (h.map ⟨Subtype.val, continuous_subtype_val⟩)⟩
  have hex (c : Σ u, F u) :
      ∃ t, VanKampen.IsPotentialAlong (fun _ _ p => τ.toFun p) (loopMap (walkPath c.2.1)) t :=
    hc.exists_isPotentialAlong_circle
      ((τ.toFun_congr _ _ fun t => loopMap_exp (walkPath c.2.1) t).trans (hτ c.2.2))
  choose t ht using hex
  obtain ⟨τ', h, -⟩ := exists_pathTransport τ t fun c _ _ q => ht c q
  exact ⟨τ', h⟩

open Published2 in
/-- Walks with homotopic paths are homotopic: the classes of the closed walks at a vertex are the
values of a path transport. -/
theorem WalkHomotopic.of_homotopic {p q : G.Walk a b}
    (h : ((walkPath p).map (toRealizationWith F).continuous).Homotopic
      ((walkPath q).map (toRealizationWith F).continuous)) : WalkHomotopic F p q := by
  classical
  let K : Surface.TwoComplex V := ⟨G, F⟩
  -- the label of an edge: its class, closed up by chosen walks from the vertex `a`
  let w {v : V} (h : G.Reachable a v) : EdgePathClass K a v := .mk h.some
  let T {v v' : V} (h : G.Reachable a v) (h' : G.Reachable a v') (c : EdgePathClass K v v') :
      EdgePathGroup K a := (w h).comp (c.comp (w h').inv)
  have hT {v v' v'' : V} (h : G.Reachable a v) (h' : G.Reachable a v') (h'' : G.Reachable a v'')
      (c : EdgePathClass K v v') (d : EdgePathClass K v' v'') :
      T h h' c * T h' h'' d = T h h'' (c.comp d) := by
    change ((w h).comp (c.comp (w h').inv)).comp ((w h').comp (d.comp (w h'').inv)) =
      (w h).comp ((c.comp d).comp (w h'').inv)
    simp only [EdgePathClass.comp_assoc]
    rw [← EdgePathClass.comp_assoc (w h').inv, EdgePathClass.inv_comp, EdgePathClass.nil_comp]
  have hT1 {v : V} (h : G.Reachable a v) : T h h (.mk .nil) = 1 := by
    change (w h).comp ((EdgePathClass.mk .nil).comp (w h).inv) = .mk .nil
    rw [EdgePathClass.nil_comp, EdgePathClass.comp_inv]
  let L (v v' : V) : EdgePathGroup K a := if h : G.Reachable a v ∧ G.Adj v v' then
    T h.1 (h.1.trans h.2.reachable) (.mk (.cons h.2 .nil)) else 1
  obtain ⟨τ, hτ⟩ := exists_toFun_edgePath L (G := G) fun v v' hv => by
    by_cases h : G.Reachable a v
    · have h' := h.trans hv.reachable
      rw [eq_inv_iff_mul_eq_one]
      simp only [L, dif_pos (And.intro h hv), dif_pos (And.intro h' hv.symm)]
      rw [hT, ← hT1 h']
      exact congrArg (T h' h') (Quot.sound (.step_back hv.symm))
    · simp only [L]
      rw [dif_neg fun h' => h (h'.1.trans hv.symm.reachable), dif_neg fun h' => h h'.1, inv_one]
  have hreach {v v' : V} (hv : G.Reachable a v) (r : G.Walk v v') :
      τ.toFun (walkPath r) = T hv (hv.trans r.reachable) (.mk r) := by
    induction r with
    | nil => exact (τ.map_refl _).trans (hT1 hv).symm
    | cons e r ih =>
      refine (τ.map_trans _ _).trans ?_
      rw [hτ, ih (hv.trans e.reachable)]
      simp only [L, dif_pos (And.intro hv e)]
      exact hT _ _ _ _ _
  have hnot {v v' : V} (hv : ¬G.Reachable a v) (r : G.Walk v v') : τ.toFun (walkPath r) = 1 := by
    induction r with
    | nil => exact τ.map_refl _
    | cons e r ih =>
      refine (τ.map_trans _ _).trans ?_
      rw [hτ, ih fun h => hv (h.trans e.symm.reachable), mul_one]
      exact dif_neg fun h => hv h.1
  obtain ⟨τ', hτ'⟩ := exists_comap_toRealizationWith_eq (F := F) τ fun {v r} hr => by
    by_cases h : G.Reachable a v
    · rw [hreach h, ← hT1 h]
      exact congrArg (T h h) (Quot.sound (.of_mem hr))
    · exact hnot h r
  have h1 : τ.toFun (walkPath p) = τ.toFun (walkPath q) := by
    rw [← hτ']
    exact τ'.map_homotopic h
  have h0 : G.Reachable a a := .refl a
  rw [hreach h0, hreach h0] at h1
  have h2 := congrArg (fun c : EdgePathClass K a a => (w h0).inv.comp (c.comp (w p.reachable))) h1
  simp only [T, EdgePathClass.comp_assoc, EdgePathClass.inv_comp, EdgePathClass.comp_nil] at h2
  simp only [← EdgePathClass.comp_assoc, EdgePathClass.inv_comp, EdgePathClass.nil_comp] at h2
  exact (Equivalence.eqvGen_iff ⟨.refl, .symm, .trans⟩).1 (Quot.eqvGen_exact h2)

/-- **Homotopy of walks** in a two-complex is homotopy of their paths in its space. -/
theorem walkHomotopic_iff_homotopic {p q : G.Walk a b} : WalkHomotopic F p q ↔
    ((walkPath p).map (toRealizationWith F).continuous).Homotopic
      ((walkPath q).map (toRealizationWith F).continuous) :=
  ⟨WalkHomotopic.homotopic, .of_homotopic⟩

open Pointwise in
/-- Every path between vertices in the space of the two-complex is homotopic to the path of a
walk. -/
theorem exists_walk_homotopic (γ : _root_.Path (toRealizationWith F (G.vertexPoint a))
    (toRealizationWith F (G.vertexPoint b))) :
    ∃ p : G.Walk a b, γ.Homotopic ((walkPath p).map (toRealizationWith F).continuous) := by
  obtain ⟨H, _, τ', hτ'⟩ := PathTransport.exists_faithful (toRealizationWith F (G.vertexPoint a))
  let τ := τ'.comap (toRealizationWith F)
  -- the values of the walks that end at a vertex
  let k₀ (v : VertexSpace V) : Set H := {g | ∃ p : G.Walk a v.vertex, g = (τ.toFun (walkPath p))⁻¹}
  have hstep {v v' : V} (h : G.Adj v v') : k₀ ⟨v⟩ = τ.toFun (edgePath h) • k₀ ⟨v'⟩ := by
    ext g
    rw [mem_smul_set]
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨_, ⟨p.append (.cons h .nil), rfl⟩, ?_⟩
      rw [toFun_walkPath_append, toFun_walkPath_edge, smul_eq_mul, mul_inv_rev, mul_inv_cancel_left]
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨p.append (.cons h.symm .nil), ?_⟩
      rw [toFun_walkPath_append, toFun_walkPath_edge, edgePath_symm h, τ.toFun_symm, mul_inv_rev,
        inv_inv, smul_eq_mul]
  obtain ⟨k, hk, hkτ⟩ := exists_invariant τ k₀ (fun {v v'} p => by
    have hp (t : I) : p t = v := by
      have h := (isPreconnected_range p.continuous).subsingleton ⟨t, rfl⟩ ⟨0, rfl⟩
      rwa [p.source] at h
    obtain rfl : v' = v := p.target.symm.trans (hp 1)
    have h1 : τ.toFun (p.map (base G.edgeEnds).continuous) = 1 :=
      (τ.toFun_congr _ (_root_.Path.refl (base G.edgeEnds v'))
        fun t => congrArg (base G.edgeEnds) (hp t)).trans (τ.map_refl _)
    rw [h1, one_smul]) fun e z w p => by
    have := contractibleSpace_closedBall ℝ
    obtain ⟨v, v', h, rfl, rfl⟩ := exists_edgeStart_eq e z
    rcases eq_or_eq_neg (edgeStart h) w with rfl | rfl
    · have hp := SimplyConnectedSpace.paths_homotopic p (_root_.Path.refl _)
      have h1 : τ.toFun (p.map (cell G.edgeEnds ⟨s(v, v'), h⟩).continuous) = 1 :=
        (τ.map_homotopic (hp.map _)).trans (τ.map_refl _)
      rw [h1, one_smul]
    · rw [edgeEnds_edgeStart, edgeEnds_neg_edgeStart, hstep h]
      exact congrArg (· • k₀ ⟨v'⟩) ((τ.map_cast _ _ _).trans
        (τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic _ p).map _)))
  obtain ⟨k', hk', hkτ'⟩ := exists_invariant τ' k hkτ fun c z w p => by
    have := contractibleSpace_closedBall ℂ
    have : PathConnectedSpace (sphere (0 : ℂ) 1) := inferInstanceAs (PathConnectedSpace Circle)
    let q : _root_.Path z w := PathConnectedSpace.somePath z w
    rw [hkτ (q.map (loopMap (walkPath c.2.1)).continuous)]
    refine congrArg (· • k _) ((τ'.toFun_congr _ _ fun t => ?_).trans (τ'.map_homotopic
      ((SimplyConnectedSpace.paths_homotopic (q.map (continuous_inclusion
        (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1)))) p).map _)))
    exact (cell_sphereToBall c (q t)).symm
  have h1 : (1 : H) ∈ k₀ ⟨a⟩ := ⟨.nil, (inv_eq_one.2 (τ.map_refl _)).symm⟩
  have h2 : k₀ ⟨a⟩ = τ'.toFun γ • k₀ ⟨b⟩ := by
    rw [← hk, ← hk, ← hk', ← hk']
    exact hkτ' γ
  rw [h2, mem_smul_set] at h1
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := h1
  exact ⟨p, hτ' (mul_inv_eq_one.1 hp)⟩

/-- Every point of the two-complex is joined to a vertex. -/
theorem exists_joined_vertexPoint (x : RealizationWith F) :
    ∃ v : V, Joined (toRealizationWith F (G.vertexPoint v)) x := by
  obtain ⟨y, hy⟩ := exists_joined_base x
  obtain ⟨⟨v⟩, hv⟩ := exists_joined_base y
  exact ⟨v, Joined.trans ⟨hv.somePath.map (toRealizationWith F).continuous⟩ hy⟩

/-- **A two-complex is simply connected** exactly when its space is so. -/
theorem simplyConnectedSpace_iff_isSimplyConnectedWith :
    SimplyConnectedSpace (RealizationWith F) ↔ G.IsSimplyConnectedWith F := by
  refine ⟨fun _ => ⟨?_, fun a p => .of_homotopic (SimplyConnectedSpace.paths_homotopic _ _)⟩,
    fun h => ?_⟩
  · obtain ⟨v, -⟩ := exists_joined_vertexPoint (F := F) (Classical.arbitrary _)
    have : Nonempty V := ⟨v⟩
    exact ⟨fun a b =>
      (exists_walk_homotopic (F := F) (PathConnectedSpace.somePath _ _)).choose.reachable⟩
  · obtain ⟨v⟩ := h.1.nonempty
    have hv (x : RealizationWith F) : Joined (toRealizationWith F (G.vertexPoint v)) x := by
      obtain ⟨v', hv'⟩ := exists_joined_vertexPoint x
      obtain ⟨p⟩ := h.1.preconnected v v'
      exact Joined.trans ⟨(walkPath p).map (toRealizationWith F).continuous⟩ hv'
    refine simply_connected_iff_paths_homotopic'.2 ⟨⟨⟨toRealizationWith F (G.vertexPoint v)⟩,
      fun x y => (hv x).symm.trans (hv y)⟩, fun {x y} γ γ' => ?_⟩
    obtain ⟨H, _, τ, hτ⟩ := PathTransport.exists_faithful x
    have hloop (δ : _root_.Path (toRealizationWith F (G.vertexPoint v))
        (toRealizationWith F (G.vertexPoint v))) : τ.toFun δ = 1 := by
      obtain ⟨p, hp⟩ := exists_walk_homotopic δ
      rw [τ.map_homotopic hp, (h.2 v p).toFun_eq τ]
      exact τ.map_refl _
    have h1 (δ : _root_.Path x y) :
        τ.toFun (hv x).somePath * (τ.toFun δ * τ.toFun (hv y).symm.somePath) = 1 := by
      rw [← τ.map_trans, ← τ.map_trans, hloop]
    exact hτ (mul_right_cancel (mul_left_cancel ((h1 γ).trans (h1 γ').symm)))

end SimpleGraph

namespace Published2

open SimpleGraph

variable {V : Type u} (K : Surface.TwoComplex V) (v : V)

/-- **The edge-path group** of a two-complex at a vertex is the fundamental group of its space, by
the map that takes the class of a closed walk to the class of its path. -/
theorem exists_mulEquiv_edgePathGroup :
    ∃ e : EdgePathGroup K v ≃* (FundamentalGroup (RealizationWith K.cells)
        (toRealizationWith K.cells (K.toSimpleGraph.vertexPoint v)))ᵐᵒᵖ,
      ∀ p : K.Walk v v, e (EdgePathClass.mk p) = .op (FundamentalGroup.fromPath
        (.mk ((walkPath p).map (toRealizationWith K.cells).continuous))) := by
  let f : EdgePathGroup K v →* (FundamentalGroup (RealizationWith K.cells)
      (toRealizationWith K.cells (K.toSimpleGraph.vertexPoint v)))ᵐᵒᵖ :=
    { toFun := Quot.lift (fun p => .op (FundamentalGroup.fromPath
        (.mk ((walkPath p).map (toRealizationWith K.cells).continuous)))) fun p q h =>
          congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2 h.homotopic)
      map_one' := rfl
      map_mul' := by
        rintro ⟨p⟩ ⟨q⟩
        refine congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2 ?_)
        obtain ⟨H, _, τ, hτ⟩ := PathTransport.exists_faithful
          (toRealizationWith K.cells (K.toSimpleGraph.vertexPoint v))
        exact hτ ((toFun_walkPath_append (τ.comap (toRealizationWith K.cells)) p q).trans
          (τ.map_trans _ _).symm) }
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩, fun p => rfl⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    exact Quot.sound (.of_homotopic (Path.Homotopic.Quotient.eq.1 (MulOpposite.op_injective h)))
  · rintro ⟨⟨γ⟩⟩
    obtain ⟨p, hp⟩ := exists_walk_homotopic γ
    exact ⟨.mk p, congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2 hp.symm)⟩

end Published2
