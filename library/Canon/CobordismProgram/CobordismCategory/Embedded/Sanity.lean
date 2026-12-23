import Canon.CobordismProgram.CobordismCategory.Embedded
import Canon.CobordismProgram.CobordismCategory.Sanity
import Canon.CobordismProgram.CobordismCategory.Witnesses.Disc
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Cylinder
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Points
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.StrictCategory
import Canon.Published5.GaussManifold
import Canon.Topology.UniversalOrientedBundle.Sanity

/-!
# Tests for the category of embedded cobordisms

* Cobordisms go forwards in time and are composed by union. An object has no endomorphism but its
  identity.
* For `d = 0` all objects are empty, and the cobordisms are the finite sets of points between the
  walls, each point with a point of `B`.
* For `d = 1` the objects are the finite sets of points at one time, each with a point of `B` over
  the line of the times.
* Every object has a cylinder over each interval. A curve that is not constant near both walls is no
  cobordism.
* A straight interval may have any path in `B` over the line of the times for its structure. So it
  joins no positive point to a negative one if `θ` is the double cover of orientations.
* For the identity `θ` of `BO(d)` the structure is no condition and no choice: the cobordisms are
  the submanifolds that are products near the walls. So the sphere `S^{d-1}` bounds a disc.
* The objects are those of `GMTW.nerve`, and its morphisms are the cobordisms whose structure is
  constant near the walls.
* The objects without parameters of `CobordismProgram.cobordismNerve` are those for the space of
  frames that replaces `θ`. Cobordisms whose structure is constant near the walls are its bordisms.
-/

namespace ComparisonTheorems.CobordismCategory.Sanity

noncomputable section

open CategoryTheory HigherBord Set

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}
  {x y z : Obj θ}

/-! ### Morphisms -/

/-- An object has no endomorphism but its identity. -/
theorem eq_id (f : x ⟶ x) : f = 𝟙 x := by
  cases f with
  | id => rfl
  | cobordism f => exact absurd f.time_lt (lt_irrefl _)

/-- A cobordism goes forwards in time. -/
theorem isEmpty_hom (h : y.time < x.time) : IsEmpty (Hom x y) := by
  refine ⟨fun f ↦ ?_⟩
  cases f with
  | id => exact lt_irrefl _ h
  | cobordism f => exact lt_asymm h f.time_lt

/-- Composition is union. -/
theorem graph_comp (f : x ⟶ y) (g : y ⟶ z) :
    Hom.graph (f ≫ g) = Hom.graph f ∪ Hom.graph g :=
  Hom.graph_comp f g

/-- A morphism is determined by its graph. -/
theorem ext_graph {f g : x ⟶ y} (h : Hom.graph f = Hom.graph g) : f = g :=
  Hom.ext_graph h

/-! ### Points -/

/-- For `d = 0` all objects are empty. -/
theorem graph_eq_empty {θ : C(B, TopCat.infiniteGrassmannian 0)} (x : Obj θ) : x.graph = ∅ :=
  CobordismCategory.graph_eq_empty x

/-- **For `d = 0` the cobordisms are finite sets of points** strictly between the walls, each with a
point of `B`. -/
theorem exists_cobordism_iff {θ : C(B, TopCat.infiniteGrassmannian 0)} {x y : Obj θ}
    {G : Set ((ℕ →₀ ℝ) × B)} : (∃ f : Cobordism x y, f.graph = G) ↔
      x.time < y.time ∧ G.Finite ∧ InjOn Prod.fst G ∧ ∀ q ∈ G, q.1 0 ∈ Ioo x.time y.time :=
  CobordismCategory.exists_cobordism_iff

/-- So are the morphisms between objects at two times. -/
theorem exists_hom_iff {θ : C(B, TopCat.infiniteGrassmannian 0)} {x y : Obj θ}
    (h : x.time < y.time) {G : Set ((ℕ →₀ ℝ) × B)} : (∃ f : x ⟶ y, Hom.graph f = G) ↔
      G.Finite ∧ InjOn Prod.fst G ∧ ∀ q ∈ G, q.1 0 ∈ Ioo x.time y.time := by
  refine Iff.trans ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨Hom.cobordism f, hf⟩⟩
    (exists_cobordism_iff.trans (and_iff_right h))
  cases f with
  | id => exact absurd h (lt_irrefl _)
  | cobordism f => exact ⟨f, hf⟩

/-- For `d = 0` there is a morphism between two objects if the second one is not earlier. -/
theorem nonempty_hom_iff {θ : C(B, TopCat.infiniteGrassmannian 0)} {x y : Obj θ} :
    Nonempty (x ⟶ y) ↔ x.time ≤ y.time := by
  refine ⟨fun ⟨f⟩ ↦ Hom.time_le f, fun h ↦ ?_⟩
  rcases h.eq_or_lt with h | h
  · obtain rfl : x = y := Obj.ext h ((graph_eq_empty x).trans (graph_eq_empty y).symm)
    exact ⟨𝟙 x⟩
  · exact ((exists_hom_iff h (G := ∅)).2 ⟨finite_empty, injOn_empty _, fun q hq ↦ hq.elim⟩).nonempty

/-- **For `d = 1` the objects are finite sets of points**, each with a point of `B` over the line of
the times. -/
theorem exists_obj_iff {θ : C(B, TopCat.infiniteGrassmannian 1)} {a : ℝ}
    {G : Set ((ℕ →₀ ℝ) × B)} : (∃ x : Obj θ, x.time = a ∧ x.graph = G) ↔
      G.Finite ∧ InjOn Prod.fst G ∧
        ∀ q ∈ G, q.1 0 = a ∧ (θ q.2).1 = Submodule.span ℝ {Finsupp.single 0 1} :=
  CobordismCategory.exists_obj_iff

/-! ### Cylinders and curves -/

/-- Every object `M` has a cylinder `[a, b] × M` with the structure of `M` at all times. -/
theorem exists_cylinder (x : Obj θ) {b : ℝ} (h : x.time < b) :
    ∃ (y : Obj θ) (f : Cobordism x y), y.time = b ∧ f.graph =
      image2 (fun t q ↦ (q.1 + Finsupp.single 0 (t - x.time), q.2)) (Icc x.time b) x.graph := by
  obtain ⟨N, M, l, hM, hs, hd, hl, hG⟩ := x.exists_lift
  let c : Cylinder θ N := ⟨M, hM, hs, hd, l.comp .snd, fun _ ↦ hl⟩
  obtain ⟨a, rfl⟩ : ∃ a, c.slice a = x := ⟨x.time, Obj.ext rfl hG.symm⟩
  have key : ∀ t v, atTime a v + Finsupp.single 0 (t - a) = atTime t v := fun t v ↦ by
    rw [atTime_add_single, add_sub_cancel]
  refine ⟨_, c.cobordism h, rfl, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨t, p⟩, rfl⟩
    exact ⟨t, t.2, _, ⟨p, rfl⟩, Prod.ext (key _ _) rfl⟩
  · rintro _ ⟨t, ht, _, ⟨p, rfl⟩, rfl⟩
    exact ⟨⟨⟨t, ht⟩, p⟩, Prod.ext (key _ _).symm rfl⟩

/-- **A curve that leaves a wall at once is no cobordism**: the curve of the points `(t, γ t)` is
one only if `γ` is constant near both walls. -/
theorem eventually_eq_of_curve (f : Cobordism x y) {γ : ℝ → ℕ →₀ ℝ}
    (h : Prod.fst '' f.graph = (fun t ↦ atTime t (γ t)) '' Icc x.time y.time) :
    ∃ ε > 0, (∀ t ∈ Ico x.time (x.time + ε), γ t = γ x.time) ∧
      ∀ t ∈ Ioc (y.time - ε) y.time, γ t = γ y.time := by
  obtain ⟨ε, hε, hc⟩ := f.exists_collars
  have key : ∀ t v, atTime t v ∈ Prod.fst '' f.graph → γ t = v := fun t v hv ↦ by
    obtain ⟨s, -, hs⟩ := h.le hv
    obtain rfl : s = t := (atTime_zero s _).symm.trans ((DFunLike.congr_fun hs 0).trans
      (atTime_zero t _))
    exact atTime_injective s hs
  exact ⟨ε, hε, fun t ht ↦ key _ _ (((hc _).1 t ht).2 (h.ge ⟨_, ⟨le_rfl, f.time_lt.le⟩, rfl⟩)),
    fun t ht ↦ key _ _ (((hc _).2 t ht).2 (h.ge ⟨_, ⟨f.time_lt.le, le_rfl⟩, rfl⟩))⟩

/-! ### Intervals -/

/-- **The structure may move near the walls**: the interval `[a, b]` with any path in `B` over the
line of the times is a cobordism. -/
theorem exists_interval {θ : C(B, TopCat.infiniteGrassmannian 1)} (γ : C(ℝ, B))
    (hγ : ∀ t, (θ (γ t)).1 = Submodule.span ℝ {Finsupp.single 0 1}) {a b : ℝ} (h : a < b) :
    ∃ (x y : Obj θ) (f : Cobordism x y), x.time = a ∧ y.time = b ∧
      f.graph = (fun t ↦ (Finsupp.single 0 t, γ t)) '' Icc a b := by
  let c : Cylinder θ 0 :=
    { base := univ
      isCompact := isCompact_univ
      isSubmanifold := isSubmanifold_of_finite finite_univ
      eq_empty := fun h ↦ absurd h one_ne_zero
      lift := γ.comp .fst
      lift_eq := fun t p ↦ by
        rw [tangentSpace_of_finite finite_univ p.2, Submodule.map_bot, sup_bot_eq]
        exact hγ t }
  have h₀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 0)) :
      atTime t (TopCat.finiteCoordinates 0 v) = Finsupp.single 0 t := by
    rw [Subsingleton.elim v 0, map_zero, atTime, map_zero, add_zero]
  refine ⟨_, _, c.cobordism h, rfl, rfl, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨t, p⟩, rfl⟩
    exact ⟨t, t.2, Prod.ext (h₀ t p).symm rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨⟨t, ht⟩, ⟨0, trivial⟩⟩, Prod.ext (h₀ t 0) rfl⟩

/-- A line in `ℝ^∞` is spanned by each of its vectors that is not zero. -/
theorem eq_span (L : TopCat.infiniteGrassmannian 1) {v : ℕ →₀ ℝ} (hv : v ≠ 0) (h : v ∈ L.1) :
    L.1 = Submodule.span ℝ {v} := by
  refine le_antisymm (fun w hw ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, h⟩ : L.1) (by simpa using hv)).1
    (Module.finrank_eq_of_rank_eq L.2) ⟨w, hw⟩
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

/-- **The structure is continuous**: the structures at the ends of a straight interval are joined by
a path over the line of the times. -/
theorem joinedIn_of_interval {θ : C(B, TopCat.infiniteGrassmannian 1)} {x y : Obj θ}
    (f : Cobordism x y)
    (h : Prod.fst '' f.graph = (fun t ↦ Finsupp.single 0 t) '' Icc x.time y.time)
    {p q : (ℕ →₀ ℝ) × B} (hp : p ∈ x.graph) (hq : q ∈ y.graph) :
    JoinedIn {b | (θ b).1 = Submodule.span ℝ {Finsupp.single 0 1}} p.2 q.2 := by
  obtain ⟨N, W, l, -, -, -, hl, hG⟩ := f.exists_lift
  let e (t : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) := t • EuclideanSpace.single 0 1
  have he : Continuous e := by fun_prop
  have hfe : ∀ t, TopCat.finiteCoordinates (N + 1) (e t) = Finsupp.single 0 t := fun t ↦ by
    ext i
    rcases i with _ | i <;> simp [TopCat.finiteCoordinates_apply, e]
  have heW : ∀ t ∈ Icc x.time y.time, e t ∈ W := fun t ht ↦ by
    obtain ⟨q, hq, hqt⟩ := h.ge ⟨t, ht, rfl⟩
    obtain ⟨p, rfl⟩ := hG.le hq
    rw [← TopCat.finiteCoordinates_injective _ (hqt.trans (hfe t).symm)]
    exact p.2
  let γ : C(Icc x.time y.time, B) := l.comp ⟨fun t ↦ ⟨e t, heW t t.2⟩, by fun_prop⟩
  have hγ : ∀ t, (Finsupp.single 0 t.1, γ t) ∈ f.graph := fun t ↦
    hG.ge ⟨⟨e t, heW t t.2⟩, Prod.ext (hfe t) rfl⟩
  have hend : ∀ z : Obj θ, ∀ q ∈ z.graph, (θ q.2).1 = Submodule.span ℝ {Finsupp.single 0 1} :=
    fun z q hq ↦ ((exists_obj_iff.1 ⟨z, rfl, rfl⟩).2.2 q hq).2
  have hfib : ∀ t, (θ (γ t)).1 = Submodule.span ℝ {Finsupp.single 0 1} := by
    rintro ⟨t, ht⟩
    rcases ht.1.eq_or_lt with h₁ | h₁
    · exact hend x _ (f.graph_source.le ⟨hγ ⟨t, ht⟩, by simp [h₁]⟩)
    rcases ht.2.eq_or_lt with h₂ | h₂
    · exact hend y _ (f.graph_target.le ⟨hγ ⟨t, ht⟩, by simp [h₂]⟩)
    have hd : HasDerivAt (fun s ↦ e (t + s)) (e 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add t).smul_const _
    have hT : e 1 ∈ tangentSpace W (e t) := by
      refine mem_tangentSpace_of_hasDerivAt hd (by rw [add_zero]) ?_
      have hc : ContinuousAt (fun s ↦ t + s) 0 := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (Icc_mem_nhds (by simpa) (by simpa))] with s hs
      exact heW _ hs
    have hmem : Finsupp.single 0 1 ∈ (θ (γ ⟨t, ht⟩)).1 :=
      (hl ⟨e t, heW t ht⟩ (by simpa [e] using ⟨h₁, h₂⟩)).ge ⟨_, hT, hfe 1⟩
    exact eq_span _ (by simp) hmem
  have hval : ∀ z ∈ f.graph, ∀ t : Icc x.time y.time, t = z.1 0 → γ t = z.2 := fun z hz t ht ↦ by
    obtain ⟨s, -, hs⟩ := h.le ⟨z, hz, rfl⟩
    have hs' : z.1 = Finsupp.single 0 t.1 := by simp [ht, ← hs]
    exact f.eq_of_mem (hγ t) (hs' ▸ hz)
  have hx := f.graph_source.ge hp
  have hy := f.graph_target.ge hq
  let σ (s : unitInterval) : Icc x.time y.time := ⟨x.time + s * (y.time - x.time), by
    constructor <;> nlinarith [s.2.1, s.2.2, f.time_lt]⟩
  exact ⟨⟨γ.comp ⟨σ, by fun_prop⟩, hval p hx.1 _ (by simpa [σ] using hx.2.symm),
    hval q hy.1 _ (by simpa [σ] using hy.2.symm)⟩, fun s ↦ hfib _⟩

/-- **An oriented interval has the same orientation at both ends.** -/
theorem eq_of_oriented_interval {x y : Obj (TopCat.orientedGrassmannianCover 1).hom}
    (f : Cobordism x y)
    (h : Prod.fst '' f.graph = (fun t ↦ Finsupp.single 0 t) '' Icc x.time y.time)
    {p q} (hp : p ∈ x.graph) (hq : q ∈ y.graph) : p.2 = q.2 := by
  obtain ⟨γ, hγ⟩ := joinedIn_of_interval f h hp hq
  have h₁ := (TopCat.orientedGrassmannianCover.Sanity.isCoveringMap 1).const_of_comp γ.continuous
    (fun s t ↦ Subtype.ext ((hγ s).trans (hγ t).symm)) 0 1
  rwa [γ.source, γ.target] at h₁

/-! ### Manifolds without a structure -/

/-- If `θ` is injective, an object is determined by its time and its manifold. -/
theorem obj_ext (hθ : Function.Injective θ) (ht : x.time = y.time)
    (h : Prod.fst '' x.graph = Prod.fst '' y.graph) : x = y := by
  obtain ⟨N₁, h₁⟩ := x.exists_stage
  obtain ⟨N₂, h₂⟩ := y.exists_stage
  obtain ⟨M₁, l₁, hM₁, hG₁⟩ := h₁ (N₁ + N₂) (by omega)
  obtain ⟨M₂, l₂, hM₂, hG₂⟩ := h₂ (N₁ + N₂) (by omega)
  rw [← ht] at hG₂
  obtain rfl : M₁ = M₂ := by
    refine ((atTime_injective x.time).comp
      (TopCat.finiteCoordinates_injective (N₁ + N₂))).image_injective ?_
    rw [hG₁, hG₂, ← range_comp, ← range_comp] at h
    rw [image_eq_range, image_eq_range]
    exact h
  refine Obj.ext ht (hG₁.trans (Eq.trans ?_ hG₂.symm))
  refine congrArg range (funext fun p ↦ Prod.ext rfl (hθ (Subtype.ext ?_)))
  obtain ⟨q, hq, rfl⟩ : ∃ (q : _) (hq : forgetTime _ q ∈ M₁), ⟨_, hq⟩ = p :=
    ⟨atZero _ p, (forgetTime_atZero p.1).symm ▸ p.2, Subtype.ext (forgetTime_atZero p.1)⟩
  exact ((isSubmersiveOnAt_iff_map_tangentSpace (hM₁ q hq).mem).1 (hM₁ q hq)).2.symm.trans
    ((isSubmersiveOnAt_iff_map_tangentSpace (hM₂ q hq).mem).1 (hM₂ q hq)).2

/-- If `θ` is injective, a cobordism is determined by its manifold. -/
theorem cobordism_ext (hθ : Function.Injective θ) {f g : Cobordism x y}
    (h : Prod.fst '' f.graph = Prod.fst '' g.graph) : f = g := by
  obtain ⟨N₁, h₁⟩ := f.exists_stage
  obtain ⟨N₂, h₂⟩ := g.exists_stage
  obtain ⟨W₁, l₁, -, hW₁, hG₁⟩ := h₁ (N₁ + N₂) (by omega)
  obtain ⟨W₂, l₂, -, hW₂, hG₂⟩ := h₂ (N₁ + N₂) (by omega)
  obtain rfl : W₁ = W₂ := by
    refine (TopCat.finiteCoordinates_injective (N₁ + N₂ + 1)).image_injective ?_
    rw [hG₁, hG₂, ← range_comp, ← range_comp] at h
    rw [image_eq_range, image_eq_range]
    exact h
  refine Cobordism.ext (hG₁.trans (Eq.trans ?_ hG₂.symm))
  refine congrArg range (funext fun p ↦ Prod.ext rfl ?_)
  have hf : (TopCat.finiteCoordinates _ p.1, l₁ p) ∈ f.graph := hG₁.ge ⟨p, rfl⟩
  have hg : (TopCat.finiteCoordinates _ p.1, l₂ p) ∈ g.graph := hG₂.ge ⟨p, rfl⟩
  rcases (f.time_mem hf).1.eq_or_lt with ht | ht
  · exact x.eq_of_mem (f.graph_source.le ⟨hf, ht.symm⟩) (g.graph_source.le ⟨hg, ht.symm⟩)
  rcases (f.time_mem hf).2.eq_or_lt with ht' | ht'
  · exact y.eq_of_mem (f.graph_target.le ⟨hf, ht'⟩) (g.graph_target.le ⟨hg, ht'⟩)
  rw [finiteCoordinates_succ_zero] at ht ht'
  exact hθ (Subtype.ext (((isSubmersiveOnAt_iff_map_tangentSpace p.2).1
    (hW₁ p ⟨ht, ht'⟩)).2.symm.trans ((isSubmersiveOnAt_iff_map_tangentSpace p.2).1
      (hW₂ p ⟨ht, ht'⟩)).2))

/-- The tangent plane at a point of a submanifold, as a point of `BO(d)`, is continuous. -/
theorem continuous_tangentPlane {N : ℕ}
    (X : SubmanifoldSpace (univ : Set (EuclideanSpace ℝ (Fin N))) d) :
    Continuous fun p : X.1 ↦ Published5.tangentPlane X p := by
  have hc : Continuous fun p : X.1 ↦
      (⟨((), p.1), p.2⟩ : {q : Unit × EuclideanSpace ℝ (Fin N) // q.2 ∈ X.1}) :=
    Continuous.subtype_mk (by fun_prop) _
  exact ((Published5.continuous_tangentPlane (f := fun _ : Unit ↦ X) continuous_const).comp
    hc).congr fun _ ↦ rfl

/-- **A submanifold of `ℝ × ℝ^N` that is a product near the walls is a cobordism for `θ = id`.** -/
theorem exists_of_submanifold [NeZero d] {N : ℕ} {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (X : SubmanifoldSpace (univ : Set (EuclideanSpace ℝ (Fin (N + 1)))) d)
    (hX : IsCompact (X.1 ∩ {p | p 0 ∈ Icc a b}))
    (hc : ∀ c ∈ ({a, b} : Set ℝ), ∀ p ∈ X.1, p 0 ∈ Metric.ball c ε → ∀ q, q 0 ∈ Metric.ball c ε →
      forgetTime N q = forgetTime N p → q ∈ X.1) :
    ∃ (x y : Obj (.id (TopCat.infiniteGrassmannian d))) (f : Cobordism x y), x.time = a ∧
      y.time = b ∧
        Prod.fst '' f.graph = TopCat.finiteCoordinates (N + 1) '' (X.1 ∩ {p | p 0 ∈ Icc a b}) := by
  have hO : ∀ U : Set ℝ, IsOpen U → IsOpen {p : EuclideanSpace ℝ (Fin (N + 1)) | p 0 ∈ U} :=
    fun U hU ↦ hU.preimage (by fun_prop)
  have hs : ∀ p : X.1, IsSubmersiveOnAt d X.1 (TopCat.finiteCoordinates (N + 1))
      (Published5.tangentPlane X p).1 p.1 := fun p ↦
    (isSubmersiveOnAt_iff_map_tangentSpace p.2).2 ⟨X.2.2.2 p p.2, rfl⟩
  let l : C(↥(X.1 ∩ {p | p 0 ∈ Icc a b}), TopCat.infiniteGrassmannian d) :=
    ⟨fun p ↦ Published5.tangentPlane X ⟨p.1, p.2.1⟩,
      (continuous_tangentPlane X).comp (continuous_subtype_val.subtype_mk _)⟩
  have hplane : ∀ c ∈ ({a, b} : Set ℝ), ∀ p q : X.1, p.1 0 ∈ Metric.ball c ε →
      q.1 0 ∈ Metric.ball c ε → forgetTime N p = forgetTime N q →
        Published5.tangentPlane X p = Published5.tangentPlane X q := fun c hcc p q hp hq hpq ↦ by
    let M := forgetTime N '' (X.1 ∩ {p | p 0 ∈ Metric.ball c ε})
    have hM : X.1 ∩ {p | p 0 ∈ Metric.ball c ε} =
        forgetTime N ⁻¹' M ∩ {p | p 0 ∈ Metric.ball c ε} := by
      refine ext fun r ↦ and_congr_left fun hr ↦ ⟨fun h ↦ ⟨r, ⟨h, hr⟩, rfl⟩, ?_⟩
      rintro ⟨s, hs, hsr⟩
      exact hc c hcc s hs.1 hs.2 r hr hsr.symm
    have h₁ := (isSubmersiveOnAt_translate hpq ((hs p).congr_inter (hO _ Metric.isOpen_ball) hp
      hM)).congr_inter (hO _ Metric.isOpen_ball) hq hM.symm
    exact Subtype.ext ((isSubmersiveOnAt_iff_map_tangentSpace q.2).1 h₁).2.symm
  have hε' : 0 < min ε (b - a) := lt_min hε (sub_pos.2 hab)
  have hcol : ∀ I ∈ ({Ico a (a + min ε (b - a)), Ioc (b - min ε (b - a)) b} : Set (Set ℝ)),
      I ⊆ Icc a b ∧ ∃ c ∈ ({a, b} : Set ℝ), I ⊆ Metric.ball c ε := by
    have h₁ := min_le_left ε (b - a)
    have h₂ := min_le_right ε (b - a)
    rintro _ (rfl | rfl)
    · refine ⟨fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩, a, .inl rfl, fun t ht ↦ ?_⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · refine ⟨fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩, b, .inr rfl, fun t ht ↦ ?_⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨x, y, f, -, hx, hy, hf⟩ := exists_cobordism (θ := .id _) hab hε' hX (fun p hp ↦ hp.2) l
    (fun p hp ↦ (hs ⟨_, p.2.1⟩).congr_inter (hO _ isOpen_Ioo) hp (ext fun q ↦ and_congr_left
      fun hq ↦ (and_iff_left (Ioo_subset_Icc_self hq)).symm)) fun I hI p hp q hq hqp ↦ by
    obtain ⟨hI₁, c, hcc, hI₂⟩ := hcol I hI
    have hqX := hc c hcc p p.2.1 (hI₂ hp) q (hI₂ hq) hqp
    exact ⟨⟨hqX, hI₁ hq⟩, hplane c hcc ⟨q, hqX⟩ ⟨p, p.2.1⟩ (hI₂ hq) (hI₂ hp) hqp⟩
  refine ⟨x, y, f, hx, hy, ?_⟩
  rw [hf, ← range_comp, image_eq_range]
  rfl

/-- **The sphere bounds a disc**: for `θ = id` there is a cobordism from the empty manifold to the
sphere `S^{d-1}`. -/
theorem exists_disc (d : ℕ) [NeZero d] :
    ∃ (x y : Obj (.id (TopCat.infiniteGrassmannian d))) (_ : Cobordism x y),
      x.graph = ∅ ∧ Prod.fst '' y.graph =
        (fun v ↦ atTime 1 (TopCat.finiteCoordinates d v)) '' Metric.sphere 0 1 := by
  obtain ⟨x, y, f, hx, hy, hf⟩ := exists_of_submanifold (ε := 1 / 3) one_pos (by norm_num)
    (Disc.disc d) Disc.isCompact_disc (by
      rintro _ (rfl | rfl) p hp hpt q hq hqp <;> rw [Real.ball_eq_Ioo] at hpt hq
      · exact absurd hp (Disc.notMem_disc_of_lt (by linarith [hpt.2]))
      · rw [Disc.mem_disc_iff_of_ge (by linarith [hpt.1])] at hp
        rwa [Disc.mem_disc_iff_of_ge (by linarith [hq.1]), hqp])
  refine ⟨x, y, f, (image_eq_empty (f := Prod.fst)).1 ?_, Subset.antisymm ?_ ?_⟩
  · rw [← f.graph_source]
    refine (image_inter_preimage Prod.fst f.graph {q | q 0 = x.time}).trans ?_
    rw [hf, hx]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨p, hp, rfl⟩, hp₀⟩
    rw [mem_ofPred_eq, finiteCoordinates_succ_zero] at hp₀
    exact Disc.notMem_disc_of_lt (by norm_num [hp₀]) hp.1
  · rw [← f.graph_target]
    refine (image_inter_preimage Prod.fst f.graph {q | q 0 = y.time}).trans_subset ?_
    rw [hf, hy]
    rintro _ ⟨⟨p, hp, rfl⟩, hp₁⟩
    rw [mem_ofPred_eq, finiteCoordinates_succ_zero] at hp₁
    exact ⟨_, (Disc.mem_disc_iff_of_ge (by norm_num [hp₁])).1 hp.1, atTime_forgetTime hp₁⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [← hy, ← f.mem_target_iff, hf, hy]
    let p := atZero d v + EuclideanSpace.single 0 1
    have hp₁ : p 0 = 1 := by simp [p, atZero]
    have hp : forgetTime d p = v := by
      ext i
      simp [p, atZero, forgetTime_apply]
    refine ⟨p, ⟨(Disc.mem_disc_iff_of_ge (by norm_num [hp₁])).2 (hp ▸ hv), by simp [hp₁]⟩, ?_⟩
    rw [← atTime_forgetTime hp₁, hp]

/-! ### The category of `GMTW.nerve` -/

/-- **The objects are those of `GMTW.nerve`.** -/
theorem isObject_iff {a : ℝ} {G : Set ((ℕ →₀ ℝ) × B)} :
    GMTW.IsObject θ (a, G) ↔ ∃ x : Obj θ, x.time = a ∧ x.graph = G :=
  CobordismCategory.isObject_iff

/-- **The morphisms of `GMTW.nerve` that are no identities are the cobordisms whose `θ`-structure is
constant near the walls.** -/
theorem isMorphism_iff [NeZero d] {a b : ℝ} {G : Set ((ℕ →₀ ℝ) × B)} :
    GMTW.IsMorphism θ ((a, b), G) ↔ ∃ (x y : Obj θ) (f : Cobordism x y),
      f.IsCollared ∧ x.time = a ∧ y.time = b ∧ f.graph = G :=
  CobordismCategory.isMorphism_iff

/-! ### The category of `CobordismProgram.cobordismNerve` -/

section CobordismProgram

open CobordismProgram

/-- The points at which a bundle map sends each tangent vector to itself. -/
theorem exists_mem_liftGraph {G : Set ((ℕ →₀ ℝ) × B)} {v : ℕ → ℝ} {t : ℝ} {b : B} :
    (∃ z ∈ StrictLift.liftGraph θ G, z.1.1.1 = v ∧ graphTime z = t ∧ z.2.proj = b) ↔
      ∃ p : ℕ →₀ ℝ, (p, b) ∈ G ∧ p 0 = t ∧ ∀ n, p (n + 1) = v n := by
  constructor
  · rintro ⟨z, ⟨⟨p, hp, hpz⟩, -⟩, rfl, rfl, rfl⟩
    exact ⟨p, hp, congrFun hpz 0, fun n ↦ congrFun hpz (n + 1)⟩
  · rintro ⟨p, hp, rfl, hv⟩
    refine ⟨((((fun n ↦ p (n + 1)), (fun _ ↦ p 0), ExtSimplex.vertex 0), (0, 0)), ⟨b, 0⟩),
      ⟨⟨p, hp, ?_⟩, ?_⟩, funext hv, rfl, rfl⟩ <;> funext n <;> cases n <;> rfl

/-- **The objects are those of `CobordismProgram.cobordismNerve`.** There the structures are bundle
maps to `θ^*γ_d`. They are the lifts through the space of frames that replaces `θ`, with the same
map to `B`. -/
theorem exists_equiv_cobObj [NeZero d] :
    ∃ e : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0 ≃ Obj (Topological.frames θ),
      ∀ A, (e A).time = A.time (ExtSimplex.vertex 0) ∧ ∀ (v : ℕ → ℝ) (b : B),
        (∃ z ∈ A.cylinder, z.1.1.1 = v ∧ z.2.proj = b) ↔
          ∃ q ∈ (e A).graph, (∀ n, q.1 (n + 1) = v n) ∧ q.2.1.1 = b := by
  let o (x : Obj (Topological.frames θ)) : GMTW.ObjectSpace (Topological.frames θ) :=
    ⟨(x.time, x.graph), isObject_iff.2 ⟨x, rfl, rfl⟩⟩
  have ho : Function.Bijective o := by
    refine ⟨fun x y h ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      exact Obj.ext h₁ h₂
    · obtain ⟨x, h₁, h₂⟩ := isObject_iff.1 q.2
      exact ⟨x, Subtype.ext (Prod.ext h₁ h₂)⟩
  have hg : Function.Bijective fun q : GMTW.ObjectSpace (Topological.frames θ) ↦
      (StrictLift.object q.2).changeBundle (StrictLifts.continuous_fromFrames θ)
        (StrictLifts.exists_fromFrames θ) :=
    ⟨fun q q' h ↦ (CobordismCategorySanity.existsUnique_objectSpace θ _).unique h rfl,
      fun A ↦ (CobordismCategorySanity.existsUnique_objectSpace θ A).exists⟩
  refine ⟨(Equiv.ofBijective _ (hg.comp ho)).symm, fun A ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (hg.comp ho).surjective A
  rw [Equiv.ofBijective_symm_apply_apply]
  refine ⟨rfl, fun v b ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl, rfl⟩
    obtain ⟨p, hp, -, hv⟩ := exists_mem_liftGraph.1 ⟨z, hz, rfl, rfl, rfl⟩
    exact ⟨_, hp, fun n ↦ (Finsupp.update_apply _ _ _ _).trans
      ((if_neg n.succ_ne_zero).trans (hv n)), rfl⟩
  · rintro ⟨q, hq, hv, rfl⟩
    obtain ⟨z, hz, h₁, -, h₂⟩ := (exists_mem_liftGraph (θ := Topological.frames θ)
      (G := StrictLift.cylinderOf (x.time, x.graph))).2 ⟨q.1, by
        change (q.1.update 0 x.time, q.2) ∈ x.graph
        rwa [← x.time_eq hq, Finsupp.update_self], rfl, hv⟩
    exact ⟨_, ⟨z, hz, rfl⟩, h₁, congrArg (fun e ↦ e.1.1) h₂⟩

/-- **The cobordisms are bordisms of `CobordismProgram.cobordismNerve`** if their structure is
constant near the walls. -/
theorem exists_bordism [NeZero d] {x y : Obj θ} (f : Cobordism x y) (hf : f.IsCollared) :
    ∃ (A A' : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) (W : Bordism A A'),
      A.time (ExtSimplex.vertex 0) = x.time ∧ A'.time (ExtSimplex.vertex 0) = y.time ∧
        ∀ (v : ℕ → ℝ) (t : ℝ) (b : B),
          (∃ z ∈ W.graph, z.1.1.1 = v ∧ graphTime z = t ∧ z.2.proj = b) ↔
            ∃ p : ℕ →₀ ℝ, (p, b) ∈ f.graph ∧ p 0 = t ∧ ∀ n, p (n + 1) = v n := by
  have h (a : ℝ) : GMTW.restrict f.graph a a = f.graph ∩ {q | q.1 0 = a} := by
    simp [GMTW.restrict, GMTW.time]
  exact ⟨_, _, StrictLift.bordism (isObject_iff.2 ⟨x, rfl, rfl⟩) (isObject_iff.2 ⟨y, rfl, rfl⟩)
    (isMorphism_iff.2 ⟨x, y, f, hf, rfl, rfl, rfl⟩) ((h _).trans f.graph_source)
    ((h _).trans f.graph_target), rfl, rfl, fun _ _ _ ↦ exists_mem_liftGraph⟩

end CobordismProgram

end

end ComparisonTheorems.CobordismCategory.Sanity
