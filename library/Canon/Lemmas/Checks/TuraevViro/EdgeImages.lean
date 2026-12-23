/-
The edges of a triangulation by glued tetrahedra as subsets of the space.
-/
import Canon.TuraevViro.GluedTetrahedra

/-!
# The edges of a triangulation by glued tetrahedra

The edges of a triangulation of a space `M` by glued tetrahedra are the images in `M` of the edges
of the tetrahedra, not those of the truncation triangles: two edges of tetrahedra give one edge of
the triangulation exactly when their interiors have the same image, and otherwise the two images are
disjoint.

## Main definitions

* `Checks.GluedTetrahedra.openEdge`: the image in `M` of the interior of an edge.

## Main results

* `Checks.GluedTetrahedra.edge_eq_edge_iff`, `Checks.GluedTetrahedra.disjoint_openEdge`
-/

open Set TuraevViro

namespace Checks.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M) {t t' : T.Tet}
  {s s' : TetEdge}

/-- The image in `M` of a point of a tetrahedron. -/
def point (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) : M :=
  T.homeo (Quot.mk _ p)

/-- The image in `M` of the interior of the edge `s` of the tetrahedron `t`. -/
def openEdge (t : T.Tet) (s : TetEdge) : Set M :=
  {m | ∃ x, point T ⟨t, x⟩ = m ∧ ∀ a, (x : Fin 4 → ℝ) a ≠ 0 ↔ a ∈ s.1}

/-- The edges of the triangulation in whose interiors a point lies. -/
def edgesAt (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) : Set T.Edge :=
  {e | ∃ s : TetEdge, T.edge p.1 s = e ∧ ∀ a, (p.2 : Fin 4 → ℝ) a ≠ 0 ↔ a ∈ s.1}

/-- Two points that are glued lie in the interiors of the same edges of the triangulation. -/
theorem edgesAt_eq {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : GlueStep T.side T.perm T.ideal p q) : edgesAt T p = edgesAt T q := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  have h5 : ∀ b, (q.2 : Fin 4 → ℝ) (T.perm f b) = (p.2 : Fin 4 → ℝ) b := fun b => by
    rw [h4, Function.comp_apply, Equiv.symm_apply_apply]
  ext e
  constructor
  · rintro ⟨s, rfl, hs⟩
    refine ⟨⟨s.1.image (T.perm f), (Finset.card_image_of_injective _ (T.perm f).injective).trans
      s.2⟩, (Quot.sound ⟨f, h1, fun ha => (hs _).2 ha h2, h3, rfl⟩).symm, fun a => ?_⟩
    obtain ⟨b, rfl⟩ := (T.perm f).surjective a
    rw [h5, hs, (T.perm f).injective.mem_finset_image]
  · rintro ⟨s, rfl, hs⟩
    refine ⟨⟨s.1.image (T.perm f).symm, (Finset.card_image_of_injective _
      (T.perm f).symm.injective).trans s.2⟩, Quot.sound ⟨f, h1, fun ha => ?_, h3, ?_⟩, fun a => ?_⟩
    · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 ha
      refine (hs b).2 hb ?_
      rw [← (T.perm f).apply_symm_apply b, h5, e, h2]
    · rw [Finset.image_image]
      simp
    · rw [← h5, hs, Finset.mem_image]
      exact ⟨fun h => ⟨_, h, (T.perm f).symm_apply_apply a⟩, fun ⟨b, hb, e⟩ => by
        rwa [← e, Equiv.apply_symm_apply]⟩

/-- Two edges of tetrahedra whose interiors have a common image point give one edge. -/
theorem edge_eq_edge_of_mem {m : M} (h : m ∈ openEdge T t s) (h' : m ∈ openEdge T t' s') :
    T.edge t s = T.edge t' s' := by
  obtain ⟨x, rfl, hx⟩ := h
  obtain ⟨x', e, hx'⟩ := h'
  have h1 : edgesAt T ⟨t', x'⟩ = edgesAt T ⟨t, x⟩ :=
    congrArg (Quot.lift (edgesAt T) fun _ _ => edgesAt_eq T) (T.homeo.injective e)
  obtain ⟨r, hr, hr'⟩ := h1.ge ⟨s, rfl, hx⟩
  obtain rfl : r = s' := Subtype.ext (Finset.ext fun a => (hr' a).symm.trans (hx' a))
  exact hr.symm

/-- **Different edges of the triangulation have disjoint interiors.** -/
theorem disjoint_openEdge (h : T.edge t s ≠ T.edge t' s') :
    Disjoint (openEdge T t s) (openEdge T t' s') :=
  disjoint_left.2 fun _ hm hm' => h (edge_eq_edge_of_mem T hm hm')

/-- The midpoint of an edge is not cut off. -/
theorem nonempty_openEdge (t : T.Tet) (s : TetEdge) : (openEdge T t s).Nonempty := by
  refine ⟨_, ⟨fun a => if a ∈ s.1 then 1 / 2 else 0, ⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩, rfl,
    fun a => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, s.2]
    norm_num
  · dsimp only
    split_ifs <;> norm_num
  · dsimp only
    split_ifs with h <;> simp [h]

/-- The two sides of a face have the same points. -/
theorem comp_perm_mem_iff (f : T.Face) {y : Fin 4 → ℝ} (h : y (T.side (f, true)).2 = 0) :
    y ∘ T.perm f ∈ truncatedTetrahedron (T.ideal (T.side (f, false)).1) ↔
      y ∈ truncatedTetrahedron (T.ideal (T.side (f, true)).1) := by
  refine and_congr (and_congr ((T.perm f).forall_congr fun b => Iff.rfl) ?_) ?_
  · rw [← Equiv.sum_comp (T.perm f) y]
    rfl
  · refine (T.perm f).forall_congr fun b => ?_
    by_cases hb : b = (T.side (f, false)).2
    · rw [hb, Function.comp_apply, T.perm_apex, h]
      norm_num
    · rw [T.ideal_perm f b hb]
      rfl

/-- **The edges of the triangulation are the images of the edges of the tetrahedra**: two edges of
tetrahedra give one edge exactly when their interiors have one image. -/
theorem edge_eq_edge_iff : T.edge t s = T.edge t' s' ↔ openEdge T t s = openEdge T t' s' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine congrArg (Quot.lift (fun x : T.Tet × TetEdge => openEdge T x.1 x.2) ?_) h
    rintro ⟨_, s⟩ ⟨_, s'⟩ ⟨f, rfl, h2, rfl, h4⟩
    have h5 : ∀ b, b ∈ s.1 ↔ T.perm f b ∈ s'.1 := fun b => by
      rw [h4, (T.perm f).injective.mem_finset_image]
    have key {x : truncatedTetrahedron (T.ideal (T.side (f, false)).1)}
        {y : truncatedTetrahedron (T.ideal (T.side (f, true)).1)}
        (hx : (x : Fin 4 → ℝ) (T.side (f, false)).2 = 0)
        (e : (y : Fin 4 → ℝ) ∘ T.perm f = x) : point T ⟨_, x⟩ = point T ⟨_, y⟩ :=
      congrArg T.homeo (Quot.sound ⟨f, rfl, hx, rfl, by
        rw [← e, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩)
    ext m
    constructor
    · rintro ⟨x, rfl, hx⟩
      have hx' := not_not.1 (mt (hx _).1 h2)
      have e : ((x : Fin 4 → ℝ) ∘ (T.perm f).symm) ∘ T.perm f = x := by
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      refine ⟨⟨(x : Fin 4 → ℝ) ∘ (T.perm f).symm, (comp_perm_mem_iff T f ?_).1 (e.symm ▸ x.2)⟩,
        (key hx' e).symm, fun a => ?_⟩
      · rw [← T.perm_apex, Function.comp_apply, Equiv.symm_apply_apply, hx']
      · obtain ⟨b, rfl⟩ := (T.perm f).surjective a
        exact (not_congr (congrArg (· = 0) (congrFun e b)).to_iff).trans ((hx b).trans (h5 b))
    · rintro ⟨y, rfl, hy⟩
      have hy' : (y : Fin 4 → ℝ) (T.side (f, true)).2 = 0 := by
        rw [← T.perm_apex, ← not_not (a := _ = _), ← ne_eq, hy, ← h5]
        exact h2
      exact ⟨⟨_, (comp_perm_mem_iff T f hy').2 y.2⟩,
        key ((congrArg _ (T.perm_apex f)).trans hy') rfl, fun a => (hy _).trans (h5 a).symm⟩
  · obtain ⟨m, hm⟩ := nonempty_openEdge T t s
    exact edge_eq_edge_of_mem T hm (h ▸ hm)

end Checks.GluedTetrahedra
