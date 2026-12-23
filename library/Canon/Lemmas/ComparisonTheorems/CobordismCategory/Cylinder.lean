import Canon.CobordismProgram.CobordismCategory.Embedded

/-!
# Cylinders in the cobordism category

A closed manifold `M` of dimension `d - 1` with a `θ`-structure on `ℝ × M` gives an object of `C_θ`
at each time, and a morphism `[a₀, a₁] × M` for `a₀ < a₁`. Its `θ`-structure may move with the time.

For `θ : BO(1) × ℝ → BO(1)` an example is a point with a label in `ℝ` that depends on the time.
-/

open CategoryTheory Set HigherBord

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

variable (θ) in
/-- A closed submanifold `M` of `ℝ^N` with a `θ`-structure on `ℝ × M`. -/
structure Cylinder (N : ℕ) where
  /-- The manifold. -/
  base : Set (EuclideanSpace ℝ (Fin N))
  isCompact : IsCompact base
  isSubmanifold : IsSubmanifold (d - 1) base
  eq_empty : d = 0 → base = ∅
  /-- The `θ`-structure. -/
  lift : C(ℝ × base, B)
  lift_eq : ∀ t p, (θ (lift (t, p))).1 = Submodule.span ℝ {Finsupp.single 0 1} ⊔
    (tangentSpace base p.1).map (Finsupp.lmapDomain ℝ ℝ Nat.succ ∘ₗ TopCat.finiteCoordinates N)

namespace Cylinder

variable {N : ℕ} (c : Cylinder θ N) {t a₀ a₁ : ℝ} {v : ℕ →₀ ℝ} {b : B}

/-- The cylinder at one time. -/
def slice (t : ℝ) : Obj θ where
  time := t
  graph := range fun p : c.base ↦ (atTime t (TopCat.finiteCoordinates N p), c.lift (t, p))
  exists_lift := ⟨N, c.base, ⟨fun p ↦ c.lift (t, p), by fun_prop⟩, c.isCompact, c.isSubmanifold,
    c.eq_empty, c.lift_eq t, rfl⟩

variable (a₀ a₁) in
/-- The graph of the `θ`-structure between two times. -/
def slab : Set ((ℕ →₀ ℝ) × B) :=
  range fun p : Icc a₀ a₁ × c.base ↦
    (atTime p.1 (TopCat.finiteCoordinates N p.2), c.lift (p.1, p.2))

/-- The points of the cylinder at one time are the points of `M` with their labels then. -/
theorem mem_slice_iff : (atTime t v, b) ∈ (c.slice t).graph ↔
    ∃ p : c.base, TopCat.finiteCoordinates N p = v ∧ c.lift (t, p) = b :=
  exists_congr fun _ ↦ Prod.ext_iff.trans (and_congr_left' (atTime_injective t).eq_iff)

/-- The points of the cylinder between two times are its points at the times between them. -/
theorem mem_slab_iff : (atTime t v, b) ∈ c.slab a₀ a₁ ↔
    t ∈ Icc a₀ a₁ ∧ (atTime t v, b) ∈ (c.slice t).graph := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨ht, p, hp⟩ ↦ ⟨⟨⟨t, ht⟩, p⟩, hp⟩⟩
  obtain rfl : (p.1 : ℝ) = t := by
    simpa only [atTime_zero] using DFunLike.congr_fun (congrArg Prod.fst hp) 0
  exact ⟨p.1.2, p.2, hp⟩

/-- A cylinder is a manifold with a `θ`-structure between two times. -/
theorem exists_lift_slab : ∃ (N : ℕ) (W : Set (EuclideanSpace ℝ (Fin (N + 1)))) (l : C(W, B)),
    IsCompact W ∧ (∀ p ∈ W, p 0 ∈ Icc a₀ a₁) ∧ IsSubmanifold d (W ∩ {p | p 0 ∈ Ioo a₀ a₁}) ∧
    (∀ p : W, p.1 0 ∈ Ioo a₀ a₁ →
      (θ (l p)).1 = (tangentSpace W p.1).map (TopCat.finiteCoordinates (N + 1))) ∧
    c.slab a₀ a₁ = range fun p : W ↦ (TopCat.finiteCoordinates (N + 1) p, l p) := by
  let W : Set (EuclideanSpace ℝ (Fin (N + 1))) := {p | p 0 ∈ Icc a₀ a₁ ∧ forgetTime N p ∈ c.base}
  let l : C(W, B) := ⟨fun p ↦ c.lift (p.1 0, ⟨_, p.2.2⟩), by fun_prop⟩
  let f (q : ℝ × EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin (N + 1)) :=
    WithLp.toLp 2 (Fin.cons q.1 q.2.ofLp)
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hW : W = f '' Icc a₀ a₁ ×ˢ c.base := by
    refine Subset.antisymm (fun p hp ↦ ⟨(p 0, forgetTime N p), hp, ?_⟩)
      (image_subset_iff.2 fun _ h ↦ h)
    ext i
    cases i using Fin.cases <;> rfl
  have hO : IsOpen {p : EuclideanSpace ℝ (Fin (N + 1)) | p 0 ∈ Ioo a₀ a₁} :=
    isOpen_Ioo.preimage (by fun_prop)
  have key := (isSubmanifold_and_tangentSpace_iff (W := W) (d := d)
    (V := fun p ↦ (θ (l p)).1) hO).2 fun p hp ↦ by
      have h₁ := isSubmersiveOnAt_cylinder c.isSubmanifold
        (fun hd ↦ (c.eq_empty hd).le p.2.2) p.2.2
      rw [← c.lift_eq (p.1 0) ⟨_, p.2.2⟩] at h₁
      refine h₁.congr_inter hO hp (Set.ext fun q ↦ and_congr_left fun hq ↦ ?_)
      exact ⟨fun h ↦ ⟨Ioo_subset_Icc_self hq, h⟩, fun h ↦ h.2⟩
  refine ⟨N, W, l, hW ▸ (isCompact_Icc.prod c.isCompact).image hf, fun p hp ↦ hp.1, key.1, key.2,
    ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨⟨f (p.1, p.2), p.1.2, p.2.2⟩, Prod.ext (atTime_forgetTime rfl).symm rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨⟨⟨_, p.2.1⟩, ⟨_, p.2.2⟩⟩, Prod.ext (atTime_forgetTime rfl) rfl⟩

/-- The cylinder between two times meets the wall at a time between them in the slice. -/
theorem slab_inter_eq_slice (ht : t ∈ Icc a₀ a₁) :
    c.slab a₀ a₁ ∩ {q | q.1 0 = t} = (c.slice t).graph := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨p, rfl⟩, hp⟩
    obtain rfl : (p.1 : ℝ) = t := (atTime_zero _ _).symm.trans hp
    exact ⟨p.2, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨⟨⟨⟨t, ht⟩, p⟩, rfl⟩, atTime_zero _ _⟩

/-- The morphism `[a₀, a₁] × M`. -/
def cobordism (h : a₀ < a₁) : Cobordism (c.slice a₀) (c.slice a₁) where
  graph := c.slab a₀ a₁
  time_lt := h
  exists_lift := c.exists_lift_slab
  graph_source := c.slab_inter_eq_slice (left_mem_Icc.2 h.le)
  graph_target := c.slab_inter_eq_slice (right_mem_Icc.2 h.le)
  exists_collars := by
    have key (t) (ht : t ∈ Icc a₀ a₁) (v) : atTime t v ∈ Prod.fst '' c.slab a₀ a₁ ↔
        v ∈ TopCat.finiteCoordinates N '' c.base := by
      constructor
      · rintro ⟨⟨_, b⟩, hb, rfl⟩
        obtain ⟨p, hp, -⟩ := c.mem_slice_iff.1 (c.mem_slab_iff.1 hb).2
        exact ⟨p, p.2, hp⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(_, c.lift (t, ⟨p, hp⟩)), ⟨(⟨t, ht⟩, ⟨p, hp⟩), rfl⟩, rfl⟩
    refine ⟨a₁ - a₀, sub_pos.2 h, fun v ↦ ⟨fun t (ht : t ∈ Ico a₀ (a₀ + (a₁ - a₀))) ↦ ?_,
      fun t (ht : t ∈ Ioc (a₁ - (a₁ - a₀)) a₁) ↦ ?_⟩⟩
    · exact (key t ⟨ht.1, by linarith [ht.2]⟩ v).trans (key _ (left_mem_Icc.2 h.le) v).symm
    · exact (key t ⟨by linarith [ht.1], ht.2⟩ v).trans (key _ (right_mem_Icc.2 h.le) v).symm

end Cylinder

/-- The line of the times, as a point of `BO(1)`. -/
def timeLine : TopCat.infiniteGrassmannian 1 :=
  ⟨Submodule.span ℝ {Finsupp.single 0 1}, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton (by simp), Nat.cast_one]⟩

/-- The structures of `BO(1) × ℝ → BO(1)` are real functions. So a single point with a number that
changes with the time is a cylinder. -/
def labelledPoint (g : C(ℝ, ℝ)) :
    Cylinder (ContinuousMap.fst :
      C(TopCat.infiniteGrassmannian 1 × ℝ, TopCat.infiniteGrassmannian 1)) 0 where
  base := univ
  isCompact := isCompact_univ
  isSubmanifold p _ := ⟨0, 0, by simp, contDiff_const, fun y ↦ ⟨0, Subsingleton.elim _ _⟩, univ,
    isOpen_univ, trivial, by ext; simp⟩
  eq_empty h := by simp at h
  lift := ⟨fun p ↦ (timeLine, g p.1), by fun_prop⟩
  lift_eq t p := by
    refine (sup_eq_left.2 ?_).symm
    rintro _ ⟨v, -, rfl⟩
    rw [Subsingleton.elim v 0, map_zero]
    exact zero_mem _

/-- The labelled point at one time. -/
theorem graph_slice_labelledPoint (g : C(ℝ, ℝ)) (t : ℝ) :
    ((labelledPoint g).slice t).graph = {(Finsupp.single 0 t, timeLine, g t)} := by
  have : Nonempty (labelledPoint g).base := ⟨⟨0, trivial⟩⟩
  refine range_eq_singleton_iff.2 fun p ↦ Prod.ext ?_ rfl
  rw [Subsingleton.elim p.1 0, map_zero, atTime, map_zero, add_zero]

end ComparisonTheorems.CobordismCategory
