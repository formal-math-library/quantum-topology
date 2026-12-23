/-
Systems that contain a copy of a model ball.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ModelBall
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face

/-!
# Copies of a model ball

The systems of a model ball may sit in larger systems: the interior of the ball is carried
injectively off the free faces, and the tetrahedra outside, the gluing to them and their colours
do not depend on the system of the model.  The free faces of the model and the faces outside are
the placed faces; near their barycentres all the systems agree.

## Main definitions

* `DefectTQFT.ModelBall.Placement`: such copies.
* `DefectTQFT.ModelBall.Placement.carry`: the copy of the ball as a map of space.

## Main results

* `DefectTQFT.ModelBall.Placement.exists_inner_of_chart_eq_carry`: the copy of the interior meets
  only the tetrahedra of the model.
* `DefectTQFT.ModelBall.Placement.eventually_faceMap_place`: the germs at the placed faces.
-/

open Set Function Filter Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT

theorem TetraSystem.spaceChart_mem_interior_iff {K : Set (ℝ × ℝ × ℝ)}
    (T : TetraSystem K (Subtype.val ⁻¹' frontier K)) (t : Fin T.card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openStar) :
    T.spaceChart t p ∈ interior K ↔ ∀ j, DualModel.bary p j = 0 → T.mate (t, j) ≠ none := by
  have hK : T.spaceChart t p ∈ K := (T.chart t p).2
  have h := T.chart_mem_iff (t := t) hp
  rw [← self_sdiff_frontier K, Set.mem_sdiff]
  simp only [hK, true_and]
  exact (not_congr h).trans (by simp)

theorem TetraSystem.spaceSew_mem_interior {K : Set (ℝ × ℝ × ℝ)}
    {T : TetraSystem K (Subtype.val ⁻¹' frontier K)} {a b : Fin T.card × Fin 4}
    (h : T.mate a = some b) {w : ℝ × ℝ × ℝ} (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) :
    T.spaceSew a b w ∈ interior K := by
  rw [← self_sdiff_frontier K]
  exact ⟨(T.sew a b w).2, TetraSystem.sew_notMem h hw⟩

namespace ModelBall

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n : ℕ}

theorem nonempty_space (M : ModelBall C ι n) : M.space.Nonempty := by
  refine ⟨M.chart 0, interior_subset (M.mapsTo_chart (M.column_subset ?_))⟩
  simp [DGGPR.Spanning.column, RibbonGraphB.unitSquare]

/-- Numberings of the tetrahedra inside and outside number the free faces of the model and the
faces outside. -/
def placeFace (M : ModelBall C ι n) (i : ι) {N m : ℕ} (inner : Fin (M.system i).card → Fin N)
    (outside : Fin m → Fin N) : Fin n ⊕ (Fin m × Fin 4) → Fin N × Fin 4 :=
  Sum.elim (fun k => (inner (M.outer i k).1, (M.outer i k).2)) fun x => (outside x.1, x.2)

/-- Systems in `W` that contain the systems of a model ball, with `m` tetrahedra outside which
they have in common. -/
structure Placement (M : ModelBall C ι n) (W : Type) [TopologicalSpace W] (B : Set W) (m : ℕ) where
  /-- The systems. -/
  system : ι → TetraSystem W B
  /-- The copy of the ball. -/
  embed : C(M.space, W)
  injOn_embed : InjOn embed (Subtype.val ⁻¹' interior M.space)
  embed_notMem : ∀ y : M.space, (y : ℝ × ℝ × ℝ) ∈ interior M.space → embed y ∉ B
  /-- The tetrahedra of the model. -/
  inner : ∀ i, Fin (M.system i).card ↪ Fin (system i).card
  /-- The other tetrahedra. -/
  outside : ∀ i, Fin m ↪ Fin (system i).card
  range_outside : ∀ i, range (outside i) = (range (inner i))ᶜ
  cell_inner : ∀ i t y, (system i).cell (inner i t) y = embed ((M.system i).cell t y)
  positive_inner : ∀ i t, (system i).positive (inner i t) = (M.system i).positive t
  cell_outside : ∀ i i' x, (system i).cell (outside i x) = (system i').cell (outside i' x)
  positive_outside : ∀ i i' x,
    (system i).positive (outside i x) = (system i').positive (outside i' x)
  /-- Faces glued in the model are glued. -/
  mate_inner : ∀ i a b, (M.system i).mate a = some b →
    (system i).mate (inner i a.1, a.2) = some (inner i b.1, b.2)
  /-- The gluing of the placed faces. -/
  glue : Fin n ⊕ (Fin m × Fin 4) → Option (Fin n ⊕ (Fin m × Fin 4))
  mate_place : ∀ i x, (system i).mate (M.placeFace i (inner i) (outside i) x) =
    (glue x).map (M.placeFace i (inner i) (outside i))
  /-- The colours. -/
  data : ∀ i, (system i).DualData C
  obj_inner : ∀ i t j, (data i).obj (inner i t, j) = (M.data i).obj (t, j)
  coupon_inner : ∀ i t, Arrow.mk ((data i).coupon (inner i t)) = Arrow.mk ((M.data i).coupon t)
  obj_outside : ∀ i i' x j, (data i).obj (outside i x, j) = (data i').obj (outside i' x, j)
  coupon_outside : ∀ i i' x,
    Arrow.mk ((data i).coupon (outside i x)) = Arrow.mk ((data i').coupon (outside i' x))

namespace Placement

variable {M : ModelBall C ι n} {W : Type} [TopologicalSpace W] {B : Set W} {m : ℕ}
  (P : M.Placement W B m)

/-- The placed faces. -/
abbrev place (i : ι) : Fin n ⊕ (Fin m × Fin 4) → Fin (P.system i).card × Fin 4 :=
  M.placeFace i (P.inner i) (P.outside i)

/-- The copy of the ball as a map of space, a constant outside the ball. -/
def carry : ℝ × ℝ × ℝ → W :=
  extend Subtype.val P.embed fun _ => P.embed ⟨_, M.nonempty_space.some_mem⟩

@[simp]
theorem carry_coe (y : M.space) : P.carry y = P.embed y :=
  Subtype.val_injective.extend_apply _ _ _

theorem continuousOn_carry : ContinuousOn P.carry M.space := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact P.embed.continuous.congr fun y => (P.carry_coe y).symm

theorem injOn_carry : InjOn P.carry (interior M.space) := fun x hx y hy h => by
  rw [← Subtype.coe_mk x (interior_subset hx), ← Subtype.coe_mk y (interior_subset hy),
    carry_coe, carry_coe] at h
  exact congrArg Subtype.val (P.injOn_embed hx hy h)

theorem carry_notMem {p : ℝ × ℝ × ℝ} (hp : p ∈ interior M.space) : P.carry p ∉ B := by
  rw [← Subtype.coe_mk p (interior_subset hp), carry_coe]
  exact P.embed_notMem _ hp

theorem chart_inner (i : ι) (t : Fin (M.system i).card) :
    (P.system i).chart (P.inner i t) = P.carry ∘ (M.system i).spaceChart t := by
  funext p
  show _ = P.carry ((M.system i).chart t p : ℝ × ℝ × ℝ)
  rw [carry_coe]
  unfold TetraSystem.chart
  split <;> exact P.cell_inner i t _

theorem sew_inner (i : ι) (a b : Fin (M.system i).card × Fin 4) :
    (P.system i).sew (P.inner i a.1, a.2) (P.inner i b.1, b.2) =
      P.carry ∘ (M.system i).spaceSew a b := by
  funext w
  show _ = P.carry ((M.system i).sew a b w : ℝ × ℝ × ℝ)
  rw [carry_coe]
  simp only [TetraSystem.sew, P.chart_inner]
  split <;> exact P.carry_coe _

theorem chart_outside (i i' : ι) (x : Fin m) :
    (P.system i).chart (P.outside i x) = (P.system i').chart (P.outside i' x) := by
  funext p
  unfold TetraSystem.chart
  split <;> rw [P.cell_outside i i']

theorem exists_inner_or_outside (i : ι) (t : Fin (P.system i).card) :
    (∃ s, t = P.inner i s) ∨ ∃ x, t = P.outside i x := by
  by_cases h : t ∈ range (P.inner i)
  · obtain ⟨s, rfl⟩ := h
    exact Or.inl ⟨s, rfl⟩
  · rw [← mem_compl_iff, ← P.range_outside] at h
    obtain ⟨x, rfl⟩ := h
    exact Or.inr ⟨x, rfl⟩

theorem inner_ne_outside (i : ι) (s : Fin (M.system i).card) (x : Fin m) :
    P.inner i s ≠ P.outside i x := fun h =>
  (P.range_outside i).subset ⟨x, rfl⟩ ⟨s, h⟩

/-- A face is placed or glued inside the model. -/
theorem exists_place_or_inner (i : ι) (a : Fin (P.system i).card × Fin 4) :
    (∃ x, a = P.place i x) ∨ ∃ b c, (M.system i).mate b = some c ∧ a = (P.inner i b.1, b.2) := by
  obtain ⟨t, j⟩ := a
  rcases P.exists_inner_or_outside i t with ⟨s, rfl⟩ | ⟨x, rfl⟩
  · cases h : (M.system i).mate (s, j) with
    | none =>
      obtain ⟨k, hk⟩ := (M.mate_eq_none_iff i (s, j)).1 h
      exact Or.inl ⟨Sum.inl k, by simp [placeFace, hk]⟩
    | some b => exact Or.inr ⟨(s, j), b, h, rfl⟩
  · exact Or.inl ⟨Sum.inr (x, j), rfl⟩

/-- A placed face is not glued inside the model. -/
theorem mate_eq_none_of_place {i : ι} {x : Fin n ⊕ (Fin m × Fin 4)}
    {b : Fin (M.system i).card × Fin 4} (h : P.place i x = (P.inner i b.1, b.2)) :
    (M.system i).mate b = none := by
  rcases x with k | x
  · simp only [place, placeFace, Sum.elim_inl, Prod.mk.injEq,
      (P.inner i).injective.eq_iff] at h
    exact (M.mate_eq_none_iff i b).2 ⟨k, Prod.ext h.1 h.2⟩
  · exact absurd (congrArg Prod.fst h).symm (P.inner_ne_outside i _ _)

/-- A placed face that is glued is glued to a placed face. -/
theorem exists_glue {i : ι} {x : Fin n ⊕ (Fin m × Fin 4)} {b : Fin (P.system i).card × Fin 4}
    (h : (P.system i).mate (P.place i x) = some b) : ∃ y, P.glue x = some y ∧ b = P.place i y := by
  rw [P.mate_place] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨y, hy, rfl⟩

/-- **The copy of the interior meets only the tetrahedra of the model.** -/
theorem exists_inner_of_chart_eq_carry {i : ι} {t : Fin (P.system i).card} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ interior M.space) (hq : q ∈ DualModel.openStar)
    (h : (P.system i).chart t q = P.carry p) :
    ∃ s, t = P.inner i s ∧ (M.system i).spaceChart s q = p := by
  obtain ⟨s, y, hy⟩ := (M.system i).cell_surjective ⟨p, interior_subset hp⟩
  set p' := ∑ l, y l • DualModel.vertex l with hp'
  have hb : DualModel.bary p' = y := DualModel.bary_combination _ y.2.2
  have hp'm : DualModel.bary p' ∈ stdSimplex ℝ (Fin 4) := hb ▸ y.2
  have hs : (M.system i).spaceChart s p' = p := by
    show (((M.system i).chart s p' : M.space) : ℝ × ℝ × ℝ) = p
    rw [(M.system i).chart_of_mem hp'm]
    exact (congrArg Subtype.val ((congrArg _ (Subtype.ext hb)).trans hy))
  have he : (P.system i).chart t q = (P.system i).chart (P.inner i s) p' := by
    rw [h, P.chart_inner, comp_apply, hs]
  rcases (P.system i).eq_of_chart_eq_chart hq hp'm he with ⟨rfl, rfl⟩ | ⟨j, j', hm, hj, hj', hc⟩
  · exact ⟨s, rfl, hs⟩
  have hp'o : p' ∈ DualModel.openStar := by
    have key : ∀ l, DualModel.bary p' l = 0 → l = j' := fun l hl => by
      rcases Fin.eq_self_or_eq_succAbove j' l with rfl | ⟨k, rfl⟩
      · rfl
      · exact absurd (hq.2 _ _ ((hc k).trans hl) hj) (Fin.succAbove_ne j k)
    exact ⟨hp'm, fun l l' hl hl' => (key l hl).trans (key l' hl').symm⟩
  obtain ⟨b, hb'⟩ := Option.ne_none_iff_exists'.1
    (((M.system i).spaceChart_mem_interior_iff s hp'o).1 (hs ▸ hp) j' hj')
  have hm' := (P.system i).mate_symm _ _ hm
  rw [P.mate_inner i _ b hb'] at hm'
  obtain ⟨ht, hjb⟩ := Prod.ext_iff.1 (Option.some.inj hm')
  simp only at ht hjb
  subst ht hjb
  have hint : (M.system i).spaceChart b.1 q ∈ interior M.space :=
    ((M.system i).spaceChart_mem_interior_iff _ hq).2 fun l hl hn => by
      have := hq.2 l b.2 hl hj
      subst this
      simp [(M.system i).mate_symm _ _ hb'] at hn
  exact ⟨b.1, rfl, P.injOn_carry hint hp ((congrFun (P.chart_inner i b.1) q).symm.trans h)⟩

/-- The placed faces lie off the copy of the interior. -/
theorem faceMap_place_ne_carry {i : ι} (x : Fin n ⊕ (Fin m × Fin 4)) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (h0 : w.2.2 = 0) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ interior M.space) : (P.system i).faceMap (P.place i x) w ≠ P.carry p := fun h => by
  obtain ⟨s, hs, hq⟩ := P.exists_inner_of_chart_eq_carry hp
    (TetraSystem.faceDiffeo_mem_openStar _ hw h0.ge) h
  refine ((M.system i).spaceChart_mem_interior_iff s
    (TetraSystem.faceDiffeo_mem_openStar _ hw h0.ge)).1 (hq ▸ hp) (P.place i x).2
      (by rw [TetraSystem.bary_faceDiffeo_self, h0, zero_div])
      (P.mate_eq_none_of_place (x := x) (Prod.ext hs rfl))

theorem outgoing_place (i i' : ι) (x : Fin n ⊕ (Fin m × Fin 4)) :
    (P.system i).outgoing (P.place i x) = (P.system i').outgoing (P.place i' x) := by
  rcases x with k | x
  · simpa [TetraSystem.outgoing, placeFace, P.positive_inner] using M.outgoing_outer i i' k
  · simp [TetraSystem.outgoing, placeFace, P.positive_outside i i']

theorem obj_place (i i' : ι) (x : Fin n ⊕ (Fin m × Fin 4)) :
    (P.data i).obj (P.place i x) = (P.data i').obj (P.place i' x) := by
  rcases x with k | x
  · simpa [placeFace, P.obj_inner] using M.obj_outer i i' k
  · simpa [placeFace] using P.obj_outside i i' x.1 x.2

/-- **The germs at the placed faces do not depend on the system of the model.** -/
theorem eventually_faceMap_place (i i' : ι) (x : Fin n ⊕ (Fin m × Fin 4)) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
      (P.system i).faceMap (P.place i x) w = (P.system i').faceMap (P.place i' x) w := by
  rcases x with k | x
  · filter_upwards [M.germ_outer i i' k] with w hw h0
    simp only [TetraSystem.faceMap, place, placeFace, Sum.elim_inl, P.chart_inner, comp_apply,
      TetraSystem.faceDiffeo_apply]
    rw [hw h0]
  · refine Eventually.of_forall fun w _ => ?_
    simp only [TetraSystem.faceMap, place, placeFace, Sum.elim_inr, P.chart_outside i i']

/-- The sewn charts of two placed faces have the same germ. -/
theorem eventually_sew_place (i i' : ι) (x y : Fin n ⊕ (Fin m × Fin 4)) :
    (P.system i).sew (P.place i x) (P.place i y) =ᶠ[𝓝 0]
      (P.system i').sew (P.place i' x) (P.place i' y) := by
  have hr : Tendsto (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1, -w.2.2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hr.eventually (P.eventually_faceMap_place i i' x),
    P.eventually_faceMap_place i i' y] with w hx hy
  rcases le_or_gt w.2.2 0 with h | h
  · rw [TetraSystem.sew_of_le _ _ _ h, TetraSystem.sew_of_le _ _ _ h]
    exact hx (neg_nonneg.2 h)
  · rw [TetraSystem.sew_of_lt _ _ _ h, TetraSystem.sew_of_lt _ _ _ h]
    exact hy h.le

end Placement

end ModelBall

end DefectTQFT

end
