import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Delooping

/-!
# Families of loops in a delooping

If small families of elements of a normed module are joined to zero by small paths, families of
loops in its delooping lift to families of functions. So every family of loops in the delooping is,
up to a path, the family of loops of a family of elements, and the latter is joined to zero if the
former is.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.HasSmallPaths H`: small families in `H` are joined to zero by small
  paths.
* `ComplementaryLemmas.EilenbergMacLane.Null D F x`: the family `x` is joined to zero.
* `ComplementaryLemmas.EilenbergMacLane.suspend`: the family of loops of a family of elements.

## Main results

* `ComplementaryLemmas.EilenbergMacLane.HasSmallPaths.delooping`: the delooping has small paths.
* `ComplementaryLemmas.EilenbergMacLane.HasSmallPaths.exists_null_sub_suspend`
* `ComplementaryLemmas.EilenbergMacLane.HasSmallPaths.null_of_suspend`
-/

universe u

open Set Function Filter Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- Small families of elements are joined to zero by small paths. -/
def HasSmallPaths (H : Type*) [NormedAddCommGroup H] : Prop :=
  ∀ (D : Set ℤ) (F : Set (ℤ × I)) (i : ℤ), D.Finite → F ⊆ faces D → i ∉ D →
    SmallPaths (0 : H →+ H) D F i

variable {k : Type u} [NormedCommRing k] {H : Type u} [NormedAddCommGroup H] [Module k H]
  [IsBoundedSMul k H]

/-- A family of constant functions comes from a family of elements. -/
theorem exists_eq_constants {f : C(Cube, Cone H)} (hf : ∀ t, proj k H (f t) = 0) :
    ∃ g : C(Cube, H), ∀ t, constants k H (g t) = f t := by
  choose g hg using fun t => proj_eq_zero_iff.1 (hf t)
  refine ⟨⟨g, ?_⟩, hg⟩
  have h : AntilipschitzWith 1 (constants k H) := AddMonoidHomClass.antilipschitz_of_bound _
    fun x => by
      rw [norm_constants, NNReal.coe_one, one_mul]
      linarith [norm_nonneg x]
  refine (h.isUniformInducing (constants k H).uniformContinuous).isInducing.continuous_iff.2 ?_
  exact f.continuous.congr fun t => (hg t).symm

theorem constants_injective : Injective (constants k H) := fun x y h => by
  have := norm_constants (k := k) (x - y)
  rw [map_sub, h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))

theorem IsCube.of_constants {D : Set ℤ} {F : Set (ℤ × I)} {f : C(Cube, Cone H)}
    (hf : IsCube D F f) {g : C(Cube, H)} (hg : ∀ t, constants k H (g t) = f t) : IsCube D F g :=
  ⟨fun t t' h => constants_injective (k := k) (by rw [hg, hg, hf.congr t t' h]),
    fun q hq t h => constants_injective (k := k) (by rw [hg, hf.face q hq t h, map_zero])⟩

/-- Composition with a homomorphism. -/
def mapCube {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G] (f : E →+ G)
    (hf : Continuous f) (x : C(Cube, E)) : C(Cube, G) := ⟨fun t => f (x t), hf.comp x.continuous⟩

theorem IsCube.map {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G] {f : E →+ G}
    (hf : Continuous f) {D : Set ℤ} {F : Set (ℤ × I)} {x : C(Cube, E)} (hx : IsCube D F x) :
    IsCube D F (mapCube f hf x) :=
  ⟨fun t t' h => congrArg f (hx.congr t t' h),
    fun q hq t h => (congrArg f (hx.face q hq t h)).trans f.map_zero⟩

variable [CompleteSpace H]

/-- Small families of constant functions are joined to zero by small paths. -/
theorem HasSmallPaths.smallPaths (hH : HasSmallPaths H) {D : Set ℤ} {F : Set (ℤ × I)} {i : ℤ}
    (hD : D.Finite) (hF : F ⊆ faces D) (hi : i ∉ D) :
    SmallPaths (proj k H).toAddMonoidHom D F i := by
  obtain ⟨δ, C, hδ, hC, h⟩ := hH D F i hD hF hi
  refine ⟨δ, 2 * C, hδ, by positivity, fun f hf hfp hfδ => ?_⟩
  obtain ⟨g, hg⟩ := exists_eq_constants hfp
  have hgf : ‖g‖ ≤ ‖f‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => by
    refine le_trans ?_ (f.norm_coe_le_norm t)
    rw [← hg, norm_constants]
    linarith [norm_nonneg (g t)]
  obtain ⟨η, hη, -, hη1, hηn⟩ := h g (hf.of_constants hg) (fun _ => rfl) (hgf.trans_lt hfδ)
  refine ⟨mapCube (constants k H : H →+ Cone H) (constants k H).continuous η,
    hη.map (constants k H).continuous, fun t => proj_eq_zero_iff.2 ⟨η t, rfl⟩, fun t ht => ?_, ?_⟩
  · change constants k H (η t) = f t
    rw [hη1 t ht, hg]
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    change ‖constants k H (η t)‖ ≤ _
    rw [norm_constants]
    have h1 := (η.norm_coe_le_norm t).trans (hηn.trans (mul_le_mul_of_nonneg_left hgf hC))
    linarith

/-- **Small families in the delooping lift.** -/
theorem HasSmallPaths.liftsOn (hH : HasSmallPaths H) {D : Set ℤ} (hD : D.Finite) :
    ∀ F ⊆ faces D, LiftsOn (proj k H).toAddMonoidHom D F := by
  induction D, hD using Set.Finite.induction_on with
  | empty =>
    intro F hF
    refine ⟨1, 2, one_pos, zero_le_two, fun x hx _ => ?_⟩
    obtain ⟨f, hf, hfn⟩ := exists_proj_eq (x 0)
    refine ⟨.const _ f, ⟨fun _ _ _ => rfl, fun q hq => (hF hq).1.elim⟩, fun t =>
      hf.trans (hx.congr 0 t fun _ h => h.elim), (ContinuousMap.norm_le _ (by positivity)).2
        fun t => hfn.trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm 0) zero_le_two)⟩
  | @insert i D hi hD ih =>
    intro F hF
    have hF' : {q ∈ F | q.1 ≠ i} ⊆ faces D := fun q hq =>
      ⟨(hF hq.1).1.resolve_left hq.2, (hF hq.1).2⟩
    exact LiftsOn.insert norm_proj_le (coneContraction k H) hi (fun q hq _ => (hF hq).2)
      (ih _ hF') (hH.smallPaths hD hF' hi)

theorem continuous_proj : Continuous (proj k H) :=
  AddMonoidHomClass.continuous_of_bound (proj k H) 1 fun f => by
    rw [one_mul]
    exact norm_proj_le f

/-- Functions cut off at the value of the coordinate `i`, projected to the delooping. -/
def cutCube (k : Type u) [NormedCommRing k] [Module k H] [IsBoundedSMul k H] (i : ℤ)
    (y : C(Cube, Cone H)) : C(Cube, Delooping k H) :=
  ⟨fun t => proj k H (cut k H (t i) (y t)), continuous_proj.comp
    ((coneContraction k H).continuous_toFun.comp ((continuous_apply i).prodMk y.continuous))⟩

theorem IsCube.cutCube {D : Set ℤ} {F : Set (ℤ × I)} {y : C(Cube, Cone H)} (hy : IsCube D F y)
    (i : ℤ) : IsCube (insert i D) (insert (i, 0) F) (cutCube k i y) := by
  refine ⟨fun t t' h => ?_, fun q hq t ht => ?_⟩
  · change proj k H (cut k H (t i) (y t)) = proj k H (cut k H (t' i) (y t'))
    rw [h i (mem_insert _ _), hy.congr t t' fun j hj => h j (mem_insert_of_mem _ hj)]
  · change proj k H (cut k H (t i) (y t)) = 0
    rcases hq with rfl | hq
    · rw [show t i = 0 from ht, cut_zero, map_zero]
    · rw [hy.face q hq t ht, map_zero, map_zero]

/-- **The delooping has small paths.** -/
theorem HasSmallPaths.delooping (hH : HasSmallPaths H) : HasSmallPaths (Delooping k H) := by
  intro D F i hD hF hi
  obtain ⟨δ, C, hδ, hC, h⟩ := hH.liftsOn (k := k) hD F hF
  refine ⟨δ, C, hδ, hC, fun x hx _ hxδ => ?_⟩
  obtain ⟨y, hy, hyx, hyn⟩ := h x hx hxδ
  refine ⟨cutCube k i y, hy.cutCube i, fun _ => rfl, fun t ht => ?_, ?_⟩
  · change proj k H (cut k H (t i) (y t)) = x t
    rw [ht, cut_one]
    exact hyx t
  · exact (ContinuousMap.norm_le _ (by positivity)).2 fun t => (norm_proj_le _).trans
      ((norm_cut_le _ _).trans ((y.norm_coe_le_norm t).trans hyn))

/-- A family is joined to zero by a path. -/
def Null {E : Type*} [NormedAddCommGroup E] (D : Set ℤ) (F : Set (ℤ × I)) (x : C(Cube, E)) : Prop :=
  ∃ j ∉ D, ∃ y : C(Cube, E), IsCube (insert j D) (insert (j, 0) F) y ∧ ∀ t, t j = 1 → y t = x t

/-- The family of loops, in the coordinate `i`, of a family of elements. -/
def suspend (k : Type u) [NormedCommRing k] [Module k H] [IsBoundedSMul k H] (i : ℤ)
    (g : C(Cube, H)) : C(Cube, Delooping k H) :=
  cutCube k i (mapCube (constants k H : H →+ Cone H) (constants k H).continuous g)

theorem suspend_apply (i : ℤ) (g : C(Cube, H)) (t : Cube) :
    suspend k i g t = loop k H (g t) (t i) := rfl

theorem faces_insert (i : ℤ) (D : Set ℤ) :
    faces (insert i D) = insert (i, 1) (insert (i, 0) (faces D)) := by
  ext ⟨j, a⟩
  simp only [faces, mem_ofPred_eq, mem_insert_iff, Prod.mk.injEq]
  tauto

theorem IsCube.suspend {D : Set ℤ} {g : C(Cube, H)} (hg : IsCube D (faces D) g) (i : ℤ) :
    IsCube (insert i D) (faces (insert i D)) (suspend k i g) := by
  have h := (hg.map (constants k H).continuous (f := (constants k H : H →+ Cone H))).cutCube
    (k := k) i
  refine ⟨h.congr, fun q hq t ht => ?_⟩
  rw [faces_insert] at hq
  rcases hq with rfl | hq
  · rw [suspend_apply, show t i = 1 from ht, loop_one]
  · exact h.face q hq t ht

/-- **A family of loops in the delooping is the family of loops of a family of elements, up to a
path.** -/
theorem HasSmallPaths.exists_null_sub_suspend (hH : HasSmallPaths H) {D : Set ℤ} (hD : D.Finite)
    {i : ℤ} (hi : i ∉ D) {x : C(Cube, Delooping k H)}
    (hx : IsCube (insert i D) (faces (insert i D)) x) :
    ∃ g : C(Cube, H), IsCube D (faces D) g ∧
      Null (insert i D) (faces (insert i D)) (x - suspend k i g) := by
  have hF : insert (i, 0) (faces D) ⊆ faces (insert i D) := by
    rw [faces_insert]
    exact subset_insert _ _
  obtain ⟨y, hy, hyx⟩ := (hH.liftsOn (k := k) (hD.insert i) _ hF).exists_lift (mem_insert _ _)
    (fun q hq hqi => by
      rcases hq with rfl | hq
      · rfl
      · exact (hi (hqi ▸ hq.1)).elim) (mem_insert _ _) (hx.mono subset_rfl hF)
  have hyx' (t : Cube) : proj k H (y t) = x t := hyx t
  obtain ⟨g, hg⟩ := exists_eq_constants (k := k) (f := y.comp (slice i 1)) fun t => by
    rw [ContinuousMap.comp_apply, hyx']
    exact hx.face (i, 1) ⟨mem_insert _ _, Or.inr rfl⟩ _ (update_self ..)
  have hg' : IsCube D (faces D) g := IsCube.of_constants (k := k) (f := y.comp (slice i 1))
    ((hy.mono subset_rfl (subset_insert _ _)).comp_move (fun _ _ _ => rfl) subset_rfl
      fun q hq hqi => hi (hqi ▸ hq.1)) hg
  refine ⟨g, hg', ?_⟩
  let w : C(Cube, Cone H) := mapCube (constants k H : H →+ Cone H) (constants k H).continuous g
  let z : C(Cube, Cone H) := y - ⟨fun t => cut k H (t i) (w t),
    (coneContraction k H).continuous_toFun.comp ((continuous_apply i).prodMk w.continuous)⟩
  have hzt (t : Cube) : z t = y t - cut k H (t i) (constants k H (g t)) := rfl
  have hz : IsCube (insert i D) (faces (insert i D)) z := by
    refine ⟨fun t t' h => ?_, fun q hq t ht => ?_⟩
    · rw [hzt, hzt, hy.congr t t' h, h i (mem_insert _ _),
        hg'.congr t t' fun j hj => h j (mem_insert_of_mem _ hj)]
    · rw [faces_insert] at hq
      rw [hzt]
      rcases hq with rfl | rfl | hq
      · have : slice i 1 t = t := by
          rw [move_apply, ContinuousMap.const_apply, ← show t i = 1 from ht, update_eq_self]
        rw [show t i = 1 from ht, cut_one, hg, ContinuousMap.comp_apply, this, sub_self]
      · rw [show t i = 0 from ht, cut_zero, hy.face (i, 0) (mem_insert _ _) t ht, sub_zero]
      · rw [hy.face q (mem_insert_of_mem _ hq) t ht, hg'.face q hq t ht, map_zero, map_zero,
          sub_zero]
  obtain ⟨j, hj⟩ := (hD.insert i).infinite_compl.nonempty
  refine ⟨j, hj, cutCube k j z, hz.cutCube j, fun t ht => ?_⟩
  change proj k H (cut k H (t j) (z t)) = x t - suspend k i g t
  rw [ht, cut_one, hzt, map_sub, hyx', suspend_apply, loop_apply]

/-- **If the family of loops is joined to zero, so is the family of elements.** -/
theorem HasSmallPaths.null_of_suspend (hH : HasSmallPaths H) {D : Set ℤ} (hD : D.Finite)
    {i : ℤ} (hi : i ∉ D) {g : C(Cube, H)} (hg : IsCube D (faces D) g)
    (h : Null (insert i D) (faces (insert i D)) (suspend k i g)) : Null D (faces D) g := by
  obtain ⟨j, hj, x, hx, hxg⟩ := h
  have hF : insert (j, 0) (faces (insert i D)) ⊆ faces (insert j (insert i D)) := by
    rw [faces_insert j]
    exact subset_insert _ _
  obtain ⟨y, hy, hyx⟩ := (hH.liftsOn (k := k) ((hD.insert i).insert j) _ hF).exists_lift
    (mem_insert _ _) (fun q hq hqi => by
      rcases hq with rfl | hq
      · rfl
      · exact (hj (hqi ▸ hq.1)).elim) (mem_insert _ _) hx
  have hyx' (t : Cube) : proj k H (y t) = x t := hyx t
  have hji : i ≠ j := fun h => hj (h ▸ mem_insert _ _)
  have hjD : ∀ l ∈ D, l ≠ j := fun l hl h => hj (h ▸ mem_insert_of_mem _ hl)
  let w : C(Cube, Cone H) := mapCube (constants k H : H →+ Cone H) (constants k H).continuous g
  let z : C(Cube, Cone H) := ⟨fun t => cut k H (t i) (w t),
    (coneContraction k H).continuous_toFun.comp ((continuous_apply i).prodMk w.continuous)⟩ -
      y.comp (slice j 1)
  have hzt (t : Cube) : z t = cut k H (t i) (constants k H (g t)) - y (update t j 1) := rfl
  have hyj : IsCube (insert i D) (faces (insert i D)) (y.comp (slice j 1)) :=
    (hy.mono subset_rfl (subset_insert _ _)).comp_move (fun _ _ _ => rfl) subset_rfl
      fun q hq hqj => hj (hqj ▸ hq.1)
  have hz : IsCube (insert i D) (insert (i, 0) (faces D)) z := by
    refine ⟨fun t t' h => ?_, fun q hq t ht => ?_⟩
    · change cut k H (t i) (constants k H (g t)) - y.comp (slice j 1) t =
        cut k H (t' i) (constants k H (g t')) - y.comp (slice j 1) t'
      rw [hyj.congr t t' h, h i (mem_insert _ _),
        hg.congr t t' fun j hj => h j (mem_insert_of_mem _ hj)]
    · change cut k H (t i) (constants k H (g t)) - y.comp (slice j 1) t = 0
      rw [hyj.face q (faces_insert i D ▸ mem_insert_of_mem _ hq) t ht, sub_zero]
      rcases hq with rfl | hq
      · rw [show t i = 0 from ht, cut_zero]
      · rw [hg.face q hq t ht, map_zero, map_zero]
  obtain ⟨h, hh⟩ := exists_eq_constants (k := k) (f := z) fun t => by
    have h1 : g (update t j 1) = g t := hg.congr _ _ fun l hl => update_of_ne (hjD l hl) _ _
    rw [hzt, map_sub, hyx', hxg _ (update_self ..), suspend_apply, h1, update_of_ne hji, loop_apply,
      sub_self]
  refine ⟨i, hi, h, hz.of_constants hh, fun t ht => constants_injective (k := k) ?_⟩
  rw [hh]
  change cut k H (t i) (constants k H (g t)) - y.comp (slice j 1) t = _
  rw [hyj.face (i, 1) ⟨mem_insert _ _, Or.inr rfl⟩ t ht, sub_zero, ht, cut_one]

end ComplementaryLemmas.EilenbergMacLane
