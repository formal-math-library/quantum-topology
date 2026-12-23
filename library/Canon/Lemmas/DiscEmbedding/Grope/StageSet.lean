import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Stages are disjoint compact sets

Two points of plumbed discs coincide only by the swap of coordinates at one of the pairs.  So
tubing the first sheet of every pair into its torus leaves compact stages, one for each disc,
pairwise disjoint, in the interior, meeting what the discs are attached to in their rims alone.

## Main results

* `DiscEmbedding.PlumbedDiscs.eq_cases`: the exact coincidences of plumbed discs.
* `DiscEmbedding.PlumbedDiscs.isLocalDiffeomorphAt_toFun`: thickenings are local diffeomorphisms.
* `DiscEmbedding.TubedDiscs.isCompact_stage`, `DiscEmbedding.TubedDiscs.stage_subset_interior`.
* `DiscEmbedding.TubedDiscs.disjoint_stage`: the stages are pairwise disjoint.
* `DiscEmbedding.TubedDiscs.StagesAttachedTo`: the kept parts are attached to `X`; the small discs
  which tubing removes may meet it.
* `DiscEmbedding.TubedDiscs.stage_inter_eq_rim`: a stage meets `X` in its rim.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

theorem sheetFlip_zero (b : Bool) : sheetFlip b 0 = 0 := by
  cases b <;> simp [sheetFlip]

/-- A tube is a local diffeomorphism. -/
theorem IsTube.isLocalDiffeomorphAt [CompleteSpace EM] [IsManifold J ∞ M] {Λ : AddSubgroup ℂ}
    {R : ℂ × ℂ → M} (h : IsTube J Λ R) (p : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ R p :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall h.contMDiff)
    (h.bijective_mfderiv p)

namespace PlumbedDiscs

variable {ι : Type*} {D : PlumbedDiscs J M ι} {pq : (ι × ℂ) × (ι × ℂ)}

/-- A coincidence in the boxes of a pair is a swap of coordinates. -/
theorem eq_swap_of_mem_box (h : pq ∈ D.pairs) {x v y w : ℂ} (hx : ‖x - pq.1.2‖ < D.radius)
    (hv : ‖v‖ < D.radius) (hy : ‖y - pq.2.2‖ < D.radius) (hw : ‖w‖ < D.radius)
    (he : D.toFun pq.1.1 (x, v) = D.toFun pq.2.1 (y, w)) :
    x = pq.1.2 + sheetFlip (D.sign pq) w ∧ y = pq.2.2 + sheetFlip (D.sign pq) v := by
  have hp := D.plumbed pq h (sheetFlip (D.sign pq) w) (sheetFlip (D.sign pq) (y - pq.2.2))
    (by rwa [norm_sheetFlip]) (by rwa [norm_sheetFlip])
  rw [sheetFlip_sheetFlip, sheetFlip_sheetFlip, add_sub_cancel, ← he] at hp
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (injOn_box h
    (x₁ := (pq.1.2 + sheetFlip (D.sign pq) w, sheetFlip (D.sign pq) (y - pq.2.2))) (x₂ := (x, v))
    (mk_mem_prod (by simpa [norm_sheetFlip] using hw) (by simpa [norm_sheetFlip] using hy))
    (mk_mem_prod (by simpa [mem_ball, dist_eq_norm] using hx) (by simpa using hv)) hp)
  dsimp only at h1 h2
  refine ⟨h1.symm, ?_⟩
  rw [← h2, sheetFlip_sheetFlip, add_sub_cancel]

/-- Points of plumbed discs coincide only by the swaps at the pairs. -/
theorem eq_cases {i j : ι} {x y v w : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1)
    (hy : y ∈ closedBall (0 : ℂ) 1) (hv : ‖v‖ < D.radius) (hw : ‖w‖ < D.radius)
    (he : D.toFun i (x, v) = D.toFun j (y, w)) :
    (i = j ∧ x = y ∧ v = w) ∨ ∃ pq ∈ D.pairs,
      (pq.1.1 = i ∧ pq.2.1 = j ∧ x = pq.1.2 + sheetFlip (D.sign pq) w ∧
          y = pq.2.2 + sheetFlip (D.sign pq) v) ∨
        (pq.2.1 = i ∧ pq.1.1 = j ∧ y = pq.1.2 + sheetFlip (D.sign pq) v ∧
          x = pq.2.2 + sheetFlip (D.sign pq) w) := by
  obtain h | ⟨pq, h, ⟨rfl, rfl, hxp, hyp⟩ | ⟨rfl, rfl, hxp, hyp⟩⟩ :=
    D.eq_imp i j x hx y hy v w hv hw he
  · exact Or.inl h
  · exact Or.inr ⟨pq, h, Or.inl ⟨rfl, rfl, eq_swap_of_mem_box h hxp hv hyp hw he⟩⟩
  · exact Or.inr ⟨pq, h, Or.inr ⟨rfl, rfl, eq_swap_of_mem_box h hyp hw hxp hv he.symm⟩⟩

/-- A thickened disc is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt_toFun [CompleteSpace EM] [IsManifold J ∞ M] (D : PlumbedDiscs J M ι)
    (i : ι) {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (D.toFun i) z :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (((isOpen_ball.prod isOpen_ball).eventually_mem hz).mono fun _ hy =>
      (D.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hy))
    (D.bijective_mfderiv i z hz)

end PlumbedDiscs

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι) {pq pq' : (ι × ℂ) × (ι × ℂ)}

theorem tubeRadius_lt_radius : T.tubeRadius < T.radius := by
  linarith [T.tubeRadius_pos.2.1, T.height_pos.1]

theorem norm_ofReal_lt_radius {t : ℝ} (ht : t ∈ Icc 0 T.height) : ‖(t : ℂ)‖ < T.radius := by
  rw [norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2.trans_lt T.height_pos.2

/-- The kept points meet `X` on the circles alone, while the points which tubing removes may lie
anywhere: the stages are attached to `X`. -/
def StagesAttachedTo (T : TubedDiscs J M ι) (X : Set M) : Prop :=
  ∀ i, ∀ x ∈ T.kept i, T.toFun i (x, 0) ∈ X ↔ ‖x‖ = 1

/-- The kept part of a disc lies in it. -/
theorem kept_subset_closedBall (i : ι) : T.kept i ⊆ closedBall 0 1 := fun _ hx =>
  mem_closedBall_zero_iff.2 hx.1

/-- The kept part of a disc is compact. -/
theorem isCompact_kept (i : ι) : IsCompact (T.kept i) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ (T.kept_subset_closedBall i)
  have : T.kept i = closedBall 0 1 ∩
      ⋂ pq ∈ {pq : (ι × ℂ) × (ι × ℂ) | pq ∈ T.pairs ∧ pq.1.1 = i}, {x : ℂ |
        T.tubeRadius ≤ ‖x - pq.1.2‖} := by
    ext x
    simp [kept]
  rw [this]
  exact isClosed_closedBall.inter
    (isClosed_biInter fun pq _ => isClosed_le continuous_const (by fun_prop))

/-- The stages of discs attached to `X` are attached to it. -/
theorem _root_.DiscEmbedding.PlumbedDiscs.AttachedTo.stages {T : TubedDiscs J M ι} {X : Set M}
    (h : T.AttachedTo X) : T.StagesAttachedTo X :=
  fun i x hx => h i x (T.kept_subset_closedBall i hx)

/-- The boundary circle of a disc is kept. -/
theorem mem_kept_of_norm_eq_one {i : ι} {x : ℂ} (hx : ‖x‖ = 1) : x ∈ T.kept i :=
  ⟨hx.le, fun pq h _ => by
    linarith [norm_le_norm_add_norm_sub' x pq.1.2, norm_sub_rev x pq.1.2,
      (T.norm_pairs pq h).1, T.tubeRadius_lt_radius]⟩

/-- The points of a disc near its boundary circle are kept. -/
theorem mem_kept_of_le_norm {i : ι} {x : ℂ} (h : 1 - (T.radius - T.tubeRadius) ≤ ‖x‖)
    (hx : ‖x‖ ≤ 1) : x ∈ T.kept i :=
  ⟨hx, fun pq hpq _ => by
    linarith [norm_le_norm_add_norm_sub' x pq.1.2, (T.norm_pairs pq hpq).1]⟩

/-- The disc of a family, near it, is continuous. -/
theorem continuousOn_toFun (i : ι) :
    ContinuousOn (T.toFun i) (ball 0 2 ×ˢ ball 0 T.radius) :=
  (T.contMDiffOn i).continuousOn

theorem mk_mem_domain {x v : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) (hv : ‖v‖ < T.radius) :
    (x, v) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius :=
  ⟨closedBall_subset_ball one_lt_two hx, mem_ball_zero_iff.2 hv⟩

/-- A tube is compact. -/
theorem isCompact_tube (h : pq ∈ T.pairs) : IsCompact (T.tube pq) := by
  refine ((isCompact_sphere 0 _).prod isCompact_Icc).image_of_continuousOn ?_
  refine (T.continuousOn_toFun _).comp (by fun_prop) ?_
  rintro ⟨a, t⟩ ⟨ha, ht⟩
  exact T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h
    ((mem_sphere_zero_iff_norm.1 ha).trans_lt T.tubeRadius_lt_radius)) (T.norm_ofReal_lt_radius ht)

/-- A punctured torus is compact. -/
theorem isCompact_punctured (h : pq ∈ T.pairs) : IsCompact (T.punctured pq) := by
  set K : Set ℂ := (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) '' (Icc 0 1 ×ˢ Icc 0 1) ∩
    {z | ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖}
  have hK : IsCompact K := by
    refine ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).inter_right ?_
    rw [ofPred_forall]
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have he : T.punctured pq = (fun z => T.torus pq (z, 0)) '' K := by
    refine Subset.antisymm ?_ (image_mono inter_subset_right)
    rintro _ ⟨z, hz, rfl⟩
    set l : ℂ := (⌊z.re⌋ : ℂ) + (⌊z.im⌋ : ℂ) * I
    have hl : l ∈ gaussLattice :=
      mem_gaussLattice.2 ⟨⟨⌊z.re⌋, by simp [l]⟩, ⌊z.im⌋, by simp [l]⟩
    refine ⟨z - l, ⟨⟨(Int.fract z.re, Int.fract z.im), ⟨⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Complex.ext (by simp [l]) (by simp [l])⟩, fun m hm => ?_⟩, ?_⟩
    · have := hz (l + m) (add_mem hl hm)
      rwa [sub_sub] 
    · have := (T.isTube_torus pq h).apply_add hl (z - l) 0
      rw [sub_add_cancel] at this
      exact this.symm
  rw [he]
  exact hK.image ((T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop))

/-- A stage is compact. -/
theorem isCompact_stage (i : ι) : IsCompact (T.stage i) := by
  refine ((T.isCompact_kept i).image_of_continuousOn ?_).union (T.pairs.isCompact_biUnion ?_)
  · exact (T.continuousOn_toFun i).comp (by fun_prop) fun x hx =>
      T.mk_mem_domain (T.kept_subset_closedBall i hx) (by simpa using T.radius_pos)
  · intro pq h
    by_cases hi : pq.1.1 = i
    · simpa [hi] using (T.isCompact_tube h).union (T.isCompact_punctured h)
    · simp [hi]

/-- The stages are closed. -/
theorem isClosed_stage [T2Space M] (i : ι) : IsClosed (T.stage i) :=
  (T.isCompact_stage i).isClosed

/-- The three kinds of points of a stage. -/
theorem mem_stage_iff {i : ι} {y : M} :
    y ∈ T.stage i ↔ (∃ x ∈ T.kept i, T.toFun i (x, 0) = y) ∨
      ∃ pq ∈ T.pairs, pq.1.1 = i ∧ (y ∈ T.tube pq ∨ y ∈ T.punctured pq) := by
  simp [stage]

/-- The stages lie in the interior. -/
theorem stage_subset_interior (i : ι) : T.stage i ⊆ J.interior M := fun y hy => by
  obtain ⟨x, hx, rfl⟩ | ⟨pq, h, -, ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ | ⟨z, -, rfl⟩⟩ := T.mem_stage_iff.1 hy
  · exact T.mem_interior i _
      (T.mk_mem_domain (T.kept_subset_closedBall i hx) (by simpa using T.radius_pos))
  · exact T.mem_interior _ _ (T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h
      ((mem_sphere_zero_iff_norm.1 ha).trans_lt T.tubeRadius_lt_radius))
      (T.norm_ofReal_lt_radius ht))
  · exact (T.isTube_torus pq h).mem_interior _

/-- Kept points coincide only when they are equal. -/
theorem eq_of_kept {i j : ι} {x y : ℂ} (hx : x ∈ T.kept i) (hy : y ∈ T.kept j)
    (he : T.toFun i (x, 0) = T.toFun j (y, 0)) : i = j ∧ x = y := by
  have hr : ‖(0 : ℂ)‖ < T.radius := by simpa using T.radius_pos
  obtain ⟨hij, hxy, -⟩ | ⟨pq, h, ⟨hi, -, hxp, -⟩ | ⟨-, hj, hyp, -⟩⟩ :=
    PlumbedDiscs.eq_cases (T.kept_subset_closedBall i hx) (T.kept_subset_closedBall j hy) hr hr he
  · exact ⟨hij, hxy⟩
  · linarith [hx.2 pq h hi, T.tubeRadius_pos.1, show ‖x - pq.1.2‖ = 0 by simp [hxp, sheetFlip_zero]]
  · linarith [hy.2 pq h hj, T.tubeRadius_pos.1, show ‖y - pq.1.2‖ = 0 by simp [hyp, sheetFlip_zero]]

/-- A kept point lies on a tube only as a point of its foot. -/
theorem eq_of_kept_tube (h : pq ∈ T.pairs) {i : ι} {x a : ℂ} {t : ℝ} (hx : x ∈ T.kept i)
    (ha : ‖a‖ = T.tubeRadius) (ht : t ∈ Icc 0 T.height)
    (he : T.toFun i (x, 0) = T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ))) :
    i = pq.1.1 ∧ x = pq.1.2 + a ∧ t = 0 := by
  have ha' : ‖a‖ < T.radius := ha ▸ T.tubeRadius_lt_radius
  obtain ⟨hij, hxy, h0⟩ | ⟨pq', h', ⟨-, hj, -, hyp⟩ | ⟨-, hj, hyp, -⟩⟩ :=
    PlumbedDiscs.eq_cases (T.kept_subset_closedBall i hx)
      (PlumbedDiscs.add_mem_closedBall_fst h ha') (by simpa using T.radius_pos)
      (T.norm_ofReal_lt_radius ht) he
  · exact ⟨hij, hxy, by exact_mod_cast h0.symm⟩
  · rw [sheetFlip_zero, add_zero] at hyp
    exact (PlumbedDiscs.false_of_norm_sub_lt h h' hj.symm (x := pq.1.2 + a) (by simpa)
      (by simpa [hyp] using T.radius_pos)).elim
  · rw [sheetFlip_zero, add_zero] at hyp
    obtain rfl := PlumbedDiscs.eq_of_norm_sub_lt h h' hj.symm (x := pq.1.2 + a) (by simpa)
      (by simpa [hyp] using T.radius_pos)
    linarith [T.tubeRadius_pos.1, ha, show ‖a‖ = 0 by simp [add_eq_left.1 hyp]]

/-- Kept points miss the punctured tori. -/
theorem kept_ne_punctured (h : pq ∈ T.pairs) {i : ι} {x z : ℂ} (hx : x ∈ T.kept i)
    (hz : ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖) :
    T.toFun i (x, 0) ≠ T.torus pq (z, 0) := fun he => by
  have hz' := hz z (T.torus_mem pq h z (he ▸ mem_iUnion.2
    ⟨i, x, T.kept_subset_closedBall i hx, rfl⟩))
  linarith [T.tubeRadius_pos.1, show ‖z - z‖ = 0 by simp]

/-- Tubes and punctured tori meet only within one pair. -/
theorem eq_of_mem_tube_or_punctured (h : pq ∈ T.pairs) (h' : pq' ∈ T.pairs) {y : M}
    (hy : y ∈ T.tube pq ∨ y ∈ T.punctured pq) (hy' : y ∈ T.tube pq' ∨ y ∈ T.punctured pq') :
    pq = pq' := by
  by_contra hne
  obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ | ⟨z, -, rfl⟩ := hy
  · obtain ⟨⟨a', t'⟩, ⟨ha', ht'⟩, he⟩ | ⟨z, -, he⟩ := hy'
    · exact PlumbedDiscs.box_ne_box h' h (Ne.symm hne)
        ((mem_sphere_zero_iff_norm.1 ha').trans_lt T.tubeRadius_lt_radius)
        (T.norm_ofReal_lt_radius ht')
        ((mem_sphere_zero_iff_norm.1 ha).trans_lt T.tubeRadius_lt_radius)
        (T.norm_ofReal_lt_radius ht) he
    · exact hne (T.torus_mem_tube pq' h' pq h z a t ht
        (mem_sphere_zero_iff_norm.1 ha).le he).1.symm
  · obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, he⟩ | ⟨z', -, he⟩ := hy'
    · exact hne (T.torus_mem_tube pq h pq' h' z a t ht
        (mem_sphere_zero_iff_norm.1 ha).le he.symm).1
    · exact T.torus_disjoint pq h pq' h' hne z z' he.symm

/-- A kept point lies only on the tubes of its own disc. -/
theorem fst_eq_of_kept (h : pq ∈ T.pairs) {i : ι} {x : ℂ} (hx : x ∈ T.kept i)
    (hy : T.toFun i (x, 0) ∈ T.tube pq ∨ T.toFun i (x, 0) ∈ T.punctured pq) : pq.1.1 = i := by
  obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, he⟩ | ⟨z, hz, he⟩ := hy
  · exact (T.eq_of_kept_tube h hx (mem_sphere_zero_iff_norm.1 ha) ht he.symm).1.symm
  · exact absurd he.symm (T.kept_ne_punctured h hx hz)

/-- **The stages are pairwise disjoint.** -/
theorem disjoint_stage {i j : ι} (hij : i ≠ j) : Disjoint (T.stage i) (T.stage j) := by
  refine disjoint_left.2 fun y hy hy' => hij ?_
  obtain ⟨x, hx, rfl⟩ | ⟨pq, h, hi, hy⟩ := T.mem_stage_iff.1 hy
  · obtain ⟨x', hx', he⟩ | ⟨pq', h', hj, hy'⟩ := T.mem_stage_iff.1 hy'
    · exact (T.eq_of_kept hx hx' he.symm).1
    · exact (T.fst_eq_of_kept h' hx hy').symm.trans hj
  · obtain ⟨x', hx', rfl⟩ | ⟨pq', h', hj, hy'⟩ := T.mem_stage_iff.1 hy'
    · exact hi.symm.trans (T.fst_eq_of_kept h hx' hy)
    · exact hi.symm.trans ((congrArg (fun q => q.1.1) 
        (T.eq_of_mem_tube_or_punctured h h' hy hy')).trans hj)

/-- A stage of discs attached to `X`, whose tubes and tori miss `X`, meets `X` in its rim. -/
theorem stage_inter_eq_rim {X : Set M} (hX : T.StagesAttachedTo X)
    (htube : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) (i : ι) :
    T.stage i ∩ X = T.rim i := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy, hyX⟩
    obtain ⟨x, hx, rfl⟩ | ⟨pq, h, -, hy⟩ := T.mem_stage_iff.1 hy
    · exact ⟨x, mem_sphere_zero_iff_norm.2 ((hX i x hx).1 hyX), rfl⟩
    · exact absurd hyX (disjoint_left.1 (htube pq h) hy)
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    exact ⟨T.mem_stage_iff.2 (Or.inl ⟨x, T.mem_kept_of_norm_eq_one hx, rfl⟩),
      (hX i x (T.mem_kept_of_norm_eq_one hx)).2 hx⟩

end TubedDiscs

end DiscEmbedding
