import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.TurningPieces

/-!
# Moving a cup or a cap

A graph that shows a cup or a cap between straight ends is moved to every picture of the same slice
with the same ends: the pieces of a plan of the move are displaced along straight segments.

## Main results

* `RibbonSkein.OtherBridge.TurnPlan.exists_isMovedIn`.
* `RibbonSkein.OtherBridge.exists_isMovedIn_slice_turning`: cups and caps.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding columnBox coord
  openColumn)
open SliceIndex

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
  {x : SlicedTangle.Slice κ Coupon} {a b η : ℝ} {Q : SpacePicture κ Coupon}

namespace TurnPlan

variable (D : TurnPlan φ T x a b η Q)

/-- The velocity of the displacement at the turning point. -/
theorem hasDerivAt_turnDisp (t : ℝ) : HasDerivAt D.turnDisp
    ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        deriv D.Hq (t + (D.xs - D.x₀)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        deriv D.Zq (t + (D.xs - D.x₀)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) -
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        deriv D.Hp t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        deriv D.Zp t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) t := by
  have h1 := (hasDerivAt_turnPath D.turn'.smooth_height D.turn'.smooth_depth
    (t + (D.xs - D.x₀))).scomp t ((hasDerivAt_id t).add_const (D.xs - D.x₀))
  rw [one_smul] at h1
  exact h1.sub (hasDerivAt_turnPath D.turn.smooth_height D.turn.smooth_depth t)

/-- The pieces and their displacements are smooth. -/
theorem smooth (n : Option (SliceIndex x 2)) :
    ContDiff ℝ ∞ (D.path n) ∧ ContDiff ℝ ∞ (D.disp n) := by
  have h : ∀ {A B : ℝ → ℝ}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
      ContDiff ℝ ∞ (turnPath A B) := fun hA hB => by
    unfold turnPath
    fun_prop
  rcases n with _ | i
  · exact ⟨h D.turn.smooth_height D.turn.smooth_depth,
      ((h D.turn'.smooth_height D.turn'.smooth_depth).comp (contDiff_id.add contDiff_const)).sub
        (h D.turn.smooth_height D.turn.smooth_depth)⟩
  · exact ⟨(D.graphs i).smooth_source, contDiff_strandDisp D.cutoff.1 (D.smooth_map i).1
      (D.graphs i).smooth_source (D.graphs i).smooth_target⟩

/-- No piece is turned back along its coordinate. -/
theorem stretch (n : Option (SliceIndex x 2)) (t : ℝ) :
    -1 < D.param n (deriv (D.disp n) t) := by
  rcases n with _ | i
  · show -1 < deriv D.turnDisp t 0
    simp [(D.hasDerivAt_turnDisp t).deriv]
  · show -1 < deriv (D.armDisp i) t 1
    rw [armDisp, deriv_strandDisp_height D.cutoff.1 (D.smooth_map i).1 (D.graphs i).smooth_source
      (D.graphs i).smooth_target (D.graphs i).height_source (D.graphs i).height_target]
    linarith [(D.smooth_map i).2 t]

/-- Outside the open column nothing is displaced. -/
theorem fixed (n : Option (SliceIndex x 2)) {t : ℝ} (ht : t ∈ Icc (D.lo n) (D.hi n))
    (hU : D.path n t ∉ openColumn 1 a b) : ∀ᶠ t' in 𝓝 t, D.disp n t' = 0 := by
  have hη := D.target.eta_pos
  obtain ⟨i, v, hv, he, -, hsome, hnone⟩ := D.exists_assoc n ht
  have hins := D.target.shown.inside (D.γ i v)
    (Or.inl (D.curves.covered ▸ mem_iUnion.2 ⟨i, v, hv, rfl⟩))
  have hvI := mem_slab_of_mem_turnRange D.face (Ioo_subset_Icc_self D.mem_slab.1) hv
  have hvab : v = a ∨ v = b := by
    rw [he] at hU
    rcases hvI.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    rcases hvI.2.eq_or_lt with h2 | h2
    · exact Or.inr h2
    exact absurd ⟨hins.1, hins.2.1, by rw [D.curves.height i v hv]; exact ⟨h1, h2⟩⟩ hU
  rcases n with _ | k
  · obtain ⟨-, hnear, -⟩ := hnone rfl
    refine absurd hnear (D.band_far ?_).2.1.not_gt
    rcases hvab with rfl | rfl
    exacts [Or.inl ⟨le_rfl, by linarith⟩, Or.inr ⟨by linarith, le_rfl⟩]
  obtain ⟨rfl, rfl⟩ := hsome k rfl
  show ∀ᶠ v' in 𝓝 v, D.armDisp i v' = 0
  obtain ⟨⟨hma, hmb⟩, -⟩ := D.mem_slab
  obtain ⟨hb1, -⟩ := D.below
  obtain ⟨ha1, -⟩ := D.above
  have hmid : ∀ {t' : ℝ}, (v = a ∧ t' ≤ a + η ∨ v = b ∧ b - η ≤ t') → D.change i t' = t' := by
    intro t' ht'
    have hgt : D.g t' = t' := by
      rcases ht' with ⟨-, h⟩ | ⟨-, h⟩
      exacts [D.low h, D.high h]
    rcases i with i | j | i
    · exact hgt
    · refine (D.arm_far j t' ?_).trans hgt
      have h := (D.mem_mid.1 hv).1
      rcases D.face with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at h ⊢ <;>
        rcases ht' with ⟨e, h'⟩ | ⟨e, h'⟩ <;> subst e <;> linarith
    · exact hgt
  rcases hvab with hva | hvb
  · filter_upwards [Iio_mem_nhds (show v < a + η / 2 by linarith)] with t' ht'
    have ht'' : t' < a + η / 2 := ht'
    exact strandDisp_eq_zero_of_cutoff (hmid (Or.inl ⟨hva, by linarith⟩))
      (D.cutoff.2.2.1 t' ht''.le)
  · filter_upwards [Ioi_mem_nhds (show b - η / 2 < v by linarith)] with t' ht'
    have ht'' : b - η / 2 < t' := ht'
    exact strandDisp_eq_zero_of_cutoff (hmid (Or.inr ⟨hvb, by linarith⟩))
      (D.cutoff.2.2.2 t' ht''.le)

/-- What is in the open column stays there. -/
theorem stays (n : Option (SliceIndex x 2)) {t : ℝ} (ht : t ∈ Icc (D.lo n) (D.hi n))
    (hm : D.path n t ∈ openColumn 1 a b) : D.path n t + D.disp n t ∈ openColumn 1 a b := by
  have hη := D.target.eta_pos
  obtain ⟨i, v, hv, he, hsum, -⟩ := D.exists_assoc n ht
  rw [hsum]
  have hw := D.maps.mapsTo i hv
  have hz := D.target.inside (D.δ i (D.G i v))
    (Or.inl (D.curves'.covered ▸ mem_iUnion.2 ⟨i, _, hw, rfl⟩))
  have hv1 : v ∈ Ioo a b := by
    rw [he] at hm
    simpa [D.curves.height i v hv] using hm.2.2
  refine ⟨hz.1, hz.2.1, ?_⟩
  rw [D.curves'.height i _ hw]
  have hrw : D.G i v ∈ Icc a b := by
    have := hz.2.2
    rwa [D.curves'.height i _ hw] at this
  have hedge : ∀ y, y = a ∨ y = b → D.G i v ≠ y := fun y hy h => by
    have hyb : y ∈ D.band := by
      rcases hy with rfl | rfl
      exacts [Or.inl ⟨le_rfl, by linarith⟩, Or.inr ⟨by linarith, le_rfl⟩]
    have hyr := (D.band_iff hyb).2 (show y ∈ turnRange a b _ _ i by rw [← h]; exact hw)
    obtain rfl := (D.maps.strictMonoOn i).injOn hv hyr (h.trans (D.map_band hyb hyr).symm)
    rcases hy with rfl | rfl
    exacts [lt_irrefl _ hv1.1, lt_irrefl _ hv1.2]
  exact ⟨lt_of_le_of_ne hrw.1 (hedge a (Or.inl rfl)).symm,
    lt_of_le_of_ne hrw.2 (hedge b (Or.inr rfl))⟩

/-- Straight segments keep the points of the pieces apart. -/
theorem segments_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (n n' : Option (SliceIndex x 2))
    {t t' : ℝ} (ht : t ∈ Icc (D.lo n) (D.hi n)) (ht' : t' ∈ Icc (D.lo n') (D.hi n'))
    (he : D.path n t + s • D.disp n t = D.path n' t' + s • D.disp n' t') :
    D.path n t = D.path n' t' := by
  obtain ⟨i, v, hv, h1, h2, -⟩ := D.exists_assoc n ht
  obtain ⟨i', v', hv', h1', h2', -⟩ := D.exists_assoc n' ht'
  by_contra hne
  rw [h1, h1'] at hne
  obtain ⟨l, hl⟩ : ∃ l : Fin 3, 0 < (D.γ i v l - D.γ i' v' l) *
      (D.δ i (D.G i v) l - D.δ i' (D.G i' v') l) := D.apart hv hv' hne
  rw [← h1, ← h1', ← h2, ← h2'] at hl
  exact ne_of_apart hs hl he

/-- The points of the pieces are those of the strands. -/
theorem covers : (slabPicture φ T a b).ribbonSet =
    ⋃ n, D.path n '' Icc (D.lo n) (D.hi n) := by
  rw [D.curves.covered]
  refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun n => ?_)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨n, t, ht, he⟩ := D.exists_piece hv
    exact mem_iUnion.2 ⟨n, t, ht, he⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, v, hv, he, -⟩ := D.exists_assoc n ht
    exact mem_iUnion.2 ⟨i, v, hv, he.symm⟩

/-- The displaced pieces cover the target. -/
theorem covers_target : ⋃ n, (fun t => D.path n t + D.disp n t) '' Icc (D.lo n) (D.hi n) =
    Q.ribbonSet := by
  rw [D.curves'.covered]
  refine Subset.antisymm (iUnion_subset fun n => ?_) (iUnion_subset fun i => ?_)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, v, hv, -, h2, -⟩ := D.exists_assoc n ht
    exact mem_iUnion.2 ⟨i, _, D.maps.mapsTo i hv, h2.symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := D.maps.surjOn i hw
    obtain ⟨n, t, ht, he⟩ := D.exists_piece hv
    obtain ⟨i', v', hv', he', h2, -⟩ := D.exists_assoc n ht
    exact mem_iUnion.2 ⟨n, t, ht, h2.trans (D.image_eq_of_eq hv' hv (he'.symm.trans he))⟩

/-- Corresponding strand points have one colour and vertical directions of one sign. -/
theorem strand_sign {i : SliceIndex x 2} {v : ℝ} (hv : v ∈ turnRange a b D.f D.m i)
    (hne : ∀ j, i = midIndex j → v ≠ D.m)
    {d d' : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (slabPicture φ T a b).ribbons) (hd' : d' ∈ Q.ribbons)
    (hdp : d.framed.proj = D.γ i v) (hp : d'.framed.proj = D.δ i (D.G i v)) :
    d.colour = d'.colour ∧ 0 < coord 1 d.direction * coord 1 d'.direction := by
  have hη := D.target.eta_pos
  by_cases hb : v ∈ D.band
  · rw [D.map_band hb hv, ← D.eq_band hb hv] at hp
    exact D.target.sign_of_band hd hd' (hdp.trans hp.symm)
      (by rw [hdp, D.curves.height i v hv]; exact hb)
  have hI : v ∈ Ioo (bound a (fun _ => min D.m D.f) i) (bound b (fun _ => max D.m D.f) i) := by
    have key : ¬(v = bound a (fun _ => min D.m D.f) i ∨ v = bound b (fun _ => max D.m D.f) i) :=
      fun h => by
        rcases bound_eq_or D.face h with ⟨j, hij, hvj⟩ | hva | hvb
        · exact hne j hij hvj
        · exact hb (Or.inl ⟨hva.ge, by linarith⟩)
        · exact hb (Or.inr ⟨by linarith, hvb.le⟩)
    exact ⟨lt_of_le_of_ne hv.1 fun h => key (Or.inl h.symm),
      lt_of_le_of_ne hv.2 fun h => key (Or.inr h)⟩
  have hlo : bound a (fun _ => min D.m D.f) i ∈ turnRange a b D.f D.m i :=
    left_mem_Icc.2 (hv.1.trans hv.2)
  have hhi : bound b (fun _ => max D.m D.f) i ∈ turnRange a b D.f D.m i :=
    right_mem_Icc.2 (hv.1.trans hv.2)
  obtain ⟨hc, hs⟩ := D.curves.ends d hd i v hI hdp
  obtain ⟨hc', hs'⟩ := D.curves'.ends d' hd' i (D.G i v)
    ⟨lt_of_le_of_lt (D.maps.mapsTo i hlo).1 (D.maps.strictMonoOn i hlo hv hI.1),
      lt_of_lt_of_le (D.maps.strictMonoOn i hv hhi hI.2) (D.maps.mapsTo i hhi).2⟩ hp
  refine ⟨hc.trans hc'.symm, ?_⟩
  cases hb' : (endAt D.e i).2 <;> simp only [hb', cond_true, cond_false] at hs hs'
  exacts [mul_pos_of_neg_of_neg hs hs', mul_pos hs hs']

/-- The displaced direction has the colour and the vertical sign of the target. -/
theorem piece_sign (n : Option (SliceIndex x 2)) {t : ℝ} (ht : t ∈ Icc (D.lo n) (D.hi n))
    {d d' : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (slabPicture φ T a b).ribbons) (hd' : d' ∈ Q.ribbons)
    (hp : d'.framed.proj = D.path n t + D.disp n t) (hne : coord 1 d'.direction ≠ 0)
    (hdp : d.framed.proj = D.path n t) :
    d.colour = d'.colour ∧ 0 < ((show EuclideanSpace ℝ (Fin 3) from d.direction.2) +
      D.param n d.direction.2 • deriv (D.disp n) t) 1 * coord 1 d'.direction := by
  obtain ⟨i, v, hv, h1, h2, hsome, hnone⟩ := D.exists_assoc n ht
  have hp' := hp.trans h2
  have hvm : ∀ j, i = midIndex j → v ≠ D.m := by
    rintro j rfl rfl
    refine hne ?_
    rw [show D.G (midIndex j) D.m = D.m' from D.maps.top j] at hp'
    have hδm := D.turn'.graph j 0 (left_mem_Icc.2 D.turn'.pos.le)
    simp only [mul_zero, add_zero, D.turn'.height_top] at hδm
    obtain ⟨ρ, -, hρ⟩ := D.tangent' d' hd' D.xs
      ⟨by linarith [D.turn'.pos], by linarith [D.turn'.pos]⟩ (hp'.trans hδm)
    have hz : deriv D.Hq D.xs = 0 := (mul_eq_zero.1 D.turn'.deriv_top).resolve_left D.sign.2.1
    show EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) d'.direction.2 = 0
    rw [hρ]
    simp [hz]
  obtain ⟨hcol, hpos⟩ := D.strand_sign hv hvm hd hd' (hdp.trans h1) hp'
  refine ⟨hcol, ?_⟩
  rcases n with _ | k
  · obtain ⟨-, -, htop, j, hij⟩ := hnone rfl
    have htx : t ≠ D.x₀ := htop (hvm j hij)
    have htI := D.mem_reach ht
    obtain ⟨ρ, -, hρ⟩ := D.tangent d hd t htI hdp
    have e1 : coord 1 d.direction = ρ * deriv D.Hp t := by
      show EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) d.direction.2 = _
      rw [hρ]
      simp
    have e2 : ((show EuclideanSpace ℝ (Fin 3) from d.direction.2) +
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) d.direction.2 • deriv D.turnDisp t) 1 =
          ρ * deriv D.Hq (t + (D.xs - D.x₀)) := by
      rw [show (show EuclideanSpace ℝ (Fin 3) from d.direction.2) = _ from hρ, hρ,
        (D.hasDerivAt_turnDisp t).deriv]
      simp
      ring
    show 0 < ((show EuclideanSpace ℝ (Fin 3) from d.direction.2) +
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) d.direction.2 • deriv D.turnDisp t) 1 *
          coord 1 d'.direction
    rw [e2]
    have h3 := D.turn.slope t htI htx
    have h4 := D.turn'.slope (t + (D.xs - D.x₀))
      ⟨by linarith [htI.1], by linarith [htI.2]⟩ (fun h => htx (by linarith))
    rw [show t + (D.xs - D.x₀) - D.xs = t - D.x₀ by ring] at h4
    have h5 : 0 < deriv D.Hp t * deriv D.Hq (t + (D.xs - D.x₀)) := by
      have := mul_pos h3 h4
      exact pos_of_mul_pos_right (a := (D.σ * (t - D.x₀)) ^ 2) (by linarith) (sq_nonneg _)
    have h6 := mul_pos hpos h5
    rw [e1] at h6
    exact pos_of_mul_pos_right (a := deriv D.Hp t ^ 2) (by linarith) (sq_nonneg _)
  · obtain ⟨rfl, rfl⟩ := hsome k rfl
    show 0 < ((show EuclideanSpace ℝ (Fin 3) from d.direction.2) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) d.direction.2 • deriv (D.armDisp i) v) 1 *
          coord 1 d'.direction
    rw [armDisp, (D.graphs i).vertical_direction D.cutoff.1 (D.smooth_map i).1 v d, mul_assoc]
    exact mul_pos ((D.smooth_map i).2 v) hpos

/-- In the straight ends nothing is displaced. -/
theorem face_disp (n : Option (SliceIndex x 2)) {t : ℝ} (ht : t ∈ Icc (D.lo n) (D.hi n))
    (hb : (D.path n t + D.disp n t) 1 ∈ D.band) :
    D.disp n t = 0 ∧ deriv (D.disp n) t = 0 := by
  have hη := D.target.eta_pos
  obtain ⟨i, v, hv, -, h2, hsome, hnone⟩ := D.exists_assoc n ht
  rw [h2, D.curves'.height i _ (D.maps.mapsTo i hv)] at hb
  have hvb := D.band_of_map hv hb
  rcases n with _ | k
  · exact absurd (hnone rfl).2.1 (D.band_far hvb).2.1.not_gt
  obtain ⟨rfl, rfl⟩ := hsome k rfl
  have hzero : ∀ y ∈ D.band, y ∈ turnRange a b D.f D.m i → D.armDisp i y = 0 := by
    intro y hy hyr
    have hyg : y ∈ D.graphRange i := by
      rcases i with i | j | i
      · exact hyr
      · refine D.mem_graphRange_mid.2 ⟨?_, (D.mem_mid.1 hyr).2⟩
        have hr := D.turn.pos
        obtain ⟨k1, k2⟩ := abs_lt.1 (D.zone j (D.reach / 8) ⟨by linarith, by linarith⟩).2.1
        have hle := (D.mem_mid.1 hyr).1
        have hfar := (D.band_far hy).2.1
        rcases D.face with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at hle ⊢
        · rw [abs_of_nonneg (by linarith)] at hfar
          linarith
        · rw [abs_of_nonpos (by linarith)] at hfar
          linarith
      · exact hyr
    exact strandDisp_eq_zero (D.graph_band hyg hy).1 (D.graph_band hyg hy).2
  refine ⟨hzero v hvb hv, ?_⟩
  show deriv (D.armDisp i) v = 0
  obtain ⟨⟨hma, hmb⟩, -⟩ := D.mem_slab
  obtain ⟨hb1, -⟩ := D.below
  obtain ⟨ha1, -⟩ := D.above
  have hw := D.width_pos
  have hsame : ∀ y, (y ∈ Icc a (a + η) ∧ v ∈ Icc a (a + η) ∨
      y ∈ Icc (b - η) b ∧ v ∈ Icc (b - η) b) → y ∈ turnRange a b D.f D.m i := by
    intro y hy
    have hyI : y ∈ Icc a b := by
      rcases hy with ⟨h, -⟩ | ⟨h, -⟩
      exacts [⟨h.1, by linarith [h.2]⟩, ⟨by linarith [h.1], h.2⟩]
    rcases i with i | j | i
    · exact hyI
    · refine D.mem_mid.2 ?_
      have h := (D.mem_mid.1 hv).1
      rcases D.face with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h ⊢ <;> rw [e2] <;>
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [hyI.1, hyI.2]⟩
    · exact hyI
  rcases hvb with hvb | hvb
  · exact deriv_eq_zero_of_eqOn (D.smooth (some i)).2 (show a < a + η by linarith) hvb
      fun y hy => hzero y (Or.inl hy) (hsame y (Or.inl ⟨hy, hvb⟩))
  · exact deriv_eq_zero_of_eqOn (D.smooth (some i)).2 (show b - η < b by linarith) hvb
      fun y hy => hzero y (Or.inr hy) (hsame y (Or.inr ⟨hy, hvb⟩))

/-- The ribbons run along the pieces. -/
theorem tangent_piece {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (slabPicture φ T a b).ribbons) (n : Option (SliceIndex x 2)) {t : ℝ}
    (ht : t ∈ Icc (D.lo n) (D.hi n)) (he : d.framed.proj = D.path n t) :
    ∃ r : ℝ, (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = r • deriv (D.path n) t := by
  rcases n with _ | i
  · obtain ⟨ρ, -, hρ⟩ := D.tangent d hd t (D.mem_reach ht) he
    refine ⟨ρ, ?_⟩
    show _ = ρ • deriv (turnPath D.Hp D.Zp) t
    rw [hρ, (hasDerivAt_turnPath D.turn.smooth_height D.turn.smooth_depth t).deriv]
  · obtain ⟨ρ, -, hρ⟩ := (D.graphs i).tangent_source d hd t (D.piece_subset ht)
      (he.trans (D.graph_eq (D.piece_subset ht)))
    exact ⟨ρ, hρ⟩

include D in
/-- A slice with a turning point has no coupons in the slab. -/
theorem not_mem_couponSet (hφ : IsPositiveEmbedding o φ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ couponSet φ T) : q ∉ columnBox a b := fun hb => by
  obtain ⟨c', hc', -⟩ := D.target.coupons_shown.exists_coupon hφ.1.injective hq hb
  have : c' ∈ (slabPicture φ T a b).coupons := hc'
  rw [D.no_coupons] at this
  exact this.elim

/-- A piece runs over an interval. -/
theorem lo_lt_hi (n : Option (SliceIndex x 2)) : D.lo n < D.hi n := by
  have hab := D.mem_slab.1.1.trans D.mem_slab.1.2
  rcases n with _ | i | j | i
  · show D.x₀ - D.reach / 2 < D.x₀ + D.reach / 2
    linarith [D.turn.pos]
  · exact hab
  · exact min_lt_max.2 fun h => D.armHeight_lt.2.2.ne (congrArg (D.σ * ·) h)
  · exact hab

/-- The coordinate of a point of a piece is the coordinate along it. -/
theorem param_path (n : Option (SliceIndex x 2)) (t : ℝ) : D.param n (D.path n t) = t := by
  rcases n with _ | i
  exacts [(turnPath_apply _ _ t).1, (D.graphs i).height_source t]

include D in
/-- **A plan gives the move.** -/
theorem exists_isMovedIn [T2Space M] (hφ : IsPositiveEmbedding o φ) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ (slabPicture φ T' a b).ribbonSet = Q.ribbonSet ∧
      (slabPicture φ T' a b).coupons = Q.coupons ∧ IsStraightSlice φ T' x a b := by
  classical
  set ι := (Fintype.equivFin (Option (SliceIndex x 2))).symm
  let mv : PieceMove φ T a b :=
    { count := Fintype.card (Option (SliceIndex x 2))
      lo := fun n => D.lo (ι n)
      hi := fun n => D.hi (ι n)
      param := fun n => D.param (ι n)
      path := fun n => D.path (ι n)
      disp := fun n => D.disp (ι n)
      body := ∅
      bodyDisp := fun _ => 0
      widen := 0
      heighten := 0
      lo_lt_hi := fun n => D.lo_lt_hi _
      param_vertical := fun n => by
        rcases ι n with _ | i <;> simp [TurnPlan.param]
      smooth_path := fun n => (D.smooth _).1
      smooth_disp := fun n => (D.smooth _).2
      param_path := fun n t _ => D.param_path _ t
      stretch := fun n t => D.stretch _ t
      covers := D.covers.trans
        (ι.surjective.iUnion_comp fun n => D.path n '' Icc (D.lo n) (D.hi n)).symm
      tangent := fun d hd n t ht he => D.tangent_piece hd _ ht he
      framed_left := D.curves.framed_left
      agree_disp := fun n n' v hv hm => D.agree _ _ hv hm
      disp_fixed := fun n t ht hU => D.fixed _ ht hU
      target_mem := fun n t ht hm => D.stays _ ht hm
      injective := fun s hs n n' t ht t' ht' he => D.segments_injective hs _ _ ht ht' he
      isCompact_body := isCompact_empty
      body_subset := empty_subset _
      smooth_bodyDisp := contDiff_const
      covers_coupons := fun q hq => (D.not_mem_couponSet hφ hq.1 hq.2).elim
      bodyDisp_fderiv := fun q hq => hq.elim
      neg_one_lt_widen := by norm_num
      neg_one_lt_heighten := by norm_num
      body_target := fun q hq => hq.elim
      injOn_body := fun _ _ => injOn_empty _
      apart := fun _ _ _ _ _ q hq => hq.elim
      port_param := fun h => (Set.not_nonempty_empty h).elim
      port_disp := fun c p q hq hb => (D.not_mem_couponSet hφ
        (mem_iUnion.2 ⟨c, _, (T.1.label c).portPoint_mem p, hq.symm⟩) hb).elim }
  exact mv.exists_isStraightSlice hφ D.target.slice D.target.inside D.target.eta_pos
    D.target.eta_lt D.target.low D.target.high D.target.low' D.target.high'
    ((ι.surjective.iUnion_comp fun n =>
      (fun t => D.path n t + D.disp n t) '' Icc (D.lo n) (D.hi n)).trans D.covers_target)
    (by rw [D.no_coupons, D.no_coupons', image_empty])
    (fun n t ht d' hd' hp hne _ d hd hdp => D.piece_sign _ ht hd hd' hp hne hdp)
    fun n t ht hb => D.face_disp _ ht hb

end TurnPlan

/-- **Cups and caps.** A straight cup or cap is moved onto every target of the same slice. -/
theorem exists_isMovedIn_slice_turning [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (S : SliceTarget φ T x a b η Q) {e : TangleEnd κ} (hgen : x.gen = .cup e ∨ x.gen = .cap e) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ (slabPicture φ T' a b).ribbonSet = Q.ribbonSet ∧
      (slabPicture φ T' a b).coupons = Q.coupons ∧ IsStraightSlice φ T' x a b := by
  obtain ⟨f, m, γ, hf, hm, hC, hγ, hmeet, hlt⟩ :=
    exists_turning S.shown.slice (fun z hz => (S.shown.inside z hz).2.2) hgen
  obtain ⟨f', m', δ, hf', hm', hC', hδ, hmeet', hlt'⟩ :=
    exists_turning S.slice (fun z hz => (S.inside z hz).2.2) hgen
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∧ f = b ∨ σ = -1 ∧ f = a) ∧ f' = f := by
    rcases hf with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ <;> rcases hf' with ⟨hg', rfl⟩ | ⟨hg', rfl⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · rw [hg] at hg'; cases hg'
    · rw [hg] at hg'; cases hg'
    · exact ⟨-1, Or.inr ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨_, ⟨D⟩⟩ := S.nonempty_turnPlan hσ hm hm' hγ hmeet hlt hC hδ hmeet' hlt' hC'
  exact D.exists_isMovedIn hφ

end RibbonSkein.OtherBridge
