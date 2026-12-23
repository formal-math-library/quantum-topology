/-
Collars at the boundary circles of immersed discs, and the return to flat discs.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Shrink
import Canon.Lemmas.DiscEmbedding.Endgame.FlatDiscOfHandle
import Canon.Lemmas.DiscEmbedding.Framing.Boundary

/-!
# Boundary collars of immersed discs

Finitely many generically immersed discs with disjoint boundary circles have normal thickenings
which are, together, injective on thin collars over the circles, the collars missing the rest of
the thin discs and any given closed set in the interior.  The discs shrunk by such a collar are
thickened discs in the interior, attached along their circles to the union of the collars.
Conversely, fillings of the handle placed in the interior off the collars, each one glued to the
inner edge of its collar, give disjoint flat discs which over the circles are the given
thickenings, squeezed in the fibres.

## Main definitions

* `DiscEmbedding.rimBlock δ`: the collar of width and radius `δ`.
* `DiscEmbedding.IsCollared F δ`: the collars of width `δ` are embedded and met by nothing else.
* `DiscEmbedding.collarUnion F δ`: the half collars.

## Main results

* `DiscEmbedding.exists_isCollared`: collars exist.
* `DiscEmbedding.IsCollared.shrunkDisc_mem_collarUnion_iff`: shrunk discs are attached to them.
* `DiscEmbedding.exists_flatDiscs_of_fillings`: back to flat discs.
-/

open Set Metric Function Filter OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed disc. -/
private abbrev D₂ : Set P₂ := closedBall 0 1

/-- The circle. -/
private abbrev S₁ : Set P₂ := sphere 0 1

open BingWhitehead (SolidTorus torusInterior)

/-- The collar of width and radius `δ` over the circle, in the coordinates of a thickening. -/
def rimBlock (δ : ℝ) : Set (P₂ × P₂) := {p | 1 - δ ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ δ}

/-- Collars are compact. -/
theorem isCompact_rimBlock (δ : ℝ) : IsCompact (rimBlock δ) := by
  refine ((isCompact_closedBall (0 : P₂) 1).prod
    (isCompact_closedBall (0 : P₂) δ)).of_isClosed_subset
    ?_ fun p hp => ⟨mem_closedBall_zero_iff.2 hp.2.1, mem_closedBall_zero_iff.2 hp.2.2⟩
  exact (isClosed_le continuous_const continuous_fst.norm).inter
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {f : ι → P₂ → M} {F : ι → P₂ × P₂ → M} {δ : ℝ}

/-- The collars of width `δ` of a family of thickened discs are embedded, and no other point of
the discs thickened by `δ` lies on them. -/
structure IsCollared (F : ι → P₂ × P₂ → M) (δ : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < δ
  /-- It is less than one. -/
  lt_one : δ < 1
  /-- A point of a collar is the image of one point only. -/
  eq_of_apply_eq : ∀ i j, ∀ p ∈ rimBlock δ, ∀ q : P₂ × P₂, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ δ →
    F i p = F j q → i = j ∧ p = q

/-- The half collars. -/
def collarUnion (F : ι → P₂ × P₂ → M) (δ : ℝ) : Set M := ⋃ i, F i '' rimBlock (δ / 2)

/-- Half collars are in collars. -/
theorem rimBlock_half_subset (hδ : 0 ≤ δ) : rimBlock (δ / 2) ⊆ rimBlock δ :=
  fun _ hp => ⟨by linarith [hp.1], hp.2.1, by linarith [hp.2.2]⟩

/-- The half collars form a compact set. -/
theorem isCompact_collarUnion [Finite ι] (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (δ : ℝ) : IsCompact (collarUnion F δ) :=
  isCompact_iUnion fun i => (isCompact_rimBlock _).image_of_continuousOn
    ((hF i).contMDiffOn.continuousOn.mono fun _ hp =>
      ⟨mem_closedBall_zero_iff.2 hp.2.1, mem_univ _⟩)

/-- **Collars exist.** Thickenings of discs with embedded disjoint boundary circles are collared,
and their collars avoid a given closed set of the interior. -/
theorem exists_isCollared [T2Space M] [Finite ι]
    (hf : ∀ i, InjOn (f i) S₁)
    (hdisj : Pairwise fun i j => Disjoint (f i '' S₁) (f j '' S₁))
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) {X : Set M} (hX : IsClosed X)
    (hXint : X ⊆ (𝓡∂ 4).interior M) :
    ∃ δ, IsCollared F δ ∧ ∀ i, ∀ p ∈ rimBlock δ, F i p ∉ X := by
  set C : Set ((P₂ × P₂) × (P₂ × P₂)) := (S₁ ×ˢ {(0 : P₂)}) ×ˢ (D₂ ×ˢ {(0 : P₂)}) with hC
  set P : (P₂ × P₂) × (P₂ × P₂) → Prop := fun z =>
    z.1 ∈ D₂ ×ˢ (univ : Set P₂) → z.2 ∈ D₂ ×ˢ (univ : Set P₂) →
      ∀ i j, (F i z.1 = F j z.2 → i = j ∧ z.1 = z.2) ∧ F i z.1 ∉ X
  have hnear : ∀ z ∈ C, ∀ᶠ w in 𝓝 z, P w := by
    rintro ⟨⟨s, u⟩, ⟨x, v⟩⟩ ⟨⟨hs, rfl : u = 0⟩, ⟨hx, rfl : v = 0⟩⟩
    have hsD : s ∈ D₂ := sphere_subset_closedBall hs
    have hc : ∀ (i : ι) (p : P₂ × P₂), p ∈ D₂ ×ˢ (univ : Set P₂) →
        ContinuousWithinAt (F i) (D₂ ×ˢ univ) p := fun i p hp =>
      (hF i).contMDiffOn.continuousOn p hp
    have h1 : (s, (0 : P₂)) ∈ D₂ ×ˢ (univ : Set P₂) := ⟨hsD, mem_univ _⟩
    have h2 : (x, (0 : P₂)) ∈ D₂ ×ˢ (univ : Set P₂) := ⟨hx, mem_univ _⟩
    suffices H : ∀ i j, ∀ᶠ w in 𝓝 ((s, (0 : P₂)), (x, (0 : P₂))),
        w.1 ∈ D₂ ×ˢ (univ : Set P₂) → w.2 ∈ D₂ ×ˢ (univ : Set P₂) →
          (F i w.1 = F j w.2 → i = j ∧ w.1 = w.2) ∧ F i w.1 ∉ X from
      (eventually_all.2 fun i => eventually_all.2 (H i)).mono fun w hw h1 h2 i j => hw i j h1 h2
    intro i j
    have hX' : ∀ᶠ w in 𝓝 ((s, (0 : P₂)), (x, (0 : P₂))),
        w.1 ∈ D₂ ×ˢ (univ : Set P₂) → F i w.1 ∉ X :=
      (continuousAt_fst (p := ((s, (0 : P₂)), (x, (0 : P₂))))).eventually
        (eventually_nhdsWithin_iff.1 ((hc i _ h1).eventually_mem (hX.isOpen_compl.mem_nhds
          fun hmem => disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (hXint hmem)
            (((hF i).mem_boundary_iff s hsD 0).2 hs))))
    suffices H' : ∀ᶠ w in 𝓝 ((s, (0 : P₂)), (x, (0 : P₂))),
        w.1 ∈ D₂ ×ˢ (univ : Set P₂) → w.2 ∈ D₂ ×ˢ (univ : Set P₂) →
          F i w.1 = F j w.2 → i = j ∧ w.1 = w.2 from
      (H'.and hX').mono fun w hw h1 h2 => ⟨hw.1 h1 h2, hw.2 h1⟩
    by_cases he : F i (s, 0) = F j (x, 0)
    · have hxs : x ∈ S₁ := ((hF j).mem_boundary_iff x hx 0).1
        (he ▸ ((hF i).mem_boundary_iff s hsD 0).2 hs)
      rw [(hF i).apply_zero s hsD, (hF j).apply_zero x hx] at he
      obtain rfl : i = j := by_contra fun hne =>
        (hdisj hne).le_bot ⟨mem_image_of_mem _ hs, he ▸ mem_image_of_mem _ hxs⟩
      have hsx : s = x := hf i hs hxs he
      subst hsx
      obtain ⟨r, hr, hinj⟩ := exists_injOn_nhdsWithin (hF i) h1
      filter_upwards [continuousAt_fst.preimage_mem_nhds (ball_mem_nhds _ hr),
        continuousAt_snd.preimage_mem_nhds (ball_mem_nhds _ hr)] with w hw1 hw2 hd1 hd2 hw
      exact ⟨rfl, hinj ⟨hd1, hw1⟩ ⟨hd2, hw2⟩ hw⟩
    · have hne : ∀ᶠ w in 𝓝[(D₂ ×ˢ univ) ×ˢ (D₂ ×ˢ univ)] ((s, (0 : P₂)), (x, (0 : P₂))),
          F i w.1 ≠ F j w.2 :=
        (((ContinuousWithinAt.comp (f := fun w : (P₂ × P₂) × (P₂ × P₂) => w.1)
            (x := ((s, 0), (x, 0))) (hc i _ h1) continuousWithinAt_fst fun w hw => hw.1).prodMk
          (ContinuousWithinAt.comp (f := fun w : (P₂ × P₂) × (P₂ × P₂) => w.2)
            (x := ((s, 0), (x, 0))) (hc j _ h2) continuousWithinAt_snd
              fun w hw => hw.2)).eventually_mem
            (isClosed_diagonal.isOpen_compl.mem_nhds he))
      exact (eventually_nhdsWithin_iff.1 hne).mono fun w hw hd1 hd2 e =>
        absurd e (hw ⟨hd1, hd2⟩)
  obtain ⟨V, hV, hCV, hVP⟩ : ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ w ∈ V, P w := by
    obtain ⟨V, hV, hCV, hVP⟩ :=
      eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 hnear)
    exact ⟨V, hV, hCV, hVP⟩
  obtain ⟨ρ, hρ, hρV⟩ := (((isCompact_sphere (0 : P₂) 1).prod isCompact_singleton).prod
    ((isCompact_closedBall (0 : P₂) 1).prod isCompact_singleton)).exists_thickening_subset_open
      hV hCV
  have hδ : 0 < min (ρ / 2) (1 / 2) := lt_min (half_pos hρ) (by norm_num)
  have key : ∀ p ∈ rimBlock (min (ρ / 2) (1 / 2)), ∀ q : P₂ × P₂, ‖q.1‖ ≤ 1 →
      ‖q.2‖ ≤ min (ρ / 2) (1 / 2) → P (p, q) := fun p hp q hq hq' => by
    have hp0 : 0 < ‖p.1‖ := by linarith [hp.1, min_le_right (ρ / 2) (1 / 2)]
    refine hVP _ (hρV (mem_thickening_iff.2
      ⟨((‖p.1‖⁻¹ • p.1, 0), (q.1, 0)), ⟨⟨?_, rfl⟩, mem_closedBall_zero_iff.2 hq, rfl⟩, ?_⟩))
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
    · rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      simp only [dist_eq_norm, sub_zero, sub_self, norm_zero]
      refine ⟨⟨?_, by linarith [hp.2.2, min_le_left (ρ / 2) (1 / 2)]⟩, hρ,
        by linarith [min_le_left (ρ / 2) (1 / 2)]⟩
      rw [show p.1 - ‖p.1‖⁻¹ • p.1 = (1 - ‖p.1‖⁻¹) • p.1 by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, ← abs_of_pos hp0, ← abs_mul, sub_mul, abs_of_pos hp0,
        inv_mul_cancel₀ hp0.ne', one_mul, abs_sub_comm, abs_of_nonneg (by linarith [hp.2.1])]
      linarith [hp.1, min_le_left (ρ / 2) (1 / 2)]
  refine ⟨_, ⟨hδ, (min_le_right _ _).trans_lt (by norm_num), fun i j p hp q hq hq' =>
    (key p hp q hq hq' ⟨mem_closedBall_zero_iff.2 hp.2.1, mem_univ _⟩
      ⟨mem_closedBall_zero_iff.2 hq, mem_univ _⟩ i j).1⟩, fun i p hp => ?_⟩
  exact (key p hp p hp.2.1 hp.2.2 ⟨mem_closedBall_zero_iff.2 hp.2.1, mem_univ _⟩
    ⟨mem_closedBall_zero_iff.2 hp.2.1, mem_univ _⟩ i i).2

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- A point of a shrunk disc with a thin fibre coordinate lies on the half collars exactly on or
over the unit circle and beyond. -/
theorem IsCollared.shrunkDisc_mem_collarUnion_iff (h : IsCollared F δ) (i : ι) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ δ / 2) :
    shrunkDisc (F i) δ (z, w) ∈ collarUnion F δ ↔ ‖z‖ = 1 := by
  have hw' : ‖toPlane w‖ ≤ δ / 2 := by rwa [LinearIsometryEquiv.norm_map]
  constructor
  · intro hmem
    obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 hmem
    obtain ⟨-, rfl⟩ := h.eq_of_apply_eq j i p (rimBlock_half_subset h.pos.le hp)
      (shrinkMap δ (z, w)) ((norm_shrinkDisc_lt h.lt_one z).le.trans (by linarith [h.pos]))
      (hw'.trans (by linarith [h.pos])) hpe
    refine le_antisymm hz (not_lt.1 fun hlt => ?_)
    linarith [hp.1, show ‖(shrinkMap δ (z, w)).1‖ < 1 - δ / 2 from
      norm_shrinkDisc_lt_of_norm_lt h.pos h.lt_one hlt]
  · intro hz1
    refine mem_iUnion.2 ⟨i, shrinkMap δ (z, w), ?_, rfl⟩
    have : ‖(shrinkMap δ (z, w)).1‖ = 1 - δ / 2 := by
      show ‖shrinkDisc δ z‖ = _
      rw [shrinkDisc_of_norm_eq_one h.pos h.lt_one hz1, norm_smul, LinearIsometryEquiv.norm_map,
        hz1, mul_one, Real.norm_of_nonneg (by linarith [h.lt_one])]
    exact ⟨by rw [this], by linarith [h.pos], hw'⟩

/-- The thin collar of the handle is closed. -/
theorem isClosed_thinCollar : IsClosed thinCollar :=
  ((isClosed_le continuous_const continuous_fst.norm).inter
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))).inter
        (isClosed_le continuous_snd.norm continuous_const)

/-- The collar of the handle in the coordinates of a thickening: radius `1` to `1 - δ / 2`, radius
`2` to the boundary, the fibre scaled by `δ / 2`. -/
def collarCoord (δ : ℝ) (x : ℂ × ℂ) : P₂ × P₂ :=
  (((1 - δ / 2 + (‖x.1‖ - 1) * (δ / 2)) / ‖x.1‖) • toPlane x.1, (δ / 2) • toPlane x.2)

/-- The radius of the collar coordinate. -/
theorem norm_collarCoord_fst (hδ : 0 < δ) (hδ1 : δ < 1) {x : ℂ × ℂ} (hx : x ∈ thinCollar) :
    ‖(collarCoord δ x).1‖ = 1 - δ / 2 + (‖x.1‖ - 1) * (δ / 2) := by
  have h0 : 0 < ‖x.1‖ := one_pos.trans_le hx.1.1
  have h : 0 ≤ 1 - δ / 2 + (‖x.1‖ - 1) * (δ / 2) := by nlinarith [hx.1.1]
  rw [collarCoord, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (div_nonneg h h0.le), div_mul_cancel₀ _ h0.ne']

/-- The collar coordinates are in the half collar. -/
theorem collarCoord_mem_rimBlock (hδ : 0 < δ) (hδ1 : δ < 1) {x : ℂ × ℂ} (hx : x ∈ thinCollar) :
    collarCoord δ x ∈ rimBlock (δ / 2) := by
  have hn := norm_collarCoord_fst hδ hδ1 hx
  refine ⟨by rw [hn]; nlinarith [hx.1.1], by rw [hn]; nlinarith [hx.1.2.1], ?_⟩
  show ‖(δ / 2) • toPlane x.2‖ ≤ δ / 2
  rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_right (by linarith) (le_trans hx.2 (by norm_num))

/-- The collar coordinates are one to one. -/
theorem injOn_collarCoord (hδ : 0 < δ) (hδ1 : δ < 1) : InjOn (collarCoord δ) thinCollar := by
  intro x hx y hy he
  have hn := congrArg (fun p : P₂ × P₂ => ‖p.1‖) he
  simp only [norm_collarCoord_fst hδ hδ1 hx, norm_collarCoord_fst hδ hδ1 hy] at hn
  have hxy : ‖x.1‖ = ‖y.1‖ := by
    nlinarith
  have h1 := congrArg Prod.fst he
  simp only [collarCoord, hxy] at h1
  have hne : (1 - δ / 2 + (‖y.1‖ - 1) * (δ / 2)) / ‖y.1‖ ≠ 0 := by
    have := one_pos.trans_le hy.1.1
    exact (div_pos (by nlinarith [hy.1.1]) this).ne'
  exact Prod.ext (toPlane.injective (smul_right_injective P₂ hne h1))
    (toPlane.injective (smul_right_injective P₂ (half_pos hδ).ne' (congrArg Prod.snd he :)))

/-- The collar coordinates are continuous. -/
theorem continuousOn_collarCoord : ContinuousOn (collarCoord δ) thinCollar := by
  have hn : Continuous fun x : ℂ × ℂ => ‖x.1‖ := continuous_fst.norm
  refine ContinuousOn.prodMk (ContinuousOn.smul (ContinuousOn.div
    (continuous_const.add ((hn.sub continuous_const).mul continuous_const)).continuousOn
    hn.continuousOn fun x hx => (one_pos.trans_le hx.1.1).ne')
    (toPlane.continuous.comp continuous_fst).continuousOn)
    (show Continuous fun x : ℂ × ℂ => (δ / 2) • toPlane x.2 by fun_prop).continuousOn

/-- **Back to flat discs.** For each disc let a filling of the handle have its inside in the
interior, off the half collars except for the rim, where it is the inner edge of the collar, and
let different fillings be disjoint.  Then there are disjoint flat discs which over the circles
are the thickenings with the fibres squeezed to radius `δ / 2 * (3 / 8)`. -/
theorem exists_flatDiscs_of_fillings [T2Space M]
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (h : IsCollared F δ)
    {T : ι → LevelTori ℂ (SolidTorus ℂ)} (Φ : ∀ i, DesignFilling (T i))
    (hroot : ∀ i j, range ((T i).chart [] j) ⊆ torusInterior ℂ) {κ : ι → ℂ × ℂ → M}
    (hκc : ∀ i, ContinuousOn (κ i) (Φ i).inside) (hκi : ∀ i, InjOn (κ i) (Φ i).inside)
    (hκint : ∀ i, MapsTo (κ i) (Φ i).inside ((𝓡∂ 4).interior M))
    (hκdisj : Pairwise fun i j => Disjoint (κ i '' (Φ i).inside) (κ j '' (Φ j).inside))
    (hκrim : ∀ i, ∀ x ∈ (Φ i).inside, x ∈ thinCollar →
      κ i x = shrunkDisc (F i) δ (x.1, (δ / 2 : ℝ) • x.2))
    (hκoff : ∀ i, ∀ x ∈ (Φ i).inside, κ i x ∈ collarUnion F δ → x ∈ thinCollar) :
    ∃ e : ι → D₂ × P₂ → M, (∀ i, TopManifold.IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (∀ i (s : S₁) (v : P₂), e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
        F i (s, (δ / 2 * (3 / 8)) • univUnitBall v)) ∧
      ∀ i, range (e i) ⊆ collarUnion F δ ∪ κ i '' (Φ i).inside := by
  classical
  have hD : MapsTo (collarCoord δ) thinCollar (D₂ ×ˢ (univ : Set P₂)) := fun x hx =>
    ⟨mem_closedBall_zero_iff.2 (collarCoord_mem_rimBlock h.pos h.lt_one hx).2.1, mem_univ _⟩
  let κ' : ι → ℂ × ℂ → M := fun i x =>
    if x ∈ thinCollar then F i (collarCoord δ x) else κ i x
  have hrim1 : ∀ i, ∀ x ∈ (Φ i).inside, x ∈ thinCollar → ‖x.1‖ = 1 := by
    intro i x hx hxc
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · have := (Φ i).injOn (DesignFilling.collar_subset (hroot i) hxc.1) hz.1
        ((Φ i).eqOn_collar hxc.1)
      exact le_antisymm (this.symm ▸ (mem_innerHandle hz.2).1) hxc.1.1
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      refine absurd ?_
        ((Φ i).notMem_gap (k := some k.1) (DesignFilling.collar_subset (hroot i) hxc.1))
      rw [(Φ i).eqOn_collar hxc.1]
      exact hk
  have heq : ∀ i, ∀ x ∈ (Φ i).inside, κ' i x = κ i x := fun i x hx => by
    by_cases hxc : x ∈ thinCollar
    · have h1 := hrim1 i x hx hxc
      simp only [κ', if_pos hxc, hκrim i x hx hxc, shrunkDisc, comp_apply, shrinkMap, collarCoord,
        shrinkDisc_of_norm_eq_one h.pos h.lt_one h1, h1, sub_self, zero_mul, add_zero, div_one,
        map_smul]
    · simp only [κ', if_neg hxc]
  have hκ'c : ∀ i, ContinuousOn (κ' i) ((Φ i).inside ∪ thinCollar) := fun i =>
    (hκc i).congr (heq i) |>.union_of_isClosed
      (((hF i).contMDiffOn.continuousOn.comp continuousOn_collarCoord hD).congr
        fun x hx => if_pos hx)
      ((Φ i).isCompact_inside (hroot i)).isClosed isClosed_thinCollar
  have hmix : ∀ i j, ∀ x ∈ thinCollar, ∀ y ∈ (Φ j).inside, κ' i x = κ' j y →
      i = j ∧ y ∈ thinCollar := fun i j x hx y hy he => by
    rw [heq j y hy, show κ' i x = F i (collarCoord δ x) from if_pos hx] at he
    have hyc := hκoff j y hy (he ▸ mem_iUnion.2
      ⟨i, mem_image_of_mem _ (collarCoord_mem_rimBlock h.pos h.lt_one hx)⟩)
    rw [← heq j y hy, show κ' j y = F j (collarCoord δ y) from if_pos hyc] at he
    have hq := collarCoord_mem_rimBlock h.pos h.lt_one hyc
    exact ⟨(h.eq_of_apply_eq i j _ (rimBlock_half_subset h.pos.le
      (collarCoord_mem_rimBlock h.pos h.lt_one hx)) _ hq.2.1 (hq.2.2.trans (by linarith [h.pos]))
      he).1, hyc⟩
  have hcc : ∀ i j, ∀ x ∈ thinCollar, ∀ y ∈ thinCollar, κ' i x = κ' j y → i = j ∧ x = y := by
    intro i j x hx y hy he
    rw [show κ' i x = F i (collarCoord δ x) from if_pos hx,
      show κ' j y = F j (collarCoord δ y) from if_pos hy] at he
    have hq := collarCoord_mem_rimBlock h.pos h.lt_one hy
    obtain ⟨hij, hc⟩ := h.eq_of_apply_eq i j _ (rimBlock_half_subset h.pos.le
      (collarCoord_mem_rimBlock h.pos h.lt_one hx)) _ hq.2.1 (hq.2.2.trans (by linarith [h.pos])) he
    exact ⟨hij, injOn_collarCoord h.pos h.lt_one hx hy hc⟩
  have hall : ∀ i j, ∀ x ∈ (Φ i).inside ∪ thinCollar, ∀ y ∈ (Φ j).inside ∪ thinCollar,
      κ' i x = κ' j y → i = j ∧ x = y := by
    intro i j x hx y hy he
    by_cases hxc : x ∈ thinCollar
    · by_cases hyc : y ∈ thinCollar
      · exact hcc i j x hxc y hyc he
      · exact absurd (hmix i j x hxc y (hy.resolve_right hyc) he).2 hyc
    by_cases hyc : y ∈ thinCollar
    · exact absurd (hmix j i y hyc x (hx.resolve_right hxc) he.symm).2 hxc
    have hx' := hx.resolve_right hxc
    have hy' := hy.resolve_right hyc
    rw [heq i x hx', heq j y hy'] at he
    obtain rfl : i = j := by_contra fun hne =>
      (hκdisj hne).le_bot ⟨mem_image_of_mem _ hx', he ▸ mem_image_of_mem _ hy'⟩
    exact ⟨rfl, hκi i hx' hy' he⟩
  have hflat : ∀ i, ∃ e, TopManifold.IsFlatDiscEmbedding e ∧
      range e ⊆ κ' i '' ((Φ i).inside ∪ thinCollar) ∧
      ∀ p, ‖(p.1 : P₂)‖ = 1 → e p = κ' i (discCoord p) := fun i =>
    (Φ i).exists_flatDisc (hroot i) (hκ'c i) (fun x hx y hy he => (hall i i x hx y hy he).2)
      (fun x hx => by
        rw [show κ' i x = F i (collarCoord δ x) from if_pos hx,
          (hF i).mem_boundary_iff _ (hD hx).1, mem_sphere_zero_iff_norm,
          norm_collarCoord_fst h.pos h.lt_one hx]
        constructor <;> intro he <;> nlinarith [h.pos])
      fun x hx => by
        rw [heq i x hx, ← mem_compl_iff, ModelWithCorners.compl_boundary]
        exact hκint i hx
  choose e he using hflat
  refine ⟨e, fun i => (he i).1, fun i j hij => ?_, fun i s => ?_, fun i => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    obtain ⟨x, hx, hx'⟩ := (he i).2.1 ⟨p, rfl⟩
    obtain ⟨y, hy, hy'⟩ := (he j).2.1 ⟨q, rfl⟩
    exact hij (hall i j x hx y hy (hx'.trans (hq.symm.trans hy'.symm))).1
  · intro v
    set p : D₂ × P₂ := (⟨s, sphere_subset_closedBall s.2⟩, v)
    have hs : ‖(s : P₂)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    have h2 : ‖(discCoord p).1‖ = 2 := by rw [norm_discCoord_fst, hs]; norm_num
    have hc : discCoord p ∈ thinCollar :=
      mem_thinCollar_of_one_le (by linarith) h2.le (norm_discCoord_snd_le p)
    rw [(he i).2.2 p hs, show κ' i (discCoord p) = F i (collarCoord δ (discCoord p)) from if_pos hc]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [collarCoord, h2]
      simp only [discCoord, toPlane, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]
      rw [show (1 - δ / 2 + ((2 : ℝ) - 1) * (δ / 2)) / 2 * 2 = 1 by ring, one_smul]
    · simp only [collarCoord, discCoord, toPlane, map_smul, LinearIsometryEquiv.apply_symm_apply,
        smul_smul]
      rfl
  · refine (he i).2.1.trans (image_subset_iff.2 fun x hx => ?_)
    by_cases hxc : x ∈ thinCollar
    · rw [mem_preimage, show κ' i x = F i (collarCoord δ x) from if_pos hxc]
      exact Or.inl (mem_iUnion.2
        ⟨i, mem_image_of_mem _ (collarCoord_mem_rimBlock h.pos h.lt_one hxc)⟩)
    · rw [mem_preimage, show κ' i x = κ i x from if_neg hxc]
      exact Or.inr (mem_image_of_mem _ (hx.resolve_right hxc))

end DiscEmbedding
