/-
The two sides of the discs of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeErase
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Clear
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pieces
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Straight
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Strips
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.System

/-!
# The sides of the discs of a plane system

Every piece of the cut is over the body of the middle level or outside it. Over a point of a face
off the boxes the level `-1 / 2` is inside that body and the level `1 / 2` is outside, so the balls
beside sides `true` are over the body and those beside sides `false` are outside.  A side `true`
of a face with a collar reaches the tube about an undercrossing, from which the arc is seen: its
ball is in a lower polyhedron.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.wideDiamonds`: the diamonds, made wider across.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.sideBall_over_or_outside`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.sideBall_ne`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.exists_lowerPolyhedra_sideBall`
-/

open Set Topology Metric Filter Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The closed diamonds of the boxes, made wider across. -/
def wideDiamonds : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ x, X.boxPlane x '' (Icc (-1) 1 ×ˢ Icc (-(3 / 2)) (3 / 2))

variable {X} {K : Set (EuclideanSpace ℝ (Fin 2))} {r R s : ℝ}

/-- A point of a level is no higher than its floor, or over a wide diamond. -/
theorem levelSet_cases (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1) (hR : 3 ≤ R)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ X.levelSet K r R s) :
    P 2 ≤ SkeinStructure.Guts.BoxLeaf.floor (2 + s) ∨
      P 2 ≤ 0 ∧ vertProj P ∈ X.wideDiamonds := by
  have hlift : ∀ {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ}, lift q z 2 = z := fun {q z} => by
    simp [lift]
  rcases hP with ⟨q, -, rfl⟩ | ⟨-, q, z, rfl, ⟨-, hz⟩ | ⟨-, hz⟩⟩
  · by_cases h : ∃ P, X.IsCollar K q P
    swap
    · push Not at h
      left
      rw [X.levelMap_of_forall_not h, hlift]
    obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨-, hp, ht, -⟩ := id hP
    simp only at hp ht
    right
    rw [X.levelMap_of_isCollar hP, boxSpace, hlift, vertProj_lift, levelPoint_fst]
    refine ⟨?_, mem_iUnion.2 ⟨x, _, ⟨hp, ?_⟩, rfl⟩⟩
    · rcases le_or_gt |t| 2 with h2 | h2
      · rw [levelPoint_of_le h2]
        exact point_height_nonpos isHeight_bandProfile hr hp (leafOf_mem_width hs t)
          ⟨by rw [leafParam_of_le h2]; linarith [ht.1], min_le_left _ _⟩
      · rw [levelPoint_of_lt h2]
        linarith [floor_lt hs]
    · obtain ⟨h1, h2⟩ := abs_le.1 (levelPoint_near isHeight_bandProfile hr hs hp ht).1
      constructor <;> linarith [hp.1, hp.2]
  · exact Or.inl (by rw [hlift]; exact hz.2)
  · left
    rw [hlift, hz]
    simp only [SkeinStructure.Guts.BoxLeaf.floor, speed,
      abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
    linarith [hs.1]

/-- The leaves stay over the wide diamonds. -/
theorem abs_point_snd_le (hr : r ∈ Ioo 0 outer) {p t l : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 2) : |(point bandProfile r crossingWidth p t l).2.1| ≤ 3 / 2 := by
  show |(bend bandProfile r crossingWidth p t (min l 1)).2.1| ≤ 3 / 2
  set τ := innerParam crossingWidth p t
  set l' := min l 1
  have hl' : l' ∈ Icc (0 : ℝ) 1 := ⟨le_min hl.1 zero_le_one, min_le_right _ _⟩
  set ρ := (1 - l') * innerRadius r τ + l' * outer with hρdef
  obtain ⟨e1, e2⟩ := innerRadius_mem hr.2 τ
  have hρ : 0 ≤ ρ ∧ ρ ≤ outer := by
    constructor <;> simp only [hρdef] <;> nlinarith [hl'.1, hl'.2, hr.1]
  have h4 : ((bend bandProfile r crossingWidth p t l').2.1 + p) ^ 2 +
      ((bend bandProfile r crossingWidth p t l').2.2 + bandProfile p) ^ 2 =
      (ρ * halfLength (bandProfile p) p) ^ 2 := sectionPoint_dist_sq _ _ _ _
  have hL0 := (halfLength_pos (isHeight_bandProfile.ne_zero p)).le
  have h5 : (ρ * halfLength (bandProfile p) p) ^ 2 ≤ (5 / 16) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hρ.1 hL0) ((mul_le_mul hρ.2
      (isHeight_bandProfile.halfLength_le hp) hL0 (by norm_num [outer])).trans
        (by norm_num [outer])) 2
  obtain ⟨q1, q2⟩ := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_left
    (h4.trans_le h5) (sq_nonneg _)) (by norm_num))
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2]

/-- A point of the body is no higher than the floor, or over a wide diamond. -/
theorem underBody_cases (hr : r ∈ Ioo 0 outer)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ X.underBody r R s) :
    P 2 ≤ SkeinStructure.Guts.BoxLeaf.floor (2 + s) ∨ vertProj P ∈ X.wideDiamonds := by
  rcases hP with ⟨q, z, rfl, -, -, hz⟩ | hP
  · exact Or.inl (by simpa [lift] using hz)
  obtain ⟨x, Q, ⟨p, hp, t, ht, l, hl, rfl⟩, rfl⟩ := mem_iUnion.1 hP
  refine Or.inr (mem_iUnion.2 ⟨x, _, ⟨hp, ?_⟩, (vertProj_lift _ _).symm⟩)
  exact abs_le.1 (abs_point_snd_le hr hp hl)

/-- A face has a point inside the box off the wide diamonds. -/
theorem IsFace.exists_mem_notMem_wideDiamonds (S : X.StateDiscs) (hK : X.IsFace K)
    (hR : S.IsRoom R) : ∃ q ∈ K, q ∉ X.wideDiamonds ∧ ‖q‖ < R - 1 / 2 := by
  obtain ⟨hR3, htrace, hbox⟩ := hR
  have hΓ : X.faceGraph ⊆ closedBall 0 (R - 1) := by
    rintro q (hq | hq)
    · exact htrace (S.stateCurves_subset_planeTrace hq)
    · obtain ⟨x, ⟨p, t⟩, ⟨hp, -⟩, rfl⟩ := mem_iUnion.1 hq
      exact hbox x (X.stripPlane_mem_box x ((abs_le.2 hp).trans (by norm_num)))
  obtain ⟨q₀, hq₀, hq₀R⟩ : ∃ q ∈ K, ‖q‖ < R - 1 / 2 := by
    by_cases hu : K = univ
    · exact ⟨0, hu ▸ mem_univ _, by rw [norm_zero]; linarith⟩
    obtain ⟨z, hz⟩ := nonempty_frontier_iff.2 ⟨hK.isConnected.nonempty, hu⟩
    obtain ⟨q, hqb, hqK⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hz)
      (ball 0 (R - 1 / 2)) isOpen_ball
      (closedBall_subset_ball (by linarith) (hΓ (hK.frontier_subset hz)))
    exact ⟨q, hqK, mem_ball_zero_iff.1 hqb⟩
  by_cases hd : q₀ ∈ X.wideDiamonds
  swap
  · exact ⟨q₀, hq₀, hd, hq₀R⟩
  obtain ⟨x, ⟨p, a⟩, ⟨hp, ha⟩, rfl⟩ := mem_iUnion.1 hd
  have ha2 : |a| ≤ 2 := (abs_le.2 ha).trans (by norm_num)
  rcases (abs_le.2 hp).eq_or_lt with hp1 | hp1
  · have hnear : ∀ᶠ c : ℝ in 𝓝 1, X.boxPlane x (p * c, a) ∈ K ∧ c < 2 :=
      (((X.continuous_boxPlane x).comp (by fun_prop : Continuous fun c : ℝ => (p * c, a))
        ).continuousAt.eventually_mem (hK.isOpen.mem_nhds (by simpa using hq₀))).and
        (Iio_mem_nhds (by norm_num))
    obtain ⟨c, ⟨hcK, hc2⟩, hc1⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (1 : ℝ))
    have hpc : |p * c| = c := by
      rw [abs_mul, hp1, one_mul, abs_of_pos (lt_trans zero_lt_one hc1)]
    refine ⟨_, hcK, fun h => ?_, ?_⟩
    · obtain ⟨y, ⟨p', a'⟩, ⟨hp', ha'⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨-, e'⟩ := X.boxPlane_inj (a := (p', a')) (b := (p * c, a))
        ⟨(abs_le.2 hp').trans one_le_two, (abs_le.2 ha').trans (by norm_num)⟩
        ⟨hpc.le.trans hc2.le, ha2⟩ e
      simp only [Prod.mk.injEq] at e'
      exact not_le.2 hc1 ((hpc ▸ e'.1 ▸ abs_le.2 hp' : c ≤ 1))
    · have := mem_closedBall_zero_iff.1 (hbox x (X.boxPlane_mem_box x (a := (p * c, a))
        (hpc.le.trans hc2.le) ha2))
      linarith
  have hpI : p ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hp1
  set F : ℝ → ℝ → ℝ := fun σ u => stripPos bandProfile u (σ * (3 / 2)) with hF
  have hcont : ∀ σ, Continuous (F σ) := fun σ => by
    have := isHeight_bandProfile.continuous
    simp only [hF, stripPos, halfLength, tilt]
    fun_prop
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (a - F σ p) := by
    by_contra hno
    push Not at hno
    have h1 := hno 1 (Or.inl rfl)
    have h2 := hno (-1) (Or.inr rfl)
    simp only [hF] at h1 h2
    have hc : ContinuousOn (fun t => stripPos bandProfile p t) (Icc (-(3 / 2)) (3 / 2)) := by
      unfold stripPos tilt
      fun_prop
    obtain ⟨t, ht, hta⟩ := intermediate_value_Icc (by norm_num : (-(3 / 2) : ℝ) ≤ 3 / 2) hc
      (show a ∈ Icc (stripPos bandProfile p (-(3 / 2))) (stripPos bandProfile p (3 / 2)) from
        ⟨by rw [show (-(3 / 2) : ℝ) = -1 * (3 / 2) by ring]; linarith,
          by rw [show (3 / 2 : ℝ) = 1 * (3 / 2) by ring]; linarith⟩)
    refine hK.subset_compl hq₀ (Or.inr (mem_iUnion.2 ⟨x, (p, t), ⟨hp, ht⟩, ?_⟩))
    simp only [stripPlane]
    exact congrArg (fun b => X.boxPlane x (p, b)) hta
  set T : Set (ℝ × ℝ) := (fun v : ℝ × ℝ => (v.1, (1 - v.2) * F σ v.1 + v.2 * (2 * σ))) ''
    (Ioo (-1) 1 ×ˢ Ioo 0 1) with hT
  have hTmem : ∀ {u b : ℝ}, u ∈ Ioo (-1 : ℝ) 1 → 0 < σ * (b - F σ u) → σ * b < 2 → (u, b) ∈ T := by
    intro u b hu hb hb2
    have hFu : σ * F σ u < 2 := by linarith [mul_sub σ b (F σ u)]
    have hd := div_mul_cancel₀ (σ * (b - F σ u)) (sub_ne_zero.2 hFu.ne' : 2 - σ * F σ u ≠ 0)
    refine ⟨(u, σ * (b - F σ u) / (2 - σ * F σ u)), ⟨hu, div_pos hb (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [mul_sub σ b (F σ u)])⟩, Prod.ext rfl ?_⟩
    generalize σ * (b - F σ u) / (2 - σ * F σ u) = d at hd ⊢
    show (1 - d) * F σ u + d * (2 * σ) = b
    rcases hσ with rfl | rfl <;> linarith
  have hsub : X.boxPlane x '' T ⊆ X.faceGraphᶜ := by
    rintro _ ⟨_, ⟨⟨u, μ⟩, ⟨hu, hμ⟩, rfl⟩, rfl⟩ hG
    simp only at hG
    have hu6 : |u| ≤ 6 / 5 := (abs_lt.2 hu).le.trans (by norm_num)
    set b := (1 - μ) * F σ u + μ * (2 * σ) with hb
    obtain ⟨f1, f2⟩ := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile (Ioo_subset_Icc_self hu)
      (t := σ * (3 / 2)) (by rcases hσ with rfl | rfl <;> norm_num))
    have hb2 : |b| < 2 := abs_lt.2 (by
      simp only [hb, hF] at *
      rcases hσ with rfl | rfl <;> constructor <;> nlinarith [hμ.1, hμ.2])
    rcases hG with hG | hG
    · exact X.boxPlane_notMem_stateCurves x (abs_lt.2 hu) hb2.le hG
    obtain ⟨y, ⟨p', t'⟩, ⟨hp', ht'⟩, e⟩ := mem_iUnion.1 hG
    obtain ⟨rfl, e'⟩ := X.boxPlane_inj (x := y) (a := (p', stripPos bandProfile p' t'))
      (b := (u, b)) ⟨(abs_le.2 hp').trans one_le_two,
        abs_stripPos_le_two ((abs_le.2 hp').trans (by norm_num))⟩
      ⟨(abs_lt.2 hu).le.trans one_le_two, hb2.le⟩ e
    obtain ⟨rfl, e''⟩ := Prod.ext_iff.1 e'
    simp only at e''
    have ht7 : |t'| ≤ 7 / 2 := (abs_le.2 ht').trans (by norm_num)
    have hμσ : 0 < σ * (b - F σ p') := by
      simp only [hb]
      rcases hσ with rfl | rfl <;> simp only [hF] at * <;> nlinarith [hμ.1]
    rw [← e''] at hμσ
    simp only [hF] at hμσ
    rcases hσ with rfl | rfl
    · rcases ht'.2.eq_or_lt with h | h
      · simp only at h
        rw [h, one_mul, one_mul, sub_self] at hμσ
        exact lt_irrefl _ hμσ
      · have := stripPos_lt isHeight_bandProfile hu6 ht7 (by norm_num) h
        rw [one_mul, one_mul] at hμσ
        linarith
    · rcases ht'.1.eq_or_lt with h | h
      · simp only at h
        rw [← h, show (-1 : ℝ) * (3 / 2) = -(3 / 2) by ring, sub_self, mul_zero] at hμσ
        exact lt_irrefl _ hμσ
      · have := stripPos_lt isHeight_bandProfile hu6 (t := -(3 / 2)) (by norm_num) ht7 h
        rw [show (-1 : ℝ) * (3 / 2) = -(3 / 2) by ring] at hμσ
        linarith
  have hTc : IsPreconnected (X.boxPlane x '' T) :=
    (((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn (by
      have := hcont σ
      fun_prop))).image _ (X.continuous_boxPlane x).continuousOn)
  have hσa : σ * a < 2 := by rcases hσ with rfl | rfl <;> linarith [ha.1, ha.2]
  have h0 : ((0 : ℝ), σ * (7 / 4)) ∈ T := hTmem (by norm_num) (by
    obtain ⟨f1, f2⟩ := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      (t := σ * (3 / 2)) (by rcases hσ with rfl | rfl <;> norm_num))
    rcases hσ with rfl | rfl <;> simp only [hF] at * <;> linarith)
    (by rcases hσ with rfl | rfl <;> norm_num)
  refine ⟨X.boxPlane x (0, σ * (7 / 4)), hK.subset_of_meets hTc hsub
    ⟨_, mem_image_of_mem _ (hTmem hpI hside hσa), hq₀⟩ (mem_image_of_mem _ h0), ?_, ?_⟩
  · intro h
    obtain ⟨y, ⟨p', a'⟩, ⟨hp', ha'⟩, e⟩ := mem_iUnion.1 h
    have := (X.boxPlane_inj (a := (p', a')) (b := (0, σ * (7 / 4)))
      ⟨(abs_le.2 hp').trans one_le_two, (abs_le.2 ha').trans (by norm_num)⟩
      ⟨by norm_num, by rcases hσ with rfl | rfl <;> norm_num⟩ e).2
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 this
    simp only at ha'
    rcases hσ with rfl | rfl <;> norm_num at ha'
  · have := mem_closedBall_zero_iff.1 (hbox x (X.boxPlane_mem_box x (a := (0, σ * (7 / 4)))
      (by norm_num) (by rcases hσ with rfl | rfl <;> norm_num)))
    linarith

/-- A point off the wide diamonds is off the collars. -/
theorem not_isCollar_of_notMem_wideDiamonds {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∉ X.wideDiamonds) (P : D.crossings × ℝ × ℝ) : ¬ X.IsCollar K q P := by
  rintro ⟨-, hp, ht, e⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile hp
    (ht.2.trans (by norm_num [SkeinStructure.Guts.BoxLeaf.reach])))
  exact hq (mem_iUnion.2 ⟨P.1, (P.2.1, stripPos bandProfile P.2.1 P.2.2),
    ⟨hp, ⟨by linarith, by linarith⟩⟩, e⟩)

variable {S : X.StateDiscs}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π : Y → E}
  {P : Set Y} {m : ℕ} {Ds : SkeinStructure.Guts.DiscSystem P m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
  (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
  (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
  (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
    (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
  (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
  (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
  (hfr : frontier (X.underBody r R 0) ⊆
    S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)

include hπ in
/-- The sides of the discs are connected and lie in their balls. -/
theorem range_side_subset_sideBall (i : Fin m) (b : Bool) :
    range (Ds.side i b) ⊆ Ds.sideBall i b := by
  have := hπ.2.1.t2Space
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  exact (isPreconnected_range ((Ds.isOpenEmbedding_slab i).continuous.comp
    (by fun_prop))).subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.2 fun z => Ds.side_mem_cut i b z)

include hPS in
/-- A point of a face off the wide diamonds is on the levels at both sides of its disc. -/
theorem IsPlaneSystem.exists_side_point {i : Fin m} {q : EuclideanSpace ℝ (Fin 2)}
    (hqK : q ∈ face i) (hqd : q ∉ X.wideDiamonds) (hqR : ‖q‖ < R - 1 / 2) (b : Bool) :
    ∃ w, (π (Ds.side i b w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (lift q (SkeinStructure.Guts.BoxLeaf.floor
        (2 + if b then -(1 / 2) else 1 / 2))) := by
  set t := SkeinStructure.Guts.DiscSystem.height b with ht
  have hst : slabLevel t = if b then -(1 / 2) else 1 / 2 := by
    cases b <;> simp [ht, slabLevel, SkeinStructure.Guts.DiscSystem.height] <;> norm_num
  have hmem : Knot.stereoInv (lift q (SkeinStructure.Guts.BoxLeaf.floor (2 + slabLevel t))) ∈
      (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
        (Ds.slab i '' {p | p.2 = t}) := by
    rw [hPS.image_level i t]
    refine mem_image_of_mem _ (Or.inl ⟨q, ⟨subset_closure hqK, mem_closedBall_zero_iff.2 ?_⟩,
      X.levelMap_of_forall_not (not_isCollar_of_notMem_wideDiamonds hqd)⟩)
    rw [hst]
    split_ifs <;> linarith
  obtain ⟨_, ⟨⟨w, t'⟩, rfl, rfl⟩, hw⟩ := hmem
  exact ⟨w, hst ▸ hw⟩

include hPS hE hround hπ hr hR hfr in
/-- **The ball beside a side `true` is over the body of the middle level, the ball beside a side
`false` is outside it.** -/
theorem IsPlaneSystem.sideBall_over_or_outside (i : Fin m) :
    (∀ v ∈ Ds.sideBall i true,
      (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Knot.stereoInv '' X.underBody r R 0) ∧
    ∀ v ∈ Ds.sideBall i false, v ∉ TopManifold.boundary 3 Y →
      (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ Knot.stereoInv '' (
        S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r) := by
  obtain ⟨hcpt, hY, hc, -, -, -, -, -⟩ := id hπ
  set g : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => π v
  have hgc : Continuous g := by fun_prop
  have hB : IsClosed (Knot.stereoInv '' X.underBody r R 0) :=
    ((X.isCompact_underBody r R 0).image Knot.continuous_stereoInv).isClosed
  have hlev : ∀ K, X.IsFace K → Knot.stereoInv '' X.levelSet K r R 0 ⊆
      g '' ⋃ j, Ds.slab j '' {q | q.2 = 0} := by
    intro K hK
    obtain ⟨j, rfl⟩ := hPS.exists_eq K hK
    have h0 : slabLevel 0 = 0 := by simp [slabLevel]
    have hj := hPS.image_level j 0
    rw [h0] at hj
    exact hj.symm.subset.trans
      (image_mono (subset_iUnion (fun j => Ds.slab j '' {q | q.2 = 0}) j))
  obtain ⟨q, hqK, hqd, hqR⟩ := (hPS.isFace i).exists_mem_notMem_wideDiamonds S hR
  have hside := hPS.exists_side_point hqK hqd hqR
  have hR3 := hR.1
  have key : ∀ b w, ∀ O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen O →
      g (Ds.side i b w) ∈ O →
      ∃ v ∈ Ds.sideBall i b, v ∉ TopManifold.boundary 3 Y ∧ g v ∈ O := by
    intro b w O hO hw
    obtain ⟨W, hWA, -, hWb, hWd⟩ := Guts.exists_connected_dense_piece hY Ds.isOpenEmbedding_slab
      Ds.disjoint_range (Ds.side_mem_cut i b 0)
    obtain ⟨v, hv, hvW⟩ := mem_closure_iff.1
      (hWd (range_side_subset_sideBall hπ i b (mem_range_self w))) _ (hO.preimage hgc) hw
    exact ⟨v, hWA hvW, hWb v hvW, hv⟩
  constructor
  · have hin : ∀ v ∈ Ds.sideBall i true, v ∉ TopManifold.boundary 3 Y →
        g v ∈ Knot.stereoInv '' X.underBody r R 0 := by
      refine (X.piece_over_underBody_or_outside S hE hround hπ hr hfr Ds.isOpenEmbedding_slab
        Ds.disjoint_range hlev (Ds.side_mem_cut i true 0)).resolve_right fun h => ?_
      obtain ⟨w, hw⟩ := hside true
      have hO : IsOpen {Q : EuclideanSpace ℝ (Fin 3) | ‖vertProj Q‖ < R ∧ -R < Q 2 ∧
          Q 2 < SkeinStructure.Guts.BoxLeaf.floor 2} :=
        (isOpen_lt continuous_vertProj.norm continuous_const).and
          ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).and
            (isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const))
      obtain ⟨v, hv, hvb, Q, ⟨hQ1, hQ2, hQ3⟩, hQv⟩ := key true w _
        (Knot.isOpenEmbedding_stereoInv.isOpenMap _ hO) (by
          refine ⟨_, ⟨?_, ?_, ?_⟩, hw.symm⟩
          · rw [vertProj_lift]; linarith
          · simp [lift, SkeinStructure.Guts.BoxLeaf.floor, speed]; norm_num; linarith
          · simp [lift, SkeinStructure.Guts.BoxLeaf.floor, speed]; norm_num)
      exact h v hv hvb ⟨Q, Or.inl (Or.inr (Or.inl ⟨vertProj Q, Q 2,
        (liftHomeo.apply_symm_apply Q).symm, by linarith, by linarith, by simpa using hQ3.le⟩)),
        hQv⟩
    intro v hv
    obtain ⟨W, hWA, -, hWb, hWd⟩ := Guts.exists_connected_dense_piece hY Ds.isOpenEmbedding_slab
      Ds.disjoint_range (Ds.side_mem_cut i true 0)
    exact closure_minimal (fun w hw => hin w (hWA hw) (hWb w hw)) (hB.preimage hgc) (hWd hv)
  · refine (X.piece_over_underBody_or_outside S hE hround hπ hr hfr Ds.isOpenEmbedding_slab
      Ds.disjoint_range hlev (Ds.side_mem_cut i false 0)).resolve_left fun h => ?_
    obtain ⟨w, hw⟩ := hside false
    obtain ⟨v, hv, hvb, hvO⟩ := key false w _ hB.isOpen_compl (by
      rintro ⟨Q, hQ, hQv⟩
      obtain rfl := Knot.stereoInv_injective (hQv.trans hw)
      rcases underBody_cases hr hQ with h | h
      · simp [lift, SkeinStructure.Guts.BoxLeaf.floor, speed] at h
        norm_num at h
      · rw [vertProj_lift] at h
        exact hqd h)
    exact hvO (h v hv hvb)

include hPS hE hround hπ hr hR hfr in
/-- **No ball is beside sides of both kinds.** -/
theorem IsPlaneSystem.sideBall_ne (i i' : Fin m) : Ds.sideBall i true ≠ Ds.sideBall i' false := by
  intro h
  have := hπ.1
  obtain ⟨W, hWA, hW, hWb, -⟩ := Guts.exists_connected_dense_piece hπ.2.1 Ds.isOpenEmbedding_slab
    Ds.disjoint_range (Ds.side_mem_cut i' false 0)
  obtain ⟨v, hv⟩ := hW.nonempty
  obtain ⟨Q, hQ, hQv⟩ := (hPS.sideBall_over_or_outside hE hround hπ hr hR hfr i).1 v (h ▸ hWA hv)
  exact (hPS.sideBall_over_or_outside hE hround hπ hr hR hfr i').2 v (hWA hv) (hWb v hv)
    ⟨Q, Or.inl (Or.inr hQ), hQv⟩

include hPS hE hround hπ hr hR hfr in
/-- **The ball beside a side `true` of a face with a collar lies in a lower polyhedron.**  The
side meets the tube about the undercrossing of the collar, and the radius of that point of the tube
runs below the plane, off the surface, to the arc. -/
theorem IsPlaneSystem.exists_lowerPolyhedra_sideBall
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
      fun s => -bandProfile s)
    {i : Fin m} {k : D.crossings × Bool} (hk : k ∈ X.sideSet (face i)) :
    ∃ Lp ∈ Knot.lowerPolyhedra hF hE hπ, Ds.sideBall i true ⊆ Lp := by
  refine X.exists_lowerPolyhedra_piece S hF hE hπ Ds.isOpenEmbedding_slab Ds.disjoint_range
    (Ds.side_mem_cut i true 0) hr (by norm_num) (fun v hv _ =>
      (hPS.sideBall_over_or_outside hE hround hπ hr hR hfr i).1 v hv) ?_
  set t := SkeinStructure.Guts.StripFigure.sign k.2 * (3 / 2) with htdef
  have ht : |t| = 3 / 2 := by rw [htdef]; cases k.2 <;> norm_num [SkeinStructure.Guts.StripFigure.sign]
  have hs : slabLevel 1 = -(1 / 2) := by norm_num [slabLevel]
  have htw : t ∈ Icc (-width) width := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 ht.le
    simp only [width]
    constructor <;> linarith
  have hτ : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hpi : |tubePlane Real.pi t| ≤ 1 := abs_le.2 (tubePlane_mem hτ htw)
  have hlev : X.tubePoint r k.1 Real.pi t ∈ X.levelSet (face i) r R (slabLevel 1) := by
    refine X.tubePoint_mem_levelSet (slabLevel_mem 1)
      ((hR.2.2 k.1).trans (closedBall_subset_closedBall (by rw [hs]; linarith))) hτ
      (by rw [ht, hs]; norm_num) (enters_of_side (e := k.2) hk) ?_
    have h0 : (if 0 ≤ t then 3 / 2 else -(3 / 2) : ℝ) = t := by
      rw [htdef]; cases k.2 <;> norm_num [SkeinStructure.Guts.StripFigure.sign]
    rw [h0]
    refine mem_closure_of_side (e := k.2) hk (abs_le.1 hpi) ?_
    rw [htdef, ← mul_assoc, SkeinStructure.Guts.StripFigure.sign_mul_sign]
    norm_num
  obtain ⟨_, ⟨⟨z, u⟩, (rfl : u = 1), rfl⟩, hz⟩ :=
    (hPS.image_level i 1).ge (mem_image_of_mem Knot.stereoInv hlev)
  have hvB : Ds.slab i (z, 1) ∈ Ds.sideBall i true :=
    range_side_subset_sideBall hπ i true ⟨z, rfl⟩
  -- the radius of the point of the tube
  set p := tubePlane Real.pi t with hp
  have hpc : |p| < crossingWidth :=
    (abs_tubePlane_le hτ htw).trans_lt (by linarith [isHeight_bandProfile.pos])
  have hp1 : |p| < 1 := hpc.trans_le (crossingWidth_mem.2.trans (by norm_num))
  set P : ℝ → EuclideanSpace ℝ (Fin 3) := fun ρ =>
    X.boxSpace k.1 (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p ρ Real.pi) with hP
  have hη : 0 < bandProfile p := mul_pos (by norm_num) (profile_pos hp1)
  have hneg : ∀ ρ : ℝ, 0 ≤ ρ → P ρ 2 < 0 := fun ρ hρ => by
    simp [hP, boxSpace, lift, SkeinStructure.Guts.BoxLeaf.sectionPoint]
    nlinarith
  have hPc : Continuous fun ρ => Knot.stereoInv (P ρ) := Knot.continuous_stereoInv.comp
    ((X.continuous_boxSpace k.1).comp (by
      simp only [SkeinStructure.Guts.BoxLeaf.sectionPoint]
      fun_prop))
  refine ⟨_, hvB, (fun ρ => Knot.stereoInv (P ρ)) '' Ioc 0 r,
    isPreconnected_Ioc.image _ hPc.continuousOn, ?_, ⟨r, ⟨hr.1, le_rfl⟩, hz.symm⟩, P 0, ?_,
    hneg 0 le_rfl, ?_⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    refine ⟨⟨_, hneg ρ hρ.1.le, rfl⟩, fun ⟨Q, hQ, hQP⟩ => ?_⟩
    obtain rfl := Knot.stereoInv_injective hQP
    exact tubePoint_notMem_canSurface S ⟨hρ.1, hρ.2.trans_lt hr.2⟩ k.1 hpc
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hQ
  · -- the centre of the tube is on the undercrossing arc
    refine inter_subset_left ((hbox k.1).2.2.2.2.2.2.2.2.2.2.2.ge
      (Or.inr ⟨-p, abs_le.1 (by rw [abs_neg]; exact hp1.le), ?_⟩))
    simp [hP, boxSpace, boxPlane, SkeinStructure.Guts.BoxLeaf.sectionPoint, bandProfile,
      profile_neg]
    ring_nf
  · exact image_closure_subset_closure_image hPc
      (mem_image_of_mem _ (by rw [closure_Ioc hr.1.ne]; exact ⟨le_rfl, hr.1.le⟩))

end SkeinStructure.StateSurface.BoxSystem

end
