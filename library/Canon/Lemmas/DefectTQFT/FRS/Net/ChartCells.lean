/-
The faces of a family of circles inside one of their discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Crosscuts
import Canon.Lemmas.DefectTQFT.FRS.Net.Star
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Analysis.Complex.Isometry

/-!
# Faces inside a disc

Let `D` be a disc and `T` a set that is, inside `D`, the boundary, the circle of `D` and circles
of finitely many further discs, any two of which meet finitely often and none of which, if it
belongs to an interior disc, stays inside `D`.  Then the arcs of those circles inside `D` are
chains of crosscuts of a convex cell, so every component of the complement of `T` through a point
of the open disc is homeomorphic to the plane
(`DefectTQFT.Net.Disc.exists_jordan_face`, `DefectTQFT.Net.Disc.nonempty_homeomorph_of_picture`).
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

namespace DefectTQFT.Net

noncomputable section

/-- The plane as the complex line. -/
def toComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- **Arcs inside a closed set.** A curve with finitely many points on the wall `B` of the closed
set `K`, whose remaining part is open, cuts the cells in a picture of `K` into cells. -/
theorem CutIntoCells.union_curve {Y : Type*} [TopologicalSpace Y] {U G : Set ℂ} {K B O : Set Y}
    {f : Y → ℂ} {α : ℝ → Y} {a b : ℝ} (h : CutIntoCells U G) (hK : IsClosed K) (hO : IsOpen O)
    (hOK : O ⊆ K) (hKB : K \ B ⊆ O) (hf : ContinuousOn f K) (hinj : InjOn f K)
    (hOU : MapsTo f O U) (hBG : f '' (B ∩ K) ⊆ G) (hab : a < b)
    (hc : ContinuousOn α (Icc a b)) (hαinj : InjOn α (Icc a b)) (ha : α a ∈ B ∪ Kᶜ)
    (hb : α b ∈ B ∪ Kᶜ) (hfin : (Ioo a b ∩ α ⁻¹' (B ∪ K ∩ f ⁻¹' G)).Finite) :
    CutIntoCells U (G ∪ f '' (α '' Icc a b ∩ K)) := by
  have hwall : (Ioo a b ∩ α ⁻¹' B).Finite :=
    hfin.subset (inter_subset_inter_right _ (preimage_mono subset_union_left))
  induction hn : hwall.toFinset.card using Nat.strong_induction_on generalizing a b G with
  | _ n ih =>
    by_cases hne : (Ioo a b ∩ α ⁻¹' B).Nonempty
    · -- split at a point of the wall
      obtain ⟨t, ht, htB⟩ := hne
      have hl : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2.le
      have hr : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1.le le_rfl
      have hfl := hfin.subset (inter_subset_inter_left (α ⁻¹' (B ∪ K ∩ f ⁻¹' G))
        (Ioo_subset_Ioo le_rfl ht.2.le))
      have hlt : ∀ {s : Set ℝ} (hs : s.Finite), s ⊆ Ioo a b ∩ α ⁻¹' B → t ∉ s →
          hs.toFinset.card < n := fun hs hsub hts => hn ▸ Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (Set.Finite.toFinset_subset_toFinset.2 hsub)).2
          ⟨t, hwall.mem_toFinset.2 ⟨ht, htB⟩, fun e => hts (hs.mem_toFinset.1 e)⟩)
      have hwl := hfl.subset (inter_subset_inter_right _ (preimage_mono subset_union_left))
      have h₁ := ih _ (hlt hwl (inter_subset_inter_left _ (Ioo_subset_Ioo le_rfl ht.2.le))
        fun e => lt_irrefl _ e.1.2) h hBG ht.1 (hc.mono hl) (hαinj.mono hl) ha (Or.inl htB) hfl
        hwl rfl
      have hfr : (Ioo t b ∩ α ⁻¹' (B ∪ K ∩ f ⁻¹' (G ∪ f '' (α '' Icc a t ∩ K)))).Finite := by
        refine hfin.subset ?_
        rintro s ⟨hs, hsB | ⟨hsK, hsG | ⟨y, ⟨⟨u, hu, rfl⟩, hyK⟩, hy⟩⟩⟩
        · exact ⟨⟨ht.1.trans hs.1, hs.2⟩, Or.inl hsB⟩
        · exact ⟨⟨ht.1.trans hs.1, hs.2⟩, Or.inr ⟨hsK, hsG⟩⟩
        · have := hαinj (hl hu) (hr (Ioo_subset_Icc_self hs)) (hinj hyK hsK hy)
          linarith [hu.2, hs.1]
      have hwr := hfr.subset (inter_subset_inter_right _ (preimage_mono subset_union_left))
      have h₂ := ih _ (hlt hwr (inter_subset_inter_left _ (Ioo_subset_Ioo ht.1.le le_rfl))
        fun e => lt_irrefl _ e.1.1) h₁ (hBG.trans subset_union_left) ht.2 (hc.mono hr)
        (hαinj.mono hr) (Or.inl htB) hb hfr hwr rfl
      rwa [union_assoc, ← image_union, ← union_inter_distrib_right, ← image_union,
        Icc_union_Icc_eq_Icc ht.1.le ht.2.le] at h₂
    · -- no wall point: the open interval is on one side
      have hsub : α '' Ioo a b ⊆ O ∪ Kᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        by_cases htK : α t ∈ K
        · exact Or.inl (hKB ⟨htK, fun htB => hne ⟨t, ht, htB⟩⟩)
        · exact Or.inr htK
      have hdis : Disjoint O Kᶜ := disjoint_compl_right.mono_left hOK
      have hpre : IsPreconnected (α '' Ioo a b) :=
        isPreconnected_Ioo.image α (hc.mono Ioo_subset_Icc_self)
      by_cases hin : (α '' Ioo a b ∩ O).Nonempty
      · have hI : α '' Ioo a b ⊆ O :=
          hpre.subset_left_of_subset_union hO hK.isOpen_compl hdis hsub hin
        have hclos : α '' Icc a b ⊆ K := by
          rw [← closure_Ioo hab.ne]
          exact (ContinuousOn.image_closure (by rwa [closure_Ioo hab.ne])).trans
            (closure_minimal (hI.trans hOK) hK)
        have hmap : MapsTo α (Icc a b) K := fun t ht => hclos (mem_image_of_mem α ht)
        rw [inter_eq_self_of_subset_left hclos, image_image]
        refine h.union_image_Icc hab (hf.comp hc hmap)
          (hinj.comp hαinj hmap) ?_ ?_ (fun t ht => hOU (hI (mem_image_of_mem α ht)))
          (hfin.subset fun t ht => ⟨ht.1, Or.inr ⟨hmap (Ioo_subset_Icc_self ht.1), ht.2⟩⟩)
        · exact hBG (mem_image_of_mem f ⟨ha.resolve_right (fun hk => hk (hmap
            (left_mem_Icc.2 hab.le))), hmap (left_mem_Icc.2 hab.le)⟩)
        · exact hBG (mem_image_of_mem f ⟨hb.resolve_right (fun hk => hk (hmap
            (right_mem_Icc.2 hab.le))), hmap (right_mem_Icc.2 hab.le)⟩)
      · have hsub' : f '' (α '' Icc a b ∩ K) ⊆ G := by
          refine (image_mono ?_).trans hBG
          rintro _ ⟨⟨t, ht, rfl⟩, hK'⟩
          refine ⟨?_, hK'⟩
          rcases ht.1.eq_or_lt with rfl | h1
          · exact ha.resolve_right fun hk => hk hK'
          rcases ht.2.eq_or_lt with rfl | h2
          · exact hb.resolve_right fun hk => hk hK'
          exact absurd hK' ((hsub ⟨t, ⟨h1, h2⟩, rfl⟩).resolve_left
            fun hO' => hin ⟨_, ⟨t, ⟨h1, h2⟩, rfl⟩, hO'⟩)
        rwa [union_eq_self_of_subset_right hsub']

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace Disc

variable (D : Disc X)

/-- The disc drawn in the complex line. -/
def picture (x : X) : ℂ := toComplex (D.coord x)

/-- The drawing is continuous on the disc. -/
theorem continuousOn_picture : ContinuousOn D.picture D.carrier :=
  toComplex.continuous.comp_continuousOn D.continuousOn_coord

/-- The drawing is injective on the disc. -/
theorem injOn_picture : InjOn D.picture D.carrier := fun x hx y hy h =>
  D.coord.injOn (by rw [D.coord_source]; exact hx.1) (by rw [D.coord_source]; exact hy.1)
    (toComplex.injective h)

/-- The drawn closed disc. -/
def drawnDisc : Set ℂ := toComplex '' (closedBall D.centre D.radius ∩ upper)

/-- The drawn disc is the image of the disc. -/
theorem drawnDisc_eq : D.drawnDisc = D.picture '' D.carrier := by
  rw [drawnDisc, ← D.coord_image_carrier, image_image]
  rfl

/-- The interior of the drawn disc. -/
theorem interior_drawnDisc :
    interior D.drawnDisc = toComplex '' (ball D.centre D.radius ∩ {z | 0 < z 0}) := by
  have h := interior_range_modelWithCornersEuclideanHalfSpace 2
  rw [range_model] at h
  rw [drawnDisc, show (⇑toComplex : Plane → ℂ) = toComplex.toHomeomorph from rfl,
    ← Homeomorph.image_interior, interior_inter, interior_closedBall' D.centre D.radius, h]

/-- The drawn disc is a convex compact set with interior. -/
theorem drawnDisc_cell : Convex ℝ D.drawnDisc ∧ IsCompact D.drawnDisc ∧
    (interior D.drawnDisc).Nonempty := by
  refine ⟨?_, ((isCompact_closedBall _ _).inter_right isClosed_upper).image toComplex.continuous,
    ?_⟩
  · refine ((convex_closedBall _ _).inter fun x hx y hy s t hs ht _ => ?_).linear_image
      toComplex.toLinearEquiv.toLinearMap
    show 0 ≤ (s • x + t • y) 0
    have hx' : 0 ≤ x 0 := hx
    have hy' : 0 ≤ y 0 := hy
    simpa using add_nonneg (mul_nonneg hs hx') (mul_nonneg ht hy')
  · rw [D.interior_drawnDisc, image_nonempty]
    have hR := D.radius_pos
    refine ⟨polar D.centre (D.radius / 2) 0, ?_, ?_⟩
    · rw [mem_ball, dist_polar, abs_of_pos (half_pos hR)]
      linarith
    · show 0 < polar D.centre (D.radius / 2) 0 0
      simp only [polar, PiLp.add_apply, PiLp.smul_apply, dir_zero_apply, Real.cos_zero,
        smul_eq_mul, mul_one]
      linarith [D.centre_mem]

/-- The wall of a disc: its circle and the boundary of the surface. -/
def wall : Set X := D.rim ∪ (𝓡∂ 2).boundary X

/-- Off the wall the disc is drawn in the interior. -/
theorem mapsTo_picture : MapsTo D.picture (D.openPart \ (𝓡∂ 2).boundary X)
    (interior D.drawnDisc) := by
  rintro x ⟨hx, hxb⟩
  rw [D.interior_drawnDisc]
  refine mem_image_of_mem _ ⟨hx.2, show 0 < D.coord x 0 from
    lt_of_le_of_ne (D.coord_nonneg hx.1) fun h => hxb ?_⟩
  exact (isBoundaryPoint_iff_zero D.chart hx.1).2 h.symm

/-- The wall of the disc is drawn on the frontier. -/
theorem disjoint_picture_wall :
    Disjoint (D.picture '' (D.wall ∩ D.carrier)) (interior D.drawnDisc) := by
  rw [disjoint_left, D.interior_drawnDisc]
  rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩ ⟨z, hz, he⟩
  rw [toComplex.injective he] at hz
  rcases hx with hr | hb
  · exact (mem_ball.1 hz.1).ne (mem_sphere.1 hr.2)
  · exact (ne_of_gt hz.2) ((isBoundaryPoint_iff_zero D.chart hxc.1).1 hb)

/-- The drawn disc, with nothing but its wall, is one cell. -/
theorem cutIntoCells_wall :
    CutIntoCells (interior D.drawnDisc) (D.picture '' (D.wall ∩ D.carrier)) := by
  obtain ⟨hconv, hcomp, hint⟩ := D.drawnDisc_cell
  refine fun z hz => ⟨frontier D.drawnDisc, Jordan.isJordanCurve_frontier_of_convex hconv hcomp
    hint, ?_, by rw [Jordan.inside_frontier_of_convex hconv hcomp hint]; exact hz.1, ?_⟩
  · rw [hcomp.isClosed.frontier_eq]
    rintro _ ⟨hw, hwint⟩
    rw [D.drawnDisc_eq] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    refine mem_image_of_mem _ ⟨?_, hx⟩
    by_contra h
    simp only [wall, mem_union, not_or] at h
    exact hwint (D.mapsTo_picture ⟨(D.openPart_union_rim.symm ▸ hx).resolve_right h.1, h.2⟩)
  · rw [Jordan.inside_frontier_of_convex hconv hcomp hint]
    exact fun w hw => ⟨hw, fun h => disjoint_left.1 D.disjoint_picture_wall h hw⟩

/-- The point of the circle of angle `t`. -/
def rimPoint (t : ℝ) : X := D.coord.symm (polar D.centre D.radius t)

/-- An angle whose point lies in the half plane gives a point of the circle. -/
theorem rimPoint_mem {t : ℝ} (ht : 0 ≤ polar D.centre D.radius t 0) :
    D.rimPoint t ∈ D.rim ∧ D.coord (D.rimPoint t) = polar D.centre D.radius t := by
  have hs : polar D.centre D.radius t ∈ sphere D.centre D.radius := by
    rw [mem_sphere, dist_polar, abs_of_pos D.radius_pos]
  have hm := D.mem_target (sphere_subset_closedBall hs) (show polar D.centre D.radius t ∈ upper
    from ht)
  exact ⟨⟨D.coord_source ▸ D.coord.map_target hm,
    by rw [mem_preimage, rimPoint, D.coord.right_inv hm]; exact hs⟩, D.coord.right_inv hm⟩

/-- The point of the circle depends continuously on the angle. -/
theorem continuousOn_rimPoint :
    ContinuousOn D.rimPoint {t | 0 ≤ polar D.centre D.radius t 0} :=
  D.continuousOn_coord_symm.comp
    (continuous_polar _ continuous_const continuous_id).continuousOn fun t ht =>
      ⟨sphere_subset_closedBall (by rw [mem_sphere, dist_polar, abs_of_pos D.radius_pos]), ht⟩

/-- Every point of the circle has an angle, with no negative cosine for a half disc. -/
theorem exists_rimPoint_eq {y : X} (hy : y ∈ D.rim) :
    ∃ t, D.rimPoint t = y ∧ (D.centre 0 = 0 → 0 ≤ Real.cos t) := by
  obtain ⟨t, ht⟩ := exists_polar_eq D.centre (D.coord y)
  rw [mem_sphere.1 hy.2] at ht
  refine ⟨t, ?_, fun h0 => ?_⟩
  · rw [rimPoint, ht, D.coord.left_inv (by rw [D.coord_source]; exact hy.1)]
  · have h : 0 ≤ polar D.centre D.radius t 0 := ht ▸ D.coord_nonneg hy.1
    simp [polar, h0] at h
    exact nonneg_of_mul_nonneg_right (by linarith) D.radius_pos

/-- Two angles of one point of the circle differ by a whole number of turns. -/
theorem eq_of_rimPoint_eq {s t : ℝ} (hs : 0 ≤ polar D.centre D.radius s 0)
    (ht : 0 ≤ polar D.centre D.radius t 0) (h : D.rimPoint s = D.rimPoint t)
    (hlt : |t - s| < 2 * π) : s = t := by
  have he : polar D.centre D.radius s = polar D.centre D.radius t := by
    rw [← (D.rimPoint_mem hs).2, ← (D.rimPoint_mem ht).2, h]
  obtain ⟨k, hk⟩ := dir_eq_dir_iff.1 (smul_right_injective Plane D.radius_pos.ne'
    (add_left_cancel he))
  rw [show t - s = (k : ℝ) * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have : |(k : ℝ)| < 1 := by
    by_contra hk1
    nlinarith [Real.two_pi_pos]
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simpa [hk0] using hk.symm

variable [T2Space X] [IsManifold (𝓡∂ 2) ∞ X]

/-- **The circle of another disc** cuts the cells in the drawn disc into cells. -/
theorem cutIntoCells_union_rim {E : Disc X} {G : Set ℂ}
    (h : CutIntoCells (interior D.drawnDisc) G)
    (hG : D.picture '' (D.wall ∩ D.carrier) ⊆ G)
    (hfin : (E.rim ∩ (D.wall ∪ D.carrier ∩ D.picture ⁻¹' G)).Finite)
    (hout : E.centre 0 = 0 ∨ ∃ q ∈ E.rim, q ∉ D.carrier) :
    CutIntoCells (interior D.drawnDisc) (G ∪ D.picture '' (E.rim ∩ D.carrier)) := by
  have hO : IsOpen (D.openPart \ (𝓡∂ 2).boundary X) :=
    D.isOpen_openPart.sdiff (ModelWithCorners.isClosed_boundary (n := ∞) (M := X) (by simp))
  have hKB : D.carrier \ D.wall ⊆ D.openPart \ (𝓡∂ 2).boundary X := fun x hx =>
    ⟨(D.openPart_union_rim.symm ▸ hx.1).resolve_right fun hr => hx.2 (Or.inl hr),
      fun hb => hx.2 (Or.inr hb)⟩
  -- the finitely many bad angles of an interval shorter than a turn
  have key : ∀ a b : ℝ, a < b → b - a < 2 * π →
      (∀ t ∈ Icc a b, 0 ≤ polar E.centre E.radius t 0) →
      E.rimPoint a ∈ D.wall ∪ D.carrierᶜ → E.rimPoint b ∈ D.wall ∪ D.carrierᶜ →
      E.rim ∩ D.carrier ⊆ E.rimPoint '' Icc a b →
      CutIntoCells (interior D.drawnDisc) (G ∪ D.picture '' (E.rim ∩ D.carrier)) := by
    intro a b hab hlen hup ha hb hcov
    have hinj : InjOn E.rimPoint (Icc a b) := fun s hs t ht he =>
      E.eq_of_rimPoint_eq (hup s hs) (hup t ht) he
        (abs_lt.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)
    have hrange : E.rimPoint '' Icc a b ∩ D.carrier = E.rim ∩ D.carrier :=
      Subset.antisymm (inter_subset_inter_left _ (image_subset_iff.2 fun t ht =>
        (E.rimPoint_mem (hup t ht)).1)) (subset_inter hcov inter_subset_right)
    rw [← hrange]
    refine h.union_curve D.isClosed_carrier hO (sdiff_subset.trans D.openPart_subset_carrier)
      hKB D.continuousOn_picture D.injOn_picture D.mapsTo_picture hG hab
      (E.continuousOn_rimPoint.mono hup) hinj ha hb ?_
    refine Set.Finite.of_finite_image (f := E.rimPoint) (hfin.subset ?_)
      (hinj.mono fun t ht => Ioo_subset_Icc_self ht.1)
    rintro _ ⟨t, ⟨ht, hG'⟩, rfl⟩
    exact ⟨(E.rimPoint_mem (hup t (Ioo_subset_Icc_self ht))).1, hG'⟩
  by_cases h0 : E.centre 0 = 0
  · -- a half disc ends on the boundary
    have hup : ∀ t ∈ Icc (-(π / 2)) (π / 2), 0 ≤ polar E.centre E.radius t 0 := fun t ht => by
      simp [polar, h0, mul_nonneg E.radius_pos.le (Real.cos_nonneg_of_mem_Icc ht)]
    have hend : ∀ t ∈ Icc (-(π / 2)) (π / 2), Real.cos t = 0 →
        E.rimPoint t ∈ D.wall ∪ D.carrierᶜ := fun t ht hcos => by
      obtain ⟨hm, he⟩ := E.rimPoint_mem (hup t ht)
      refine Or.inl (Or.inr ((isBoundaryPoint_iff_zero E.chart hm.1).2 ?_))
      rw [show E.chart.extend (𝓡∂ 2) (E.rimPoint t) = _ from he]
      simp [polar, h0, hcos]
    refine key _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hup
      (hend _ (left_mem_Icc.2 (by linarith [Real.pi_pos])) (by simp))
      (hend _ (right_mem_Icc.2 (by linarith [Real.pi_pos])) (by simp)) ?_
    rintro y ⟨hy, -⟩
    obtain ⟨t, ht, hcos⟩ := E.exists_rimPoint_eq hy
    have hd : dir (Real.arcsin (Real.sin t)) = dir t := by
      ext i
      fin_cases i
      · simp [Real.cos_arcsin, ← Real.cos_sq', Real.sqrt_sq (hcos h0)]
      · simp [Real.sin_arcsin (Real.neg_one_le_sin t) (Real.sin_le_one t)]
    exact ⟨Real.arcsin (Real.sin t), Real.arcsin_mem_Icc _,
      by rw [← ht, rimPoint, rimPoint, polar, polar, hd]⟩
  · -- a whole circle is cut open outside the disc
    have hlt := E.centred.resolve_left h0
    have hup : ∀ t, 0 ≤ polar E.centre E.radius t 0 := fun t => by
      have hc : -1 ≤ Real.cos t := Real.neg_one_le_cos t
      have hval : polar E.centre E.radius t 0 = E.centre 0 + E.radius * Real.cos t := by
        simp [polar]
      rw [hval]
      nlinarith [E.radius_pos]
    obtain ⟨q, hq, hqD⟩ := hout.resolve_left h0
    obtain ⟨a, ha, -⟩ := E.exists_rimPoint_eq hq
    have hcont : Continuous E.rimPoint :=
      continuousOn_univ.1 (E.continuousOn_rimPoint.mono fun t _ => hup t)
    have hper : ∀ t, ∀ k : ℤ, E.rimPoint (t + k * (2 * π)) = E.rimPoint t := fun t k => by
      rw [rimPoint, rimPoint, polar, polar,
        (dir_eq_dir_iff.2 ⟨k, rfl⟩ : dir t = dir (t + k * (2 * π)))]
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1
      (D.isClosed_carrier.isOpen_compl.preimage hcont) (a + 2 * π)
      (by
        have h1 := hper a 1
        simp only [Int.cast_one, one_mul] at h1
        rw [mem_preimage, h1, ha]
        exact hqD)
    set δ := min (ε / 2) π
    have hδ : 0 < δ := lt_min (half_pos hε) Real.pi_pos
    have hδπ : δ ≤ π := min_le_right _ _
    have hnear : ∀ t ∈ Icc (a + 2 * π - δ) (a + 2 * π), E.rimPoint t ∉ D.carrier := fun t ht => by
      refine hεsub ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (ε / 2) π]
    refine key a (a + 2 * π - δ) (by linarith) (by linarith) (fun t _ => hup t)
      (Or.inr (ha ▸ hqD : E.rimPoint a ∉ D.carrier))
      (Or.inr (hnear _ ⟨le_rfl, by linarith⟩)) ?_
    rintro y ⟨hy, hyD⟩
    obtain ⟨t, ht, -⟩ := E.exists_rimPoint_eq hy
    set s := toIcoMod Real.two_pi_pos a t
    have hs : s ∈ Ico a (a + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos a t
    have hst : E.rimPoint s = y := by
      rw [← ht]
      have := hper t (-toIcoDiv Real.two_pi_pos a t)
      rw [← this]
      congr 1
      rw [show s = toIcoMod Real.two_pi_pos a t from rfl, toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    refine ⟨s, ⟨hs.1, ?_⟩, hst⟩
    by_contra hgt
    exact hnear s ⟨(not_le.1 hgt).le, hs.2.le⟩ (hst ▸ hyD)

/-- The arcs of a family of circles cut the drawn disc into cells. -/
theorem cutIntoCells_family {n : ℕ} (E : Fin n → Disc X) {T : Set X}
    (hT : T ∩ D.carrier = (D.wall ∪ ⋃ j, (E j).rim) ∩ D.carrier)
    (hfin : ∀ j, ((E j).rim ∩ D.wall).Finite)
    (hpair : ∀ i j, i ≠ j → ((E i).rim ∩ (E j).rim).Finite)
    (hout : ∀ j, (E j).centre 0 = 0 ∨ ∃ q ∈ (E j).rim, q ∉ D.carrier) :
    CutIntoCells (interior D.drawnDisc) (D.picture '' (T ∩ D.carrier)) := by
  classical
  -- the arcs are crosscuts
  have key : ∀ S : Finset (Fin n), CutIntoCells (interior D.drawnDisc)
      (D.picture '' ((D.wall ∪ ⋃ j ∈ S, (E j).rim) ∩ D.carrier)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using D.cutIntoCells_wall
    | insert i S hiS ih =>
      rw [Finset.set_biUnion_insert, union_left_comm, union_comm (E i).rim,
        union_inter_distrib_right _ (E i).rim, image_union]
      refine D.cutIntoCells_union_rim ih
        (image_mono (inter_subset_inter_left _ subset_union_left)) ?_ (hout i)
      refine ((hfin i).union (S.finite_toSet.biUnion fun j hj =>
        hpair i j fun e => hiS (e ▸ hj))).subset ?_
      rintro y ⟨hy, hw | ⟨hyK, z, ⟨hz, hzK⟩, hzy⟩⟩
      · exact Or.inl ⟨hy, hw⟩
      · obtain rfl := D.injOn_picture hzK hyK hzy
        rcases hz with hw | hz
        · exact Or.inl ⟨hy, hw⟩
        · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
          exact Or.inr (mem_biUnion (Finset.mem_coe.2 hj) ⟨hy, hzj⟩)
  have hall := key Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at hall
  rw [← hT] at hall
  exact hall

/-- The inverse of the drawing. -/
def unpicture (w : ℂ) : X := D.coord.symm (toComplex.symm w)

omit [T2Space X] [IsManifold (𝓡∂ 2) ∞ X] in
/-- The inverse drawing of the drawn disc lies in the disc and is inverse to the drawing. -/
theorem picture_unpicture {w : ℂ} (hw : w ∈ D.drawnDisc) :
    D.unpicture w ∈ D.carrier ∧ D.picture (D.unpicture w) = w := by
  obtain ⟨z, hz, rfl⟩ := hw
  have hzt := D.mem_target hz.1 hz.2
  simp only [unpicture, LinearIsometryEquiv.symm_apply_apply]
  exact ⟨⟨D.coord_source ▸ D.coord.map_target hzt,
    by rw [mem_preimage, D.coord.right_inv hzt]; exact hz.1⟩,
    by rw [picture, D.coord.right_inv hzt]⟩

omit [T2Space X] [IsManifold (𝓡∂ 2) ∞ X] in
/-- The inverse drawing is continuous on the drawn disc. -/
theorem continuousOn_unpicture : ContinuousOn D.unpicture D.drawnDisc :=
  D.continuousOn_coord_symm.comp toComplex.symm.continuous.continuousOn (by
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz)

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- **A face is the inside of a Jordan curve in the net.** -/
theorem exists_jordan_face {T : Set X} (hwT : D.wall ∩ D.carrier ⊆ T)
    (hall : CutIntoCells (interior D.drawnDisc) (D.picture '' (T ∩ D.carrier))) {x : X}
    (hx : x ∈ D.openPart) (hxT : x ∉ T) :
    ∃ J, Jordan.IsJordanCurve J ∧ J ⊆ D.picture '' (T ∩ D.carrier) ∧
      connectedComponentIn Tᶜ x ⊆ D.carrier ∧
      D.picture '' connectedComponentIn Tᶜ x = Jordan.inside J := by
  -- the component stays in the open disc, off the boundary
  set F := connectedComponentIn Tᶜ x
  have hFT : F ⊆ Tᶜ := connectedComponentIn_subset _ _
  have hxF : x ∈ F := mem_connectedComponentIn hxT
  have hFD : F ⊆ D.openPart := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union D.isOpen_openPart
      D.isClosed_carrier.isOpen_compl (disjoint_compl_right.mono_left D.openPart_subset_carrier)
      (fun y hy => ?_) ⟨x, hxF, hx⟩
    by_cases hyc : y ∈ D.carrier
    · exact Or.inl ((D.openPart_union_rim.symm ▸ hyc).resolve_right
        fun hr => hFT hy (hwT ⟨Or.inl hr, hyc⟩))
    · exact Or.inr hyc
  have hFK : F ⊆ D.carrier := hFD.trans D.openPart_subset_carrier
  have hFO : MapsTo D.picture F (interior D.drawnDisc \ D.picture '' (T ∩ D.carrier)) :=
    fun y hy => ⟨D.mapsTo_picture ⟨hFD hy, fun hb => hFT hy (hwT ⟨Or.inr hb, hFK hy⟩)⟩,
      fun ⟨z, hz, hzy⟩ => hFT hy (D.injOn_picture hz.2 (hFK hy) hzy ▸ hz.1)⟩
  obtain ⟨J, hJ, hJG, hxJ, hJU⟩ := hall _ (hFO hxF)
  have hJA : Jordan.inside J ⊆ D.drawnDisc := fun w hw => interior_subset (hJU hw).1
  have hFJ : MapsTo D.picture F (Jordan.inside J) := by
    have h1 : IsPreconnected (D.picture '' F) :=
      isPreconnected_connectedComponentIn.image _ (D.continuousOn_picture.mono hFK)
    have h2 := CutIntoCells.connectedComponentIn_eq hJ hJG hJU hxJ
    exact fun y hy => h2 ▸ h1.subset_connectedComponentIn (mem_image_of_mem _ hxF)
      (image_subset_iff.2 hFO) (mem_image_of_mem _ hy)
  have hJF : MapsTo D.unpicture (Jordan.inside J) F := by
    have h1 : IsPreconnected (D.unpicture '' Jordan.inside J) :=
      hJ.isConnected_inside.isPreconnected.image _ (D.continuousOn_unpicture.mono hJA)
    have hxb : D.unpicture (D.picture x) = x :=
      D.injOn_picture (D.picture_unpicture (hJA hxJ)).1 (hFK hxF) (D.picture_unpicture (hJA hxJ)).2
    refine fun w hw => h1.subset_connectedComponentIn ⟨_, hxJ, hxb⟩ ?_ (mem_image_of_mem _ hw)
    rintro _ ⟨v, hv, rfl⟩ hvT
    exact (hJU hv).2 ⟨D.unpicture v, ⟨hvT, (D.picture_unpicture (hJA hv)).1⟩, (D.picture_unpicture (hJA hv)).2⟩
  refine ⟨J, hJ, hJG, hFK, Subset.antisymm (image_subset_iff.2 hFJ) fun w hw => ?_⟩
  exact ⟨D.unpicture w, hJF hw, (D.picture_unpicture (hJA hw)).2⟩

omit [T2Space X] [IsManifold (𝓡∂ 2) ∞ X] in
/-- A set drawn onto the inside of a Jordan curve is homeomorphic to the plane. -/
theorem nonempty_homeomorph_of_picture {F : Set X} (hFK : F ⊆ D.carrier) {J : Set ℂ}
    (hJ : Jordan.IsJordanCurve J) (hFJ : D.picture '' F = Jordan.inside J) :
    Nonempty (F ≃ₜ ℝ × ℝ) := by
  have hJA : Jordan.inside J ⊆ D.drawnDisc := fun w hw => by
    rw [← hFJ] at hw
    rw [D.drawnDisc_eq]
    exact image_mono hFK hw
  have hback : MapsTo D.unpicture (Jordan.inside J) F := fun w hw => by
    obtain ⟨y, hy, rfl⟩ := (hFJ.symm ▸ hw : w ∈ D.picture '' F)
    rwa [D.injOn_picture (D.picture_unpicture (hJA hw)).1 (hFK hy)
      (D.picture_unpicture (hJA hw)).2]
  have hin : ∀ y : F, D.picture y ∈ Jordan.inside J := fun y => by
    rw [← hFJ]
    exact mem_image_of_mem _ y.2
  let e : F ≃ₜ Jordan.inside J :=
    { toFun := fun y => ⟨D.picture y, hin y⟩
      invFun := fun w => ⟨D.unpicture w, hback w.2⟩
      left_inv := fun y => Subtype.ext
        (D.injOn_picture (D.picture_unpicture (hJA (hin y))).1 (hFK y.2)
          (D.picture_unpicture (hJA (hin y))).2)
      right_inv := fun w => Subtype.ext (D.picture_unpicture (hJA w.2)).2
      continuous_toFun := ((D.continuousOn_picture.mono hFK).domRestrict).subtype_mk _
      continuous_invFun := ((D.continuousOn_unpicture.mono hJA).domRestrict).subtype_mk _ }
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hball : Ψ '' Jordan.inside J = ball 0 1 := by
    rw [← Jordan.inside_image, hΨ, Jordan.inside_sphere one_pos]
  exact ⟨(((e.trans (Ψ.image _)).trans (Homeomorph.setCongr hball)).trans
    Homeomorph.unitBall.symm).trans Complex.equivRealProdCLM.toHomeomorph⟩

end Disc

end

end DefectTQFT.Net
