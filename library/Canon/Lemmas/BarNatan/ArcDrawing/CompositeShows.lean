/-
The record of a picture with pictures in its holes.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.CompositeStrands
import Canon.Lemmas.BarNatan.ArcDrawing.Regions
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.RegionTree

/-!
# The record of a composite picture

If pictures of planar arc diagrams are placed into the holes of a picture of a planar arc diagram,
then a picture of the composite diagram arises: outside the holes its regions are those of the outer
picture, in the holes they are those of the pictures placed there, and regions on both sides of the
circle around a hole are glued.

## Main results

* `RefinedNotions.ArcPicture.Shows.exists_region`: the regions of a picture as a function.
* `RefinedNotions.ArcPicture.Shows.comp`: the record of a picture with pictures in its holes.
-/

open Set Metric BarNatan ArcDiagram CylinderCobordism Underlying
open scoped Topology

noncomputable section

namespace RefinedNotions

section Values

variable {Y Z : Type*} {X X' : Set ℂ} {f f' : ℂ → Y} {z : ℂ}

/-- The values near a point depend on the function near that point. -/
theorem valuesAt_congr (h : ∀ᶠ y in 𝓝 z, (y ∈ X ↔ y ∈ X') ∧ (y ∈ X → f y = f' y)) :
    valuesAt X f z = valuesAt X' f' z := by
  ext c
  simp only [valuesAt, mem_ofPred_eq, mem_closure_iff_frequently]
  refine Filter.frequently_congr (h.mono fun y hy => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hy.1.1 h1, (hy.2 h1).symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hy.1.2 h1, (hy.2 (hy.1.2 h1)).trans h2⟩

/-- The values of a composition. -/
theorem valuesAt_comp [Finite Y] (φ : Y → Z) : valuesAt X (φ ∘ f) z = φ '' valuesAt X f z := by
  ext c
  have h : X ∩ φ ∘ f ⁻¹' {c} = ⋃ y : {y // φ y = c}, X ∩ f ⁻¹' {y.1} := by
    ext w
    simp
  simp only [valuesAt, mem_ofPred_eq, h, closure_iUnion_of_finite, mem_iUnion, mem_image,
    Subtype.exists, exists_prop]
  exact exists_congr fun y => and_comm

end Values

/-- From each point of the unit circle a connected piece of the circle leads to the next one of
finitely many marked points. -/
theorem exists_circle_piece {n : ℕ} {m : Fin n → ℂ} (hm : ∀ j, ‖m j‖ = 1) (j₀ : Fin n) {w : ℂ}
    (hw : ‖w‖ = 1) (hwm : w ∉ range m) : ∃ (j : Fin n) (A : Set ℂ), IsPreconnected A ∧ w ∈ A ∧
      A ⊆ sphere 0 1 \ range m ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, m j * Complex.exp (-ε * Complex.I) ∈ A := by
  set g : ℝ → ℂ := fun t => w * Complex.exp (t * Complex.I) with hg
  have hgc : Continuous g := by fun_prop
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
  -- the times at which the circle meets a marked point
  set S := Icc (0 : ℝ) (2 * Real.pi) ∩ g ⁻¹' range m with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right ((finite_range m).isClosed.preimage hgc)
  have hSn : S.Nonempty := by
    have h1 : ‖m j₀ / w‖ = 1 := by rw [norm_div, hm, hw, div_one]
    have h2 : m j₀ / w = Complex.exp ((m j₀ / w).arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (m j₀ / w)
      rw [h1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have h3 : w * (m j₀ / w) = m j₀ := mul_div_cancel₀ _ hw0
    have h4 := Complex.neg_pi_lt_arg (m j₀ / w)
    have h5 := Complex.arg_le_pi (m j₀ / w)
    rcases le_or_gt 0 (m j₀ / w).arg with h | h
    · exact ⟨(m j₀ / w).arg, ⟨h, by linarith⟩, j₀, by rw [hg]; simp only; rw [← h2, h3]⟩
    · refine ⟨(m j₀ / w).arg + 2 * Real.pi, ⟨by linarith, by linarith⟩, j₀, ?_⟩
      simp only [hg, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
      rw [← h2, h3]
  obtain ⟨t, ⟨⟨ht0, -⟩, j, hj⟩, hmin⟩ := hSc.exists_isLeast hSn
  have ht : 0 < t := by
    refine ht0.lt_of_ne ?_
    rintro rfl
    exact hwm ⟨j, by simpa [hg] using hj⟩
  refine ⟨j, g '' Ico 0 t, isPreconnected_Ico.image _ hgc.continuousOn,
    ⟨0, ⟨le_rfl, ht⟩, by simp [hg]⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 ?_, fun h => ?_⟩
    · rw [hg]
      simp only [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, mul_one]
    · by_cases h2 : s ≤ 2 * Real.pi
      · exact hs.2.not_ge (hmin ⟨⟨hs.1, h2⟩, h⟩)
      · obtain ⟨u, hu⟩ := hSn
        exact h2 ((hs.2.le.trans (hmin hu)).trans hu.1.2)
  · filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    refine ⟨t - ε, ⟨by linarith [hε.2], by linarith [hε.1]⟩, ?_⟩
    rw [hj, hg]
    simp only
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : PlanarArcCode (Fin d) ks k}

/-- The regions of a picture as a locally constant function. -/
theorem Shows.exists_region (h : P.Shows D) : ∃ f : ℂ → Fin D.regions, ContinuousOn f P.field ∧
    (∀ x, ∀ᶠ ε : ℝ in 𝓝[>] 0, f (P.nextTo ε x) = D.region x) ∧
    (∀ᶠ ε : ℝ in 𝓝[>] 0, f (-Complex.exp (ε * Complex.I)) = D.base none) ∧
    (∀ i, f (P.hole i (-2)) = D.base (some i)) ∧
    ∃ L : Fin D.toArcDiagram.loops → Set ℂ, L.Injective ∧
      range L = {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K} ∧
      ∀ l, ∀ z ∈ L l, valuesAt P.field f z = {a | a ∈ D.sides l} := by
  classical
  obtain ⟨hD, C, L, hC, hCr, hL, hLr, h1, h2, h3, h4⟩ := h
  have hCf : ∀ r, C r ⊆ P.field := fun r => by
    obtain ⟨x, -, hx⟩ := hCr.subset (mem_range_self r)
    exact hx ▸ connectedComponentIn_subset _ _
  have hCd : ∀ {r r' z}, z ∈ C r → z ∈ C r' → r = r' := fun {r r' z} hr hr' => by
    obtain ⟨x, -, hx⟩ := hCr.subset (mem_range_self r)
    obtain ⟨y, -, hy⟩ := hCr.subset (mem_range_self r')
    refine hC ?_
    rw [← hx] at hr ⊢
    rw [← hy] at hr' ⊢
    exact (connectedComponentIn_eq hr).trans (connectedComponentIn_eq hr').symm
  set f : ℂ → Fin D.regions := fun z => if h : ∃ r, z ∈ C r then h.choose else D.base none with hf
  have hfC : ∀ {z r}, z ∈ C r → f z = r := fun {z r} hz => by
    have h : ∃ r, z ∈ C r := ⟨r, hz⟩
    simp only [hf, dif_pos h]
    exact hCd h.choose_spec hz
  have hfield : ∀ {z}, z ∈ P.field → z ∈ C (f z) := fun {z} hz => by
    obtain ⟨r, hr⟩ := hCr.symm.subset (mem_image_of_mem _ hz)
    have h5 : z ∈ C r := hr ▸ mem_connectedComponentIn hz
    rwa [hfC h5]
  have hclosed : ∀ r, closure (C r) ∩ P.field ⊆ C r := fun r z hz => by
    obtain ⟨x, hxf, hx⟩ := hCr.subset (mem_range_self r)
    rw [← hx] at hz ⊢
    exact (isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left)
        |>.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hxf), hxf⟩
          inter_subset_right hz
  have hcont : ContinuousOn f P.field := by
    refine continuousOn_iff_isClosed.2 fun t _ => ⟨⋃ r : t, closure (C r),
      isClosed_iUnion_of_finite fun _ => isClosed_closure, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      exact ⟨mem_iUnion.2 ⟨⟨f z, hz⟩, subset_closure (hfield hz')⟩, hz'⟩
    · rintro ⟨hz, hz'⟩
      obtain ⟨r, hr⟩ := mem_iUnion.1 hz
      exact ⟨by
        rw [mem_preimage, hfC (hclosed r ⟨hr, hz'⟩)]
        exact r.2, hz'⟩
  refine ⟨f, hcont, fun x => (h1 x).mono fun ε h => hfC h, h2.mono fun ε h => hfC h,
    fun i => hfC (h3 i), L, hL, hLr, fun l z hz => ?_⟩
  have hfr : ∀ r, P.field ∩ f ⁻¹' {r} = C r := fun r => by
    ext w
    exact ⟨fun hw => hw.2 ▸ hfield hw.1, fun hw => ⟨hCf r hw, hfC hw⟩⟩
  ext a
  refine Iff.trans ?_ (h4 l a).symm
  obtain ⟨x, hx, hxl⟩ := (hLr.subset (mem_range_self l)).1
  constructor
  · intro ha w hw
    have h5 := valuesAt_eq hcont (hxl ▸ isPreconnected_connectedComponentIn)
      (hxl ▸ connectedComponentIn_subset _ _) hz hw
    have h6 : a ∈ valuesAt P.field f w := h5 ▸ ha
    rw [← hfr]
    exact h6
  · intro h
    have := h hz
    rw [← hfr] at this
    exact this

/-! ### The field of a composite -/

variable {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ} {Q : ∀ i, ArcPicture (ls i) (markedPoint (ks i))}
  (hQ : ∀ i, (Q i).IsSmall)

/-- The holes of the composite. -/
theorem mem_holes_comp {z : ℂ} : z ∈ ⋃ c, (P.comp Q hQ).hole c '' ball 0 2 ↔
    ∃ i j u, ‖u‖ < 2 ∧ P.hole i (2 * (Q i).hole j u) = z := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨c, u, hu, rfl⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    exact ⟨i, j, u, mem_ball_zero_iff.1 hu, (hole_comp P Q hQ i j u).symm⟩
  · rintro ⟨i, j, u, hu, rfl⟩
    exact ⟨finSigmaFinEquiv ⟨i, j⟩, u, mem_ball_zero_iff.2 hu, hole_comp P Q hQ i j u⟩

/-- The field of the composite in a hole. -/
theorem hole_mem_field_comp {i : Fin d} {w : ℂ} (hw : ‖w‖ ≤ 2) :
    P.hole i w ∈ (P.comp Q hQ).field ↔ shrink w ∈ (Q i).field := by
  have h1 : P.hole i w ∈ (P.comp Q hQ).strands ↔ shrink w ∈ (Q i).strands :=
    P.hole_mem_curve_iff (T := fun i => (Q i).strands) (fun i z hz => by
      rw [← (Q i).strands_inter_sphere]
      exact ⟨fun h => ⟨h, mem_sphere_zero_iff_norm.2 hz⟩, fun h => h.1⟩) i (hw.trans (by norm_num))
  have h2 : P.hole i w ∈ ⋃ c, (P.comp Q hQ).hole c '' ball 0 2 ↔
      shrink w ∈ ⋃ j, (Q i).hole j '' ball 0 2 := by
    rw [mem_holes_comp, mem_iUnion]
    constructor
    · rintro ⟨i', j, u, hu, h⟩
      have h3 := (hQ i' j u (hu.le.trans (by norm_num))).le
      obtain rfl := P.eq_of_hole_eq ((norm_two_mul_le h3).trans (by norm_num))
        (hw.trans (by norm_num)) h
      exact ⟨j, u, mem_ball_zero_iff.2 hu, by rw [← P.hole_injective i' h, shrink_two_mul h3]⟩
    · rintro ⟨j, u, hu, h⟩
      rw [mem_ball_zero_iff] at hu
      have h3 := (hQ i j u (hu.le.trans (by norm_num))).le
      exact ⟨i, j, u, hu, by rw [eq_two_mul_of_shrink_eq hw h3 h.symm]⟩
  simp only [field, Set.mem_sdiff, mem_union, h1, h2]
  exact and_congr_left' (iff_of_true
    (mem_closedBall_zero_iff.2 (P.norm_hole_lt_one i (hw.trans (by norm_num))).le)
    (mem_closedBall_zero_iff.2 (norm_shrink_le w)))

/-- The field of the composite outside the holes. -/
theorem mem_field_comp {z : ℂ} (hz : ∀ i, 2 < ‖P.coord i z‖) :
    z ∈ (P.comp Q hQ).field ↔ z ∈ P.field := by
  have h1 : z ∈ (P.comp Q hQ).strands ↔ z ∈ P.strands := P.mem_curve_iff_of_notMem hz
  have h2 : z ∉ ⋃ c, (P.comp Q hQ).hole c '' ball 0 2 := fun h => by
    obtain ⟨i, j, u, hu, rfl⟩ := (mem_holes_comp hQ).1 h
    have h3 := norm_two_mul_le (hQ i j u (hu.le.trans (by norm_num))).le
    have h4 := hz i
    rw [coord_hole] at h4
    linarith
  have h3 : z ∉ ⋃ i, P.hole i '' ball 0 2 := fun h => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 h
    have h4 := hz i
    rw [coord_hole] at h4
    exact h4.not_gt (mem_ball_zero_iff.1 hu)
  simp only [field, Set.mem_sdiff, mem_union, h1, h2, h3]

/-- The marked points of the unit circle do not belong to the field. -/
theorem notMem_range_of_mem_field {z : ℂ} (hz : z ∈ P.field) : z ∉ range p := fun h =>
  hz.2 (Or.inl (P.strands_inter_sphere.superset h).1)

/-- The field of the composite lies in the field outside the open holes. -/
theorem mem_field_of_mem_field_comp {z : ℂ} (hz : ∀ i, 2 ≤ ‖P.coord i z‖)
    (h : z ∈ (P.comp Q hQ).field) : z ∈ P.field := by
  refine ⟨h.1, ?_⟩
  rintro (h' | h')
  · exact h.2 (Or.inl (Or.inl h'))
  · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 h'
    have h4 := hz i
    rw [coord_hole] at h4
    exact h4.not_gt (mem_ball_zero_iff.1 hu)

/-! ### The regions of a composite -/

section Regions

variable {E : ∀ i, PlanarArcCode (Fin (e i)) (ls i) (ks i)}
  {F : PlanarArcCode (Fin (∑ i, e i))
    (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k}
  {J : PlanarArcCode.SubstRegion D E → Fin F.regions}
  (hJ : PlanarArcCode.IsGluing D E finSigmaFinEquiv F J)
  {f : ℂ → Fin D.regions} (hf : ContinuousOn f P.field)
  (hfx : ∀ x, ∀ᶠ ε : ℝ in 𝓝[>] 0, f (P.nextTo ε x) = D.region x)
  (hfi : ∀ i, f (P.hole i (-2)) = D.base (some i))
  {g : ∀ i, ℂ → Fin (E i).regions} (hg : ∀ i, ContinuousOn (g i) (Q i).field)
  (hgx : ∀ i x, ∀ᶠ ε : ℝ in 𝓝[>] 0, g i ((Q i).nextTo ε x) = (E i).region x)
  (hg0 : ∀ i, ∀ᶠ ε : ℝ in 𝓝[>] 0, g i (-Complex.exp (ε * Complex.I)) = (E i).base none)

include hJ hf hfx hfi hg hgx hg0 in
/-- Along the circle of a hole the regions on both sides are glued. -/
theorem glue_eq {i : Fin d} {w : ℂ} (hw : ‖w‖ = 1) (hwm : w ∉ range (markedPoint (ks i))) :
    J (Sum.inl (f (P.hole i (2 * w)))) = J (Sum.inr ⟨i, g i w⟩) := by
  set h : ℂ → ℂ := fun w => P.hole i (2 * w) with hh
  have hhc : Continuous h := (P.contDiff_hole i).continuous.comp (by fun_prop)
  have hsub : ∀ {A : Set ℂ}, A ⊆ sphere 0 1 \ range (markedPoint (ks i)) →
      h '' A ⊆ P.field ∧ A ⊆ (Q i).field := fun {A} hA => by
    refine ⟨?_, fun v hv => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := hA hv
      have h3 : ‖2 * v‖ = 2 := by
        rw [norm_mul, mem_sphere_zero_iff_norm.1 h1, mul_one, Complex.norm_ofNat]
      refine (P.mem_field_iff_of_coord (i := i) (by rw [coord_hole, h3]; norm_num)).2
        ⟨by rw [coord_hole, h3], fun h4 => h2 ?_⟩
      have h5 := (mem_spokes_iff h3.ge).1
        ((P.hole_mem_strands_iff i (by rw [h3]; norm_num)).1 h4)
      rw [shrink_of_ge h3.ge, h3, Complex.real_smul] at h5
      push_cast at h5
      rwa [inv_mul_cancel_left₀ two_ne_zero] at h5
    · obtain ⟨h1, h2⟩ := hA hv
      have h3 := mem_sphere_zero_iff_norm.1 h1
      refine ⟨mem_closedBall_zero_iff.2 h3.le, ?_⟩
      rintro (h4 | h4)
      · exact h2 ((Q i).strands_inter_sphere.subset ⟨h4, h1⟩)
      · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 h4
        exact ((Q i).norm_hole_lt_one j (by linarith [mem_ball_zero_iff.1 hu])).ne h3
  rcases isEmpty_or_nonempty (Fin (ks i)) with hk | ⟨⟨j₀⟩⟩
  · have hA : sphere (0 : ℂ) 1 ⊆ sphere 0 1 \ range (markedPoint (ks i)) := fun v hv =>
      ⟨hv, fun ⟨j, _⟩ => hk.elim j⟩
    have hS : IsPreconnected (sphere (0 : ℂ) 1) :=
      (isConnected_sphere (by simp) 0 (by norm_num)).isPreconnected
    obtain ⟨ε, h1⟩ := (hg0 i).exists
    have h2 : ‖-Complex.exp (ε * Complex.I)‖ = 1 := by
      rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
    have h3 : f (h w) = f (h (-1)) := (hS.image h hhc.continuousOn).constant
      (hf.mono (hsub hA).1) ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩ ⟨-1, by simp, rfl⟩
    have h4 : g i w = g i (-Complex.exp (ε * Complex.I)) := hS.constant ((hg i).mono (hsub hA).2)
      (mem_sphere_zero_iff_norm.2 hw) (mem_sphere_zero_iff_norm.2 h2)
    have h5 : h (-1) = P.hole i (-2) := by
      simp [hh]
    rw [h3, h5, hfi, h4, h1]
    exact hJ.seam_base i
  · obtain ⟨j, A, hA, hwA, hAs, hε⟩ := exists_circle_piece norm_markedPoint j₀ hw hwm
    obtain ⟨ε, h1, h2, h3, h4⟩ := (hε.and ((hfx (Sum.inr ⟨i, j⟩)).and
      ((eventually_eq_rotPerm (hg i) (Sum.inl j)).and (hgx i (rotPerm _ _ _ (Sum.inl j)))))).exists
    have h5 : f (h w) = D.region (Sum.inr ⟨i, j⟩) := by
      rw [← h2]
      refine (hA.image h hhc.continuousOn).constant (hf.mono (hsub hAs).1) ⟨w, hwA, rfl⟩ ⟨_, h1, ?_⟩
      simp only [hh, nextTo, Sum.elim_inr, mul_assoc]
    have h6 : g i w = (E i).region (rotPerm _ _ _ (Sum.inl j)) := by
      rw [← h4, ← h3]
      refine hA.constant ((hg i).mono (hsub hAs).2) hwA ?_
      simpa [nextTo] using h1
    rw [h5, h6]
    exact hJ.seam i j

include hJ hf hfx hfi hg hgx hg0 in
/-- A function of the regions of the composite. -/
theorem exists_region_comp : ∃ G : ℂ → Fin F.regions,
    (∀ i w, ‖w‖ ≤ 2 → shrink w ∉ range (markedPoint (ks i)) →
      G (P.hole i w) = J (Sum.inr ⟨i, g i (shrink w)⟩)) ∧
    ∀ z, (∀ i, 2 ≤ ‖P.coord i z‖) → G z = J (Sum.inl (f z)) := by
  classical
  refine ⟨fun z => if h : ∃ i, ‖P.coord i z‖ < 2 then
    J (Sum.inr ⟨h.choose, g h.choose (shrink (P.coord h.choose z))⟩) else J (Sum.inl (f z)),
    fun i w hw hwf => ?_, fun z hz => dif_neg fun ⟨i, hi⟩ => (hz i).not_gt hi⟩
  rcases hw.lt_or_eq with h | h
  · have h1 : ∃ i', ‖P.coord i' (P.hole i w)‖ < 2 := ⟨i, by rwa [coord_hole]⟩
    have h2 : h1.choose = i := P.eq_of_hole_eq (h1.choose_spec.le.trans (by norm_num))
      (hw.trans (by norm_num)) (hole_coord _ _ _)
    simp only [dif_pos h1]
    rw [h2, coord_hole]
  · have h1 : ¬∃ i', ‖P.coord i' (P.hole i w)‖ < 2 := fun ⟨i', hi'⟩ => by
      obtain rfl := P.eq_of_hole_eq (hi'.le.trans (by norm_num)) (hw.trans (by norm_num))
        (hole_coord _ _ _)
      rw [coord_hole, h] at hi'
      exact lt_irrefl _ hi'
    have h2 : w = 2 * shrink w := by
      rw [shrink_of_ge h.ge, h, Complex.real_smul]
      push_cast
      rw [mul_inv_cancel_left₀ two_ne_zero]
    have h3 : ‖shrink w‖ = 1 := by
      rw [shrink_of_ge h.ge, norm_smul, norm_inv, norm_norm, h]
      norm_num
    simp only [dif_neg h1]
    rw [← glue_eq hJ hf hfx hfi hg hgx hg0 h3 hwf, ← h2]

variable {G : ℂ → Fin F.regions}
  (hGi : ∀ i w, ‖w‖ ≤ 2 → shrink w ∉ range (markedPoint (ks i)) →
    G (P.hole i w) = J (Sum.inr ⟨i, g i (shrink w)⟩))
  (hGo : ∀ z, (∀ i, 2 ≤ ‖P.coord i z‖) → G z = J (Sum.inl (f z)))

include hGi hGo hf hg in
/-- The function of the regions of the composite is locally constant. -/
theorem continuousOn_region_comp : ContinuousOn G (P.comp Q hQ).field := by
  set X := (P.comp Q hQ).field with hX
  set A : Fin d → Set ℂ := fun i => {z | z ∈ X ∧ ‖P.coord i z‖ ≤ 2} with hA
  set B : Set ℂ := {z | z ∈ X ∧ ∀ i, 2 ≤ ‖P.coord i z‖} with hB
  have hXAB : X = B ∪ ⋃ i, A i := by
    ext z
    simp only [hA, hB, mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hz
      by_cases h : ∃ i, ‖P.coord i z‖ ≤ 2
      · obtain ⟨i, hi⟩ := h
        exact Or.inr ⟨i, hz, hi⟩
      · push Not at h
        exact Or.inl ⟨hz, fun i => (h i).le⟩
    · rintro (h | ⟨i, h⟩)
      exacts [h.1, h.1]
  have hBc : ContinuousOn G B :=
    ((continuous_of_discreteTopology (f := fun a => J (Sum.inl a))).comp_continuousOn
      (hf.mono fun z hz => mem_field_of_mem_field_comp hQ hz.2 hz.1)).congr fun z hz => hGo z hz.2
  have hAc (i) : ContinuousOn G (A i) := by
    refine ((continuous_of_discreteTopology (f := fun b => J (Sum.inr ⟨i, b⟩))).comp_continuousOn
      ((hg i).comp (contDiff_shrink.continuous.comp (P.contDiff_coord i).continuous).continuousOn
        fun z hz => ?_)).congr fun z hz => ?_
    · refine (hole_mem_field_comp (P := P) hQ hz.2).1 ?_
      rw [hole_coord]
      exact hz.1
    · have h := hGi i _ hz.2 (notMem_range_of_mem_field ((hole_mem_field_comp (P := P) hQ hz.2).1
        (by rw [hole_coord]; exact hz.1)))
      rwa [hole_coord] at h
  intro z hz
  rw [hXAB, ContinuousWithinAt, nhdsWithin_union, nhdsWithin_iUnion, Filter.tendsto_sup,
    Filter.tendsto_iSup]
  constructor
  · by_cases h : ∀ i, 2 ≤ ‖P.coord i z‖
    · exact hBc z ⟨hz, h⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine continuousWithinAt_of_notMem_closure fun h => ?_
      exact hi.not_ge (closure_minimal (fun y hy => hy.2 i : B ⊆ {y | 2 ≤ ‖P.coord i y‖})
        (isClosed_le continuous_const (P.contDiff_coord i).continuous.norm) h)
  · intro i
    by_cases h : ‖P.coord i z‖ ≤ 2
    · exact hAc i z ⟨hz, h⟩
    · refine continuousWithinAt_of_notMem_closure fun h' => ?_
      exact h (closure_minimal (fun y hy => hy.2 : A i ⊆ {y | ‖P.coord i y‖ ≤ 2})
        (isClosed_le (P.contDiff_coord i).continuous.norm continuous_const) h')

include hGo in
/-- The regions of the composite near a point outside the holes. -/
theorem valuesAt_comp_outer {z : ℂ} (hz : ∀ i, 2 < ‖P.coord i z‖) :
    valuesAt (P.comp Q hQ).field G z = (fun a => J (Sum.inl a)) '' valuesAt P.field f z := by
  rw [← valuesAt_comp]
  refine valuesAt_congr ?_
  have h : ∀ᶠ y in 𝓝 z, ∀ i, 2 < ‖P.coord i y‖ := Filter.eventually_all.2 fun i =>
    (isOpen_lt continuous_const (P.contDiff_coord i).continuous.norm).eventually_mem (hz i)
  exact h.mono fun y hy => ⟨mem_field_comp hQ hy, fun _ => hGo y fun i => (hy i).le⟩

include hGi in
/-- The regions of the composite near a point in a hole. -/
theorem valuesAt_comp_hole {i : Fin d} {w : ℂ} (hw : ‖w‖ < 2) :
    valuesAt (P.comp Q hQ).field G (P.hole i w) =
      (fun b => J (Sum.inr ⟨i, b⟩)) '' valuesAt (Q i).field (g i) (shrink w) := by
  rw [← valuesAt_comp]
  ext c
  constructor
  · intro h
    have h1 := (isOpen_lt (P.contDiff_coord i).continuous.norm continuous_const).inter_closure
      ⟨(by rwa [mem_ofPred_eq, coord_hole] : P.hole i w ∈ {y | ‖P.coord i y‖ < 2}), h⟩
    have h2 := map_mem_closure (contDiff_shrink.continuous.comp (P.contDiff_coord i).continuous) h1
      (t := (Q i).field ∩ (fun b => J (Sum.inr ⟨i, b⟩)) ∘ g i ⁻¹' {c}) ?_
    · rwa [Function.comp_apply, coord_hole] at h2
    · rintro y ⟨hy, hyX, rfl⟩
      obtain ⟨v, rfl⟩ : ∃ v, P.hole i v = y := ⟨_, P.hole_coord i y⟩
      rw [mem_ofPred_eq, coord_hole] at hy
      rw [Function.comp_apply, coord_hole]
      have h3 := (hole_mem_field_comp hQ hy.le).1 hyX
      exact ⟨h3, (hGi i v hy.le (notMem_range_of_mem_field h3)).symm⟩
  · intro h
    have h1 : ContinuousWithinAt (fun v => P.hole i (expand v))
        ((Q i).field ∩ (fun b => J (Sum.inr ⟨i, b⟩)) ∘ g i ⁻¹' {c}) (shrink w) :=
      ((P.contDiff_hole i).continuous.comp_continuousOn continuousOn_expand).continuousWithinAt
        (mem_closedBall_zero_iff.2 (norm_shrink_le w)) |>.mono fun v hv => hv.1.1
    have h2 := h1.mem_closure h (t := (P.comp Q hQ).field ∩ G ⁻¹' {c}) ?_
    · rwa [expand_shrink hw.le] at h2
    · rintro v ⟨hv, rfl⟩
      obtain ⟨h3, h4⟩ := expand_spec (mem_closedBall_zero_iff.1 hv.1)
      refine ⟨(hole_mem_field_comp hQ h3).2 (h4.symm ▸ hv), ?_⟩
      rw [mem_preimage, hGi i _ h3 (h4.symm ▸ notMem_range_of_mem_field hv), h4]
      rfl

end Regions

/-- The members of the image of an unordered pair. -/
theorem setOf_mem_map {Y Z : Type*} (φ : Y → Z) (e : Sym2 Y) :
    {c | c ∈ e.map φ} = φ '' {a | a ∈ e} := by
  ext c
  exact Sym2.mem_map

/-- A closed strand avoids the holes. -/
theorem two_lt_norm_coord {K : Set ℂ} (hK : K ∈ P.closedStrands) {z : ℂ} (hz : z ∈ K) (i : Fin d) :
    2 < ‖P.coord i z‖ := by
  obtain ⟨⟨x, hx, rfl⟩, hK⟩ := hK
  by_contra! h
  have h1 := (P.hole_mem_strands_iff i (h.trans (by norm_num))).1
    (by rw [hole_coord]; exact connectedComponentIn_subset _ _ hz)
  obtain ⟨j, r, hr, h2⟩ := h1
  rw [h2, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_two.trans hr)] at h
  refine hK (Sum.inr ⟨i, j⟩) ?_
  convert hz
  rw [← P.hole_coord i z, h2, le_antisymm h hr]
  simp [point]

/-- A closed strand avoids the unit circle. -/
theorem norm_lt_one_of_mem_closedStrands {K : Set ℂ} (hK : K ∈ P.closedStrands) {z : ℂ}
    (hz : z ∈ K) : ‖z‖ < 1 := by
  obtain ⟨⟨x, hx, rfl⟩, hK⟩ := hK
  have h1 := connectedComponentIn_subset _ _ hz
  refine (mem_closedBall_zero_iff.1 (P.strands_subset h1)).lt_of_ne fun h => ?_
  obtain ⟨j, rfl⟩ := P.strands_inter_sphere.subset ⟨h1, mem_sphere_zero_iff_norm.2 h⟩
  exact hK (Sum.inl j) hz

/-- **A picture with pictures in its holes** shows the substitution of the records. -/
theorem Shows.comp {E : ∀ i, PlanarArcCode (Fin (e i)) (ls i) (ks i)}
    {F : PlanarArcCode (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k}
    (hP : P.Shows D) (hE : ∀ i, (Q i).Shows (E i)) (hF : D.IsSubst E finSigmaFinEquiv F) :
    (P.comp Q hQ).Shows F := by
  obtain ⟨heq, J, hJ⟩ := hF
  obtain ⟨f, hf, hfx, hf0, hfi, L, hLi, hL, hLs⟩ := hP.exists_region
  choose g hg hgx hg0 hgi M hMi hM hMs using fun i => (hE i).exists_region
  obtain ⟨G, hGi, hGo⟩ := exists_region_comp hJ hf hfx hfi hg hgx hg0
  have hG := continuousOn_region_comp hQ hf hg hGi hGo
  have hpic : (P.comp Q hQ).IsPictureOf F.toArcDiagram :=
    heq ▸ isPictureOf_comp hP.1 (fun i => (hE i).1) hQ
  have hK := closedStrands_comp hP.1 (fun i => (hE i).1) hQ
  have hex : ∀ l, ∃ K ∈ (P.comp Q hQ).closedStrands, ∃ z ∈ K,
      valuesAt (P.comp Q hQ).field G z = {a | a ∈ F.sides l} := by
    intro l
    obtain ⟨l', h⟩ | ⟨i, l', h⟩ | ⟨i, j, hij, h⟩ := (hJ.sides (F.sides l)).1 ⟨l, rfl⟩
    · have h1 : L l' ∈ P.closedStrands := hL.subset (mem_range_self l')
      obtain ⟨z, hz, hzl⟩ := h1.1
      have h2 : z ∈ L l' := hzl ▸ mem_connectedComponentIn hz
      refine ⟨L l', (hK _).2 (Or.inl h1), z, h2, ?_⟩
      rw [valuesAt_comp_outer hQ hGo (two_lt_norm_coord h1 h2), hLs l' z h2, ← h, setOf_mem_map]
    · have h1 : M i l' ∈ (Q i).closedStrands := (hM i).subset (mem_range_self l')
      obtain ⟨z, hz, hzl⟩ := h1.1
      have h2 : z ∈ M i l' := hzl ▸ mem_connectedComponentIn hz
      have h3 := norm_lt_one_of_mem_closedStrands h1 h2
      obtain ⟨h4, h5⟩ := expand_spec h3.le
      have h6 : ‖expand z‖ < 2 := h4.lt_of_ne fun h6 => h3.ne (by
        rw [← h5, shrink_of_ge h6.ge, norm_smul, norm_inv, norm_norm, h6]
        norm_num)
      refine ⟨_, (hK _).2 (Or.inr (Or.inl ⟨i, _, h1, rfl⟩)), P.hole i (expand z),
        ⟨_, ⟨mem_closedBall_zero_iff.2 h4, by rwa [mem_preimage, h5]⟩, rfl⟩, ?_⟩
      rw [valuesAt_comp_hole hQ hGi h6, h5, hMs i l' z h2, ← h, setOf_mem_map]
    · set m := markedPoint (ks i) j with hm
      have hm1 : ‖m‖ = 1 := norm_markedPoint j
      -- the ray from the marked point into the picture
      set A := (fun r : ℝ => P.hole i (r * m)) '' Icc 2 (5 / 2) with hA
      have hAc : IsPreconnected A := isPreconnected_Icc.image _
        ((P.contDiff_hole i).continuous.comp (by fun_prop)).continuousOn
      have hAs : A ⊆ P.strands := by
        rintro _ ⟨r, hr, rfl⟩
        refine (P.hole_mem_strands_iff i ?_).2 ⟨j, r, hr.1, rfl⟩
        rw [norm_mul, hm1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
        linarith [hr.2]
      have h1 : P.hole i (2 * m) ∈ A := ⟨2, by norm_num, by simp⟩
      have h2 : P.hole i ((5 / 2 : ℝ) * m) ∈ A := ⟨5 / 2, by norm_num, rfl⟩
      have h3 : ‖((5 / 2 : ℝ) * m : ℂ)‖ = 5 / 2 := by
        rw [norm_mul, hm1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      refine ⟨_, (hK _).2 (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)), P.hole i ((5 / 2 : ℝ) * m),
        hAc.subset_connectedComponentIn h1 (hAs.trans subset_union_left) h2, ?_⟩
      rw [valuesAt_comp_outer hQ hGo fun i' => ?_, valuesAt_eq hf hAc hAs h2 h1]
      · obtain ⟨c, hc, hcx⟩ := exists_corner hf
        have h4 (x) : c x = D.region x := by
          obtain ⟨ε, h5, h6⟩ := ((hc x).and (hfx x)).exists
          exact h5.symm.trans h6
        have h5 := hcx (Sum.inr ⟨i, j⟩)
        have h6 := D.region_face (D.toArcDiagram.pair (Sum.inr ⟨i, j⟩))
        rw [D.toArcDiagram.pair_pair] at h6
        rw [h4, h4, h6] at h5
        rw [← h]
        refine (congrArg _ h5).trans ?_
        rw [image_pair]
        ext b
        exact Sym2.mem_iff.symm
      · by_contra! h4
        obtain rfl := P.eq_of_hole_eq (h4.trans (by norm_num)) (h3.trans_le (by norm_num))
          (P.hole_coord i' _)
        rw [coord_hole, h3] at h4
        norm_num at h4
  choose K hKc z hz hKz using hex
  have hKi : K.Injective := fun l l' h => F.sides_injective (Sym2.ext fun a => by
    obtain ⟨⟨x, -, hx⟩, -⟩ := hKc l
    have h1 := valuesAt_eq hG (hx ▸ isPreconnected_connectedComponentIn)
      (hx ▸ connectedComponentIn_subset _ _) (hz l) (h ▸ hz l')
    rw [hKz, hKz] at h1
    exact Set.ext_iff.1 h1 a)
  have hKr : range K = (P.comp Q hQ).closedStrands := by
    refine (finite_range K).eq_of_subset_of_encard_le (range_subset_iff.2 hKc) ?_
    refine hpic.encard_eq.le.trans (le_trans ?_ hKi.encard_range)
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hout {z : ℂ} (hz : ‖z‖ = 1) (i) : 2 ≤ ‖P.coord i z‖ := by
    by_contra! h
    have := P.norm_hole_lt_one i (h.le.trans (by norm_num))
    rw [hole_coord, hz] at this
    exact lt_irrefl _ this
  have hin (c u) (hu : ‖u‖ ≤ 3) : G ((P.comp Q hQ).hole c u) =
      J (Sum.inr ⟨(finSigmaFinEquiv.symm c).1,
        g _ ((Q _).hole (finSigmaFinEquiv.symm c).2 u)⟩) := by
    have h1 := hQ _ (finSigmaFinEquiv.symm c).2 u hu
    have h2 := hGi (finSigmaFinEquiv.symm c).1 _ ((norm_two_mul_le h1.le).trans one_le_two) (by
      rw [shrink_two_mul h1.le]
      rintro ⟨j, hj⟩
      rw [← hj, norm_markedPoint] at h1
      norm_num at h1)
    rw [shrink_two_mul h1.le] at h2
    rw [← h2]
    exact congrArg G (hole_two_mul P Q _ _ u)
  refine shows_of_continuousOn hpic hG (fun x => ?_) hKr (fun l => ⟨z l, hz l, hKz l⟩) hKi
    (hf0.mono fun ε h => ?_) fun c => ?_
  · rcases x with q | ⟨c, q⟩
    · refine (hfx (Sum.inl q)).mono fun ε h => ?_
      rw [hJ.region_outer, ← h]
      refine hGo _ (hout ?_)
      simpa [nextTo, Complex.norm_exp_ofReal_mul_I] using P.norm_mark q
    · refine (hgx _ (Sum.inr ⟨_, q⟩)).mono fun ε h => ?_
      rw [hJ.region_hole, ← h]
      refine hin c _ ?_
      norm_num [norm_markedPoint, Complex.norm_exp]
  · rw [hGo _ (hout ?_), h, hJ.base_outer]
    rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  · rw [hin c _ (by norm_num), hgi, hJ.base_hole]

end ArcPicture

end RefinedNotions
