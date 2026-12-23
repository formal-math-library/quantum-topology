/-
The strands of a picture of a planar arc diagram through marked points are arcs.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Strand
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveSmoothing

/-!
# The strands of a picture through marked points

The strand of a picture through a marked point is an arc, which ends at the marked point to which
the wiring diagram joins it.

## Main results

* `RefinedNotions.ArcPicture.IsPictureOf.isArc_strand`
-/

open Set Metric Topology Jordan BarNatan Underlying ComparisonTheorems.WehrliEmbedded
open scoped NNReal

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : ArcDiagram (Fin d) ks k}

/-- The marked points of a picture outside the holes lie on the unit circle. -/
theorem norm_point_eq_one {x : ArcEnd (Fin d) ks k} (h : ∀ i, 2 < ‖P.coord i (P.point x)‖) :
    ‖P.point x‖ = 1 := by
  rcases x with q | ⟨i, q⟩
  · exact mem_sphere_zero_iff_norm.1 (P.strands_inter_sphere.symm.subset (mem_range_self q)).2
  · have h1 := h i
    rw [point, Sum.elim_inr, coord_hole, norm_mul, norm_markedPoint, mul_one,
      RCLike.norm_ofNat] at h1
    exact absurd h1 (lt_irrefl _)

/-- Positive multiples of marked points are different. -/
theorem eq_of_mul_markedPoint_eq {n : ℕ} {l j : Fin n} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (r * markedPoint n l : ℂ) = s * markedPoint n j) : r = s ∧ l = j := by
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, norm_markedPoint, norm_markedPoint, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le] at h1
  subst h1
  exact ⟨rfl, injective_of_strictMono_arg (strictMono_arg_markedPoint n)
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)⟩

/-- A strand that comes to a hole runs from its marked point on the hole outwards. -/
theorem exists_half_hole (i : Fin d) (j : Fin (ks i)) :
    ∃ f : ℝ≥0 → P.strands, IsOpenEmbedding f ∧ (f 0 : ℂ) = P.point (Sum.inr ⟨i, j⟩) ∧
      ∀ t, (f t : ℂ) ∈ range P.point → t = 0 := by
  set ρ : ℝ≥0 → ℝ := fun t => 2 + t / (1 + t)
  have hρ : Continuous ρ := by
    refine continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
    positivity
  have hρ2 : ∀ t, 2 ≤ ρ t := fun t => le_add_of_nonneg_right (by positivity)
  have hρ3 : ∀ t, ρ t < 3 := fun t => by
    have h1 : (t : ℝ) / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    simp only [ρ]
    linarith
  have hn : ∀ t, ‖(ρ t * markedPoint (ks i) j : ℂ)‖ = ρ t := fun t => by
    rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hρ2 t])]
  set f : ℝ≥0 → P.strands := fun t => ⟨P.hole i (ρ t * markedPoint (ks i) j),
    (P.hole_mem_strands_iff i ((hn t).le.trans (hρ3 t).le)).2 ⟨j, ρ t, hρ2 t, rfl⟩⟩
  have hcf : ∀ t, P.coord i (f t) = ρ t * markedPoint (ks i) j := fun t => P.coord_hole i _
  -- the inverse map on a neighbourhood of the strand
  set m : P.strands → ℝ≥0 := fun z => ((‖P.coord i z‖ - 2) / (3 - ‖P.coord i z‖)).toNNReal
  have hcc : Continuous fun z : P.strands => P.coord i z :=
    (P.contDiff_coord i).continuous.comp continuous_subtype_val
  have hm : ContinuousOn m {z | ‖P.coord i z‖ < 3} :=
    continuous_real_toNNReal.comp_continuousOn ((hcc.norm.sub continuous_const).continuousOn.div
      (continuous_const.sub hcc.norm).continuousOn fun z hz => (sub_pos.2 hz).ne')
  have hmf : ∀ t, m (f t) = t := fun t => by
    have h1 : (1 : ℝ) + t ≠ 0 := by positivity
    have h2 : (ρ t - 2) / (3 - ρ t) = t := by
      rw [div_eq_iff (sub_pos.2 (hρ3 t)).ne']
      simp only [ρ]
      field_simp
      ring
    simp only [m, hcf, hn, h2, Real.toNNReal_coe]
  set O : Set P.strands := {z | ‖P.coord i z‖ < 3 ∧ ∀ l ≠ j, P.coord i z ∉
    (fun r : ℝ => (r * markedPoint (ks i) l : ℂ)) '' Icc 2 3}
  have hO : IsOpen O := by
    have h1 : IsOpen (⋂ l ∈ {l | l ≠ j}, {z : P.strands | P.coord i z ∉
        (fun r : ℝ => (r * markedPoint (ks i) l : ℂ)) '' Icc 2 3}) :=
      (toFinite _).isOpen_biInter fun l _ =>
        (isCompact_Icc.image (by fun_prop)).isClosed.isOpen_compl.preimage hcc
    convert (isOpen_lt hcc.norm (continuous_const (y := (3 : ℝ)))).inter h1
    ext z
    simp [O]
  have hfO : range f = O := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨by simpa only [hcf, hn] using hρ3 t, fun l hl => ?_⟩
      rintro ⟨r, hr, h⟩
      exact hl (eq_of_mul_markedPoint_eq (by linarith [hr.1]) (by linarith [hρ2 t])
        (h.trans (hcf t))).2
    · rintro ⟨hz, hz'⟩
      obtain ⟨l, r, hr, h⟩ := (P.hole_mem_strands_iff i hz.le).1 (by
        rw [hole_coord]
        exact z.2)
      have h1 : ‖P.coord i z‖ = r := by
        rw [h, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [h1] at hz
      obtain rfl : l = j := by
        by_contra hl
        exact hz' l hl ⟨r, ⟨hr, hz.le⟩, h.symm⟩
      refine ⟨m z, Subtype.ext ?_⟩
      have h2 : ρ (m z) = r := by
        have h3 : (0 : ℝ) < 3 - r := sub_pos.2 hz
        simp only [ρ, m, h1]
        rw [Real.coe_toNNReal _ (div_nonneg (by linarith) h3.le)]
        field_simp
        ring
      show P.hole i (ρ (m z) * markedPoint (ks i) l) = z
      rw [h2, ← h, hole_coord]
  refine ⟨f, .of_continuous_injective_isOpenMap ?_ (Function.LeftInverse.injective hmf)
    fun S hS => ?_, ?_, fun t ht => ?_⟩
  · exact ((P.contDiff_hole i).continuous.comp (by fun_prop)).subtype_mk _
  · have h1 : f '' S = O ∩ m ⁻¹' S := by
      rw [← hfO]
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨mem_range_self t, by rwa [mem_preimage, hmf]⟩
      · rintro ⟨⟨t, rfl⟩, ht⟩
        exact ⟨t, by rwa [mem_preimage, hmf] at ht, rfl⟩
    rw [h1]
    exact (hm.mono fun z hz => hz.1).isOpen_inter_preimage hO hS
  · simp [f, ρ, point]
  · obtain ⟨x, hx⟩ := ht
    rcases x with q | ⟨i', j'⟩
    · have h1 : ‖P.point (Sum.inl q)‖ = 1 :=
        mem_sphere_zero_iff_norm.1 (P.strands_inter_sphere.symm.subset (mem_range_self q)).2
      rw [hx] at h1
      exact absurd h1 (P.norm_hole_lt_one i ((hn t).trans_lt (hρ3 t)).le).ne
    · have h2 : ‖(2 * markedPoint (ks i') j' : ℂ)‖ ≤ 3 := by
        rw [norm_mul, norm_markedPoint, RCLike.norm_ofNat]
        norm_num
      obtain rfl := P.eq_of_hole_eq h2 ((hn t).trans_lt (hρ3 t)).le hx
      have h3 := eq_of_mul_markedPoint_eq (r := 2) (s := ρ t) two_pos (by linarith [hρ2 t])
        (by simpa using P.hole_injective i' hx)
      have h4 : (t : ℝ) / (1 + t) = 0 := by
        have h5 := h3.1
        simp only [ρ] at h5
        linarith
      exact_mod_cast (div_eq_zero_iff.1 h4).resolve_right (by positivity)

variable (P) in
/-- **The strands form a curve whose ends are the marked points.** -/
theorem isCurveWithEnds_strands : IsCurveWithEnds {x : P.strands | (x : ℂ) ∈ range P.point} := by
  set A := ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖)
  have hA : IsClosed A := isClosed_iUnion_of_finite fun i => isClosed_closedBall
  have hc : IsCurveWithEnds {x : ↥(P.strands \ A) | ‖(x : ℂ)‖ = 1} :=
    isCurveWithEnds P.isNeatCurve (sdiff_subset.trans P.strands_subset)
  have hi : IsOpenEmbedding (Set.inclusion (sdiff_subset : P.strands \ A ⊆ P.strands)) := by
    refine ⟨IsEmbedding.inclusion _, isOpen_induced_iff.2 ⟨Aᶜ, hA.isOpen_compl, ?_⟩⟩
    ext z
    rw [range_inclusion]
    exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩
  have hends : ∀ x : ↥(P.strands \ A), (x : ℂ) ∈ range P.point ↔ ‖(x : ℂ)‖ = 1 := fun x => by
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      refine norm_point_eq_one fun i => not_le.1 fun h => x.2.2 ?_
      exact P.mem_iUnion_closedBall_iff.2 ⟨i, hy ▸ h⟩
    · intro h
      obtain ⟨q, hq⟩ := P.strands_inter_sphere.subset ⟨x.2.1, mem_sphere_zero_iff_norm.2 h⟩
      exact ⟨Sum.inl q, hq⟩
  have hhole : ∀ x : P.strands, (x : ℂ) ∈ A → ∃ i j, (x : ℂ) = P.point (Sum.inr ⟨i, j⟩) :=
    fun x hx => by
      obtain ⟨i, hi⟩ := P.mem_iUnion_closedBall_iff.1 hx
      obtain ⟨j, r, hr, h⟩ := (P.hole_mem_strands_iff i (hi.trans (by norm_num))).1 (by
        rw [hole_coord]
        exact x.2)
      have h1 : ‖P.coord i x‖ = r := by
        rw [h, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      obtain rfl : r = 2 := le_antisymm (h1 ▸ hi) hr
      refine ⟨i, j, ?_⟩
      rw [← P.hole_coord i x, h]
      simp [point]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hxA : (x : ℂ) ∉ A := fun h => by
      obtain ⟨i, j, h⟩ := hhole x h
      exact hx ⟨_, h.symm⟩
    obtain ⟨g, hg, ⟨t, ht⟩, hd⟩ := hc.exists_arc ⟨x, x.2, hxA⟩ fun h => hx ((hends _).2 h)
    refine ⟨_, hi.comp hg, ⟨t, Subtype.ext (congrArg Subtype.val ht :)⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨s, rfl⟩ hs
    exact disjoint_left.1 hd (mem_range_self s) ((hends (g s)).1 hs)
  · by_cases hxA : (x : ℂ) ∈ A
    · obtain ⟨i, j, h⟩ := hhole x hxA
      obtain ⟨f, hf, hf0, hft⟩ := P.exists_half_hole i j
      exact ⟨f, hf, Subtype.ext (hf0.trans h.symm), hft⟩
    · obtain ⟨f, hf, hf0, hft⟩ := hc.exists_half ⟨x, x.2, hxA⟩ ((hends _).1 hx)
      exact ⟨_, hi.comp hf, Subtype.ext (congrArg Subtype.val hf0 :),
        fun t ht => hft t ((hends (f t)).1 ht)⟩

/-- **Strands through marked points are arcs.** -/
theorem IsPictureOf.isArc_strand (hP : P.IsPictureOf D) (x : ArcEnd (Fin d) ks k) :
    IsArc (connectedComponentIn P.strands (P.point x)) (P.point x) (P.point (D.pair x)) := by
  have := isCompact_iff_compactSpace.1 P.isCompact_strands
  have hx := P.point_mem x
  rw [connectedComponentIn_eq_image hx]
  rcases P.isCurveWithEnds_strands.isArc_or_isJordanCurve ⟨P.point x, hx⟩ with
    ⟨a, b, hab, hends⟩ | ⟨-, hd⟩
  · have h1 : ({(a : ℂ), (b : ℂ)} : Set ℂ) = {P.point x, P.point (D.pair x)} := by
      rw [← image_pair, ← hends]
      ext z
      constructor
      · rintro ⟨w, ⟨hw, y, hy⟩, rfl⟩
        have h2 : P.point y ∈ connectedComponentIn P.strands (P.point x) := by
          rw [connectedComponentIn_eq_image hx, hy]
          exact mem_image_of_mem _ hw
        rw [← hy]
        exact ((hP.mem_iff x y).1 h2).imp (congrArg P.point) (congrArg P.point)
      · intro hz
        obtain ⟨y, hy, rfl⟩ : ∃ y, (y = x ∨ y = D.pair x) ∧ z = P.point y :=
          hz.elim (fun h => ⟨x, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
        have h2 := (hP.mem_iff x y).2 hy
        rw [connectedComponentIn_eq_image hx] at h2
        obtain ⟨w, hw, hwy⟩ := h2
        exact ⟨w, ⟨hw, y, hwy.symm⟩, hwy⟩
    have h2 := hab.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
    rcases Set.pair_eq_pair_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rwa [h3, h4] at h2
    · rw [h3, h4] at h2
      exact h2.symm
  · exact absurd ⟨x, rfl⟩ (disjoint_left.1 hd mem_connectedComponent)

end RefinedNotions.ArcPicture
