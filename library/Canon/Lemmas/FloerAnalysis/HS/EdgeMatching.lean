/-
A triangle is moved to one with prescribed values on an edge.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.HS.PolygonJump
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# Matching two triangles on an edge

Let two Whitney triangles have the same first two vertices.  If their domains jump equally across
each curve of the second family at one point off the two others, their angles on the edge between
these vertices increase equally, and the first is homotopic through Whitney triangles to one that
agrees with the second on this edge.

## Main results

* `FloerAnalysis.HS.hasJump_second`: the jump across the second family.
* `FloerAnalysis.HS.exists_homotopicWith_eq_on_second`: the homotopy.
-/

noncomputable section

open Set Metric HeegaardFloer
open scoped Real unitInterval

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v x' v' : SymmetricProductSpace S d}
  {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

omit [Nonempty S] in
/-- Every curve has an angle off two crossing families. -/
theorem exists_angle_notMem_two (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (hba : CurveFamily.Crosses b a) (hbc : CurveFamily.Crosses b c) (k : Fin d) :
    ∃ θ : ℝ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) ∧ ∀ j, b k (Circle.exp θ) ∉ range (c j) := by
  have hF := ((finite_iUnion fun j : Fin d => finite_crossings hb ha hba k j).union
    (finite_iUnion fun j : Fin d => finite_crossings hb hc hbc k j)).image Prod.fst
  have hinf : (Circle.exp '' Ioo (0 : ℝ) 1).Infinite := by
    exact (Ioo_infinite zero_lt_one).image
      ((Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])).mono Ioo_subset_Icc_self)
  obtain ⟨z, ⟨θ, -, rfl⟩, hz⟩ := hinf.exists_notMem_finite hF
  exact ⟨θ, fun j ⟨t, ht⟩ => hz ⟨(Circle.exp θ, t), Or.inl (mem_iUnion.2 ⟨j, ht.symm⟩), rfl⟩,
    fun j ⟨t, ht⟩ => hz ⟨(Circle.exp θ, t), Or.inr (mem_iUnion.2 ⟨j, ht.symm⟩), rfl⟩⟩

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] in
/-- The edge of the second family, between `-1` and `-i`, lies on its torus. -/
theorem mem_torus_second (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b))
    (torus (range ∘ c)) x y v u) {s : ℝ} (hs : s ∈ Icc π (3 * π / 2)) :
    diskExtension u (Complex.exp (s * Complex.I)) ∈ torus (range ∘ b) :=
  (Polygon.isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk)
    (a := a) (b := b) (c := c) hu).2 2 (by omega) s hs

/-- The winding of a triangle jumps across the second family by the passages of its edge. -/
theorem hasJump_second (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {V : Fin d → ℝ → ℝ} (hV : IsBoundaryLift b u π (3 * π / 2) V) {f : S → ℤ}
    (hf : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      HasWindingAt w u (f w))
    {k : Fin d} {θ : ℝ} (hθa : ∀ j, b k (Circle.exp θ) ∉ range (a j))
    (hθc : ∀ j, b k (Circle.exp θ) ∉ range (c j)) :
    HasJump f (b k) θ (crossCount θ (V k π) (V k (3 * π / 2))) := by
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  have hfam : ∀ i < 3, CurveFamily.IsCurveFamily (Polygon.triangleFamilies a b c i) := by
    intro i hi
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  obtain ⟨A, hA⟩ := exists_isBoundaryLift ha (hedge 0 (by omega))
  obtain ⟨C, hC⟩ := exists_isBoundaryLift hc (hedge 1 (by omega))
  exact hasJump_polygon (m := 3) (by omega) Polygon.triangleTimes_le Polygon.triangleTimes_three
    hfam (v := fun i => if i = 0 then A else if i = 1 then C else V)
    (fun i hi => match i, hi with
      | 0, _ => hA
      | 1, _ => hC
      | 2, _ => hV)
    (fun w hw => hf w (hw 0 (by omega)) (hw 2 (by omega)) (hw 1 (by omega)))
    (i₀ := 2) (by omega) k θ fun i hi hne => match i, hi, hne with
      | 0, _, _ => hθa
      | 1, _, _ => hθc
      | 2, _, h => absurd rfl h

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Ways between the same two points of a circle that pass some point equally increase equally. -/
theorem sub_eq_of_crossCount {θ s t s' t' : ℝ} (hs : Circle.exp s' = Circle.exp s)
    (ht : Circle.exp t' = Circle.exp t) (h : crossCount θ s' t' = crossCount θ s t) :
    t' - s' = t - s := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hs
  obtain ⟨l, rfl⟩ := Circle.exp_eq_exp.1 ht
  have h1 := crossCount_add θ s t (t + l * (2 * π))
  have h2 := crossCount_add θ s (s + m * (2 * π)) (t + l * (2 * π))
  rw [DomainDetermines.crossCount_add_int_mul] at h1 h2
  have h3 : l = m := by omega
  subst h3
  ring

omit [Nonempty S] in
/-- A triangle is homotopic through triangles to one that agrees on the second edge with another
triangle with the same first two vertices, when the angles of the two increase equally there. -/
theorem exists_homotopicWith_eq_on_second (hb : CurveFamily.IsCurveFamily b)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hu₀ : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v'
      u₀)
    {V W : Fin d → ℝ → ℝ} (hV : IsBoundaryLift b u π (3 * π / 2) V)
    (hW : IsBoundaryLift b u₀ π (3 * π / 2) W)
    (hinc : ∀ k, V k (3 * π / 2) - V k π = W k (3 * π / 2) - W k π) :
    ∃ u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u' ∧
      u.HomotopicWith u'
        (IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
        u' z = u₀ z := by
  classical
  have hle : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  have hmone : diskExtension u (Complex.exp (π * Complex.I)) = y ∧
      diskExtension u₀ (Complex.exp (π * Complex.I)) = y := by
    rw [Complex.exp_pi_mul_I]
    constructor <;> rw [diskExtension, dif_pos (by simp)]
    exacts [hu.2.1 _ rfl, hu₀.2.1 _ rfl]
  have hexp : ∀ k, Circle.exp (W k π) = Circle.exp (V k π) := congrFun
    ((isClosedEmbedding_mk_curves hb).injective
      (((hW.2 _ (left_mem_Icc.2 hle)).trans hmone.2).trans
        ((hV.2 _ (left_mem_Icc.2 hle)).trans hmone.1).symm))
  set W' : Fin d → ℝ → ℝ := fun k s => W k s + (V k π - W k π) with hW'
  have hW'W : ∀ k s, Circle.exp (W' k s) = Circle.exp (W k s) := fun k s => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hexp k)
    exact Circle.exp_eq_exp.2 ⟨-m, by simp only [hW']; push_cast; linarith⟩
  have hends : ∀ k, W' k π = V k π ∧ W' k (3 * π / 2) = V k (3 * π / 2) := fun k =>
    ⟨by simp only [hW']; ring, by simp only [hW']; linarith [hinc k]⟩
  -- the straight homotopy of the angles on the edge
  let H₁ : I × sphere (0 : ℂ) 1 → SymmetricProductSpace S d := fun p =>
    SymmetricProductSpace.mk fun k => b k (Circle.exp
      ((1 - (p.1 : ℝ)) * V k (π + (-(p.2 : ℂ)).arg) + (p.1 : ℝ) * W' k (π + (-(p.2 : ℂ)).arg)))
  have harg : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 →
      π + (-z).arg ∈ Icc π (3 * π / 2) ∧ ContinuousAt Complex.arg (-z) ∧
        Complex.exp ((π + (-z).arg : ℝ) * Complex.I) = z := by
    intro z hz hr hi
    have h1 := Complex.arg_nonneg_iff.2 (show 0 ≤ (-z).im by simpa using hi)
    have h2 := Complex.arg_le_pi_div_two_iff.2
      (Or.inl (show 0 ≤ (-z).re by simpa using hr))
    refine ⟨⟨by linarith, by linarith⟩, Complex.continuousAt_arg ?_, ?_⟩
    · refine Complex.mem_slitPlane_iff.2 ?_
      rcases hr.eq_or_lt with h | h
      · right
        intro h'
        rw [Complex.neg_im, neg_eq_zero] at h'
        rw [show z = 0 from Complex.ext h h', norm_zero] at hz
        exact zero_ne_one hz
      · left
        simpa using h
    · have h3 := Complex.norm_mul_exp_arg_mul_I (-z)
      rw [norm_neg, hz, Complex.ofReal_one, one_mul] at h3
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h3]
      ring
  have hH₁ : ContinuousOn H₁ {p | max (p.2 : ℂ).re (p.2 : ℂ).im ≤ 0} := by
    refine SymmetricProductSpace.mk.continuous.comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    refine ((hb.continuous k).comp Circle.exp.continuous).comp_continuousOn ?_
    have hg : ContinuousOn (fun p : I × sphere (0 : ℂ) 1 => π + (-(p.2 : ℂ)).arg)
        {p | max (p.2 : ℂ).re (p.2 : ℂ).im ≤ 0} := fun p hp => by
      refine ContinuousAt.continuousWithinAt (continuousAt_const.add ?_)
      exact (harg _ (mem_sphere_zero_iff_norm.1 p.2.2) (max_le_iff.1 hp).1
        (max_le_iff.1 hp).2).2.1.comp
          (f := fun q : I × sphere (0 : ℂ) 1 => -(q.2 : ℂ)) (by fun_prop)
    have hmaps : MapsTo (fun p : I × sphere (0 : ℂ) 1 => π + (-(p.2 : ℂ)).arg)
        {p | max (p.2 : ℂ).re (p.2 : ℂ).im ≤ 0} (Icc π (3 * π / 2)) := fun p hp =>
      (harg _ (mem_sphere_zero_iff_norm.1 p.2.2) (max_le_iff.1 hp).1 (max_le_iff.1 hp).2).1
    refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) ((hV.1 k).comp hg hmaps))
      (ContinuousOn.mul (by fun_prop) ?_)
    exact (ContinuousOn.add (hW.1 k) continuousOn_const).comp hg hmaps
  have hfix : ∀ (r : I) (z : sphere (0 : ℂ) 1), max (z : ℂ).re (z : ℂ).im = 0 →
      H₁ (r, z) = u ⟨z.1, sphere_subset_closedBall z.2⟩ := by
    intro r z hz
    have hn := mem_sphere_zero_iff_norm.1 z.2
    obtain ⟨hr, hi⟩ := max_le_iff.1 hz.le
    have hV2 := hV.2 _ (harg _ hn hr hi).1
    rw [(harg _ hn hr hi).2.2, diskExtension, dif_pos (sphere_subset_closedBall z.2)] at hV2
    rw [← hV2]
    have hs : π + (-(z : ℂ)).arg = π ∨ π + (-(z : ℂ)).arg = 3 * π / 2 := by
      rcases max_choice (z : ℂ).re (z : ℂ).im with h | h <;> rw [h] at hz
      · right
        rw [Complex.arg_eq_pi_div_two_iff.2 ⟨by simpa using hz, ?_⟩]
        · ring
        · rw [Complex.neg_im, neg_pos]
          refine hi.lt_of_ne fun h' => ?_
          rw [show (z : ℂ) = 0 from Complex.ext hz h', norm_zero] at hn
          exact zero_ne_one hn
      · left
        rw [Complex.arg_eq_zero_iff.2 ⟨by simpa using hr, by simpa using hz⟩, add_zero]
    refine congrArg SymmetricProductSpace.mk (funext fun k => congrArg (b k) ?_)
    rcases hs with hs | hs <;> simp only [hs, (hends k).1, (hends k).2] <;> congr 1 <;> ring
  let H : C(I × sphere (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun p => if max (p.2 : ℂ).re (p.2 : ℂ).im ≤ 0 then H₁ p
      else u ⟨(p.2 : ℂ), sphere_subset_closedBall p.2.2⟩,
      continuous_if_le (by fun_prop) continuous_const hH₁ (by fun_prop)
        fun p hp => hfix p.1 p.2 hp⟩
  have hedge : ∀ z : sphere (0 : ℂ) 1, (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (V k (π + (-(z : ℂ)).arg)))) =
          u ⟨z.1, sphere_subset_closedBall z.2⟩ ∧
        SymmetricProductSpace.mk (fun k => b k (Circle.exp (W' k (π + (-(z : ℂ)).arg)))) =
          u₀ ⟨z.1, sphere_subset_closedBall z.2⟩ := by
    intro z hr hi
    obtain ⟨h1, -, h3⟩ := harg _ (mem_sphere_zero_iff_norm.1 z.2) hr hi
    simp only [hW'W]
    rw [hV.2 _ h1, hW.2 _ h1, h3, diskExtension, diskExtension,
      dif_pos (sphere_subset_closedBall z.2), dif_pos (sphere_subset_closedBall z.2)]
    exact ⟨rfl, rfl⟩
  have hH0 : ∀ z, H (0, z) = u ⟨z.1, sphere_subset_closedBall z.2⟩ := fun z => by
    simp only [H, ContinuousMap.coe_mk]
    split_ifs with h
    · simp only [H₁, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      exact (hedge z (max_le_iff.1 h).1 (max_le_iff.1 h).2).1
    · rfl
  obtain ⟨U, hU0, hU1⟩ := DomainDetermines.exists_homotopy_extension u H hH0
  have hin : ∀ (r : I) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1),
      (0 ≤ max (z : ℂ).re (z : ℂ).im → U (r, z) = u z) ∧
        ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → U (r, z) ∈ torus (range ∘ b)) := by
    intro r z hz
    rw [hU1 r z hz]
    simp only [H, ContinuousMap.coe_mk]
    refine ⟨fun h => ?_, fun hr hi => ?_⟩
    · split_ifs with h'
      · exact hfix r ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ (le_antisymm h' h)
      · rfl
    · rw [if_pos (max_le hr hi)]
      exact ⟨_, fun k => mem_range_self _, rfl⟩
  have hW3 : ∀ r : I, IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x y v ⟨fun z => U (r, z), by fun_prop⟩ := by
    intro r
    obtain ⟨hx, hy, hv, hTa, -, hTc⟩ := hu
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hn hr => ?_,
      fun z hn hr hi => (hin r z hn).2 hr hi, fun z hn hr hi => ?_⟩
    · exact ((hin r z (by simp [hz])).1 (by simp [hz])).trans (hx z hz)
    · exact ((hin r z (by simp [hz])).1 (by simp [hz])).trans (hy z hz)
    · exact ((hin r z (by simp [hz])).1 (by simp [hz])).trans (hv z hz)
    · exact ((hin r z hn).1 (le_max_of_le_left hr)).symm ▸ hTa z hn hr
    · exact ((hin r z hn).1 (le_max_of_le_right hi)).symm ▸ hTc z hn hr hi
  refine ⟨⟨fun z => U (1, z), by fun_prop⟩, hW3 1,
    ⟨{ toContinuousMap := U
       map_zero_left := hU0
       map_one_left := fun z => rfl
       prop' := hW3 }⟩, fun z hz hr hi => ?_⟩
  change U (1, z) = u₀ z
  rw [hU1 1 z hz]
  simp only [H, ContinuousMap.coe_mk, if_pos (max_le hr hi), H₁, Icc.coe_one, sub_self, zero_mul,
    zero_add, one_mul]
  exact (hedge ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ hr hi).2

end FloerAnalysis.HS
