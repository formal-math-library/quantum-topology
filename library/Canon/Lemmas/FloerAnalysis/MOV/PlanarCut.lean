/-
Walls of a cut system with planar complement and a ray between the two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Canon.Lemmas.FloerAnalysis.MOV.CrossingUniversal
import Canon.Lemmas.FloerAnalysis.MOV.PlaneLog
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Planar cuts

A planar cut of a surface consists of walls, such that the complement of the walls other than the
special one is a plane with finitely many punctures and the special wall is the positive axis.
Zero and infinity stand for the two basepoints, the other punctures for the sides of the circles
of the cut system.

Every cocycle with potentials about the circles is killed by the sets killed by the crossing
cocycle.  A compact set of the plane part kills the crossing cocycle when it leaves zero and
infinity in one connected piece, and it does so already when it kills the level.

## Main definitions

* `FloerAnalysis.PlanarCut`.

## Main results

* `FloerAnalysis.PlanarCut.killed_of_killed`: universality.
* `FloerAnalysis.PlanarCut.killed_of_isPreconnected`,
  `FloerAnalysis.PlanarCut.exists_isPreconnected_of_killed`: sets in the plane part.
-/

open Set Filter Topology Metric IsLocalCocycle

noncomputable section

namespace FloerAnalysis

variable {F ι : Type*} [TopologicalSpace F]

/-- The complement of the walls other than the special one. -/
def Walls.cutSpace (W : Walls F (Option ι)) : Set F :=
  {x | ∀ i, x ∉ W.wall (some i)}

/-- The complement of the walls other than the special one is open. -/
theorem Walls.isOpen_cutSpace (W : Walls F (Option ι)) : IsOpen W.cutSpace := by
  have h : W.cutSpace = {x | ∃ i, x ∈ W.nbhd i ∧ W.coord i x = 0}ᶜ ∪ W.nbhd none := by
    ext x
    constructor
    · intro hx
      by_cases hw : ∃ o, x ∈ W.nbhd o ∧ W.coord o x = 0
      · obtain ⟨_ | i, ho⟩ := hw
        · exact Or.inr ho.1
        · exact absurd ho (hx i)
      · exact Or.inl hw
    · rintro (hx | hx) i hi
      · exact hx ⟨some i, hi⟩
      · exact Option.some_ne_none i (W.index_eq hi.1 hx)
  rw [h]
  exact W.isClosed_wall.isOpen_compl.union (W.isOpen_nbhd none)

/-- Walls whose complement, the special wall aside, is a punctured plane in which the special
wall is the positive axis, with zero and infinity among the punctures. -/
structure PlanarCut (F ι : Type*) [TopologicalSpace F] where
  /-- The walls. -/
  walls : Walls F (Option ι)
  /-- The coordinate of the plane part. -/
  chart : F → ℂ
  /-- The punctures other than zero and infinity. -/
  punctures : Set ℂ
  /-- The slope of the sector about the axis. -/
  slope : ℝ
  finite_punctures : punctures.Finite
  slope_pos : 0 < slope
  isEmbedding : Topology.IsEmbedding (walls.cutSpace.domRestrict chart)
  image_eq : chart '' walls.cutSpace = (insert 0 punctures)ᶜ
  nbhd_none : walls.nbhd none = {x ∈ walls.cutSpace | |(chart x).im| < slope * (chart x).re}
  coord_none : ∀ x ∈ walls.nbhd none, walls.coord none x = (chart x).im
  notMem_sector : ∀ p ∈ punctures, ¬|p.im| < slope * p.re
  isPreconnected_neg : ∀ i, IsPreconnected {x ∈ walls.nbhd (some i) | walls.coord (some i) x < 0}
  isPreconnected_pos : ∀ i, IsPreconnected {x ∈ walls.nbhd (some i) | 0 < walls.coord (some i) x}
  exists_nbhd : ∀ p ∈ punctures, ∃ r > 0, ∃ i, ∀ ζ ∈ ball p r, ζ ≠ p →
    ∃ x ∈ walls.nbhd (some i), x ∈ walls.cutSpace ∧ chart x = ζ

namespace PlanarCut

variable (Q : PlanarCut F ι)

/-- The coordinate is continuous at the points of the plane part. -/
theorem continuousAt_chart {x : F} (hx : x ∈ Q.walls.cutSpace) : ContinuousAt Q.chart x :=
  (continuousOn_iff_continuous_domRestrict.2 Q.isEmbedding.continuous).continuousAt
    (Q.walls.isOpen_cutSpace.mem_nhds hx)

/-- The coordinate separates the points of the plane part. -/
theorem injOn_chart : InjOn Q.chart Q.walls.cutSpace := fun x hx y hy h =>
  congrArg Subtype.val (Q.isEmbedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)

/-- The coordinate has a continuous inverse. -/
theorem exists_inverse : ∃ g : ℂ → F, ContinuousOn g (insert 0 Q.punctures)ᶜ ∧
    (∀ ζ ∈ (insert 0 Q.punctures)ᶜ, g ζ ∈ Q.walls.cutSpace ∧ Q.chart (g ζ) = ζ) ∧
      ∀ x ∈ Q.walls.cutSpace, g (Q.chart x) = x := by
  classical
  obtain ⟨x₀, hx₀⟩ : Q.walls.cutSpace.Nonempty := by
    obtain ⟨ζ, hζ⟩ := ((Q.finite_punctures.insert 0).infinite_compl).nonempty
    obtain ⟨x, hx, -⟩ := Q.image_eq.symm.subset hζ
    exact ⟨x, hx⟩
  have : Nonempty F := ⟨x₀⟩
  have hg : ∀ ζ ∈ (insert 0 Q.punctures)ᶜ,
      Function.invFunOn Q.chart Q.walls.cutSpace ζ ∈ Q.walls.cutSpace ∧
        Q.chart (Function.invFunOn Q.chart Q.walls.cutSpace ζ) = ζ := fun ζ hζ =>
    Function.invFunOn_pos (Q.image_eq.symm.subset hζ)
  refine ⟨_, ?_, hg, fun x hx => Q.injOn_chart (hg _ ?_).1 hx (hg _ ?_).2⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun ζ : ((insert 0 Q.punctures)ᶜ : Set ℂ) =>
        (⟨_, (hg ζ ζ.2).1⟩ : Q.walls.cutSpace) := by
      rw [Q.isEmbedding.isInducing.continuous_iff]
      convert continuous_subtype_val using 1
      funext ζ
      exact (hg ζ ζ.2).2
    exact continuous_subtype_val.comp h
  all_goals exact Q.image_eq.subset (mem_image_of_mem _ hx)

/-- The special wall is the positive axis. -/
theorem mem_wall_none {x : F} :
    x ∈ Q.walls.wall none ↔ x ∈ Q.walls.cutSpace ∧ (Q.chart x).im = 0 ∧ 0 < (Q.chart x).re := by
  constructor
  · intro hx
    have hc := Q.coord_none x hx.1
    have hn := Q.nbhd_none.subset hx.1
    rw [hx.2] at hc
    refine ⟨hn.1, hc.symm, ?_⟩
    have := hn.2
    rw [← hc, abs_zero] at this
    exact (pos_iff_pos_of_mul_pos this).1 Q.slope_pos
  · rintro ⟨hx, hi, hr⟩
    have hn : x ∈ Q.walls.nbhd none :=
      Q.nbhd_none.symm.subset ⟨hx, by rw [hi, abs_zero]; exact mul_pos Q.slope_pos hr⟩
    exact ⟨hn, by rw [Q.coord_none x hn, hi]⟩

/-- The plane part off the special wall is the complement of all walls. -/
theorem mem_free_iff {x : F} :
    x ∈ Q.walls.free ↔ x ∈ Q.walls.cutSpace ∧ ¬((Q.chart x).im = 0 ∧ 0 < (Q.chart x).re) := by
  constructor
  · exact fun h => ⟨fun i => h (some i), fun h' =>
      h none (Q.mem_wall_none.2 ⟨fun i => h (some i), h'⟩)⟩
  · rintro ⟨h, h'⟩ (_ | i) hi
    · exact h' (Q.mem_wall_none.1 hi).2
    · exact h i hi

/-- **Universality.** A set killed by the crossing cocycle kills every cocycle with potentials
about the circles. -/
theorem killed_of_killed {G : Type*} [Group G] {φ : F → F → G} (hφ : IsLocalCocycle φ)
    (hk : ∀ i, ∃ k : F → G, ∀ x ∈ Q.walls.nbhd (some i), ∀ᶠ y in 𝓝 x, k x = φ x y * k y)
    {S : Set F} (h : Killed Q.walls.cocycle S) : Killed φ S := by
  classical
  obtain ⟨g, hg, hgm, hgl⟩ := Q.exists_inverse
  choose k hk using hk
  -- potentials are pulled back from the plane
  have hpull : ∀ {u : ℂ → G} {A : Set F}, A ⊆ Q.walls.cutSpace →
      (∀ x ∈ A, ∀ᶠ b in 𝓝 (Q.chart x), u (Q.chart x) = φ (g (Q.chart x)) (g b) * u b) →
      ∀ x ∈ A, ∀ᶠ y in 𝓝 x, u (Q.chart x) = φ x y * u (Q.chart y) := fun {u A} hA hu x hx => by
    filter_upwards [(Q.continuousAt_chart (hA hx)).eventually (hu x hx),
      Q.walls.isOpen_cutSpace.mem_nhds (hA hx)] with y hy hyc
    rwa [hgl x (hA hx), hgl y hyc] at hy
  -- on the sector
  set Sec : Set ℂ := {ζ | |ζ.im| < Q.slope * ζ.re}
  have hsec : Convex ℝ Sec := by
    intro a ha b hb s t hs ht hst
    simp only [Sec, mem_ofPred_eq, Complex.add_im, Complex.smul_im, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at ha hb ⊢
    calc |s * a.im + t * b.im| ≤ s * |a.im| + t * |b.im| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
      _ < Q.slope * (s * a.re + t * b.re) := by
          rcases eq_or_lt_of_le hs with rfl | hs'
          · obtain rfl : t = 1 := by linarith
            linarith
          · nlinarith [mul_lt_mul_of_pos_left ha hs', mul_le_mul_of_nonneg_left hb.le ht]
  have hsub : Sec ⊆ (insert 0 Q.punctures)ᶜ := fun ζ hζ => by
    rintro (rfl | hp)
    · simp [Sec] at hζ
    · exact Q.notMem_sector ζ hp hζ
  obtain ⟨us, hus⟩ := exists_potential_punctured hφ (Ω := Sec)
    (isOpen_lt Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))
    (hsec.starConvex (show (1 : ℂ) ∈ Sec by simp [Sec, Q.slope_pos])) (finite_empty (α := ℂ))
    (g := g) (hg.mono fun ζ hζ => hsub hζ.1) (r := fun _ => 1) (fun p hp => hp.elim)
    (fun p hp => hp.elim) (κ := fun _ _ => 1) (fun p hp => hp.elim)
  -- on the slit plane
  set Ω : Set ℂ := {ζ | ¬(ζ.im = 0 ∧ 0 ≤ ζ.re)}
  have hΩo : IsOpen Ω := ((isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)).isOpen_compl
  have hΩ : StarConvex ℝ (-1 : ℂ) Ω := by
    intro b hb s t hs ht hst h
    simp only [Ω, mem_ofPred_eq, Complex.add_im, Complex.smul_im, Complex.add_re, Complex.smul_re,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, smul_eq_mul, neg_zero,
      mul_zero, zero_add] at hb h
    obtain ⟨h1, h2⟩ := h
    rcases eq_or_lt_of_le ht with rfl | ht'
    · linarith
    · refine hb ⟨(mul_eq_zero.1 h1).resolve_left ht'.ne', ?_⟩
      by_contra hb'
      nlinarith [not_le.1 hb']
  have hrad : ∀ p ∈ Q.punctures, ∃ r > 0, (∃ i, ∀ ζ ∈ ball p r, ζ ≠ p →
      ∃ x ∈ Q.walls.nbhd (some i), x ∈ Q.walls.cutSpace ∧ Q.chart x = ζ) ∧
      ∀ q ∈ Q.punctures, q ≠ p → 2 * r ≤ dist p q := by
    intro p hp
    obtain ⟨r, hr, i, hi⟩ := Q.exists_nbhd p hp
    obtain ⟨s, hs, hs'⟩ := Metric.isOpen_iff.1
      (Q.finite_punctures.sdiff (t := {p})).isClosed.isOpen_compl p (fun h => h.2 rfl)
    refine ⟨min r (s / 2), lt_min hr (half_pos hs), ⟨i, fun ζ hζ =>
      hi ζ (ball_subset_ball (min_le_left _ _) hζ)⟩, fun q hq hqp => ?_⟩
    by_contra h
    exact hs' (mem_ball'.2 (by linarith [min_le_right r (s / 2), not_le.1 h])) ⟨hq, hqp⟩
  choose! r hr hri hrd using hrad
  have hkp : ∀ p ∈ Q.punctures, ∃ kp : F → G, ∀ ζ ∈ ball p (r p), ζ ≠ p →
      ∃ x ∈ Q.walls.cutSpace, Q.chart x = ζ ∧ ∀ᶠ y in 𝓝 x, kp x = φ x y * kp y := fun p hp =>
    let ⟨i, hi⟩ := hri p hp
    ⟨k i, fun ζ hζ hne => let ⟨x, hx, hxc, hxζ⟩ := hi ζ hζ hne; ⟨x, hxc, hxζ, hk i x hx⟩⟩
  choose! kp hkp using hkp
  obtain ⟨uf, huf⟩ := exists_potential_punctured hφ hΩo hΩ Q.finite_punctures (g := g)
    (hg.mono fun ζ hζ => by
      rintro (rfl | hp)
      · exact hζ.1 ⟨Complex.zero_im, le_rfl⟩
      · exact hζ.2 hp)
    (r := r) hr
    (fun p hp q hq hpq => Metric.ball_disjoint_ball (by
      linarith [hrd p hp q hq (Ne.symm hpq), hrd q hq p hp hpq, dist_comm p q]))
    (κ := fun p a => kp p (g a)) (fun p hp a ha hap => by
      obtain ⟨x, hxc, rfl, hev⟩ := hkp p hp a ha hap
      rw [hgl x hxc]
      have hm : Q.chart x ∈ (insert 0 Q.punctures)ᶜ := Q.image_eq.subset (mem_image_of_mem _ hxc)
      have := (hg.continuousAt ((Q.finite_punctures.insert 0).isClosed.isOpen_compl.mem_nhds
        hm)).tendsto
      rw [hgl x hxc] at this
      exact this.eventually hev)
  obtain ⟨ν, hν⟩ := h.exists_follows continuous_subtype_val (fun z : S => z.2)
  have he : ∀ {p : ℝ → Prop}, {x ∈ Q.walls.nbhd none | p (Q.walls.coord none x)} =
      g '' {ζ ∈ Sec | p ζ.im} := by
    intro p
    ext x
    constructor
    · rintro ⟨hx, hp⟩
      refine ⟨Q.chart x, ⟨(Q.nbhd_none.subset hx).2, ?_⟩, hgl x (Q.nbhd_none.subset hx).1⟩
      rwa [← Q.coord_none x hx]
    · rintro ⟨ζ, ⟨hζ, hp⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hgm ζ (hsub hζ)
      have hn : g ζ ∈ Q.walls.nbhd none := Q.nbhd_none.symm.subset ⟨h1, show _ < _ by rwa [h2]⟩
      exact ⟨hn, by rwa [Q.coord_none _ hn, h2]⟩
  obtain ⟨μ, hμ⟩ := Walls.exists_follows_of_follows (W := Q.walls) (φ := φ)
    (k := fun o => o.elim (us ∘ Q.chart) k) (u := uf ∘ Q.chart)
    (Option.forall.2 ⟨by
      rw [he (p := fun s => s < 0)]
      exact (hsec.inter (convex_halfSpace_im_lt 0)).isPreconnected.image g
        (hg.mono fun ζ hζ => hsub hζ.1), Q.isPreconnected_neg⟩)
    (Option.forall.2 ⟨by
      rw [he (p := fun s => 0 < s)]
      exact (hsec.inter (convex_halfSpace_im_gt 0)).isPreconnected.image g
        (hg.mono fun ζ hζ => hsub hζ.1), Q.isPreconnected_pos⟩)
    (fun x hx => hpull (A := Q.walls.free) (fun y hy => (Q.mem_free_iff.1 hy).1) (fun y hy => huf _
      ⟨fun h => (eq_or_lt_of_le h.2).elim
        (fun e => Q.image_eq.subset (mem_image_of_mem _ (Q.mem_free_iff.1 hy).1)
          (Or.inl (Complex.ext e.symm h.1)))
        (fun e => (Q.mem_free_iff.1 hy).2 ⟨h.1, e⟩),
        fun h => Q.image_eq.subset (mem_image_of_mem _ (Q.mem_free_iff.1 hy).1) (Or.inr h)⟩) x hx)
    (Option.forall.2 ⟨fun x hx => hpull (A := Q.walls.nbhd none)
      (fun y hy => (Q.nbhd_none.subset hy).1)
      (fun y hy => hus _ ⟨(Q.nbhd_none.subset hy).2, fun h => h.elim⟩) x hx, hk⟩)
    continuous_subtype_val hν
  simpa using killed_range Topology.IsEmbedding.subtypeVal hμ

/-- A compact set of the plane part which leaves zero and infinity in one piece kills the
crossing cocycle. -/
theorem killed_of_isPreconnected {S C : Set F} (hS : IsCompact S)
    (hSc : S ⊆ Q.walls.cutSpace) (hC : IsPreconnected C) (hCc : C ⊆ Q.walls.cutSpace)
    (hd : Disjoint C S) (h0 : (0 : ℂ) ∈ closure (Q.chart '' C))
    (hb : ¬Bornology.IsBounded (Q.chart '' C)) : Killed Q.walls.cocycle S := by
  have hcont : ∀ {A : Set F}, A ⊆ Q.walls.cutSpace → ContinuousOn Q.chart A := fun hA x hx =>
    (Q.continuousAt_chart (hA hx)).continuousWithinAt
  obtain ⟨L, hL, hL'⟩ := exists_log_of_isPreconnected (hS.image_of_continuousOn (hcont hSc))
    (fun ⟨x, hx, h⟩ => Q.image_eq.subset (mem_image_of_mem _ (hSc hx)) (Or.inl h))
    (hC.image _ (hcont hCc)) (disjoint_left.2 fun ζ ⟨x, hx, h⟩ ⟨y, hy, h'⟩ =>
      disjoint_left.1 hd hx (Q.injOn_chart (hCc hx) (hSc hy) (h.trans h'.symm) ▸ hy)) h0 hb
  -- the number of turns
  set N : F → ℤ := fun x => -⌊(L (Q.chart x)).im / (2 * Real.pi)⌋ with hN
  refine ⟨fun x => FreeGroup.of none ^ N x, fun x hx => ?_⟩
  have hc : ContinuousWithinAt (fun y => (L (Q.chart y)).im / (2 * Real.pi)) S x :=
    ((Complex.continuous_im.continuousAt.comp_continuousWithinAt
      ((hL (Q.chart x) (mem_image_of_mem _ hx)).comp (hcont hSc x hx)
        fun y hy => mem_image_of_mem _ hy))).div_const _
  set θ := (L (Q.chart x)).im / (2 * Real.pi) with hθ
  have hre : (Q.chart x).re = Real.exp (L (Q.chart x)).re * Real.cos (L (Q.chart x)).im ∧
      (Q.chart x).im = Real.exp (L (Q.chart x)).re * Real.sin (L (Q.chart x)).im := by
    constructor <;> conv_lhs => rw [← hL' _ (mem_image_of_mem _ hx)]
    · exact Complex.exp_re _
    · exact Complex.exp_im _
  by_cases hw : x ∈ Q.walls.wall none
  · -- on the axis
    obtain ⟨-, hi, hr⟩ := Q.mem_wall_none.1 hw
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ = k := by
      have hcos : 0 < Real.cos (L (Q.chart x)).im := by
        rw [hre.1] at hr
        exact (pos_iff_pos_of_mul_pos hr).1 (Real.exp_pos _)
      have hsin : Real.sin (L (Q.chart x)).im = 0 :=
        (mul_eq_zero.1 (hre.2.symm.trans hi)).resolve_left (Real.exp_pos _).ne'
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1
        ((Real.sin_eq_zero_iff_cos_eq.1 hsin).resolve_right fun h => by linarith)
      exact ⟨k, by rw [hθ, ← hk]; field_simp⟩
    filter_upwards [hc.eventually (Ioo_mem_nhds (show θ - 1 / 2 < θ by linarith)
      (show θ < θ + 1 / 2 by linarith)), nhdsWithin_le_nhds ((Q.walls.isOpen_nbhd none).mem_nhds
        hw.1), self_mem_nhdsWithin] with y hy hyn hyS
    set a := (L (Q.chart y)).im with ha
    have him : (Q.chart y).im = Real.exp (L (Q.chart y)).re * Real.sin a := by
      conv_lhs => rw [← hL' _ (mem_image_of_mem _ hyS)]
      exact Complex.exp_im _
    have hsy : Q.walls.side none y = if a / (2 * Real.pi) < k then 0 else 1 := by
      have hsin : Real.sin a = Real.sin (a - k * (2 * Real.pi)) := (Real.sin_sub_int_mul_two_pi _ _).symm
      have hb : |a - k * (2 * Real.pi)| < Real.pi := by
        rw [abs_lt]
        have h1 := (lt_div_iff₀ Real.two_pi_pos).1 hy.1
        have h2 := (div_lt_iff₀ Real.two_pi_pos).1 hy.2
        rw [hk] at h1 h2
        constructor <;> nlinarith
      unfold Walls.side
      simp only [Q.coord_none y hyn, him, mul_neg_iff, Real.exp_pos, true_and,
        (Real.exp_pos _).le.not_gt, false_and, or_false, hsin, div_lt_iff₀ Real.two_pi_pos]
      by_cases hneg : a < k * (2 * Real.pi)
      · rw [if_pos hneg, if_pos (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
          (by linarith [abs_lt.1 hb]))]
      · rw [if_neg hneg, if_neg (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_lt.1 hb])))]
    have hsx : Q.walls.side none x = 1 := by simp [Walls.side, hw.2]
    rw [Q.walls.cocycle_eq hw.1 hyn, ← zpow_add, hsy, hsx]
    congr 1
    simp only [hN, ← hθ, hk, Int.floor_intCast]
    rw [hk] at hy
    split_ifs with hlt
    · rw [Int.floor_eq_iff.2 (show ((k - 1 : ℤ) : ℝ) ≤ a / (2 * Real.pi) ∧
        a / (2 * Real.pi) < (k - 1 : ℤ) + 1 by push_cast; constructor <;> linarith [hy.1])]
      ring
    · rw [Int.floor_eq_iff.2 (show (k : ℝ) ≤ a / (2 * Real.pi) ∧ a / (2 * Real.pi) < k + 1 by
        constructor <;> linarith [hy.2])]
      ring
  · -- off the axis
    have hfree : ∀ o, x ∉ Q.walls.wall o := Option.forall.2 ⟨hw, hSc hx⟩
    have hne : (⌊θ⌋ : ℝ) < θ := lt_of_le_of_ne (Int.floor_le θ) fun e => by
      have ha : (L (Q.chart x)).im = ⌊θ⌋ * (2 * Real.pi) := by
        rw [e, hθ]; field_simp
      refine hw (Q.mem_wall_none.2 ⟨hSc hx, ?_, ?_⟩)
      · rw [hre.2, ha]
        rw [← zero_add ((⌊θ⌋ : ℝ) * (2 * Real.pi)), Real.sin_add_int_mul_two_pi, Real.sin_zero, mul_zero]
      · rw [hre.1, ha, Real.cos_int_mul_two_pi, mul_one]
        exact Real.exp_pos _
    filter_upwards [hc.eventually (Ioo_mem_nhds hne (Int.lt_floor_add_one θ)),
      nhdsWithin_le_nhds (Q.walls.eventually_cocycle_eq_one hfree)] with y hy h1
    rw [h1, one_mul]
    simp only [hN, ← hθ]
    rw [Int.floor_eq_iff.2 (show (⌊θ⌋ : ℝ) ≤ (L (Q.chart y)).im / (2 * Real.pi) ∧
      (L (Q.chart y)).im / (2 * Real.pi) < ⌊θ⌋ + 1 from ⟨hy.1.le, hy.2⟩)]

/-- A compact set of the plane part which kills the level leaves zero and infinity in one
piece. -/
theorem exists_isPreconnected_of_killed {S : Set F} (hS : IsCompact S)
    (hSc : S ⊆ Q.walls.cutSpace) (h : Killed (fun a b => wallLevel (Q.walls.cocycle a b)) S) :
    ∃ C, IsPreconnected C ∧ C ⊆ Q.walls.cutSpace ∧ Disjoint C S ∧
      (0 : ℂ) ∈ closure (Q.chart '' C) ∧ ¬Bornology.IsBounded (Q.chart '' C) := by
  classical
  obtain ⟨g, hg, hgm, hgl⟩ := Q.exists_inverse
  obtain ⟨u, hu⟩ := h
  set m : F → ℤ := fun x => -(u x).toAdd
  set B : ℂ → ℂ := fun ζ => (starRingEnd ℂ) (Complex.log (-(starRingEnd ℂ) ζ)) + Real.pi * Complex.I
  set L : ℂ → ℂ := fun ζ => B ζ + m (g ζ) * (2 * Real.pi * Complex.I)
  have hexp : ∀ ζ, ζ ≠ 0 → Complex.exp (B ζ) = ζ := fun ζ hζ => by
    rw [Complex.exp_add, Complex.exp_conj, Complex.exp_log (by simpa using hζ),
      Complex.exp_pi_mul_I]
    simp
  have hm0 : ∀ x ∈ S, Q.chart x ≠ 0 := fun x hx e =>
    Q.image_eq.subset (mem_image_of_mem _ (hSc hx)) (Or.inl e)
  have hK : IsCompact (Q.chart '' S) := hS.image_of_continuousOn fun x hx =>
    (Q.continuousAt_chart (hSc hx)).continuousWithinAt
  have hLexp : ∀ ζ ∈ Q.chart '' S, Complex.exp (L ζ) = ζ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Complex.exp_add, hexp _ (hm0 x hx), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hLc : ContinuousOn L (Q.chart '' S) := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : Q.chart x ∈ (insert 0 Q.punctures)ᶜ :=
      Q.image_eq.subset (mem_image_of_mem _ (hSc hx))
    have hback : Tendsto g (𝓝[Q.chart '' S] Q.chart x) (𝓝[S] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall ?_⟩
      · have := (hg.continuousAt
          ((Q.finite_punctures.insert 0).isClosed.isOpen_compl.mem_nhds hmem)).tendsto
        rw [hgl x (hSc hx)] at this
        exact this.mono_left nhdsWithin_le_nhds
      · rintro _ ⟨y, hy, rfl⟩
        rwa [hgl y (hSc hy)]
    have hBc : ¬((Q.chart x).im = 0 ∧ 0 < (Q.chart x).re) → ContinuousAt B (Q.chart x) := by
      intro hn
      refine ((Complex.continuous_conj.continuousAt.comp
        ((Complex.continuous_conj.neg.continuousAt).clog ?_))).add continuousAt_const
      rw [Complex.mem_slitPlane_iff]
      simp only [Pi.neg_apply, Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im,
        neg_neg, Left.neg_pos_iff]
      by_contra hh
      push Not at hh
      exact hn ⟨hh.2, lt_of_le_of_ne hh.1 fun e => hm0 x hx (Complex.ext e.symm hh.2)⟩
    by_cases hw : x ∈ Q.walls.wall none
    · obtain ⟨-, hi, hr⟩ := Q.mem_wall_none.1 hw
      have hev : ∀ᶠ ζ in 𝓝[Q.chart '' S] Q.chart x,
          L ζ = Complex.log ζ + m x * (2 * Real.pi * Complex.I) := by
        filter_upwards [hback.eventually ((hu x hx).and (nhdsWithin_le_nhds
          ((Q.walls.isOpen_nbhd none).mem_nhds hw.1))), self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr)]
          with ζ hζ hζS hζre
        obtain ⟨y, hy, rfl⟩ := hζS
        rw [hgl y (hSc hy)] at hζ
        obtain ⟨hval, hyn⟩ := hζ
        rw [Q.walls.cocycle_eq hw.1 hyn, map_zpow, show wallLevel (FreeGroup.of (none : Option ι)) =
          Multiplicative.ofAdd 1 by simp [wallLevel]] at hval
        have hval' : (u x).toAdd = (Q.walls.side none y - 1) + (u y).toAdd := by
          have := congrArg Multiplicative.toAdd hval
          simpa [Walls.side, hw.2] using this
        simp only [L, hgl y (hSc hy), m, hval', Walls.side, Q.coord_none y hyn]
        refine Complex.ext ?_ ?_
        · split_ifs <;> simp [B, Complex.log_re]
        · simp only [B, Complex.add_im, Complex.conj_im, Complex.log_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, Complex.intCast_re,
            Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
          have hneg : (-(starRingEnd ℂ) (Q.chart y)).re < 0 := by simpa using hζre
          by_cases hlt : (Q.chart y).im < 0
          · rw [if_pos hlt, Complex.arg_of_re_neg_of_im_neg hneg (by simpa using hlt),
              Complex.arg_of_re_nonneg hζre.le]
            simp [norm_neg, neg_div, Real.arcsin_neg]
            ring
          · rw [if_neg hlt, Complex.arg_of_re_neg_of_im_nonneg hneg (by simpa using not_lt.1 hlt),
              Complex.arg_of_re_nonneg hζre.le]
            simp [norm_neg, neg_div, Real.arcsin_neg]
      have hx' : L (Q.chart x) = Complex.log (Q.chart x) + m x * (2 * Real.pi * Complex.I) :=
        hev.self_of_nhdsWithin (mem_image_of_mem _ hx)
      exact (((continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl hr))).add
        continuousAt_const).continuousWithinAt).congr_of_eventuallyEq hev hx'
    · have hev : ∀ᶠ ζ in 𝓝[Q.chart '' S] Q.chart x, m (g ζ) = m x := by
        filter_upwards [hback.eventually ((hu x hx).and (nhdsWithin_le_nhds
          (Q.walls.eventually_cocycle_eq_one (Option.forall.2 ⟨hw, hSc hx⟩))))] with ζ hζ
        obtain ⟨h, h1⟩ := hζ
        rw [h1, map_one, one_mul] at h
        simp [m, h]
      refine ((hBc fun h => hw (Q.mem_wall_none.2 ⟨hSc hx, h⟩)).add
        continuousAt_const).continuousWithinAt.congr_of_eventuallyEq
          (hev.mono fun ζ h => ?_) ?_ (f := fun ζ => B ζ + m x * (2 * Real.pi * Complex.I))
      · simp only [L, h]
      · simp only [L, hgl x (hSc hx)]
  obtain ⟨C, hC, hCd, hC0, hCb⟩ :=
    exists_isPreconnected_of_log hK hLc hLexp (Q.finite_punctures.insert 0)
  have hCsub : C ⊆ (insert 0 Q.punctures)ᶜ := fun ζ hζ h => disjoint_left.1 hCd hζ (Or.inr h)
  have himg : Q.chart '' (g '' C) = C := by
    rw [image_image, (image_congr fun ζ hζ => (hgm ζ (hCsub hζ)).2 : _ = id '' C), image_id]
  refine ⟨g '' C, hC.image g (hg.mono hCsub), image_subset_iff.2 fun ζ hζ => (hgm ζ (hCsub hζ)).1,
    disjoint_left.2 fun x hx hxS => ?_, himg.symm ▸ hC0, himg.symm ▸ hCb⟩
  exact disjoint_left.1 hCd (himg.subset (mem_image_of_mem _ hx))
    (Or.inl (mem_image_of_mem _ hxS))

end PlanarCut

end FloerAnalysis

end
