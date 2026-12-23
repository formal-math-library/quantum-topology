/-
Cuts across a disc which meet a net once at most, along a concentric arc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Collapse
import Canon.Lemmas.DefectTQFT.FRS.Net.MarkMove
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Annulus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cuts at a mark

A radius of a disc which misses a first net and meets a second in one point at most, where that is
the concentric circle, is bent twice by small amounts: near an inner circle off a point given
there, and near the crossing off finitely many given points.  The second net stays connected when a
short arc around the new crossing is taken out.

## Main definitions

* `DefectTQFT.Net.Disc.sector W d a η`: the open sectors around the points of the disc.

## Main results

* `DefectTQFT.Net.isPreconnected_sdiff_Ioo`, `DefectTQFT.Net.isPreconnected_sdiff_singleton`:
  arcs taken out of connected sets.
* `DefectTQFT.Net.Disc.exists_markCut`: the bent cut.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

section Arcs

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {H : Set Y} {γ : ℝ → Y} {p q : ℝ}
  (hγ : ContinuousOn γ (Icc p q)) (hinj : InjOn γ (Icc p q)) (hH : γ '' Icc p q ⊆ H)
include hγ hinj hH

/-- **An arc is taken out.** A set which stays connected without a point inside an arc, open in
it, stays connected without the open arc. -/
theorem isPreconnected_sdiff_Ioo (hcl : IsClosed (H \ γ '' Ioo p q)) {m : ℝ} (hm : m ∈ Ioo p q)
    (hconn : _root_.IsPreconnected (H \ {γ m})) :
    _root_.IsPreconnected (H \ γ '' Ioo p q) := by
  classical
  rw [isPreconnected_closed_iff]
  intro u v hu hv hsub hne₁ hne₂
  by_contra hcon
  set C := H \ γ '' Ioo p q with hC
  have hend : ∀ e ∈ Icc p q, e ∉ Ioo p q → γ e ∈ C := fun e he hne =>
    ⟨hH (mem_image_of_mem γ he), fun ⟨e', he', h⟩ =>
      hne (hinj (Ioo_subset_Icc_self he') he h ▸ he')⟩
  have hpq : p ≤ q := (hm.1.trans hm.2).le
  have hp := hend p (left_mem_Icc.2 hpq) fun h => h.1.false
  have hq := hend q (right_mem_Icc.2 hpq) fun h => h.2.false
  have hexcl : ∀ x ∈ C, x ∈ u → x ∉ v := fun x hx h h' => hcon ⟨x, hx, h, h'⟩
  -- each half of the arc goes to the side of its end
  set L := γ '' Icc p m with hL
  set R := γ '' Icc m q with hR
  set u' := C ∩ u ∪ ((if γ p ∈ u then L else ∅) ∪ if γ q ∈ u then R else ∅) with hu'
  set v' := C ∩ v ∪ ((if γ p ∈ u then ∅ else L) ∪ if γ q ∈ u then ∅ else R) with hv'
  have hLc : IsClosed L := (isCompact_Icc.image_of_continuousOn
    (hγ.mono (Icc_subset_Icc_right hm.2.le))).isClosed
  have hRc : IsClosed R := (isCompact_Icc.image_of_continuousOn
    (hγ.mono (Icc_subset_Icc_left hm.1.le))).isClosed
  have hu'c : IsClosed u' := by
    refine (hcl.inter hu).union (IsClosed.union ?_ ?_) <;> split_ifs <;>
      first | exact hLc | exact hRc | exact isClosed_empty
  have hv'c : IsClosed v' := by
    refine (hcl.inter hv).union (IsClosed.union ?_ ?_) <;> split_ifs <;>
      first | exact hLc | exact hRc | exact isClosed_empty
  have hLC : ∀ x ∈ L, x ∈ C → x = γ p := by
    rintro _ ⟨e, he, rfl⟩ hx
    rcases eq_or_lt_of_le he.1 with h | h
    · rw [h]
    · exact absurd (mem_image_of_mem γ (show e ∈ Ioo p q from ⟨h, he.2.trans_lt hm.2⟩)) hx.2
  have hRC : ∀ x ∈ R, x ∈ C → x = γ q := by
    rintro _ ⟨e, he, rfl⟩ hx
    rcases eq_or_lt_of_le he.2 with h | h
    · rw [h]
    · exact absurd (mem_image_of_mem γ (show e ∈ Ioo p q from ⟨hm.1.trans_le he.1, h⟩)) hx.2
  have hLR : ∀ x ∈ L, x ∈ R → x = γ m := by
    rintro _ ⟨e, he, rfl⟩ ⟨e', he', h⟩
    obtain rfl : e' = e := hinj ⟨hm.1.le.trans he'.1, he'.2⟩ ⟨he.1, he.2.trans hm.2.le⟩ h
    rw [le_antisymm he.2 he'.1]
  have hpv : γ p ∈ u ∨ γ p ∈ v := hsub hp
  have hqv : γ q ∈ u ∨ γ q ∈ v := hsub hq
  have hmem : ∀ x, (x ∈ u' → (x ∈ C ∧ x ∈ u) ∨ (x ∈ L ∧ γ p ∈ u) ∨ (x ∈ R ∧ γ q ∈ u)) ∧
      (x ∈ v' → (x ∈ C ∧ x ∈ v) ∨ (x ∈ L ∧ γ p ∉ u) ∨ (x ∈ R ∧ γ q ∉ u)) := fun x => by
    constructor <;> rintro (h | h | h) <;> first | exact Or.inl h | skip
    all_goals
      split_ifs at h with hc
      all_goals first
        | exact Or.inr (Or.inl ⟨h, hc⟩)
        | exact Or.inr (Or.inr ⟨h, hc⟩)
        | exact absurd h (notMem_empty x)
  have hsame : ∀ x, x ∈ u' → x ∈ v' → x = γ m := by
    intro x h1 h2
    rcases (hmem x).1 h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases (hmem x).2 h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact absurd h2' (hexcl x h1 h1')
    · exact absurd (hLC x h2 h1 ▸ h1') h2'
    · exact absurd (hRC x h2 h1 ▸ h1') h2'
    · exact absurd h2' (hexcl x h2 (hLC x h1 h2 ▸ h1'))
    · exact absurd h1' h2'
    · exact hLR x h1 h2
    · exact absurd h2' (hexcl x h2 (hRC x h1 h2 ▸ h1'))
    · exact hLR x h2 h1
    · exact absurd h1' h2'
  have hmC : γ m ∉ C := fun h => h.2 (mem_image_of_mem γ hm)
  have hcover : H \ {γ m} ⊆ u' ∪ v' := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact (hsub hxC).imp (fun h => Or.inl ⟨hxC, h⟩) fun h => Or.inl ⟨hxC, h⟩
    · obtain ⟨e, he, rfl⟩ : x ∈ γ '' Ioo p q := by_contra fun h => hxC ⟨hx.1, h⟩
      rcases le_total e m with h | h
      · have heL : γ e ∈ L := mem_image_of_mem γ ⟨he.1.le, h⟩
        by_cases hpu : γ p ∈ u
        · exact Or.inl (Or.inr (Or.inl (by rwa [if_pos hpu])))
        · exact Or.inr (Or.inr (Or.inl (by rwa [if_neg hpu])))
      · have heR : γ e ∈ R := mem_image_of_mem γ ⟨h, he.2.le⟩
        by_cases hqu : γ q ∈ u
        · exact Or.inl (Or.inr (Or.inr (by rwa [if_pos hqu])))
        · exact Or.inr (Or.inr (Or.inr (by rwa [if_neg hqu])))
  have hlift : ∀ {x}, x ∈ C → x ∈ H \ {γ m} := fun {x} hx => ⟨hx.1, fun h => hmC (h ▸ hx)⟩
  obtain ⟨x₁, hx₁, h₁⟩ := hne₁
  obtain ⟨x₂, hx₂, h₂⟩ := hne₂
  obtain ⟨z, hz, h1, h2⟩ := isPreconnected_closed_iff.1 hconn u' v' hu'c hv'c hcover
    ⟨x₁, hlift hx₁, Or.inl ⟨hx₁, h₁⟩⟩ ⟨x₂, hlift hx₂, Or.inl ⟨hx₂, h₂⟩⟩
  exact hz.2 (hsame z h1 h2)

omit [T2Space Y] in
/-- **A smaller arc is taken out.** -/
theorem isPreconnected_sdiff_Ioo_mono (hconn : _root_.IsPreconnected (H \ γ '' Ioo p q))
    {p' q' : ℝ} (hp : p ≤ p') (hpq : p' ≤ q') (hq : q' ≤ q) :
    _root_.IsPreconnected (H \ γ '' Ioo p' q') := by
  have hle : p ≤ q := hp.trans (hpq.trans hq)
  have hend : ∀ e ∈ Icc p q, e ∉ Ioo p q → γ e ∈ H \ γ '' Ioo p q := fun e he hne =>
    ⟨hH (mem_image_of_mem γ he), fun ⟨e', he', h⟩ =>
      hne (hinj (Ioo_subset_Icc_self he') he h ▸ he')⟩
  have hL := isPreconnected_Icc.image γ (hγ.mono (Icc_subset_Icc_right (hpq.trans hq) :
    Icc p p' ⊆ Icc p q))
  have hR := isPreconnected_Icc.image γ (hγ.mono (Icc_subset_Icc_left (hp.trans hpq) :
    Icc q' q ⊆ Icc p q))
  have key : H \ γ '' Ioo p' q' = (H \ γ '' Ioo p q ∪ γ '' Icc p p') ∪ γ '' Icc q' q := by
    ext x
    constructor
    · rintro ⟨hxH, hx⟩
      by_cases h : x ∈ γ '' Ioo p q
      · obtain ⟨e, he, rfl⟩ := h
        rcases le_or_gt e p' with h' | h'
        · exact Or.inl (Or.inr (mem_image_of_mem γ ⟨he.1.le, h'⟩))
        · refine Or.inr (mem_image_of_mem γ ⟨not_lt.1 fun h'' => hx ?_, he.2.le⟩)
          exact mem_image_of_mem γ ⟨h', h''⟩
      · exact Or.inl (Or.inl ⟨hxH, h⟩)
    · rintro ((h | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
      · exact ⟨h.1, fun h' => h.2 (image_mono (Ioo_subset_Ioo hp hq) h')⟩
      · refine ⟨hH (mem_image_of_mem γ ⟨he.1, he.2.trans (hpq.trans hq)⟩), ?_⟩
        rintro ⟨e', he', h⟩
        have := hinj ⟨hp.trans he'.1.le, he'.2.le.trans hq⟩
          ⟨he.1, he.2.trans (hpq.trans hq)⟩ h
        linarith [he'.1, he.2]
      · refine ⟨hH (mem_image_of_mem γ ⟨(hp.trans hpq).trans he.1, he.2⟩), ?_⟩
        rintro ⟨e', he', h⟩
        have := hinj ⟨hp.trans he'.1.le, he'.2.le.trans hq⟩
          ⟨(hp.trans hpq).trans he.1, he.2⟩ h
        linarith [he'.2, he.1]
  rw [key]
  refine (hconn.union (γ p) ?_ (mem_image_of_mem γ (left_mem_Icc.2 hp)) hL).union (γ q) ?_
    (mem_image_of_mem γ (right_mem_Icc.2 hq)) hR
  · exact hend p (left_mem_Icc.2 hle) fun h => h.1.false
  · exact Or.inl (hend q (right_mem_Icc.2 hle) fun h => h.2.false)

omit [T2Space Y] in
/-- **A point is taken out** of an arc without which the set is connected. -/
theorem isPreconnected_sdiff_singleton (hconn : _root_.IsPreconnected (H \ γ '' Ioo p q))
    {m : ℝ} (hm : m ∈ Ioo p q) : _root_.IsPreconnected (H \ {γ m}) := by
  have hpq : p ≤ q := (hm.1.trans hm.2).le
  have hend : ∀ e ∈ Icc p q, e ∉ Ioo p q → γ e ∈ H \ γ '' Ioo p q := fun e he hne =>
    ⟨hH (mem_image_of_mem γ he), fun ⟨e', he', h⟩ =>
      hne (hinj (Ioo_subset_Icc_self he') he h ▸ he')⟩
  have hL := isPreconnected_Ico.image γ (hγ.mono (fun e he => ⟨he.1, (he.2.trans hm.2).le⟩ :
    Ico p m ⊆ Icc p q))
  have hR := isPreconnected_Ioc.image γ (hγ.mono (fun e he => ⟨(hm.1.trans he.1).le, he.2⟩ :
    Ioc m q ⊆ Icc p q))
  have key : H \ {γ m} = (H \ γ '' Ioo p q ∪ γ '' Ico p m) ∪ γ '' Ioc m q := by
    ext x
    constructor
    · rintro ⟨hxH, hx⟩
      by_cases h : x ∈ γ '' Ioo p q
      · obtain ⟨e, he, rfl⟩ := h
        rcases lt_trichotomy e m with h' | h' | h'
        · exact Or.inl (Or.inr (mem_image_of_mem γ ⟨he.1.le, h'⟩))
        · exact absurd (congrArg γ h') hx
        · exact Or.inr (mem_image_of_mem γ ⟨h', he.2.le⟩)
      · exact Or.inl (Or.inl ⟨hxH, h⟩)
    · rintro ((h | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
      · exact ⟨h.1, fun h' => h.2 (mem_singleton_iff.1 h' ▸ mem_image_of_mem γ hm)⟩
      · exact ⟨hH (mem_image_of_mem γ ⟨he.1, (he.2.trans hm.2).le⟩), fun h =>
          he.2.ne (hinj ⟨he.1, (he.2.trans hm.2).le⟩ (Ioo_subset_Icc_self hm) h)⟩
      · exact ⟨hH (mem_image_of_mem γ ⟨(hm.1.trans he.1).le, he.2⟩), fun h =>
          he.1.ne' (hinj ⟨(hm.1.trans he.1).le, he.2⟩ (Ioo_subset_Icc_self hm) h)⟩
  rw [key]
  refine (hconn.union (γ p) ?_
    (mem_image_of_mem γ (show p ∈ Ico p m from ⟨le_rfl, hm.1⟩)) hL).union (γ q) ?_
    (mem_image_of_mem γ (show q ∈ Ioc m q from ⟨hm.2, le_rfl⟩)) hR
  · exact hend p (left_mem_Icc.2 hpq) fun h => h.1.false
  · exact Or.inl (hend q (right_mem_Icc.2 hpq) fun h => h.2.false)

end Arcs

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The inner product of two unit vectors. -/
theorem inner_dir_eq_cos_sub (α β : ℝ) : ⟪dir α, dir β⟫ = Real.cos (α - β) := by
  simp [dir, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  ring

/-- The open sector of the disc around its point of polar coordinates `d`, `a`. -/
def Disc.sector (W : Disc X) (d a η : ℝ) : Set X :=
  {y ∈ W.openPart | |dist (W.coord y) W.centre - d| < η ∧
    dist (W.coord y) W.centre * Real.cos η < ⟪W.coord y - W.centre, dir a⟫}

namespace Disc

variable {W : Disc X} (hoff : W.radius < W.centre 0)
include hoff

/-- The point of polar coordinates in the disc and its coordinates. -/
theorem polar_point {ρ : ℝ} (hρ : ρ ∈ Icc 0 W.radius) (α : ℝ) :
    W.coord.symm (polar W.centre ρ α) ∈ W.carrier ∧
      W.coord (W.coord.symm (polar W.centre ρ α)) = polar W.centre ρ α := by
  have h := FRS.polar_mem_disc (W := W) (r := 0) hoff le_rfl le_rfl hρ α
  refine ⟨?_, W.coord.right_inv (W.mem_target h.1 h.2)⟩
  rw [W.carrier_eq_image]
  exact mem_image_of_mem _ h

/-- A polar point off the centre is on its radius. -/
theorem polar_mem_radial {ρ : ℝ} (hρ : ρ ∈ Ioc 0 W.radius) (α : ℝ) :
    W.coord.symm (polar W.centre ρ α) ∈ W.radial α :=
  mem_preimage.2 ⟨ρ, hρ.1, (polar_point hoff (Ioc_subset_Icc_self hρ) α).2.symm⟩

/-- Along a circle the point depends continuously on the angle. -/
theorem continuous_circlePoint {d : ℝ} (hd : d ∈ Icc 0 W.radius) :
    Continuous fun α => W.coord.symm (polar W.centre d α) :=
  W.continuousOn_coord_symm.comp_continuous (by fun_prop)
    fun α => FRS.polar_mem_disc (W := W) (r := 0) hoff le_rfl le_rfl hd α

/-- The points of a sector in polar coordinates. -/
theorem mem_sector_iff {d a η : ℝ} (hη : η ∈ Ioc 0 Real.pi) (hηd : η ≤ d) {y : X} :
    y ∈ W.sector d a η ↔ ∃ ρ α, ρ ∈ Ioo 0 W.radius ∧ |ρ - d| < η ∧ |α - a| < η ∧
      W.coord.symm (polar W.centre ρ α) = y := by
  constructor
  · rintro ⟨hy, hd, hc⟩
    set ρ := dist (W.coord y) W.centre with hρdef
    have hρ0 : 0 < ρ := by linarith [(abs_lt.1 hd).1]
    have hρR : ρ < W.radius := mem_ball.1 hy.2
    obtain ⟨α₀, hα₀⟩ := exists_polar_eq W.centre (W.coord y)
    have hcos : ⟪W.coord y - W.centre, dir a⟫ = ρ * Real.cos (α₀ - a) := by
      rw [← hα₀, ← hρdef, polar, add_sub_cancel_left, real_inner_smul_left, inner_dir_eq_cos_sub]
    set α := toIocMod Real.two_pi_pos (a - Real.pi) α₀ with hαdef
    have hα := toIocMod_mem_Ioc Real.two_pi_pos (a - Real.pi) α₀
    rw [← hαdef] at hα
    obtain ⟨k, hk⟩ : ∃ k : ℤ, α₀ = α + k * (2 * Real.pi) :=
      ⟨toIocDiv Real.two_pi_pos (a - Real.pi) α₀, by
        rw [hαdef, ← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]⟩
    have hdir : polar W.centre ρ α = W.coord y := by
      rw [← hα₀, ← hρdef, polar, polar, dir_eq_dir_iff.2 ⟨k, hk⟩]
    refine ⟨ρ, α, ⟨hρ0, hρR⟩, hd, ?_, ?_⟩
    · have hlt : Real.cos η < Real.cos |α - a| := by
        rw [Real.cos_abs]
        have h1 : Real.cos η < Real.cos (α₀ - a) := by
          rw [hcos] at hc
          exact lt_of_mul_lt_mul_left hc hρ0.le
        rwa [show α₀ - a = α - a + k * (2 * Real.pi) by linarith,
          Real.cos_add_int_mul_two_pi] at h1
      refine (Real.strictAntiOn_cos.lt_iff_gt ⟨hη.1.le, hη.2⟩ ⟨abs_nonneg _, ?_⟩).1 hlt
      rw [abs_le]
      constructor <;> linarith [hα.1, hα.2]
    · rw [hdir]
      exact W.coord.left_inv (by rw [W.coord_source]; exact hy.1)
  · rintro ⟨ρ, α, hρ, hd, hα, rfl⟩
    obtain ⟨hc, he⟩ := polar_point hoff (Ioo_subset_Icc_self hρ) α
    have hdist : dist (W.coord (W.coord.symm (polar W.centre ρ α))) W.centre = ρ := by
      rw [he, dist_polar, abs_of_pos hρ.1]
    refine ⟨⟨hc.1, mem_ball.2 (hdist.trans_lt hρ.2)⟩, by rwa [hdist], ?_⟩
    have hcos := inner_dir_eq_cos_sub α a
    rw [hdist, he, polar, add_sub_cancel_left, real_inner_smul_left, hcos, ← Real.cos_abs (α - a)]
    exact mul_lt_mul_of_pos_left
      (Real.strictAntiOn_cos ⟨abs_nonneg _, hα.le.trans hη.2⟩ ⟨hη.1.le, hη.2⟩ hα) hρ.1

omit hoff in
/-- Sectors are open. -/
theorem isOpen_sector (W : Disc X) (d a η : ℝ) : IsOpen (W.sector d a η) := by
  have hc : ContinuousOn W.coord W.openPart :=
    W.continuousOn_coord.mono W.openPart_subset_carrier
  refine (fun h => h) (hc.isOpen_inter_preimage W.isOpen_openPart (t := {z : Plane |
    |dist z W.centre - d| < η ∧ dist z W.centre * Real.cos η < ⟪z - W.centre, dir a⟫}) ?_)
  exact (isOpen_lt (f := fun z : Plane => |dist z W.centre - d|) (by fun_prop)
      continuous_const).inter (isOpen_lt (f := fun z : Plane => dist z W.centre * Real.cos η)
        (g := fun z : Plane => ⟪z - W.centre, dir a⟫) (by fun_prop) (by fun_prop))

/-- Small sectors lie in any neighbourhood of their point. -/
theorem eventually_sector_subset {d : ℝ} (hd : d ∈ Ioo 0 W.radius) (a : ℝ) {U : Set X}
    (hU : U ∈ 𝓝 (W.coord.symm (polar W.centre d a))) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), W.sector d a η ⊆ U := by
  have hco : ContinuousOn (fun z : ℝ × ℝ => W.coord.symm (polar W.centre z.1 z.2))
      (Icc 0 W.radius ×ˢ univ) := by
    refine ContinuousOn.comp (f := fun z : ℝ × ℝ => polar W.centre z.1 z.2)
      W.continuousOn_coord_symm ?_ fun z hz => ?_
    · exact (Continuous.continuousOn (by fun_prop))
    · exact FRS.polar_mem_disc (W := W) (r := 0) hoff le_rfl le_rfl hz.1 z.2
  have hc := hco (d, a) ⟨Ioo_subset_Icc_self hd, mem_univ a⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc.preimage_mem_nhdsWithin hU)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε (lt_min Real.pi_pos hd.1))] with η hη y hy
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hη.2
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
  obtain ⟨ρ, α, hρ, hρd, hα, rfl⟩ := (mem_sector_iff hoff ⟨hη.1, h2.le⟩ h3.le).1 hy
  exact hball (a := (ρ, α)) ⟨by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hρd.trans h1, hα.trans h1⟩, Ioo_subset_Icc_self hρ, mem_univ _⟩

/-- Around a radius missing a closed set nearby angles miss it. -/
theorem eventually_polar_notMem {S : Set X} (hS : IsClosed S) {a b τ : ℝ} (ha : 0 < a)
    (hb : b < W.radius)
    (h : ∀ ρ ∈ Icc a b, W.coord.symm (polar W.centre ρ τ) ∉ S) :
    ∀ᶠ α in 𝓝 τ, ∀ ρ ∈ Icc a b, W.coord.symm (polar W.centre ρ α) ∉ S := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun ρ hρ => ?_
  have hsub : Icc a b ⊆ Icc 0 W.radius := Icc_subset_Icc ha.le hb.le
  have hco : ContinuousOn (fun z : ℝ × ℝ => W.coord.symm (polar W.centre z.2 z.1))
      (univ ×ˢ Icc 0 W.radius) := by
    refine ContinuousOn.comp (f := fun z : ℝ × ℝ => polar W.centre z.2 z.1)
      W.continuousOn_coord_symm ?_ fun z hz => ?_
    · exact (Continuous.continuousOn (by fun_prop))
    · exact FRS.polar_mem_disc (W := W) (r := 0) hoff le_rfl le_rfl hz.2 z.1
  have hc := hco (τ, ρ) ⟨mem_univ τ, hsub hρ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hc.preimage_mem_nhdsWithin (hS.isOpen_compl.mem_nhds (h ρ hρ)))
  have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (τ, ρ), z.2 ∈ Icc 0 W.radius :=
    (continuous_snd.tendsto (τ, ρ)).eventually
      (Icc_mem_nhds (ha.trans_le hρ.1) (hρ.2.trans_lt hb))
  filter_upwards [Metric.ball_mem_nhds (τ, ρ) hε, h2] with z hz hz2
  exact hball ⟨hz, mem_univ _, hz2⟩

/-- The circle points at nearby angles are distinct. -/
theorem injOn_circlePoint {d : ℝ} (hd : d ∈ Ioc 0 W.radius) {p q : ℝ} (hpq : q - p < 2 * Real.pi) :
    InjOn (fun α => W.coord.symm (polar W.centre d α)) (Icc p q) := by
  intro x hx y hy e
  have e' := congrArg W.coord e
  rw [(polar_point hoff (Ioc_subset_Icc_self hd) x).2,
    (polar_point hoff (Ioc_subset_Icc_self hd) y).2] at e'
  obtain ⟨k, hk⟩ := dir_eq_dir_iff.1
    (smul_right_injective Plane hd.1.ne' (add_left_cancel e'))
  have hpi := Real.pi_pos
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  · simpa using hk.symm
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- **The bent cut.** -/
theorem exists_markCut [T2Space X] {G G' T : Set X} (hG : IsClosed (G ∩ W.carrier))
    (hG' : IsClosed (G' ∩ W.carrier)) {τ r₀ rU : ℝ} (hr₀ : 0 < r₀) (hrU : r₀ < rU)
    (hR : rU < W.radius) (hmiss : Disjoint (G ∩ W.carrier) (W.radial τ))
    (hsing : (G' ∩ W.carrier ∩ W.radial τ).Subsingleton)
    (hdist : ∀ x ∈ G' ∩ W.carrier ∩ W.radial τ, rU < dist (W.coord x) W.centre ∧
      dist (W.coord x) W.centre < W.radius ∧
      ∀ᶠ y in 𝓝 x, y ∈ G' ↔ dist (W.coord y) W.centre = dist (W.coord x) W.centre)
    (hconn : _root_.IsPreconnected ((G' \ W.radial τ) ∩ W.carrier))
    (hexit : (T ∩ (W.shrink r₀ hr₀ (hrU.trans hR).le).rim).Subsingleton)
    {Q : Set X} (hQ : Q.Finite) :
    ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧
      (∀ ρ ∈ Ioc 0 W.radius, W.coord.symm (polar W.centre ρ (t ρ)) ∉ G) ∧
      W.coord.symm (polar W.centre r₀ (t r₀)) ∉ T ∧
      ((∀ ρ ∈ Ioc 0 W.radius, W.coord.symm (polar W.centre ρ (t ρ)) ∉ G') ∨
        ∃ d ∈ Ioo rU W.radius,
          W.coord.symm (polar W.centre d (t d)) ∉ Q ∧
          (∀ ρ ∈ Ioc 0 W.radius, W.coord.symm (polar W.centre ρ (t ρ)) ∈ G' → ρ = d) ∧
          (∀ᶠ y in 𝓝 (W.coord.symm (polar W.centre d (t d))),
            y ∈ G' ↔ dist (W.coord y) W.centre = d) ∧
          ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 ∧
            G' ∩ W.carrier ∩ W.sector d (t d) η =
              (fun α => W.coord.symm (polar W.centre d α)) '' Ioo (t d - η) (t d + η) ∧
            _root_.IsPreconnected ((G' ∩ W.carrier) \ W.sector d (t d) η)) := by
  classical
  set pt : ℝ → ℝ → X := fun ρ α => W.coord.symm (polar W.centre ρ α) with hpt
  have hS : IsClosed (G ∩ W.carrier ∪ G' ∩ W.carrier) := hG.union hG'
  have hptG : ∀ ρ ∈ Ioc 0 W.radius, pt ρ τ ∉ G ∩ W.carrier := fun ρ hρ h =>
    disjoint_left.1 hmiss h (polar_mem_radial hoff hρ τ)
  have hptG' : ∀ ρ ∈ Ioc 0 W.radius, pt ρ τ ∈ G' →
      pt ρ τ ∈ G' ∩ W.carrier ∩ W.radial τ ∧ dist (W.coord (pt ρ τ)) W.centre = ρ := fun ρ hρ h =>
    ⟨⟨⟨h, (polar_point hoff (Ioc_subset_Icc_self hρ) τ).1⟩, polar_mem_radial hoff hρ τ⟩, by
      rw [hpt, (polar_point hoff (Ioc_subset_Icc_self hρ) τ).2, dist_polar, abs_of_pos hρ.1]⟩
  -- near the inner circle
  have hin : ∀ ρ ∈ Icc (r₀ / 2) rU, pt ρ τ ∉ G ∩ W.carrier ∪ G' ∩ W.carrier := fun ρ hρ h => by
    have hρ' : ρ ∈ Ioc 0 W.radius := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    rcases h with h | h
    · exact hptG ρ hρ' h
    · obtain ⟨hx, e⟩ := hptG' ρ hρ' h.1
      linarith [(hdist _ hx).1, hρ.2]
  obtain ⟨η₀, hη₀, hη₀S⟩ := Metric.eventually_nhds_iff.1
    (eventually_polar_notMem hoff hS (by linarith) hR hin)
  obtain ⟨η₁, hη₁, hη₁0, hη₁π⟩ : ∃ η₁, η₁ < η₀ ∧ 0 < η₁ ∧ η₁ < 1 :=
    ⟨min η₀ 1 / 2, by linarith [min_le_left η₀ 1, lt_min hη₀ one_pos],
      half_pos (lt_min hη₀ one_pos), by linarith [min_le_right η₀ 1, lt_min hη₀ one_pos]⟩
  have hpi := Real.two_le_pi
  obtain ⟨c, hc, hcT⟩ : ∃ c, |c| ≤ η₁ ∧ pt r₀ (τ + c) ∉ T := by
    by_contra hcon
    push Not at hcon
    have hr : r₀ ∈ Ioc 0 W.radius := ⟨hr₀, (hrU.trans hR).le⟩
    have hmem : ∀ c, |c| ≤ η₁ → pt r₀ (τ + c) ∈ T ∩ (W.shrink r₀ hr₀ hr.2).rim := fun c hc => by
      obtain ⟨h1, h2⟩ := polar_point hoff (Ioc_subset_Icc_self hr) (τ + c)
      refine ⟨hcon c hc, h1.1, mem_sphere.2 ?_⟩
      show dist (W.coord (pt r₀ (τ + c))) W.centre = r₀
      rw [hpt, h2, dist_polar, abs_of_pos hr₀]
    have e := hexit (hmem 0 (by simpa using hη₁0.le)) (hmem η₁ (abs_of_pos hη₁0).le)
    have := injOn_circlePoint hoff hr (p := τ) (q := τ + η₁) (by linarith)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by simpa [hpt] using e)
    linarith
  have hrm : 0 < min (r₀ / 2) (rU - r₀) := lt_min (half_pos hr₀) (sub_pos.2 hrU)
  set β₀ : ContDiffBump (r₀ : ℝ) :=
    ⟨min (r₀ / 2) (rU - r₀) / 2, min (r₀ / 2) (rU - r₀), half_pos hrm, half_lt_self hrm⟩ with hβ₀
  have hβ₀0 : ∀ ρ, ρ ∉ Icc (r₀ / 2) rU → β₀ ρ = 0 := fun ρ hρ => by
    refine β₀.zero_of_le_dist (not_lt.1 fun h => hρ ?_)
    rw [Real.dist_eq, abs_lt] at h
    have h1 : β₀.rOut ≤ r₀ / 2 := min_le_left _ _
    have h2 : β₀.rOut ≤ rU - r₀ := min_le_right _ _
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hβ₀r : β₀ r₀ = 1 := β₀.one_of_mem_closedBall (mem_closedBall_self β₀.rIn_pos.le)
  have hsmall₀ : ∀ ρ ∈ Icc (r₀ / 2) rU, ∀ α, |α - τ| ≤ η₁ → pt ρ α ∉ G ∧ pt ρ α ∉ G' :=
    fun ρ hρ α hα => by
      have h := hη₀S (y := α) (by rw [Real.dist_eq]; exact hα.trans_lt hη₁) ρ hρ
      have hcar := (polar_point hoff (ρ := ρ) ⟨by linarith [hρ.1], by linarith [hρ.2]⟩ α).1
      exact ⟨fun h' => h (Or.inl ⟨h', hcar⟩), fun h' => h (Or.inr ⟨h', hcar⟩)⟩
  have hβc : ∀ ρ, |c * β₀ ρ| ≤ η₁ := fun ρ => by
    rw [abs_mul, abs_of_nonneg (β₀.nonneg (x := ρ))]
    exact (mul_le_of_le_one_right (abs_nonneg c) β₀.le_one).trans hc
  rcases (G' ∩ W.carrier ∩ W.radial τ).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · -- no crossing
    refine ⟨fun ρ => τ + c * β₀ ρ, contDiff_const.add (contDiff_const.mul β₀.contDiff),
      fun ρ hρ h => ?_, ?_, Or.inl fun ρ hρ h => ?_⟩
    · by_cases hm : ρ ∈ Icc (r₀ / 2) rU
      · exact (hsmall₀ ρ hm _ (by simpa using hβc ρ)).1 h
      · simp only [hβ₀0 ρ hm, mul_zero, add_zero] at h
        exact hptG ρ hρ ⟨h, (polar_point hoff (Ioc_subset_Icc_self hρ) τ).1⟩
    · simpa [hβ₀r, hpt] using hcT
    · by_cases hm : ρ ∈ Icc (r₀ / 2) rU
      · exact (hsmall₀ ρ hm _ (by simpa using hβc ρ)).2 h
      · simp only [hβ₀0 ρ hm, mul_zero, add_zero] at h
        exact (eq_empty_iff_forall_notMem.1 hempty) _ (hptG' ρ hρ h).1
  -- one crossing
  obtain ⟨hxU, hxR, harc⟩ := hdist x hx
  set d := dist (W.coord x) W.centre with hd
  have hdI : d ∈ Ioc 0 W.radius := ⟨by linarith, hxR.le⟩
  have hxpt : pt d τ = x := by
    obtain ⟨ρ, hρ, e⟩ := hx.2
    have e : polar W.centre ρ τ = W.coord x := e
    rw [show d = ρ by rw [hd, ← e, dist_polar, abs_of_pos (mem_Ioi.1 hρ)], hpt]
    show W.coord.symm (polar W.centre ρ τ) = x
    rw [e]
    exact W.coord.left_inv (by rw [W.coord_source]; exact hx.1.2.1)
  have hU : {y | (y ∈ G' ↔ dist (W.coord y) W.centre = d) ∧ y ∉ G ∩ W.carrier} ∈ 𝓝 (pt d τ) := by
    rw [hxpt]
    exact harc.and (hG.isOpen_compl.mem_nhds fun h => disjoint_left.1 hmiss h hx.2)
  obtain ⟨η, ⟨hsec, hη1⟩, hη0 : (0 : ℝ) < η, hηd, hηR⟩ :=
    (((eventually_sector_subset hoff ⟨hdI.1, hxR⟩ τ hU).and (Ioo_mem_nhdsGT one_pos)).and
      (eventually_mem_nhdsWithin.and
        (((eventually_lt_nhds (show 0 < d - rU by linarith)).filter_mono nhdsWithin_le_nhds).and
          ((eventually_lt_nhds (show 0 < W.radius - d by linarith)).filter_mono
            nhdsWithin_le_nhds)))).exists
  have hηπ : η ∈ Ioc 0 Real.pi := ⟨hη0, by linarith [hη1.2]⟩
  have hηd' : η ≤ d := by linarith [hr₀, hrU]
  have hbox : ∀ ρ α, |ρ - d| < η → |α - τ| < η →
      (pt ρ α ∈ G' ↔ ρ = d) ∧ pt ρ α ∉ G := fun ρ α h1 h2 => by
    have hρ : ρ ∈ Ioo 0 W.radius :=
      ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
    obtain ⟨h3, h4⟩ := hsec ((mem_sector_iff hoff hηπ hηd').2 ⟨ρ, α, hρ, h1, h2, rfl⟩)
    obtain ⟨hcar, he⟩ := polar_point hoff (Ioo_subset_Icc_self hρ) α
    refine ⟨?_, fun h => h4 ⟨h, hcar⟩⟩
    rw [h3, he, dist_polar, abs_of_pos hρ.1]
  obtain ⟨a, ha, haQ⟩ : ∃ a ∈ Ioo (τ - η / 2) (τ + η / 2), pt d a ∉ Q := by
    by_contra hcon
    push Not at hcon
    exact ((Ioo_infinite (by linarith : τ - η / 2 < τ + η / 2)).image
      ((injOn_circlePoint hoff hdI (by linarith [hη1.2, hη0])).mono Ioo_subset_Icc_self)).not_finite
        (hQ.subset (image_subset_iff.2 hcon))
  set β₁ : ContDiffBump (d : ℝ) := ⟨η / 4, η / 2, by linarith, by linarith⟩ with hβ₁
  have hβ₁0 : ∀ ρ, ¬ |ρ - d| < η → β₁ ρ = 0 := fun ρ hρ => by
    refine β₁.zero_of_le_dist (not_lt.1 fun h => hρ ?_)
    rw [Real.dist_eq] at h
    have : β₁.rOut = η / 2 := rfl
    linarith
  have hβ₁d : β₁ d = 1 := β₁.one_of_mem_closedBall (mem_closedBall_self β₁.rIn_pos.le)
  set t : ℝ → ℝ := fun ρ => τ + c * β₀ ρ + (a - τ) * β₁ ρ with ht
  have haτ : |a - τ| < η := abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hd0 : d ∉ Icc (r₀ / 2) rU := fun h => by linarith [h.2]
  have htd : t d = a := by simp [ht, hβ₁d, hβ₀0 d hd0]
  have hcases : ∀ ρ, (ρ ∈ Icc (r₀ / 2) rU ∧ |t ρ - τ| ≤ η₁) ∨
      (|ρ - d| < η ∧ |t ρ - τ| < η) ∨ (t ρ = τ ∧ ρ ≠ d) := fun ρ => by
    by_cases h : ρ ∈ Icc (r₀ / 2) rU
    · refine Or.inl ⟨h, ?_⟩
      have h1 : β₁ ρ = 0 := hβ₁0 ρ fun h' => by linarith [(abs_lt.1 h').1, h.2]
      simpa [ht, h1] using hβc ρ
    by_cases h' : |ρ - d| < η
    · refine Or.inr (Or.inl ⟨h', ?_⟩)
      have : |(a - τ) * β₁ ρ| ≤ |a - τ| := by
        rw [abs_mul, abs_of_nonneg (β₁.nonneg (x := ρ))]
        exact mul_le_of_le_one_right (abs_nonneg _) β₁.le_one
      simpa [ht, hβ₀0 ρ h] using this.trans_lt haτ
    · exact Or.inr (Or.inr
        ⟨by simp [ht, hβ₀0 ρ h, hβ₁0 ρ h'], fun e => h' (by simpa [e] using hη0)⟩)
  refine ⟨t, (contDiff_const.add (contDiff_const.mul β₀.contDiff)).add
    (contDiff_const.mul β₁.contDiff), fun ρ hρ h => ?_, ?_, Or.inr ⟨d, ⟨hxU, hxR⟩, by rwa [htd],
    fun ρ hρ h => ?_, ?_, ?_⟩⟩
  · rcases hcases ρ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact (hsmall₀ ρ h1 _ h2).1 h
    · exact (hbox ρ _ h1 h2).2 h
    · rw [h1] at h
      exact hptG ρ hρ ⟨h, (polar_point hoff (Ioc_subset_Icc_self hρ) τ).1⟩
  · have h1 : β₁ r₀ = 0 := hβ₁0 r₀ fun h => by linarith [(abs_lt.1 h).1]
    simpa [ht, hβ₀r, h1, hpt] using hcT
  · rcases hcases ρ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hne⟩
    · exact absurd h (hsmall₀ ρ h1 _ h2).2
    · exact (hbox ρ _ h1 h2).1.1 h
    · rw [h1] at h
      obtain ⟨hx', e⟩ := hptG' ρ hρ h
      exact absurd (by rw [hd, ← hsing hx' hx]; exact e.symm) hne
  · rw [htd]
    filter_upwards [(isOpen_sector W d τ η).mem_nhds ((mem_sector_iff hoff hηπ hηd').2
      ⟨d, a, ⟨hdI.1, hxR⟩, by simpa using hη0, haτ, rfl⟩)] with y hy using (hsec hy).1
  -- the arcs
  have hγc := continuous_circlePoint hoff (Ioc_subset_Icc_self hdI)
  have hγi := injOn_circlePoint hoff hdI (p := τ - η / 2) (q := τ + η / 2)
    (by linarith [hη1.2, hη0])
  have hsecarc : ∀ {b e : ℝ}, 0 < e → |b - τ| + e ≤ η →
      G' ∩ W.carrier ∩ W.sector d b e = pt d '' Ioo (b - e) (b + e) := fun {b e} he hbe => by
    have heπ : e ∈ Ioc 0 Real.pi := ⟨he, by linarith [abs_nonneg (b - τ), hη1.2]⟩
    have hed : e ≤ d := by linarith [abs_nonneg (b - τ)]
    ext y
    rw [mem_inter_iff, mem_sector_iff hoff heπ hed]
    constructor
    · rintro ⟨hy, ρ, α, hρ, h1, h2, rfl⟩
      have h3 : |α - τ| < η := by
        have := abs_sub_le α b τ
        linarith
      obtain rfl := (hbox ρ α (h1.trans_le (by linarith [abs_nonneg (b - τ)])) h3).1.1 hy.1
      exact ⟨α, ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩, rfl⟩
    · rintro ⟨α, hα, rfl⟩
      have h2 : |α - b| < e := abs_lt.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have h3 : |α - τ| < η := by
        have := abs_sub_le α b τ
        linarith
      exact ⟨⟨(hbox d α (by simpa using hη0) h3).1.2 rfl,
        (polar_point hoff (Ioc_subset_Icc_self hdI) α).1⟩,
        d, α, ⟨hdI.1, hxR⟩, by simpa using he, h2, rfl⟩
  set H := G' ∩ W.carrier with hH
  have hsub : pt d '' Icc (τ - η / 2) (τ + η / 2) ⊆ H := by
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨(hbox d α (by simpa using hη0)
      (abs_lt.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩)).1.2 rfl,
      (polar_point hoff (Ioc_subset_Icc_self hdI) α).1⟩
  have hdiff : ∀ {b e : ℝ}, 0 < e → |b - τ| + e ≤ η →
      H \ W.sector d b e = H \ pt d '' Ioo (b - e) (b + e) := fun he hbe => by
    rw [← hsecarc he hbe, sdiff_self_inter]
  have hbig : _root_.IsPreconnected (H \ pt d '' Ioo (τ - η / 2) (τ + η / 2)) := by
    refine isPreconnected_sdiff_Ioo hγc.continuousOn hγi hsub ?_ (m := τ)
      ⟨by linarith, by linarith⟩ ?_
    · rw [← hdiff (half_pos hη0) (by simp; linarith)]
      exact hG'.sdiff (isOpen_sector _ _ _ _)
    · have : H \ {pt d τ} = (G' \ W.radial τ) ∩ W.carrier := by
        ext y
        refine ⟨fun hy => ⟨⟨hy.1.1, fun hr => hy.2 ?_⟩, hy.1.2⟩,
          fun hy => ⟨⟨hy.1.1, hy.2⟩, fun e => hy.1.2 ?_⟩⟩
        · rw [hxpt]
          exact hsing ⟨hy.1, hr⟩ hx
        · rw [mem_singleton_iff.1 e, hxpt]
          exact hx.2
      rwa [this]
  rw [htd]
  have hgap : 0 < η / 2 - |a - τ| := by
    have := abs_lt.2 (show -(η / 2) < a - τ ∧ a - τ < η / 2 from
      ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    linarith
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hgap)] with e he
  obtain ⟨he1, he2⟩ := lt_min_iff.1 he.2
  refine ⟨he1, hsecarc he.1 (by linarith), ?_⟩
  rw [hdiff he.1 (by linarith)]
  exact isPreconnected_sdiff_Ioo_mono hγc.continuousOn hγi hsub hbig
    (by linarith [neg_abs_le (a - τ)]) (by linarith [he.1]) (by linarith [le_abs_self (a - τ)])

end Disc

end

end DefectTQFT.Net
