/-
Tubes round the oriented strands of a diagram.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.SpineFrame
import Canon.Lemmas.Knot.SumConcordance.Tube
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Canon.Lemmas.Tangle.ReverseArcs

/-!
# Tubes round the strands of a diagram

The strands of a diagram are run in their directions.  Round an arc of such a strand the framing
and the vector product with the velocity give coordinates, in which the arc is the middle line.
If these are narrow, the diagram meets them only in the arc.

## Main definitions

* `SkeinStructure.GraphBasis.orientedStrand`, `SkeinStructure.GraphBasis.orientedFraming`:
  the strands in their directions.
* `SkeinStructure.GraphBasis.IsArc`: intervals of parameters of arcs.
* `SkeinStructure.GraphBasis.framedColumn`: the column round an arc.

## Main results

* `SkeinStructure.GraphBasis.exists_arc_tube`: narrow tubes.
* `SkeinStructure.GraphBasis.shape_framedColumn`: the shape in a column round an arc.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Metric
open TangleB (revParam revParam_revParam revParam_contDiff)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-! ### Parameters -/

/-- The derivative of the parameter. -/
theorem hasDerivAt_revParam (e : Bool) (t : ℝ) :
    HasDerivAt (revParam e) (-outward e) t := by
  cases e
  · rw [show revParam false = fun t => t from funext fun t => if_neg Bool.false_ne_true]
    simpa [outward] using hasDerivAt_id' t
  · rw [show revParam true = fun t => 1 - t from funext fun t => if_pos rfl]
    simpa [outward] using (hasDerivAt_id' t).const_sub (1 : ℝ)

/-- The unit interval is kept. -/
theorem revParam_mem_Icc_iff {e : Bool} {t : ℝ} :
    revParam e t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  cases e <;>
    simp only [revParam, Bool.false_eq_true, if_false, if_true, mem_Icc, sub_nonneg,
      sub_le_self_iff, and_comm]

/-- The bases of a ribbon in the parameter of its direction. -/
theorem revParam_level (d e : Bool) : revParam (!d) (level e) = level (e == d) := by
  cases d <;> cases e <;> norm_num [revParam, level]

/-! ### Oriented strands -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {r r' : Fin D.graph.ribbons} {s s' a b : ℝ}

/-- The strand of a ribbon, run in its direction. -/
def orientedStrand (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  D.strand r (revParam (!D.graph.dir r) s)

/-- The framing along the strand run in its direction. -/
def orientedFraming (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  D.framing r (revParam (!D.graph.dir r) s)

/-- The parameters of a ribbon: all of them for an annulus. -/
def strandDomain (D : Diagram A B) (r : Fin D.graph.ribbons) : Set ℝ :=
  {s | D.graph.annular r = true ∨ s ∈ Icc (0 : ℝ) 1}

/-- `[a, b]` parametrises an embedded arc of the ribbon `r`. -/
def IsArc (D : Diagram A B) (r : Fin D.graph.ribbons) (a b : ℝ) : Prop :=
  a ≤ b ∧ if D.graph.annular r = true then b < a + 1 else 0 ≤ a ∧ b ≤ 1

/-- The oriented strand is smooth. -/
theorem contDiff_orientedStrand : ContDiff ℝ ∞ (orientedStrand D r) :=
  (D.strand_contDiff r).comp (revParam_contDiff _)

/-- The oriented framing is smooth. -/
theorem contDiff_orientedFraming : ContDiff ℝ ∞ (orientedFraming D r) :=
  (D.framing_contDiff r).comp (revParam_contDiff _)

/-- The velocity of the oriented strand. -/
theorem deriv_orientedStrand (s : ℝ) : deriv (orientedStrand D r) s =
    outward (D.graph.dir r) • deriv (D.strand r) (revParam (!D.graph.dir r) s) := by
  have h := (((D.strand_contDiff r).differentiable (by simp) _).hasDerivAt).scomp s
    (hasDerivAt_revParam (!D.graph.dir r) s)
  rw [show orientedStrand D r = D.strand r ∘ revParam (!D.graph.dir r) from rfl, h.deriv]
  cases D.graph.dir r <;> simp [outward]

/-- The oriented strand of an annulus is periodic. -/
theorem periodic_orientedStrand (hr : D.graph.annular r = true) :
    Function.Periodic (orientedStrand D r) 1 ∧ Function.Periodic (orientedFraming D r) 1 := by
  obtain ⟨h, h'⟩ := D.annular_periodic r hr
  cases hd : D.graph.dir r
  · refine ⟨fun s => ?_, fun s => ?_⟩
    · simp only [orientedStrand, revParam, hd, Bool.not_false, if_true]
      rw [show 1 - (s + 1) = 1 - s - 1 by ring, h.sub_eq]
    · simp only [orientedFraming, revParam, hd, Bool.not_false, if_true]
      rw [show 1 - (s + 1) = 1 - s - 1 by ring, h'.sub_eq]
  · refine ⟨fun s => ?_, fun s => ?_⟩
    · simpa [orientedStrand, revParam, hd] using h s
    · simpa [orientedFraming, revParam, hd] using h' s

/-- An integral step of an annulus changes nothing. -/
theorem orientedStrand_add_int {n : ℤ} (hn : D.graph.annular r = true ∨ n = 0) (s : ℝ) :
    orientedStrand D r (s + n) = orientedStrand D r s ∧
      orientedFraming D r (s + n) = orientedFraming D r s ∧
      deriv (orientedStrand D r) (s + n) = deriv (orientedStrand D r) s := by
  rcases hn with hn | rfl
  · obtain ⟨h, h'⟩ := periodic_orientedStrand hn
    have e : (fun t => orientedStrand D r (t + n)) = orientedStrand D r :=
      funext fun t => by simpa using (h.int_mul n) t
    refine ⟨congrFun e s, by simpa using (h'.int_mul n) s, ?_⟩
    rw [← deriv_comp_add_const (orientedStrand D r) (n : ℝ) s, e]
  · simp

/-- Every parameter is one of the unit interval up to an integral step. -/
theorem exists_int_mem_Icc (hs : s ∈ strandDomain D r) :
    ∃ n : ℤ, s + n ∈ Icc (0 : ℝ) 1 ∧ (D.graph.annular r = true ∨ n = 0) := by
  rcases hs with hs | hs
  · refine ⟨-⌊s⌋, ⟨?_, ?_⟩, Or.inl hs⟩ <;> push_cast <;>
      linarith [Int.floor_le s, Int.lt_floor_add_one s]
  · exact ⟨0, by simpa using hs, Or.inr rfl⟩

/-- **Points of the oriented strands determine their parameters.** -/
theorem orientedStrand_injective (hs : s ∈ strandDomain D r) (hs' : s' ∈ strandDomain D r')
    (h : orientedStrand D r s = orientedStrand D r' s') :
    r = r' ∧ ∃ n : ℤ, s' = s + n ∧ (D.graph.annular r = true ∨ n = 0) := by
  obtain ⟨m, hm, hm0⟩ := exists_int_mem_Icc hs
  obtain ⟨m', hm', hm0'⟩ := exists_int_mem_Icc hs'
  rw [← (orientedStrand_add_int hm0 s).1, ← (orientedStrand_add_int hm0' s').1] at h
  obtain ⟨rfl, h'⟩ :=
    D.strand_injective r r' _ _ (revParam_mem_Icc_iff.2 hm) (revParam_mem_Icc_iff.2 hm') h
  refine ⟨rfl, ?_⟩
  rcases h' with h' | ⟨ha, habs⟩
  · have e := congrArg (revParam (!D.graph.dir r)) h'
    rw [revParam_revParam, revParam_revParam] at e
    refine ⟨m - m', by push_cast; linarith, ?_⟩
    rcases hm0 with h0 | rfl
    · exact Or.inl h0
    · rcases hm0' with h0 | rfl
      · exact Or.inl h0
      · exact Or.inr rfl
  · suffices h : ∃ n : ℤ, s' = s + n from ⟨h.choose, h.choose_spec, Or.inl ha⟩
    rcases eq_or_eq_neg_of_abs_eq habs with e | e <;> cases hd : D.graph.dir r <;>
      simp only [revParam, hd, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true,
        if_false] at e
    · exact ⟨m - m' + 1, by push_cast; linarith⟩
    · exact ⟨m - m' - 1, by push_cast; linarith⟩
    · exact ⟨m - m' - 1, by push_cast; linarith⟩
    · exact ⟨m - m' + 1, by push_cast; linarith⟩

/-- The parameters of an arc are parameters of the ribbon. -/
theorem IsArc.mem_strandDomain (h : IsArc D r a b) (hs : s ∈ Icc a b) : s ∈ strandDomain D r := by
  by_cases hr : D.graph.annular r = true
  · exact Or.inl hr
  · have h' := h.2
    rw [if_neg hr] at h'
    obtain ⟨h0, h1⟩ := h'
    exact Or.inr ⟨h0.trans hs.1, hs.2.trans h1⟩

/-- An arc is embedded. -/
theorem IsArc.injOn (h : IsArc D r a b) : InjOn (orientedStrand D r) (Icc a b) := by
  intro s hs s' hs' e
  obtain ⟨-, n, hn, hn0⟩ :=
    orientedStrand_injective (h.mem_strandDomain hs) (h.mem_strandDomain hs') e
  rcases hn0 with hr | rfl
  · have hb := h.2
    rw [if_pos hr] at hb
    have h1 : (n : ℝ) < 1 := by linarith [hs'.2, hs.1]
    have h2 : -1 < (n : ℝ) := by linarith [hs.2, hs'.1]
    have h0 : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    rw [h0] at hn
    simpa using hn.symm
  · simpa using hn.symm

/-- The framing is nowhere tangent. -/
theorem linearIndependent_oriented (hs : s ∈ strandDomain D r) :
    LinearIndependent ℝ ![deriv (orientedStrand D r) s, orientedFraming D r s] := by
  obtain ⟨n, hn, hn0⟩ := exists_int_mem_Icc hs
  obtain ⟨-, e2, e3⟩ := orientedStrand_add_int hn0 s
  have h := D.framing_independent r _ (revParam_mem_Icc_iff.2 hn : revParam (!D.graph.dir r) _ ∈ _)
  rw [← e2, ← e3, deriv_orientedStrand]
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  rw [smul_smul] at hxy
  obtain ⟨h1, h2⟩ := h _ _ hxy
  refine ⟨(mul_eq_zero.1 h1).resolve_right ?_, h2⟩
  cases D.graph.dir r <;> norm_num [outward]

/-- A point of a strand is in the cube unless it is at a free base. -/
theorem orientedStrand_mem_openCube (hs : s ∈ strandDomain D r)
    (h : ∀ e, D.graph.IsFree (r, e) → s ≠ level (e == D.graph.dir r)) :
    orientedStrand D r s ∈ openCube := by
  obtain ⟨n, hn, hn0⟩ := exists_int_mem_Icc hs
  rw [← (orientedStrand_add_int hn0 s).1]
  refine D.strand_mem_openCube r _ (revParam_mem_Icc_iff.2 hn) fun e he e' => ?_
  rcases hn0 with hr | rfl
  · exact Bool.false_ne_true (he.1.symm.trans hr)
  · refine h e he ?_
    rw [Int.cast_zero, add_zero] at e'
    rw [← revParam_level, ← e', revParam_revParam]

/-- A point of a strand on a coupon is an attached end. -/
theorem orientedStrand_eq_plaque (hs : s ∈ strandDomain D r) {c : Fin D.graph.coupons}
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (h : orientedStrand D r s = D.plaque c q) :
    ∃ e top, (r, e) ∈ D.graph.legs c top ∧ D.graph.annular r = false ∧
      s = level (e == D.graph.dir r) := by
  obtain ⟨n, hn, hn0⟩ := exists_int_mem_Icc hs
  rw [← (orientedStrand_add_int hn0 s).1] at h
  obtain ⟨e, top, hleg, hs', -⟩ := D.strand_plaque r c _ q (revParam_mem_Icc_iff.2 hn) hq h
  have hr : D.graph.annular r = false := by
    by_contra hr
    exact D.graph.annular_not_leg r e c top (by simpa using hr) hleg
  obtain rfl : n = 0 := hn0.resolve_left (by simp [hr])
  rw [Int.cast_zero, add_zero] at hs'
  exact ⟨e, top, hleg, hr, by rw [← revParam_level, ← hs', revParam_revParam]⟩

/-- The points of the diagram. -/
theorem mem_support_iff_orientedStrand {p : ℝ × ℝ × ℝ} : p ∈ D.support ↔
    (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, orientedStrand D r s = p) ∨
      ∃ c, ∃ q ∈ unitSquare, D.plaque c q = p := by
  simp only [Diagram.support, mem_union, mem_iUnion, mem_image]
  refine or_congr (exists_congr fun r => ⟨?_, ?_⟩) Iff.rfl
  · rintro ⟨s, hs, rfl⟩
    exact ⟨revParam (!D.graph.dir r) s, revParam_mem_Icc_iff.2 hs,
      by rw [orientedStrand, revParam_revParam]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, revParam_mem_Icc_iff.2 hs, rfl⟩

/-- The points of a strand are points of the diagram. -/
theorem orientedStrand_mem_support (hs : s ∈ strandDomain D r) :
    orientedStrand D r s ∈ D.support := by
  obtain ⟨n, hn, hn0⟩ := exists_int_mem_Icc hs
  exact mem_support_iff_orientedStrand.2 (Or.inl ⟨r, _, hn, (orientedStrand_add_int hn0 s).1⟩)

/-- The shape in the oriented parameters. -/
theorem mem_shape_iff {col : Fin D.graph.ribbons → C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ shape D col ↔ z.1 ∈ openCube ∧ ∃ r, ∃ s ∈ strandDomain D r, ∃ x > (0 : ℝ),
      ∃ y > (0 : ℝ), ∃ k : ℝ, z = (orientedStrand D r s, x • deriv (orientedStrand D r) s,
        y • orientedFraming D r s + k • deriv (orientedStrand D r) s, col r) := by
  refine and_congr_right fun _ => exists_congr fun r => ?_
  have ho : outward (D.graph.dir r) * outward (D.graph.dir r) = 1 := by
    cases D.graph.dir r <;> norm_num [outward]
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, k, rfl⟩
    refine ⟨revParam (!D.graph.dir r) s, Or.inr (revParam_mem_Icc_iff.2 hs), x, hx, y, hy,
      k * outward (D.graph.dir r), ?_⟩
    rw [deriv_orientedStrand, orientedStrand, orientedFraming, revParam_revParam, smul_smul,
      smul_smul, mul_assoc k, ho, mul_one]
  · rintro ⟨s, hs, x, hx, y, hy, k, rfl⟩
    obtain ⟨n, hn, hn0⟩ := exists_int_mem_Icc hs
    obtain ⟨e1, e2, e3⟩ := orientedStrand_add_int hn0 s
    refine ⟨revParam (!D.graph.dir r) (s + n), revParam_mem_Icc_iff.2 hn, x, hx, y, hy,
      k * outward (D.graph.dir r), ?_⟩
    rw [← e1, ← e2, ← e3, deriv_orientedStrand, smul_smul, smul_smul]
    rfl

/-- The shape at a point of a strand. -/
theorem exists_eq_of_mem_shape {col : Fin D.graph.ribbons → C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ shape D col)
    (hs : s ∈ strandDomain D r) (h : z.1 = orientedStrand D r s) :
    ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ, z = (orientedStrand D r s,
      x • deriv (orientedStrand D r) s,
      y • orientedFraming D r s + k • deriv (orientedStrand D r) s, col r) := by
  obtain ⟨-, r', s', hs', x, hx, y, hy, k, rfl⟩ := mem_shape_iff.1 hz
  obtain ⟨rfl, n, rfl, hn0⟩ := orientedStrand_injective hs hs' h.symm
  obtain ⟨e1, e2, e3⟩ := orientedStrand_add_int hn0 s
  exact ⟨x, hx, y, hy, k, by rw [e1, e2, e3]⟩

/-! ### Tubes -/

/-- The tube round a framed curve. -/
def strandTube (γ ν : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  γ p.2.2 + p.1 • ν p.2.2 + p.2.1 • cross3 (deriv γ p.2.2) (ν p.2.2)

/-- The coordinates of the column in the tube. -/
def columnScale (w : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w * (p.1 - 1 / 2), w * (p.2.1 - 1 / 2), f p.2.2)

/-- The column of half width `w / 2` round an arc, with the height changed by `f`. -/
def framedColumn (γ ν : ℝ → ℝ × ℝ × ℝ) (w : ℝ) (f : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  strandTube γ ν ∘ columnScale w f

section Tube

variable {γ ν : ℝ → ℝ × ℝ × ℝ}

/-- The axis of the tube. -/
theorem strandTube_axis (γ ν : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : strandTube γ ν (0, 0, t) = γ t := by
  simp [strandTube]

/-- The tube is smooth. -/
theorem contDiff_strandTube (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (strandTube γ ν) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  unfold strandTube cross3
  fun_prop

/-- The differential of the tube on its axis. -/
theorem fderiv_strandTube_axis (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (t : ℝ)
    (v : ℝ × ℝ × ℝ) : fderiv ℝ (strandTube γ ν) (0, 0, t) v =
      v.2.2 • deriv γ t + v.1 • ν t + v.2.1 • cross3 (deriv γ t) (ν t) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hB : ContDiff ℝ ∞ fun t => cross3 (deriv γ t) (ν t) := by
    unfold cross3
    fun_prop
  have hs : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f →
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => f p.2.2) ((ContinuousLinearMap.smulRight
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (deriv f t)))
        (0, 0, t) := fun {f} hf => by
    have h := ((hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt).comp
      ((0 : ℝ), (0 : ℝ), t) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    refine h.congr_fderiv ?_
    ext <;> simp
  have h1 := ((hs hγ).add (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).smul (hs hν))).add
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).smul (hs hB))
  have h1' : HasFDerivAt (strandTube γ ν) _ (0, 0, t) := h1
  rw [h1'.fderiv]
  simp

/-- The tube keeps the orientation on its axis. -/
theorem det3_strandTube_axis_pos (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) {t : ℝ}
    (h : LinearIndependent ℝ ![deriv γ t, ν t]) :
    0 < det3 (fderiv ℝ (strandTube γ ν) (0, 0, t) (1, 0, 0))
      (fderiv ℝ (strandTube γ ν) (0, 0, t) (0, 1, 0))
      (fderiv ℝ (strandTube γ ν) (0, 0, t) (0, 0, 1)) := by
  simp only [fderiv_strandTube_axis hγ hν, zero_smul, one_smul, zero_add, add_zero]
  refine (det3_cross3_pos h).trans_eq ?_
  simp only [det3, cross3]
  ring

/-- The height in the tube where the curve is vertical and the framing horizontal. -/
theorem strandTube_height {t : ℝ} (h1 : (deriv γ t).1 = 0) (h2 : (deriv γ t).2.1 = 0)
    (h3 : (ν t).2.2 = 0) (x y : ℝ) : (strandTube γ ν (x, y, t)).2.2 = (γ t).2.2 := by
  simp [strandTube, cross3, h1, h2, h3]

variable {w : ℝ} {f : ℝ → ℝ}

/-- The coordinates of the column are smooth. -/
theorem contDiff_columnScale (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (columnScale w f) := by
  unfold columnScale
  fun_prop

/-- Their differential. -/
theorem fderiv_columnScale (hf : ContDiff ℝ ∞ f) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (columnScale w f) p v = (w * v.1, w * v.2.1, deriv f p.2.2 * v.2.2) := by
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => f p.2.2) (deriv f p.2.2 •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((hf.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h : HasFDerivAt (columnScale w f) ((w • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((w • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (deriv f p.2.2 •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    (((hasFDerivAt_fst).sub_const _).const_mul w).prodMk
      ((((hasFDerivAt_fst.comp p hasFDerivAt_snd).sub_const _).const_mul w).prodMk h3)
  simp [h.fderiv]

/-- The middle line of the column. -/
theorem columnScale_middle (w : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    columnScale w f (1 / 2, 1 / 2, t) = (0, 0, f t) := by
  simp [columnScale]

/-- The coordinates of the column are injective. -/
theorem columnScale_injective (hw : w ≠ 0) (hf : StrictMono f) :
    Function.Injective (columnScale w f) := by
  intro p q h
  simp only [columnScale, Prod.mk.injEq, mul_eq_mul_left_iff, hw, or_false, sub_left_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (hf.injective h.2.2))

/-- The closed square is carried into the narrow box. -/
theorem abs_columnScale_le (hw : 0 ≤ w) {p : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ∈ unitSquare) :
    |(columnScale w f p).1| ≤ w / 2 ∧ |(columnScale w f p).2.1| ≤ w / 2 := by
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hp
  constructor <;> simp only [columnScale, abs_le] <;> constructor <;> nlinarith

end Tube

/-- **Narrow tubes.**  Round an arc that avoids the coupons there are coordinates in a given
open set, in which the diagram is only the arc. -/
theorem exists_arc_tube (harc : IsArc D r a b) {P : Set (ℝ × ℝ × ℝ)} (hP : IsOpen P)
    (hPa : ∀ s ∈ Icc a b, ((0 : ℝ), (0 : ℝ), s) ∈ P)
    (hpl : ∀ s ∈ Icc a b, ∀ c, ∀ q ∈ unitSquare, orientedStrand D r s ≠ D.plaque c q) :
    ∃ W > (0 : ℝ), ∃ N : Set (ℝ × ℝ × ℝ), IsOpen N ∧ N ⊆ P ∧
      (∀ p : ℝ × ℝ × ℝ, |p.1| ≤ W → |p.2.1| ≤ W → p.2.2 ∈ Icc a b → p ∈ N) ∧
      InjOn (strandTube (orientedStrand D r) (orientedFraming D r)) N ∧
      (∀ p ∈ N, 0 < det3
        (fderiv ℝ (strandTube (orientedStrand D r) (orientedFraming D r)) p (1, 0, 0))
        (fderiv ℝ (strandTube (orientedStrand D r) (orientedFraming D r)) p (0, 1, 0))
        (fderiv ℝ (strandTube (orientedStrand D r) (orientedFraming D r)) p (0, 0, 1))) ∧
      ∀ p ∈ N, strandTube (orientedStrand D r) (orientedFraming D r) p ∈ D.support →
        p.1 = 0 ∧ p.2.1 = 0 := by
  classical
  set T := strandTube (orientedStrand D r) (orientedFraming D r) with hT
  have hTc : ContDiff ℝ ∞ T :=
    contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming
  set K : Set (ℝ × ℝ × ℝ) := ({0} : Set ℝ) ×ˢ (({0} : Set ℝ) ×ˢ Icc a b) with hK
  have hKc : IsCompact K := isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
  have hKval : ∀ {p : ℝ × ℝ × ℝ}, p ∈ K → p = (0, 0, p.2.2) ∧ p.2.2 ∈ Icc a b := by
    rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
    simp only [mem_singleton_iff] at hx hy
    exact ⟨by simp [hx, hy], ht⟩
  have hdet : ∀ p ∈ K, 0 < det3 (fderiv ℝ T p (1, 0, 0)) (fderiv ℝ T p (0, 1, 0))
      (fderiv ℝ T p (0, 0, 1)) := fun p hp => by
    rw [(hKval hp).1]
    exact det3_strandTube_axis_pos contDiff_orientedStrand contDiff_orientedFraming
      (linearIndependent_oriented (harc.mem_strandDomain (hKval hp).2))
  obtain ⟨r₁, hr₁, hinj, -⟩ := NormalBand.exists_pos_injOn_thickening (hTc.of_le (by simp)) hKc
    (fun p hp q hq e => by
      obtain ⟨hp', hpt⟩ := hKval hp
      obtain ⟨hq', hqt⟩ := hKval hq
      rw [hp', hq', hT, strandTube_axis, strandTube_axis] at e
      rw [hp', hq', harc.injOn hpt hqt e])
    fun p hp => injective_of_det3_pos _ (hdet p hp)
  -- the rest of the diagram
  set J : Set ℝ := ⋃ n ∈ {n : ℤ | D.graph.annular r = true ∨ n = 0},
    Ioo (a - r₁ + n) (b + r₁ + n) with hJ
  have hJo : IsOpen J := isOpen_biUnion fun n _ => isOpen_Ioo
  set rest : Set (ℝ × ℝ × ℝ) := (⋃ c, D.plaque c '' unitSquare) ∪
    ((⋃ r' ∈ {r' | r' ≠ r}, orientedStrand D r' '' Icc (0 : ℝ) 1) ∪
      orientedStrand D r '' (Icc (0 : ℝ) 1 \ J)) with hrest
  have hrestc : IsClosed rest := by
    refine (IsCompact.union ?_ (IsCompact.union ?_ ?_)).isClosed
    · exact isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff c).continuous
    · exact (Set.toFinite _).isCompact_biUnion fun r' _ =>
        isCompact_Icc.image contDiff_orientedStrand.continuous
    · exact (isCompact_Icc.diff hJo).image contDiff_orientedStrand.continuous
  have hax : ∀ s ∈ Icc a b, orientedStrand D r s ∉ rest := by
    intro s hs hmem
    rcases hmem with h | h | h
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 h
      exact hpl s hs c q hq e.symm
    · obtain ⟨r', hne, s', hs', e⟩ := mem_iUnion₂.1 h
      exact hne (orientedStrand_injective (Or.inr hs') (harc.mem_strandDomain hs) e).1
    · obtain ⟨s', ⟨hs', hnJ⟩, e⟩ := h
      obtain ⟨-, n, hn, hn0⟩ :=
        orientedStrand_injective (harc.mem_strandDomain hs) (Or.inr hs') e.symm
      exact hnJ (mem_iUnion₂.2 ⟨n, hn0, by constructor <;> linarith [hs.1, hs.2]⟩)
  set N : Set (ℝ × ℝ × ℝ) := thickening r₁ K ∩ (P ∩
    ({p | 0 < det3 (fderiv ℝ T p (1, 0, 0)) (fderiv ℝ T p (0, 1, 0)) (fderiv ℝ T p (0, 0, 1))} ∩
      T ⁻¹' restᶜ)) with hN
  have hNo : IsOpen N := by
    refine isOpen_thickening.inter (hP.inter ((isOpen_lt continuous_const ?_).inter
      (hrestc.isOpen_compl.preimage hTc.continuous)))
    have hf := hTc.continuous_fderiv (by simp)
    have hv : ∀ v : ℝ × ℝ × ℝ, Continuous fun p => fderiv ℝ T p v := fun v =>
      hf.clm_apply continuous_const
    have := hv (1, 0, 0)
    have := hv (0, 1, 0)
    have := hv (0, 0, 1)
    simp only [det3]
    fun_prop
  have hKN : K ⊆ N := fun p hp => by
    obtain ⟨hp', hpt⟩ := hKval hp
    refine ⟨self_subset_thickening hr₁ K hp, hp' ▸ hPa _ hpt, hdet p hp, ?_⟩
    rw [mem_preimage, hp', hT, strandTube_axis]
    exact hax _ hpt
  obtain ⟨r₂, hr₂, hsub⟩ := hKc.exists_thickening_subset_open hNo hKN
  refine ⟨r₂ / 2, by linarith, N, hNo, fun p hp => hp.2.1, fun p h1 h2 h3 => hsub ?_,
    hinj.mono fun p hp => hp.1, fun p hp => hp.2.2.1, fun p hp hps => ?_⟩
  · refine mem_thickening_iff.2 ⟨(0, 0, p.2.2), ⟨rfl, rfl, h3⟩, ?_⟩
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero, max_lt_iff]
    exact ⟨by linarith, by linarith, hr₂⟩
  have hnr := hp.2.2.2
  rcases mem_support_iff_orientedStrand.1 hps with ⟨r', s', hs', e⟩ | ⟨c, q, hq, e⟩
  · have hr' : r' = r := by
      by_contra hne
      exact hnr (Or.inr (Or.inl (mem_iUnion₂.2 ⟨r', hne, s', hs', e⟩)))
    subst hr'
    have hsJ : s' ∈ J := by
      by_contra hnJ
      exact hnr (Or.inr (Or.inr ⟨s', ⟨hs', hnJ⟩, e⟩))
    obtain ⟨n, hn0, hn⟩ := mem_iUnion₂.1 hsJ
    have hmem : ((0 : ℝ), (0 : ℝ), s' - n) ∈ thickening r₁ K := by
      refine mem_thickening_iff.2 ⟨(0, 0, max a (min b (s' - n))),
        ⟨rfl, rfl, le_max_left _ _, max_le harc.1 (min_le_left _ _)⟩, ?_⟩
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
      refine ⟨hr₁, hr₁, abs_lt.2 ?_⟩
      obtain ⟨h1, h2⟩ := hn
      rcases le_total (s' - n) a with ha | ha
      · rw [max_eq_left (le_trans (min_le_right _ _) ha)]
        constructor <;> linarith
      · rcases le_total b (s' - n) with hb | hb
        · rw [min_eq_left hb, max_eq_right harc.1]
          constructor <;> linarith
        · rw [min_eq_right hb, max_eq_right ha]
          constructor <;> linarith
    have key : T (0, 0, s' - n) = T p := by
      rw [hT, strandTube_axis, ← (orientedStrand_add_int hn0 (s' - n)).1, sub_add_cancel]
      exact e
    rw [← hinj hmem hp.1 key]
    exact ⟨rfl, rfl⟩
  · exact (hnr (Or.inl (mem_iUnion.2 ⟨c, q, hq, e⟩))).elim

/-- **The shape in a column round an arc.** -/
theorem shape_framedColumn {L : Set ℝ} {w : ℝ} {f : ℝ → ℝ} (hw : 0 < w) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) (hdom : ∀ t ∈ L, f t ∈ strandDomain D r)
    (hcube : ∀ t ∈ L, orientedStrand D r (f t) ∈ openCube)
    (hax : ∀ p : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ unitSquare → p.2.2 ∈ L →
      framedColumn (orientedStrand D r) (orientedFraming D r) w f p ∈ D.support →
        p.1 = 1 / 2 ∧ p.2.1 = 1 / 2) (col : Fin D.graph.ribbons → C) :
    {z ∈ shape D col | z.1 ∈ framedColumn (orientedStrand D r) (orientedFraming D r) w f ''
        {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ L}} =
      (Figure.map (framedColumn (orientedStrand D r) (orientedFraming D r) w f)
        (rowLines (.of (col r, true)) (fun a _ => a) L, ∅)).1 := by
  set Ψ := framedColumn (orientedStrand D r) (orientedFraming D r) w f with hΨ
  have hval : ∀ t, Ψ (1 / 2, 1 / 2, t) = orientedStrand D r (f t) := fun t => by
    rw [hΨ, framedColumn, Function.comp_apply, columnScale_middle, strandTube_axis]
  have hder : ∀ t (v : ℝ × ℝ × ℝ), fderiv ℝ Ψ (1 / 2, 1 / 2, t) v =
      (deriv f t * v.2.2) • deriv (orientedStrand D r) (f t) +
        (w * v.1) • orientedFraming D r (f t) +
        (w * v.2.1) • cross3 (deriv (orientedStrand D r) (f t)) (orientedFraming D r (f t)) := by
    intro t v
    rw [hΨ, framedColumn, fderiv_comp _
      ((contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming).differentiable
        (by simp) _) ((contDiff_columnScale hf).differentiable (by simp) _)]
    rw [ContinuousLinearMap.comp_apply, columnScale_middle,
      fderiv_strandTube_axis contDiff_orientedStrand contDiff_orientedFraming,
      fderiv_columnScale hf]
  ext z
  simp only [Figure.map, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hz, p, ⟨hp, hpL⟩, e⟩
    obtain ⟨hp1, hp2⟩ := hax p hp hpL (e ▸ by
      obtain ⟨-, r', s', hs', -, -, -, -, -, rfl⟩ := mem_shape_iff.1 hz
      exact orientedStrand_mem_support hs')
    rw [show p = (1 / 2, 1 / 2, p.2.2) from Prod.ext hp1 (Prod.ext hp2 rfl), hval] at e
    obtain ⟨x, hx, y, hy, k, rfl⟩ := exists_eq_of_mem_shape hz (hdom _ hpL) e.symm
    refine ⟨((1 / 2, 1 / 2, p.2.2), (0, 0, x / deriv f p.2.2),
      (y / w, 0, k / deriv f p.2.2), col r),
      mem_rowLines_of.2 ⟨p.2.2, hpL, _, div_pos hx (hf' _), _, div_pos hy hw, _, rfl⟩, ?_⟩
    simp only [hval, hder, mul_zero, zero_smul, add_zero]
    rw [mul_div_cancel₀ _ (hf' _).ne', mul_div_cancel₀ _ hw.ne',
      mul_div_cancel₀ _ (hf' _).ne', add_comm (k • _)]
  · rintro ⟨z', hz', rfl⟩
    obtain ⟨t, ht, x, hx, y, hy, k, rfl⟩ := mem_rowLines_of.1 hz'
    refine ⟨mem_shape_iff.2 ⟨(hval t).symm ▸ hcube t ht, r, f t, hdom t ht, deriv f t * x,
      mul_pos (hf' t) hx, w * y, mul_pos hw hy, deriv f t * k, ?_⟩,
      (1 / 2, 1 / 2, t), ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩, rfl⟩
    simp only [hval, hder, mul_zero, zero_smul, add_zero]
    rw [add_comm ((deriv f t * k) • _)]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A narrow column round an arc is a chart into an open set. -/
theorem isChartInto_framedColumn {O : Set (ℝ × ℝ × ℝ)} {γ ν : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (hO : IsOpen O) {N : Set (ℝ × ℝ × ℝ)}
    (hN : IsOpen N) (hinj : InjOn (strandTube γ ν) N)
    (hdet : ∀ p ∈ N, 0 < det3 (fderiv ℝ (strandTube γ ν) p (1, 0, 0))
      (fderiv ℝ (strandTube γ ν) p (0, 1, 0)) (fderiv ℝ (strandTube γ ν) p (0, 0, 1)))
    {w : ℝ} {f : ℝ → ℝ} (hw : 0 < w) (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)
    {s : Set (ℝ × ℝ × ℝ)} (hs : ∀ p ∈ s, columnScale w f p ∈ N)
    (hsO : ∀ p ∈ s, framedColumn γ ν w f p ∈ O) :
    IsChartInto O s (columnScale w f ⁻¹' (N ∩ strandTube γ ν ⁻¹' O)) (framedColumn γ ν w f) := by
  have hT := contDiff_strandTube hγ hν
  have hL : ContDiff ℝ ∞ (columnScale w f) := contDiff_columnScale hf
  refine ⟨(hN.inter (hO.preimage hT.continuous)).preimage hL.continuous,
    fun p hp => ⟨hs p hp, hsO p hp⟩, (hT.comp hL).contDiffOn,
    fun p hp q hq e => columnScale_injective hw.ne' (strictMono_of_deriv_pos hf')
      (hinj hp.1 hq.1 e), fun p hp => hp.2, fun p hp => ?_⟩
  rw [framedColumn, fderiv_comp p (hT.differentiable (by simp) _) (hL.differentiable (by simp) _)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map]
  refine mul_pos (hdet _ hp.1) ?_
  simp only [fderiv_columnScale hf, det3]
  ring_nf
  have := hf' p.2.2
  positivity

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A map that keeps the orientation is open. -/
theorem isOpen_image_of_det3_pos {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U W : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (hdet : ∀ p ∈ U,
      0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0)) (fderiv ℝ Ψ p (0, 0, 1)))
    (hW : IsOpen W) (hWU : W ⊆ U) : IsOpen (Ψ '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  have hstrict := (hΨ.contDiffAt (hU.mem_nhds (hWU hp))).hasStrictFDerivAt (by simp)
  have hsurj : (fderiv ℝ Ψ p).range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.injective_iff_surjective.1 (injective_of_det3_pos _ (hdet p (hWU hp))))
  rw [← hstrict.map_nhds_eq_of_surj hsurj]
  exact Filter.image_mem_map (hW.mem_nhds hp)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Finitely many disjoint compact sets have disjoint neighbourhoods. -/
theorem exists_pairwise_disjoint_open {ι : Type*} [Finite ι] {X : Type*} [PseudoEMetricSpace X]
    [T2Space X] {K : ι → Set X} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ N : ι → Set X, (∀ i, IsOpen (N i)) ∧ (∀ i, K i ⊆ N i) ∧
      Pairwise fun i j => Disjoint (N i) (N j) := by
  have h : Pairwise (Function.onFun Disjoint fun i => nhdsSet (K i)) := fun i j hij =>
    separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij))
  obtain ⟨N, hN, hNd⟩ := h.exists_mem_filter_basis_of_disjoint fun i => hasBasis_nhdsSet (K i)
  exact ⟨N, fun i => (hN i).1, fun i => (hN i).2, hNd⟩

end SkeinStructure.GraphBasis

end
