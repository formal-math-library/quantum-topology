/-
Charts about the small punctures of the copies of the static construction of null caps.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyColours
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Loops
import Canon.Lemmas.SimplyConnectedFour.Position.FingerMeridians

/-!
# Charts about small punctures

At a small puncture of the layout of depth `k` the sheet of one copy meets that of another in a
translate by the colour of the puncture, and nothing else of any translate comes within a unit of
the offsets.  A squeezed pair of planes about the crossing is then a chart in which the translate
is the axis `q.1 = 0`, the union lies in the plane `q.2 = 0` and holds the unit circle there,
freely homotopic to the square of the puncture.  The charts of two punctures, translates included,
are disjoint.

## Main definitions

* `DiscEmbedding.CopyRoutes.Puncture`, `punctureColour`, `punctureChart`: the small punctures,
  their colours and their charts.

## Main results

* `DiscEmbedding.CopyRoutes.punctureChart_mem_smul_support_iff`,
  `punctureChart_notMem_smul_support`, `eq_zero_of_punctureChart_mem_support`,
  `punctureChart_ne_smul_root`: the translates in a chart.
* `DiscEmbedding.CopyRoutes.punctureChart_eq_smul`: charts and their translates are disjoint.
* `DiscEmbedding.CopyRoutes.exists_puncture_homotopy`: the square slides to the unit circle;
  `exists_mem_meridianClasses`: the circles round small punctures are meridians of the charts.
-/

open Set Complex Topology
open scoped Pointwise Manifold ContDiff unitInterval

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

theorem sheetFlip_sub (b : Bool) (z w : ℂ) :
    sheetFlip b (z - w) = sheetFlip b z - sheetFlip b w := by
  cases b <;> simp [sheetFlip]

theorem squareNorm_diagPoint_sub (a b : ℝ) : squareNorm (diagPoint a - diagPoint b) = |a - b| := by
  simp [squareNorm, diagPoint]

theorem squareNorm_le_norm (z : ℂ) : squareNorm z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem squareNorm_sub_sheetFlip (b : Bool) (z w : ℂ) :
    squareNorm (z - sheetFlip b w) = squareNorm (sheetFlip b z - w) := by
  rw [← squareNorm_sheetFlip b (z - _), sheetFlip_sub, sheetFlip_sheetFlip]

/-- The square norm moves by less than the distance. -/
theorem abs_squareNorm_sub_le (v : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    |squareNorm v - a| ≤ squareNorm (v - diagPoint a) := by
  have h1 := squareNorm_sub_le v (diagPoint a) 0
  have h2 := squareNorm_sub_le (diagPoint a) v 0
  rw [squareNorm_sub_comm (diagPoint a) v] at h2
  simp only [sub_zero, squareNorm_diagPoint ha] at h1 h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {P : PlumbingList A}

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The small punctures of the layout of depth `k`: the copy punctured, the plumbing and the copy
covered. -/
abbrev Puncture : Type :=
  {t : CapIndex P k × Fin P.n × CapIndex P k //
    (R.layout k).Small t.1 (P.site t.2.1) t.2.2}

/-- A copy is told by its cap and its offset. -/
theorem eq_of_capOffset_eq {i i' : CapIndex P k}
    (hc : i.1.cap = i'.1.cap) (ha : capOffset k i.1 = capOffset k i'.1) : i = i' := by
  obtain ⟨i, hi, hd⟩ := i
  obtain ⟨i', hi', hd'⟩ := i'
  refine Subtype.ext ?_
  dsimp only at hc ha ⊢
  rcases i with ⟨c, j⟩ | ⟨i, e⟩ | ⟨i, e, j⟩ <;>
    rcases i' with ⟨c', j'⟩ | ⟨i', e'⟩ | ⟨i', e', j'⟩ <;>
    obtain ⟨-, hm, hf⟩ := copyValue_injective (unit_pos k) ha
  · cases hc; rfl
  · exact absurd hm.symm (moveNum_ne_zero k ⟨(i', e'), hi'.1, hd', hi'.2.1, hi'.2.2⟩)
  · exact absurd hm.symm (moveNum_ne_zero k ⟨(i', e'), hi'.1, hd', hi'.2.1, hi'.2.2⟩)
  · exact absurd hm (moveNum_ne_zero k ⟨(i, e), hi.1, hd, hi.2.1, hi.2.2⟩)
  · cases congrArg Subtype.val (moveNum_inj k (m := ⟨(i, e), hi.1, hd, hi.2.1, hi.2.2⟩)
      (m' := ⟨(i', e'), hi'.1, hd', hi'.2.1, hi'.2.2⟩) hm)
    rfl
  · exact absurd hf (by decide)
  · exact absurd hm (moveNum_ne_zero k ⟨(i, e), hi.1, hd, hi.2.1, hi.2.2⟩)
  · exact absurd hf (by decide)
  · cases congrArg Subtype.val (moveNum_inj k (m := ⟨(i, e), hi.1, hd, hi.2.1, hi.2.2⟩)
      (m' := ⟨(i', e'), hi'.1, hd', hi'.2.1, hi'.2.2⟩) hm)
    cases hc
    rfl

/-- Offsets of copies and radii of holes are multiples of the unit: two closer than it are equal. -/
theorem eq_of_abs_sub_lt_unit {a b : ℝ} (ha : ∃ n : ℕ, a = unit P k * n)
    (hb : ∃ n : ℕ, b = unit P k * n) (h : |a - b| < unit P k) : a = b := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨n', rfl⟩ := hb
  have hu := unit_pos (P := P) k
  rw [← mul_sub, abs_mul, abs_of_pos hu, mul_lt_iff_lt_one_right hu] at h
  have h' : |(n : ℤ) - n'| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  rw [show n = n' by omega]

/-- An offset is a multiple of the unit. -/
theorem exists_nat_capOffset (i : CapIndex P k) : ∃ n : ℕ, capOffset k i.1 = unit P k * n := by
  obtain ⟨n, f, h⟩ := exists_capOffset_eq k i
  exact ⟨_, h⟩

/-- A point within half a unit of two offsets makes them equal. -/
theorem capOffset_eq_of_near {i i' : CapIndex P k} {w : ℂ}
    (h : squareNorm (w - diagPoint (capOffset k i.1)) < unit P k / 2)
    (h' : squareNorm (w - diagPoint (capOffset k i'.1)) < unit P k / 2) :
    capOffset k i.1 = capOffset k i'.1 := by
  refine eq_of_abs_sub_lt_unit k (exists_nat_capOffset k i) (exists_nat_capOffset k i') ?_
  have h2 := squareNorm_sub_le (diagPoint (capOffset k i.1)) w (diagPoint (capOffset k i'.1))
  rw [squareNorm_diagPoint_sub, squareNorm_sub_comm _ w] at h2
  linarith

/-- A small puncture at a listed plumbing, read off the labels. -/
theorem small_iff {i j : CapIndex P k} {e : Fin P.n} :
    (R.layout k).Small i (P.site e) j ↔ i.1.depth = k ∧ P.fromCap e = i.1.cap ∧
      P.toCap e = j.1.cap ∧ j.1.time / 6 < P.covered e (i.1.time / 6) ∧
      j.1.pos ≠ i.1.pos * P.colour e := by
  refine ⟨fun ⟨hd, e', he, h⟩ => ?_, fun h => ⟨h.1, e, rfl, h.2⟩⟩
  obtain rfl := P.site_inj he
  exact ⟨hd, h⟩

include R in
omit [Finite A.ι] [∀ c, Finite (A.J c)] in
/-- Two boxes in one cap do not overlap. -/
theorem eq_of_fromCap_eq {e e' : Fin P.n} (h : P.fromCap e' = P.fromCap e) {z : ℂ}
    (hz : squareNorm (z - (P.site e).2.1) < A.δ) (hz' : squareNorm (z - (P.site e').2.1) < A.δ) :
    e' = e := by
  by_contra hne
  have h1 := R.sep _ _ h hne
  have h2 := squareNorm_sub_le (P.site e').2.1 z (P.site e).2.1
  rw [squareNorm_sub_comm (P.site e').2.1 z] at h2
  linarith

/-- A point of a box is kept by a copy when it is outside its hole and its punctures there. -/
theorem mem_sheetDomain_box {i : CapIndex P k} {e : Fin P.n} (hfrom : P.fromCap e = i.1.cap)
    {u : ℂ} (hu : squareNorm u + (R.layout k).ε ≤ A.δ)
    (hmove : ∀ m : MoveIndex P k, m.1 = (i.1, e) → (R.layout k).r m ≤ squareNorm u)
    (hsmall : ∀ l, (R.layout k).Small i (P.site e) l →
      (R.layout k).ε ≤ squareNorm (u - sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k l.1)))) :
    (P.site e).2.1 + u ∈ (R.layout k).sheetDomain i := by
  set x₀ := (P.site e).2.1
  have hε := (R.isValid_layout k).ε_pos
  have hx₀ : ‖x₀‖ + 2 * A.δ < 1 - A.δ := A.pairs_norm _ _ _ _ _ _ (P.site_mem e)
  have hfar : ∀ {e'}, P.fromCap e' = P.fromCap e → e' ≠ e →
      2 * A.δ - squareNorm u ≤ squareNorm (x₀ + u - (P.site e').2.1) := fun {e'} h hne => by
    have h1 := R.sep _ _ h hne
    have h2 := squareNorm_sub_le (P.site e').2.1 (x₀ + u) x₀
    rw [squareNorm_sub_comm (P.site e').2.1 (x₀ + u), add_sub_cancel_left] at h2
    linarith
  refine ⟨?_, fun m hm => ?_, fun s l hs => ?_⟩
  · have := ((R.isValid_layout k).capVal_mem i).2
    linarith [norm_add_le x₀ u, norm_le_two_mul_squareNorm u]
  · have hi : m.1.1 = i.1 := congrArg Subtype.val hm
    by_cases he : m.1.2 = e
    · rw [show (R.layout k).site m = P.site e from congrArg P.site he, add_sub_cancel_left]
      exact hmove m (Prod.ext hi he)
    · have h := hfar (by rw [hfrom, ← hi]; exact m.2.2.2.1) he
      obtain ⟨-, h1, h2, h3, -⟩ := (R.isValid_layout k).move_mem m
      exact le_trans (by linarith) h
  · obtain ⟨hd, e', rfl, hf, hrest⟩ := hs
    by_cases he : e' = e
    · subst he
      rw [add_sub_cancel_left]
      exact hsmall l ((R.small_iff k).2 ⟨hd, hf, hrest⟩)
    · have h1 := hfar (hf.trans hfrom.symm) he
      have h2 := squareNorm_sub_le (x₀ + u - (P.site e').2.1)
        (sheetFlip (P.site e').2.2.2.2.2 (diagPoint (capOffset k l.1))) 0
      have hl := (R.isValid_layout k).capVal_mem l
      rw [sub_zero, sub_zero, squareNorm_sheetFlip,
        squareNorm_diagPoint (show 0 ≤ capOffset k l.1 from hl.1.le)] at h2
      have := hl.2
      change capOffset k l.1 < A.δ at this
      change (R.layout k).ε ≤ squareNorm (x₀ + u - (P.site e').2.1 -
        sheetFlip (P.site e').2.2.2.2.2 (diagPoint (capOffset k l.1)))
      linarith

include R in
/-- Near a crossing the coordinates stay in the box, off the collar. -/
theorem squareNorm_lt_of_near {i j : CapIndex P k} {e : Fin P.n} {u v : ℂ}
    (hu : squareNorm (u - sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k j.1))) < unit P k)
    (hv : squareNorm (v - diagPoint (capOffset k i.1)) < unit P k) :
    squareNorm u < A.δ ∧ squareNorm v < A.δ ∧ ‖(P.site e).2.1 + u‖ < 1 - A.δ := by
  have hi := (R.isValid_layout k).capVal_mem i
  have hj := (R.isValid_layout k).capVal_mem j
  have h1 := squareNorm_sub_le u (sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k j.1))) 0
  rw [sub_zero, sub_zero, squareNorm_sheetFlip,
    squareNorm_diagPoint (show 0 ≤ capOffset k j.1 from hj.1.le)] at h1
  have h2 := squareNorm_sub_le v (diagPoint (capOffset k i.1)) 0
  rw [sub_zero, sub_zero, squareNorm_diagPoint (show 0 ≤ capOffset k i.1 from hi.1.le)] at h2
  have h3 := A.pairs_norm _ _ _ _ _ _ (P.site_mem e)
  have := R.capOffset_add_le k i
  have := R.capOffset_add_le k j
  exact ⟨by linarith, by linarith,
    by linarith [norm_add_le (P.site e).2.1 u, norm_le_two_mul_squareNorm u]⟩

section Box

variable {R k} {i j : CapIndex P k} {e : Fin P.n} (h : (R.layout k).Small i (P.site e) j)
  {u v : ℂ}
include h

/-- **What meets the box of a small puncture near its crossing**: the copy punctured, and in the
translate by the colour the copy covered. -/
theorem eq_of_mem_smul_support
    (hu : squareNorm (u - sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k j.1))) < unit P k)
    (hv : squareNorm (v - diagPoint (capOffset k i.1)) < unit P k) {x : G}
    (hp : i.1.pos • A.φ₂ i.1.cap ((P.site e).2.1 + u, v) ∈ x • (R.layout k).support) :
    x = 1 ∧ v = diagPoint (capOffset k i.1) ∨ x = i.1.pos * P.colour e * j.1.pos⁻¹ ∧
      u = sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k j.1)) := by
  obtain ⟨hu', hv', hn⟩ := R.squareNorm_lt_of_near k hu hv
  obtain ⟨-, hfrom, hto, -⟩ := (R.small_iff k).1 h
  have hL := R.isValid_layout k
  have hδ := A.δ_pos
  have hai := (hL.capVal_mem i).1
  have haj := (hL.capVal_mem j).1
  set x₀ := (P.site e).2.1
  obtain ⟨p, hp, hxp⟩ := hp
  have key : ∀ (g : G) (q : E), g • q = p →
      A.φ₂ i.1.cap (x₀ + u, v) = (i.1.pos⁻¹ * x * g) • q := fun g q hq => by
    rw [mul_smul, mul_smul, hq, show x • p = _ from hxp, inv_smul_smul]
  simp only [CopyLayout.support, mem_union, mem_iUnion, mem_image] at hp
  rcases hp with (⟨g, c, w, hw, hgw⟩ | ⟨g, c, w, hw, hgw⟩) | ⟨g, w, hw, hgw⟩
  · obtain ⟨hw₁, hw₂⟩ := CopyLayout.squareNorm_lt_of_mem_capChartPart hL hw
    rcases A.eq_cap_cap _ i.1.cap c _ w (by linarith) hv' hw₁ hw₂ (key g _ hgw) with
      ⟨h1, hc, rfl⟩ | ⟨x', y', b', hs, hnear, heq⟩ | ⟨-, -, z, -, t, -, -, hz, -⟩
    · have hx : x * g = i.1.pos := by
        rw [mul_assoc, inv_mul_eq_one] at h1
        exact h1.symm
      rcases hw with ⟨i', hg, hc', -, hv''⟩ | ⟨m, -, -, -, -, hv''⟩
      · have ha : capOffset k i.1 = capOffset k i'.1 := by
          refine eq_of_abs_sub_lt_unit k (exists_nat_capOffset k i) (exists_nat_capOffset k i')
            (lt_of_eq_of_lt ?_ hv)
          rw [show v = diagPoint ((R.layout k).capVal i') from hv'', abs_sub_comm]
          exact (squareNorm_diagPoint_sub _ _).symm
        have hpos := hL.cap_cap i i' ha
        rw [← hg, ← hpos] at hx
        exact Or.inl ⟨mul_eq_right.1 hx, hv''.trans (congrArg diagPoint ha.symm)⟩
      · refine absurd (eq_of_abs_sub_lt_unit k (exists_nat_capOffset k i) (b := (R.layout k).r m)
          ⟨_, rfl⟩ ?_) ((hL.ne_of_kind m).2.2.1 i)
        rw [abs_sub_comm, ← show squareNorm v = (R.layout k).r m from hv'']
        exact (abs_squareNorm_sub_le v hai.le).trans_lt hv
    · obtain ⟨e', he'⟩ := P.surj _ hs
      obtain rfl : e' = e := R.eq_of_fromCap_eq
        ((congrArg Prod.fst he').trans hfrom.symm) (z := x₀ + u)
        (by rwa [add_sub_cancel_left]) (by rw [he']; exact hnear)
      have hy : (P.site e').2.2.2.2.1 = i.1.pos⁻¹ * x * g := by rw [he']
      have hx' : x₀ = x' := by simp only [x₀, he']
      have hb' : (P.site e').2.2.2.2.2 = b' := by rw [he']
      have hck : P.toCap e' = c := by simp only [PlumbingList.toCap, he']
      have hw2 : w.2 = sheetFlip (P.site e').2.2.2.2.2 u := by
        have h2 := congrArg Prod.snd heq
        simp only [plumbSwap] at h2
        rw [hb', h2, ← hx', add_sub_cancel_left]
      have hu2 : squareNorm (w.2 - diagPoint (capOffset k j.1)) < unit P k := by
        rwa [hw2, ← sheetFlip_sheetFlip (P.site e').2.2.2.2.2 (diagPoint (capOffset k j.1)),
          ← sheetFlip_sub, squareNorm_sheetFlip]
      rcases hw with ⟨j', hg, -, -, hv''⟩ | ⟨m, -, -, -, -, hv''⟩
      · have ha : capOffset k j.1 = capOffset k j'.1 := by
          refine eq_of_abs_sub_lt_unit k (exists_nat_capOffset k j) (exists_nat_capOffset k j')
            (lt_of_eq_of_lt ?_ hu2)
          rw [show w.2 = diagPoint ((R.layout k).capVal j') from hv'', abs_sub_comm]
          exact (squareNorm_diagPoint_sub _ _).symm
        refine Or.inr ⟨?_, ?_⟩
        · rw [PlumbingList.colour, hy, show j.1.pos = g from (hL.cap_cap j j' ha).trans hg]
          group
        · rw [← sheetFlip_sheetFlip (P.site e').2.2.2.2.2 u, ← hw2, ha,
            show w.2 = _ from hv'']
          rfl
      · refine absurd (eq_of_abs_sub_lt_unit k (exists_nat_capOffset k j) (b := (R.layout k).r m)
          ⟨_, rfl⟩ ?_) ((hL.ne_of_kind m).2.2.1 j)
        rw [abs_sub_comm, ← show squareNorm w.2 = (R.layout k).r m from hv'']
        exact (abs_squareNorm_sub_le w.2 haj.le).trans_lt hu2
    · rw [show x₀ + u = _ from hz, norm_collarPoint _ zero_le_one] at hn
      linarith
  · have hw₂ := CopyLayout.squareNorm_lt_of_mem_childChartPart hL hw
    obtain ⟨-, -, z, -, -, h₀, -, hz, -⟩ :=
      A.eq_cap_child _ i.1.cap c _ w (by linarith) hv' hw₂ (key g _ hgw)
    have hρ : (sideFlip i.1.cap.2.2 w.2).re < A.δ := ((le_abs_self _).trans_eq
      (abs_sideFlip_re _ _)).trans_lt (lt_of_le_of_lt (le_max_left _ _) hw₂)
    rw [show x₀ + u = _ from hz, norm_collarPoint _ (by linarith)] at hn
    linarith
  · exact absurd (key g _ hgw) (A.eq_cap_root _ i.1.cap _ w (by linarith) hv'
      (CopyLayout.squareNorm_lt_of_mem_rootChartPart hL hw))

/-- Near the crossing the copy punctured keeps the points outside the square of the puncture. -/
theorem punctured_mem_support
    (hu : squareNorm (u - sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k j.1))) <
      2 * (R.layout k).ε)
    (hu' : (R.layout k).ε ≤
      squareNorm (u - sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k j.1)))) :
    i.1.pos • A.φ₂ i.1.cap ((P.site e).2.1 + u, diagPoint (capOffset k i.1)) ∈
      (R.layout k).support := by
  obtain ⟨hd, hfrom, hto, -⟩ := (R.small_iff k).1 h
  have hε : (R.layout k).ε = unit P k / 4 := rfl
  set u₀ := sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k j.1))
  have h1 := squareNorm_sub_le u u₀ 0
  rw [sub_zero, sub_zero, squareNorm_sheetFlip, squareNorm_diagPoint
    (show 0 ≤ capOffset k j.1 from ((R.isValid_layout k).capVal_mem j).1.le)] at h1
  have := R.capOffset_add_le k j
  refine R.capPoint_mem k i (R.mem_sheetDomain_box k hfrom (by linarith) (fun m hm => ?_)
    fun l hl => ?_)
  · have := m.2.2.1
    rw [hm, hd] at this
    exact absurd this (lt_irrefl _)
  · by_cases hlj : capOffset k l.1 = capOffset k j.1
    · rwa [hlj]
    · have h2 : unit P k ≤ |capOffset k l.1 - capOffset k j.1| := not_lt.1 fun h' =>
        hlj (eq_of_abs_sub_lt_unit k (exists_nat_capOffset k l) (exists_nat_capOffset k j) h')
      have h3 := squareNorm_sub_le (sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k l.1))) u u₀
      rw [← sheetFlip_sub, squareNorm_sheetFlip, squareNorm_diagPoint_sub,
        squareNorm_sub_comm (sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k l.1))) u] at h3
      linarith

/-- Near the crossing the copy covered, translated by the colour, keeps all points. -/
theorem covered_mem_smul_support
    (hv : squareNorm (v - diagPoint (capOffset k i.1)) < 2 * (R.layout k).ε) :
    i.1.pos • A.φ₂ i.1.cap
        ((P.site e).2.1 + sheetFlip (P.site e).2.2.2.2.2 (diagPoint (capOffset k j.1)), v) ∈
      (i.1.pos * P.colour e * j.1.pos⁻¹) • (R.layout k).support := by
  obtain ⟨hd, hfrom, hto, hcov, hne⟩ := (R.small_iff k).1 h
  have hε : (R.layout k).ε = unit P k / 4 := rfl
  have hrev : P.fromCap (P.rev e) = j.1.cap := by
    rw [PlumbingList.fromCap, P.site_rev]; exact hto
  have hrto : P.toCap (P.rev e) = i.1.cap := by
    rw [PlumbingList.toCap, P.site_rev]; exact hfrom
  have hnot : ¬i.1.time / 6 < P.covered (P.rev e) (j.1.time / 6) :=
    (P.lt_covered_iff e _ _).1 hcov
  have hyy : (P.site (P.rev e)).2.1 = (P.site e).2.2.2.1 := by rw [P.site_rev]; rfl
  have hbb : (P.site (P.rev e)).2.2.2.2.2 = (P.site e).2.2.2.2.2 := by rw [P.site_rev]; rfl
  set b := (P.site e).2.2.2.2.2
  have hai := ((R.isValid_layout k).capVal_mem i).1
  change 0 < capOffset k i.1 at hai
  have hvi := abs_sub_le_iff.1 ((abs_squareNorm_sub_le v hai.le).trans hv.le)
  have := R.capOffset_add_le k i
  have hmem : (P.site e).2.2.2.1 + sheetFlip b v ∈ (R.layout k).sheetDomain j := by
    rw [← hyy]
    refine R.mem_sheetDomain_box k hrev (by rw [squareNorm_sheetFlip]; linarith) (fun m hm => ?_)
      fun l hl => ?_
    · have hm1 : m.1.1 = j.1 := congrArg Prod.fst hm
      have hm2 : m.1.2 = P.rev e := congrArg Prod.snd hm
      have hle : offset P k (moveSlot m.1) m.1 0 ≤ capOffset k i.1 := not_lt.1 fun hlt => hnot (by
        have := (capOffset_lt_iff k i m.2.2.2.2 (by rw [hm2]; exact hrto) 0).1 hlt
        rwa [hm1, hm2] at this)
      have hne' := (R.isValid_layout k).ne_of_kind m |>.2.2.1 i
      change capOffset k i.1 ≠ offset P k (moveSlot m.1) m.1 0 at hne'
      have hgap : unit P k ≤ capOffset k i.1 - offset P k (moveSlot m.1) m.1 0 := by
        by_contra hlt
        refine hne' (eq_of_abs_sub_lt_unit k (exists_nat_capOffset k i) ⟨_, rfl⟩ ?_)
        rw [abs_of_nonneg (by linarith)]
        exact not_le.1 hlt
      rw [squareNorm_sheetFlip]
      show offset P k (moveSlot m.1) m.1 0 ≤ _
      linarith [hvi.2]
    · rw [hbb, ← sheetFlip_sub, squareNorm_sheetFlip]
      have hl' := (R.small_iff k).1 hl
      have hne' : capOffset k l.1 ≠ capOffset k i.1 := fun ha => hnot (by
        obtain rfl := eq_of_capOffset_eq k (hl'.2.2.1.symm.trans hrto) ha
        exact hl'.2.2.2.1)
      have h2 : unit P k ≤ |capOffset k l.1 - capOffset k i.1| := not_lt.1 fun h' =>
        hne' (eq_of_abs_sub_lt_unit k (exists_nat_capOffset k l) (exists_nat_capOffset k i) h')
      have h3 := squareNorm_sub_le (diagPoint (capOffset k l.1)) v (diagPoint (capOffset k i.1))
      rw [squareNorm_diagPoint_sub, squareNorm_sub_comm (diagPoint (capOffset k l.1)) v] at h3
      linarith
  refine ⟨_, R.capPoint_mem k j hmem, ?_⟩
  have hs := P.site_mem e
  rw [show (P.site e) = (i.1.cap, (P.site e).2.1, j.1.cap, (P.site e).2.2.2.1, P.colour e, b) from
    Prod.ext hfrom (Prod.ext rfl (Prod.ext hto rfl))] at hs
  have haj := (R.isValid_layout k).capVal_mem j
  change capOffset k j.1 ∈ Ioo 0 A.δ at haj
  rw [A.plumbed _ _ _ _ _ _ hs _ v
    (by rw [squareNorm_sheetFlip, squareNorm_diagPoint haj.1.le]; exact haj.2)
    (by linarith [hvi.1, unit_pos (P := P) k]), sheetFlip_sheetFlip, smul_smul]
  show (i.1.pos * P.colour e * j.1.pos⁻¹) • (j.1.pos • _) = _
  rw [smul_smul, inv_mul_cancel_right]
  rfl

end Box

variable {R k} (t : Puncture R k)

/-- The colour of a puncture: the translate met at it. -/
def punctureColour : G := t.1.1.1.pos * P.colour t.1.2.1 * t.1.2.2.1.pos⁻¹

/-- The coordinates in the chart of the cap of the chart of a puncture. -/
noncomputable def punctureCoord (q : ℂ × ℂ) : ℂ × ℂ :=
  SimplyConnectedFour.squeeze (2 * (R.layout k).ε) (diagPoint (capOffset k t.1.1.1)) q +
    ((P.site t.1.2.1).2.1 +
      sheetFlip (P.site t.1.2.1).2.2.2.2.2 (diagPoint (capOffset k t.1.2.2.1)), 0)

/-- **The chart of a puncture**: a squeezed pair of planes about the crossing. -/
noncomputable def punctureChart (q : ℂ × ℂ) : E :=
  t.1.1.1.pos • A.φ₂ t.1.1.1.cap (punctureCoord t q)

/-- The colour of a puncture is not `1`. -/
theorem punctureColour_ne_one : punctureColour t ≠ 1 := R.small_colour_ne_one k t.2

/-- A chart stays within half a unit of the crossing; its axes are the two sheets. -/
theorem exists_punctureCoord_eq (q : ℂ × ℂ) : ∃ u v : ℂ,
    punctureCoord t q = ((P.site t.1.2.1).2.1 + u, v) ∧
    squareNorm (u - sheetFlip (P.site t.1.2.1).2.2.2.2.2 (diagPoint (capOffset k t.1.2.2.1))) <
      2 * (R.layout k).ε ∧
    squareNorm (v - diagPoint (capOffset k t.1.1.1)) < 2 * (R.layout k).ε ∧
    (u = sheetFlip (P.site t.1.2.1).2.2.2.2.2 (diagPoint (capOffset k t.1.2.2.1)) ↔ q.1 = 0) ∧
    (v = diagPoint (capOffset k t.1.1.1) ↔ q.2 = 0) := by
  set c := 2 * (R.layout k).ε
  set w := diagPoint (capOffset k t.1.1.1)
  set u₀ := sheetFlip (P.site t.1.2.1).2.2.2.2.2 (diagPoint (capOffset k t.1.2.2.1))
  have hc : 0 < c := by have := (R.isValid_layout k).ε_pos; positivity
  obtain ⟨h1, h2⟩ := SimplyConnectedFour.squeeze_mem hc w q
  rw [mem_ball_zero_iff] at h1
  rw [Metric.mem_ball, dist_eq_norm] at h2
  refine ⟨(SimplyConnectedFour.squeeze c w q).1 + u₀, (SimplyConnectedFour.squeeze c w q).2,
    ?_, ?_, (squareNorm_le_norm _).trans_lt h2, ?_, ?_⟩
  · refine Prod.ext ?_ (add_zero _)
    show _ + (_ + _) = _ + (_ + _)
    ring
  · rw [add_sub_cancel_right]
    exact (squareNorm_le_norm _).trans_lt h1
  · rw [add_eq_right]
    exact SimplyConnectedFour.squeeze_fst_eq_zero_iff c w q
  · refine ⟨fun hq => ?_, fun hq => ?_⟩
    · exact (OpenPartialHomeomorph.univBall w c).injOn (by simp) (by simp)
        (hq.trans (OpenPartialHomeomorph.univBall_apply_zero w c).symm)
    · simp [SimplyConnectedFour.squeeze, hq]

/-- The coordinates of a chart are injective. -/
theorem injective_punctureCoord : Function.Injective (punctureCoord t) := fun _ _ hq =>
  SimplyConnectedFour.squeeze_injective _ _ (add_right_cancel hq)

omit t in
/-- The radius of the charts is less than the unit. -/
theorem two_eps_lt_unit : 2 * (R.layout k).ε < unit P k := by
  rw [show (R.layout k).ε = unit P k / 4 from rfl]
  linarith [unit_pos (P := P) k]

/-- In the chart the translate by the colour is the axis `q.1 = 0`. -/
theorem punctureChart_mem_smul_support_iff (q : ℂ × ℂ) :
    punctureChart t q ∈ punctureColour t • (R.layout k).support ↔ q.1 = 0 := by
  obtain ⟨u, v, he, hu, hv, huq, -⟩ := exists_punctureCoord_eq t q
  rw [punctureChart, he]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases eq_of_mem_smul_support t.2 (hu.trans two_eps_lt_unit) (hv.trans two_eps_lt_unit) h
      with ⟨h1, -⟩ | ⟨-, h1⟩
    exacts [absurd h1 (punctureColour_ne_one t), huq.1 h1]
  · rw [huq.2 h]
    exact covered_mem_smul_support t.2 hv

/-- The chart misses the other translates. -/
theorem punctureChart_notMem_smul_support (q : ℂ × ℂ) {x : G} (h1 : x ≠ 1)
    (hx : x ≠ punctureColour t) : punctureChart t q ∉ x • (R.layout k).support := fun h => by
  obtain ⟨u, v, he, hu, hv, -⟩ := exists_punctureCoord_eq t q
  rw [punctureChart, he] at h
  rcases eq_of_mem_smul_support t.2 (hu.trans two_eps_lt_unit) (hv.trans two_eps_lt_unit) h
    with ⟨h', -⟩ | ⟨h', -⟩
  exacts [h1 h', hx h']

/-- In the chart the union lies in the plane `q.2 = 0`. -/
theorem eq_zero_of_punctureChart_mem_support {q : ℂ × ℂ}
    (h : punctureChart t q ∈ (R.layout k).support) : q.2 = 0 := by
  obtain ⟨u, v, he, hu, hv, -, hvq⟩ := exists_punctureCoord_eq t q
  rw [punctureChart, he, ← one_smul G (R.layout k).support] at h
  rcases eq_of_mem_smul_support t.2 (hu.trans two_eps_lt_unit) (hv.trans two_eps_lt_unit) h
    with ⟨-, h'⟩ | ⟨h', -⟩
  exacts [hvq.1 h', absurd h'.symm (punctureColour_ne_one t)]

/-- The charts meet no translate of the chart of the root surface. -/
theorem punctureChart_ne_smul_root (q : ℂ × ℂ) (x : G) {w : A.Ω₀ × ℂ}
    (hw : squareNorm w.2 < A.δ) : punctureChart t q ≠ x • A.φ₀ w := fun h => by
  obtain ⟨u, v, he, hu, hv, -⟩ := exists_punctureCoord_eq t q
  obtain ⟨-, hv', hn⟩ := R.squareNorm_lt_of_near k (hu.trans two_eps_lt_unit)
    (hv.trans two_eps_lt_unit)
  rw [punctureChart, he] at h
  refine A.eq_cap_root (t.1.1.1.pos⁻¹ * x) _ _ w ?_ hv' hw
    (by rw [mul_smul, ← h, inv_smul_smul])
  linarith [A.δ_pos.1]

/-- The unit circle of a chart in the coordinates of the cap. -/
theorem punctureCoord_circle (z : Circle) : punctureCoord t ((z : ℂ), 0) =
    ((P.site t.1.2.1).2.1 +
      (sheetFlip (P.site t.1.2.1).2.2.2.2.2 (diagPoint (capOffset k t.1.2.2.1)) +
        (2 * (R.layout k).ε / √2) • (z : ℂ)), diagPoint (capOffset k t.1.1.1)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (z : ℂ) = Complex.exp (2 * Real.pi * s * Complex.I) := by
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    conv_lhs => rw [← Circle.exp_arg z]
    rw [Circle.coe_exp]
    congr 1
    push_cast
    field_simp
  rw [punctureCoord, hs, SimplyConnectedFour.squeeze_circle
    (mul_pos two_pos (R.isValid_layout k).ε_pos)]
  refine Prod.ext ?_ (add_zero _)
  simp only [Prod.fst_add, Complex.real_smul]
  ring

/-- The unit circle of a chart runs outside the square of the puncture. -/
theorem eps_le_squareNorm_circle (z : Circle) :
    (R.layout k).ε ≤ squareNorm ((2 * (R.layout k).ε / √2) • (z : ℂ)) := by
  have hε := (R.isValid_layout k).ε_pos
  have h1 : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hr : |(z : ℂ).re| ≤ squareNorm (z : ℂ) := le_max_left _ _
  have hi : |(z : ℂ).im| ≤ squareNorm (z : ℂ) := le_max_right _ _
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h3 : 1 ≤ √2 * squareNorm (z : ℂ) := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg 2) ((abs_nonneg _).trans hr)) |>.2
    rw [mul_pow, sq (√2), h2]
    nlinarith [abs_mul_abs_self (z : ℂ).re, abs_mul_abs_self (z : ℂ).im, abs_nonneg (z : ℂ).re,
      abs_nonneg (z : ℂ).im]
  rw [squareNorm_smul (by positivity),
    show 2 * (R.layout k).ε / √2 = √2 * (R.layout k).ε by
      rw [eq_comm, eq_div_iff (by positivity : √2 ≠ 0)]; linear_combination (R.layout k).ε * h2]
  nlinarith

/-- **Charts and their translates are disjoint.** -/
theorem punctureChart_eq_smul {t t' : Puncture R k} {q q' : ℂ × ℂ} {x : G}
    (h : punctureChart t q = x • punctureChart t' q') : x = 1 ∧ t = t' ∧ q = q' := by
  obtain ⟨u, v, he, hu, hv, -⟩ := exists_punctureCoord_eq t q
  obtain ⟨u', v', he', hu', hv', -⟩ := exists_punctureCoord_eq t' q'
  obtain ⟨⟨i, e, j⟩, ht⟩ := t
  obtain ⟨⟨i', e', j'⟩, ht'⟩ := t'
  have hε : 2 * (R.layout k).ε = unit P k / 2 := by
    rw [show (R.layout k).ε = unit P k / 4 from rfl]; ring
  rw [hε] at hu hv hu' hv'
  have hhalf : unit P k / 2 < unit P k := by linarith [unit_pos (P := P) k]
  obtain ⟨hbu, hbv, hn⟩ := R.squareNorm_lt_of_near k (hu.trans hhalf) (hv.trans hhalf)
  obtain ⟨hbu', hbv', hn'⟩ := R.squareNorm_lt_of_near k (hu'.trans hhalf) (hv'.trans hhalf)
  obtain ⟨-, hfrom, hto, hcov, -⟩ := (R.small_iff k).1 ht
  obtain ⟨-, hfrom', hto', hcov', -⟩ := (R.small_iff k).1 ht'
  dsimp only at *
  simp only [punctureChart, he, he'] at h
  have hkey : A.φ₂ i.1.cap ((P.site e).2.1 + u, v) =
      (i.1.pos⁻¹ * x * i'.1.pos) • A.φ₂ i'.1.cap ((P.site e').2.1 + u', v') := by
    rw [mul_smul, mul_smul, ← h, inv_smul_smul]
  have hδ := A.δ_pos
  rcases A.eq_cap_cap _ i.1.cap i'.1.cap _ _ (by linarith) hbv (by linarith) hbv' hkey with
    ⟨h1, hc, heq⟩ | ⟨x', y', b', hs, hnear, heq⟩ | ⟨-, -, z, -, s, -, -, hz, -⟩
  · obtain ⟨heq1, heq2⟩ := Prod.ext_iff.1 heq
    dsimp only at heq1 heq2
    subst heq2
    obtain rfl : e' = e := R.eq_of_fromCap_eq (hfrom'.trans (hc.symm.trans hfrom.symm))
      (z := (P.site e).2.1 + u) (by rwa [add_sub_cancel_left])
      (by rw [heq1, add_sub_cancel_left]; exact hbu')
    obtain rfl := add_left_cancel heq1
    obtain rfl := eq_of_capOffset_eq k hc (capOffset_eq_of_near k hv hv')
    rw [squareNorm_sub_sheetFlip] at hu hu'
    obtain rfl := eq_of_capOffset_eq k (hto.symm.trans hto') (capOffset_eq_of_near k hu hu')
    refine ⟨?_, rfl, injective_punctureCoord _ (he.trans he'.symm)⟩
    rw [mul_assoc, inv_mul_eq_one] at h1
    exact mul_eq_right.1 h1.symm
  · exfalso
    obtain ⟨e₁, he₁⟩ := P.surj _ hs
    obtain rfl : e₁ = e := R.eq_of_fromCap_eq ((congrArg Prod.fst he₁).trans hfrom.symm)
      (z := (P.site e).2.1 + u) (by rwa [add_sub_cancel_left]) (by rw [he₁]; exact hnear)
    have hy : (P.site (P.rev e₁)).2.1 = y' := by rw [P.site_rev, he₁]; rfl
    have hb : (P.site e₁).2.2.2.2.2 = b' := by rw [he₁]
    have hx : (P.site e₁).2.1 = x' := by rw [he₁]
    have hcap : P.toCap e₁ = i'.1.cap := by rw [PlumbingList.toCap, he₁]
    simp only [plumbSwap, Prod.ext_iff] at heq
    rw [hx, add_sub_cancel_left, ← hb] at heq
    obtain ⟨heq1, heq2⟩ := heq
    obtain rfl : e' = P.rev e₁ := by
      refine R.eq_of_fromCap_eq ?_ (z := (P.site e').2.1 + u') ?_ (by rwa [add_sub_cancel_left])
      · rw [hfrom', ← hcap, PlumbingList.fromCap, P.site_rev]
        rfl
      · rw [hy, heq1, squareNorm_sheetFlip]
        exact hbv
    rw [hy, add_sub_cancel_left] at heq1
    rw [squareNorm_sub_sheetFlip, ← heq2] at hu
    obtain rfl := eq_of_capOffset_eq k (hto.symm.trans hcap) (capOffset_eq_of_near k hu hv')
    rw [squareNorm_sub_sheetFlip, show (P.site (P.rev e₁)).2.2.2.2.2 = (P.site e₁).2.2.2.2.2 by
      rw [P.site_rev]; rfl, heq1, sheetFlip_sheetFlip] at hu'
    have hrto : P.toCap (P.rev e₁) = i.1.cap := by
      rw [PlumbingList.toCap, P.site_rev]; exact hfrom
    obtain rfl := eq_of_capOffset_eq k (hrto.symm.trans hto') (capOffset_eq_of_near k hv hu')
    exact (P.lt_covered_iff e₁ _ _).1 hcov hcov'
  · rw [show (P.site e).2.1 + u = _ from hz, norm_collarPoint _ zero_le_one] at hn
    linarith

/-- A chart is injective. -/
theorem injective_punctureChart (t : Puncture R k) : Function.Injective (punctureChart t) :=
  fun q q' h => (punctureChart_eq_smul (t := t) (t' := t) (x := (1 : G)) (by rwa [one_smul])).2.2

/-- The ranges of the charts are disjoint. -/
theorem disjoint_range_punctureChart {t t' : Puncture R k} (h : t ≠ t') :
    Disjoint (range (punctureChart t)) (range (punctureChart t')) :=
  disjoint_left.2 fun y ⟨q, hq⟩ ⟨q', hq'⟩ =>
    h (punctureChart_eq_smul (q := q) (q' := q') (x := (1 : G))
      (by rw [one_smul]; exact hq.trans hq'.symm)).2.1

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [ChartedSpace H E]

/-- **A chart is a local diffeomorphism** when the coordinates of the caps and the translations
are. -/
theorem isLocalDiffeomorph_punctureChart (t : Puncture R k)
    (hφ : ∀ c, ∀ u : ℂ × ℂ, ‖u.1‖ < 1 - A.δ → squareNorm u.2 < A.δ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (A.φ₂ c) u)
    (hsmul : ∀ g : G, IsLocalDiffeomorph J J ∞ fun y : E => g • y) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ (punctureChart t) := by
  intro q
  obtain ⟨u, v, he, hu, hv, -⟩ := exists_punctureCoord_eq t q
  obtain ⟨-, hv', hn⟩ := R.squareNorm_lt_of_near k (hu.trans two_eps_lt_unit)
    (hv.trans two_eps_lt_unit)
  have ht : ∀ c : ℂ × ℂ, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fun z => z + c := fun c =>
    Diffeomorph.isLocalDiffeomorph (Φ := ⟨Equiv.addRight c,
      (contDiff_id.add contDiff_const).contMDiff, (contDiff_id.add contDiff_const).contMDiff⟩)
  have hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (punctureCoord t) q :=
    IsLocalDiffeomorphAt.comp (hf := SimplyConnectedFour.isLocalDiffeomorph_squeeze
      (mul_pos two_pos (R.isValid_layout k).ε_pos) _ q) (hg := ht _ _)
  have hφc := hφ t.1.1.1.cap (punctureCoord t q) (by rw [he]; exact hn) (by rw [he]; exact hv')
  exact IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := hc) (hg := hφc))
    (hg := hsmul t.1.1.1.pos _)

end Smooth

/-- **The square of a puncture slides to the unit circle** of its chart inside the union. -/
theorem exists_puncture_homotopy [ContinuousConstSMul G E] (t : Puncture R k) :
    ∃ γ₀ γ₁ : C(Circle, (R.layout k).support),
      (∀ z, (γ₀ z : E) = t.1.1.1.pos • A.φ₂ t.1.1.1.cap
        (R.smallCentre k (P.site t.1.2.1) t.1.2.2 + squareCircle (R.layout k).ε z,
          diagPoint (capOffset k t.1.1.1))) ∧
      (∀ z, (γ₁ z : E) = punctureChart t ((z : ℂ), 0)) ∧
      γ₀.Homotopic γ₁ := by
  set ε := (R.layout k).ε with hε
  have hεpos : 0 < ε := (R.isValid_layout k).ε_pos
  set u₀ := sheetFlip (P.site t.1.2.1).2.2.2.2.2 (diagPoint (capOffset k t.1.2.2.1)) with hu₀
  set a := capOffset k t.1.1.1 with ha
  let τ : I × Circle → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (ε / squareNorm (p.2 : ℂ)) + p.1 * (2 * ε / √2)
  have hτc : Continuous τ := by
    have h1 : Continuous fun p : I × Circle => squareNorm (p.2 : ℂ) :=
      continuous_squareNorm.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.div h1 fun p => (squareNorm_pos p.2.coe_ne_zero).ne')).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hτ : ∀ p : I × Circle,
      ε ≤ squareNorm (τ p • (p.2 : ℂ)) ∧ squareNorm (τ p • (p.2 : ℂ)) < 2 * ε := by
    intro p
    have hz := squareNorm_pos p.2.coe_ne_zero
    have hs := p.1.2
    have h1 : ε ≤ 2 * ε / √2 * squareNorm (p.2 : ℂ) := by
      rw [← squareNorm_smul (by positivity)]
      exact eps_le_squareNorm_circle p.2
    have h2 : 2 * ε / √2 * squareNorm (p.2 : ℂ) < 2 * ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h3 : squareNorm (p.2 : ℂ) ≤ 1 := (squareNorm_le_norm _).trans (Circle.norm_coe p.2).le
      have h4 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      nlinarith
    have hτ0 : 0 ≤ τ p := add_nonneg (mul_nonneg (by linarith [hs.2]) (by positivity))
      (mul_nonneg hs.1 (by positivity))
    rw [squareNorm_smul hτ0, show τ p * squareNorm (p.2 : ℂ) =
      (1 - (p.1 : ℝ)) * ε + p.1 * (2 * ε / √2 * squareNorm (p.2 : ℂ)) by
        simp only [τ]; field_simp]
    constructor <;> nlinarith [hs.1, hs.2]
  have hmem : ∀ p : I × Circle, t.1.1.1.pos • A.φ₂ t.1.1.1.cap
      ((P.site t.1.2.1).2.1 + (u₀ + τ p • (p.2 : ℂ)), diagPoint a) ∈ (R.layout k).support :=
    fun p => punctured_mem_support t.2 (by rw [add_sub_cancel_left]; exact (hτ p).2)
      (by rw [add_sub_cancel_left]; exact (hτ p).1)
  have hbox : ∀ p : I × Circle,
      ((P.site t.1.2.1).2.1 + (u₀ + τ p • (p.2 : ℂ)), diagPoint a) ∈
        {u : ℂ × ℂ | ‖u.1‖ ≤ 1 ∧ squareNorm u.2 < A.δ} := fun p => by
    obtain ⟨-, h1, h2⟩ := R.squareNorm_lt_of_near k (i := t.1.1) (j := t.1.2.2) (e := t.1.2.1)
      (u := u₀ + τ p • (p.2 : ℂ)) (v := diagPoint a)
      (by rw [add_sub_cancel_left]; exact (hτ p).2.trans two_eps_lt_unit)
      (by rw [← ha, squareNorm_diagPoint_sub, sub_self, abs_zero]; exact unit_pos k)
    exact ⟨by linarith [A.δ_pos.1], h1⟩
  let Φ : C(I × Circle, (R.layout k).support) :=
    ⟨fun p => ⟨_, hmem p⟩, Continuous.subtype_mk (((A.continuous_φ₂ _).comp_continuous
      ((continuous_const.add (continuous_const.add (hτc.smul
        (continuous_subtype_val.comp continuous_snd)))).prodMk continuous_const) hbox).const_smul _) _⟩
  refine ⟨⟨fun z => Φ (0, z), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨fun z => Φ (1, z), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun z => ?_, fun z => ?_, ⟨⟨Φ, fun _ => rfl, fun _ => rfl⟩⟩⟩
  · show t.1.1.1.pos • A.φ₂ _ (_ + (u₀ + τ (0, z) • (z : ℂ)), _) = _
    rw [show τ (0, z) = ε / squareNorm (z : ℂ) by simp [τ], ← add_assoc]
    rfl
  · show t.1.1.1.pos • A.φ₂ _ (_ + (u₀ + τ (1, z) • (z : ℂ)), _) = _
    rw [punctureChart, punctureCoord_circle, show τ (1, z) = 2 * ε / √2 by simp [τ]]

/-- **The circles round small punctures are meridians of the charts.** -/
theorem exists_mem_meridianClasses [ContinuousConstSMul G E] {g : G}
    {γ : C(Circle, (R.layout k).support)} (hγ : γ ∈ R.smallLoops k g) :
    ∃ t : Puncture R k, punctureColour t = g ∧ ∀ (x₀ : (R.layout k).support)
      (c : FundamentalGroup (R.layout k).support x₀), FundamentalGroup.RepresentsLoop c γ →
        c ∈ SimplyConnectedFour.meridianClasses (R.layout k).support x₀ (punctureChart t) := by
  obtain ⟨i, s, j, ⟨hd, e, rfl, hrest⟩, rfl, hval⟩ := hγ
  let t : Puncture R k := ⟨(i, e, j), hd, e, rfl, hrest⟩
  obtain ⟨γ₀, γ₁, h₀, h₁, hhom⟩ := exists_puncture_homotopy t
  obtain rfl : γ = γ₀ := ContinuousMap.ext fun z => Subtype.ext ((hval z).trans (h₀ z).symm)
  refine ⟨t, rfl, fun x₀ c hc => ?_⟩
  obtain ⟨q, hq⟩ := hc.of_homotopic hhom
  refine ⟨γ₁ 1, FundamentalGroup.circleLoop γ₁, q.symm, fun r => ?_, ?_⟩
  · show (γ₁ (Circle.exp (2 * Real.pi * r)) : E) = _
    rw [h₁, Circle.coe_exp]
    simp
  · rw [← hq, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

end CopyRoutes

end DiscEmbedding
