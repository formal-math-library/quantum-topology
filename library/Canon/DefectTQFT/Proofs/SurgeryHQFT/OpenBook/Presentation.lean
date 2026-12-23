/-
The open book of a presentation of a manifold with a map by surgery on a labelled closed braid.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Quotient

/-!
# The open book of a presentation

A presentation of a manifold with a map by surgery on a labelled closed braid gives an open book:
the manifold is the quotient of the page times the interval by the monodromy and the collapse of
the intervals of the boundary, and the map has on the loops of the holes the classes of the
labels.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.slotLoopAt ρ a`: the meridian loop of a slot, of radius `ρ`.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation`: an open book of a presentation.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.nonempty_presentation`: every presentation has an open book.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Filter Set Braid Braid.ClosedBraid
open Metric (sphere)

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- The meridian loop of the slot `a` of radius `ρ` in the page, based at `-i`. -/
def slotLoopAt (ρ : ℝ) (a : ℕ) (s : ℝ) : ℂ :=
  if s ≤ 1 / 3 then -I + (3 * s : ℝ) * ((a : ℂ) + (1 - ρ : ℝ) * I)
  else if s ≤ 2 / 3 then
    (a : ℂ) - (ρ : ℂ) * I * Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * I))
  else -I + (3 * (1 - s) : ℝ) * ((a : ℂ) + (1 - ρ : ℝ) * I)

theorem slotLoopAt_quarter (a : ℕ) (s : ℝ) : slotLoopAt (1 / 4) a s = slotLoop a s := by
  unfold slotLoopAt slotLoop
  norm_num

theorem slotLoopAt_zero (ρ : ℝ) (a : ℕ) : slotLoopAt ρ a 0 = -I := by
  simp [slotLoopAt]

theorem slotLoopAt_one (ρ : ℝ) (a : ℕ) : slotLoopAt ρ a 1 = -I := by
  norm_num [slotLoopAt]

theorem continuous_slotLoopAt (a : ℕ) :
    Continuous fun x : ℝ × ℝ => slotLoopAt x.1 a x.2 := by
  unfold slotLoopAt
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd
    continuous_const fun x hx => ?_) continuous_snd continuous_const fun x hx => ?_
  · rw [hx, show -(((2 * Real.pi * (3 * (2 / 3 : ℝ) - 1) : ℝ) : ℂ) * I) = -(2 * Real.pi * I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    push_cast
    ring
  · rw [if_pos (by rw [hx]; norm_num), hx]
    norm_num
    ring

/-- The meridian loop runs in the safe strip, at the distance `ρ` from the slots at least. -/
theorem slotLoopAt_facts {n : ℕ} (a : Fin n) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ((slotLoopAt ρ a s).re ≤ n - 1 / 2 ∧ -1 ≤ (slotLoopAt ρ a s).re ∧
      |(slotLoopAt ρ a s).im| ≤ 1) ∧ ∀ k : Fin n, ρ ≤ ‖slotLoopAt ρ a s - k.val‖ := by
  have ha : (a.val : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
  have ha0 : (0 : ℝ) ≤ a.val := by positivity
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1,
      ((-I + (τ : ℝ) * ((a.val : ℂ) + (1 - ρ : ℝ) * I)).re ≤ n - 1 / 2 ∧
        -1 ≤ (-I + (τ : ℝ) * ((a.val : ℂ) + (1 - ρ : ℝ) * I)).re ∧
        |(-I + (τ : ℝ) * ((a.val : ℂ) + (1 - ρ : ℝ) * I)).im| ≤ 1) ∧
        ∀ k : Fin n, ρ ≤ ‖-I + (τ : ℝ) * ((a.val : ℂ) + (1 - ρ : ℝ) * I) - k.val‖ := fun τ hτ => by
    refine ⟨?_, fun k => le_trans ?_ (Complex.abs_im_le_norm _)⟩
    · simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, neg_zero, zero_add, mul_zero, zero_mul, sub_zero,
        mul_one, add_zero, abs_le]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hτ.1, hτ.2]
    · simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_im, Complex.add_re, Complex.mul_re,
        Complex.natCast_re, Complex.I_re, mul_zero, zero_mul, add_zero, zero_add, mul_one,
        sub_zero]
      rw [abs_of_nonpos (by nlinarith [hτ.1, hτ.2])]
      nlinarith [hτ.1, hτ.2]
  unfold slotLoopAt
  split_ifs with h1 h2
  · exact hseg _ ⟨by linarith [hs.1], by linarith⟩
  · set o : ℂ := -((ρ : ℂ) * I * Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * I))) with ho
    have hno : ‖o‖ = ρ := by
      rw [ho, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, ← neg_mul,
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg hρ]
      ring
    rw [sub_eq_add_neg, ← ho]
    refine ⟨?_, fun k => ?_⟩
    · have hre := abs_le.1 ((Complex.abs_re_le_norm o).trans hno.le)
      have him := (Complex.abs_im_le_norm o).trans hno.le
      simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, zero_add]
      exact ⟨by linarith [hre.2], by linarith [hre.1], by linarith⟩
    · rcases eq_or_ne k a with rfl | hk
      · simp [hno]
      · have := norm_sub_slot_ge (p := (a.val : ℂ) + o) (k := a.val) (δ := ρ) (by simp [hno])
          (j := k.val) fun e => hk (Fin.ext e)
        linarith
  · exact hseg _ ⟨by linarith [hs.2], by linarith⟩

theorem slotLoopAt_mem_page {n : ℕ} (a : Fin n) {ρ : ℝ} (hρ : 1 / 20 ≤ ρ) (hρ' : ρ ≤ 1 / 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : slotLoopAt ρ a s ∈ page n :=
  have h := slotLoopAt_facts a (by linarith) hρ' hs
  ⟨(norm_add_nine_lt_of_safe h.1.1 h.1.2.1 h.1.2.2).le, fun k => hρ.trans (h.2 k)⟩

/-- The open book at the time `0` is the picture plane in the half-plane at the angle `0`, away
from the slots in the safe strip. -/
theorem book_zero_of_safe {n : ℕ} (w : List (Fin (n - 1) × Bool)) {z : ℂ}
    (h₁ : z.re ≤ n - 1 / 2) (h₂ : -1 ≤ z.re) (h₃ : |z.im| ≤ 1)
    (h : ∀ k : Fin n, 1 / 10 ≤ ‖z - k.val‖) :
    book w (z, 0) = Knot.stereoInv (cyl (pagePos n z) 0) := by
  have hlt := norm_add_nine_lt_of_safe h₁ h₂ h₃
  rw [book_eq_stereoInv ⟨hlt.le, fun k => le_trans (by norm_num) (h k)⟩ hlt, bookPos,
    squeeze_of_far h, stretch_of_safe h₁ h₂ h₃, mul_zero, turn_zero, mul_zero]

/-- A point of the picture plane at the time `0` away from the slots lies outside a thin tube
about the closed braid. -/
theorem pageDisc_ne_cyl {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : IsClosedBraidFrom w f L) {z v : ℂ}
    (hz : z.re < n) (hv : ‖v‖ < 1 / 10) (h : ∀ k : Fin n, 1 / 10 ≤ ‖z - k.val‖) (c : Fin m)
    (u : ℝ) :
    pageDisc (L c) (Function.minimalPeriod (strandPerm w) (f c)) (u, v) ≠
      cyl (pagePos n z) 0 := by
  intro e
  set θ := (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * u with hθ
  rw [pageDisc, hL.2, ← hθ, ← cyl_add] at e
  obtain ⟨h₁, j, hj⟩ := cyl_eq_cyl
    (show 0 < (strandPos w (f c) θ + (v.im, v.re)).1 by
      simp only [Prod.fst_add]
      linarith [one_le_strandPos_fst w (f c) θ, (abs_le.1 (Complex.abs_im_le_norm v)).1])
    (show 0 < (pagePos n z).1 by simp [pagePos, hz]) e
  rw [show θ = 2 * Real.pi * (0 + j) by linarith, strandPos_turn w _ j ⟨le_rfl, zero_le_one⟩,
    mul_zero, strand_zero] at h₁
  set k := (strandPerm w ^ j) (f c)
  have e₁ := congrArg Prod.fst h₁
  have e₂ := congrArg Prod.snd h₁
  simp only [Prod.fst_add, Prod.snd_add, pagePos, Complex.natCast_re, Complex.natCast_im] at e₁ e₂
  have hzk : z - k.val = -I * starRingEnd ℂ v := by
    apply Complex.ext <;> simp <;> linarith
  have := h k
  rw [hzk, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj] at this
  linarith

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {M : Type} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold J ∞ M]

/-- **An open book of a presentation** of `(M, g)` by surgery on a labelled closed braid: the
closed braid with a round tube of the blackboard framing, the surgery map, and the quotient map
from the page times the interval, with a map homotopic to `g` that reads the labels on the loops
of the holes. -/
structure Presentation (φ : FundamentalGroup.Concat X x ≃* G) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : ReshetikhinTuraev.Component w → G)
    (o : Manifold.Orientation J M) (g : C(M, X)) where
  /-- The number of components. -/
  m : ℕ
  /-- The base slots of the components. -/
  base : Fin m → Fin n
  /-- The closed braid. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m
  isClosedBraidFrom : IsClosedBraidFrom w base link
  /-- The radius of the tube. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1 / 10
  /-- The round tube. -/
  tube : Knot.Tube link
  tube_apply : ∀ c (y : ℝ × ℂ), tube c y =
    cyl (strandPos w (base c) (Function.minimalPeriod (strandPerm w) (base c) * y.1) +
      (tubeScale radius y.2 * y.2.im, tubeScale radius y.2 * y.2.re))
      (Function.minimalPeriod (strandPerm w) (base c) * y.1)
  framing : ∀ c, (tube.toSphere.corePair c).sphereLinkingNumber 0 1 =
    ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (base c))
      (ReshetikhinTuraev.Component.mk w (base c))
  /-- The surgery map. -/
  surgery : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M
  isSurgeryMap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube.toSphere 0 1 o surgery
  /-- The map to `X` that reads the labels. -/
  toMap : C(M, X)
  homotopic : g.Homotopic toMap
  /-- The quotient map. -/
  quot : C(page n × Icc (0 : ℝ) 1, M)
  quot_surjective : Function.Surjective quot
  quot_eq_iff : ∀ a b, quot a = quot b ↔ Relation.EqvGen (Glue w) a b
  quot_eq_book : ∀ y : page n × Icc (0 : ℝ) 1, (∀ k : Fin n, 1 / 20 < ‖(y.1 : ℂ) - k.val‖) →
    quot y = surgery (book w ((y.1 : ℂ), (y.2 : ℝ)))
  quot_hole_notMem : ∀ (y : page n × Icc (0 : ℝ) 1) (k : Fin n),
    ‖(y.1 : ℂ) - k.val‖ = 1 / 20 → quot y ∉ surgery '' (link.toSphere.complement : Set _)
  exists_loop : ∀ a : Fin n, ∃ p : Path x x,
    (∀ s : unitInterval, p s = toMap (quot (⟨slotLoopAt (1 / 20) a s,
      slotLoopAt_mem_page a le_rfl (by norm_num) s.2⟩, ⟨0, le_rfl, zero_le_one⟩))) ∧
    φ (FundamentalGroup.Concat.mk p) =
      strandDegree d (t a, ReshetikhinTuraev.Component.mk w a)

/-- **Every presentation by surgery on a labelled closed braid has an open book.** -/
theorem nonempty_presentation (φ : FundamentalGroup.Concat X x ≃* G) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : ReshetikhinTuraev.Component w → G)
    (o : Manifold.Orientation J M) (g : C(M, X)) (hw : IsXBraidSurgery φ w t d o g) :
    Nonempty (Presentation φ w t d o g) := by
  obtain ⟨-, m, f, L, T, σ, hL, hlk, hσ, g', hg', hloops⟩ := hw
  obtain ⟨T₀, ε, hε, hε', hT₀o, hT₀lk, hT₀⟩ := exists_roundTube hL
  set T₁ : Knot.Tube L := T₀.squash (fun _ => 1) fun _ => zero_le_one with hT₁def
  have hT₁ : ∀ c (y : ℝ × ℂ), T₁ c y =
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * y.1) +
        (tubeScale ε y.2 * y.2.im, tubeScale ε y.2 * y.2.re))
        (Function.minimalPeriod (strandPerm w) (f c) * y.1) := fun c y => by
    rw [show T₁ c y = T₀ c (y.1, Knot.radialShrink 1 y.2) from rfl, hT₀, univBall_squash hε,
      pageDisc, hL.2, ← cyl_add]
    simp
  obtain ⟨σ₀, hσ₀, hagree⟩ := exists_surgeryMap_of_framing hσ T₀.toSphere hT₀o
    (fun c => (hlk c).trans (hT₀lk c).symm) T₁.toSphere fun c y => rfl
  have hframe : ∀ c, (T₁.toSphere.corePair c).sphereLinkingNumber 0 1 =
      ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
        (ReshetikhinTuraev.Component.mk w (f c)) := fun c => by
    rw [show T₁.toSphere = T₀.toSphere.squash (fun _ => 1) (fun _ => zero_le_one) from rfl,
      Knot.Tube.sphereLinkingNumber_corePair_squash, hT₀lk]
  have hσ₀' := hσ₀
  obtain ⟨hT2, -, h, r, s, hemb, -, -, hhs, -, hcov, hdet, hglue, hinj, hcore⟩ := hσ₀'
  have hh : ∀ c, Continuous (h c) := fun c => (hhs c).continuous
  have hglue' : ∀ (c : Fin m) (y : L.toSphere.complement) (a u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T₁.toSphere c (θ + (s c : ℝ) * a,
        Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * I)) →
      σ₀ y = h c (a, Complex.exp ((u : ℂ) + (θ : ℂ) * I)) := fun c y a u θ hy => by
    refine hglue c y a u θ ?_
    have hr : r c = -1 := by
      have := hdet c
      simp only [Pi.zero_apply, Pi.one_apply] at this
      linarith
    rw [hy, hr]
    simp
  set qf := quotientMap hL σ₀ h with hqf
  have hqc : ContinuousOn qf (page n ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_quotientMap hL hT₁ hε hε' hemb hh hglue'
  set q : C(page n × Icc (0 : ℝ) 1, M) := ⟨fun y => qf ((y.1 : ℂ), (y.2 : ℝ)),
    hqc.comp_continuous (by fun_prop) fun y => ⟨y.1.2, y.2.2⟩⟩ with hq
  refine ⟨{
    m := m, base := f, link := L, isClosedBraidFrom := hL, radius := ε, radius_pos := hε
    radius_le := hε', tube := T₁, tube_apply := hT₁, framing := hframe, surgery := σ₀
    isSurgeryMap := hσ₀, toMap := g', homotopic := hg', quot := q
    quot_surjective := fun y => ?_
    quot_eq_iff := quotientMap_eq_iff hL hemb hinj hcore
    quot_eq_book := fun y hy => quotientMap_of_off hL hy _
    quot_hole_notMem := fun y k hk ⟨z, hz, e⟩ => ?_
    exists_loop := fun a => ?_ }⟩
  · obtain ⟨p, hp, τ, hτ, e⟩ := exists_quotientMap_eq hL (T₁ := T₁) hglue' hcov hh y
    exact ⟨(⟨p, hp⟩, ⟨τ, hτ⟩), e⟩
  · refine hcore (hL.baseOf k) (-Complex.arg (slotDir ((y.1 : ℂ) - k.val))) ⟨⟨z, hz⟩, e.trans ?_⟩
    exact quotientMap_of_hole hL hk.le _
  obtain ⟨p, hp, hφ⟩ := hloops a
  have hpos : ∀ τ : unitInterval, 1 / 20 ≤ 1 / 20 + (τ : ℝ) / 5 ∧
      1 / 20 + (τ : ℝ) / 5 ≤ 1 / 4 := fun τ => ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩
  set F : unitInterval × unitInterval → X := fun y =>
    g' (qf (slotLoopAt (1 / 20 + (y.1 : ℝ) / 5) a y.2, 0)) with hF
  have hFc : Continuous F := by
    refine g'.continuous.comp (hqc.comp_continuous ?_ fun y =>
      ⟨slotLoopAt_mem_page a (hpos y.1).1 (hpos y.1).2 y.2.2, le_rfl, zero_le_one⟩)
    exact ((continuous_slotLoopAt a).comp (f := fun y : unitInterval × unitInterval =>
      ((1 / 20 + (y.1 : ℝ) / 5, (y.2 : ℝ)) : ℝ × ℝ)) (by fun_prop)).prodMk continuous_const
  have hFp : ∀ s : unitInterval, F (1, s) = p s := fun s => by
    obtain ⟨⟨h₁, h₂, h₃⟩, hd⟩ := slotLoopAt_facts a (ρ := 1 / 4) (by norm_num) le_rfl s.2
    have hd' : ∀ k : Fin n, 1 / 10 ≤ ‖slotLoopAt (1 / 4) a s - k.val‖ :=
      fun k => le_trans (by norm_num) (hd k)
    rw [hF]
    simp only [Icc.coe_one]
    norm_num only
    rw [hp, hqf, quotientMap_of_off hL fun k => lt_of_lt_of_le (by norm_num) (hd k),
      book_zero_of_safe w h₁ h₂ h₃ hd', ← slotLoopAt_quarter, hagree]
    intro c y e
    obtain ⟨u, ζ⟩ := y
    have e' := Knot.stereoInv_injective (show Knot.stereoInv (T₀ c (u, ζ)) = _ from e)
    rw [hT₀] at e'
    refine pageDisc_ne_cyl hL (by linarith) ?_ hd' c u e'
    have hv := (OpenPartialHomeomorph.univBall (0 : ℂ) ε).map_source
      (show ζ ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) ε).source by simp)
    rw [OpenPartialHomeomorph.univBall_target _ hε, Metric.mem_ball, dist_zero_right] at hv
    linarith
  have hend : ∀ (τ : unitInterval) (s : unitInterval), s = 0 ∨ s = 1 → F (τ, s) = x := by
    intro τ s hs
    rcases hs with rfl | rfl
    · rw [← p.source, ← hFp, hF]
      simp only [Icc.coe_zero, slotLoopAt_zero]
    · rw [← p.target, ← hFp, hF]
      simp only [Icc.coe_one, slotLoopAt_one]
  refine ⟨⟨⟨fun s => F (0, s), hFc.comp (by fun_prop)⟩, hend 0 0 (Or.inl rfl),
    hend 0 1 (Or.inr rfl)⟩, fun s => ?_, ?_⟩
  · show F (0, s) = _
    simp only [hF, Icc.coe_zero, zero_div, add_zero]
    rfl
  rw [← hφ]
  congr 1
  refine congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e))
    (Quotient.sound ⟨⟨⟨⟨F, hFc⟩, fun s => rfl, hFp⟩, fun τ s hs => ?_⟩⟩)
  show F (τ, s) = F (0, s)
  rw [hend τ s (by simpa using hs), hend 0 s (by simpa using hs)]

end DefectTQFT.SurgeryHQFT.OpenBook
