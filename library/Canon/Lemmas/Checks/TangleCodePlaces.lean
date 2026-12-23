import Canon.Tangle.Presents
import Canon.Lemmas.Tangle.DiagramIsotopyCrossings
import Canon.Lemmas.Tangle.EventChain
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Topology.LogChange

/-!
# The code of a plane diagram and the places of its pieces

The code `TangleB.PD` of a plane diagram keeps the crossings, the arcs and the end points, and of
a closed component without crossings only that it is there.  Here a vertical strand with a round
circle to its left and the same strand with the circle to its right are shown to have one code,
although no isotopy of plane diagrams leads from one picture to the other: the circle would have
to cross the strand.
-/

open Set Complex
open scoped ContDiff unitInterval

namespace Checks.TangleCodePlaces

open TangleB

/-- The tangle made of the upward strand over the point `4` and of the round circle of radius `1`
about the point `(x, 0, 2)`, for `x = 2` (on the left of the strand) or `x = 6` (on its right), in
the box of width `8` and height `4`. -/
noncomputable def strandBesideCircle (x : ℝ) (hx : x = 2 ∨ x = 6) : TangleB 1 1 where
  width := 8
  height := 4
  width_pos := by norm_num
  height_pos := by norm_num
  arc := fun _ => Curve.strand 4 4 false
  circle := fun _ => Curve.circle x 2 1
  arc_contDiff := fun _ => Curve.contDiff_strand 4 4 false
  circle_contDiff := fun _ => Curve.contDiff_circle x 2 1
  circle_periodic := fun _ => Curve.circle_periodic x 2 1
  arc_deriv_ne_zero := fun _ t _ => Curve.deriv_strand_ne_zero 4 (by norm_num) false t
  circle_deriv_ne_zero := fun _ t => Curve.deriv_circle_ne_zero x 2 one_ne_zero t
  arc_injective := fun i i' _ _ _ _ e =>
    ⟨Subsingleton.elim i i', ((Curve.strand_eq_iff (by norm_num) false).1 e).2⟩
  circle_injective := fun j j' _ ht _ ht' e =>
    ⟨Subsingleton.elim j j', Curve.circle_injOn x 2 one_ne_zero ht ht' e⟩
  arc_ne_circle := fun _ _ t _ t' e => by
    have h1 := Curve.circle_fst_mem_Icc x 2 1 t'
    rw [← e, Curve.strand_fst, abs_one] at h1
    rcases hx with rfl | rfl <;> norm_num at h1
  arc_mem_openBox := fun _ t ht => by
    obtain ⟨h1, h2⟩ := Curve.strand_snd_snd_mem_Ioo 4 (h := 4) (by norm_num) false ht
    exact ⟨by simp, by norm_num, by simp, by simp, h1, h2⟩
  circle_mem_openBox := fun _ t => by
    obtain ⟨h1, h2⟩ := Curve.circle_fst_mem_Icc x 2 1 t
    obtain ⟨h3, h4⟩ := Curve.circle_snd_snd_mem_Icc x 2 1 t
    rw [abs_one] at h1 h2 h3 h4
    refine ⟨?_, ?_, by simp, by simp, by linarith, by linarith⟩ <;>
      rcases hx with rfl | rfl <;> linarith
  arc_zero_mem := fun _ => by
    rw [Curve.strand_zero]
    exact ⟨by norm_num, by norm_num, rfl, by simp⟩
  arc_one_mem := fun _ => by
    rw [Curve.strand_one]
    exact ⟨by norm_num, by norm_num, rfl, by simp⟩

/-- The points of the strand and of its circle: those of the strand stand over `4`, and those of
the circle keep away from the strand and from the faces of the box. -/
theorem mem_carrier_strandBesideCircle {x : ℝ} {hx : x = 2 ∨ x = 6} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ (strandBesideCircle x hx).carrier) :
    p.2.1 = 0 ∧ ((4 - p.1) * (4 - x) = 0 ∨
      2 ≤ (4 - p.1) * (4 - x) ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 3) := by
  rcases hp with hp | hp
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    exact ⟨rfl, Or.inl (by simp [strandBesideCircle])⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨h1, h2⟩ := Curve.circle_fst_mem_Icc x 2 1 t
    obtain ⟨h3, h4⟩ := Curve.circle_snd_snd_mem_Icc x 2 1 t
    rw [abs_one] at h1 h2 h3 h4
    refine ⟨rfl, Or.inr ⟨?_, by simp only [strandBesideCircle]; linarith,
      by simp only [strandBesideCircle]; linarith⟩⟩
    simp only [strandBesideCircle]
    rcases hx with rfl | rfl <;> linarith

/-- A tangle with the image of the strand and its circle has its arc over `4` and its closed
curve on the side of the circle. -/
theorem strandBesideCircle_sides {x : ℝ} {hx : x = 2 ∨ x = 6} {S : TangleB 1 1} (hh : S.height = 4)
    (hS : S.carrier = (strandBesideCircle x hx).carrier) :
    (∀ t ∈ Icc (0 : ℝ) 1, (S.arc 0 t).1 = 4) ∧ ∀ t, 0 < (4 - (S.circle 0 t).1) * (4 - x) := by
  have hx0 : 4 - x ≠ 0 := by rcases hx with rfl | rfl <;> norm_num
  have harc : ∀ t ∈ Icc (0 : ℝ) 1, S.arc 0 t ∈ (strandBesideCircle x hx).carrier := fun t ht =>
    hS ▸ Or.inl (mem_iUnion.2 ⟨0, t, ht, rfl⟩)
  have hcirc : ∀ t, S.circle 0 t ∈ (strandBesideCircle x hx).carrier := fun t =>
    hS ▸ Or.inr (mem_iUnion.2 ⟨0, t, rfl⟩)
  -- a continuous curve in the image stays on the strand or on the circle
  have key : ∀ γ : ℝ → ℝ × ℝ × ℝ, Continuous γ → ∀ J : Set ℝ, IsPreconnected J →
      (∀ t ∈ J, γ t ∈ (strandBesideCircle x hx).carrier) → ∀ t ∈ J, ∀ u ∈ J,
      (4 - (γ t).1) * (4 - x) = 0 → (4 - (γ u).1) * (4 - x) = 0 := by
    intro γ hγ J hJ hmem t ht u hu h0
    by_contra h
    have h2 : 2 ≤ (4 - (γ u).1) * (4 - x) :=
      ((mem_carrier_strandBesideCircle (hmem u hu)).2.resolve_left h).1
    have hc : ContinuousOn (fun t => (4 - (γ t).1) * (4 - x)) J := by fun_prop
    obtain ⟨v, hv, hv1⟩ := hJ.intermediate_value ht hu hc
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by rw [h0]; norm_num, by linarith⟩)
    replace hv1 : (4 - (γ v).1) * (4 - x) = 1 := hv1
    rcases (mem_carrier_strandBesideCircle (hmem v hv)).2 with h3 | ⟨h3, -⟩
    · rw [h3] at hv1
      norm_num at hv1
    · rw [hv1] at h3
      norm_num at h3
  have h0 : (4 - (S.arc 0 0).1) * (4 - x) = 0 := by
    rcases (mem_carrier_strandBesideCircle (harc 0 ⟨le_rfl, zero_le_one⟩)).2 with h | ⟨-, h1, h2⟩
    · exact h
    · rcases (S.arc_zero_mem 0).2.2.2 with h | h
      · rw [h] at h1
        norm_num at h1
      · rw [h, hh] at h2
        norm_num at h2
  have harc4 : ∀ t ∈ Icc (0 : ℝ) 1, (S.arc 0 t).1 = 4 := by
    intro t ht
    have h := key _ (S.arc_contDiff 0).continuous _ isPreconnected_Icc harc 0
      ⟨le_rfl, zero_le_one⟩ t ht h0
    have := (mul_eq_zero.1 h).resolve_right hx0
    linarith
  refine ⟨harc4, fun t => ?_⟩
  rcases (mem_carrier_strandBesideCircle (hcirc t)).2 with h | ⟨h, -⟩
  · exfalso
    have hall : ∀ u, (4 - (S.circle 0 u).1) * (4 - x) = 0 := fun u =>
      key _ (S.circle_contDiff 0).continuous univ isPreconnected_univ (fun u _ => hcirc u) t
        trivial u trivial h
    have hp : Curve.circle x 2 1 0 ∈ S.carrier :=
      hS ▸ Or.inr (mem_iUnion.2 ⟨0, 0, rfl⟩)
    have h1 : (4 - (Curve.circle x 2 1 0).1) * (4 - x) = 0 := by
      rcases hp with hp | hp
      · obtain ⟨i, u, hu, e⟩ := mem_iUnion.1 hp
        rw [← e, Subsingleton.elim i 0, harc4 u hu]
        ring
      · obtain ⟨j, u, e⟩ := mem_iUnion.1 hp
        rw [← e, Subsingleton.elim j 0]
        exact hall u
    rcases hx with rfl | rfl <;> norm_num at h1
  · linarith

/-- No isotopy of plane diagrams takes the circle from the left of the strand to its right: the
angle through which the strand is seen from a point of the circle would have to vanish. -/
theorem not_diagramIsotopic_strandBesideCircle :
    ¬ (strandBesideCircle 2 (Or.inl rfl)).DiagramIsotopic
      (strandBesideCircle 6 (Or.inr rfl)) := by
  rintro ⟨-, -, F, hF, hE, hG, -, hh, h0, h1⟩
  -- the members of the family have no crossings
  have hh0 : (F 0).height = 4 := hh
  have hh1 : (F 1).height = 4 := (hF.height_eq 1 0).trans hh0
  have hcr0 : (F 0).crossings = ∅ := crossings_eq_empty_of_planar fun p hp =>
    (mem_carrier_strandBesideCircle (h0 ▸ hp)).1
  have hcr : ∀ s : I, (F s).crossings = ∅ := fun s => by
    have h := diagramIsotopic_of_forall_hasGenericProjection hF hE s.2.1 fun u _ => hG u
    rw [← not_nonempty_iff_eq_empty, ← h.crossings_nonempty_iff, hcr0]
    exact not_nonempty_empty
  -- the strand, seen from a point of the circle
  let G : I × I → ℂ := fun p =>
    ((((F p.1).arc 0 p.2).1 - ((F p.1).circle 0 0).1 : ℝ) : ℂ) +
      ((((F p.1).arc 0 p.2).2.2 - ((F p.1).circle 0 0).2.2 : ℝ) : ℂ) * Complex.I
  have hGre : ∀ p, (G p).re = ((F p.1).arc 0 p.2).1 - ((F p.1).circle 0 0).1 := fun p => by
    simp [G]
  have hGim : ∀ p, (G p).im = ((F p.1).arc 0 p.2).2.2 - ((F p.1).circle 0 0).2.2 := fun p => by
    simp [G]
  have hGc : Continuous G := by
    have ha : Continuous fun p : I × I => (F p.1).arc 0 p.2 :=
      (hF.contDiff_arc 0).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
    have hc : Continuous fun p : I × I => (F p.1).circle 0 0 :=
      (hF.contDiff_circle 0).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
    fun_prop
  have hGne : ∀ p, G p ≠ 0 := by
    intro p hp
    have e1 : ((F p.1).arc 0 p.2).1 = ((F p.1).circle 0 0).1 := by
      have := hGre p
      rw [hp, Complex.zero_re] at this
      linarith
    have e2 : ((F p.1).arc 0 p.2).2.2 = ((F p.1).circle 0 0).2.2 := by
      have := hGim p
      rw [hp, Complex.zero_im] at this
      linarith
    have hmem : proj ((F p.1).circle 0 0) ∈ (F p.1).crossings :=
      ⟨_, Or.inl (mem_iUnion.2 ⟨0, p.2, p.2.2, rfl⟩), _, Or.inr (mem_iUnion.2 ⟨0, 0, rfl⟩),
        (F p.1).arc_ne_circle 0 0 _ p.2.2 0, Prod.ext e1 e2, rfl⟩
    rw [hcr p.1] at hmem
    exact hmem
  obtain ⟨L, hL, hexp⟩ := Complex.exists_continuous_log_square hGc hGne
  let θ : I → ℝ := fun s => (L (s, 1) - L (s, 0)).im
  have hθ : Continuous θ := by fun_prop
  -- the ends of the strand lie below and above the point of the circle
  obtain ⟨ha0, hc0⟩ := strandBesideCircle_sides hh0 h0
  obtain ⟨ha1, hc1⟩ := strandBesideCircle_sides hh1 h1
  have hbox : ∀ s : I, 0 < ((F s).circle 0 0).2.2 ∧ ((F s).circle 0 0).2.2 < 4 := fun s => by
    obtain ⟨-, -, -, -, h5, h6⟩ := (F s).circle_mem_openBox 0 0
    rw [hF.height_eq s 0, hh0] at h6
    exact ⟨h5, h6⟩
  have hends : (∀ s : I, (G (s, 0)).im < 0 ∧ 0 < (G (s, 1)).im) ∨
      ∀ s : I, (G (s, 1)).im < 0 ∧ 0 < (G (s, 0)).im := by
    have e0 : ∀ s : I, (G (s, 0)).im = ((F 0).arc 0 0).2.2 - ((F s).circle 0 0).2.2 := fun s => by
      rw [hGim, ← (hE s 0).1]
      rfl
    have e1 : ∀ s : I, (G (s, 1)).im = ((F 0).arc 0 1).2.2 - ((F s).circle 0 0).2.2 := fun s => by
      rw [hGim, ← (hE s 0).2]
      rfl
    have hne : ((F 0).arc 0 0).2.2 ≠ ((F 0).arc 0 1).2.2 := fun h => by
      have h2 : (F 0).arc 0 0 = (F 0).arc 0 1 :=
        Prod.ext ((ha0 0 ⟨le_rfl, zero_le_one⟩).trans (ha0 1 ⟨zero_le_one, le_rfl⟩).symm)
          (Prod.ext (((F 0).arc_zero_mem 0).2.2.1.trans ((F 0).arc_one_mem 0).2.2.1.symm) h)
      exact zero_ne_one ((F 0).arc_injective 0 0 0 ⟨le_rfl, zero_le_one⟩ 1
        ⟨zero_le_one, le_rfl⟩ h2).2
    rcases ((F 0).arc_zero_mem 0).2.2.2 with h2 | h2 <;>
      rcases ((F 0).arc_one_mem 0).2.2.2 with h3 | h3
    · exact absurd (h2.trans h3.symm) hne
    · refine Or.inl fun s => ?_
      rw [e0, e1, h2, h3, hh0]
      constructor <;> linarith [(hbox s).1, (hbox s).2]
    · refine Or.inr fun s => ?_
      rw [e0, e1, h2, h3, hh0]
      constructor <;> linarith [(hbox s).1, (hbox s).2]
    · exact absurd (h2.trans h3.symm) hne
  -- so the angle never vanishes
  have hθ0 : ∀ s, θ s ≠ 0 := by
    intro s hs
    have h2 : G (s, 1) = (Real.exp (L (s, 1) - L (s, 0)).re : ℂ) * G (s, 0) := by
      rw [← hexp, ← hexp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have h3 : ((L (s, 1) - L (s, 0)).re : ℂ) = L (s, 1) - L (s, 0) :=
        Complex.ext (by simp) (by simpa [θ] using hs.symm)
      rw [h3]
      ring
    have h3 : (G (s, 1)).im = Real.exp (L (s, 1) - L (s, 0)).re * (G (s, 0)).im := by
      rw [h2, Complex.im_ofReal_mul]
    have h4 := Real.exp_pos (L (s, 1) - L (s, 0)).re
    rcases hends with h | h
    · nlinarith [h s]
    · nlinarith [h s]
  -- but it has opposite signs at the two ends of the isotopy
  have harg : ∀ (s : I) (c : ℂ), (∀ t : I, 0 < (Complex.exp c * G (s, t)).re) →
      θ s = (Complex.exp c * G (s, 1)).arg - (Complex.exp c * G (s, 0)).arg := by
    intro s c hc
    have h2 : Continuous fun t : I => Complex.exp c * G (s, t) := by fun_prop
    have h3 := Complex.logChange_of_mem_slitPlane h2 fun t => Or.inl (hc t)
    rw [Complex.logChange_eq (ℓ := fun t : I => c + L (s, t)) (by fun_prop)
      fun t => by rw [Complex.exp_add, hexp]] at h3
    have h4 := congrArg Complex.im h3
    simp only [Complex.sub_im, Complex.add_im, Complex.log_im] at h4
    simp only [θ, Complex.sub_im]
    linarith
  have h2 : θ 0 = (G (0, 1)).arg - (G (0, 0)).arg := by
    have h := harg 0 0 fun t => by
      rw [Complex.exp_zero, one_mul, hGre]
      have := ha0 t t.2
      have := hc0 0
      simp only [Icc.coe_zero]
      linarith
    simpa using h
  have h3 : θ 1 = (-G (1, 1)).arg - (-G (1, 0)).arg := by
    have h := harg 1 (Real.pi * Complex.I) fun t => by
      rw [Complex.exp_pi_mul_I, neg_one_mul, Complex.neg_re, hGre]
      have := ha1 t t.2
      have := hc1 0
      simp only [Icc.coe_one]
      linarith
    simpa [Complex.exp_pi_mul_I] using h
  have h4 : ∃ s, θ s = 0 := by
    rcases hends with h | h
    · refine mem_range_of_exists_le_of_exists_ge hθ ⟨1, ?_⟩ ⟨0, ?_⟩
      · rw [h3]
        have := Complex.arg_neg_iff.2 (show (-G (1, 1)).im < 0 by
          rw [Complex.neg_im]
          linarith [(h 1).2])
        have := Complex.arg_nonneg_iff.2 (show 0 ≤ (-G (1, 0)).im by
          rw [Complex.neg_im]
          linarith [(h 1).1])
        linarith
      · rw [h2]
        have := Complex.arg_neg_iff.2 (h 0).1
        have := Complex.arg_nonneg_iff.2 (h 0).2.le
        linarith
    · refine mem_range_of_exists_le_of_exists_ge hθ ⟨0, ?_⟩ ⟨1, ?_⟩
      · rw [h2]
        have := Complex.arg_neg_iff.2 (h 0).1
        have := Complex.arg_nonneg_iff.2 (h 0).2.le
        linarith
      · rw [h3]
        have := Complex.arg_neg_iff.2 (show (-G (1, 0)).im < 0 by
          rw [Complex.neg_im]
          linarith [(h 1).2])
        have := Complex.arg_nonneg_iff.2 (show 0 ≤ (-G (1, 1)).im by
          rw [Complex.neg_im]
          linarith [(h 1).1])
        linarith
  obtain ⟨s, hs⟩ := h4
  exact hθ0 s hs

/-- **The code of a plane diagram does not tell the places of its pieces.**  The strand with the
circle on its left and the strand with the circle on its right are in generic position, with the
same end points in the same box, and have the same code; but their plane diagrams are not
isotopic. -/
theorem exists_presents_not_diagramIsotopic :
    ∃ (P : PD 1 1) (o : P.Orientation) (T T' : TangleB 1 1), P.Presents o T ∧ P.Presents o T' ∧
      T.width = T'.width ∧ T.height = T'.height ∧ T.endPoint = T'.endPoint ∧
        ¬ T.DiagramIsotopic T' := by
  let P : PD 1 1 :=
    { numCrossings := 0
      edge := Sum.elim (fun x => x.1.elim0) fun e => Sum.inr e.swap
      edge_edge := by decide
      edge_ne := by decide
      oddOver := fun c => c.elim0
      loops := 1 }
  let o : P.Orientation :=
    { out := Sum.elim (fun x => x.1.elim0) Sum.isLeft
      out_edge := by decide
      out_opp := fun x => x.1.elim0
      loopDir := fun _ => true }
  have key : ∀ (x : ℝ) (hx : x = 2 ∨ x = 6), P.Presents o (strandBesideCircle x hx) := by
    intro x hx
    have hcr : (strandBesideCircle x hx).crossings = ∅ :=
      crossings_eq_empty_of_planar fun p hp => (mem_carrier_strandBesideCircle hp).1
    have hgen : (strandBesideCircle x hx).HasGenericProjection := by
      refine hasGenericProjection_of_planar (fun p hp => (mem_carrier_strandBesideCircle hp).1) ?_
      rintro j (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
      · exact ⟨by simp [strandBesideCircle, Curve.deriv_strand],
          (strandBesideCircle x hx).arc_deriv_ne_zero i t ht⟩
      · exact ⟨by simp [strandBesideCircle, Curve.deriv_circle],
          (strandBesideCircle x hx).circle_deriv_ne_zero k t⟩
    refine ⟨hgen, fun _ => Sum.inl 0,
      Sum.elim (fun x => x.1.elim0) fun e => if e.isLeft then 0 else 1, fun x => x.1.elim0, ?_,
      fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | e | e)
      · exact x.1.elim0
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · rw [hcr]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun x hx => absurd hx (notMem_empty x)⟩
    · exact fun i => ⟨(0, false), rfl, rfl, rfl, by
        simp [endPoint, strandBesideCircle, Curve.strand]⟩
    · exact Subsingleton.strictMono _
    · rintro ⟨i, b⟩ h
      refine ⟨0, ?_⟩
      cases b
      · exact congrArg (fun i => (strandBesideCircle x hx).arc i 0) (Subsingleton.elim 0 i)
      · simp [endPoint, strandBesideCircle, Curve.strand] at h
    · exact fun i => ⟨(0, true), rfl, rfl, rfl, by
        simp [endPoint, strandBesideCircle, Curve.strand]⟩
    · exact Subsingleton.strictMono _
    · rintro ⟨i, b⟩ h
      refine ⟨0, ?_⟩
      cases b
      · simp [endPoint, strandBesideCircle, Curve.strand] at h
      · exact congrArg (fun i => (strandBesideCircle x hx).arc i 1) (Subsingleton.elim 0 i)
    · rintro (x | e | e) hd
      · exact x.1.elim0
      · exact ⟨1, one_pos, rfl, (zero_add (1 : ℝ)).symm,
          fun θ _ => by rw [hcr]; exact notMem_empty _⟩
      · exact absurd hd (by simp [o])
    · simp [P, hcr]
  exact ⟨P, o, _, _, key 2 _, key 6 _, rfl, rfl, rfl, not_diagramIsotopic_strandBesideCircle⟩

end Checks.TangleCodePlaces
