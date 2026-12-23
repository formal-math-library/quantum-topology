/-
The surgery map of the clasp: an explicit map realising surgery on the standard tree clasper with
one edge, and its values on the strands through the two disk-leaves.
-/
import Canon.Lemmas.Clasper.HopfClasp.Coordinates

/-!
# The surgery map of the clasp

The two cores of the standard tree clasper with one edge are the core `K₁` of `Clasper.stdTube`
and its image `K₂` under the half turn `Clasper.stdFlip false`; they form a Hopf link, each with
the framing `0`.  Surgery along it gives the space back.  This file constructs a map that
realises the surgery, in the form that `Clasper.GraphClasper.IsSurgeryMap` asks for, and
describes it by formulas where the strands of a link run.

* `Clasper.claspSurgery`: the map.  In the coordinates `Clasper.claspXi` around `K₁`, in which
  `K₂` is the circle `v = 4`, it is the slide `Clasper.claspSlide`, which moves the circle
  `v = 4` onto the circle `v = 0`; off the image of the coordinates it is the identity.
* `Clasper.claspNu`: the two new solid tori.  The first, `Clasper.claspNuOne`, is the image of
  the thin tube around `K₁` under the slide.  The second, `Clasper.claspNuTwo`, is a tube around
  `K₁` itself: the surgery map sends the standard tube around `K₂`, punctured along `K₂`, onto
  this tube punctured along `K₁`.
* `Clasper.claspSurgery_spec`: the map is the identity outside a compact subset of the
  neighbourhood of the clasper and an orientation-preserving smooth embedding of the complement
  of the two cores, whose image is the complement of the cores of the new solid tori; on each
  standard tube `T` it is
  `claspSurgery (T (t, r e^{iφ})) = claspNu x (-φ, r e^{it})`, so that the meridians of the old
  solid torus become the longitudes of the new one, reversed, and its longitudes become the
  meridians.
* `Clasper.claspSurgery_of_re_le`: the map fixes the points with `Re ζ ≤ 2` outside the thin
  tube around `K₁`, in particular every strand through the first disk-leaf.
* `Clasper.claspSurgery_stdFlip_stdTube`: a small meridian circle of `K₂`, which is what a
  strand through the second disk-leaf is up to homotopy in the complement of the cores, is
  carried to a parallel of `K₁`, which runs once around the first disk-leaf.

The existence of a surgery map for the clasp is also proved, by another construction, in
`Canon.Lemmas.Clasper.ClaspSurgery` (`Clasper.exists_hopfClasp_surgeryMap`); the map of this file
is given by formulas, from which the image of a link can be read off.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-! ### The surgery map -/

/-- The surgery map of the clasp: in the coordinates `claspXi` it is the slide, and it is the
identity off their image. -/
def claspSurgery (q : ℝ × ℂ) : ℝ × ℂ :=
  open Classical in
  if h : ∃ p ∈ claspDom, claspXi p = q then claspXi (claspSlide (Classical.choose h)) else q

theorem claspSlide_snd_congr {p q : ℝ × ℂ} (h : p.2 = q.2) :
    (claspSlide p).2 = (claspSlide q).2 :=
  Complex.ext (by rw [claspSlide_snd_re, claspSlide_snd_re, h])
    (by rw [claspSlide_snd_im, claspSlide_snd_im, h])

theorem claspSlide_snd_inj {p q : ℝ × ℂ} (h : (claspSlide p).2 = (claspSlide q).2) : p.2 = q.2 := by
  have h1 : claspSlide (q.1, p.2) = claspSlide q :=
    Prod.ext rfl ((claspSlide_snd_congr (p := (q.1, p.2)) (q := p) rfl).trans h)
  have h2 := claspSlide_injective h1
  have h3 : ((q.1, p.2) : ℝ × ℂ).2 = q.2 := congrArg Prod.snd h2
  exact h3

theorem claspSurgery_claspXi {p : ℝ × ℂ} (hp : p ∈ claspDom) :
    claspSurgery (claspXi p) = claspXi (claspSlide p) := by
  have h : ∃ p' ∈ claspDom, claspXi p' = claspXi p := ⟨p, hp, rfl⟩
  rw [claspSurgery, dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  obtain ⟨e, n, hn⟩ := claspXi_inj hp h1 h2.symm
  have h3 : claspSlide (Classical.choose h) =
      ((claspSlide p).1 + n * (2 * Real.pi), (claspSlide p).2) :=
    Prod.ext hn (claspSlide_snd_congr e.symm)
  rw [h3, claspXi_add_int]

theorem claspSurgery_of_not_mem {q : ℝ × ℂ} (h : ¬∃ p ∈ claspDom, claspXi p = q) :
    claspSurgery q = q := dif_neg h

/-- The cores of the two standard tubes of the clasp. -/
def claspCores : Set (ℝ × ℂ) :=
  GraphClasper.tubeCores fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube

theorem mem_claspCores {q : ℝ × ℂ} :
    q ∈ claspCores ↔
      (∃ t : ℝ, stdTube (t, 0) = q) ∨ ∃ t : ℝ, stdFlip false (stdTube (t, 0)) = q := by
  simp only [claspCores, GraphClasper.tubeCores, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨⟨i, b⟩, t, ht⟩
    cases b
    · exact Or.inl ⟨t, by simpa using ht⟩
    · exact Or.inr ⟨t, by simpa using ht⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨(0, false), t, by simpa using ht⟩
    · exact ⟨(0, true), t, by simpa using ht⟩

theorem four_mem_claspRegion : (4 : ℂ) ∈ claspRegion :=
  Or.inr ⟨by norm_num, by norm_num, by norm_num⟩

/-- The second core is the circle `v = 4` of the coordinates `claspXi`. -/
theorem claspXi_four (s : ℝ) : claspXi (s, 4) = stdFlip false (stdTube (Real.pi + s, 0)) := by
  have := claspXi_four_add s (w := 0) (by norm_num)
  rwa [mul_zero, add_zero] at this

theorem claspXi_snd_eq_four {p : ℝ × ℂ} (hp : p ∈ claspDom) {t : ℝ}
    (h : claspXi p = stdFlip false (stdTube (t, 0))) : p.2 = 4 := by
  have h4 : ((t - Real.pi, (4 : ℂ)) : ℝ × ℂ) ∈ claspDom := ⟨by norm_num, four_mem_claspRegion⟩
  have h5 : claspXi p = claspXi (t - Real.pi, 4) := by
    rw [claspXi_four, h]
    congr 3
    ring
  exact (claspXi_inj hp h4 h5).1

theorem claspXi_not_mem_cores {p : ℝ × ℂ} (hp : p ∈ claspDom) (h4 : p.2 ≠ 4) :
    claspXi p ∉ claspCores := by
  rw [mem_claspCores]
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · exact claspXi_ne_core hp t ht.symm
  · exact h4 (claspXi_snd_eq_four hp ht.symm)

theorem claspSlide_mem_claspDom {p : ℝ × ℂ} (hp : p.2 ∈ claspRegion) (h4 : p.2 ≠ 4) :
    claspSlide p ∈ claspDom :=
  ⟨fun h => h4 (claspSlide_snd_eq_zero_iff.1 h), claspSlide_mem_claspRegion hp⟩

theorem smoothPosAt_id (q : ℝ × ℂ) : SmoothPosAt id q := by
  refine ⟨contDiffAt_id, ?_⟩
  rw [fderiv_id]
  have : (ContinuousLinearMap.id ℝ (ℝ × ℂ)).det = 1 := LinearMap.det_id
  rw [this]
  exact one_pos

/-! ### The support of the surgery map -/

theorem isCompact_slideBox_inter : IsCompact {v : ℂ | v ∈ slideBox ∧ 1 ≤ ‖v‖} := by
  have hre : Continuous fun v : ℂ => v.re := Complex.continuous_re
  have him : Continuous fun v : ℂ => |v.im| := Complex.continuous_im.abs
  have hcl : IsClosed {v : ℂ | v ∈ slideBox ∧ 1 ≤ ‖v‖} :=
    ((isClosed_le continuous_const hre).inter ((isClosed_le hre continuous_const).inter
      (isClosed_le him continuous_const))).inter (isClosed_le continuous_const continuous_norm)
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 6)).subset ?_)
  rintro v ⟨⟨h1, h2, h3⟩, -⟩
  rw [mem_closedBall_zero_iff]
  have h3' := abs_le.1 h3
  have : ‖v‖ ≤ |v.re| + |v.im| := Complex.norm_le_abs_re_add_abs_im v
  have : |v.re| ≤ 5 := abs_le.2 ⟨by linarith, h2⟩
  linarith

/-- The surgery map moves only points of a compact set, which lies in the union of the image
of the coordinates `claspXi` and the first core. -/
theorem exists_isCompact_claspSurgery :
    ∃ S : Set (ℝ × ℂ), IsCompact S ∧ (∀ q, claspSurgery q ≠ q → q ∈ S) ∧
      ∀ q ∈ S, (∃ p ∈ claspDom, claspXi p = q) ∨ ∃ t : ℝ, stdTube (t, 0) = q := by
  set A : Set (ℝ × ℂ) := Set.Icc 0 (2 * Real.pi) ×ˢ {v : ℂ | v ∈ slideBox ∧ 1 ≤ ‖v‖} with hA
  set B : Set (ℝ × ℂ) := {q | q.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ ‖q.2‖ ≤ 1 ∧
    (‖q.2‖ : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I) ∈ slideBox} with hB
  have hAdom : ∀ p ∈ A, p ∈ claspDom := fun p hp =>
    ⟨fun h => by
      have := hp.2.2
      rw [h, norm_zero] at this
      linarith, slideBox_subset_claspRegion hp.2.1⟩
  have hAc : IsCompact (claspXi '' A) := by
    refine (isCompact_Icc.prod isCompact_slideBox_inter).image_of_continuousOn fun p hp => ?_
    exact (smoothPosAt_claspXi (hAdom p hp)).continuousAt.continuousWithinAt
  have hBc : IsCompact (stdTube '' B) := by
    have hcl : IsClosed {q : ℝ × ℂ | (‖q.2‖ : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I) ∈
        slideBox} := by
      have hc : Continuous fun q : ℝ × ℂ =>
          (‖q.2‖ : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I) := by fun_prop
      have hre : Continuous fun v : ℂ => v.re := Complex.continuous_re
      have him : Continuous fun v : ℂ => |v.im| := Complex.continuous_im.abs
      have hsb : IsClosed slideBox :=
        (isClosed_le continuous_const hre).inter ((isClosed_le hre continuous_const).inter
          (isClosed_le him continuous_const))
      exact hsb.preimage hc
    have hB' : B = (Set.Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : ℂ) 1) ∩
        {q : ℝ × ℂ | (‖q.2‖ : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I) ∈ slideBox} := by
      ext q
      simp only [hB, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, mem_closedBall_zero_iff]
      tauto
    rw [hB']
    exact ((isCompact_Icc.prod (isCompact_closedBall 0 1)).inter_right hcl).image
      contDiff_stdTube.continuous
  refine ⟨claspXi '' A ∪ stdTube '' B, hAc.union hBc, ?_, ?_⟩
  · intro q hq
    by_cases h : ∃ p ∈ claspDom, claspXi p = q
    · obtain ⟨p, hp, rfl⟩ := h
      rw [claspSurgery_claspXi hp] at hq
      have hbox : p.2 ∈ slideBox := by
        by_contra hb
        exact hq (by rw [claspSlide_of_not_mem hb])
      by_cases hn : 1 ≤ ‖p.2‖
      · left
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        refine ⟨(p.1 + (-⌊p.1 / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi), p.2), ⟨⟨?_, ?_⟩, hbox, hn⟩,
          claspXi_add_int _ _ _⟩
        · have := Int.floor_le (p.1 / (2 * Real.pi))
          rw [le_div_iff₀ hpi] at this
          push_cast
          show 0 ≤ p.1 + -(⌊p.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
          linarith
        · have := Int.lt_floor_add_one (p.1 / (2 * Real.pi))
          rw [div_lt_iff₀ hpi] at this
          push_cast
          show p.1 + -(⌊p.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi
          linarith
      · right
        have hn' := not_le.1 hn
        rw [claspXi_eq_polar (by linarith)]
        refine ⟨(Complex.arg p.2, (‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))),
          ⟨⟨(Complex.neg_pi_lt_arg p.2).le, Complex.arg_le_pi p.2⟩, ?_, ?_⟩, rfl⟩
        · show ‖(‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))‖ ≤ 1
          rw [norm_claspPolar_arg]
          exact hn'.le
        · show (‖(‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))‖ : ℂ) *
            Complex.exp ((Complex.arg p.2 : ℂ) * Complex.I) ∈ slideBox
          rw [norm_claspPolar_arg, Complex.norm_mul_exp_arg_mul_I]
          exact hbox
    · exact absurd (claspSurgery_of_not_mem h) hq
  · rintro q (⟨p, hp, rfl⟩ | ⟨⟨t, w⟩, ⟨-, hw1, hw2⟩, rfl⟩)
    · exact Or.inl ⟨p, hAdom p hp, rfl⟩
    · rcases eq_or_ne w 0 with rfl | hw0
      · exact Or.inr ⟨t, rfl⟩
      · left
        have hr : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have hw1' : ‖w‖ ≤ 1 := hw1
        have hnorm : ‖(‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = ‖w‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
        refine ⟨(-Complex.arg w, (‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)), ⟨?_, ?_⟩, ?_⟩
        · show (‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0
          rw [← norm_pos_iff, hnorm]
          exact hr
        · left
          show ‖(‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 21 / 20
          rw [hnorm]
          linarith
        · rw [claspXi_eq_polar (by
            show ‖(‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 21 / 20
            rw [hnorm]
            linarith), claspPolar_mul_exp hr]
          have : -(((-Complex.arg w : ℝ) : ℂ) * Complex.I) = (Complex.arg w : ℂ) * Complex.I := by
            push_cast
            ring
          rw [this, Complex.norm_mul_exp_arg_mul_I]

/-- The surgery map of the clasp is the identity outside a compact subset of the neighbourhood
`diskLeafDomain ∪ stdFlip false '' diskLeafDomain` of the standard one-edge clasper. -/
theorem exists_isCompact_claspSurgery_nhd :
    ∃ K : Set (ℝ × ℂ), IsCompact K ∧ K ⊆ diskLeafDomain ∪ stdFlip false '' diskLeafDomain ∧
      ∀ q, q ∉ K → claspSurgery q = q := by
  obtain ⟨S, hS, hmove, hsub⟩ := exists_isCompact_claspSurgery
  refine ⟨S, hS, fun q hq => ?_, fun q hq => by_contra fun h => hq (hmove q h)⟩
  rcases hsub q hq with ⟨p, hp, rfl⟩ | ⟨t, rfl⟩
  · exact claspXi_mem hp
  · exact Or.inl (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1.1

theorem claspXi_mem_cores_of_four {p : ℝ × ℂ} (h4 : p.2 = 4) : claspXi p ∈ claspCores := by
  have : p = (p.1, 4) := Prod.ext rfl h4
  rw [this, claspXi_four]
  exact mem_claspCores.2 (Or.inr ⟨_, rfl⟩)

/-- The surgery map is smooth with positive Jacobian off the two cores. -/
theorem smoothPosAt_claspSurgery {q : ℝ × ℂ} (hq : q ∉ claspCores) :
    SmoothPosAt claspSurgery q := by
  by_cases h : ∃ p ∈ claspDom, claspXi p = q
  · obtain ⟨p, hp, rfl⟩ := h
    have h4 : p.2 ≠ 4 := fun h4 => hq (claspXi_mem_cores_of_four h4)
    have hs : claspSlide p ∈ claspDom := claspSlide_mem_claspDom hp.2 h4
    refine SmoothPosAt.of_comp (smoothPosAt_claspXi hp)
      (SmoothPosAt.comp (smoothPosAt_claspXi hs) (smoothPosAt_claspSlide p)) ?_
    filter_upwards [isOpen_claspDom.mem_nhds hp] with z hz
    exact claspSurgery_claspXi hz
  · obtain ⟨S, hSc, hS1, hS2⟩ := exists_isCompact_claspSurgery
    have hqS : q ∉ S := fun hqS => by
      rcases hS2 q hqS with h' | ⟨t, ht⟩
      · exact h h'
      · exact hq (mem_claspCores.2 (Or.inl ⟨t, ht⟩))
    refine (smoothPosAt_id q).congr ?_
    filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hqS] with z hz
    by_contra hne
    exact hz (hS1 z fun h => hne h.symm)

/-- The surgery map is injective off the two cores. -/
theorem injOn_claspSurgery : Set.InjOn claspSurgery claspCoresᶜ := by
  intro q hq q' hq' heq
  by_cases h : ∃ p ∈ claspDom, claspXi p = q
  · obtain ⟨p, hp, rfl⟩ := h
    have h4 : p.2 ≠ 4 := fun h4 => hq (claspXi_mem_cores_of_four h4)
    by_cases h' : ∃ p' ∈ claspDom, claspXi p' = q'
    · obtain ⟨p', hp', rfl⟩ := h'
      have h4' : p'.2 ≠ 4 := fun h4 => hq' (claspXi_mem_cores_of_four h4)
      rw [claspSurgery_claspXi hp, claspSurgery_claspXi hp'] at heq
      obtain ⟨e, n, hn⟩ := claspXi_inj (claspSlide_mem_claspDom hp.2 h4)
        (claspSlide_mem_claspDom hp'.2 h4') heq
      have e2 : p.2 = p'.2 := claspSlide_snd_inj e
      have : p' = (p.1 + n * (2 * Real.pi), p.2) := Prod.ext hn e2.symm
      rw [this, claspXi_add_int]
    · rw [claspSurgery_claspXi hp, claspSurgery_of_not_mem h'] at heq
      exact absurd ⟨claspSlide p, claspSlide_mem_claspDom hp.2 h4, heq⟩ h'
  · by_cases h' : ∃ p' ∈ claspDom, claspXi p' = q'
    · obtain ⟨p', hp', rfl⟩ := h'
      have h4' : p'.2 ≠ 4 := fun h4 => hq' (claspXi_mem_cores_of_four h4)
      rw [claspSurgery_of_not_mem h, claspSurgery_claspXi hp'] at heq
      exact absurd ⟨claspSlide p', claspSlide_mem_claspDom hp'.2 h4', heq.symm⟩ h
    · rw [claspSurgery_of_not_mem h, claspSurgery_of_not_mem h'] at heq
      exact heq

/-- The image of the complement of the cores under the surgery map misses the first core. -/
theorem claspSurgery_ne_core {z : ℝ × ℂ} (hz : z ∉ claspCores) (t : ℝ) :
    claspSurgery z ≠ stdTube (t, 0) := by
  by_cases h : ∃ p ∈ claspDom, claspXi p = z
  · obtain ⟨p, hp, rfl⟩ := h
    have h4 : p.2 ≠ 4 := fun h4 => hz (claspXi_mem_cores_of_four h4)
    rw [claspSurgery_claspXi hp]
    exact claspXi_ne_core (claspSlide_mem_claspDom hp.2 h4) t
  · rw [claspSurgery_of_not_mem h]
    exact fun heq => hz (mem_claspCores.2 (Or.inl ⟨t, heq.symm⟩))

theorem zero_mem_claspRegion : (0 : ℂ) ∈ claspRegion := Or.inl (by norm_num)

theorem claspSlide_zero_mem_claspDom (s : ℝ) : claspSlide (s, 0) ∈ claspDom :=
  claspSlide_mem_claspDom zero_mem_claspRegion (by norm_num)

/-- The image of the complement of the cores under the surgery map misses the core of the
first new solid torus. -/
theorem claspSurgery_ne_newCore {z : ℝ × ℂ} (hz : z ∉ claspCores) (s : ℝ) :
    claspSurgery z ≠ claspXi (claspSlide (s, 0)) := by
  by_cases h : ∃ p ∈ claspDom, claspXi p = z
  · obtain ⟨p, hp, rfl⟩ := h
    have h4 : p.2 ≠ 4 := fun h4 => hz (claspXi_mem_cores_of_four h4)
    rw [claspSurgery_claspXi hp]
    intro heq
    obtain ⟨e, -⟩ := claspXi_inj (claspSlide_mem_claspDom hp.2 h4)
      (claspSlide_zero_mem_claspDom s) heq
    exact hp.1 (claspSlide_snd_inj e)
  · rw [claspSurgery_of_not_mem h]
    exact fun heq => h ⟨_, claspSlide_zero_mem_claspDom s, heq.symm⟩

/-! ### The new solid tori -/

/-- The first new solid torus: the thin tube around the first core, moved by the slide. -/
def claspNuOne : ℝ × ℂ → ℝ × ℂ := claspXi ∘ claspSlide

/-- The second new solid torus: a tube around the first core. -/
def claspNuTwo (p : ℝ × ℂ) : ℝ × ℂ :=
  if ‖p.2‖ < 1 / 200 then stdTube (-p.1, -5 * (starRingEnd ℂ) p.2)
  else claspSurgery (stdFlip false (claspPolar p))

private theorem stdFlip_false_stdFlip_false (q : ℝ × ℂ) :
    stdFlip false (stdFlip false q) = q := by
  simp [stdFlip]

private theorem stdFlip_false_injective : Function.Injective (stdFlip false) := fun a b h => by
  rw [← stdFlip_false_stdFlip_false a, h, stdFlip_false_stdFlip_false]

theorem claspPolar_not_mem_cores {p : ℝ × ℂ} (h0 : p.2 ≠ 0) (hn : ‖p.2‖ ≤ 2) :
    claspPolar p ∉ claspCores := by
  have hw : ‖(‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))‖ ≤ 2 := by
    rwa [norm_claspPolar_arg]
  rw [mem_claspCores]
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · have hre : -40 < ((‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))).re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hw)).1
      linarith
    obtain ⟨e1, -⟩ := exists_int_of_stdTube_eq (by norm_num) hre ht
    have := congrArg norm e1
    rw [norm_claspPolar_arg, norm_zero] at this
    exact h0 (norm_eq_zero.1 this.symm)
  · exact stdTube_ne_stdFlip_stdTube false _ t hw (by simp) ht.symm

theorem stdFlip_claspPolar_not_mem_cores {p : ℝ × ℂ} (h0 : p.2 ≠ 0) (hn : ‖p.2‖ ≤ 2) :
    stdFlip false (claspPolar p) ∉ claspCores := by
  have hw : ‖(‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))‖ ≤ 2 := by
    rwa [norm_claspPolar_arg]
  rw [mem_claspCores]
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · exact stdTube_ne_stdFlip_stdTube false t _ (by simp) hw ht
  · have ht' := stdFlip_false_injective ht
    have hre : -40 < ((‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))).re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hw)).1
      linarith
    obtain ⟨e1, -⟩ := exists_int_of_stdTube_eq (by norm_num) hre ht'
    have := congrArg norm e1
    rw [norm_claspPolar_arg, norm_zero] at this
    exact h0 (norm_eq_zero.1 this.symm)

/-- Near the second core the surgery map is the standard tube around the first core. -/
theorem claspSurgery_stdFlip_claspPolar {p : ℝ × ℂ} (h0 : p.2 ≠ 0) (hn : ‖p.2‖ < 1 / 200) :
    claspSurgery (stdFlip false (claspPolar p)) = stdTube (-p.1, -5 * (starRingEnd ℂ) p.2) := by
  have hr0 : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  set w : ℂ := (‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I)) with hw
  have hwn : ‖w‖ = ‖p.2‖ := norm_claspPolar_arg p
  have hwre := abs_le.1 ((Complex.abs_re_le_norm w).trans hwn.le)
  have hwim := abs_le.1 ((Complex.abs_im_le_norm w).trans hwn.le)
  have e1 : stdFlip false (claspPolar p) = claspXi (Complex.arg p.2 - Real.pi, 4 + 5 * w) := by
    rw [claspXi_four_add _ (by rw [hwn]; linarith)]
    show stdFlip false (stdTube (Complex.arg p.2, w)) = _
    congr 3
    ring
  have hre : ((4 : ℂ) + 5 * w).re = 4 + 5 * w.re := by simp
  have him : ((4 : ℂ) + 5 * w).im = 5 * w.im := by simp
  have hdom : ((Complex.arg p.2 - Real.pi, (4 : ℂ) + 5 * w) : ℝ × ℂ) ∈ claspDom := by
    refine ⟨fun h => ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · have h' : ((4 : ℂ) + 5 * w).re = 0 := by
        have : ((4 : ℂ) + 5 * w) = 0 := h
        rw [this]
        rfl
      rw [hre] at h'
      linarith
    · show -(19 / 20) < ((4 : ℂ) + 5 * w).re
      rw [hre]
      linarith
    · show ((4 : ℂ) + 5 * w).re < 53 / 10
      rw [hre]
      linarith
    · show |((4 : ℂ) + 5 * w).im| < 1 / 20
      rw [him, abs_lt]
      constructor <;> linarith
  have h5re : ((5 : ℂ) * w).re = 5 * w.re := by simp
  have h5im : ((5 : ℂ) * w).im = 5 * w.im := by simp
  have hslide : claspSlide (Complex.arg p.2 - Real.pi, 4 + 5 * w) =
      (Complex.arg p.2 - Real.pi, 5 * w) := by
    refine claspSlide_four_add _ ?_ ?_
    · rw [h5re, abs_le]
      constructor <;> linarith
    · rw [h5im]
      nlinarith
  have h5n : ‖(5 : ℂ) * w‖ = 5 * ‖p.2‖ := by
    rw [norm_mul, hwn]
    norm_num
  have h5 : (5 : ℂ) * w = ((5 * ‖p.2‖ : ℝ) : ℂ) * Complex.exp (((-p.1 : ℝ) : ℂ) * Complex.I) := by
    rw [hw]
    push_cast
    ring_nf
  rw [e1, claspSurgery_claspXi hdom, hslide, claspXi_eq_polar (by
    show ‖(5 : ℂ) * w‖ < 21 / 20
    rw [h5n]
    linarith), h5, claspPolar_mul_exp (by positivity)]
  congr 2
  have hconj : (starRingEnd ℂ) p.2 =
      (‖p.2‖ : ℂ) * Complex.exp (-((Complex.arg p.2 : ℂ) * Complex.I)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.2]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring_nf
  have hexp : -(((Complex.arg p.2 - Real.pi : ℝ) : ℂ) * Complex.I) =
      -((Complex.arg p.2 : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hconj, hexp, Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  ring

theorem claspNuTwo_of_ne_zero {p : ℝ × ℂ} (h0 : p.2 ≠ 0) :
    claspNuTwo p = claspSurgery (stdFlip false (claspPolar p)) := by
  unfold claspNuTwo
  split_ifs with h
  · exact (claspSurgery_stdFlip_claspPolar h0 h).symm
  · rfl

theorem claspNuTwo_zero (s : ℝ) : claspNuTwo (s, 0) = stdTube (-s, 0) := by
  simp [claspNuTwo]

theorem claspNuOne_of_ne_zero {p : ℝ × ℂ} (h0 : p.2 ≠ 0) (hn : ‖p.2‖ < 21 / 20) :
    claspNuOne p = claspSurgery (claspPolar p) := by
  rw [← claspXi_eq_polar hn, claspSurgery_claspXi ⟨h0, Or.inl hn⟩]
  rfl

theorem claspSlide_mem_claspDom_of_norm_lt {p : ℝ × ℂ} (hn : ‖p.2‖ < 1) :
    claspSlide p ∈ claspDom := by
  refine claspSlide_mem_claspDom (Or.inl (by linarith)) fun h => ?_
  rw [h] at hn
  norm_num at hn

theorem smoothPosAt_claspNuOne {p : ℝ × ℂ} (hn : ‖p.2‖ < 1) : SmoothPosAt claspNuOne p :=
  SmoothPosAt.comp (smoothPosAt_claspXi (claspSlide_mem_claspDom_of_norm_lt hn))
    (smoothPosAt_claspSlide p)

theorem smoothPosAt_claspNuTwo {p : ℝ × ℂ} (hn : ‖p.2‖ < 1) : SmoothPosAt claspNuTwo p := by
  by_cases h : ‖p.2‖ < 1 / 200
  · have h1 : SmoothPosAt (stdTube ∘ fun q : ℝ × ℂ => (-q.1, -5 * (starRingEnd ℂ) q.2)) p := by
      refine SmoothPosAt.comp (smoothPosAt_stdTube ?_) (smoothPosAt_neg_conj p)
      show -40 < (-5 * (starRingEnd ℂ) p.2).re
      have := abs_le.1 ((Complex.abs_re_le_norm p.2).trans h.le)
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
      norm_num
      linarith
    refine h1.congr ?_
    have ho : IsOpen {q : ℝ × ℂ | ‖q.2‖ < 1 / 200} :=
      isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [ho.mem_nhds h] with q hq
    show stdTube (-q.1, -5 * (starRingEnd ℂ) q.2) = claspNuTwo q
    rw [claspNuTwo, if_pos hq]
  · have h0 : p.2 ≠ 0 := fun h0 => h (by rw [h0]; norm_num)
    have h1 : SmoothPosAt (claspSurgery ∘ stdFlip false ∘ claspPolar) p :=
      SmoothPosAt.comp (F := stdFlip false ∘ claspPolar)
        (smoothPosAt_claspSurgery (stdFlip_claspPolar_not_mem_cores h0 (by linarith)))
        (SmoothPosAt.comp (smoothPosAt_stdFlip _) (smoothPosAt_claspPolar h0 (by linarith)))
    refine h1.congr ?_
    have ho : IsOpen {q : ℝ × ℂ | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    filter_upwards [ho.mem_nhds h0] with q hq
    exact (claspNuTwo_of_ne_zero hq).symm

theorem claspNuOne_inj {q q' : ℝ × ℂ} (hq : ‖q.2‖ < 1) (hq' : ‖q'.2‖ < 1)
    (h : claspNuOne q = claspNuOne q') :
    q.2 = q'.2 ∧ Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
  obtain ⟨e, n, hn⟩ := claspXi_inj (claspSlide_mem_claspDom_of_norm_lt hq)
    (claspSlide_mem_claspDom_of_norm_lt hq') h
  have hn' : q'.1 = q.1 + n * (2 * Real.pi) := hn
  exact ⟨claspSlide_snd_inj e, by rw [hn', exp_add_int_mul_two_pi]⟩

theorem claspNuTwo_inj {q q' : ℝ × ℂ} (hq : ‖q.2‖ < 1) (hq' : ‖q'.2‖ < 1)
    (h : claspNuTwo q = claspNuTwo q') :
    q.2 = q'.2 ∧ Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
  obtain ⟨s, v⟩ := q
  obtain ⟨s', v'⟩ := q'
  dsimp only at hq hq' ⊢
  rcases eq_or_ne v 0 with rfl | h0
  · rcases eq_or_ne v' 0 with rfl | h0'
    · rw [claspNuTwo_zero, claspNuTwo_zero] at h
      obtain ⟨-, m, hm⟩ := exists_int_of_stdTube_eq (by norm_num) (by norm_num) h
      have : s' = s + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith
      exact ⟨rfl, by rw [this, exp_add_int_mul_two_pi]⟩
    · rw [claspNuTwo_zero, claspNuTwo_of_ne_zero h0'] at h
      exact absurd h.symm
        (claspSurgery_ne_core (stdFlip_claspPolar_not_mem_cores h0' (by linarith)) _)
  · rcases eq_or_ne v' 0 with rfl | h0'
    · rw [claspNuTwo_zero, claspNuTwo_of_ne_zero h0] at h
      exact absurd h (claspSurgery_ne_core (stdFlip_claspPolar_not_mem_cores h0 (by linarith)) _)
    · rw [claspNuTwo_of_ne_zero h0, claspNuTwo_of_ne_zero h0'] at h
      have h1 := injOn_claspSurgery (stdFlip_claspPolar_not_mem_cores h0 (by linarith))
        (stdFlip_claspPolar_not_mem_cores h0' (by linarith)) h
      obtain ⟨e, n, hn⟩ :=
        claspPolar_inj h0 (by linarith) (by linarith) (stdFlip_false_injective h1)
      have hn' : s' = s + n * (2 * Real.pi) := hn
      exact ⟨e, by rw [hn', exp_add_int_mul_two_pi]⟩

theorem claspNuOne_ne_claspNuTwo {q q' : ℝ × ℂ} (hq : ‖q.2‖ < 1) (hq' : ‖q'.2‖ < 1) :
    claspNuOne q ≠ claspNuTwo q' := by
  intro h
  obtain ⟨s, v⟩ := q
  obtain ⟨s', v'⟩ := q'
  dsimp only at hq hq'
  rcases eq_or_ne v 0 with rfl | h0
  · have hnu : claspNuOne (s, 0) = claspXi (claspSlide (s, 0)) := rfl
    rw [hnu] at h
    rcases eq_or_ne v' 0 with rfl | h0'
    · rw [claspNuTwo_zero] at h
      exact claspXi_ne_core (claspSlide_zero_mem_claspDom s) _ h
    · rw [claspNuTwo_of_ne_zero h0'] at h
      exact claspSurgery_ne_newCore (stdFlip_claspPolar_not_mem_cores h0' (by linarith)) s h.symm
  · rw [claspNuOne_of_ne_zero h0 (by linarith)] at h
    rcases eq_or_ne v' 0 with rfl | h0'
    · rw [claspNuTwo_zero] at h
      exact claspSurgery_ne_core (claspPolar_not_mem_cores h0 (by linarith)) _ h
    · rw [claspNuTwo_of_ne_zero h0'] at h
      have h1 := injOn_claspSurgery (claspPolar_not_mem_cores h0 (by linarith))
        (stdFlip_claspPolar_not_mem_cores h0' (by linarith)) h
      refine stdTube_ne_stdFlip_stdTube false _ _ ?_ ?_ h1
      · rw [norm_claspPolar_arg]
        exact le_trans hq.le (by norm_num)
      · rw [norm_claspPolar_arg]
        exact le_trans hq'.le (by norm_num)

/-- Every point is in the image of the surgery map or in one of the two new solid tori. -/
theorem claspSurgery_cover (q : ℝ × ℂ) :
    q ∈ claspSurgery '' claspCoresᶜ ∨ q ∈ claspNuOne '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) ∨
      q ∈ claspNuTwo '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
  by_cases h : ∃ p ∈ claspDom, claspXi p = q
  · obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨p₀, rfl⟩ := claspSlide_surjective p
    have hreg : p₀.2 ∈ claspRegion := mem_claspRegion_of_claspSlide hp.2
    have h4 : p₀.2 ≠ 4 := fun h4 => hp.1 (claspSlide_snd_eq_zero_iff.2 h4)
    rcases eq_or_ne p₀.2 0 with h0 | h0
    · right
      left
      exact ⟨p₀, ⟨Set.mem_univ _, by rw [mem_ball_zero_iff, h0, norm_zero]; exact one_pos⟩, rfl⟩
    · left
      exact ⟨claspXi p₀, claspXi_not_mem_cores ⟨h0, hreg⟩ h4, claspSurgery_claspXi ⟨h0, hreg⟩⟩
  · by_cases hK : ∃ t : ℝ, stdTube (t, 0) = q
    · obtain ⟨t, rfl⟩ := hK
      right
      right
      exact ⟨(-t, 0), ⟨Set.mem_univ _, by simp⟩, by rw [claspNuTwo_zero, neg_neg]⟩
    · left
      refine ⟨q, ?_, claspSurgery_of_not_mem h⟩
      rw [Set.mem_compl_iff, mem_claspCores]
      rintro (hK' | ⟨t, ht⟩)
      · exact hK hK'
      · refine h ⟨(t - Real.pi, 4), ⟨by norm_num, four_mem_claspRegion⟩, ?_⟩
        rw [claspXi_four, ← ht]
        congr 3
        ring

theorem stdTube_eq_claspPolar {r : ℝ} (hr : 0 < r) (t φ : ℝ) :
    stdTube (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      claspPolar (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [claspPolar_mul_exp hr]
  congr 3
  push_cast
  ring_nf

theorem norm_ofReal_mul_exp {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]

/-- The new solid tori of the surgery on the clasp: `claspNuOne` for the standard tube around the
first core and `claspNuTwo` for the standard tube around the second core. -/
def claspNu (x : Fin 1 × Bool) : ℝ × ℂ → ℝ × ℂ := if x.2 then claspNuTwo else claspNuOne

/-- **The surgery map of the clasp.**  The map `claspSurgery` of `ℝ × ℂ` and the new solid tori
`claspNu` satisfy, for the two standard tubes `stdTube` and `stdFlip false ∘ stdTube` of the
clasp and the union of the two chart domains, all the conditions on a surgery map of
`Clasper.GraphClasper.IsSurgeryMap`: the map is the identity outside a compact subset of the
chart domains and a smooth orientation-preserving embedding of the complement of the two cores;
the new solid tori are smooth, orientation preserving, embedded and disjoint; their cores are
not in the image of the map, which together with them covers the space; and
`claspSurgery (T (t, r e^{iφ})) = claspNu x (-φ, r e^{it})` on the punctured tube `T` of `x`. -/
theorem claspSurgery_spec :
    (∃ K : Set (ℝ × ℂ), IsCompact K ∧ K ⊆ diskLeafDomain ∪ stdFlip false '' diskLeafDomain ∧
        ∀ p, p ∉ K → claspSurgery p = p) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ claspSurgery claspCoresᶜ ∧
      Set.InjOn claspSurgery claspCoresᶜ ∧
      (∀ p ∈ claspCoresᶜ,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
          claspSurgery p) ∧
      (∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (claspNu x)
        (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) ∧
      (∀ x, ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
          (claspNu x) q) ∧
      (∀ x x', ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1, ∀ q' ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
        claspNu x q = claspNu x' q' → x = x' ∧ q.2 = q'.2 ∧
          Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) ∧
      (∀ x (s : ℝ), claspNu x (s, 0) ∉ claspSurgery '' claspCoresᶜ) ∧
      (claspSurgery '' claspCoresᶜ ∪
        ⋃ x, claspNu x '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) = Set.univ ∧
      ∀ (x : Fin 1 × Bool) (t φ r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
        claspSurgery ((if x.2 then stdFlip false ∘ stdTube else stdTube)
            (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
          claspNu x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  have hball : ∀ q : ℝ × ℂ, q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1 → ‖q.2‖ < 1 := fun q hq =>
    mem_ball_zero_iff.1 hq.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exists_isCompact_claspSurgery_nhd
  · exact fun q hq => (smoothPosAt_claspSurgery hq).contMDiffAt.contMDiffWithinAt
  · exact injOn_claspSurgery
  · exact fun p hp => (smoothPosAt_claspSurgery hp).preservesAt
  · rintro ⟨i, b⟩ q hq
    cases b
    · exact (smoothPosAt_claspNuOne (hball q hq)).contMDiffAt.contMDiffWithinAt
    · exact (smoothPosAt_claspNuTwo (hball q hq)).contMDiffAt.contMDiffWithinAt
  · rintro ⟨i, b⟩ q hq
    cases b
    · exact (smoothPosAt_claspNuOne (hball q hq)).preservesAt
    · exact (smoothPosAt_claspNuTwo (hball q hq)).preservesAt
  · rintro ⟨i, b⟩ ⟨i', b'⟩ q hq q' hq' h
    have hi : i = i' := Subsingleton.elim _ _
    cases b <;> cases b'
    · obtain ⟨e1, e2⟩ := claspNuOne_inj (hball q hq) (hball q' hq') h
      exact ⟨by rw [hi], e1, e2⟩
    · exact absurd h (claspNuOne_ne_claspNuTwo (hball q hq) (hball q' hq'))
    · exact absurd h.symm (claspNuOne_ne_claspNuTwo (hball q' hq') (hball q hq))
    · obtain ⟨e1, e2⟩ := claspNuTwo_inj (hball q hq) (hball q' hq') h
      exact ⟨by rw [hi], e1, e2⟩
  · rintro ⟨i, b⟩ s ⟨z, hz, hzeq⟩
    cases b
    · exact claspSurgery_ne_newCore hz s hzeq
    · have hzeq' : claspSurgery z = claspNuTwo (s, 0) := hzeq
      rw [claspNuTwo_zero] at hzeq'
      exact claspSurgery_ne_core hz _ hzeq'
  · refine Set.eq_univ_of_forall fun q => ?_
    rcases claspSurgery_cover q with h | h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨(0, false), h⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨(0, true), h⟩)
  · rintro ⟨i, b⟩ t φ r hr
    have hn := norm_ofReal_mul_exp hr.1 t
    have h0 : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
      rw [← norm_pos_iff, hn]
      exact hr.1
    cases b
    · show claspSurgery (stdTube (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        claspNuOne (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      rw [stdTube_eq_claspPolar hr.1, claspNuOne_of_ne_zero h0 (by
        show ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 21 / 20
        rw [hn]
        linarith [hr.2])]
    · show claspSurgery (stdFlip false (stdTube (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) =
        claspNuTwo (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      rw [stdTube_eq_claspPolar hr.1, claspNuTwo_of_ne_zero h0]

/-! ### The surgery map in formulas

Away from the bridge the surgery map is the identity, and near the second core it exchanges the
two angles of the standard tubes: the meridians of the second core become parallels of the first
core. -/

/-- The bridge lies on the side `2 < Re ζ` of the space. -/
theorem two_lt_claspBridge_snd_re {p : ℝ × ℂ} (hp : p ∈ claspSector) :
    2 < (claspBridge p).2.re := by
  show 2 < (claspLate (claspEarly p)).2.re
  rw [claspLate_snd_re]
  exact two_lt_claspEarly_im hp

/-- The surgery map of the clasp fixes every point with `Re ζ ≤ 2` outside the thin tube around
the first core. -/
theorem claspSurgery_of_re_le {q : ℝ × ℂ} (hq : q.2.re ≤ 2)
    (hq' : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 21 / 20 → stdTube (t, w) ≠ q) : claspSurgery q = q := by
  refine claspSurgery_of_not_mem ?_
  rintro ⟨p, hp, rfl⟩
  by_cases hn : ‖p.2‖ < 21 / 20
  · refine hq' (Complex.arg p.2) ((‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))) ?_ ?_
    · rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
      exact hn
    · rw [claspXi_eq_polar hn]
      rfl
  · have hs := mem_claspSector_of_le_norm hp.2 (not_lt.1 hn)
    rw [claspXi_eq_bridge hs] at hq
    exact absurd (two_lt_claspBridge_snd_re hs) (not_lt.2 hq)

/-- Near the second core the surgery map of the clasp exchanges the two angles: the meridian
circle `φ ↦ stdFlip false (stdTube (t, r e^{iφ}))` of the second core, of radius `r < 1/200`,
is carried to the parallel `φ ↦ stdTube (φ, -5r e^{-it})` of the first core. -/
theorem claspSurgery_stdFlip_stdTube {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 200) (t φ : ℝ) :
    claspSurgery (stdFlip false (stdTube (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) =
      stdTube (φ, -5 * ((r : ℂ) * Complex.exp (-((t : ℂ) * Complex.I)))) := by
  have h := claspSurgery_spec.2.2.2.2.2.2.2.2.2 (0, true) t φ r ⟨hr, by linarith⟩
  have hn : ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 1 / 200 := by
    rw [norm_ofReal_mul_exp hr]
    exact hr'
  have hc : (starRingEnd ℂ) ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (-((t : ℂ) * Complex.I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
  calc claspSurgery (stdFlip false (stdTube (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))))
      = claspNuTwo (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := h
    _ = stdTube (φ, -5 * ((r : ℂ) * Complex.exp (-((t : ℂ) * Complex.I)))) := by
        unfold claspNuTwo
        rw [if_pos hn, neg_neg, hc]

end Clasper
