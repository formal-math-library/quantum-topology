/-
The winding function of a component of the framed link of a graph clasper at a node: a
circle-valued function on the manifold, continuous off the core of the component.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Clasper.CoreLinking
import Canon.Lemmas.Clasper.SlotDir
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.Clasper.ExtendOne

/-!
# The winding function of a node component of a graph clasper

Let `x = (v, k)` be a place at a node `v` of a graph clasper with an atlas of star charts `χ`.
The component of the framed link at `x` has the core `t ↦ χ v (slotRot k (stdTube (t, 0)))`.
The winding function `Clasper.coreWinding` of the standard core, carried to the manifold by the
chart `χ v` at the slot `k` and extended by `1`, is a circle-valued function on the manifold
which is continuous off this core.  Its values on all solid tori of the framed link are given
by the standard model: on the solid tori at the node `v` through the rotation between the
slots, and on the other solid torus of the edge at `x` through the symmetry of the band.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The slots -/

/-- The rotation to a slot after the rotation to another slot is the rotation to their sum. -/
theorem slotRot_slotRot (a b : Fin 3) (p : ℝ × ℂ) :
    slotRot a (slotRot b p) = slotRot (a + b) p := by
  refine Prod.ext rfl ?_
  show slotDir a * (slotDir b * p.2) = slotDir (a + b) * p.2
  rw [slotDir_add, mul_assoc]

/-- The direction of a slot other than the slot `0` has the real part `-1/2`. -/
theorem slotDir_re_of_ne_zero {n : Fin 3} (hn : n ≠ 0) : (slotDir n).re = -1 / 2 := by
  rw [slotDir_eq_cases n]
  fin_cases n
  · exact absurd rfl hn
  · rfl
  · rfl

/-- The distance from the point `1` after the rotation to a slot is the distance from the
conjugate of the direction of the slot before it. -/
theorem norm_slotDir_mul_sub_one (n : Fin 3) (ζ : ℂ) :
    ‖slotDir n * ζ - 1‖ = ‖ζ - (starRingEnd ℂ) (slotDir n)‖ := by
  have h1 : ‖slotDir n‖ = 1 := by
    unfold slotDir
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : slotDir n * (starRingEnd ℂ) (slotDir n) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num
  have h3 : slotDir n * ζ - 1 = slotDir n * (ζ - (starRingEnd ℂ) (slotDir n)) := by
    rw [mul_sub, h2]
  rw [h3, norm_mul, h1, one_mul]

/-! ### The box and the support of the winding function -/

/-- The open box of the winding function: the points of height less than `1` in absolute value
at distance less than `41/20` from the vertical line over the point `1`. -/
def windingBox : Set (ℝ × ℂ) := {p | |p.1| < 1 ∧ ‖p.2 - 1‖ < 41 / 20}

/-- The closed cylinder outside of which the winding function is `1`: the points of height at
most `3/8` in absolute value at distance at most `2` from the vertical line over the point
`1`. -/
def windingSupport : Set (ℝ × ℂ) := {p | |p.1| ≤ 3 / 8 ∧ ‖p.2 - 1‖ ≤ 2}

/-- The box of the winding function is open. -/
theorem isOpen_windingBox : IsOpen windingBox := by
  have h1 : IsOpen {p : ℝ × ℂ | |p.1| < 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : ℝ × ℂ | ‖p.2 - 1‖ < 41 / 20} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

/-- The support of the winding function is compact. -/
theorem isCompact_windingSupport : IsCompact windingSupport := by
  have h : windingSupport = Set.Icc (-(3 / 8) : ℝ) (3 / 8) ×ˢ Metric.closedBall (1 : ℂ) 2 := by
    ext p
    simp only [windingSupport, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le,
      mem_closedBall_iff_norm]
  rw [h]
  exact isCompact_Icc.prod (isCompact_closedBall 1 2)

/-- The support of the winding function lies in its box. -/
theorem windingSupport_subset_windingBox : windingSupport ⊆ windingBox := fun _ hp =>
  ⟨lt_of_le_of_lt hp.1 (by norm_num), lt_of_le_of_lt hp.2 (by norm_num)⟩

/-- The winding function is `1` outside its support. -/
theorem coreWinding_eq_one_of_notMem_windingSupport {p : ℝ × ℂ} (hp : p ∉ windingSupport) :
    coreWinding p = 1 :=
  coreWinding_eq_one fun h => hp ⟨h.2.le, h.1.le⟩

/-- The winding function is `1` outside its box. -/
theorem coreWinding_eq_one_of_notMem_windingBox {p : ℝ × ℂ} (hp : p ∉ windingBox) :
    coreWinding p = 1 :=
  coreWinding_eq_one_of_notMem_windingSupport fun h => hp (windingSupport_subset_windingBox h)

/-- The distance of a point of the standard solid torus from the vertical line over the point
`1` is the radius `2 + Re w / 20`. -/
theorem norm_stdTube_snd_sub_one (t : ℝ) {w : ℂ} (hw : -40 < w.re) :
    ‖(stdTube (t, w)).2 - 1‖ = 2 + w.re / 20 := by
  show ‖(1 + ((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - 1‖ = _
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- The height of a point of the standard solid torus with `‖w‖ ≤ 1` is at most `3/10` in
absolute value, and its distance from the vertical line over the point `1` is at most
`41/20`. -/
theorem stdTube_bounds (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    |(stdTube (t, w)).1| ≤ 3 / 10 ∧ ‖(stdTube (t, w)).2 - 1‖ ≤ 41 / 20 := by
  have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
  rw [abs_le] at hre him
  have hs3 := Real.sin_le_one (3 * t)
  have hs3' := Real.neg_one_le_sin (3 * t)
  refine ⟨?_, ?_⟩
  · rw [(stdTube_coords t w).1, abs_le]
    constructor <;> linarith
  · rw [norm_stdTube_snd_sub_one t (by linarith)]
    linarith

/-- The core of the standard solid torus lies in the box of the winding function. -/
theorem stdTube_zero_mem_windingBox (t : ℝ) : stdTube (t, 0) ∈ windingBox := by
  obtain ⟨h1, -⟩ := stdTube_bounds t (w := 0) (by simp)
  refine ⟨lt_of_le_of_lt h1 (by norm_num), ?_⟩
  rw [norm_stdTube_snd_sub_one t (by simp)]
  simp
  norm_num

/-- The box of the winding function, rotated to a slot, lies in the domain of the star chart of
a node. -/
theorem slotRot_mem_nodeDomain_of_mem_windingBox (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ windingBox) :
    slotRot k p ∈ nodeDomain := by
  obtain ⟨h1, h2⟩ := hp
  by_cases h3 : ‖p.2‖ < 3
  · left
    refine ⟨h1, ?_⟩
    show ‖slotDir k * p.2‖ < 3
    rw [norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact h3
  · right
    refine Set.mem_iUnion.2 ⟨k, Set.mem_image_of_mem _ ⟨h1, ?_, ?_, ?_⟩⟩
    · have e1 : ‖p.2‖ ^ 2 = p.2.re * p.2.re + p.2.im * p.2.im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      have e2 : ‖p.2 - 1‖ ^ 2 = (p.2.re - 1) * (p.2.re - 1) + p.2.im * p.2.im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
      have h4 : (3 : ℝ) ≤ ‖p.2‖ := not_lt.1 h3
      have h5 := norm_nonneg (p.2 - 1)
      nlinarith
    · have := (Complex.abs_re_le_norm (p.2 - 1)).trans h2.le
      rw [Complex.sub_re, Complex.one_re, abs_le] at this
      linarith [this.2]
    · have := (Complex.abs_im_le_norm (p.2 - 1)).trans h2.le
      rw [Complex.sub_im, Complex.one_im, sub_zero] at this
      exact lt_of_le_of_lt this (by norm_num)

/-- A point of the box around the band, rotated to a slot other than the slot `0`, lies outside
the box of the winding function. -/
theorem slotRot_notMem_windingBox {n : Fin 3} (hn : n ≠ 0) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    slotRot n q ∉ windingBox := by
  rintro ⟨-, h2⟩
  have h2' : ‖slotDir n * q.2 - 1‖ < 41 / 20 := h2
  rw [norm_slotDir_mul_sub_one] at h2'
  have h3 := (Complex.abs_re_le_norm (q.2 - (starRingEnd ℂ) (slotDir n))).trans h2'.le
  rw [Complex.sub_re, Complex.conj_re, slotDir_re_of_ne_zero hn, abs_le] at h3
  linarith [hq.2.1, h3.2]

/-- A point of the standard solid torus with `‖w‖ ≤ 1`, rotated to a slot other than the slot
`0`, lies outside the box around the band. -/
theorem slotRot_stdTube_notMem_stdOverlap {n : Fin 3} (hn : n ≠ 0) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : slotRot n (stdTube (t, w)) ∉ stdOverlap := by
  rintro ⟨-, h2, -⟩
  have h2' : 17 / 10 < (slotDir n * (stdTube (t, w)).2).re := h2
  have h1 : ‖slotDir n‖ = 1 := by
    unfold slotDir
    exact Complex.norm_exp_ofReal_mul_I _
  have e : slotDir n * (stdTube (t, w)).2 =
      slotDir n * ((stdTube (t, w)).2 - 1) + slotDir n := by ring
  have h3 := Complex.abs_re_le_norm (slotDir n * ((stdTube (t, w)).2 - 1))
  rw [norm_mul, h1, one_mul, abs_le] at h3
  rw [e, Complex.add_re, slotDir_re_of_ne_zero hn] at h2'
  linarith [(stdTube_bounds t hw).2, h3.2]

/-- A point of the standard solid torus with `‖w‖ ≤ 1` whose image under a symmetry of the band
is at distance less than `2` from the vertical line over the point `1` lies in the box around
the band. -/
theorem stdTube_mem_stdOverlap_of_stdFlip {b : Bool} {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (h : ‖(stdFlip b (stdTube (t, w))).2 - 1‖ < 2) : stdTube (t, w) ∈ stdOverlap := by
  obtain ⟨b1, b2⟩ := stdTube_bounds t hw
  have h26 : (26 / 5 : ℂ) = ((26 / 5 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hre := (Complex.abs_re_le_norm ((stdTube (t, w)).2 - 1)).trans b2
  have him := (Complex.abs_im_le_norm ((stdTube (t, w)).2 - 1)).trans b2
  rw [Complex.sub_re, Complex.one_re, abs_le] at hre
  rw [Complex.sub_im, Complex.one_im, sub_zero] at him
  have key : 26 / 5 - (stdTube (t, w)).2.re - 1 < 2 := by
    have h3 := (Complex.abs_re_le_norm ((stdFlip b (stdTube (t, w))).2 - 1)).trans_lt h
    cases b
    · have h4 : |((26 / 5 : ℂ) - (stdTube (t, w)).2 - 1).re| < 2 := h3
      rw [h26, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re, abs_lt] at h4
      exact h4.2
    · have h4 : |((26 / 5 : ℂ) - (starRingEnd ℂ) (stdTube (t, w)).2 - 1).re| < 2 := h3
      rw [h26, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
        Complex.conj_re, abs_lt] at h4
      exact h4.2
  exact ⟨lt_of_le_of_lt b1 (by norm_num), by linarith, by linarith [hre.2],
    lt_of_le_of_lt him (by norm_num)⟩

/-- If a point of the box of the winding function, rotated to the slot `k`, is a point of the
box around the band rotated to the slot `j`, then `j = k`. -/
theorem eq_of_slotRot_eq {k j : Fin 3} {p q : ℝ × ℂ} (hp : p ∈ windingBox) (hq : q ∈ stdOverlap)
    (e : slotRot k p = slotRot j q) : j = k := by
  by_contra hne
  have h : p = slotRot (j - k) q :=
    slotRot_injective k (by rw [e, slotRot_slotRot, add_sub_cancel])
  exact slotRot_notMem_windingBox (sub_ne_zero.2 hne) hq (h ▸ hp)

/-- If a point of the standard solid torus with `‖w‖ ≤ 1`, rotated to the slot `j`, is a point
of the box around the band rotated to the slot `j'`, then `j' = j`. -/
theorem eq_of_slotRot_stdTube_eq {j j' : Fin 3} {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) {q : ℝ × ℂ}
    (hq : q ∈ stdOverlap) (e : slotRot j (stdTube (t, w)) = slotRot j' q) : j' = j := by
  by_contra hne
  have h : q = slotRot (j - j') (stdTube (t, w)) :=
    slotRot_injective j' (by rw [← e, slotRot_slotRot, add_sub_cancel])
  exact slotRot_stdTube_notMem_stdOverlap (sub_ne_zero.2 (Ne.symm hne)) t hw (h ▸ hq)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **The winding function of a component at a node.**  For a place `(v, k)` at a node of an
atlas of star charts there is a circle-valued function `Φ` on the manifold, continuous off the
core of the solid torus at `(v, k)`, whose value at the point with coordinates `(t, w)`,
`‖w‖ ≤ 1`, of the solid torus at any place `x` is the product of two factors: the winding
function of the standard core at the point `slotRot (endSlot x - k) (stdTube (t, w))` if `x` is
a place at the node `v`, and the winding function of the standard core at the point
`stdFlip (twist e) (stdTube (t, w))` if `x` is the other end of the edge `e` at `(v, k)`; a
factor whose condition fails is `1`. -/
theorem IsAtlas.exists_nodeWinding
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn) (k : Fin 3) :
    ∃ Φ : M → Circle,
      ContinuousOn Φ
        (Set.range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))ᶜ ∧
      ∀ (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        Φ (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) =
          (if endConstituent x = Sum.inr (Sum.inr v) then
              coreWinding (slotRot (endSlot x - k) (stdTube (t, w))) else 1) *
            (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
                (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
              coreWinding (stdFlip (twist (ends x).1) (stdTube (t, w))) else 1) := by
  obtain ⟨hsm, -, -, -, -, -, hinj, -⟩ := h
  have hdom : ∀ p ∈ windingBox,
      slotRot k p ∈ chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
    fun p hp => slotRot_mem_nodeDomain_of_mem_windingBox k hp
  have hcont : ContinuousOn (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) windingBox :=
    (hsm _).continuousOn.comp (contDiff_slotRot k).continuous.continuousOn hdom
  have hinjOn : Set.InjOn (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) windingBox := by
    intro p hp p' hp' heq
    rcases (hinj _ _ _ _ (hdom p hp) (hdom p' hp')).1 heq with
      ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, e, e'⟩
    · exact slotRot_injective k e
    · have h1 : endSlot x = k := eq_of_slotRot_eq hp hq e
      have h2 : endSlot y = k := eq_of_slotRot_eq hp' (stdOverlap_stdFlip_mem _ hq) e'
      exact absurd (eq_of_endConstituent_eq_of_endSlot_eq (hx.trans hy.symm) (h1.trans h2.symm)) hxy
  obtain ⟨Φ, hΦc, hΦ, hΦ1⟩ := exists_extend_one (Z := Set.range fun t : ℝ => stdTube (t, 0))
    isOpen_windingBox isCompact_windingSupport windingSupport_subset_windingBox hcont hinjOn
    (f := coreWinding)
    (continuousOn_coreWinding.mono fun p hp t e => hp.2 ⟨t, e.symm⟩)
    (fun p hp => coreWinding_eq_one_of_notMem_windingSupport hp)
  refine ⟨Φ, ?_, ?_⟩
  · have hset : (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) ''
          (windingBox ∩ Set.range fun t : ℝ => stdTube (t, 0)) =
        Set.range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))) := by
      rw [Set.inter_eq_right.2 (Set.range_subset_iff.2 stdTube_zero_mem_windingBox),
        ← Set.range_comp]
      rfl
    rw [← hset]
    exact hΦc
  · intro x t w hw
    have hu := slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two)
    have hT : ∀ q ∈ windingBox,
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
          χ (Sum.inr (Sum.inr v)) (slotRot k q) →
        (endConstituent x = Sum.inr (Sum.inr v) ∧
          q = slotRot (endSlot x - k) (stdTube (t, w))) ∨
        ((x ≠ Sum.inr (Sum.inr (v, k)) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) ∧
          stdTube (t, w) ∈ stdOverlap ∧ q = stdFlip (twist (ends x).1) (stdTube (t, w))) := by
      intro q hq heq
      rcases (hinj _ _ _ _ hu (hdom q hq)).1 heq with
        ⟨hc, e⟩ | ⟨x', y', hxy, hedge, hx', hy', q', hq', e, e'⟩
      · left
        refine ⟨hc, slotRot_injective k ?_⟩
        rw [← e, slotRot_slotRot, add_sub_cancel]
      · right
        have h1 : endSlot x' = endSlot x := eq_of_slotRot_stdTube_eq hw hq' e
        have hxx : x' = x := eq_of_endConstituent_eq_of_endSlot_eq hx' h1
        subst hxx
        have hq'u : q' = stdTube (t, w) := (slotRot_injective _ e).symm
        subst hq'u
        have h2 : endSlot y' = k := eq_of_slotRot_eq hq (stdOverlap_stdFlip_mem _ hq') e'
        have hyy : y' = Sum.inr (Sum.inr (v, k)) := eq_of_endConstituent_eq_of_endSlot_eq hy' h2
        subst hyy
        exact ⟨⟨hxy, hedge⟩, hq', slotRot_injective k e'⟩
    by_cases hS1 : endConstituent x = Sum.inr (Sum.inr v) ∧
        slotRot (endSlot x - k) (stdTube (t, w)) ∈ windingBox
    · have hP : χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
          χ (Sum.inr (Sum.inr v)) (slotRot k (slotRot (endSlot x - k) (stdTube (t, w)))) := by
        rw [slotRot_slotRot, add_sub_cancel, hS1.1]
      have hB : (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
          (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
            coreWinding (stdFlip (twist (ends x).1) (stdTube (t, w))) else 1) = 1 := by
        split_ifs with hB
        · refine coreWinding_eq_one fun hcon => ?_
          have hov := stdTube_mem_stdOverlap_of_stdFlip hw hcon.1
          have hne : endSlot x ≠ k := fun e => hB.1 (eq_of_endConstituent_eq_of_endSlot_eq hS1.1 e)
          exact slotRot_notMem_windingBox (sub_ne_zero.2 hne) hov hS1.2
        · rfl
      rw [hP, hΦ _ hS1.2, if_pos hS1.1, hB, mul_one]
    · have hA : (if endConstituent x = Sum.inr (Sum.inr v) then
          coreWinding (slotRot (endSlot x - k) (stdTube (t, w))) else 1) = 1 := by
        split_ifs with hc
        · exact coreWinding_eq_one_of_notMem_windingBox fun hmem => hS1 ⟨hc, hmem⟩
        · rfl
      rw [hA, one_mul]
      by_cases hS2 : (x ≠ Sum.inr (Sum.inr (v, k)) ∧
          (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) ∧ stdTube (t, w) ∈ stdOverlap ∧
            stdFlip (twist (ends x).1) (stdTube (t, w)) ∈ windingBox
      · have hP : χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
            χ (Sum.inr (Sum.inr v))
              (slotRot k (stdFlip (twist (ends x).1) (stdTube (t, w)))) :=
          (hinj _ _ _ _ hu (hdom _ hS2.2.2)).2 (Or.inr ⟨x, Sum.inr (Sum.inr (v, k)), hS2.1.1,
            hS2.1.2, rfl, rfl, _, hS2.2.1, rfl, rfl⟩)
        rw [hP, hΦ _ hS2.2.2, if_pos hS2.1]
      · have hP : χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) ∉
            (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' windingSupport := by
          rintro ⟨q, hq, hqe⟩
          rcases hT q (windingSupport_subset_windingBox hq) hqe.symm with
            ⟨hc, rfl⟩ | ⟨hx, hov, rfl⟩
          · exact hS1 ⟨hc, windingSupport_subset_windingBox hq⟩
          · exact hS2 ⟨hx, hov, windingSupport_subset_windingBox hq⟩
        rw [hΦ1 _ hP]
        split_ifs with hB
        · symm
          refine coreWinding_eq_one fun hcon =>
            hS2 ⟨hB, stdTube_mem_stdOverlap_of_stdFlip hw hcon.1, ?_⟩
          exact ⟨lt_trans hcon.2 (by norm_num), lt_trans hcon.1 (by norm_num)⟩
        · rfl

end Clasper
