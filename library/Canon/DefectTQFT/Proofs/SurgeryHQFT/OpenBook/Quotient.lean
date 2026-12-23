/-
A manifold obtained by surgery on a closed braid as a quotient of the page times the interval.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Descend
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeComplement

/-!
# The open book of the result of a surgery

A surgery of coefficient zero along the round tube of a closed braid composes with the open book
of the braid to a map of the page times the interval.  On the circle about a slot the map is the
core of the new solid torus at the angle of the direction from the slot.  The map is continuous,
surjective, and its fibres are the classes of the gluing by the monodromy with the intervals of
the boundary points collapsed.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Glue w`: the gluing.
* `DefectTQFT.SurgeryHQFT.OpenBook.quotientMap`: the map to the manifold.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.continuousOn_quotientMap`, `exists_quotientMap_eq`,
  `DefectTQFT.SurgeryHQFT.OpenBook.quotientMap_eq_iff`: it is the quotient by the gluing.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Filter Set Braid Braid.ClosedBraid
open Metric (sphere)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

variable (w) in
/-- The generating relation of the open book on the page times the interval: a point at the time
`1` is its image under the monodromy at the time `0`, and the interval over a point of the
boundary is one point. -/
def Glue (x y : page n × Icc (0 : ℝ) 1) : Prop :=
  ((x.2 : ℝ) = 1 ∧ (y.2 : ℝ) = 0 ∧ (y.1 : ℂ) = monodromy w x.1) ∨
    (x.1 = y.1 ∧ (x.1 : ℂ) ∉ pageInterior n)

/-- The direction in the tube of an offset from a slot in the page. -/
def slotDir (o : ℂ) : ℂ :=
  -I * starRingEnd ℂ o / ‖o‖

theorem norm_slotDir {o : ℂ} (ho : o ≠ 0) : ‖slotDir o‖ = 1 := by
  rw [slotDir, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj,
    Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 ho)]

theorem exp_arg_slotDir {o : ℂ} (ho : o ≠ 0) :
    Complex.exp ((Complex.arg (slotDir o) : ℂ) * I) = slotDir o := by
  simpa [norm_slotDir ho] using Complex.norm_mul_exp_arg_mul_I (slotDir o)

theorem continuousOn_slotDir : ContinuousOn slotDir {o : ℂ | o ≠ 0} := by
  refine ContinuousOn.div ?_ (Continuous.continuousOn (by fun_prop))
    fun o ho => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ho)
  exact (continuous_const.mul Complex.continuous_conj).continuousOn

theorem eq_of_slotDir_eq {o o' : ℂ} (ho : o ≠ 0) (h : ‖o‖ = ‖o'‖) (e : slotDir o = slotDir o') :
    o = o' := by
  rw [slotDir, slotDir, ← h, div_left_inj' (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ho)),
    mul_right_inj' (by simp : (-I : ℂ) ≠ 0)] at e
  exact (starRingEnd ℂ).injective e

/-- The disc radius in the tube of a distance `g` from the closed braid in the half-plane. -/
def tubeRadius (ε g : ℝ) : ℝ :=
  g / √(ε ^ 2 - 2 * g ^ 2)

theorem tubeScale_tubeRadius {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) (hgε : g ≤ ε / 4) {e : ℂ}
    (he : ‖e‖ = 1) : tubeScale ε (tubeRadius ε g * e) * tubeRadius ε g = g := by
  have hA : 0 < ε ^ 2 - 2 * g ^ 2 := by nlinarith
  have h1 : 1 + 2 * (g / √(ε ^ 2 - 2 * g ^ 2)) ^ 2 = ε ^ 2 / (ε ^ 2 - 2 * g ^ 2) := by
    rw [div_pow, Real.sq_sqrt hA.le]
    field_simp
    ring
  rw [tubeScale, norm_mul, Complex.norm_real, he, mul_one, tubeRadius, Real.norm_eq_abs, sq_abs,
    h1, Real.sqrt_div (by positivity), Real.sqrt_sq hε.le, inv_div]
  field_simp

/-- A point of the page is near one slot at most. -/
theorem slot_eq_of_near {p : ℂ} {j k : Fin n} (hj : ‖p - j.val‖ ≤ 1 / 10)
    (hk : ‖p - k.val‖ ≤ 1 / 10) : j = k := by
  by_contra h
  linarith [norm_sub_slot_ge hk (j := j.val) fun e => h (Fin.ext e)]

variable {M : Type*} {T₁ : Knot.Tube L} {ε : ℝ}
  {σ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {h : Fin m → ℝ × ℂ → M} {s : Fin m → ℤ}

/-- **The map of the page times the interval to the result of the surgery.** -/
def quotientMap (hL : IsClosedBraidFrom w f L)
    (σ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (h : Fin m → ℝ × ℂ → M) (x : ℂ × ℝ) : M :=
  open scoped Classical in
  if hx : ∃ k : Fin n, ‖x.1 - k.val‖ ≤ 1 / 20 then
    h (hL.baseOf hx.choose) (-Complex.arg (slotDir (x.1 - hx.choose.val)), 0)
  else σ₀ (book w x)

variable (hL : IsClosedBraidFrom w f L)

theorem quotientMap_of_off {p : ℂ} (hp : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖) (t : ℝ) :
    quotientMap hL σ₀ h (p, t) = σ₀ (book w (p, t)) :=
  dif_neg fun ⟨k, hk⟩ => (hp k).not_ge hk

theorem quotientMap_of_hole {p : ℂ} {k : Fin n} (hk : ‖p - k.val‖ ≤ 1 / 20) (t : ℝ) :
    quotientMap hL σ₀ h (p, t) = h (hL.baseOf k) (-Complex.arg (slotDir (p - k.val)), 0) := by
  have hx : ∃ j : Fin n, ‖((p, t) : ℂ × ℝ).1 - j.val‖ ≤ 1 / 20 := ⟨k, hk⟩
  have e : hx.choose = k := slot_eq_of_near (p := p) (hx.choose_spec.trans (by norm_num))
    (hk.trans (by norm_num))
  rw [quotientMap, dif_pos hx, e]

variable [TopologicalSpace M]

theorem sameCycle_baseOf (k : Fin n) : (strandPerm w).SameCycle (f (hL.baseOf k)) k :=
  ⟨hL.turnOf k, hL.zpow_turnOf k⟩

theorem baseOf_eq_of_sameCycle {k : Fin n} {c : Fin m} (hc : (strandPerm w).SameCycle (f c) k) :
    hL.baseOf k = c := by
  obtain ⟨c', -, hc'⟩ := hL.1 k
  rw [hc' _ (sameCycle_baseOf hL k), hc' c hc]

theorem baseOf_strandPerm (k : Fin n) : hL.baseOf (strandPerm w k) = hL.baseOf k :=
  baseOf_eq_of_sameCycle hL (Equiv.Perm.sameCycle_apply_right.2 (sameCycle_baseOf hL k))

/-- **Near a hole the open book runs in the round tube.** -/
theorem book_near_eq (hε : 0 < ε)
    (hT₁ : ∀ c (x : ℝ × ℂ), T₁ c x =
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * x.1) +
        (tubeScale ε x.2 * x.2.im, tubeScale ε x.2 * x.2.re))
        (Function.minimalPeriod (strandPerm w) (f c) * x.1))
    {p : ℂ} (hp : p ∈ page n) {k : Fin n} (hk : ‖p - k.val‖ ≤ 1 / 10)
    (hg : holeProfile ‖p - k.val‖ ≤ ε / 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    book w (p, t) = T₁.toSphere (hL.baseOf k) (2 * Real.pi * (t + hL.turnOf k) /
        Function.minimalPeriod (strandPerm w) (f (hL.baseOf k)),
      tubeRadius ε (holeProfile ‖p - k.val‖) * slotDir (p - k.val)) := by
  set o := p - k.val with ho
  set g := holeProfile ‖o‖ with hgdef
  set c := hL.baseOf k
  have ho0 : o ≠ 0 := fun e => by have := hp.2 k; rw [← ho, e, norm_zero] at this; linarith
  have hg0 : 0 ≤ g := holeProfile_nonneg (hp.2 k)
  have hsq : squeeze n p = k.val + ((g / ‖o‖ : ℝ) : ℂ) * o :=
    squeeze_of_near (k := k) (by linarith)
  have hgo : ‖((g / ‖o‖ : ℝ) : ℂ) * o‖ ≤ 1 / 10 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 ho0)]
    linarith [holeProfile_le (d := ‖o‖)]
  have hlt : ‖p + 9‖ < n + 9 := norm_add_nine_lt_of_near (k := k) (by linarith)
  have hbox : squeeze n p ∈ box n := by
    have h1 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (((g / ‖o‖ : ℝ) : ℂ) * o)).trans hgo)
    have h3 := (Complex.abs_im_le_norm (((g / ‖o‖ : ℝ) : ℂ) * o)).trans hgo
    have h4 : (0 : ℝ) ≤ k.val := by positivity
    rw [hsq]
    simp only [box, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.natCast_re,
      Complex.natCast_im, zero_add]
    exact ⟨by linarith [h2.1], by linarith [h2.2], by linarith⟩
  have hN : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) ≠ 0 := (hL.period_pos c).ne'
  rw [book_eq_stereoInv hp hlt, bookPos, stretch_of_mem_box hbox, hsq, turn_near w k _ hgo]
  show _ = Knot.stereoInv (T₁ c _)
  rw [hT₁]
  congr 1
  simp only [mul_div_cancel₀ _ hN]
  rw [show 2 * Real.pi * (t + (hL.turnOf k : ℝ)) =
      2 * Real.pi * (t + ((hL.turnOf k : ℤ) : ℝ)) by push_cast; rfl, strandPos_turn w _ _ ht,
    hL.zpow_turnOf, show 2 * Real.pi * (t + ((hL.turnOf k : ℤ) : ℝ)) =
      2 * Real.pi * t + ((hL.turnOf k : ℤ) : ℝ) * (2 * Real.pi) by ring, cyl_add_int_mul_two_pi]
  congr 1
  have e := tubeScale_tubeRadius hε hg0 hg (norm_slotDir ho0)
  have hdn : ‖o‖ ≠ 0 := norm_ne_zero_iff.2 ho0
  have hmul : ∀ b : ℝ, tubeScale ε ((tubeRadius ε g : ℂ) * slotDir o) * (tubeRadius ε g * b) =
      g * b := fun b => by rw [← mul_assoc, e]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, pagePos, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
    rw [hmul]
    simp [slotDir, Complex.div_ofReal_im]
    ring
  · simp only [Prod.snd_add, pagePos, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re, add_zero]
    rw [hmul]
    simp [slotDir, Complex.div_ofReal_re]
    ring

variable (hT₁ : ∀ c (x : ℝ × ℂ), T₁ c x =
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * x.1) +
        (tubeScale ε x.2 * x.2.im, tubeScale ε x.2 * x.2.re))
        (Function.minimalPeriod (strandPerm w) (f c) * x.1))
  (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
  (hemb : Topology.IsOpenEmbedding fun y : L.toSphere.complement => σ₀ y)
  (hh : ∀ c, Continuous (h c))
  (hglue : ∀ (c : Fin m) (y : L.toSphere.complement) (t u θ : ℝ),
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T₁.toSphere c (θ + (s c : ℝ) * t,
      Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * I)) →
    σ₀ y = h c (t, Complex.exp ((u : ℂ) + (θ : ℂ) * I)))

/-- The open book near a hole, read in the new solid torus. -/
def nearMap (ε : ℝ) (h : Fin m → ℝ × ℂ → M) (s : Fin m → ℤ) (k : Fin n) (x : ℂ × ℝ) : M :=
  h (hL.baseOf k) (-Complex.arg (slotDir (x.1 - k.val)),
    (tubeRadius ε (holeProfile ‖x.1 - k.val‖) : ℂ) *
      Complex.exp (((2 * Real.pi * (x.2 + hL.turnOf k) /
        Function.minimalPeriod (strandPerm w) (f (hL.baseOf k)) : ℝ) : ℂ) * I) *
      slotDir (x.1 - k.val) ^ s (hL.baseOf k))

include hL in
theorem book_mem_complement {p : ℂ} (hp : p ∈ page n) (hp' : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : book w (p, t) ∈ L.toSphere.complement :=
  (L.toSphere.mem_complement _).2 fun c u => book_ne_link hL hp hp' ht c u

omit [TopologicalSpace M] in
include hT₁ hε hglue in
theorem quotientMap_eq_nearMap {p : ℂ} (hp : p ∈ page n) {k : Fin n}
    (hk : ‖p - k.val‖ ≤ 1 / 10) (hg : holeProfile ‖p - k.val‖ ≤ ε / 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    quotientMap hL σ₀ h (p, t) = nearMap hL ε h s k (p, t) := by
  rcases (hp.2 k).lt_or_eq with hd | hd
  · have hoff : ∀ j : Fin n, 1 / 20 < ‖p - j.val‖ := fun j => by
      rcases eq_or_ne j k with rfl | hj
      · exact hd
      · linarith [norm_sub_slot_ge hk (j := j.val) fun e => hj (Fin.ext e)]
    set o := p - k.val with ho
    have ho0 : o ≠ 0 := fun e => by rw [e, norm_zero] at hd; norm_num at hd
    set g := holeProfile ‖o‖ with hgdef
    have hgpos : 0 < g := holeProfile_pos hd
    have hρ : 0 < tubeRadius ε g := by
      have : 0 < ε ^ 2 - 2 * g ^ 2 := by nlinarith
      rw [tubeRadius]
      positivity
    set c := hL.baseOf k
    set u := 2 * Real.pi * (t + hL.turnOf k) / Function.minimalPeriod (strandPerm w) (f c) with hu
    rw [quotientMap_of_off hL hoff, nearMap]
    simp only [← ho, ← hgdef]
    set e := slotDir o with he
    have harg := exp_arg_slotDir ho0
    rw [← he] at harg
    refine (hglue c ⟨book w (p, t), book_mem_complement hL hp hoff ht⟩ (-Complex.arg e)
      (Real.log (tubeRadius ε g)) (u - (s c : ℝ) * -Complex.arg e) ?_).trans ?_
    · rw [sub_add_cancel, neg_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, harg]
      exact book_near_eq hL hε hT₁ hp hk hg ht
    · congr 2
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, mul_assoc,
        show ((u - (s c : ℝ) * -Complex.arg e : ℝ) : ℂ) * I =
          (u : ℂ) * I + (s c : ℂ) * ((Complex.arg e : ℂ) * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, harg]
  · rw [quotientMap_of_hole hL hd.ge, nearMap]
    simp only [← hd, holeProfile_self, tubeRadius, zero_div, Complex.ofReal_zero, zero_mul]

include hT₁ hε hε' hemb hh hglue in
/-- **The map is continuous up to the holes.** -/
theorem continuousOn_quotientMap [T2Space M] :
    ContinuousOn (quotientMap hL σ₀ h) (page n ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨d, hd, hdε⟩ := exists_holeProfile_eq (by linarith : 0 < ε / 4)
  have hd' : d ≤ 1 / 10 := by
    by_contra hlt
    rw [holeProfile_of_ge (not_le.1 hlt).le] at hdε
    linarith
  have hA : ∀ p ∈ page n, ∀ k : Fin n, ‖p - k.val‖ ≤ d → holeProfile ‖p - k.val‖ ≤ ε / 4 :=
    fun p _ k hk => hdε ▸ strictMono_holeProfile.monotone hk
  set C : Option (Fin n) → Set (ℂ × ℝ) := fun o => o.elim
    ((page n ×ˢ Icc (0 : ℝ) 1) ∩ {x | ∀ k : Fin n, d ≤ ‖x.1 - k.val‖})
    fun k => (page n ×ˢ Icc (0 : ℝ) 1) ∩ {x | ‖x.1 - k.val‖ ≤ d} with hC
  have hcov : page n ×ˢ Icc (0 : ℝ) 1 = ⋃ o, C o := by
    ext x
    simp only [mem_iUnion, Option.exists, hC, Option.elim_none, Option.elim_some, mem_inter_iff,
      mem_ofPred_eq]
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => h.1) fun ⟨k, h⟩ => h.1⟩
    by_cases h' : ∀ k : Fin n, d ≤ ‖x.1 - k.val‖
    · exact Or.inl ⟨hx, h'⟩
    · push Not at h'
      obtain ⟨k, hk⟩ := h'
      exact Or.inr ⟨k, hx, hk.le⟩
  have hclosed : IsClosed (page n ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_page n).isClosed.prod isClosed_Icc
  rw [hcov]
  refine (locallyFinite_of_finite C).continuousOn_iUnion (fun o => ?_) fun o => ?_
  · cases o with
    | none =>
      refine hclosed.inter ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
    | some k => exact hclosed.inter (isClosed_le (by fun_prop) continuous_const)
  cases o with
  | none =>
    have hσ : ContinuousOn σ₀ (L.toSphere.complement : Set _) :=
      continuousOn_iff_continuous_domRestrict.2 hemb.continuous
    refine ((hσ.comp ((continuousOn_book (w := w)).mono fun x hx => ⟨hx.1.1, mem_univ _⟩)
      fun x hx => ?_)).congr
      fun x hx => ?_
    · exact book_mem_complement hL hx.1.1 (fun k => hd.trans_le (hx.2 k)) hx.1.2
    · exact quotientMap_of_off hL (fun k => hd.trans_le (hx.2 k)) x.2
  | some k =>
    refine ContinuousOn.congr ?_ fun x hx => quotientMap_eq_nearMap hL hT₁ hε hglue hx.1.1
      (le_trans hx.2 hd') (hA _ hx.1.1 k hx.2) hx.1.2
    have hne : ∀ x ∈ C (some k), x.1 - (k.val : ℂ) ≠ 0 := fun x hx =>
      sub_ne_zero.2 (ne_slot_of_mem_page hx.1.1 k)
    have hdir : ContinuousOn (fun x : ℂ × ℝ => slotDir (x.1 - k.val)) (C (some k)) :=
      continuousOn_slotDir.comp (Continuous.continuousOn (by fun_prop)) hne
    have hdir0 : ∀ x ∈ C (some k), slotDir (x.1 - (k.val : ℂ)) ≠ 0 := fun x hx e => by
      simpa [e] using norm_slotDir (hne x hx)
    refine continuousOn_solidTorus (hh _)
      (fun a z => periodic_solidTorus T₁.toSphere _ (hh _) (g := σ₀) (hglue _) a z) hdir ?_ hdir0
    refine (ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))).mul
      (hdir.zpow₀ _ fun x hx => Or.inl (hdir0 x hx))
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    have hg : Continuous fun x : ℂ × ℝ => holeProfile ‖x.1 - k.val‖ :=
      contDiff_holeProfile.continuous.comp (by fun_prop)
    refine hg.continuousOn.div (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    have h1 := holeProfile_nonneg (hx.1.1.2 k)
    have h2 := hA _ hx.1.1 k hx.2
    exact (Real.sqrt_pos.2 (by nlinarith)).ne'

include hglue in
/-- **Every point is a point of the open book.** -/
theorem exists_quotientMap_eq [T2Space M]
    (hcov : (range (fun y : L.toSphere.complement => σ₀ y) ∪ ⋃ c, range (h c)) = univ)
    (hhc : ∀ c, Continuous (h c)) (y : M) :
    ∃ p ∈ page n, ∃ t ∈ Icc (0 : ℝ) 1, quotientMap hL σ₀ h (p, t) = y := by
  have hout : ∀ z : L.toSphere.complement,
      ∃ p ∈ page n, ∃ t ∈ Icc (0 : ℝ) 1, quotientMap hL σ₀ h (p, t) = σ₀ z := fun z => by
    obtain ⟨p, hp, hp', t, ht, e⟩ := exists_book_eq hL ((L.toSphere.mem_complement _).1 z.2)
    exact ⟨p, hp, t, ht, by rw [quotientMap_of_off hL hp', e]⟩
  rcases hcov.ge (mem_univ y) with ⟨z, rfl⟩ | hy
  · exact hout z
  obtain ⟨c, hy⟩ := mem_iUnion.1 hy
  obtain ⟨⟨a, z⟩, rfl⟩ := hy
  rcases eq_or_ne z 0 with rfl | hz
  · set o : ℂ := (1 / 20 : ℝ) * (-I) * Complex.exp ((a : ℂ) * I) with ho
    have hno : ‖o‖ = 1 / 20 := by
      rw [ho, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real]
      norm_num
    have hdir : slotDir o = Complex.exp (((-a : ℝ) : ℂ) * I) := by
      rw [slotDir, hno, ho, map_mul, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      field_simp
      linear_combination (-1 : ℂ) * Complex.I_mul_I
    have ho0 : o ≠ 0 := fun e => by rw [e, norm_zero] at hno; norm_num at hno
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((exp_arg_slotDir ho0).trans hdir)
    have hj' : -Complex.arg (slotDir o) = a + (-j : ℤ) * (2 * Real.pi) := by
      have := congrArg Complex.im hj
      simp at this
      push_cast
      linarith
    refine ⟨(f c).val + o, slot_add_mem_page _ hno.ge (by rw [hno]; norm_num), 0,
      ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [quotientMap_of_hole hL (k := f c) (by simp [hno]), add_sub_cancel_left,
      baseOf_eq_of_sameCycle hL (Equiv.Perm.SameCycle.refl _ _), hj']
    exact (Function.Periodic.int_mul (f := fun b => h c (b, 0))
      (fun b => periodic_solidTorus T₁.toSphere c (hhc c) (hglue c) b 0) (-j)) a
  · obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, z = Complex.exp ((u : ℂ) + (θ : ℂ) * I) :=
      ⟨Real.log ‖z‖, Complex.arg z, by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz),
          Complex.norm_mul_exp_arg_mul_I]⟩
    rw [← hglue c ⟨T₁.toSphere c (θ + (s c : ℝ) * a, Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * I)),
      T₁.toSphere.mem_complement c _ (Complex.exp_ne_zero _)⟩ a u θ rfl]
    exact hout _

omit [TopologicalSpace M] in
theorem quotientMap_glue {x y : page n × Icc (0 : ℝ) 1} (hxy : Glue w x y) :
    quotientMap hL σ₀ h (x.1, x.2) = quotientMap hL σ₀ h (y.1, y.2) := by
  obtain ⟨⟨p, hp⟩, ⟨t, ht⟩⟩ := x
  obtain ⟨⟨q, hq⟩, ⟨t', ht'⟩⟩ := y
  rcases hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · dsimp only at h1 h2 h3 ⊢
    subst h1 h2 h3
    by_cases hk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 20
    · obtain ⟨k, hk⟩ := hk
      have e : monodromy w p - (strandPerm w k).val = p - k.val := by
        rw [turn_length_sub_slot (hk.trans (by norm_num)), add_sub_cancel_left]
      rw [quotientMap_of_hole hL hk, quotientMap_of_hole hL (k := strandPerm w k) (by rwa [e]), e,
        baseOf_strandPerm hL]
    · push Not at hk
      have hk' : ∀ k : Fin n, 1 / 20 < ‖monodromy w p - k.val‖ := fun j => by
        by_contra hj
        have := exists_slot_of_monodromy_near ((not_lt.1 hj).trans (by norm_num))
        linarith [hk ((strandPerm w).symm j), not_lt.1 hj]
      rw [quotientMap_of_off hL hk, quotientMap_of_off hL hk', book_one]
  · dsimp only at h2 ⊢
    obtain rfl : p = q := congrArg Subtype.val h1
    by_cases hk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 20
    · obtain ⟨k, hk⟩ := hk
      rw [quotientMap_of_hole hL hk, quotientMap_of_hole hL hk]
    · push Not at hk
      rw [quotientMap_of_off hL hk, quotientMap_of_off hL hk,
        book_outer_time (hp.1.antisymm (not_lt.1 fun hlt => h2 ⟨hlt, hk⟩)) t t']

theorem exists_eqvGen_time_lt_one (x : page n × Icc (0 : ℝ) 1) :
    ∃ y, Relation.EqvGen (Glue w) x y ∧ (y.2 : ℝ) < 1 := by
  rcases x.2.2.2.lt_or_eq with h1 | h1
  · exact ⟨x, .refl x, h1⟩
  · exact ⟨(⟨monodromy w x.1, monodromy_mem_page_iff.2 x.1.2⟩, ⟨0, le_rfl, zero_le_one⟩),
      .rel _ _ (Or.inl ⟨h1, rfl, rfl⟩), one_pos⟩

theorem eqvGen_of_hole {o : ℂ} (ho : ‖o‖ = 1 / 20) (t : Icc (0 : ℝ) 1) (k : Fin n) (j : ℕ) :
    Relation.EqvGen (Glue w)
      ((⟨k.val + o, slot_add_mem_page k ho.ge (ho.le.trans (by norm_num))⟩ : page n), t)
      ((⟨((strandPerm w ^ j) k).val + o,
        slot_add_mem_page _ ho.ge (ho.le.trans (by norm_num))⟩ : page n), t) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have hb : ∀ i : Fin n, (i.val : ℂ) + o ∉ pageInterior n := fun i hi => by
      have := hi.2 i
      rw [add_sub_cancel_left, ho] at this
      exact lt_irrefl _ this
    refine ih.trans _ _ _ (.trans _ _ _ (.rel _ (_, (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1))
      (Or.inr ⟨rfl, hb _⟩)) (.trans _ (_, (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)) _
      (.rel _ _ (Or.inl ⟨rfl, rfl, ?_⟩)) (.rel _ _ (Or.inr ⟨rfl, hb _⟩))))
    rw [monodromy, turn_length_near w _ (ho.le.trans (by norm_num)), pow_succ',
      Equiv.Perm.mul_apply]

include hemb in
/-- **The fibres are the classes of the gluing.** -/
theorem quotientMap_eq_iff
    (hinj : ∀ (i j : Fin m) (t t' : ℝ) (z z' : ℂ), h i (t, z) = h j (t', z') →
      i = j ∧ z = z' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi))
    (hcore : ∀ (i : Fin m) (t : ℝ), h i (t, 0) ∉ range fun y : L.toSphere.complement => σ₀ y)
    (x y : page n × Icc (0 : ℝ) 1) :
    quotientMap hL σ₀ h (x.1, x.2) = quotientMap hL σ₀ h (y.1, y.2) ↔
      Relation.EqvGen (Glue w) x y := by
  have hsound : ∀ {x y}, Relation.EqvGen (Glue w) x y →
      quotientMap hL σ₀ h (x.1, x.2) = quotientMap hL σ₀ h (y.1, y.2) := by
    intro x y e
    induction e with
    | rel a b hab => exact quotientMap_glue hL hab
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ h1 h2 => exact h1.trans h2
  refine ⟨fun e => ?_, hsound⟩
  obtain ⟨x', hx, hx1⟩ := exists_eqvGen_time_lt_one (w := w) x
  obtain ⟨y', hy, hy1⟩ := exists_eqvGen_time_lt_one (w := w) y
  rw [hsound hx, hsound hy] at e
  refine hx.trans _ _ _ (Relation.EqvGen.trans _ _ _ ?_ (hy.symm _ _))
  obtain ⟨⟨p, hp⟩, ⟨t, ht⟩⟩ := x'
  obtain ⟨⟨q, hq⟩, ⟨t', ht'⟩⟩ := y'
  dsimp only at e hx1 hy1
  have hhole : ∀ {a b : ℂ} {ta tb : ℝ} (k : Fin n), ‖a - k.val‖ ≤ 1 / 20 →
      b ∈ page n → (∀ j : Fin n, 1 / 20 < ‖b - j.val‖) → tb ∈ Icc (0 : ℝ) 1 →
      quotientMap hL σ₀ h (a, ta) ≠ quotientMap hL σ₀ h (b, tb) :=
    fun k hk hb hb' htb e' => by
      rw [quotientMap_of_hole hL hk, quotientMap_of_off hL hb'] at e'
      exact hcore _ _ ⟨⟨_, book_mem_complement hL hb hb' htb⟩, e'.symm⟩
  by_cases hpk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 20 <;>
    by_cases hqk : ∃ k : Fin n, ‖q - k.val‖ ≤ 1 / 20
  · obtain ⟨k, hk⟩ := hpk
    obtain ⟨l, hl⟩ := hqk
    rw [quotientMap_of_hole hL hk, quotientMap_of_hole hL hl] at e
    obtain ⟨hc, -, j, hj⟩ := hinj _ _ _ _ _ _ e
    have hnk : ‖p - k.val‖ = 1 / 20 := le_antisymm hk (hp.2 k)
    have hnl : ‖q - l.val‖ = 1 / 20 := le_antisymm hl (hq.2 l)
    set o := p - k.val with ho
    have ho0 : o ≠ 0 := fun e' => by rw [e', norm_zero] at hnk; norm_num at hnk
    have ho0' : q - l.val ≠ 0 := fun e' => by rw [e', norm_zero] at hnl; norm_num at hnl
    have hoo : o = q - l.val := by
      refine eq_of_slotDir_eq ho0 (hnk.trans hnl.symm) ?_
      rw [← exp_arg_slotDir ho0, ← exp_arg_slotDir ho0', Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-j, ?_⟩
      have : ((Complex.arg (slotDir o) : ℝ) : ℂ) =
          (Complex.arg (slotDir (q - l.val)) : ℂ) + ((-j : ℤ) : ℂ) * (2 * Real.pi) := by
        rw [show Complex.arg (slotDir o) =
          Complex.arg (slotDir (q - l.val)) + ((-j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith]
        push_cast
        ring
      rw [this]
      push_cast
      ring
    obtain ⟨i, rfl⟩ := ((sameCycle_baseOf hL k).symm.trans
      (hc ▸ sameCycle_baseOf hL l)).exists_nat_pow_eq
    obtain rfl : q = ((strandPerm w ^ i) k).val + o := by rw [hoo]; ring
    clear_value o
    obtain rfl : p = k.val + o := by rw [ho]; ring
    refine .trans _ _ _ (eqvGen_of_hole hnk ⟨t, ht⟩ k i) (.rel _ _ (Or.inr ⟨rfl, fun hi => ?_⟩))
    have := hi.2 ((strandPerm w ^ i) k)
    simp only [add_sub_cancel_left, hnk] at this
    exact lt_irrefl _ this
  · obtain ⟨k, hk⟩ := hpk
    push Not at hqk
    exact absurd e (hhole k hk hq hqk ht')
  · obtain ⟨k, hk⟩ := hqk
    push Not at hpk
    exact absurd e.symm (hhole k hk hp hpk ht)
  · push Not at hpk hqk
    rw [quotientMap_of_off hL hpk, quotientMap_of_off hL hqk] at e
    have e' := congrArg Subtype.val (hemb.injective
      (a₁ := ⟨_, book_mem_complement hL hp hpk ht⟩) (a₂ := ⟨_, book_mem_complement hL hq hqk ht'⟩)
      e)
    obtain ⟨rfl, rfl | ho⟩ := eq_of_book_eq hp hpk hq hqk ⟨ht.1, hx1⟩ ⟨ht'.1, hy1⟩ e'
    · exact .refl _
    · exact .rel _ _ (Or.inr ⟨rfl, fun hi => hi.1.ne ho⟩)

end DefectTQFT.SurgeryHQFT.OpenBook
